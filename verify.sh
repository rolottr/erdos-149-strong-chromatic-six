#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0

echo "== checking pinned upstream definitions (scripts/check_upstream.py)"
python3 -I -B scripts/check_upstream.py

echo "== checking that Challenge.lean copies the definitions word for word and states what Solution.lean proves"
python3 -B - <<'PY'
import re
from pathlib import Path


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def strip_docs(text):
    text = re.sub(r"(?m)^\s*--.*$", "", text)            # line comments
    text = re.sub(r"/--.*?-/\n", "", text, flags=re.S)   # docstrings
    text = re.sub(r"(?m)^open scoped Classical in\n", "", text)  # Challenge.lean scopes Classical per declaration
    return text


def decl(text, name):
    """A definition or structure, from its keyword to the next top-level line."""
    m = re.search(r"(?m)^(?:noncomputable\s+)?(?:def|structure)\s+" + re.escape(name) + r"(?![\w.])", text)
    assert m, f"definition {name} not found"
    lines = text[m.start():].split("\n")[1:]
    out = []
    for i, l in enumerate(lines):
        if l.startswith((" ", "\t")):
            out.append(l)
        elif not l.strip() and i + 1 < len(lines) and lines[i + 1].startswith((" ", "\t")):
            out.append(l)
        else:
            break
    return norm("\n".join([text[m.start():].split("\n")[0]] + out))


# 1. the three upstream definitions: Pinned.lean == Challenge.lean (and upstream, by check_upstream.py)
pinned = strip_docs(Path("Erdos149/Pinned.lean").read_text(encoding="utf-8"))
challenge_text = Path("Challenge.lean").read_text(encoding="utf-8")
solution_text = Path("Solution.lean").read_text(encoding="utf-8")
challenge = strip_docs(challenge_text)
for name in ("StronglyIndependent", "IsStrongEdgeColoring", "strongChromaticIndex"):
    assert decl(pinned, name) == decl(challenge, name), f"Challenge.lean: definition {name} differs from Erdos149/Pinned.lean"
print("PASS: the three upstream definitions are identical in Erdos149/Pinned.lean and Challenge.lean")

# 2. the ten project definitions reached by the seventeen statements: Challenge.lean == source file
defs = {"Good": "Erdos149/Greedy.lean", "localEdges": "Erdos149/Components.lean",
        "RegularSet": "Erdos149/Order.lean", "NoTri": "Erdos149/Paint.lean",
        "NoSquare": "Erdos149/Paint.lean", "Fan": "Erdos149/Fan.lean", "outside": "Erdos149/Fan.lean",
        "remote": "Erdos149/Fan.lean", "wings": "Erdos149/Fan.lean", "PairDK": "Erdos149/Selective.lean"}
for name, source in defs.items():
    src = strip_docs(Path(source).read_text(encoding="utf-8"))
    assert decl(src, name) == decl(challenge, name), f"Challenge.lean: definition {name} differs from {source}"
print("PASS: the ten project definitions are identical in Challenge.lean and the project files")

# 3. the seventeen statements: Challenge.lean == Solution.lean == backing theorem
backing = {"degree_six": "Erdos149/Six.lean", "regular_reduction": "Erdos149/Components.lean",
           "six_irregular": "Erdos149/Order.lean", "girth_component": "Erdos149/Girth.lean",
           "six_girth": "Erdos149/Girth.lean", "six_no_triangle": "Erdos149/Square.lean",
           "six_triangle_free": "Erdos149/Square.lean", "spoke_complete": "Erdos149/Triangle.lean",
           "triangle_component": "Erdos149/Triangle.lean", "fan_exists": "Erdos149/Triangle.lean",
           "degree_seven": "Erdos149/Seven.lean", "seven_no_triangle": "Erdos149/Seven.lean",
           "seven_triangle_free": "Erdos149/Seven.lean", "uniform_bound": "Erdos149/Uniform.lean",
           "degree_eight": "Erdos149/Uniform.lean",
           "girth_five_bound": "Erdos149/GirthFive.lean",
           "triangle_free_bound": "Erdos149/TriangleFreeLinear.lean"}
c = {m.group(1): norm(m.group(2)) for m in
     re.finditer(r"(?m)^theorem (\w+) (.*?):= by\n  sorry$", challenge_text, re.S)}
s = {m.group(1): norm(m.group(2)) for m in
     re.finditer(r"(?m)^theorem (\w+) (.*?) :=", solution_text, re.S)}
expected = sorted(backing)
assert sorted(c) == expected, f"Challenge.lean states {sorted(c)}"
assert sorted(s) == expected, f"Solution.lean proves {sorted(s)}"
for name in expected:
    m = re.search(r"(?m)^theorem " + name + r"_thm\b(.*?) :=", Path(backing[name]).read_text(encoding="utf-8"), re.S)
    assert m, f"{backing[name]}: missing {name}_thm"
    assert c[name] == s[name] == norm(m.group(1)), (name, c[name], s[name], norm(m.group(1)))
print("PASS: the seventeen statements are identical in Challenge.lean, Solution.lean and the project files")
PY

tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== elaborating Challenge.lean (exactly seventeen deliberate sorry warnings, nothing else)"
rc=0
lake env lean Challenge.lean > "$tmpdir/challenge.log" 2>&1 || rc=$?
cat "$tmpdir/challenge.log"
[ "$rc" -eq 0 ] || { echo "FAIL: Challenge.lean did not elaborate (exit $rc)"; exit 1; }
n_sorry="$(grep -cE "declaration uses .sorry." "$tmpdir/challenge.log" || true)"
[ "$n_sorry" -eq 17 ] || { echo "FAIL: expected 17 sorry warnings in Challenge.lean, found $n_sorry"; exit 1; }
if grep -E "error|warning" "$tmpdir/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  echo "FAIL: unexpected diagnostics in Challenge.lean"
  exit 1
fi
echo "PASS: Challenge.lean elaborates with exactly the seventeen statement holes"

echo "== running Lean 4 gate (build of the 31 proof modules and Solution, leanchecker kernel replay, out-of-band axiom audit of the 34 theorems)"
args=()
for name in degree_six degree_seven seven_no_triangle seven_triangle_free regular_reduction \
    six_irregular six_girth girth_component six_no_triangle six_triangle_free fan_exists \
    spoke_complete triangle_component uniform_bound degree_eight girth_five_bound triangle_free_bound; do
  args+=(--theorem "Erdos149.${name}_thm" --theorem "Erdos149.${name}")
done
python3 -B scripts/lean_gate.py \
  --root "$PWD" \
  --module Erdos149.Six \
  --module Erdos149.Seven \
  --module Erdos149.Uniform \
  --module Erdos149.GirthFive \
  --module Erdos149.TriangleFreeLinear \
  --module Solution \
  "${args[@]}"

echo "== checking exact definitional equality of the headline theorem types (kernel-checked declarations in scripts/lean/CheckStatement.lean)"
lake env lean scripts/lean/CheckStatement.lean > "$tmpdir/statement.log" 2>&1 || { cat "$tmpdir/statement.log"; echo "FAIL: CheckStatement.lean did not elaborate"; exit 1; }
cat "$tmpdir/statement.log"
if grep -qE "(^|:)error" "$tmpdir/statement.log"; then echo "FAIL: errors in CheckStatement.lean"; exit 1; fi
for thm in degree_six degree_seven uniform_bound degree_eight girth_five_bound triangle_free_bound; do
  axline="$(grep -E "' depends on axioms" "$tmpdir/statement.log" | grep -F "Erdos149.${thm}'" || true)"
  case "$axline" in
    *"Erdos149.${thm}' depends on axioms: ["*"]"*)
      extra="$(printf '%s' "$axline" | sed -E 's/.*\[//; s/\].*//' | tr -d ' ' | tr ',' '\n' | grep -vxE 'propext|Classical.choice|Quot.sound' || true)"
      [ -z "$extra" ] || { echo "FAIL: unexpected axioms: $extra"; exit 1; } ;;
    *) echo "FAIL: no axiom line for Erdos149.${thm}"; exit 1 ;;
  esac
  echo "PASS: Erdos149.${thm} is definitionally equal to the expected statement; $axline"
done

echo "RESULT: PASS"
