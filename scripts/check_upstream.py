#!/usr/bin/env python3
"""Cross-check pinned upstream Formal Conjectures files and Erdos149/Pinned.lean."""
from __future__ import annotations

import hashlib
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent

EXPECTED_SHA256 = {
    "upstream/149.lean.txt": "6f8393354fd7b2afb38b11f7e83ace1555038abb584cce67c21399407722249b",
    "upstream/StrongEdgeColouring.lean.txt": "21028cce0983a746ef2d3ed0ef38f9c09244a551490cb5202448ec0e51f3614b",
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def extract_pinned_block(text: str, marker_start: str, marker_end: str) -> str:
    i = text.index(marker_start)
    j = text.index(marker_end, i) + len(marker_end)
    return text[i:j]


def main() -> int:
    for rel, expected in EXPECTED_SHA256.items():
        path = ROOT / rel
        actual = sha256_file(path)
        if actual != expected:
            print(f"FAIL: {rel} SHA-256 mismatch: {actual} != {expected}", file=sys.stderr)
            return 1

    upstream_sec = (ROOT / "upstream/StrongEdgeColouring.lean.txt").read_text(encoding="utf-8")
    pinned = (ROOT / "Erdos149/Pinned.lean").read_text(encoding="utf-8")

    start = "namespace SimpleGraph\n"
    end = "  sInf {k : ℕ | ∃ c : G.edgeSet → Fin k, G.IsStrongEdgeColoring c}\n"

    up_block = extract_pinned_block(upstream_sec, start, end)
    pin_block = extract_pinned_block(pinned, start, end)

    if up_block != pin_block:
        print("FAIL: Erdos149/Pinned.lean definition block differs from upstream StrongEdgeColouring.lean", file=sys.stderr)
        return 1

    print("UPSTREAM_CHECK: PASS (SHA-256 digests and byte-for-byte SimpleGraph definition block match)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
