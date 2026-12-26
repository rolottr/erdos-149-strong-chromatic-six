module

public import Erdos149.Paint

/-!
# Chromatic (Erdős Problem #149)

`ConflictGood` and `conflict_colour`.  A conflict relation on a finite set `F` made of the adjacency of
a triangle-free graph and of an involution `mate` that never pairs a member of `F` with a neighbour is
`a`-colourable whenever `|F| ≤ a`, or `2 ≤ a` and `|F| + 4 ≤ 2a`.  The proof takes a subset `S` that
is minimal with the property of not being `a`-colourable: every member `v` of `S` has at least `a`
conflicts inside `S`; for the `G`-neighbours `N` of `v` this gives `a - 1 ≤ |N|`, and every member of
`N` has at least `a - 2` conflicts outside `N ∪ {v}`, so `2a - 3 ≤ |S|`.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {F : Finset V} {a : ℕ}

/-- Two distinct members of `F` with the same colour are neither adjacent in `G` nor paired by
`mate`. -/
def ConflictGood (G : SimpleGraph V) [DecidableRel G.Adj] (mate : V → V) (F : Finset V)
    (c : V → ℕ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → c x = c y → ¬ G.Adj x y ∧ mate x ≠ y

omit [Fintype V] in
/-- **Few conflicts, few colours.**  On `p` vertices a conflict relation made of a triangle-free
graph and an involution `mate` is `a`-colourable when `p ≤ a`, or when
`2 ≤ a` and `p + 4 ≤ 2a`.  The hypothesis that `mate` avoids the graph is not needed by the proof;
it is kept, under an `_`-prefixed name, so that the statement names the relation in full. -/
theorem conflict_colour (mate : V → V) (minv : ∀ x, mate (mate x) = x)
    (tri : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (_nonadj : ∀ x ∈ F, ¬ G.Adj x (mate x))
    (h : F.card ≤ a ∨ (2 ≤ a ∧ F.card + 4 ≤ 2 * a)) :
    ∃ c : V → ℕ, (∀ x, c x < max 1 a) ∧ ConflictGood G mate F c := by
  classical
  rcases h with hle | ⟨ha, hcard⟩
  · let e : V → ℕ := fun x => if hF : x ∈ F then (F.equivFin ⟨x, hF⟩ : ℕ) else 0
    have emem : ∀ x (hx : x ∈ F), e x = (F.equivFin ⟨x, hx⟩ : ℕ) := by
      intro x hx; simp [e, hx]
    refine ⟨e, ?_, ?_⟩
    · intro x
      by_cases hF : x ∈ F
      · rw [emem x hF]
        exact Nat.lt_of_lt_of_le (Fin.isLt _) (hle.trans (le_max_right _ _))
      · simp only [e, dite_eq_right hF]
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    · intro x hx y hy hxy heq
      rw [emem x hx, emem y hy] at heq
      exact (hxy (congrArg Subtype.val (F.equivFin.injective (Fin.val_injective heq)))).elim
  · have hamax : max 1 a = a := max_eq_right (by omega)
    by_contra hno
    push Not at hno
    have hno' : ∀ c : V → ℕ, (∀ x, c x < a) → ¬ ConflictGood G mate F c := by
      intro c hc hgood
      exact hno c (by simpa [hamax] using hc) hgood
    let Bad : Finset (Finset V) :=
      F.powerset.filter fun S => ∀ c : V → ℕ, (∀ x, c x < a) → ¬ ConflictGood G mate S c
    have hFB : F ∈ Bad :=
      mem_filter.mpr ⟨mem_powerset_self F, fun c hc hgood => hno' c hc hgood⟩
    obtain ⟨S, hS, hmin⟩ := exists_min_image Bad card ⟨F, hFB⟩
    have hSF : S ⊆ F := mem_powerset.mp (mem_filter.mp hS).1
    have hbad : ∀ c : V → ℕ, (∀ x, c x < a) → ¬ ConflictGood G mate S c :=
      (mem_filter.mp hS).2
    have hsne : S.Nonempty := by
      by_contra h0
      have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
      rw [hS0] at hbad
      exact hbad (fun _ => 0) (fun _ => by omega) (by simp [ConflictGood])
    -- every member of S has at least a conflicts inside S
    have hsub : ∀ v ∈ S, a ≤ ((S.erase v).filter fun y => G.Adj v y ∨ mate v = y).card := by
      intro v hv
      by_contra hlt
      push Not at hlt
      have hnb : S.erase v ∉ Bad := by
        intro hb
        have hle := hmin _ hb
        rw [card_erase_of_mem hv] at hle
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
        omega
      rw [mem_filter] at hnb
      push Not at hnb
      have inst : S.erase v ∈ F.powerset := mem_powerset.mpr ((erase_subset _ _).trans hSF)
      obtain ⟨c', hc', hgood⟩ := hnb inst
      let d : V → Fin a := fun x => ⟨c' x, hc' x⟩
      let R := (S.erase v).filter fun y => G.Adj v y ∨ mate v = y
      have hlt' : R.card < a := hlt
      obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card
        (show (R.image d).card < (univ : Finset (Fin a)).card by
          have h0 : (R.image d).card ≤ a - 1 := le_trans card_image_le (by omega)
          rw [card_univ, Fintype.card_fin]
          omega)
      let c : V → ℕ := Function.update c' v (t : ℕ)
      have hc : ∀ x, c x < a := by
        intro x
        by_cases xv : x = v
        · subst x; simp only [c, Function.update_self]; exact t.isLt
        · simp only [c, Function.update_of_ne xv, hc' x]
      refine hbad c hc ?_
      have key : ∀ y ∈ S, y ≠ v → (t : ℕ) = c' y → y ∈ R → False := by
        intro y hy yv hcy hyn
        have hd' : d y = t := Fin.ext hcy.symm
        exact ht (mem_image.mpr ⟨y, hyn, hd'⟩)
      have pairs : ∀ y ∈ S, y ≠ v → (t : ℕ) = c' y → ¬ G.Adj v y ∧ mate v ≠ y := by
        intro y hy yv hcy
        by_cases conf : G.Adj v y ∨ mate v = y
        · exact (key y hy yv hcy (mem_filter.mpr ⟨mem_erase.mpr ⟨yv, hy⟩, conf⟩)).elim
        · push Not at conf
          exact ⟨conf.1, conf.2⟩
      have pairs' : ∀ y ∈ S, y ≠ v → c' y = (t : ℕ) → ¬ G.Adj y v ∧ mate y ≠ v := by
        intro y hy yv hcy
        obtain ⟨h1, h2⟩ := pairs y hy yv hcy.symm
        refine ⟨fun adj => h1 adj.symm, fun e => h2 ?_⟩
        have hyv : y = mate v := by rw [← minv y, e]
        exact hyv.symm
      unfold ConflictGood
      intro x hx y hy hxy heq
      by_cases xv : x = v
      · subst x
        have yv : y ≠ v := fun e => hxy e.symm
        simp only [c, Function.update_self, Function.update_of_ne yv] at heq
        exact pairs y hy yv heq
      by_cases yv : y = v
      · subst y
        have xv' : x ≠ v := fun e => hxy e
        simp only [c, Function.update_self, Function.update_of_ne xv'] at heq
        exact pairs' x hx xv' heq
      simp only [c, Function.update_of_ne xv, Function.update_of_ne yv] at heq
      exact hgood x (mem_erase.mpr ⟨xv, hx⟩) y (mem_erase.mpr ⟨yv, hy⟩) hxy heq
    obtain ⟨v, hv⟩ := hsne
    have hvF : v ∈ F := hSF hv
    let N := (S.erase v).filter fun y => G.Adj v y
    have hN1 : a ≤ N.card + 1 := by
      have sub : (S.erase v).filter (fun y => G.Adj v y ∨ mate v = y) ⊆ insert (mate v) N := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
        rcases hy2 with adj | hmate
        · exact mem_insert_of_mem (mem_filter.mpr ⟨hy1, adj⟩)
        · rw [hmate]; exact mem_insert_self _ _
      exact le_trans (hsub v hv) ((card_le_card sub).trans (card_insert_le _ _))
    have hNne : N.Nonempty := by
      by_contra h0
      have hN0 : N = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
      rw [hN0] at hN1
      simp at hN1
      omega
    obtain ⟨u, huN⟩ := hNne
    have huS : u ∈ S.erase v := (mem_filter.mp huN).1
    have huv : G.Adj v u := (mem_filter.mp huN).2
    have hu2 : a ≤ 2 + (S \ insert v N).card := by
      have sub : (S.erase u).filter (fun y => G.Adj u y ∨ mate u = y) ⊆
          insert v (insert (mate u) (S \ insert v N)) := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
        by_cases yv : y = v
        · simp [yv]
        by_cases ym : y = mate u
        · simp [ym]
        have adj : G.Adj u y := hy2.resolve_right (fun h => ym h.symm)
        have yN : y ∉ N := by
          intro yN
          exact tri v hvF u (hSF (mem_of_mem_erase huS)) y (hSF (mem_of_mem_erase hy1)) huv
            (mem_filter.mp yN).2 adj
        refine mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_of_mem_erase hy1, ?_⟩))
        intro h
        rcases mem_insert.mp h with h | h
        · exact yv h
        · exact yN h
      have hc2 : (insert v (insert (mate u) (S \ insert v N))).card ≤
          2 + (S \ insert v N).card := by
        have h1 := card_insert_le v (insert (mate u) (S \ insert v N))
        have h2 := card_insert_le (mate u) (S \ insert v N)
        omega
      have hfin := le_trans (hsub u (mem_of_mem_erase huS)) ((card_le_card sub).trans hc2)
      omega
    have hvN : v ∉ N := fun h => G.loopless.irrefl v ((mem_filter.mp h).2)
    have hins : insert v N ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · rw [h]; exact hv
      · exact mem_of_mem_erase (mem_filter.mp h).1
    have hsplit : S.card = N.card + 1 + (S \ insert v N).card := by
      have h := card_sdiff_add_card S (insert v N)
      rw [union_eq_left.mpr hins, card_insert_of_notMem hvN] at h
      omega
    have hle := card_le_card hSF
    omega

end Erdos149

end
