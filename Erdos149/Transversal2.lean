module

public import Erdos149.RootSlack2
public import Erdos149.Chromatic

/-!
# Transversal2 (Erdős Problem #149)

`own` (the private part of a branch: its vertices are joined to no other neighbour of the root) and
`double_transversal`.  At any root `v` of a triangle-free `d`-regular component (`d ≥ 5`) the edges
`w x` with `x` private in the branch of `w`, two per branch that has two private vertices and one per
branch that has exactly one, form a 2-matching `P` of `p` edges that conflicts with every spoke.  Its
conflict graph is a triangle-free graph plus a matching, so it is `t`-colourable with
`t = min p ((p + 5) / 2)`, and `p - t` exceeds the demand of the shared-neighbour deficits; hence the
savings condition of `regular_root_slack2` holds with slack `1`.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {v : V}

/-- The private part of the branch of `w`: the branch vertices that are joined to no other
neighbour of `v`. -/
def own (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Finset V :=
  (branch G v w) \ shared G v w

lemma own_size {w : V} (vw : G.Adj v w) (dw : G.degree w = d) :
    (own G v w).card + (shared G v w).card = d - 1 := by
  unfold own shared
  rw [card_sdiff_add_card_eq_card (filter_subset _ _), branch_size vw dw]

lemma own_nonadj {w x : V} (hx : x ∈ own G v w) {u : V} (hu : u ∈ G.neighborFinset v)
    (uw : u ≠ w) :
    ¬ G.Adj x u := by
  intro adj
  exact (mem_sdiff.mp hx).2
    (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, u, mem_erase.mpr ⟨uw, hu⟩, adj⟩)

lemma own_disj {w w' : V} (vw : G.Adj v w) (ne : w ≠ w') {x : V} (hx : x ∈ own G v w)
    (hx' : x ∈ own G v w') : False := by
  have hxw : x ∈ G.neighborFinset w := (mem_erase.mp (mem_sdiff.mp hx).1).2
  have hwv : w ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr vw
  exact (mem_sdiff.mp hx').2 (mem_filter.mpr ⟨(mem_sdiff.mp hx').1, w,
    mem_erase.mpr ⟨ne, hwv⟩, ((G.mem_neighborFinset _ _).mp hxw).symm⟩)

/-- One edge per branch, hung on vertices outside the first layer: a vertex lies on at most one
of the edges. -/
lemma star_image_le_one {K : Finset V} {g : V → V} (hK : K ⊆ G.neighborFinset v)
    (hg : ∀ x ∈ K, g x ∉ G.neighborFinset v)
    (hinj : ∀ x ∈ K, ∀ y ∈ K, g x = g y → x = y) (z : V) :
    ((K.image fun w => s(w, g w)).filter fun e => z ∈ e).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he e' he'
  obtain ⟨w, hw, rfl⟩ := mem_image.mp (mem_filter.mp he).1
  obtain ⟨w', hw', rfl⟩ := mem_image.mp (mem_filter.mp he').1
  have hze := (mem_filter.mp he).2
  have hze' := (mem_filter.mp he').2
  rcases Sym2.mem_iff.mp hze with h1 | h1 <;> rcases Sym2.mem_iff.mp hze' with h2 | h2
  · rw [h1.symm.trans h2]
  · have hwN : g w' ∈ G.neighborFinset v := by rw [← h2, h1]; exact hK hw
    exact absurd hwN (hg w' hw')
  · have hwN : g w ∈ G.neighborFinset v := by rw [← h1, h2]; exact hK hw'
    exact absurd hwN (hg w hw)
  · rw [hinj w hw w' hw' (h1.symm.trans h2)]

/-- **Double transversal of the private parts.**  In a triangle-free `d`-regular component, `d ≥ 5`,
there are a 2-matching `P` of branch edges of the root `v` (hence conflicting with every spoke), a
colouring `c` of `P` with at most `t` colours, where `t ≤ |P|` and `2t ≤ |P| + 5`, such that the
savings condition with slack `1` holds: every nonempty `J ⊆ N(v)` contains `w` with
`|J| + |col P| ≤ 1 + 1 + |P| + |shared(v, w)|`. -/
theorem double_transversal (lo : 5 ≤ d)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d) (cv : G.connectedComponentMk v = C)
    (tri : NoTri C) (hk : 2*d*d - 3*d + 3 ≤ k) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k) (t : ℕ),
      (∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x)) ∧
      (∀ x, (star P x).card ≤ 2) ∧ Good G P c ∧
      t ≤ P.card ∧ 2 * t ≤ P.card + 5 ∧ (P.image c).card ≤ t ∧
      (∀ J ⊆ G.neighborFinset v, J.Nonempty →
        ∃ w ∈ J, J.card + (P.image c).card ≤ 1 + 1 + P.card + (shared G v w).card) := by
  have hN : ∀ w ∈ G.neighborFinset v, G.connectedComponentMk w = C := fun w hw =>
    (ConnectedComponent.sound ((G.mem_neighborFinset _ _).mp hw).symm.reachable).trans cv
  have htri : ∀ x : V, G.connectedComponentMk x = C → ∀ y z : V, G.Adj x y → G.Adj x z →
      ¬ G.Adj y z := fun x hx => tri x hx
  have hout : ∀ w ∈ G.neighborFinset v, ∀ x ∈ own G v w, x ∉ G.neighborFinset v ∧ x ≠ v := by
    intro w hw x hx
    have hbx : x ∈ branch G v w := (mem_sdiff.mp hx).1
    have hxw : G.Adj w x := (G.mem_neighborFinset _ _).mp (mem_erase.mp hbx).2
    refine ⟨fun hxn => htri v cv x w ((G.mem_neighborFinset _ _).mp hxn)
      ((G.mem_neighborFinset _ _).mp hw) hxw.symm, (mem_erase.mp hbx).1⟩
  have hadj : ∀ w ∈ G.neighborFinset v, ∀ x ∈ own G v w, G.Adj w x := fun w hw x hx =>
    (G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_sdiff.mp hx).1).2
  let b : V → ℕ := fun w => (own G v w).card
  have hq : ∀ w ∈ G.neighborFinset v, b w + (shared G v w).card = d - 1 := by
    intro w hw
    exact own_size ((G.mem_neighborFinset _ _).mp hw) (reg w (hN w hw))
  let I : Finset V := (G.neighborFinset v).filter fun w => 1 ≤ b w
  let I₂ : Finset V := (G.neighborFinset v).filter fun w => 2 ≤ b w
  have hII₂ : I₂ ⊆ I := by
    intro w hw
    obtain ⟨hwN, hb⟩ := mem_filter.mp hw
    have hb' : 2 ≤ (own G v w).card := hb
    refine mem_filter.mpr ⟨hwN, ?_⟩
    show 1 ≤ (own G v w).card
    omega
  have hIN : I ⊆ G.neighborFinset v := filter_subset _ _
  have hdN : (G.neighborFinset v).card = d := reg v cv
  have hJd : ∀ J : Finset V, J ⊆ G.neighborFinset v → J.card ≤ d := by
    intro J hJ
    exact (card_le_card hJ).trans hdN.le
  by_cases hI0 : I.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hI0
    have hb0 : ∀ w ∈ G.neighborFinset v, b w = 0 := by
      intro w hw
      by_contra h
      have hmem : w ∈ I := mem_filter.mpr ⟨hw, by omega⟩
      rw [hI0] at hmem
      exact notMem_empty w hmem
    refine ⟨∅, fun _ => (⟨0, by omega⟩ : Fin k), 0, by simp, by simp [star], by simp [Good],
      by simp, by simp, by simp, ?_⟩
    intro J hJ hne
    obtain ⟨w, hw⟩ := hne
    refine ⟨w, hw, ?_⟩
    have h1 := hq w (hJ hw)
    rw [hb0 w (hJ hw)] at h1
    have h2 := hJd J hJ
    simp only [image_empty, card_empty]
    omega
  -- the chosen private vertices
  have ex1 : ∀ w : V, ∃ x, w ∈ I → x ∈ own G v w := by
    intro w
    by_cases hw : w ∈ I
    · have hlt := (mem_filter.mp hw).2
      simp only [b] at hlt
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (own G v w).card by omega)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨v, fun h => (hw h).elim⟩
  choose g1 hg1 using ex1
  have ex2 : ∀ w : V, ∃ x, w ∈ I₂ → (x ∈ own G v w ∧ x ≠ g1 w) := by
    intro w
    by_cases hw : w ∈ I₂
    · have hlt := (mem_filter.mp hw).2
      simp only [b] at hlt
      obtain ⟨p, hp, q, hq', hpq⟩ := Finset.one_lt_card.mp (show 1 < (own G v w).card by omega)
      by_cases hpg : p = g1 w
      · refine ⟨q, fun _ => ⟨hq', fun e => hpq ?_⟩⟩
        rw [hpg, e]
      · exact ⟨p, fun _ => ⟨hp, hpg⟩⟩
    · exact ⟨v, fun h => (hw h).elim⟩
  choose g2 hg2 using ex2
  have hg1inj : ∀ w ∈ I, ∀ w' ∈ I, g1 w = g1 w' → w = w' := by
    intro w hw w' hw' e
    by_contra ne
    exact own_disj (x := g1 w) ((G.mem_neighborFinset _ _).mp (hIN hw)) ne (hg1 w hw)
      (by rw [e]; exact hg1 w' hw')
  have hg2inj : ∀ w ∈ I₂, ∀ w' ∈ I₂, g2 w = g2 w' → w = w' := by
    intro w hw w' hw' e
    by_contra ne
    exact own_disj (x := g2 w) ((G.mem_neighborFinset _ _).mp (hIN (hII₂ hw))) ne
      ((hg2 w hw).1) (by rw [e]; exact (hg2 w' hw').1)
  have hg12 : ∀ w ∈ I₂, ∀ w' ∈ I₂, g1 w ≠ g2 w' := by
    intro w hw w' hw' e
    rcases eq_or_ne w w' with hww | ne
    · rw [← hww] at hw' e
      exact (hg2 w hw').2 e.symm
    · exact own_disj (x := g1 w) ((G.mem_neighborFinset _ _).mp (hIN (hII₂ hw))) ne
        (hg1 w (hII₂ hw)) (by rw [e]; exact (hg2 w' hw').1)
  -- the pairing involution
  let mate : V → V := fun x =>
    if h : ∃ w, w ∈ I₂ ∧ g1 w = x then g2 (Classical.choose h)
    else if h : ∃ w, w ∈ I₂ ∧ g2 w = x then g1 (Classical.choose h) else x
  have hA : ∀ w ∈ I₂, mate (g1 w) = g2 w := by
    intro w hw
    have hex : ∃ w', w' ∈ I₂ ∧ g1 w' = g1 w := ⟨w, hw, rfl⟩
    have hs := Classical.choose_spec hex
    have hch : Classical.choose hex = w :=
      hg1inj (Classical.choose hex) (hII₂ hs.1) w (hII₂ hw) hs.2
    show (if h : ∃ w', w' ∈ I₂ ∧ g1 w' = g1 w then g2 (Classical.choose h) else _) = g2 w
    rw [dite_eq_left hex, hch]
  have hB : ∀ w ∈ I₂, mate (g2 w) = g1 w := by
    intro w hw
    have hn1 : ¬ ∃ w', w' ∈ I₂ ∧ g1 w' = g2 w := fun ⟨w', hw', e⟩ => hg12 w' hw' w hw e
    have hex : ∃ w', w' ∈ I₂ ∧ g2 w' = g2 w := ⟨w, hw, rfl⟩
    have hs := Classical.choose_spec hex
    have hch : Classical.choose hex = w := hg2inj (Classical.choose hex) hs.1 w hw hs.2
    show (if h : ∃ w', w' ∈ I₂ ∧ g1 w' = g2 w then _ else
      if h : ∃ w', w' ∈ I₂ ∧ g2 w' = g2 w then g1 (Classical.choose h) else _) = g1 w
    simp only [dite_eq_right hn1]
    rw [dite_eq_left hex, hch]
  have hC : ∀ x : V, (∀ w ∈ I₂, g1 w ≠ x) → (∀ w ∈ I₂, g2 w ≠ x) → mate x = x := by
    intro x h1 h2
    show (if hx : ∃ w, w ∈ I₂ ∧ g1 w = x then _ else
      if hx : ∃ w, w ∈ I₂ ∧ g2 w = x then _ else x) = x
    have hn1 : ¬ ∃ w, w ∈ I₂ ∧ g1 w = x := fun ⟨w, hw, e⟩ => h1 w hw e
    have hn2 : ¬ ∃ w, w ∈ I₂ ∧ g2 w = x := fun ⟨w, hw, e⟩ => h2 w hw e
    simp only [dite_eq_right hn1, dite_eq_right hn2]
  have hinv : ∀ x, mate (mate x) = x := by
    intro x
    by_cases hA' : x ∈ I₂.image g1
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hA'
      rw [hA w hw, hB w hw]
    by_cases hB' : x ∈ I₂.image g2
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hB'
      rw [hB w hw, hA w hw]
    · have hx1 : ∀ w ∈ I₂, g1 w ≠ x := fun w hw e => hA' (mem_image.mpr ⟨w, hw, e⟩)
      have hx2 : ∀ w ∈ I₂, g2 w ≠ x := fun w hw e => hB' (mem_image.mpr ⟨w, hw, e⟩)
      rw [hC x hx1 hx2, hC x hx1 hx2]
  -- the chosen vertices
  let F : Finset V := (I₂.image g2) ∪ (I.image g1)
  have hFg1 : ∀ w ∈ I, g1 w ∈ F := fun w hw => mem_union_right _ (mem_image.mpr ⟨w, hw, rfl⟩)
  have hFg2 : ∀ w ∈ I₂, g2 w ∈ F := fun w hw => mem_union_left _ (mem_image.mpr ⟨w, hw, rfl⟩)
  have hFown : ∀ x ∈ F, ∃ w, w ∈ G.neighborFinset v ∧ x ∈ own G v w := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      exact ⟨w, hIN (hII₂ hw), (hg2 w hw).1⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      exact ⟨w, hIN hw, hg1 w hw⟩
  have hFN : ∀ x ∈ F, x ∉ G.neighborFinset v := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := hFown x hx
    exact (hout w hw x hxw).1
  have htriF : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj x z → ¬ G.Adj y z := by
    intro x hx y hy z hz hxy hxz
    obtain ⟨w, hw, hxw⟩ := hFown x hx
    exact htri x ((ConnectedComponent.sound (hadj w hw x hxw).reachable).symm.trans (hN w hw)) y z hxy hxz
  have hnonadj : ∀ x ∈ F, ¬ G.Adj x (mate x) := by
    intro x hx
    by_cases hxB : x ∈ I₂.image g2
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hxB
      have hwn := hIN (hII₂ hw)
      rw [hB w hw]
      exact fun adj => htri w (hN w hwn) (g2 w) (g1 w)
        (hadj w hwn _ (hg2 w hw).1) (hadj w hwn _ (hg1 w (hII₂ hw))) adj
    by_cases hxA : x ∈ I₂.image g1
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hxA
      have hwn := hIN (hII₂ hw)
      rw [hA w hw]
      exact fun adj => htri w (hN w hwn) (g1 w) (g2 w)
        (hadj w hwn _ (hg1 w (hII₂ hw))) (hadj w hwn _ (hg2 w hw).1) adj
    · have hxA' : x ∈ I.image g1 := (mem_union.mp hx).resolve_left hxB
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hxA'
      have hwI₂ : w ∉ I₂ := fun h => hxA (mem_image.mpr ⟨w, h, rfl⟩)
      have hx1 : ∀ w' ∈ I₂, g1 w' ≠ g1 w := by
        intro w' hw' e
        have hww : w' = w := hg1inj w' (hII₂ hw') w hw e
        rw [hww] at hw'
        exact hwI₂ hw'
      have hx2 : ∀ w' ∈ I₂, g2 w' ≠ g1 w := by
        intro w' hw' e
        have hx : g2 w' ∈ own G v w' := (hg2 w' hw').1
        have hx' : g2 w' ∈ own G v w := by rw [e]; exact hg1 w hw
        have key : w' ≠ w := fun h => hwI₂ (by rw [← h]; exact hw')
        exact own_disj (x := g2 w') ((G.mem_neighborFinset _ _).mp (hIN (hII₂ hw'))) key hx hx'
      rw [hC (g1 w) hx1 hx2]
      exact G.loopless.irrefl _
  -- the colouring
  let p : ℕ := F.card
  let t : ℕ := min p ((p + 5) / 2)
  have hdisj : p ≤ t ∨ (2 ≤ t ∧ p + 4 ≤ 2 * t) := by
    rcases le_total 5 p with h5 | h5
    · refine Or.inr ⟨?_, ?_⟩
      · have ht : t = (p + 5) / 2 := min_eq_right (by omega)
        have hdm := Nat.div_add_mod (p + 5) 2
        have hmod := Nat.mod_lt (p + 5) (by omega : 0 < 2)
        rw [ht]
        omega
      · have ht : t = (p + 5) / 2 := min_eq_right (by omega)
        have hdm := Nat.div_add_mod (p + 5) 2
        have hmod := Nat.mod_lt (p + 5) (by omega : 0 < 2)
        rw [ht]
        omega
    · refine Or.inl ?_
      show p ≤ min p ((p + 5) / 2)
      rw [min_eq_left (by omega)]
  obtain ⟨c0, hc0, hgood⟩ := conflict_colour mate hinv htriF hnonadj (a := t) hdisj
  have ht1 : 1 ≤ t := by
    obtain ⟨w, hw⟩ := hI0
    have hp : 0 < p := Finset.card_pos.mpr ⟨g1 w, hFg1 w hw⟩
    exact le_min (by omega) (by omega)
  have htp : t ≤ F.card := min_le_left _ _
  have ht2 : 2 * t ≤ F.card + 5 :=
    le_trans (Nat.mul_le_mul_left 2 (min_le_right p ((p + 5) / 2)))
      (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  have hcI : I.card ≤ d := le_trans (card_filter_le _ _) hdN.le
  have hp2d : F.card ≤ 2 * d := by
    have h1 : F.card ≤ (I₂.image g2).card + (I.image g1).card := card_union_le _ _
    have h2 : (I₂.image g2).card ≤ I₂.card := card_image_le
    have h3 : (I.image g1).card ≤ I.card := card_image_le
    have h4 : I₂.card ≤ d := le_trans (card_filter_le _ _) hdN.le
    omega
  have hsq : 5 * d ≤ d * d := by
    have h := Nat.mul_le_mul_left d lo
    rw [Nat.mul_comm d 5] at h
    exact h
  have hd2 : 2 * d * d = 2 * (d * d) := Nat.mul_assoc 2 d d
  -- the edge colouring
  let col : Sym2 V → ℕ := fun e => ∑ x ∈ F.filter (fun x => x ∈ e), c0 x
  have hcolb : ∀ e, col e < k := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : F.filter (fun x => x ∈ s(a, b)) ⊆ {a, b} := by
        intro x hx
        rcases Sym2.mem_iff.mp (mem_filter.mp hx).2 with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
      have hc : (F.filter (fun x => x ∈ s(a, b))).card ≤ 1 + 1 :=
        (card_le_card hsub).trans
          ((card_insert_le a {b}).trans (le_of_eq (by rw [card_singleton])))
      have hs : (∑ x ∈ F.filter (fun x => x ∈ s(a, b)), c0 x) ≤
          ((F.filter (fun x => x ∈ s(a, b))).card) * max 1 t := by
        have h1 := sum_le_sum (s := F.filter (fun x => x ∈ s(a, b))) (f := c0)
          (g := fun _ => max 1 t) (fun x _ => le_of_lt (hc0 x))
        simpa [sum_const, nsmul_eq_mul] using h1
      have htd : t ≤ d + 2 := by
        have h1 : t ≤ (p + 5) / 2 := min_le_right p ((p + 5) / 2)
        have h2 : p ≤ 2 * d := hp2d
        omega
      have hm : max 1 t = t := max_eq_right ht1
      rw [hm] at hs
      have hs2 : ((F.filter (fun x => x ∈ s(a, b))).card) * t ≤ 2 * (d + 2) :=
        Nat.mul_le_mul hc htd
      show (∑ x ∈ F.filter (fun x => x ∈ s(a, b)), c0 x) < k
      omega
  let c : Sym2 V → Fin k := fun e => ⟨col e, hcolb e⟩
  have hceq : ∀ e e' : Sym2 V, c e = c e' → col e = col e' := by
    intro e e' h
    exact congrArg Fin.val (Fin.val_injective (show (c e).val = (c e').val by simpa [c] using h))
  have hcol1 : ∀ w ∈ I, col (s(w, g1 w)) = c0 (g1 w) := by
    intro w hw
    have hfilt : F.filter (fun x => x ∈ s(w, g1 w)) = {g1 w} := by
      ext x
      constructor
      · intro hxf
        have hxF := (mem_filter.mp hxf).1
        have hxe := (mem_filter.mp hxf).2
        rcases Sym2.mem_iff.mp hxe with h | h
        · exact absurd (show w ∈ F by rw [← h]; exact hxF) (fun hf => hFN w hf (hIN hw))
        · subst h
          exact mem_singleton_self _
      · intro hx
        rw [mem_singleton.mp hx]
        exact mem_filter.mpr ⟨hFg1 w hw, Sym2.mem_mk_right _ _⟩
    show (∑ x ∈ F.filter (fun x => x ∈ s(w, g1 w)), c0 x) = c0 (g1 w)
    rw [hfilt, sum_singleton]
  have hcol2 : ∀ w ∈ I₂, col (s(w, g2 w)) = c0 (g2 w) := by
    intro w hw
    have hfilt : F.filter (fun x => x ∈ s(w, g2 w)) = {g2 w} := by
      ext x
      constructor
      · intro hxf
        have hxF := (mem_filter.mp hxf).1
        have hxe := (mem_filter.mp hxf).2
        rcases Sym2.mem_iff.mp hxe with h | h
        · have hwF : w ∈ F := by rw [← h]; exact hxF
          exact absurd hwF (fun hf => hFN w hf (hIN (hII₂ hw)))
        · subst h
          exact mem_singleton_self _
      · intro hx
        rw [mem_singleton.mp hx]
        exact mem_filter.mpr ⟨hFg2 w hw, Sym2.mem_mk_right _ _⟩
    show (∑ x ∈ F.filter (fun x => x ∈ s(w, g2 w)), c0 x) = c0 (g2 w)
    rw [hfilt, sum_singleton]
  let P : Finset (Sym2 V) := (I.image fun w => s(w, g1 w)) ∪ (I₂.image fun w => s(w, g2 w))
  have hmemP1 : ∀ w ∈ I, s(w, g1 w) ∈ P := fun w hw => mem_union_left _ (mem_image.mpr ⟨w, hw, rfl⟩)
  have hmemP2 : ∀ w ∈ I₂, s(w, g2 w) ∈ P := fun w hw => mem_union_right _ (mem_image.mpr ⟨w, hw, rfl⟩)
  have hshape : ∀ e ∈ P, (∃ w, w ∈ I ∧ e = s(w, g1 w)) ∨ (∃ w, w ∈ I₂ ∧ e = s(w, g2 w)) := by
    intro e he
    rcases mem_union.mp he with h | h
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      exact Or.inl ⟨w, hw, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      exact Or.inr ⟨w, hw, rfl⟩
  have hinj1 : ∀ w ∈ I, ∀ w' ∈ I, s(w, g1 w) = s(w', g1 w') → w = w' := by
    intro w hw w' hw' e
    have hm : w' ∈ s(w, g1 w) := by rw [e]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hm with h | h
    · exact h.symm
    · exact absurd (show g1 w ∈ G.neighborFinset v by rw [← h]; exact hIN hw')
        (hout w (hIN hw) _ (hg1 w hw)).1
  have hinj2 : ∀ w ∈ I₂, ∀ w' ∈ I₂, s(w, g2 w) = s(w', g2 w') → w = w' := by
    intro w hw w' hw' e
    have hm : w' ∈ s(w, g2 w) := by rw [e]; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hm with h | h
    · exact h.symm
    · exact absurd (show g2 w ∈ G.neighborFinset v by rw [← h]; exact hIN (hII₂ hw'))
        (hout w (hIN (hII₂ hw)) _ (hg2 w hw).1).1
  have hdis : ∀ e ∈ I.image fun w => s(w, g1 w), e ∉ I₂.image fun w => s(w, g2 w) := by
    intro e he he'
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    obtain ⟨w', hw', hE⟩ := mem_image.mp he'
    have hm : g1 w ∈ s(w', g2 w') := by rw [hE]; exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp hm with h | h
    · exact absurd (show g1 w ∈ G.neighborFinset v by rw [h]; exact hIN (hII₂ hw'))
        (hout w (hIN hw) _ (hg1 w hw)).1
    · have hww : w = w' := by
        by_contra ne
        exact own_disj (x := g1 w) ((G.mem_neighborFinset _ _).mp (hIN hw)) ne (hg1 w hw)
          (by rw [h]; exact (hg2 w' hw').1)
      rw [← hww] at hw' h
      exact (hg2 w hw').2 h.symm
  have hPcard : P.card = I.card + I₂.card := by
    show ((I.image fun w => s(w, g1 w)) ∪ (I₂.image fun w => s(w, g2 w))).card = I.card + I₂.card
    rw [card_union_of_disjoint (disjoint_left.mpr hdis), card_image_of_injOn hinj1,
      card_image_of_injOn hinj2]
  have hFc : F.card = I₂.card + I.card := by
    have hdis' : ∀ x ∈ I₂.image g2, x ∉ I.image g1 := by
      intro x hx hx'
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      obtain ⟨w', hw', hE⟩ := mem_image.mp hx'
      rcases eq_or_ne w w' with hww | ne
      · rw [← hww] at hE
        exact absurd hE.symm (hg2 w hw).2
      · exact own_disj (x := g2 w) ((G.mem_neighborFinset _ _).mp (hIN (hII₂ hw))) ne
          ((hg2 w hw).1) (by rw [← hE]; exact hg1 w' hw')
    show ((I₂.image g2) ∪ (I.image g1)).card = I₂.card + I.card
    rw [card_union_of_disjoint (disjoint_left.mpr hdis'), card_image_of_injOn hg2inj,
      card_image_of_injOn hg1inj]
  have hmatch : ∀ x, (star P x).card ≤ 2 := by
    intro x
    have h1 : ((I.image fun w => s(w, g1 w)).filter fun e => x ∈ e).card ≤ 1 :=
      star_image_le_one hIN (fun w hw => (hout w (hIN hw) _ (hg1 w hw)).1) hg1inj x
    have h2 : ((I₂.image fun w => s(w, g2 w)).filter fun e => x ∈ e).card ≤ 1 :=
      star_image_le_one (hII₂.trans hIN)
        (fun w hw => (hout w (hIN (hII₂ hw)) _ (hg2 w hw).1).1) hg2inj x
    have hs : star P x = (I.image fun w => s(w, g1 w)).filter (fun e => x ∈ e) ∪
        (I₂.image fun w => s(w, g2 w)).filter (fun e => x ∈ e) := by
      show ((I.image fun w => s(w, g1 w)) ∪ (I₂.image fun w => s(w, g2 w))).filter
          (fun e => x ∈ e) = (I.image fun w => s(w, g1 w)).filter (fun e => x ∈ e) ∪
        (I₂.image fun w => s(w, g2 w)).filter (fun e => x ∈ e)
      rw [filter_union]
    rw [hs]
    exact (card_union_le _ _).trans (add_le_add h1 h2)
  have hnear : ∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x) := by
    intro e he
    obtain ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ := hshape e he
    · exact ⟨w, g1 w, (G.mem_neighborFinset _ _).mp (hIN hw), (mem_sdiff.mp (hg1 w hw)).1, rfl⟩
    · exact ⟨w, g2 w, (G.mem_neighborFinset _ _).mp (hIN (hII₂ hw)),
        (mem_sdiff.mp (hg2 w hw).1).1, rfl⟩
  -- two differently rooted edges whose chosen ends share a colour
  have indep : ∀ w ∈ G.neighborFinset v, ∀ w' ∈ G.neighborFinset v, ∀ x ∈ F, ∀ x' ∈ F,
      x ∈ own G v w → x' ∈ own G v w' → w ≠ w' → c0 x = c0 x' →
      G.StronglyIndependent (s(w, x)) (s(w', x')) := by
    intro w hw w' hw' x hx x' hx' hxown hx'own wne hcol
    have hxne : x ≠ x' := fun e =>
      (own_disj (x := x) ((G.mem_neighborFinset _ _).mp hw) wne hxown (by rw [e]; exact hx'own)).elim
    have hnn := (hgood x hx x' hx' hxne hcol).1
    have hxn := (hout w hw x hxown).1
    have hx'n := (hout w' hw' x' hx'own).1
    intro u hu z hz
    rcases Sym2.mem_iff.mp hu with hu | hu <;> rcases Sym2.mem_iff.mp hz with hz | hz
    · rw [hu, hz]
      exact ⟨wne, fun adj =>
        htri v cv w w' ((G.mem_neighborFinset _ _).mp hw) ((G.mem_neighborFinset _ _).mp hw') adj⟩
    · rw [hu, hz]
      exact ⟨fun e => hx'n (by rw [← e]; exact hw), fun adj => own_nonadj hx'own hw wne adj.symm⟩
    · rw [hu, hz]
      exact ⟨fun e => hxn (by rw [e]; exact hw'), fun adj => own_nonadj hxown hw' (Ne.symm wne) adj⟩
    · rw [hu, hz]
      exact ⟨hxne, hnn⟩
  have hGood : Good G P c := by
    intro e he f hf hef hcol
    obtain ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ := hshape e he
    · obtain ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩ := hshape f hf
      · by_cases hww : w = w'
        · exact absurd (by rw [hww]) hef
        · have hc1 : c0 (g1 w) = c0 (g1 w') :=
            by rw [← hcol1 w hw, ← hcol1 w' hw']; exact hceq _ _ hcol
          exact indep w (hIN hw) w' (hIN hw') _ (hFg1 w hw) _ (hFg1 w' hw') (hg1 w hw) (hg1 w' hw')
            hww hc1
      · by_cases hww : w = w'
        · rw [← hww] at hw' hcol
          have hwI₂ : w ∈ I₂ := hw'
          have hc1 : c0 (g1 w) = c0 (g2 w) :=
            by rw [← hcol1 w (hII₂ hwI₂), ← hcol2 w hwI₂]; exact hceq _ _ hcol
          exact absurd (hB w hwI₂) (hgood _ (hFg2 w hwI₂) _ (hFg1 w (hII₂ hwI₂))
            (hg2 w hwI₂).2 hc1.symm).2
        · have hc1 : c0 (g1 w) = c0 (g2 w') :=
            by rw [← hcol1 w hw, ← hcol2 w' hw']; exact hceq _ _ hcol
          exact indep w (hIN hw) w' (hIN (hII₂ hw')) _ (hFg1 w hw) _ (hFg2 w' hw')
            (hg1 w hw) (hg2 w' hw').1 hww hc1
    · obtain ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩ := hshape f hf
      · by_cases hww : w = w'
        · rw [← hww] at hw' hcol
          have hwI : w ∈ I := hw'
          have hc1 : c0 (g1 w) = c0 (g2 w) :=
            by rw [← hcol1 w hwI, ← hcol2 w hw]; exact hceq _ _ hcol.symm
          exact absurd (hB w hw) (hgood _ (hFg2 w hw) _ (hFg1 w (hII₂ hw)) (hg2 w hw).2 hc1.symm).2
        · have hc1 : c0 (g2 w) = c0 (g1 w') :=
            by rw [← hcol2 w hw, ← hcol1 w' hw']; exact hceq _ _ hcol
          exact indep w (hIN (hII₂ hw)) w' (hIN hw') _ (hFg2 w hw) _ (hFg1 w' hw')
            (hg2 w hw).1 (hg1 w' hw') hww hc1
      · by_cases hww : w = w'
        · exact absurd (by rw [hww]) hef
        · have hc1 : c0 (g2 w) = c0 (g2 w') :=
            by rw [← hcol2 w hw, ← hcol2 w' hw']; exact hceq _ _ hcol
          exact indep w (hIN (hII₂ hw)) w' (hIN (hII₂ hw')) _ (hFg2 w hw) _ (hFg2 w' hw')
            (hg2 w hw).1 (hg2 w' hw').1 hww hc1
  -- the number of colours used on P
  have himg : (P.image c).card ≤ t := by
    have htk : t ≤ k := by omega
    have hk' : max 1 t ≤ k := by
      have hm : max 1 t = t := max_eq_right ht1
      rw [hm]
      omega
    have hsub : P.image c ⊆ (univ : Finset (Fin (max 1 t))).image (fun q : Fin (max 1 t) =>
        Fin.castLE hk' q) := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      obtain ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ := hshape e he
      · refine mem_image.mpr ⟨⟨c0 (g1 w), hc0 (g1 w)⟩, mem_univ _, ?_⟩
        apply Fin.val_injective
        show c0 (g1 w) = col s(w, g1 w)
        rw [hcol1 w hw]
      · refine mem_image.mpr ⟨⟨c0 (g2 w), hc0 (g2 w)⟩, mem_univ _, ?_⟩
        apply Fin.val_injective
        show c0 (g2 w) = col s(w, g2 w)
        rw [hcol2 w hw]
    have hc : (P.image c).card ≤ (univ : Finset (Fin (max 1 t))).card :=
      le_trans (card_le_card hsub) card_image_le
    rw [card_univ, Fintype.card_fin] at hc
    have hm : max 1 t = t := max_eq_right ht1
    rwa [hm] at hc
  -- the savings condition
  have hsav : ∀ J ⊆ G.neighborFinset v, J.Nonempty →
      ∃ w ∈ J, J.card + (P.image c).card ≤ 1 + 1 + P.card + (shared G v w).card := by
    intro J hJ hne
    obtain ⟨w, hw, hmin⟩ := exists_min_image J b hne
    refine ⟨w, hw, ?_⟩
    have hqc := hq w (hJ hw)
    have hJc := hJd J hJ
    have hc2c : I₂.card ≤ I.card := card_le_card hII₂
    by_cases hb0 : b w = 0
    · omega
    by_cases hb1 : b w = 1
    · have hJI : J ⊆ I := fun w' hw' => mem_filter.mpr ⟨hJ hw', by have := hmin w' hw'; omega⟩
      have hcJ : J.card ≤ I.card := card_le_card hJI
      omega
    · have hJI : J ⊆ I₂ := fun w' hw' => mem_filter.mpr ⟨hJ hw', by have := hmin w' hw'; omega⟩
      have hcJ : J.card ≤ I₂.card := card_le_card hJI
      omega
  exact ⟨P, c, t, hnear, hmatch, hGood, by omega, by omega, himg, hsav⟩

end Erdos149

end
