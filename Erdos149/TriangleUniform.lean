module

public import Erdos149.Triangle
public import Erdos149.Colour
public import Erdos149.SquareUniform

/-!
# TriangleUniform (Erdős Problem #149)

`d`-regular components with a triangle, for every `d ≥ 8`: `fan_bound2`, `select_all`,
`triangle_lists_uniform`, `spoke_complete_thm3` and `triangle_component_uniform`.

With `k = 2d² - 2d - 6` a wing is light as soon as three colours are saved on its remote conflicts
(`limit - 3 + 3(d - 2) = k`), and three light wings are enough (`limit + 3(d - 2) - 3 = k`). The
saving comes from a *semi-tight* triangle vertex, one whose wings all have at least `limit - 2`
remote conflicts: its outside neighbours are pairwise non-adjacent, each has `d - 3` fresh branch
vertices, and one precoloured remote edge per outside neighbour (`d - 2` edges, at most `d - 5`
colours by `Colour.colour_deg`) is seen by every wing of the vertex.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k : ℕ} {a x : V} {T : Finset V}

/-! ### Arithmetic -/

/-- For `d ≥ 8`: `(d - 3) m ≤ (d - 2)(d - 1)` implies `m < (d - 5)(d - 4)`. -/
lemma poly_select {d m : ℕ} (hd : 8 ≤ d) (hm : (d-3) * m ≤ (d-2) * (d-1)) :
    m < (d-5)*(d-5+1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = 8 + e := ⟨d - 8, by omega⟩
  rw [show (8 + e - 3 : ℕ) = e + 5 by omega, show (8 + e - 2 : ℕ) = e + 6 by omega,
    show (8 + e - 1 : ℕ) = e + 7 by omega] at hm
  rw [show (8 + e - 5 : ℕ) = e + 3 by omega]
  by_contra hcon
  have hmz : ((e+5:ℕ):ℤ) * (m:ℤ) ≤ ((e+6:ℕ):ℤ) * ((e+7:ℕ):ℤ) := by push_cast; exact_mod_cast hm
  have hp : ((e+5:ℕ):ℤ) * (((e+3:ℕ):ℤ) * (((e+3:ℕ):ℤ) + 1)) ≤ ((e+5:ℕ):ℤ) * (m:ℤ) := by
    have h' : (e+5) * ((e+3) * ((e+3) + 1)) ≤ (e+5) * m :=
      Nat.mul_le_mul_left _ (not_lt.mp hcon)
    push_cast
    exact_mod_cast h'
  push_cast at hp
  push_cast at hmz
  nlinarith [sq_nonneg (e:ℤ), mul_nonneg (sq_nonneg (e:ℤ)) (show 0 ≤ (e:ℤ) by omega)]

/-- For `d ≥ 8`: `limit d - 3 + 3(d - 2) = 2d² - 2d - 6`. -/
lemma fan_budget {d : ℕ} (lo : 8 ≤ d) : limit d - 3 + 3*(d-2) = 2*d*d - 2*d - 6 := by
  have hA : 3 ≤ (d-3)*(d-1) + (d-1)*d :=
    le_trans (by decide : (3:ℕ) ≤ 5*7) (le_trans
      (Nat.mul_le_mul (show 5 ≤ d-3 by omega) (show 7 ≤ d-1 by omega)) (Nat.le_add_right _ _))
  have hB : (2:ℕ)*d + 6 ≤ 2*d*d := by nlinarith
  have key : (((limit d - 3 + 3*(d-2) : ℕ)) : ℤ) = ((2*d*d - 2*d - 6 : ℕ) : ℤ) := by
    unfold limit
    rw [Nat.sub_sub]
    rw [Nat.cast_sub hB, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 2 ≤ d by omega),
      Nat.cast_sub hA]
    push_cast
    rw [Nat.cast_sub (show 3 ≤ d by omega), Nat.cast_sub (show 1 ≤ d by omega)]
    push_cast
    nlinarith
  exact_mod_cast key

/-- For `d ≥ 8`: `limit d + 3(d - 2) - 3 = 2d² - 2d - 6`. -/
lemma fan_budget2 {d : ℕ} (lo : 8 ≤ d) : limit d + 3*(d-2) - 3 = 2*d*d - 2*d - 6 := by
  have h := fan_budget lo
  have hA : 3 ≤ (d-3)*(d-1) + (d-1)*d :=
    le_trans (by decide : (3:ℕ) ≤ 5*7) (le_trans
      (Nat.mul_le_mul (show 5 ≤ d-3 by omega) (show 7 ≤ d-1 by omega)) (Nat.le_add_right _ _))
  unfold limit at h ⊢
  omega

/-! ### The semi-tight fan -/

/-- **The semi-tight fan.** `Fan.fan_bound` two units looser: if a wing has at least `limit - 2`
remote conflicts, then at least `d - 3` of its branch vertices are fresh, every branch vertex lies
outside `T ∪ outside(a)`, and no two outside neighbours of `a` are adjacent. -/
theorem fan_bound2 (H : Fan C d T) (ha : a ∈ T) (hx : x ∈ outside G T a)
    (semi : limit d - 2 ≤ (blocked G (remote C T) s(a,x)).card) :
    d - 3 ≤ (fresh C T a x d).card ∧
    (∀ y ∈ branch G a x, y ∉ T ∧ y ∉ outside G T a) ∧
    (∀ x' ∈ outside G T a, x' ≠ x → ¬ G.Adj x x') := by
  let E := remote C T
  have semi' : (d-3)*(d-1) + (d-1)*d - 2 ≤ (blocked G E s(a,x)).card := semi
  let A := (outside G T a).erase x
  let U := A.biUnion (star E)
  let B := branch G a x
  let F := residual C T a x
  have ax := (outer hx).1
  have asz : A.card = d-3 := by
    unfold A; rw [card_erase_of_mem hx,outside_size H ha]; omega
  have bsz : B.card = d-1 := branch_size ax
    (H.reg _ ((ConnectedComponent.sound ax.symm.reachable).trans (H.ct _ ha)))
  have ub : U.card ≤ (d-3)*(d-1) := by
    rw [← asz]
    apply card_biUnion_le_card_mul
    intro z hz
    exact star_miss H.hd rem_sub (outer (mem_erase.mp hz).2).1.symm
      (fun h => away ha _ h (by simp))
  have cov : blocked G E s(a,x) ⊆ U ∪ B.biUnion (star F) := by
    intro e he
    obtain ⟨z,hz,ez⟩ := mem_biUnion.mp (cover (show E ⊆ G.edgeFinset from rem_sub) a x he)
    obtain ⟨ee,ze⟩ := mem_filter.mp ez
    by_cases eu : e ∈ U
    · exact mem_union_left _ eu
    rcases mem_union.mp hz with za|zb
    · have zt : z ∉ T := fun h => away h _ ee ze
      exact (eu (mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨(mem_erase.mp za).1,
        mem_sdiff.mpr ⟨(mem_erase.mp za).2,zt⟩⟩,ez⟩)).elim
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,zb,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ee,eu⟩,ze⟩⟩)
  have fsub : F ⊆ G.edgeFinset := sdiff_subset.trans rem_sub
  have cap (y) : (star F y).card ≤ d := (card_le_card (star_sub fsub y)).trans (by
    rw [card_incidenceFinset_eq_degree]; exact (G.degree_le_maxDegree y).trans H.hd)
  have total := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add ub
    (show (B.biUnion (star F)).card ≤ ∑ y ∈ B, (star F y).card from card_biUnion_le)))
  have point (y) (_ : y ∈ B) :
      (star F y).card + 1 ≤ d + (if (star F y).card = d then 1 else 0) := by
    have := cap y
    split <;> omega
  have t := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,bsz] at t
  change (∑ y ∈ B, (star F y).card) + (d-1) ≤ (d-1)*d + (fresh C T a x d).card at t
  -- every branch vertex carries a residual edge
  have nz (y) (hy : y ∈ B) : (star F y).Nonempty := by
    by_contra empty
    have zero := not_nonempty_iff_eq_empty.mp empty
    have sm : (B.biUnion (star F)).card ≤ (d-1-1)*d := by
      have inc : B.biUnion (star F) ⊆ (B.erase y).biUnion (star F) := by
        intro e he
        obtain ⟨u,hu,eu⟩ := mem_biUnion.mp he
        by_cases uy : u = y
        · rw [uy,zero] at eu; contradiction
        exact mem_biUnion.mpr ⟨u,mem_erase.mpr ⟨uy,hu⟩,eu⟩
      have h := (card_le_card inc).trans (stars_bound fsub H.hd _)
      rwa [card_erase_of_mem hy,bsz] at h
    have h := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add ub sm))
    rw [show (d-1-1)*d = (d-1)*d - d by rw [Nat.sub_mul,one_mul]] at h
    have pos : d ≤ (d-1)*d := Nat.le_mul_of_pos_left d (by have := H.lo; omega)
    have hs := semi'
    have hd := H.lo
    omega
  have fresh_lb : d - 3 ≤ (fresh C T a x d).card := by
    have hs := semi'
    have hd := H.lo
    have ub' := ub
    have hle : (B.biUnion (star F)).card ≤ ∑ y ∈ B, (star F y).card := card_biUnion_le
    omega
  refine ⟨fresh_lb,?_,?_⟩
  · intro y hy
    obtain ⟨e,he⟩ := nz y hy
    obtain ⟨ef,ye⟩ := mem_filter.mp he
    obtain ⟨ee,eu⟩ := mem_sdiff.mp ef
    exact ⟨fun h => away h e ee ye,fun h => eu (mem_biUnion.mpr
      ⟨y,mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_erase.mp hy).2).ne.symm,h⟩,
        mem_filter.mpr ⟨ee,ye⟩⟩)⟩
  · intro x' hx' xne adj
    have hy : x' ∈ B :=
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx').2 (by rw [e]; exact ha),
        (G.mem_neighborFinset _ _).mpr adj⟩
    obtain ⟨e,he⟩ := nz x' hy
    obtain ⟨ef,ye⟩ := mem_filter.mp he
    obtain ⟨ee,eu⟩ := mem_sdiff.mp ef
    exact eu (mem_biUnion.mpr ⟨x',mem_erase.mpr ⟨xne,hx'⟩,mem_filter.mpr ⟨ee,ye⟩⟩)

/-! ### One precoloured edge per outside neighbour -/

/-- **`select_all`.** At a semi-tight triangle vertex (every wing has at least `limit - 2` remote
conflicts) there is a precoloured set `P` of `d - 2` remote edges, one at each outside neighbour,
properly coloured with at most `d - 5` colours, that conflicts with every wing of the vertex. -/
theorem select_all (H : Fan C d T) (ha : a ∈ T) (lo : 8 ≤ d) (hk : d - 5 ≤ k)
    (semi : ∀ y ∈ outside G T a, limit d - 2 ≤ (blocked G (remote C T) s(a,y)).card) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k),
      P ⊆ remote C T ∧ (∀ z, (star P z).card ≤ 1) ∧ Good G P c ∧
      P.card = d-2 ∧ (P.image c).card ≤ d-5 ∧
      ∀ y ∈ outside G T a, P ⊆ blocked G (remote C T) s(a,y) := by
  let I := outside G T a
  let W := fun y => fresh C T a y d
  have info (i) (hi : i ∈ I) := fan_bound2 H ha hi (semi i hi)
  have link (i) (_ : i ∈ I) (y) (hy : y ∈ W i) : G.Adj i y :=
    (G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_filter.mp hy).1).2
  have dis : (I : Set V).PairwiseDisjoint W := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun y yi yj => private_fresh H ha hi yi hj ne (link j hj y yj).symm
  have indep (i) (hi : i ∈ I) (j) (hj : j ∈ I) : ¬ G.Adj i j := by
    intro ij
    have ja : j ≠ a := fun e => (outer hj).2 (e.symm ▸ ha)
    exact ((info i hi).2.1 j (mem_erase.mpr ⟨ja,(G.mem_neighborFinset _ _).mpr ij⟩)).2 hj
  have sizes : ∀ i ∈ I, d-3 ≤ (W i).card := fun i hi => (info i hi).1
  have inside : ∀ i ∈ I, W i ⊆ branch G a i := fun i _ => filter_subset _ _
  have priv : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ y ∈ W i, ¬ G.Adj y j := by
    intro i hi j hj ne y hy
    exact private_fresh H ha hi hy hj (fun e => ne (e ▸ rfl))
  have subI : I ⊆ G.neighborFinset a := fun i hi => (mem_sdiff.mp hi).1
  obtain ⟨g, ok, mass'⟩ := few_edges (d := d) (m := d-3) H.hd subI sizes (by omega) inside priv indep
  have hm : (d-3) * mass G I g ≤ (d-2) * (d-1) := by
    rw [outside_size H ha] at mass'
    exact mass'
  obtain ⟨b, hb⟩ := colour_deg (a := d-5) (by omega) (Or.inr (poly_select lo hm))
  let e : Fin (d-5) → Fin k := Fin.castLE hk
  let col : V → Fin k := fun z => e (b z)
  have proper : ∀ i ∈ I, ∀ j ∈ I, col i = col j → ¬ G.Adj (g i) (g j) := fun i hi j hj eq =>
    hb i hi j hj (Fin.castLE_injective hk eq)
  obtain ⟨P, c, eqP, _, ma, valid, pn, pc⟩ := paint_core (f := g) (v := a) indep
    (fun i hi => (mem_sdiff.mp hi).1) (fun i hi => inside i hi (ok i hi))
    (fun i hi j hj ne => priv i hi j hj ne (g i) (ok i hi)) col proper
  have inc : P ⊆ remote C T := by
    rw [eqP]
    intro e0 he0
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he0
    have ai := (outer hi).1
    refine mem_filter.mpr ⟨local_adj ((ConnectedComponent.sound ai.symm.reachable).trans (H.ct a ha))
      (link i hi _ (ok i hi)),?_⟩
    intro b0 hb0 h
    rcases Sym2.mem_iff.mp h with rfl|rfl
    · exact (outer hi).2 hb0
    exact ((info i hi).2.1 (g i) (inside i hi (ok i hi))).1 hb0
  have one : ((univ : Finset (Fin (d-5))).image e).card ≤ d-5 := by
    rw [card_image_of_injOn (fun p _ q _ h => Fin.castLE_injective hk h)]; simp
  refine ⟨P, c, inc, ma, valid, ?_, (pc.trans ((card_le_card ?_).trans one)), ?_⟩
  · rw [pn]; exact outside_size H ha
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨b i, mem_univ _, rfl⟩
  · intro y hy e0 he0
    refine mem_blocked.mpr ⟨inc he0,fun h => away ha _ (inc he0) (by rw [h]; simp),?_⟩
    rw [eqP] at he0
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he0
    exact fun h => (h a (by simp) i (by simp)).2 (outer hi).1

/-! ### Three light wings -/

/-- **The remote colouring with three light wings.** For `d ≥ 8` and `k = 2d² - 2d - 6`: the remote
edges of a triangle have a good colouring after which three wings are light: a light wing `e`
satisfies `|col(blocked e)| + 3(d - 2) ≤ k`. -/
theorem triangle_lists_uniform (H : Fan C d T) (lo : 8 ≤ d) (hk : k = 2*d*d - 2*d - 6) :
    ∃ c : Sym2 V → Fin k, Good G (remote C T) c ∧
      ∃ L ⊆ wings G T, 3 ≤ L.card ∧ ∀ e ∈ L,
        ((blocked G (remote C T) e).image c).card + 3*(d-2) ≤ k := by
  have room : (2*d-3)*d + 1 < k := by rw [hk]; exact budget_room lo
  have hlo : 2 ≤ d := by omega
  have fb : limit d - 3 + 3*(d-2) = k := by rw [hk]; exact fan_budget lo
  have hk3 : 3 ≤ k := by rw [hk]; have := budget_ge lo; omega
  by_cases ex : ∃ b ∈ T, ∀ y ∈ outside G T b, limit d - 2 ≤ (blocked G (remote C T) s(b,y)).card
  · obtain ⟨b, hb, tight⟩ := ex
    obtain ⟨P, c₀, inc, ma, valid, pn, pc, see⟩ :=
      select_all (k := k) H hb lo (by rw [hk]; have := budget_ge lo; omega) tight
    obtain ⟨c, hc, stay⟩ := order_extend H.hd hlo room rem_sub
      (rooted (H.ct b hb) (filter_subset _ _) (away hb)) inc ma valid
    have inj : Set.InjOn (fun y => s(b,y)) (outside G T b) := by
      intro y hy z hz e
      change s(b,y) = s(b,z) at e
      have h : y ∈ s(b,z) := by rw [← e]; simp
      exact (Sym2.mem_iff.mp h).resolve_left (outer hy).1.ne.symm
    refine ⟨c, hc, (outside G T b).image (fun y => s(b,y)), ?_, ?_, ?_⟩
    · intro e0 he0
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he0
      exact mem_biUnion.mpr ⟨b,hb,mem_image.mpr ⟨y,hy,rfl⟩⟩
    · rw [card_image_of_injOn inj, outside_size H hb]; omega
    · intro e0 he0
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he0
      have h := saved inc c _ (see y hy)
      rw [show P.image c = P.image c₀ from image_congr stay] at h
      have cap := (fan_bound H hb hy).1
      rw [pn] at h
      omega
  · push Not at ex
    obtain ⟨p,q,r,hpq,hpr,hqr,hT⟩ := card_eq_three.mp H.sz
    have hpT : p ∈ T := by rw [hT]; simp
    have hqT : q ∈ T := by rw [hT]; simp
    have hrT : r ∈ T := by rw [hT]; simp
    have light : ∀ b ∈ T, ∃ y ∈ outside G T b,
        (blocked G (remote C T) s(b,y)).card + 3 ≤ limit d := by
      intro b hb
      obtain ⟨y, hy, hlt⟩ := ex b hb
      exact ⟨y, hy, by omega⟩
    choose y hyo hlt using light
    let yv : V → V := fun b => if hb : b ∈ T then y b hb else b
    have hyo' (b : V) (hb : b ∈ T) : yv b ∈ outside G T b := by
      simp only [yv, dite_eq_left hb]; exact hyo b hb
    have hlt' (b : V) (hb : b ∈ T) :
        (blocked G (remote C T) s(b, yv b)).card + 3 ≤ limit d := by
      simp only [yv, dite_eq_left hb]; exact hlt b hb
    have sub : remote C T ⊆ localEdges C := filter_subset _ _
    have cp : G.connectedComponentMk p = C := H.ct p hpT
    have awp : ∀ e ∈ remote C T, p ∉ e := away hpT
    obtain ⟨c, hc, _⟩ := order_extend (P := ∅) (c := fun _ => (⟨0, by omega⟩ : Fin k))
      H.hd hlo room rem_sub (rooted cp sub awp)
      (empty_subset _) (by simp [star]) (by simp [Good])
    have hmem (b : V) (hb : b ∈ T) : s(b, yv b) ∈ wings G T :=
      wing_mem.mpr ⟨b, hb, yv b, hyo' b hb, rfl⟩
    have hne (u : V) (v : V) (hu : u ∈ T) (hv : v ∈ T) (uv : u ≠ v) : s(u, yv u) ≠ s(v, yv v) := by
      intro e
      have h : u ∈ s(v, yv v) := by rw [← e]; simp
      rcases Sym2.mem_iff.mp h with h1 | h2
      · exact uv h1
      exact (outer (hyo' v hv)).2 (h2 ▸ hu)
    have bound (b : V) (hb : b ∈ T) (e1 : Sym2 V) (he1 : e1 = s(b, yv b)) :
        ((blocked G (remote C T) e1).image c).card + 3*(d-2) ≤ k := by
      rw [he1]
      have hcap : (blocked G (remote C T) s(b, yv b)).card + 3 ≤ limit d := hlt' b hb
      have hle : ((blocked G (remote C T) s(b, yv b)).image c).card ≤
          (blocked G (remote C T) s(b, yv b)).card := card_image_le
      omega
    refine ⟨c, hc, {s(p, yv p), s(q, yv q), s(r, yv r)}, ?_, ?_, ?_⟩
    · intro e0 he0
      simp only [mem_insert, mem_singleton] at he0
      rcases he0 with h | h | h
      · rw [h]; exact hmem p hpT
      · rw [h]; exact hmem q hqT
      · rw [h]; exact hmem r hrT
    · exact le_of_eq (card_eq_three.mpr ⟨s(p, yv p), s(q, yv q), s(r, yv r), hne p q hpT hqT hpq,
        hne p r hpT hrT hpr, hne q r hqT hrT hqr, rfl⟩).symm
    · intro e0 he0
      simp only [mem_insert, mem_singleton] at he0
      rcases he0 with h | h | h
      · rw [h]; exact bound p hpT _ rfl
      · rw [h]; exact bound q hqT _ rfl
      · rw [h]; exact bound r hrT _ rfl

/-- **The wings after the remote edges, with three light wings.** `Triangle.spoke_complete_thm`
with `3 ≤ |L|` instead of `2 ≤ |L|`, at `k = 2d² - 2d - 6`. -/
theorem spoke_complete_thm3 (H : Fan C d T) (lo : 8 ≤ d) (hk : k = 2*d*d - 2*d - 6) :
    ∃ c : Sym2 V → Fin k, Good G (remote C T ∪ wings G T) c := by
  obtain ⟨c,hc,L,lw,sz,large⟩ := triangle_lists_uniform H lo hk
  have cap := wings_size H
  have fb2 : limit d + 3*(d-2) - 3 = k := by rw [hk]; exact fan_budget2 lo
  suffices sizes : ∀ S ⊆ wings G T, S.Nonempty →
      ∃ e ∈ S, ((blocked G (remote C T) e).image c).card + S.card ≤ k by
    obtain ⟨b,hb,_⟩ := colour_last hc wing_dis sizes
    exact ⟨b,hb⟩
  intro S ss ne
  by_cases hit : ∃ e ∈ S, e ∈ L
  · obtain ⟨e,he,hl⟩ := hit
    exact ⟨e,he,(Nat.add_le_add_left ((card_le_card ss).trans cap) _).trans (large e hl)⟩
  have inc : L ⊆ wings G T \ S := fun e he =>
    mem_sdiff.mpr ⟨lw he,fun h => hit ⟨_,h,he⟩⟩
  have small := card_le_card inc
  rw [card_sdiff_of_subset ss] at small
  obtain ⟨e,he⟩ := ne
  refine ⟨e,he,?_⟩
  obtain ⟨a,ha,x,hx,rfl⟩ := wing_mem.mp (ss he)
  have b := (card_image_le (f := c)).trans (fan_bound H ha hx).1
  unfold limit at b fb2
  omega

/-- **The triangle component, for `d ≥ 8`.** With `k = 2d² - 2d - 6`, a `d`-regular component of
maximum degree `d` that contains a triangle is `k`-edge-colourable. -/
theorem triangle_component_uniform (H : Fan C d T) (lo : 8 ≤ d) (hk : k = 2*d*d - 2*d - 6) :
    ∃ c : Sym2 V → Fin k, Good G (localEdges C) c := by
  have sub : remote C T ∪ wings G T ⊆ localEdges C := by
    refine union_subset (filter_subset _ _) ?_
    intro e he
    obtain ⟨a,ha,x,hx,rfl⟩ := wing_mem.mp he
    exact local_adj (H.ct a ha) (outer hx).1
  have room : (2*d-3)*d < k := by rw [hk]; have := budget_room lo; omega
  apply add_light sub (spoke_complete_thm3 H lo hk)
  intro e he miss
  have touch : ∃ a ∈ T, a ∈ e := by
    by_contra fail
    exact miss (mem_union_left _ (mem_filter.mpr ⟨he,fun a ha h => fail ⟨a,ha,h⟩⟩))
  obtain ⟨a,ha,ae⟩ := touch
  obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp ae
  have ab : G.Adj a b := mem_edgeFinset.mp (local_mem.mp he).1
  have hb : b ∈ T := by
    by_contra nb
    exact miss (mem_union_right _ (wing_mem.mpr ⟨a,ha,b,
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,nb⟩,rfl⟩))
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < T.card by rw [H.sz]; exact card_le_two.trans_lt (by decide))
  simp only [mem_insert,mem_singleton,not_or] at nz
  let A := branch G b a
  let B := branch G a b
  have ia : z ∈ A := mem_erase.mpr ⟨nz.2,(G.mem_neighborFinset _ _).mpr (H.clique _ ha _ hz (Ne.symm nz.1))⟩
  have ib : z ∈ B := mem_erase.mpr ⟨nz.1,(G.mem_neighborFinset _ _).mpr (H.clique _ hb _ hz (Ne.symm nz.2))⟩
  have pos := card_pos.mpr (show (A ∩ B).Nonempty from ⟨z,mem_inter.mpr ⟨ia,ib⟩⟩)
  have sz := card_union_add_card_inter A B
  have sa : A.card = d-1 := branch_size ab.symm (H.reg _ (H.ct _ ha))
  have sb : B.card = d-1 := branch_size ab (H.reg _ (H.ct _ hb))
  have small : (centers G a b).card ≤ 2*d-3 := by change (A ∪ B).card ≤ _; omega
  have inc : localEdges C ⊆ G.edgeFinset := fun _ h => (local_mem.mp h).1
  apply ((card_le_card (cover inc a b)).trans ((stars_bound inc H.hd _).trans
    (Nat.mul_le_mul_right d small))).trans_lt
  rw [hk]
  exact lt_trans (Nat.lt_succ_self _) (budget_room lo)
end Erdos149

end
