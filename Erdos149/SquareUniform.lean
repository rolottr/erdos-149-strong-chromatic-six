module

public import Erdos149.RootSlack
public import Erdos149.Colour
public import Erdos149.Seven
public import Mathlib.Tactic

/-!
# SquareUniform (Erdős Problem #149)

Triangle-free `d`-regular components with a `4`-cycle, for every `d ≥ 8`: `square_paint_uniform`
and `square_component_uniform`.

With `k = 2d² - 2d - 6` the rooted scheme of `RootSlack.regular_root_slack` has slack `ℓ = d - 8`,
so a precoloured branch matching has to save only `r - (d - 7) ≤ 6` units of the demand number
`r`. The witness set `J₀` of the demand supplies it: either `|J₀| = r` and `J₀ ∪ {u}` has full
private branches, or `|J₀| = r + t₀` with `t₀ ≤ 6` and the private parts have `d - 1 - t₀`
vertices. `Exchange.few_edges` bounds the mass of the selected branch vertices, and one of
`Two.two`, `Colour.colour_tf14`, `Colour.colour_gen` colours them with `t₀ + d - 7` colours.
-/

@[expose] public section

namespace Erdos149
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C : G.ConnectedComponent} {d k r : ℕ} {v : V} {I : Finset V} {f : V → V}

/-! ### Colouring helpers -/

lemma selected_tf (tri : NoTri C) (cv : G.connectedComponentMk v = C) {I : Finset V} {W : V → Finset V}
    (sub : I ⊆ G.neighborFinset v) (inside : ∀ i ∈ I, W i ⊆ branch G v i) {g : V → V}
    (ok : ∀ i ∈ I, g i ∈ W i) :
    ∀ i ∈ I, ∀ j ∈ I, ∀ l ∈ I, G.Adj (g i) (g j) → G.Adj (g i) (g l) → ¬ G.Adj (g j) (g l) := by
  intro i hi j hj l hl
  have ci : G.connectedComponentMk (g i) = C :=
    (ConnectedComponent.sound
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp (inside i hi (ok i hi))).2).symm.reachable).trans
      ((ConnectedComponent.sound ((G.mem_neighborFinset _ _).mp (sub hi)).symm.reachable).trans cv)
  exact tri (g i) ci (g j) (g l)

omit [Fintype V] in
/-- `Two.two` as a colouring into `Fin 2`. -/
theorem two_fin (tri : ∀ i ∈ I, ∀ j ∈ I, ∀ l ∈ I,
      G.Adj (f i) (f j) → G.Adj (f i) (f l) → ¬ G.Adj (f j) (f l))
    (small : I.card ≤ 4 ∨ mass G I f < 10) :
    ∃ b : V → Fin 2, ∀ i ∈ I, ∀ j ∈ I, b i = b j → ¬ G.Adj (f i) (f j) := by
  obtain ⟨b,hb⟩ := two (G := G) (f := f) (I := I) tri small
  refine ⟨fun x => if b x then 0 else 1,?_⟩
  intro x hx y hy hxy
  apply hb x hx y hy
  have hv : (if b x then (0 : Fin 2) else 1) = (if b y then (0 : Fin 2) else 1) := hxy
  by_cases cx : b x <;> by_cases cy : b y <;> simp [cx, cy] at hv ⊢

/-- **A colouring becomes a precoloured matching.** From an `a'`-colouring of the selected branch
vertices with `a' ≤ a ≤ k`, `Paint.paint` gives a precoloured matching of `|I|` branch edges with at
most `a'` colours. -/
theorem paint_gen (tri : NoTri C) (cv : G.connectedComponentMk v = C) {a a' : ℕ} (hk : a ≤ k)
    (sub : I ⊆ G.neighborFinset v) (pick : ∀ i ∈ I, f i ∈ branch G v i)
    (priv : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ G.Adj (f i) j)
    (b : V → Fin a') (hb : ∀ i ∈ I, ∀ j ∈ I, b i = b j → ¬ G.Adj (f i) (f j)) (ha' : a' ≤ a) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k),
      (∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x)) ∧
      (∀ x, (star P x).card ≤ 1) ∧ Good G P c ∧ P.card = I.card ∧ (P.image c).card ≤ a' := by
  let e : Fin a' → Fin k := Fin.castLE (le_trans ha' hk)
  let g : V → Fin k := fun x => e (b x)
  have einj : Set.InjOn e (univ : Finset (Fin a')) := fun x _ y _ h => Fin.castLE_injective _ h
  have proper : ∀ i ∈ I, ∀ j ∈ I, g i = g j → ¬ G.Adj (f i) (f j) := fun i hi j hj eq =>
    hb i hi j hj (Fin.castLE_injective _ eq)
  obtain ⟨P, c, near, ma, valid, pn, pc⟩ := paint tri cv sub pick priv g proper
  have inc : I.image g ⊆ (univ : Finset (Fin a')).image e := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b x, mem_univ _, rfl⟩
  have card' : ((univ : Finset (Fin a')).image e).card ≤ a' := by
    rw [card_image_of_injOn einj]; simp
  exact ⟨P, c, near, ma, valid, pn, pc.trans ((card_le_card inc).trans card')⟩

/-! ### Arithmetic -/

/-- `(2d - 3)d + 1 < 2d² - 2d - 6` for `d ≥ 8`. -/
lemma budget_room {d : ℕ} (hd : 8 ≤ d) : (2*d-3)*d + 1 < 2*d*d - 2*d - 6 := by
  have h : (2:ℕ)*d + 6 ≤ 2*d*d := by nlinarith
  have key : (((2*d-3)*d + 1 : ℕ) : ℤ) < ((2*d*d - (2*d+6) : ℕ) : ℤ) := by
    rw [Nat.cast_sub h]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [Nat.cast_sub (show 3 ≤ 2*d by omega)]
    push_cast
    have hd' : (8:ℤ) ≤ d := by exact_mod_cast hd
    have hd0 : (0:ℤ) ≤ d := by omega
    nlinarith [mul_nonneg hd0 (show 0 ≤ (d:ℤ) - 8 by omega)]
  rw [Nat.sub_sub]
  exact_mod_cast key

/-- `(d-1)² + (d-1)d + 1 + (d - 8) = 2d² - 2d - 6` for `d ≥ 8`. -/
lemma budget_bound {d : ℕ} (hd : 8 ≤ d) :
    (d-1)*(d-1) + (d-1)*d + 1 + (d - 8) = 2*d*d - 2*d - 6 := by
  have h : (2:ℕ)*d + 6 ≤ 2*d*d := by nlinarith
  have key : (((d-1)*(d-1) + (d-1)*d + 1 + (d - 8) : ℕ) : ℤ) =
      ((2*d*d - (2*d+6) : ℕ) : ℤ) := by
    rw [Nat.cast_sub h]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub (show 8 ≤ d by omega)]
    push_cast
    nlinarith
  rw [Nat.sub_sub]
  exact_mod_cast key

/-- `d ≤ 2d² - 2d - 6` for `d ≥ 8`. -/
lemma budget_ge {d : ℕ} (hd : 8 ≤ d) : d ≤ 2*d*d - 2*d - 6 := by
  have h : (2:ℕ)*d + 6 ≤ 2*d*d := by nlinarith
  have key : ((d : ℕ) : ℤ) ≤ ((2*d*d - (2*d+6) : ℕ) : ℤ) := by
    rw [Nat.cast_sub h]
    push_cast
    have hd' : (8:ℤ) ≤ d := by exact_mod_cast hd
    have hd0 : (0:ℤ) ≤ d := by omega
    nlinarith [mul_nonneg hd0 (show 0 ≤ (d:ℤ) - 8 by omega)]
  rw [Nat.sub_sub]
  exact_mod_cast key

/-- For `d ≥ 10` and `m ≤ d`, `m < (d - 6)(d - 5)`. -/
lemma poly_10 {d : ℕ} (hd : 10 ≤ d) {m : ℕ} (hm : m ≤ d) : m < (d-6)*(d-6+1) := by
  have key : ((m : ℕ) : ℤ) < (((d-6)*(d-6+1) : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_sub (show 6 ≤ d by omega)]
    push_cast
    have hm' : (m:ℤ) ≤ d := by exact_mod_cast hm
    have hd' : (10:ℤ) ≤ d := by exact_mod_cast hd
    have hd0 : (0:ℤ) ≤ d := by omega
    nlinarith [mul_nonneg hd0 (show 0 ≤ (d:ℤ) - 10 by omega)]
  exact_mod_cast key

/-- The key inequality for `d ≥ 10`: if `(d - 1 - t) * M ≤ d * (d - 1)` with `1 ≤ t ≤ 6`, then
`M < (d - 7 + t) * (d - 6 + t)`. -/
lemma arith_key {d t M : ℕ} (hd : 10 ≤ d) (ht1 : 1 ≤ t) (ht6 : t ≤ 6)
    (hM : (d - 1 - t) * M ≤ d * (d - 1)) : M < (d - 7 + t) * (d - 6 + t) := by
  rcases Nat.lt_or_ge d 11 with h11 | h11
  · interval_cases d
    interval_cases t <;> omega
  -- d ≥ 11: d(d-1) < 4(d-6)(d-5) ≤ (d-7)(d-6)(d-5) ≤ (d-1-t)(d-7+t)(d-6+t)
  have h2 : (((d*(d-1) : ℕ) : ℤ)) < (((4*((d-6)*(d-5)) : ℕ) : ℤ)) := by
    push_cast
    rw [Nat.cast_sub (show 6 ≤ d by omega), Nat.cast_sub (show 5 ≤ d by omega),
      Nat.cast_sub (show 1 ≤ d by omega)]
    push_cast
    nlinarith [sq_nonneg ((d:ℤ) - 11)]
  have h2' : (4:ℕ)*((d-6)*(d-5)) ≤ (d-7)*((d-6)*(d-5)) := Nat.mul_le_mul_right _ (by omega)
  have h1 : (d-7)*((d-6)*(d-5)) ≤ (d-1-t)*((d-7+t)*(d-6+t)) := by
    have h := Nat.mul_le_mul
      (Nat.mul_le_mul (show d-7 ≤ d-1-t by omega) (show d-6 ≤ d-7+t by omega))
      (show d-5 ≤ d-6+t by omega)
    rw [mul_assoc (d-7) (d-6) (d-5), mul_assoc (d-1-t) (d-7+t) (d-6+t)] at h
    exact h
  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hM (lt_of_lt_of_le (by exact_mod_cast h2)
    (le_trans h2' h1)))

omit [Fintype V] in
/-- The degrees `8` and `9`: with `1 ≤ t ≤ 6`, `|I| ≤ c ≤ d` and `(d - 1 - t) * mass ≤ c * (d - 1)`,
the selected vertices have at most `t + (d - 7)` colours. -/
lemma colour_89 {d t : ℕ} (hd : d = 8 ∨ d = 9) (ht1 : 1 ≤ t) (ht6 : t ≤ 6) {c : ℕ} (hc : c ≤ d)
    (hcard : I.card ≤ c)
    (tri : ∀ i ∈ I, ∀ j ∈ I, ∀ l ∈ I,
      G.Adj (f i) (f j) → G.Adj (f i) (f l) → ¬ G.Adj (f j) (f l))
    (hM : (d - 1 - t) * mass G I f ≤ c * (d - 1)) :
    ∃ a' ≤ t + (d - 7), ∃ b : V → Fin a', ∀ i ∈ I, ∀ j ∈ I, b i = b j → ¬ G.Adj (f i) (f j) := by
  rcases hd with rfl | rfl
  · interval_cases t
    · exact ⟨2, by decide, two_fin tri (Or.inr (by omega))⟩
    · exact ⟨3, by decide, colour_tf14 tri (by omega)⟩
    · exact ⟨3, by decide, colour_tf14 tri (by omega)⟩
    · exact ⟨4, by decide, colour_gen (a := 4) (by decide) tri (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨5, by decide, colour_gen (a := 5) (by decide) tri (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨7, by decide, colour_gen (a := 7) (by decide) tri (Or.inr (Or.inr ⟨by decide, by omega⟩))⟩
  · interval_cases t
    · exact ⟨3, by decide, colour_tf14 tri (by omega)⟩
    · exact ⟨3, by decide, colour_tf14 tri (by omega)⟩
    · exact ⟨3, by decide, colour_tf14 tri (by omega)⟩
    · exact ⟨4, by decide, colour_gen (a := 4) (by decide) tri (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨5, by decide, colour_gen (a := 5) (by decide) tri (Or.inr (Or.inl (by omega)))⟩
    · exact ⟨6, by decide, colour_gen (a := 6) (by decide) tri (Or.inr (Or.inl (by omega)))⟩

/-! ### The selection -/

/-- **The selection at slack `d - 8`.** If the demand number `r` of the root satisfies
`d - 6 ≤ r < d` and the nonempty `J₀` has `r + q(w) ≤ |J₀|` for all its members, then a
precoloured branch matching `P` with `r + |col P| ≤ (d - 7) + |P|` exists. -/
theorem square_paint_uniform (hd : G.maxDegree ≤ d) (lo : 8 ≤ d) (tri : NoTri C)
    (cv : G.connectedComponentMk v = C) (hdk : d ≤ k)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d)
    (rlo : 2 ≤ r) (rlt : r < d) (hsave : d - 6 ≤ r)
    {J₀ : Finset V} (ss : J₀ ⊆ G.neighborFinset v) (nj : J₀.Nonempty)
    (deficit : ∀ w ∈ J₀, r + (shared G v w).card ≤ J₀.card) :
    ∃ (P : Finset (Sym2 V)) (c : Sym2 V → Fin k),
      (∀ e ∈ P, ∃ w x, G.Adj v w ∧ x ∈ branch G v w ∧ e = s(w,x)) ∧
      (∀ x, (star P x).card ≤ 1) ∧ Good G P c ∧
      r + (P.image c).card ≤ (d - 7) + P.card := by
  classical
  have Ncard : (G.neighborFinset v).card = d := reg v cv
  have vi (i) (hi : i ∈ G.neighborFinset v) := (G.mem_neighborFinset _ _).mp hi
  have ci (i) (hi : i ∈ G.neighborFinset v) :=
    (ConnectedComponent.sound (vi i hi).symm.reachable).trans cv
  have hr : r ≤ J₀.card := by
    obtain ⟨w,hw⟩ := nj
    have := deficit w hw
    omega
  have hJd : J₀.card ≤ d := (card_le_card ss).trans Ncard.le
  have triN : ∀ i ∈ G.neighborFinset v, ∀ j ∈ G.neighborFinset v, ¬ G.Adj i j :=
    fun i hi j hj => tri v cv i j (vi i hi) (vi j hj)
  rcases eq_or_lt_of_le hr with hcr | hcr
  · -- |J₀| = r: no member has a shared vertex, and J₀ ∪ {u} has full private branches
    have hcr' : J₀.card = r := hcr.symm
    obtain ⟨u, hu, uj⟩ := exists_mem_notMem_of_card_lt_card
      (show J₀.card < (G.neighborFinset v).card by rw [hcr', Ncard]; omega)
    have inc : insert u J₀ ⊆ G.neighborFinset v := insert_subset hu ss
    have inN {i : V} (hi : i ∈ insert u J₀) : i ∈ G.neighborFinset v := inc hi
    have emptyJ : ∀ i ∈ J₀, shared G v i = ∅ := by
      intro i hi
      have di := deficit i hi
      rw [hcr'] at di
      exact Finset.card_eq_zero.mp (by omega)
    have privA : ∀ i ∈ insert u J₀, ∀ j ∈ insert u J₀, i ≠ j → ∀ x ∈ branch G v i, ¬ G.Adj x j := by
      intro i hi j hj ne x hx adj
      have xnotv : x ≠ v := by
        intro e
        rw [e] at hx
        exact (mem_erase.mp hx).1 rfl
      have xadj : G.Adj i x := (G.mem_neighborFinset _ _).mp (mem_erase.mp hx).2
      rcases mem_insert.mp hj with ju | hjJ
      · rw [ju] at adj ne
        have hiJ : i ∈ J₀ := (mem_insert.mp hi).resolve_left (fun e => (ne e).elim)
        have xs : x ∈ shared G v i := mem_filter.mpr ⟨hx, u, mem_erase.mpr ⟨Ne.symm ne, hu⟩, adj⟩
        simp [emptyJ i hiJ] at xs
      · have xbj : x ∈ branch G v j :=
          mem_erase.mpr ⟨xnotv, (G.mem_neighborFinset _ _).mpr adj.symm⟩
        have xs : x ∈ shared G v j :=
          mem_filter.mpr ⟨xbj, i, mem_erase.mpr ⟨ne, inN hi⟩, xadj.symm⟩
        simp [emptyJ j hjJ] at xs
    have widths : ∀ i ∈ insert u J₀, d-1 ≤ (branch G v i).card := by
      intro i hi
      rw [branch_size (vi i (inN hi)) (reg i (ci i (inN hi)))]
    obtain ⟨g, ok, mass'⟩ := few_edges (d := d) (m := d-1) hd inc widths (by omega)
      (fun _ _ => Subset.rfl) privA (fun i hi j hj => triN i (inN hi) j (inN hj))
    have cardI : (insert u J₀).card = r + 1 := by rw [card_insert_of_notMem uj, hcr']
    have mle : mass G (insert u J₀) g ≤ d := by
      have h0 : mass G (insert u J₀) g * (d - 1) ≤ (insert u J₀).card * (d - 1) := by
        rw [Nat.mul_comm]
        exact mass'
      have h := Nat.le_of_mul_le_mul_right h0 (show 0 < d - 1 by omega)
      rw [cardI] at h
      omega
    have tfree := selected_tf tri cv inc (fun _ _ => Subset.rfl) ok
    obtain ⟨a', ha', b, hb⟩ : ∃ a' ≤ d - 6, ∃ b : V → Fin a',
        ∀ i ∈ insert u J₀, ∀ j ∈ insert u J₀, b i = b j → ¬ G.Adj (g i) (g j) := by
      rcases Nat.lt_or_ge d 10 with h10 | h10
      · interval_cases d
        · exact ⟨2, by decide, two_fin tfree (Or.inr (by omega))⟩
        · exact ⟨3, by decide, colour_tf14 tfree (by omega)⟩
      · obtain ⟨b, hb⟩ := colour_gen (a := d - 6) (by omega) tfree
          (Or.inr (Or.inl (poly_10 h10 mle)))
        exact ⟨d - 6, le_rfl, b, hb⟩
    obtain ⟨P, c, near, ma, valid, pn, pc⟩ :=
      paint_gen (k := k) (a := d - 6) tri cv (by omega) inc ok
        (fun i hi j hj ne => privA i hi j hj ne (g i) (ok i hi)) b hb ha'
    exact ⟨P, c, near, ma, valid, by rw [pn, cardI]; omega⟩
  · -- |J₀| > r: the private parts of the branches of J₀ have d - 1 - (|J₀| - r) vertices
    have ht6 : J₀.card - r ≤ 6 := by omega
    have tpos : 0 < J₀.card - r := by omega
    have widths : ∀ i ∈ J₀, d - 1 - (J₀.card - r) ≤ (privatePart G v i).card := by
      intro i hi
      rw [privatePart_size (vi i (ss hi)) (reg i (ci i (ss hi)))]
      have := deficit i hi
      omega
    have inside : ∀ i ∈ J₀, privatePart G v i ⊆ branch G v i := fun i _ => privatePart_subset v i
    have priv : ∀ i ∈ J₀, ∀ j ∈ J₀, i ≠ j → ∀ x ∈ privatePart G v i, ¬ G.Adj x j :=
      fun i hi j hj ne x hx => privatePart_private hx (ss hj) (fun e => ne e.symm)
    obtain ⟨g, ok, mass'⟩ := few_edges (d := d) (m := d - 1 - (J₀.card - r)) hd ss widths
      (by omega) inside priv (fun i hi j hj => triN i (ss hi) j (ss hj))
    have tfree := selected_tf tri cv ss inside ok
    obtain ⟨a', ha', b, hb⟩ : ∃ a' ≤ (J₀.card - r) + (d - 7), ∃ b : V → Fin a',
        ∀ i ∈ J₀, ∀ j ∈ J₀, b i = b j → ¬ G.Adj (g i) (g j) := by
      rcases Nat.lt_or_ge d 10 with h10 | h10
      · interval_cases d
        · exact colour_89 (Or.inl rfl) tpos ht6 hJd le_rfl tfree mass'
        · exact colour_89 (Or.inr rfl) tpos ht6 hJd le_rfl tfree mass'
      · have hM : (d - 1 - (J₀.card - r)) * mass G J₀ g ≤ d * (d - 1) :=
            mass'.trans (Nat.mul_le_mul_right _ hJd)
        have hlt : mass G J₀ g < (d - 7 + (J₀.card - r)) * ((d - 7 + (J₀.card - r)) + 1) := by
          convert arith_key h10 tpos ht6 hM using 1
          congr 1
          omega
        obtain ⟨b, hb⟩ := colour_gen (a := d - 7 + (J₀.card - r)) (by omega) tfree
          (Or.inr (Or.inl hlt))
        exact ⟨d - 7 + (J₀.card - r), by omega, b, hb⟩
    obtain ⟨P, c, near, ma, valid, pn, pc⟩ :=
      paint_gen (k := k) (a := (J₀.card - r) + (d - 7)) tri cv (by omega) ss
        (fun i hi => inside i hi (ok i hi))
        (fun i hi j hj ne => priv i hi j hj ne (g i) (ok i hi)) b hb ha'
    exact ⟨P, c, near, ma, valid, by rw [pn]; omega⟩

/-! ### Triangle-free `d`-regular components with a `4`-cycle -/

/-- **The triangle-free component with a `4`-cycle, for `d ≥ 8`.** With `k = 2d² - 2d - 6`, a
`d`-regular component of maximum degree `d` with no triangle and a `4`-cycle is `k`-edge-colourable. -/
theorem square_component_uniform (hd : G.maxDegree ≤ d) (lo : 8 ≤ d)
    (reg : ∀ x, G.connectedComponentMk x = C → G.degree x = d)
    (tri : NoTri C) (sq : ¬ NoSquare C) :
    ∃ c : Sym2 V → Fin (2*d*d - 2*d - 6), Good G (localEdges C) c := by
  obtain ⟨v, cv, r, need, hr⟩ := square_demand sq reg
  have e1 := budget_room lo
  have e2 := budget_bound lo
  have hdk := budget_ge lo
  rcases hr with low | ⟨rlo, rlt, J₀, ss, nj, deficit⟩
  · refine regular_root_slack (P := ∅) (c := fun _ => (⟨0, by omega⟩ : Fin (2*d*d - 2*d - 6)))
      (ℓ := d - 8) hd (by omega) e1 (le_of_eq e2) reg cv (by simp) (by simp [star]) (by simp [Good]) ?_
    intro J _ ne
    obtain ⟨w,hw,h⟩ := need J ‹_› ne
    exact ⟨w,hw,by simp; omega⟩
  by_cases h7 : r ≤ d - 7
  · refine regular_root_slack (P := ∅) (c := fun _ => (⟨0, by omega⟩ : Fin (2*d*d - 2*d - 6)))
      (ℓ := d - 8) hd (by omega) e1 (le_of_eq e2) reg cv (by simp) (by simp [star]) (by simp [Good]) ?_
    intro J _ ne
    obtain ⟨w,hw,h⟩ := need J ‹_› ne
    exact ⟨w,hw,by simp; omega⟩
  obtain ⟨P, c, near, ma, valid, save⟩ :=
    square_paint_uniform (k := 2*d*d - 2*d - 6) hd lo tri cv hdk reg rlo rlt (by omega) ss nj deficit
  refine regular_root_slack (P := P) (c := c) (ℓ := d - 8) hd (by omega) e1 (le_of_eq e2)
    reg cv near ma valid ?_
  intro J _ ne
  obtain ⟨w,hw,h⟩ := need J ‹_› ne
  exact ⟨w,hw,by omega⟩
end Erdos149

end
