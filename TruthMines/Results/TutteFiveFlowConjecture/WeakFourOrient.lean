module

public import TruthMines.Results.TutteFiveFlowConjecture.HubClawBipartiteCut

/-!
# Unit orientations of an edge subset with prescribed divergence

For an edge subset `H` of a finite oriented multigraph and an integer target on the
vertices, a signed unit function supported on `H` with that divergence exists as soon as,
on every vertex set, the sum of the target has the parity of the number of edges of `H`
leaving the set and is bounded in absolute value by that number. This is Hakimi's
orientation theorem. The proof removes one edge at a time and uncrosses two tight sets.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Outflow minus inflow of an integer edge function at a vertex. -/
def divergence (G : OrientedGraph V E) (o : E → ℤ) (v : V) : ℤ :=
  (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), o e) -
    (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), o e)

omit [Fintype V] in
lemma divergence_add_single (G : OrientedGraph V E) (o : E → ℤ) (e : E) (c : ℤ) (v : V) :
    divergence G (fun g => o g + if g = e then c else 0) v =
      divergence G o v + ((if G.src e = v then c else 0) - (if G.dst e = v then c else 0)) := by
  unfold divergence
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h₁ : ∑ g ∈ Finset.univ.filter (fun g => G.src g = v), (if g = e then c else 0) =
      if G.src e = v then c else 0 := by
    rw [Finset.sum_ite_eq']
    simp
  have h₂ : ∑ g ∈ Finset.univ.filter (fun g => G.dst g = v), (if g = e then c else 0) =
      if G.dst e = v then c else 0 := by
    rw [Finset.sum_ite_eq']
    simp
  rw [h₁, h₂]
  ring

omit [Fintype V] in
/-- The number of edges of `H` crossing a vertex set, as a sum of indicators. -/
lemma card_cut_eq_sum (G : OrientedGraph V E) (H : Finset E) (W : Finset V) :
    (cutEdges G W ∩ H).card = ∑ g ∈ H, if (G.src g ∈ W ↔ G.dst g ∈ W) then 0 else 1 := by
  have h : cutEdges G W ∩ H = H.filter (fun g => ¬ (G.src g ∈ W ↔ G.dst g ∈ W)) := by
    ext g
    simp only [Finset.mem_inter, mem_cutEdges_iff, CrossesCut, Finset.mem_filter]
    tauto
  rw [h, Finset.card_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : (G.src g ∈ W ↔ G.dst g ∈ W) <;> simp [hg]

omit [Fintype V] in
lemma card_cut_insert (G : OrientedGraph V E) {H : Finset E} {e : E} (he : e ∉ H)
    (W : Finset V) :
    (cutEdges G W ∩ insert e H).card =
      (cutEdges G W ∩ H).card + if (G.src e ∈ W ↔ G.dst e ∈ W) then 0 else 1 := by
  rw [card_cut_eq_sum, card_cut_eq_sum, Finset.sum_insert he, add_comm]

omit [Fintype V] in
/-- Submodularity of the `H`-boundary, with the gain from an edge joining the two
differences. -/
lemma cut_uncross (G : OrientedGraph V E) (H : Finset E) (X Y : Finset V) {e : E}
    (he : e ∈ H) (hsX : G.src e ∈ X) (hsY : G.src e ∉ Y) (hdX : G.dst e ∉ X)
    (hdY : G.dst e ∈ Y) :
    (cutEdges G (X ∩ Y) ∩ H).card + (cutEdges G (X ∪ Y) ∩ H).card + 2 ≤
      (cutEdges G X ∩ H).card + (cutEdges G Y ∩ H).card := by
  simp only [card_cut_eq_sum]
  have h2 : (2 : ℕ) = ∑ g ∈ H, if g = e then 2 else 0 := by
    rw [Finset.sum_ite_eq' H e (fun _ => 2)]
    simp only [he, ↓reduceIte]
  rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hg : g = e
  · subst hg
    simp [hsX, hsY, hdX, hdY]
  · simp only [Finset.mem_inter, Finset.mem_union, hg, ↓reduceIte, add_zero]
    by_cases h₁ : G.src g ∈ X <;> by_cases h₂ : G.src g ∈ Y <;>
      by_cases h₃ : G.dst g ∈ X <;> by_cases h₄ : G.dst g ∈ Y <;> simp [h₁, h₂, h₃, h₄]

/-- Move one unit of the target from `a` to `b`. -/
private def shift (t : V → ℤ) (a b : V) (v : V) : ℤ :=
  t v - (if a = v then 1 else 0) + (if b = v then 1 else 0)

omit [Fintype V] in
private lemma sum_shift (t : V → ℤ) (a b : V) (W : Finset V) :
    ∑ v ∈ W, shift t a b v =
      (∑ v ∈ W, t v) - (if a ∈ W then 1 else 0) + (if b ∈ W then 1 else 0) := by
  unfold shift
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq W a (fun _ => (1 : ℤ)),
    Finset.sum_ite_eq W b (fun _ => (1 : ℤ))]

private lemma cross_indicator (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    (h : r ↔ (p ↔ q)) :
    ((if p then (1 : ℤ) else 0) = 0 ∨ (if p then (1 : ℤ) else 0) = 1) ∧
    ((if q then (1 : ℤ) else 0) = 0 ∨ (if q then (1 : ℤ) else 0) = 1) ∧
    ((if r then (0 : ℕ) else 1) = 0 ∨ (if r then (0 : ℕ) else 1) = 1) ∧
    (((if r then (0 : ℕ) else 1 : ℕ) : ℤ) + (if p then (1 : ℤ) else 0) +
      (if q then (1 : ℤ) else 0)) % 2 = 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, h]

/-- Assume the parity condition and the cut bound for `H` with a new edge `e` joining `a`
and `b`. If shifting the target along `e` breaks the cut bound for `H` at `W`, then `W`
or its complement is a tight set containing `a` and not `b`. -/
private lemma exists_tight (G : OrientedGraph V E) {H : Finset E} {e : E} (he : e ∉ H)
    {t : V → ℤ} {a b : V}
    (hab : ∀ W : Finset V, (G.src e ∈ W ↔ G.dst e ∈ W) ↔ (a ∈ W ↔ b ∈ W))
    (hpar : ∀ W : Finset V, Even ((∑ v ∈ W, t v) + ((cutEdges G W ∩ insert e H).card : ℤ)))
    (hcut : ∀ W : Finset V, |∑ v ∈ W, t v| ≤ ((cutEdges G W ∩ insert e H).card : ℤ))
    (W : Finset V) (hfail : ¬ |∑ v ∈ W, shift t a b v| ≤ ((cutEdges G W ∩ H).card : ℤ)) :
    ∃ X : Finset V, a ∈ X ∧ b ∉ X ∧
      ∑ v ∈ X, t v = -((cutEdges G X ∩ insert e H).card : ℤ) := by
  have hc := hcut W
  have hp := hpar W
  have huniv : ∑ v, t v = 0 := by
    have h := hcut Finset.univ
    have hu : cutEdges G Finset.univ = ∅ := by ext; simp [mem_cutEdges_iff, CrossesCut]
    rw [hu, Finset.empty_inter, Finset.card_empty, Nat.cast_zero] at h
    exact abs_nonpos_iff.mp h
  have hcompl : ∑ v ∈ Finset.univ \ W, t v = -∑ v ∈ W, t v := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ W), huniv, zero_sub]
  have hcard : (cutEdges G (Finset.univ \ W) ∩ insert e H).card =
      (cutEdges G W ∩ insert e H).card := by rw [cutEdges_compl_eq_hub]
  obtain ⟨hx, hy, hcr, hm⟩ := cross_indicator _ _ _ (hab W)
  rw [sum_shift, abs_le] at hfail
  rw [abs_le] at hc
  rw [Int.even_iff] at hp
  have hins := card_cut_insert G he W
  generalize (if (G.src e ∈ W ↔ G.dst e ∈ W) then (0 : ℕ) else 1) = k at hcr hm hins
  by_cases ha : a ∈ W <;> by_cases hb : b ∈ W
  · exfalso
    simp only [ha, hb, ↓reduceIte] at hx hy hm hfail
    omega
  · refine ⟨W, ha, hb, ?_⟩
    simp only [ha, hb, ↓reduceIte] at hx hy hm hfail
    omega
  · refine ⟨Finset.univ \ W, by simp [ha], by simp [hb], ?_⟩
    rw [hcompl, hcard]
    simp only [ha, hb, ↓reduceIte] at hx hy hm hfail
    omega
  · exfalso
    simp only [ha, hb, ↓reduceIte] at hx hy hm hfail
    omega

/-- **Hakimi's orientation theorem on an edge subset.** Suppose that on every vertex set
the sum of the target `t` has the parity of the number of edges of `H` leaving the set
and is bounded in absolute value by that number. Then some function with values `±1` on
`H` and zero outside `H` has divergence `t`. -/
theorem exists_orientation (G : OrientedGraph V E) (H : Finset E) :
    ∀ t : V → ℤ,
      (∀ W : Finset V, Even ((∑ v ∈ W, t v) + ((cutEdges G W ∩ H).card : ℤ))) →
      (∀ W : Finset V, |∑ v ∈ W, t v| ≤ ((cutEdges G W ∩ H).card : ℤ)) →
      ∃ o : E → ℤ, (∀ e ∈ H, o e = 1 ∨ o e = -1) ∧ (∀ e, e ∉ H → o e = 0) ∧
        ∀ v, divergence G o v = t v := by
  induction H using Finset.induction_on with
  | empty =>
    intro t _ hcut
    refine ⟨fun _ => 0, by simp, fun _ _ => rfl, fun v => ?_⟩
    have h := hcut {v}
    simp only [Finset.inter_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_singleton] at h
    have h0 : t v = 0 := abs_nonpos_iff.mp h
    simp [divergence, h0]
  | @insert e H he ih =>
    intro t hpar hcut
    have build : ∀ (a b : V) (c : ℤ), (c = 1 ∨ c = -1) →
        (∀ v, (if G.src e = v then c else 0) - (if G.dst e = v then c else 0) =
          (if a = v then 1 else 0) - (if b = v then 1 else 0)) →
        (∀ W : Finset V, (G.src e ∈ W ↔ G.dst e ∈ W) ↔ (a ∈ W ↔ b ∈ W)) →
        (∀ W : Finset V, |∑ v ∈ W, shift t a b v| ≤ ((cutEdges G W ∩ H).card : ℤ)) →
        ∃ o : E → ℤ, (∀ g ∈ insert e H, o g = 1 ∨ o g = -1) ∧
          (∀ g, g ∉ insert e H → o g = 0) ∧ ∀ v, divergence G o v = t v := by
      intro a b c hc hdiv hab hcut'
      have hpar' : ∀ W : Finset V,
          Even ((∑ v ∈ W, shift t a b v) + ((cutEdges G W ∩ H).card : ℤ)) := by
        intro W
        have hp := hpar W
        obtain ⟨hx, hy, hcr, hm⟩ := cross_indicator _ _ _ (hab W)
        rw [Int.even_iff] at hp ⊢
        have hins := card_cut_insert G he W
        generalize (if (G.src e ∈ W ↔ G.dst e ∈ W) then (0 : ℕ) else 1) = k at hcr hm hins
        rw [sum_shift]
        omega
      obtain ⟨o', hunit, hzero, hdiv'⟩ := ih (shift t a b) hpar' hcut'
      refine ⟨fun g => o' g + if g = e then c else 0, ?_, ?_, ?_⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · simpa [hzero _ he] using hc
        · have hne : g ≠ e := fun h => he (h ▸ hg)
          simpa [hne] using hunit g hg
      · intro g hg
        have hne : g ≠ e := fun h => hg (h ▸ Finset.mem_insert_self _ _)
        have hgH : g ∉ H := fun h => hg (Finset.mem_insert_of_mem h)
        simp [hne, hzero g hgH]
      · intro v
        rw [divergence_add_single, hdiv' v, hdiv v]
        unfold shift
        ring
    by_cases h₁ : ∀ W : Finset V,
        |∑ v ∈ W, shift t (G.src e) (G.dst e) v| ≤ ((cutEdges G W ∩ H).card : ℤ)
    · exact build (G.src e) (G.dst e) 1 (Or.inl rfl) (fun v => rfl) (fun W => Iff.rfl) h₁
    by_cases h₂ : ∀ W : Finset V,
        |∑ v ∈ W, shift t (G.dst e) (G.src e) v| ≤ ((cutEdges G W ∩ H).card : ℤ)
    · refine build (G.dst e) (G.src e) (-1) (Or.inr rfl) (fun v => ?_)
        (fun W => ⟨fun h => h.symm, fun h => h.symm⟩) h₂
      by_cases hs : G.src e = v <;> by_cases hd : G.dst e = v <;> simp [hs, hd]
    exfalso
    push Not at h₁ h₂
    obtain ⟨W₁, hW₁⟩ := h₁
    obtain ⟨W₂, hW₂⟩ := h₂
    obtain ⟨X, haX, hbX, hX⟩ :=
      exists_tight G he (fun W => Iff.rfl) hpar hcut W₁ (not_le.mpr hW₁)
    obtain ⟨Y, hbY, haY, hY⟩ :=
      exists_tight G he (fun W => ⟨fun h => h.symm, fun h => h.symm⟩) hpar hcut W₂
        (not_le.mpr hW₂)
    have hsub := cut_uncross G (insert e H) X Y (Finset.mem_insert_self e H) haX haY hbX hbY
    have hsum := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := t)
    have hi := (abs_le.mp (hcut (X ∩ Y))).1
    have hu := (abs_le.mp (hcut (X ∪ Y))).1
    omega

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
