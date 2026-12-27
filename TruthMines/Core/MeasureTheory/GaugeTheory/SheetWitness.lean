module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SheetJoins

/-!
# Direct control by a finite list of witnesses

A witness consists of a set of factors that must all be active.
Factors are counted only once per witness. The test can be applied to
a local hard model after grouping or integrating out some of its sites.
The weights of the witnesses are independent of the inserted gates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch.System

open _root_.MeasureTheory

variable {X I J : Type*} {E : J → Type*} (A : System X I J E)
  [Fintype J] [DecidableEq J]

theorem specified (b : Bool) (x : I → X × X) (R : Finset J) :
    (∑ S : Finset J, if R ⊆ S then A.term b S x else 0) =
      ∏ j, (A.active b j x + if j ∈ R then 0 else A.free j x) := by
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : R ⊆ S
  · rw [ite_eq_left h, term]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    exact (ite_eq_right (fun e => Finset.mem_compl.mp hj (h e))).symm
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp h
  rw [ite_eq_right h, Finset.prod_eq_zero (f := fun i => if i ∈ R then 0 else A.free i x)
    (Finset.mem_compl.mpr hj') (ite_eq_left hj), mul_zero]

def Price (b : Bool) (p : J → ℝ) :=
  ∀ j x, A.active b j x ≤ p j * pair (A.part j).w (A.view b j x)

theorem specified_le {b : Bool} {p : J → ℝ} (hp : A.Price b p)
    (x : I → X × X) (R : Finset J) :
    (∑ S : Finset J, if R ⊆ S then A.term b S x else 0) ≤
      (∏ j ∈ R, p j) * A.total b x := by
  have e := Finset.prod_ite_mem Finset.univ R p
  rw [Finset.univ_inter] at e
  rw [A.specified, ← e, total,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro j _
    apply add_nonneg (A.active_nonneg _ _ _)
    split
    · exact le_rfl
    exact (A.part j).lo _
  intro j _
  by_cases h : j ∈ R
  · simp only [h, ↓reduceIte, add_zero]
    exact hp _ _
  simp only [h, ↓reduceIte, active, sub_add_cancel, one_mul, le_refl]

def Covers (D : Finset J → Prop) (W : Finset (Finset J)) :=
  ∀ S, D S → ∃ R ∈ W, R ⊆ S

theorem witnesses {b : Bool} {p : J → ℝ} (hp : A.Price b p)
    {D : Finset J → Prop} [DecidablePred D] {W : Finset (Finset J)} (hw : Covers D W)
    (x : I → X × X) :
    (∑ S : Finset J, if D S then A.term b S x else 0) ≤
      (∑ R ∈ W, ∏ j ∈ R, p j) * A.total b x := by
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum (s := W)
    (fun R _ => A.specified_le hp x R))
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  have h (R : Finset J) (_ : R ∈ W) : 0 ≤ if R ⊆ S then A.term b S x else 0 :=
    ite_nonneg (A.term_nonneg _ _ _) le_rfl
  split
  next hd =>
    obtain ⟨R,hr,hr'⟩ := hw S hd
    exact (ite_eq_left hr').symm.le.trans (Finset.single_le_sum h hr)
  · exact Finset.sum_nonneg h

variable [MeasurableSpace X] {ν : Measure (I → X × X)}

theorem integral_witnesses {b : Bool} {p : J → ℝ} (hp : A.Price b p)
    {D : Finset J → Prop} [DecidablePred D] {W : Finset (Finset J)} (hw : Covers D W)
    {F : (I → X × X) → ℝ} (hF : ∀ x, 0 ≤ F x)
    (hi : ∀ S, Integrable (fun x => A.term b S x * F x) ν) :
    (∑ S : Finset J, if D S then ∫ x, A.term b S x * F x ∂ν else 0) ≤
      (∑ R ∈ W, ∏ j ∈ R, p j) * ∫ x, A.total b x * F x ∂ν := by
  let t := fun S x => if D S then A.term b S x * F x else 0
  have ht (S) : Integrable (t S) ν := by
    unfold t
    by_cases h : D S
    · simp only [h, ↓reduceIte]
      exact hi _
    · simp only [h, ↓reduceIte]
      exact integrable_zero _ _ _
  have he (S) :
      (if D S then ∫ x, A.term b S x * F x ∂ν else 0) = ∫ x, t S x ∂ν := by
    by_cases h : D S <;> simp [t,h]
  have ht' : Integrable (fun x => A.total b x * F x) ν := by
    simp_rw [A.expansion, Finset.sum_mul]
    exact integrable_finsetSum _ (fun S _ => hi S)
  simp_rw [he]
  rw [← integral_finsetSum _ (fun S _ => ht S), ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun S _ => ht S)) (ht'.const_mul _)
  intro x
  have h := mul_le_mul_of_nonneg_right (A.witnesses hp hw x) (hF x)
  simpa only [t, Finset.sum_mul, ite_mul, zero_mul, mul_assoc] using h

theorem conflict_bound [Fintype I] (μ : I → Measure X) [∀ i, SigmaFinite (μ i)]
    {p : J → ℝ} (hp : A.Price false p) {W : Finset (Finset J)} (hw : Covers A.Winding W)
    (hi : ∀ S, Integrable (A.term false S) (ground μ)) :
    A.conflict μ false ≤ (∑ R ∈ W, ∏ j ∈ R, p j) * (∫ y, A.single y ∂Measure.pi μ)^2 := by
  classical
  have h := A.integral_witnesses (ν := ground μ) hp hw (F := fun _ => 1)
    (fun _ => zero_le_one) (fun S => (hi S).mul_const 1)
  simpa only [mul_one, A.single_mass μ, conflict] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch.System
