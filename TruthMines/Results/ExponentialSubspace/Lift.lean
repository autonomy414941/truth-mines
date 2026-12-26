module

public import TruthMines.Results.ExponentialSubspace.SplitSystem
public import TruthMines.Results.ExponentialSubspace.Growth

/-! # Lifting an invertible matrix to rational tests on a differential system

Clear all denominators in the inverse, convolve each column with the vector
of unknown exponential sums, and use rational coordinates on a larger grid.
The coefficients in the representation then depend on exactly one of the
original linear forms. This retains the individual weights.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Matrix Module Finset

variable {ι J : Type} [Fintype ι] [Fintype J] {s r t : Finset ℂ}

lemma inverse_over {E : IntermediateField ℚ ℂ} (M : Matrix ι ι ℂ) (hM : LinearIndependent ℂ M.row)
    (hE : ∀ i j, M i j ∈ E) :
    ∃ X : Matrix ι ι ℂ, (∀ i j, X i j ∈ E) ∧
      ∀ x : ι → ℂ, X *ᵥ M *ᵥ x = x := by
  classical
  let f := algebraMap E ℂ
  let N : Matrix ι ι E := Matrix.of fun i j => ⟨M i j, hE i j⟩
  have he : f.mapMatrix N = M := rfl
  have hd : IsUnit N.det := by
    refine isUnit_iff_ne_zero.mpr ?_
    intro hz
    have hh := ((isUnit_iff_isUnit_det M).mp (linearIndependent_row_iff_isUnit.mp hM)).ne_zero
    exact hh (by rw [← he, ← f.map_det N, hz, map_zero])
  refine ⟨f.mapMatrix N⁻¹, fun i j => (N⁻¹ i j).property, fun x => ?_⟩
  rw [mulVec_mulVec, ← he, ← map_mul, nonsing_inv_mul _ hd, map_one, one_mulVec]

/-- After dividing by a common scalar the evaluations of these distributions
recover the columns of the inverse. -/
lemma columns (M : Matrix ι ι ℂ) (hM : LinearIndependent ℂ M.row)
    (hE : ∀ i j, M i j ∈ exponentialField) :
    ∃ (a : ℂ) (s : Finset ℂ) (u : ι → ι → space s), a ≠ 0 ∧
      ∀ (x : ι → ℂ) (i : ι), (∑ l, (M *ᵥ x) l / a * (u l i).val Complex.exp) = x i := by
  obtain ⟨X, hX, hx⟩ := inverse_over (E := exponentialField) M hM hE
  obtain ⟨a, s, u, ha, hu, he⟩ := common_denominator
    (fun p : ι × ι => X p.1 p.2) (fun _ => hX _ _)
  refine ⟨a, s, fun l i => ⟨u (i,l), hu _⟩, ha, fun x i => ?_⟩
  refine Eq.trans ?_ (congrFun (hx x) i)
  apply sum_congr rfl
  intro l _
  rw [he]
  field_simp

def multiply_column (h : ∀ x ∈ s, ∀ y ∈ r, x+y ∈ t) (u : ι → space s) :
    (ι → space r) →ₗ[ℚ] space t :=
  LinearMap.codRestrict (space t)
    (∑ i, (convolve (u i).val).comp ((space r).subtype.comp (LinearMap.proj i))) (by
      intro v
      rw [LinearMap.sum_apply]
      exact (space t).sum_mem fun i _ => convolve_mem (u i).property (v i).property h)

lemma multiply_column_exp (h : ∀ x ∈ s, ∀ y ∈ r, x+y ∈ t) (u : ι → space s) (v : ι → space r) :
    (multiply_column h u v).val Complex.exp = ∑ i, (u i).val Complex.exp * (v i).val Complex.exp := by
  simp only [multiply_column, LinearMap.codRestrict_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply, convolve_exp]

lemma evaluate_basis (e : Basis J ℚ (space t)) (u : space t) :
    (∑ j, (e j).val Complex.exp * (e.coord j u : ℂ)) = u.val Complex.exp := by
  have h := congrArg (fun w : space t => w.val Complex.exp) (e.sum_repr u)
  simp only [Submodule.coe_sum, LinearMap.sum_apply, Submodule.coe_smul_of_tower,
    LinearMap.smul_apply, Rat.smul_def] at h
  simpa only [mul_comm, Basis.coord_apply] using h


def liftedRows (h : ∀ x ∈ s, ∀ y ∈ r, x+y ∈ t) (u : ι → ι → space s)
    (e : Basis J ℚ (space t)) (j : ι × J) : Dual ℚ (ι → space r) :=
  (e.coord j.2).comp (multiply_column h (u j.1))

def liftedValues (e : Basis J ℚ (space t)) (a : ℂ) (y : ι → ℂ) (j : ι × J) : ℂ :=
  y j.1 / a * (e j.2).val Complex.exp

lemma combine_lifted (h : ∀ x ∈ s, ∀ y ∈ r, x+y ∈ t) (u : ι → ι → space s)
    (e : Basis J ℚ (space t)) {a : ℂ} {x y : ι → ℂ}
    (hu : ∀ i, (∑ l, y l / a * (u l i).val Complex.exp) = x i) (v : ι → space r) :
    combine (liftedRows h u e) (liftedValues e a y) v = ∑ i, x i * (v i).val Complex.exp := by
  rw [combine_apply, Fintype.sum_prod_type]
  simp only [liftedRows, liftedValues, LinearMap.comp_apply, mul_assoc,
    ← mul_sum, evaluate_basis, multiply_column_exp]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← hu, sum_mul]
  simp only [mul_assoc]

lemma represents_lifted (h : ∀ x ∈ s, ∀ y ∈ r, x+y ∈ t) (u : ι → ι → space s)
    (e : Basis J ℚ (space t)) {a : ℂ} {x : ι → ℤ} {y : ι → ℂ}
    (hu : ∀ i, (∑ l, y l / a * (u l i).val Complex.exp) = (x i : ℂ)) :
    Represents (system ι r) (combine (liftedRows h u e) (liftedValues e a y))
      (pairing (observe r) fun i => (x i : ℚ)) := by
  intro v
  have hh := hasSum_sum (s := univ)
    (fun i _ => (translate_back (v i)).mul_left (x i : ℂ))
  rw [pairing_apply, Rat.cast_sum]
  simp only [Rat.cast_mul, Rat.cast_intCast, observe, LinearMap.comp_apply, LinearMap.proj_apply]
  apply hh.congr_fun
  intro n
  rw [combine_lifted h u e hu, sum_div]
  simp only [system_pow, mul_div_assoc]

lemma lift_cost (ι : Type) [Fintype ι] (b : ι → ℕ) {B : ℕ}
    (h : (∑ l, b l) * finrank ℚ (space t) < B * Fintype.card ι * finrank ℚ (space r)) :
    (∑ j : ι × Fin (finrank ℚ (space t)), b j.1) < B * finrank ℚ (ι → space r) := by
  simpa [Fintype.sum_prod_type, finrank_pi_fintype, sum_mul, mul_comm (b _),
    mul_assoc] using h

end TruthMines.ExponentialSubspace
