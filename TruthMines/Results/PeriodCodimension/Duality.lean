module

public import TruthMines.Results.PeriodCodimension.Statement
public import TruthMines.Results.PeriodCodimension.Products
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Symmetry of the dimensions for a multiplication pairing. -/

public section

namespace TruthMines.Results.PeriodCodimension

open MvPolynomial Finset Function

variable {σ K : Type*} [Fintype σ] [Field K]

omit [Fintype σ] in
/-- Forgetting the equations leaves the specified homogeneous space. -/
theorem slice_le (φ : MvPolynomial σ K →ₗ[K] K) (a b : ℕ) :
    slice φ a b ≤ homogeneousSubmodule σ K a := fun _ h => h.1

private noncomputable def form (φ : MvPolynomial σ K →ₗ[K] K) (a b : ℕ) :
    homogeneousSubmodule σ K a →ₗ[K] homogeneousSubmodule σ K b →ₗ[K] K :=
  (((LinearMap.mul K (MvPolynomial σ K)).compr₂ φ).compl₂
    (homogeneousSubmodule σ K b).subtype).comp (homogeneousSubmodule σ K a).subtype

omit [Fintype σ] in
private theorem form_apply (φ : MvPolynomial σ K →ₗ[K] K) (a b : ℕ)
    (x : homogeneousSubmodule σ K a) (y : homogeneousSubmodule σ K b) :
    form φ a b x y = φ (x.val * y.val) := rfl

omit [Fintype σ] in
private theorem ker_form (φ : MvPolynomial σ K →ₗ[K] K) (a b : ℕ) :
    (form φ a b).ker.map (homogeneousSubmodule σ K a).subtype = slice φ a b := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x.property,fun y hy => ?_⟩
    have he : form φ a b x = 0 := hx
    exact (form_apply φ a b x ⟨y,hy⟩).symm.trans (DFunLike.congr_fun he _)
  · rintro ⟨hp,h⟩
    refine ⟨⟨p,hp⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    apply LinearMap.ext
    intro y
    rw [form_apply]
    exact h _ y.property

private theorem cost_range (φ : MvPolynomial σ K →ₗ[K] K) (a b : ℕ) :
    cost a (slice φ a b) = Module.finrank K (form φ a b).range := by
  let _ := finite_forms (le_refl (homogeneousSubmodule σ K a))
  unfold cost size
  rw [← ker_form, Submodule.finrank_map_subtype_eq, sub_eq_iff_eq_add]
  exact_mod_cast (form φ a b).finrank_range_add_finrank_ker.symm

/-- The two contraction ranks agree over any field. -/
theorem cost_swap (φ : MvPolynomial σ K →ₗ[K] K) (a b : ℕ) :
    cost a (slice φ a b) = cost b (slice φ b a) := by
  let _ := finite_forms (le_refl (homogeneousSubmodule σ K a))
  let _ := finite_forms (le_refl (homogeneousSubmodule σ K b))
  have hf : form φ b a = (form φ a b).flip := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro x
    rw [LinearMap.flip_apply, form_apply, form_apply, mul_comm]
  rw [cost_range, cost_range, hf, ← LinearMap.dualAnnihilator_ker_eq_range_flip]
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (form φ a b).ker
  have hr := (form φ a b).finrank_range_add_finrank_ker
  exact congrArg Nat.cast (show Module.finrank K (form φ a b).range =
    Module.finrank K (form φ a b).ker.dualAnnihilator by omega)

omit [Fintype σ] in
/-- In the kernel of a product pairing one can transfer a factor
from the test form to the left slot. -/
theorem extend_slice (φ : MvPolynomial σ K →ₗ[K] K) {a b n : ℕ} :
    slice φ a (n+b) * homogeneousSubmodule σ K n ≤ slice φ (a+n) b := by
  apply Submodule.mul_le.mpr
  rintro x ⟨hx,h⟩ y hy
  refine ⟨hx.mul hy,fun z hz => ?_⟩
  rw [mul_assoc]
  exact h _ (((mem_homogeneousSubmodule _ _).mp hy).mul hz)

end TruthMines.Results.PeriodCodimension
