module

public import TruthMines.KugaSatakeContractions.Clifford
public import TruthMines.KugaSatakeContractions.Density
public import Mathlib.Tactic.Linarith

/-!
# The orbit of the auxiliary vector

Right multiplication by the even product uv carries the auxiliary v to
B(u,v)u/q(u) − v under conjugation. These vectors span the entire real
space. The argument does not require the two prescribed auxiliary norms
to lie in the same square class.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace Spin

open CliffordAlgebra KS.Descent

variable {Z X : Type*} [AddCommGroup Z] [Module ℝ Z]
  [AddCommGroup X] [Module ℝ X] {q : QuadraticForm ℝ Z} {v : Z}

/-- At most three parameters fail the two nonvanishing conditions. -/
theorem shift_auxiliary (hv : q v ≠ 0) (z : Z) :
    ∃ a : ℝ, q (z + a • v) ≠ 0 ∧ QuadraticMap.polar q (z + a • v) v ≠ 0 := by
  by_contra hn
  have h (a : ℝ) : q z + (a * a) * q v + a * QuadraticMap.polar q z v = 0 ∨
      QuadraticMap.polar q z v + a * (2 * q v) = 0 := by
    have ha : ¬ (q (z + a • v) ≠ 0 ∧ QuadraticMap.polar q (z + a • v) v ≠ 0) :=
      fun h => hn ⟨a, h⟩
    rw [QuadraticMap.map_add q, QuadraticMap.map_smul, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self] at ha
    simpa only [smul_eq_mul, not_and_or, not_not, two_smul, two_mul] using ha
  apply hv
  rcases h 0 with h₀ | h₀ <;> rcases h 1 with h₁ | h₁ <;>
    rcases h (-1) with h₂ | h₂ <;> rcases h 2 with h₃ | h₃ <;>
    linarith only [h₀, h₁, h₂, h₃]

theorem right_injective {u : Z} (hu : q u ≠ 0) (hv : q v ≠ 0) :
    Function.Injective (LinearMap.mulRight ℝ ((even.ι q).bilin u v)) := by
  intro x y h
  change x * (even.ι q).bilin u v = y * (even.ι q).bilin u v at h
  have e := congrArg (fun c => c * (even.ι q).bilin v u) h
  change x * _ * _ = y * _ * _ at e
  rw [mul_assoc, mul_assoc, EvenHom.contract_mid, EvenHom.contract,
    mul_smul_comm, mul_smul_comm, ← Algebra.commutes, ← Algebra.commutes (R := ℝ) (q u) y,
    ← Algebra.smul_def, ← Algebra.smul_def] at e
  exact smul_right_injective _ hu (smul_right_injective _ hv e)

/-- A single even right multiplication implements the change of auxiliary. -/
theorem turn_auxiliary {u : Z} (hu : q u ≠ 0) (v x : Z) (c : even q) :
    kappa q ((QuadraticMap.polar q u v / q u) • u - v) x c * (even.ι q).bilin u v =
      kappa q v x (c * (even.ι q).bilin u v) := by
  have h : ι q ((QuadraticMap.polar q u v / q u) • u - v) * ι q u = ι q u * ι q v := by
    rw [map_sub, map_smul, sub_mul, smul_mul_assoc, ι_sq_scalar,
      Algebra.algebraMap_eq_smul_one, smul_smul, div_mul_cancel₀ _ hu,
      ← Algebra.algebraMap_eq_smul_one, ← ι_mul_ι_add_swap, add_sub_cancel_right]
  apply Subtype.ext
  change ι q x * c.val * ι q _ * (ι q u * ι q v) = ι q x * (c.val * (ι q u * ι q v)) * ι q v
  rw [← mul_assoc _ (ι q u), mul_assoc _ (ι q (_ - v)), h, mul_assoc (ι q x) c.val]

/-- Linearity in the usually fixed auxiliary vector. -/
def auxiliaries (q : QuadraticForm ℝ Z) (f : X →ₗ[ℝ] Z) :
    Z →ₗ[ℝ] X →ₗ[ℝ] Module.End ℝ (even q) where
  toFun w := (kappa q w).comp f
  map_add' u w := by
    refine LinearMap.ext fun x => LinearMap.ext fun c => Subtype.ext ?_
    change ι q (f x) * c.val * ι q (u + w) =
      ι q (f x) * c.val * ι q u + ι q (f x) * c.val * ι q w
    rw [map_add, mul_add]
  map_smul' a u := by
    refine LinearMap.ext fun x => LinearMap.ext fun c => Subtype.ext ?_
    change ι q (f x) * c.val * ι q (a • u) = a • (ι q (f x) * c.val * ι q u)
    rw [map_smul, mul_smul_comm]

theorem all_auxiliaries [FiniteDimensional ℝ (even q)] (hv : q v ≠ 0)
    (f : X →ₗ[ℝ] Z) (S : Submodule ℝ (X →ₗ[ℝ] Module.End ℝ (even q)))
    (h : ∀ R : even q ≃ₗ[ℝ] even q, (∃ z, ∀ c, R c = c * z) →
      conjugates ((kappa q v).comp f) R ∈ S) (e : Z) :
    (kappa q e).comp f ∈ S := by
  let K := auxiliaries q f
  have hv' : K v ∈ S := h (.refl ℝ _) ⟨1, fun c => (mul_one c).symm⟩
  obtain ⟨a, hu, hu'⟩ := shift_auxiliary hv e
  let u := e + a • v
  let R := LinearEquiv.ofBijective _ ⟨right_injective hu hv,
    LinearMap.injective_iff_surjective.mp (right_injective hu hv)⟩
  let b := QuadraticMap.polar q u v / q u
  have hb : b ≠ 0 := div_ne_zero hu' hu
  have hw : K (b • u - v) = conjugates ((kappa q v).comp f) R := by
    refine LinearMap.ext fun x => LinearMap.ext fun c => ?_
    rw [conjugates_apply, eq_comm, LinearEquiv.symm_apply_eq, eq_comm]
    exact turn_auxiliary hu v (f x) c
  have hk : K (b • u - v) ∈ S := hw.symm ▸ h R ⟨(even.ι q).bilin u v, fun _ => rfl⟩
  rw [map_sub, map_smul] at hk
  have hz := S.smul_mem b⁻¹ (S.add_mem hk hv')
  rw [sub_add_cancel, inv_smul_smul₀ hb, show u = e + a • v from rfl, map_add, map_smul] at hz
  change K e ∈ S
  have hend := S.add_mem hz (S.smul_mem (-a) hv')
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at hend
  exact hend

end Spin

end TruthMines.KugaSatakeContractions
