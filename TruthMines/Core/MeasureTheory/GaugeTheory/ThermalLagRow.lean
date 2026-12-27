module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalExcitation
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Covariance
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Lehmann

/-!
# A selected row in the periodic lag spectrum

We use width zero and allow the selected transfer eigenvalue to be
unnormalized. The small and large weights refer to the same temperature.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H) {p n i j t d : ℕ}

def lag (p n : ℕ) (A : H →L[ℂ] H) := (T.pair p 0 n A).re

def leg (p n : ℕ) (A : H →L[ℂ] H) (o : T.Index) :=
  ∑' k, T.weight p 0 n A (o,k)

def ReversibleEntries (A : H →L[ℂ] H) : Prop :=
  ∀ a b, ‖⟪T.basis b, A (T.basis a)⟫_ℂ‖ = ‖⟪T.basis a, A (T.basis b)⟫_ℂ‖

theorem reversible_symmetric {A : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) : T.ReversibleEntries A := by
  intro a b
  rw [norm_inner_symm]
  exact congrArg _ (hA (T.basis a) (T.basis b))

theorem lag_sum (h : n < p) (A : H →L[ℂ] H) :
    HasSum (T.weight p 0 n A) (T.lag p n A) :=
  (T.lehmann (by simpa using h : 2*0+n < p) A).1

theorem leg_sum (h : n < p) (A : H →L[ℂ] H) (o : T.Index) :
    HasSum (fun k => T.weight p 0 n A (o,k)) (T.leg p n A o) :=
  (((summable_prod_of_nonneg (T.weight_nonneg (by omega : 0 < p) 0 n A)).mp
    (T.lag_sum h A).summable).1 o).hasSum

theorem leg_zero (p : ℕ) (A : H →L[ℂ] H) (o : T.Index) :
    T.leg p 0 A o = T.mass p o * ‖A (T.basis o)‖^2 := by
  simpa only [leg,weight,mass,mul_zero,zero_add,Nat.sub_zero,pow_zero,mul_one] using
    ((hasSum_sq_basis T.basis (A (T.basis o))).mul_left (T.mass p o)).tsum_eq

theorem leg_nonneg (hp : 0 < p) (n : ℕ) (A : H →L[ℂ] H) (o : T.Index) :
    0 ≤ T.leg p n A o := tsum_nonneg fun _ => T.weight_nonneg hp 0 n A _

theorem legs_sum (h : n < p) (A : H →L[ℂ] H) :
    HasSum (T.leg p n A) (T.lag p n A) := by
  have hs := T.lag_sum h A
  have h1 := ((summable_prod_of_nonneg (T.weight_nonneg (by omega : 0 < p) 0 n A)).mp
    hs.summable).2
  rw [← hs.tsum_eq, hs.summable.tsum_prod]
  exact h1.hasSum

theorem leg_le (h : n < p) (A : H →L[ℂ] H) (o : T.Index) :
    T.leg p n A o ≤ T.lag p n A :=
  le_hasSum (T.legs_sum h A) o fun k _ => T.leg_nonneg (by omega) _ _ _

theorem zero_outside (hp : 0 < p) (A : H →L[ℂ] H) (o : T.Index) :
    T.lag p 0 A - T.leg p 0 A o ≤ (1 - T.mass p o) * ‖A‖^2 := by
  classical
  refine hasSum_le (fun k => ?_) (hasSum_ite_sub_hasSum (T.legs_sum hp A) o)
    ((hasSum_ite_sub_hasSum (T.hasSum_mass hp) o).mul_right (‖A‖^2))
  by_cases h : k = o
  · simp [h]
  simp only [ite_eq_right h,leg_zero]
  apply mul_le_mul_of_nonneg_left _ (T.mass_nonneg hp k)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa only [T.basis.orthonormal.1,mul_one] using A.le_opNorm (T.basis k)

theorem skip (A : H →L[ℂ] H) {o : T.Index} (ho : 0 < T.value o)
    (hn : n + d ≤ p) (k : T.Index) :
    T.weight p 0 (n+d) A (o,k) =
    (T.value k / T.value o)^d * T.weight p 0 n A (o,k) := by
  have h : p-n = p-(n+d)+d := by omega
  simp only [weight,mul_zero,zero_add,h,pow_add,div_pow]
  field_simp

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
