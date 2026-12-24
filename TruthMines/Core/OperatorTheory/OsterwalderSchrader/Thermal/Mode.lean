module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Series

/-!
# Selecting a transfer mode from a ratio of two partition functions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- The normalized diagonal of the thermal density matrix. -/
def mass (p : ℕ) (i : T.Index) : ℝ := T.value i ^ p / T.Z p

theorem hasSum_mass {p : ℕ} (hp : 0 < p) : HasSum (T.mass p) 1 := by
  unfold mass
  simpa only [div_self (T.pos p hp).ne'] using (T.powers p hp).div_const (T.Z p)

theorem mass_nonneg {p : ℕ} (hp : 0 < p) (i : T.Index) : 0 ≤ T.mass p i :=
  div_nonneg (pow_nonneg (T.nonneg i) p) (T.pos p hp).le

theorem mass_le_one {p : ℕ} (hp : 0 < p) (i : T.Index) : T.mass p i ≤ 1 :=
  le_hasSum (T.hasSum_mass hp) i (fun j _ => T.mass_nonneg hp j)

theorem mass_complement {p : ℕ} (hp : 0 < p) {i j : T.Index} (hj : j ≠ i) :
    T.mass p j ≤ 1 - T.mass p i := by
  classical
  have hx := le_hasSum (hasSum_ite_sub_hasSum (T.hasSum_mass hp) i) j
    (fun k _ => by split; exact le_rfl; exact T.mass_nonneg hp _)
  simpa only [ite_eq_right hj] using hx

/-- Pick one mode at least as heavy as the purity. This step does not
presuppose simplicity or a spectral gap. -/
theorem exists_heavy_mode {p : ℕ} (hp : 0 < p) :
    ∃ i, 0 < T.value i ∧ 1 - T.mass p i ≤ T.defect p * T.mass p i := by
  have h₂ : HasSum (fun i => (T.value i ^ p)^2) (T.Z (2*p)) := by
    refine (T.powers (2*p) (by omega)).congr_fun fun i => ?_
    rw [← pow_mul, Nat.mul_comm]
  have hz := T.pos p hp
  have hz₂ := T.pos (2*p) (by omega)
  obtain ⟨i, hval, hi⟩ := exists_mode_of_sq_sum (T.powers p hp) h₂
    (fun j => pow_nonneg (T.nonneg j) _) hz hz₂
  have hi' : 0 < T.value i := (T.nonneg i).lt_of_ne (by
    intro he; rw [← he, zero_pow hp.ne'] at hval; exact lt_irrefl _ hval)
  refine ⟨i, hi', ?_⟩
  unfold mass defect
  have heq : T.Z p ^ 2 / T.Z (2*p) * (T.value i ^ p / T.Z p) =
      T.value i ^ p * T.Z p / T.Z (2*p) := by
    field_simp
  have hx := (le_div_iff₀ hz₂).mpr (by simpa using hi :
    1 * T.Z (2*p) ≤ T.value i ^ p * T.Z p)
  rw [sub_mul, heq, one_mul]
  exact sub_le_sub hx le_rfl

/-- The purity defect is nonnegative even without a smallness assumption. -/
theorem defect_nonneg {p : ℕ} (hp : 0 < p) : 0 ≤ T.defect p := by
  obtain ⟨i, hi, hx⟩ := T.exists_heavy_mode hp
  exact nonneg_of_mul_nonneg_left
    ((sub_nonneg.mpr (T.mass_le_one hp i)).trans hx)
    (show 0 < T.mass p i from div_pos (pow_pos hi _) (T.pos _ hp))

theorem suppress_other {p : ℕ} (hp : 0 < p) {b : ℝ} (hb : 0 ≤ b)
    (hd : T.defect p ≤ b^p) {i : T.Index}
    (hi : 1 - T.mass p i ≤ T.defect p * T.mass p i) {j : T.Index} (hj : j ≠ i) :
    T.value j ≤ b * T.value i := by
  have hle := (T.mass_complement hp hj).trans
    (hi.trans (mul_le_mul_of_nonneg_right hd (T.mass_nonneg hp i)))
  unfold mass at hle
  rw [← mul_div_assoc] at hle
  apply (pow_le_pow_iff_left₀ (T.nonneg j) (mul_nonneg hb (T.nonneg i)) hp.ne').mp
  rw [mul_pow]
  exact (div_le_div_iff_of_pos_right (T.pos p hp)).mp hle

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
