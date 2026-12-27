module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalAdjacent

/-!
# A cubic compression estimate with an arbitrary trial vector

Only an upper Rayleigh bound is needed for the slab. In particular the
compression inequality applies also to symmetric indefinite kernels.
The last result specializes it to powers of a positive thermal transfer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace SlabTriangle

/-- Real part of the quadratic form on the trial vector. -/
def trial (T : H →L[ℂ] H) (e : H) : ℝ := (⟪e, T e⟫_ℂ).re

/-- In a cyclic three-step trace, this subtraction removes the trial
line at every cut. The expression also makes sense without a trace. -/
def centered (T : H →L[ℂ] H) (e : H) (z : ℝ) : ℝ :=
  z - 3 * trial T (T e) + 3 * trial T e * ‖T e‖^2 - trial T e ^ 3

variable {T : H →L[ℂ] H} {e : H} {l z x : ℝ}

private theorem trial_shift
    (hs : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ) (e : H) (c : ℝ) :
    trial T (T e + (c : ℂ) • e) =
      trial T (T e) + 2 * c * ‖T e‖^2 + c^2 * trial T e := by
  have h : (⟪T e, T e⟫_ℂ).re = ‖T e‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  unfold trial
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    ← hs e (T e)]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_ofReal, h]
  ring

private theorem norm_shift (he : ‖e‖ = 1) (T : H →L[ℂ] H) (c : ℝ) :
    ‖T e + (c : ℂ) • e‖^2 = ‖T e‖^2 + 2*c*trial T e + c^2 := by
  have h : (⟪T e, e⟫_ℂ).re = (⟪e, T e⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  unfold trial
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, he, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, inner_smul_right]
  change ‖T e‖^2 + 2 * ((c : ℂ) * ⟪T e, e⟫_ℂ).re + c^2 = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h]
  ring

/-- One shifted test vector suffices to compare the uncentered cubic
to the Rayleigh cap plus the centered cubic. -/
theorem sub_cube_le (he : ‖e‖ = 1)
    (hs : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ)
    (hl : ∀ v, trial T v ≤ l * ‖v‖^2) (z : ℝ) :
    z - l^3 ≤ centered T e z := by
  have ha := hl e
  rw [he, one_pow, mul_one] at ha
  let c := (l - trial T e) / 2
  have hv := hl (T e + (c : ℂ) • e)
  rw [trial_shift hs, norm_shift he] at hv
  dsimp only [c] at hv
  unfold centered
  linarith only [hv, pow_nonneg (sub_nonneg.mpr ha) 3]

theorem trace_le (he : ‖e‖ = 1)
    (hs : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ)
    (hl : ∀ v, trial T v ≤ l * ‖v‖^2) (hx : 0 ≤ x)
    (hc : centered T e z ≤ x * trial T e ^ 3) :
    z ≤ (1+x)*l^3 := by
  have ha := hl e
  rw [he, one_pow, mul_one] at ha
  have hp := mul_le_mul_of_nonneg_left (Odd.strictMono_pow (by decide : Odd 3) |>.monotone ha) hx
  linarith only [hp, hc, sub_cube_le he hs hl z]

theorem rayleigh_of_norm (h : ∀ v, ‖T v‖ ≤ l * ‖v‖) (v : H) :
    trial T v ≤ l * ‖v‖^2 := by
  calc
    trial T v ≤ ‖v‖ * ‖T v‖ := re_inner_le_norm (𝕜 := ℂ) v (T v)
    _ ≤ ‖v‖ * (l * ‖v‖) := mul_le_mul_of_nonneg_left (h v) (norm_nonneg _)
    _ = _ := by ring

end SlabTriangle

namespace ThermalTransfer

open SlabTriangle

variable [CompleteSpace H] (T : ThermalTransfer H)

theorem exists_triangle_mode (s : ℕ) {e : H} (he : ‖e‖ = 1) {x : ℝ} (hx : 0 ≤ x)
    (hc : centered (T.op ^ s) e (T.Z (3*s)) ≤ x * trial (T.op ^ s) e ^ 3) :
    ∃ i, 0 < T.value i ∧ T.excitation i (3*s) ≤ x := by
  obtain ⟨i, hi, htop⟩ := T.exists_top
  have hpow (n : ℕ) (v : H) : ‖(T.op ^ n) v‖ ≤ T.value i ^ n * ‖v‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (T.norm_op_le _ hi.le (fun j _ => htop j)).trans
        (mul_le_mul_of_nonneg_left ih hi.le)
  have h := trace_le he (T.self_pow s) (rayleigh_of_norm (hpow s)) hx hc
  rw [← pow_mul, Nat.mul_comm s 3, add_comm (1 : ℝ) x] at h
  exact ⟨i, hi, sub_le_iff_le_add.mpr ((div_le_iff₀ (pow_pos hi _)).mpr h)⟩

/-- Transport from a concrete operator and its cyclic trace. -/
theorem triangle_mode_of_eq {s : ℕ} {e : H} (he : ‖e‖ = 1) {x : ℝ} (hx : 0 ≤ x)
    {A : H →L[ℂ] H} {z : ℝ} (ha : T.op = A) (hz : T.Z (3*s) = z)
    (hc : centered (A ^ s) e z ≤ x * trial (A ^ s) e ^ 3) :
    ∃ i, 0 < T.value i ∧ T.excitation i (3*s) ≤ x := by
  subst A z
  exact T.exists_triangle_mode s he hx hc

end ThermalTransfer

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
