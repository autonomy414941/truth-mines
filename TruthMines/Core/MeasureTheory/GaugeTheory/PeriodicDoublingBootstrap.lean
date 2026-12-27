module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Series
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Mode
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Covariance
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Transfer
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Gap
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Twist
public import TruthMines.Core.MeasureTheory.GaugeTheory.MultistageBlockMixing

/-!
# Periodic Dyadic Doubling Bootstrap, Closed-Interval Secant-Chord Mass-Gap Bridge, and Femto-Volume Correlation Obstruction

This module integrates three foundational components of the boundary-free periodic finite-torus
mass-gap architecture for 4D `SU(N)` Wilson lattice gauge theory in `Core`:

1. **Unconditional 4-Axis Periodic Dyadic Doubling & Isotropic-Cube Mass-Gap Seed**
   (formalizing the spectral power-sum doubling recursion in `Core`):
   - `trace_suppression`, `double_period`, `extrapolate`, `scale_time`, `scale_one_space`,
     `scale_space`, `scale_all`, `d_dyadic`, `d_physical`, `excess_time`, and
     `symmetric_gap_input`: if the single-scale `4:1` periodic partition excess
     `periodicDoublingSeed N β t := Z(t, (4t)³; β)² / Z(2t, (4t)³; β) - 1 ≤ 1/16` holds at a
     single integer scale `t ≥ 1`, then `periodicDoublingSeed N β (2^j * t) ≤ (1/15)*(15/16)^(2^j)`
     and every isotropic 4-cube `r_j = 4 * 2^j * t` satisfies
     `(WilsonThermal.transfer N (spatialBox r_j r_j r_j) hβ).defect r_j ≤ exp (-m * (a * r_j))`
     whenever `m * (a * t) ≤ 1/16`.

2. **End-to-End Closed-Interval `[β_lo, β_hi]` Secant-Chord & Cross-Endpoint Dyadic Mass-Gap Bridge**:
   - `adaptive_mesh_dyadic_symmetric_gap` and `secant_chord_mesh_dyadic_symmetric_gap`: combine
     `MultistageBlockMixing.adaptive_mesh_wilsonThermal_defect_le` and
     `MultistageBlockMixing.secant_chord_mesh_wilsonThermal_defect_le` (which cancels the
     first-order `O(h · |P|)` bulk free-energy slope via Hölder log-convexity) with
     `symmetric_gap_input`, proving that finite rational/interval three-point partition checks
     `≤ 1/16` across a mesh covering `[β_lo, β_hi]` imply uniform exponential isotropic-cube
     purity defect decay `≤ exp (-r_j / (16 * t_max))` across all dyadic scales `j ∈ ℕ` for every
     `β ∈ [β_lo, β_hi]`.

3. **Converse Finite-Period Correlation Obstruction & Exact `SU(2)` Spatial-Center Flip Symmetry
   (Femto-Volume / Deconfined Small-Torus No-Go Theorem)**:
   - `excess_time_iter` and `defect_128_le_inv_10000_of_defect_le_sixteenth`: iterating fixed-space
     time doubling `7` times (`t → 128 * t`) from `(WilsonThermal.transfer N S hβ).defect t ≤ 1/16`
     forces `(WilsonThermal.transfer N S hβ).defect (128 * t) ≤ 1 / 10000`.
   - `wilsonThermal_connectedMoment_128_le` and
     `wilsonThermal_defect_gt_sixteenth_of_connectedMoment`: for any width-`0` `SpatialTest S N 0`
     with unit-bounded moments on `(128 * t, S)`, `(WilsonThermal.transfer N S hβ).defect t ≤ 1/16`
     forces `‖X.connectedMoment β (128 * t) (32 * t)‖ ≤ 2001 / 10000`; contrapositively, whenever
     a zero-mean spatial slice observable (such as a spatial Polyakov loop in the femto-volume /
     weak-coupling regime `S_j ≪ ξ(β)`) retains correlation `> 2001 / 10000` at lag `32 * t`,
     `1 / 16 < (WilsonThermal.transfer N S hβ).defect t` holds unconditionally.
   - `globalSpatialSeam`, `boundarySign_globalSpatialSeam`, `boltzmannWeight_flipConfig_globalSpatialSeam`,
     and `wilsonExpectation_eq_zero_of_globalSpatialSeam_odd`: exact `ℤ₂` center-flip invariance of
     4D `SU(2)` periodic Wilson measures across any spatial hyperplane `x_d = v` (`d ≠ 0`),
     enforcing `wilsonExpectation 2 L β F = 0` identically for all spatial Polyakov loops.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open WilsonTransfer

/-! ## Section 1: Spectral Power-Sum Doubling & 4-Axis Periodic Dyadic Bootstrap -/

section SpectralDoubling

variable {ι : Type*}

/-- Removing one mode before bounding the second moment keeps the factor two. -/
theorem spectral_row_sq_bound {f : ι → ℝ} {a b : ℝ} (h : HasSum f a)
    (h₂ : HasSum (fun i => f i ^ 2) b) (hn : ∀ i, 0 ≤ f i) (i : ι) :
    b - f i ^ 2 ≤ (a - f i) ^ 2 := by
  classical
  have hi := hasSum_ite_sub_hasSum h i
  have hi₂ := hasSum_ite_sub_hasSum h₂ i
  rw [sq (a - f i)]
  apply hasSum_le _ hi₂ (hi.mul_right (a - f i))
  intro j
  have hj := le_hasSum hi j (fun _ _ => by split; exact le_rfl; exact hn _)
  by_cases he : j = i
  · simp [he]
  · simpa only [ite_eq_right he, sq] using
      mul_le_mul_of_nonneg_left hj (hn j)

/-- Sharp quadratic trace-deficit suppression: `2 * (b² - c) ≤ (a² - b)²` for nonnegative summable
mode weights `f i ≥ 0` with `a = ∑ f i`, `b = ∑ (f i)²`, `c = ∑ (f i)⁴`. -/
theorem spectral_trace_suppression {f : ι → ℝ} {a b c : ℝ} (h : HasSum f a)
    (h₂ : HasSum (fun i => f i ^ 2) b)
    (h₄ : HasSum (fun i => (f i ^ 2) ^ 2) c) (hn : ∀ i, 0 ≤ f i) :
    2 * (b ^ 2 - c) ≤ (a ^ 2 - b) ^ 2 := by
  have hl := ((h₂.mul_right b).sub h₄).mul_left 2
  have hr := ((h.mul_right a).sub h₂).mul_left (a ^ 2 - b)
  rw [← sq b] at hl
  rw [← sq a, ← sq] at hr
  apply hasSum_le _ hl hr
  intro i
  have hi := spectral_row_sq_bound h h₂ hn i
  have hz := sub_nonneg.mpr (le_hasSum h i (fun k _ => hn k))
  have hs : 2 * (f i * (a - f i)) ≤ a ^ 2 - b := by nlinarith only [hi]
  calc
    2 * (f i ^ 2 * b - (f i ^ 2) ^ 2)
        = 2 * (f i ^ 2 * (b - f i ^ 2)) := by ring
    _ ≤ 2 * (f i ^ 2 * (a - f i) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
    _ = 2 * (f i * (a - f i)) * (f i * (a - f i)) := by ring
    _ ≤ (a ^ 2 - b) * (f i * (a - f i)) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg (hn i) hz)
    _ = (a ^ 2 - b) * (f i * a - f i ^ 2) := by ring

end SpectralDoubling

section ThermalPeriodDoubling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem thermalTransfer_double_period (T : ThermalTransfer H) {p : ℕ} (hp : 0 < p) :
    2 * (T.Z (2 * p) ^ 2 - T.Z (2 * (2 * p))) ≤ (T.Z p ^ 2 - T.Z (2 * p)) ^ 2 := by
  apply spectral_trace_suppression (T.powers p hp) _ _ (fun i => pow_nonneg (T.nonneg i) p)
  · refine (T.powers (2 * p) (by omega)).congr_fun fun i => ?_
    rw [← pow_mul, Nat.mul_comm]
  · refine (T.powers (2 * (2 * p)) (by omega)).congr_fun fun i => ?_
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring

theorem thermalTransfer_extrapolate (T : ThermalTransfer H) {p : ℕ} (hp : 0 < p) :
    T.Z (2 * p) ^ 3 ≤ T.Z (2 * (2 * p)) * T.Z p ^ 2 := by
  have hcs (r s t : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (he : r + r = s + t) :
      T.Z r ^ 2 ≤ T.Z s * T.Z t := by
    have h := ThermalTransfer.squared_trace_le (T.powers r hr) (T.powers s hs)
      (T.powers t ht) (fun i => pow_nonneg (T.nonneg i) _)
      (fun i => pow_nonneg (T.nonneg i) _) (fun i => by
        rw [Real.norm_eq_abs, sq_abs, sq, ← pow_add, he, pow_add])
    rwa [Real.norm_eq_abs, sq_abs] at h
  have h₁ := hcs (2 * p) p (3 * p) (by omega) hp (by omega) (by omega)
  have h₂ := hcs (3 * p) (2 * p) (2 * (2 * p)) (by omega) (by omega) (by omega) (by omega)
  apply le_of_mul_le_mul_right _ (T.pos (2 * p) (by omega))
  calc
    T.Z (2 * p) ^ 3 * T.Z (2 * p) = (T.Z (2 * p) ^ 2) ^ 2 := by ring
    _ ≤ (T.Z p * T.Z (3 * p)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = T.Z p ^ 2 * T.Z (3 * p) ^ 2 := mul_pow _ _ _
    _ ≤ T.Z p ^ 2 * (T.Z (2 * p) * T.Z (2 * (2 * p))) :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = T.Z (2 * (2 * p)) * T.Z p ^ 2 * T.Z (2 * p) := by ring

end ThermalPeriodDoubling

/-- Explicit 3D spatial extent tuple `(x, y, z)`. -/
def spatialBox (x y z : ℕ) : Fin 3 → ℕ :=
  Fin.cons x (Fin.cons y (fun _ : Fin 1 => z))

instance instSpatialBoxNeZero (x y z : ℕ) [NeZero x] [NeZero y] [NeZero z] (i : Fin 3) :
    NeZero (spatialBox x y z i) := by
  fin_cases i
  · exact ‹NeZero x›
  · exact ‹NeZero y›
  · exact ‹NeZero z›

private instance instNeZeroTwoMul' (m : ℕ) [NeZero m] : NeZero (2 * m) :=
  ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩

private instance instNeZeroPowTwoMul (j t : ℕ) [NeZero t] : NeZero (2 ^ j * t) :=
  ⟨mul_ne_zero (pow_ne_zero j two_ne_zero) (NeZero.ne t)⟩

private instance instNeZero128Mul (t : ℕ) [NeZero t] : NeZero (128 * t) :=
  ⟨mul_ne_zero (by decide) (NeZero.ne t)⟩

/-- Periodic 4D Wilson partition function on `(t, x, y, z)`. -/
def periodicBoxZ (N : ℕ) (β : ℝ) (t x y z : ℕ)
    [NeZero t] [NeZero x] [NeZero y] [NeZero z] : ℝ :=
  partitionFunction N (Fin.cons t (spatialBox x y z)) β

/-- Periodic purity `Z(2t, x, y, z) / Z(t, x, y, z)²`. -/
def periodicPurity (N : ℕ) (β : ℝ) (t x y z : ℕ)
    [NeZero t] [NeZero x] [NeZero y] [NeZero z] : ℝ :=
  periodicBoxZ N β (2 * t) x y z / periodicBoxZ N β t x y z ^ 2

/-- Periodic doubling excess `Z(t, x, y, z)² / Z(2t, x, y, z) - 1`. -/
def periodicExcess (N : ℕ) (β : ℝ) (t x y z : ℕ)
    [NeZero t] [NeZero x] [NeZero y] [NeZero z] : ℝ :=
  periodicBoxZ N β t x y z ^ 2 / periodicBoxZ N β (2 * t) x y z - 1

/-- The `4:1` periodic dyadic doubling seed `Z(t, 4t, 4t, 4t; β)² / Z(2t, 4t, 4t, 4t; β) - 1`. -/
def periodicDoublingSeed (N : ℕ) (β : ℝ) (t : ℕ) [NeZero t] : ℝ :=
  periodicExcess N β t (2 * (2 * t)) (2 * (2 * t)) (2 * (2 * t))

section PeriodicBoxScaling

variable (N : ℕ)

theorem periodicBoxZ_pos (β : ℝ) (t x y z : ℕ) [NeZero t] [NeZero x] [NeZero y] [NeZero z] :
    0 < periodicBoxZ N β t x y z :=
  partitionFunction_pos _ _ _

theorem periodicBoxZ_trace {β : ℝ} (hβ : 0 ≤ β) (t x y z : ℕ)
    [NeZero t] [NeZero x] [NeZero y] [NeZero z] :
    (WilsonThermal.transfer N (spatialBox x y z) hβ).Z t = periodicBoxZ N β t x y z :=
  WilsonThermal.Z_eq N (spatialBox x y z) hβ t

theorem periodicBoxZ_swap (β : ℝ) (t x y z : ℕ) [NeZero t] [NeZero x] [NeZero y] [NeZero z] :
    periodicBoxZ N β x t y z = periodicBoxZ N β t x y z := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have he : Fin.cons x (spatialBox t y z) = (Fin.cons t (spatialBox x y z)) ∘ σ := by
    funext i; fin_cases i <;> rfl
  let := instNeZeroCompPerm (Fin.cons t (spatialBox x y z)) σ
  exact (partitionFunction_congr he β).trans (partitionFunction_comp_perm N σ _ β)

theorem periodicBoxZ_rotate (β : ℝ) (t x y z : ℕ) [NeZero t] [NeZero x] [NeZero y] [NeZero z] :
    periodicBoxZ N β t y z x = periodicBoxZ N β t x y z := by
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans (Equiv.swap 1 2)
  have he : Fin.cons t (spatialBox y z x) = (Fin.cons t (spatialBox x y z)) ∘ σ := by
    funext i; fin_cases i <;> rfl
  let := instNeZeroCompPerm (Fin.cons t (spatialBox x y z)) σ
  exact (partitionFunction_congr he β).trans (partitionFunction_comp_perm N σ _ β)

theorem periodicExcess_eq_defect {β : ℝ} (hβ : 0 ≤ β) (t x y z : ℕ)
    [NeZero t] [NeZero x] [NeZero y] [NeZero z] :
    (WilsonThermal.transfer N (spatialBox x y z) hβ).defect t = periodicExcess N β t x y z :=
  WilsonThermal.defect_eq N (spatialBox x y z) hβ t

theorem periodicDoublingSeed_eq_defect {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) [NeZero t] :
    (WilsonThermal.transfer N (spatialBox (2 * (2 * t)) (2 * (2 * t)) (2 * (2 * t))) hβ).defect t =
      periodicDoublingSeed N β t :=
  periodicExcess_eq_defect N hβ t _ _ _

theorem periodicBoxZ_double_le {β : ℝ} (hβ : 0 ≤ β) (t x y z : ℕ)
    [NeZero t] [NeZero x] [NeZero y] [NeZero z] :
    periodicBoxZ N β (2 * t) x y z ≤ periodicBoxZ N β t x y z ^ 2 := by
  have h := (WilsonThermal.transfer N (spatialBox x y z) hβ).defect_nonneg (NeZero.pos t)
  rw [periodicExcess_eq_defect, periodicExcess, sub_nonneg,
    le_div_iff₀ (periodicBoxZ_pos _ _ _ _ _ _), one_mul] at h
  exact h

private theorem cube_compare {a b c e : ℝ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hl : b ^ 3 ≤ e * a ^ 2) (hu : c ≤ a ^ 2) :
    1 - e / c ^ 2 ≤ 3 * (1 - b / a ^ 2) := by
  have h : (b / a ^ 2) ^ 3 ≤ e / c ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      b ^ 3 * c ^ 2 ≤ (e * a ^ 2) * c ^ 2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
      _ ≤ (e * a ^ 2) * (a ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hu 2) (by positivity)
      _ = e * (a ^ 2) ^ 3 := by ring
  by_cases hb : 0 ≤ b
  · have hw : 0 ≤ (b / a ^ 2 - 1) ^ 2 * (b / a ^ 2 + 2) := by positivity
    linarith only [h, show (b / a ^ 2) ^ 3 - 3 * (b / a ^ 2) + 2 ≥ 0 by
      convert hw using 1; ring]
  · have h₀ := div_nonpos_of_nonpos_of_nonneg (not_le.mp hb).le (sq_nonneg a)
    have h₁ : 0 < e / c ^ 2 := by positivity
    linarith only [h₀, h₁]

theorem periodicPurity_scale_time {β : ℝ} (hβ : 0 ≤ β) (t x y z : ℕ)
    [NeZero t] [NeZero x] [NeZero y] [NeZero z] :
    2 * (1 - periodicPurity N β (2 * t) x y z) ≤ periodicExcess N β t x y z ^ 2 := by
  have h := thermalTransfer_double_period
    (WilsonThermal.transfer N (spatialBox x y z) hβ) (NeZero.pos t)
  rw [periodicBoxZ_trace, periodicBoxZ_trace, periodicBoxZ_trace] at h
  have hb := periodicBoxZ_pos N β (2 * t) x y z
  unfold periodicPurity periodicExcess
  rw [div_sub_one hb.ne', div_pow, one_sub_div (pow_ne_zero 2 hb.ne'), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem periodicPurity_scale_one_space {β : ℝ} (hβ : 0 ≤ β) (t y z : ℕ)
    [NeZero t] [NeZero y] [NeZero z] :
    1 - periodicPurity N β t y z (2 * (2 * t)) ≤
      3 * (1 - periodicPurity N β t (2 * t) y z) := by
  have he := thermalTransfer_extrapolate
    (WilsonThermal.transfer N (spatialBox (2 * t) y z) hβ) (NeZero.pos t)
  rw [periodicBoxZ_trace, periodicBoxZ_trace, periodicBoxZ_trace,
    periodicBoxZ_swap N β (2 * t) (2 * (2 * t)) y z] at he
  have hc := periodicBoxZ_double_le N hβ (2 * t) t y z
  rw [periodicBoxZ_swap N β t (2 * (2 * t)) y z, periodicBoxZ_swap N β t (2 * t) y z] at hc
  unfold periodicPurity
  rw [periodicBoxZ_rotate N β (2 * t) (2 * (2 * t)) y z,
    periodicBoxZ_rotate N β t (2 * (2 * t)) y z]
  exact cube_compare (periodicBoxZ_pos _ _ _ _ _ _) (periodicBoxZ_pos _ _ _ _ _ _)
    (periodicBoxZ_pos _ _ _ _ _ _) he hc

theorem periodicPurity_scale_space {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) [NeZero t] :
    1 - periodicPurity N β t (2 * (2 * t)) (2 * (2 * t)) (2 * (2 * t)) ≤
      27 * (1 - periodicPurity N β t (2 * t) (2 * t) (2 * t)) := by
  have h₁ := periodicPurity_scale_one_space N hβ t (2 * t) (2 * t)
  have h₂ := periodicPurity_scale_one_space N hβ t (2 * t) (2 * (2 * t))
  have h₃ := periodicPurity_scale_one_space N hβ t (2 * (2 * t)) (2 * (2 * t))
  linarith only [h₁, h₂, h₃]

theorem periodicDoublingSeed_nonneg {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) [NeZero t] :
    0 ≤ periodicDoublingSeed N β t := by
  unfold periodicDoublingSeed
  rw [← periodicExcess_eq_defect N hβ]
  exact (WilsonThermal.transfer _ _ hβ).defect_nonneg (NeZero.pos t)

private theorem invert_purity {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 16)
    (h : 2 * (1 - b / a ^ 2) ≤ 27 * x ^ 2) :
    a ^ 2 / b - 1 ≤ 15 * x ^ 2 := by
  have hl : 9 / 10 ≤ b / a ^ 2 := by nlinarith only [h, mul_self_le_mul_self hx hx']
  have hl' := mul_le_mul_of_nonneg_left hl (sq_nonneg x)
  have hh : 1 ≤ (15 * x ^ 2 + 1) * (b / a ^ 2) := by nlinarith only [h, hl']
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos ha), one_mul] at hh
  rw [sub_le_iff_le_add, div_le_iff₀ hb]
  exact hh

/-- **One-Step 4-Axis Dyadic Quadratic Contraction (`t ↦ 2t` with `(4t)³ ↦ (8t)³`)**: -/
theorem periodicDoublingSeed_scale_all {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) [NeZero t]
    (hd : periodicDoublingSeed N β t ≤ 1 / 16) :
    periodicDoublingSeed N β (2 * t) ≤ 15 * periodicDoublingSeed N β t ^ 2 := by
  have h₀ := periodicPurity_scale_time N hβ t (2 * (2 * t)) (2 * (2 * t)) (2 * (2 * t))
  have h₁ := periodicPurity_scale_space N hβ (2 * t)
  change periodicBoxZ N β (2 * t) (2 * (2 * (2 * t))) (2 * (2 * (2 * t))) (2 * (2 * (2 * t))) ^ 2 /
    periodicBoxZ N β (2 * (2 * t)) (2 * (2 * (2 * t))) (2 * (2 * (2 * t))) (2 * (2 * (2 * t))) - 1 ≤ _
  apply invert_purity (periodicBoxZ_pos _ _ _ _ _ _) (periodicBoxZ_pos _ _ _ _ _ _)
    (periodicDoublingSeed_nonneg N hβ t) hd
  change 2 * (1 - periodicPurity N β (2 * t) (2 * (2 * (2 * t))) (2 * (2 * (2 * t)))
    (2 * (2 * (2 * t)))) ≤ _
  unfold periodicDoublingSeed
  linarith only [h₀, h₁]

private theorem iterate_quad_15 {f : ℕ → ℝ} (hn : ∀ j, 0 ≤ f j)
    (h : ∀ j, f j ≤ 1 / 16 → f (j + 1) ≤ 15 * f j ^ 2)
    (h₀ : f 0 ≤ 1 / 16) (j : ℕ) :
    f j ≤ 1 / 16 ∧ 15 * f j ≤ (15 * f 0) ^ (2 ^ j : ℕ) := by
  induction j with
  | zero => simpa using h₀
  | succ j ih =>
    have hj := h j ih.1
    constructor
    · nlinarith only [hj, mul_self_le_mul_self (hn j) ih.1]
    · rw [pow_succ, pow_mul]
      calc
        15 * f (j + 1) ≤ (15 * f j) ^ 2 := by linarith only [hj]
        _ ≤ ((15 * f 0) ^ (2 ^ j : ℕ)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (hn j)) ih.2 2

private theorem periodicDoublingSeed_align {u v : ℕ} [NeZero u] [NeZero v]
    {β : ℝ} (e : u = v) :
    periodicDoublingSeed N β u = periodicDoublingSeed N β v := by
  subst v; rfl

theorem periodicDoublingSeed_dyadic {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) [NeZero t]
    (h : periodicDoublingSeed N β t ≤ 1 / 16) (j : ℕ) :
    periodicDoublingSeed N β (2 ^ j * t) ≤ 1 / 16 ∧
      15 * periodicDoublingSeed N β (2 ^ j * t) ≤
        (15 * periodicDoublingSeed N β t) ^ (2 ^ j : ℕ) := by
  have hstep (i : ℕ) (hi : periodicDoublingSeed N β (2 ^ i * t) ≤ 1 / 16) :
      periodicDoublingSeed N β (2 ^ (i + 1) * t) ≤
        15 * periodicDoublingSeed N β (2 ^ i * t) ^ 2 := by
    have heq : 2 ^ (i + 1) * t = 2 * (2 ^ i * t) := by rw [pow_succ', mul_assoc]
    rw [periodicDoublingSeed_align N heq]
    exact periodicDoublingSeed_scale_all N hβ (2 ^ i * t) hi
  have h₀ : periodicDoublingSeed N β (2 ^ 0 * t) = periodicDoublingSeed N β t := by simp
  have hi := iterate_quad_15 (f := fun i => periodicDoublingSeed N β (2 ^ i * t))
    (fun i => periodicDoublingSeed_nonneg N hβ _) hstep (h₀.trans_le h) j
  simpa only [h₀] using hi

theorem periodicDoublingSeed_physical {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) [NeZero t]
    {m a : ℝ} (h : periodicDoublingSeed N β t ≤ 1 / 16)
    (hm : m * (a * t) ≤ 1 / 16) (j : ℕ) :
    15 * periodicDoublingSeed N β (2 ^ j * t) ≤
      Real.exp (-m * (a * ((2 ^ j * t : ℕ) : ℝ))) := by
  have hs : 15 * periodicDoublingSeed N β t ≤ Real.exp (-m * (a * t)) := by
    linarith only [h, hm, Real.add_one_le_exp (-m * (a * t))]
  refine (periodicDoublingSeed_dyadic N hβ t h j).2.trans ?_
  have he : -m * (a * ((2 ^ j * t : ℕ) : ℝ)) = ((2 ^ j : ℕ) : ℝ) * (-m * (a * t)) := by
    push_cast; ring
  rw [he, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (periodicDoublingSeed_nonneg N hβ t)) hs _

/-- **One-Step Fixed-Space Time-Period Quadratic Contraction**: -/
theorem periodicExcess_scale_time {β : ℝ} (hβ : 0 ≤ β) (t x y z : ℕ)
    [NeZero t] [NeZero x] [NeZero y] [NeZero z]
    (h : periodicExcess N β t x y z ≤ 1 / 16) :
    periodicExcess N β (2 * t) x y z ≤ 15 * periodicExcess N β t x y z ^ 2 := by
  have hn := (WilsonThermal.transfer N (spatialBox x y z) hβ).defect_nonneg (NeZero.pos t)
  rw [periodicExcess_eq_defect] at hn
  refine invert_purity (periodicBoxZ_pos N β (2 * t) x y z)
    (periodicBoxZ_pos N β (2 * (2 * t)) x y z) hn h ?_
  exact (periodicPurity_scale_time N hβ t x y z).trans
    (by nlinarith only [sq_nonneg (periodicExcess N β t x y z)])

/-- **Isotropic 4-Cube `r_j = 4 · 2^j · t` Exponential Thermal Defect Decay from a Single Seed**: -/
theorem symmetric_gap_of_periodicDoublingSeed {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) [NeZero t]
    {m a : ℝ} (h : periodicDoublingSeed N β t ≤ 1 / 16)
    (hm : m * (a * t) ≤ 1 / 16) (j : ℕ) :
    let r := 2 * (2 * (2 ^ j * t))
    (WilsonThermal.transfer N (spatialBox r r r) hβ).defect r ≤
      Real.exp (-m * (a * (r : ℝ))) := by
  let u := 2 ^ j * t
  let r := 2 * (2 * u)
  have h₀ : periodicExcess N β u r r r ≤ 1 / 16 := (periodicDoublingSeed_dyadic N hβ t h j).1
  have h₁ := periodicExcess_scale_time N hβ u r r r h₀
  have hn : ∀ v : ℕ, ∀ [NeZero v], 0 ≤ periodicExcess N β v r r r := by
    intro v _
    rw [← periodicExcess_eq_defect N hβ v r r r]
    exact (WilsonThermal.transfer _ _ hβ).defect_nonneg (NeZero.pos v)
  have hs : periodicExcess N β (2 * u) r r r ≤ 1 / 16 := by
    nlinarith only [h₁, mul_self_le_mul_self (hn u) h₀]
  have h₂ := periodicExcess_scale_time N hβ (2 * u) r r r hs
  have ha : 15 * periodicExcess N β u r r r ≤ Real.exp (-m * (a * (u : ℝ))) :=
    periodicDoublingSeed_physical N hβ t h hm j
  have hb : 15 * periodicExcess N β (2 * u) r r r ≤ Real.exp (-m * (a * (u : ℝ))) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (by norm_num) (hn u)) ha 2)
    linarith only [h₁]
  change (WilsonThermal.transfer N (spatialBox r r r) hβ).defect r ≤ Real.exp (-m * (a * (r : ℝ)))
  rw [periodicExcess_eq_defect N hβ r r r r]
  have he : -m * (a * (r : ℝ)) = 2 * (2 * (-m * (a * (u : ℝ)))) := by
    dsimp [r]; push_cast; ring
  have ed (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [he, ed, ed]
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (by norm_num) (hn (2 * u))) hb 2)
  change periodicExcess N β (2 * (2 * u)) r r r ≤ _
  nlinarith only [h₂, sq_nonneg (periodicExcess N β (2 * u) r r r)]

/-! ## Section 2: End-to-End Closed-Interval `[β_lo, β_hi]` Secant-Chord Dyadic Mass-Gap Bridge -/

/-- **End-to-End Closed-Interval `[β_lo, β_hi]` Secant-Chord Dyadic Mass-Gap Bridge**:
On a uniform grid `b_k = b₀ + k * h` (`h > 0`, `K > 0`, `b₀ ≤ β_lo`, `β_hi ≤ b₀ + K * h`,
`0 ≤ β_lo`), suppose an adaptive finite scale schedule `t : ℕ → ℕ` (`1 ≤ t k ≤ t_max`) satisfies
at every mesh cell `k < K` both three-point secant-chord partition-ratio bounds `≤ 1 / 16` on
`(t k, (4 * t k)³)` vs `(2 * t k, (4 * t k)³)`. Then **every coupling `β ∈ [β_lo, β_hi]`** admits
`k < K` (`t k ≤ t_max`) and `hβ : 0 ≤ β` such that **for all dyadic scales `j ∈ ℕ`**
(`r_j = 4 * 2^j * t k`),
`(WilsonThermal.transfer N (spatialBox r_j r_j r_j) hβ).defect r_j ≤
  exp (-(r_j : ℝ) / (16 * (t_max : ℝ)))`. -/
theorem secant_chord_mesh_dyadic_symmetric_gap
    {K t_max : ℕ} (hK : 0 < K)
    (b₀ h : ℝ) (hh : 0 < h)
    (t : ℕ → ℕ) [∀ k, NeZero (t k)]
    (ht_le : ∀ k < K, t k ≤ t_max)
    {β_lo β_hi : ℝ} (hβ_lo : 0 ≤ β_lo)
    (h_start : b₀ ≤ β_lo) (h_end : β_hi ≤ b₀ + (K : ℝ) * h)
    (h_cert_left : ∀ k < K,
      let s := 2 * (2 * t k)
      partitionFunction N (Fin.cons (t k) (spatialBox s s s)) (b₀ + (k : ℝ) * h) ^ 2 /
        partitionFunction N (Fin.cons (2 * t k) (spatialBox s s s)) (b₀ + (k : ℝ) * h) - 1 ≤
          1 / 16)
    (h_cert_sec : ∀ k < K,
      let s := 2 * (2 * t k)
      partitionFunction N (Fin.cons (t k) (spatialBox s s s)) (b₀ + (k : ℝ) * h + h) ^ 2 *
        partitionFunction N (Fin.cons (2 * t k) (spatialBox s s s)) (b₀ + (k : ℝ) * h - h) /
        partitionFunction N (Fin.cons (2 * t k) (spatialBox s s s)) (b₀ + (k : ℝ) * h) ^ 2 - 1 ≤
          1 / 16) :
    ∀ β : ℝ, β_lo ≤ β → β ≤ β_hi →
      ∃ (k : ℕ) (_ : k < K) (hβ : 0 ≤ β),
        ∀ j : ℕ,
          let r := 2 * (2 * (2 ^ j * t k))
          (WilsonThermal.transfer N (spatialBox r r r) hβ).defect r ≤
            Real.exp (-(r : ℝ) / (16 * (t_max : ℝ))) := by
  let S : ℕ → Fin 3 → ℕ := fun k => spatialBox (2 * (2 * t k)) (2 * (2 * t k)) (2 * (2 * t k))
  have hS_nz : ∀ k j, NeZero (S k j) := fun k j => inferInstance
  intro β h1 h2
  obtain ⟨k, hk, hβ, hdef⟩ := secant_chord_mesh_wilsonThermal_defect_le N hK b₀ h hh t S
    hβ_lo h_start h_end h_cert_left h_cert_sec β h1 h2
  have hseed : periodicDoublingSeed N β (t k) ≤ 1 / 16 := by
    rwa [periodicDoublingSeed_eq_defect N hβ (t k)] at hdef
  have htmax_pos : (0 : ℝ) < (t_max : ℝ) := by
    have htk_pos : 0 < t k := NeZero.pos (t k)
    have hle := ht_le k hk
    exact Nat.cast_pos.mpr (lt_of_lt_of_le htk_pos hle)
  have hm_bound : (1 / (16 * (t_max : ℝ))) * ((1 : ℝ) * (t k : ℝ)) ≤ 1 / 16 := by
    have htk_le : (t k : ℝ) ≤ (t_max : ℝ) := Nat.cast_le.mpr (ht_le k hk)
    rw [one_mul]
    have hdiv : (t k : ℝ) / (t_max : ℝ) ≤ 1 := (div_le_one htmax_pos).mpr htk_le
    calc
      (1 / (16 * (t_max : ℝ))) * (t k : ℝ) = (1 / 16) * ((t k : ℝ) / (t_max : ℝ)) := by ring
      _ ≤ (1 / 16) * 1 := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = 1 / 16 := mul_one _
  refine ⟨k, hk, hβ, fun j => ?_⟩
  have hsym := symmetric_gap_of_periodicDoublingSeed N hβ (t k) hseed hm_bound j
  dsimp only at hsym ⊢
  have hexp_eq : -(1 / (16 * (t_max : ℝ))) * ((1 : ℝ) * ((2 * (2 * (2 ^ j * t k)) : ℕ) : ℝ)) =
      -((2 * (2 * (2 ^ j * t k)) : ℕ) : ℝ) / (16 * (t_max : ℝ)) := by ring
  rwa [hexp_eq] at hsym

private theorem exists_uniform_cell {K : ℕ} (hK : 0 < K) (b₀ h β : ℝ)
    (h0 : b₀ ≤ β) (h1 : β ≤ b₀ + (K : ℝ) * h) :
    ∃ k < K, b₀ + (k : ℝ) * h ≤ β ∧ β ≤ (b₀ + (k : ℝ) * h) + h := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0
      refine ⟨0, by omega, ?_, ?_⟩
      · simp [h0]
      · simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, zero_mul, add_zero] at h1 ⊢
        exact h1
    · by_cases hle : β ≤ b₀ + (K : ℝ) * h
      · obtain ⟨k, hk, ha, hb⟩ := ih (Nat.pos_of_ne_zero hK0) hle
        exact ⟨k, by omega, ha, hb⟩
      · have hgt : b₀ + (K : ℝ) * h < β := lt_of_not_ge hle
        refine ⟨K, by omega, hgt.le, ?_⟩
        push_cast at h1; linarith

/-- **Schedule-Dependent Secant-Chord Mesh Certificate for Arbitrary Aspect-Ratio Seeds**:
On a uniform grid `b_k = b₀ + k * h` (`h > 0`, `K > 0`, `b₀ ≤ β_lo`, `β_hi ≤ b₀ + K * h`,
`0 ≤ β_lo`), if an adaptive schedule `(t k, S k, δ k)` (for instance `S k = (2 * t k)³` with the
period-dependent shape-two thresholds `δ k`) satisfies both three-point secant-chord bounds
`≤ δ k` at every cell `k < K`, then every `β ∈ [β_lo, β_hi]` admits a cell `k < K` and `hβ : 0 ≤ β`
with `(WilsonThermal.transfer N (S k) hβ).defect (t k) ≤ δ k`. -/
theorem secant_chord_mesh_wilsonThermal_defect_le_schedule
    {K : ℕ} (hK : 0 < K)
    (b₀ h : ℝ) (hh : 0 < h)
    (t : ℕ → ℕ) (S : ℕ → Fin 3 → ℕ) (δ : ℕ → ℝ)
    [∀ k, NeZero (t k)] [∀ k j, NeZero (S k j)]
    {β_lo β_hi : ℝ} (hβ_lo : 0 ≤ β_lo)
    (h_start : b₀ ≤ β_lo) (h_end : β_hi ≤ b₀ + (K : ℝ) * h)
    (h_cert_left : ∀ k < K,
      partitionFunction N (Fin.cons (t k) (S k)) (b₀ + (k : ℝ) * h) ^ 2 /
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h) - 1 ≤ δ k)
    (h_cert_sec : ∀ k < K,
      partitionFunction N (Fin.cons (t k) (S k)) (b₀ + (k : ℝ) * h + h) ^ 2 *
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h - h) /
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h) ^ 2 - 1 ≤ δ k) :
    ∀ β : ℝ, β_lo ≤ β → β ≤ β_hi →
      ∃ (k : ℕ) (_ : k < K) (hβ : 0 ≤ β),
        (WilsonThermal.transfer N (S k) hβ).defect (t k) ≤ δ k := by
  intro β h1 h2
  have hβ : 0 ≤ β := hβ_lo.trans h1
  obtain ⟨k, hk, hbk1, hbk2'⟩ :=
    exists_uniform_cell hK b₀ h β (h_start.trans h1) (h2.trans h_end)
  refine ⟨k, hk, hβ, ?_⟩
  have hsc := doublingDefect_le_secant_chord N (S k) (t k) hβ hh hbk1 hbk2'
  have c1 := h_cert_left k hk
  have c2 := h_cert_sec k hk
  rw [sub_le_iff_le_add] at c1 c2
  have hmax : max
      (partitionFunction N (Fin.cons (t k) (S k)) (b₀ + (k : ℝ) * h) ^ 2 /
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h))
      (partitionFunction N (Fin.cons (t k) (S k)) (b₀ + (k : ℝ) * h + h) ^ 2 *
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h - h) /
        partitionFunction N (Fin.cons (2 * t k) (S k)) (b₀ + (k : ℝ) * h) ^ 2) - 1 ≤ δ k := by
    rw [sub_le_iff_le_add]
    exact max_le c1 c2
  exact hsc.trans hmax

end PeriodicBoxScaling

/-! ## Section 3: Converse Finite-Period Correlation Obstruction & `SU(2)` Spatial-Center Flip -/

section FemtoVolumeObstruction

/-- Fixed-space time-doubling defect recursion on any `(WilsonThermal.transfer N S hβ)`:
if `defect t ≤ 1 / 16`, then `defect (2 * t) ≤ 15 * (defect t)²`. -/
theorem wilsonThermal_defect_double_le
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) [NeZero t]
    (h : (WilsonThermal.transfer N S hβ).defect t ≤ 1 / 16) :
    (WilsonThermal.transfer N S hβ).defect (2 * t) ≤
      15 * (WilsonThermal.transfer N S hβ).defect t ^ 2 := by
  let T := WilsonThermal.transfer N S hβ
  have ht : 0 < t := NeZero.pos t
  have hdp := thermalTransfer_double_period T ht
  have hz1 : 0 < T.Z (2 * t) := T.pos (2 * t) (by omega)
  have hz2 : 0 < T.Z (2 * (2 * t)) := T.pos (2 * (2 * t)) (by omega)
  have hd_nn : 0 ≤ T.defect t := T.defect_nonneg ht
  have hpur : 2 * (1 - T.Z (2 * (2 * t)) / T.Z (2 * t) ^ 2) ≤ T.defect t ^ 2 := by
    unfold ThermalTransfer.defect
    rw [div_sub_one hz1.ne', div_pow, one_sub_div (pow_ne_zero 2 hz1.ne'), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hdp (sq_nonneg _)
  have h27 : 2 * (1 - T.Z (2 * (2 * t)) / T.Z (2 * t) ^ 2) ≤ 27 * T.defect t ^ 2 :=
    hpur.trans (by nlinarith only [sq_nonneg (T.defect t)])
  exact invert_purity hz1 hz2 hd_nn h h27

/-- Seven fixed-space time doublings (`t ↦ 128 * t`) from `defect t ≤ 1 / 16` suppress the
periodic transfer defect strictly below `1 / 10000` (`(1/15) * (15/16)^128 < 1 / 10000`). -/
theorem wilsonThermal_defect_128_le_inv_10000
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) [NeZero t]
    (h : (WilsonThermal.transfer N S hβ).defect t ≤ 1 / 16) :
    (WilsonThermal.transfer N S hβ).defect (128 * t) ≤ 1 / 10000 := by
  let f : ℕ → ℝ := fun j => (WilsonThermal.transfer N S hβ).defect (2 ^ j * t)
  have hf_nn : ∀ j, 0 ≤ f j := fun j =>
    (WilsonThermal.transfer N S hβ).defect_nonneg (NeZero.pos (2 ^ j * t))
  have hf0 : f 0 ≤ 1 / 16 := by
    dsimp only [f]
    have h1 : 2 ^ 0 * t = t := one_mul t
    simpa only [h1] using h
  have hstep : ∀ j, f j ≤ 1 / 16 → f (j + 1) ≤ 15 * f j ^ 2 := by
    intro j hj
    dsimp only [f] at hj ⊢
    have heq : 2 ^ (j + 1) * t = 2 * (2 ^ j * t) := by rw [pow_succ', mul_assoc]
    simpa only [heq] using wilsonThermal_defect_double_le N S hβ (2 ^ j * t) hj
  have h7 := (iterate_quad_15 hf_nn hstep hf0 7).2
  have h15f0 : 15 * f 0 ≤ 15 / 16 := by linarith
  have hpow : (15 * f 0) ^ (2 ^ 7 : ℕ) ≤ (15 / 16 : ℝ) ^ (128 : ℕ) :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (hf_nn 0)) h15f0 128
  have hnum : (15 / 16 : ℝ) ^ (128 : ℕ) ≤ 15 * (1 / 10000 : ℝ) := by norm_num
  have h7_le : 15 * f 7 ≤ 15 * (1 / 10000 : ℝ) := (h7.trans hpow).trans hnum
  have heq128 : 2 ^ 7 * t = 128 * t := by ring
  dsimp only [f] at h7_le
  have hf7_eq : (WilsonThermal.transfer N S hβ).defect (2 ^ 7 * t) =
      (WilsonThermal.transfer N S hβ).defect (128 * t) := by congr 1
  rw [hf7_eq] at h7_le
  linarith

/-- **Finite-Period Spatial-Test Correlation Upper Bound (`≤ 2001 / 10000`)**:
If `(WilsonThermal.transfer N S hβ).defect t ≤ 1 / 16`, then on the finite periodic torus
`(128 * t, S)`, every width-`0` `SpatialTest S N 0` with unit-bounded moments
(`‖connectedMoment 0‖ ≤ 1`, `‖connectedMoment (64 * t)‖ ≤ 1`, `fourthMoment ≤ 1`) satisfies
`‖X.connectedMoment β (128 * t) (32 * t)‖ ≤ 2001 / 10000`. -/
theorem wilsonThermal_connectedMoment_128_le
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) [NeZero t]
    (hdef : (WilsonThermal.transfer N S hβ).defect t ≤ 1 / 16)
    (X : WilsonThermal.SpatialTest S N 0)
    (hc0 : ‖X.connectedMoment β (128 * t) 0‖ ≤ 1)
    (hc2 : ‖X.connectedMoment β (128 * t) (64 * t)‖ ≤ 1)
    (h4 : X.fourthMoment β (128 * t) ≤ 1) :
    ‖X.connectedMoment β (128 * t) (32 * t)‖ ≤ 2001 / 10000 := by
  let T := WilsonThermal.transfer N S hβ
  have ht_pos : 0 < t := NeZero.pos t
  have hd128 : T.defect (128 * t) ≤ 1 / 10000 :=
    wilsonThermal_defect_128_le_inv_10000 N S hβ t hdef
  set b : ℝ := (1 / 10 : ℝ) ^ ((1 : ℝ) / (32 * (t : ℝ)))
  have hb_nn : 0 ≤ b := Real.rpow_nonneg (by norm_num) _
  have ht32_ne : (32 : ℝ) * (t : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne t))
  have hb_32 : b ^ (32 * t) = 1 / 10 := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    have hexp : (1 : ℝ) / (32 * (t : ℝ)) * ((32 * t : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [ht32_ne]
    rw [hexp, Real.rpow_one]
  have hb_128 : b ^ (128 * t) = 1 / 10000 := by
    have hmul : 128 * t = (32 * t) * 4 := by omega
    rw [hmul, pow_mul, hb_32]
    norm_num
  have he_b : T.defect (128 * t) ≤ b ^ (128 * t) := by rwa [hb_128]
  have hcov_b := T.covariance_bound (p := 128 * t) (w := 0) (n := 32 * t)
    (by omega) (by omega) hb_nn he_b (X.op β)
  rw [X.covariance_eq hβ (by omega), X.covariance_eq hβ (by omega),
    show 2 * (32 * t) = 64 * t by omega, X.covariance_eq hβ (by omega),
    X.fourth_eq hβ (by omega), hb_32] at hcov_b
  have h4_nn : 0 ≤ X.fourthMoment β (128 * t) := by
    unfold WilsonThermal.SpatialTest.fourthMoment
    exact norm_nonneg _
  have h_add_le : T.defect (128 * t) + 1 / 10 ≤ 1 / 10000 + 1 / 10 := by linarith [hd128]
  have h_term1 : (T.defect (128 * t) + 1 / 10) * ‖X.connectedMoment β (128 * t) 0‖ ≤
      1 / 10000 + 1 / 10 := by
    calc
      (T.defect (128 * t) + 1 / 10) * ‖X.connectedMoment β (128 * t) 0‖
          ≤ (1 / 10000 + 1 / 10) * 1 :=
            mul_le_mul h_add_le hc0 (norm_nonneg _) (by positivity)
      _ = 1 / 10000 + 1 / 10 := mul_one _
  have h_in_sqrt1 : T.defect (128 * t) * X.fourthMoment β (128 * t) ≤ (1 / 100 : ℝ) ^ 2 := by
    calc
      T.defect (128 * t) * X.fourthMoment β (128 * t)
          ≤ (1 / 10000) * 1 := mul_le_mul hd128 h4 h4_nn (by norm_num)
      _ = (1 / 100 : ℝ) ^ 2 := by norm_num
  have h_sqrt1 : Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t)) ≤ 1 / 100 := by
    calc
      Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t))
          ≤ Real.sqrt ((1 / 100 : ℝ) ^ 2) := Real.sqrt_le_sqrt h_in_sqrt1
      _ = 1 / 100 := Real.sqrt_sq (by norm_num)
  have h_in_sqrt2 : Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t)) *
      ‖X.connectedMoment β (128 * t) (64 * t)‖ ≤ (1 / 10 : ℝ) ^ 2 := by
    calc
      Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t)) *
          ‖X.connectedMoment β (128 * t) (64 * t)‖
        ≤ (1 / 100) * 1 := mul_le_mul h_sqrt1 hc2 (norm_nonneg _) (by norm_num)
      _ = (1 / 10 : ℝ) ^ 2 := by norm_num
  have h_term2 : Real.sqrt (Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t)) *
      ‖X.connectedMoment β (128 * t) (64 * t)‖) ≤ 1 / 10 := by
    calc
      Real.sqrt (Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t)) *
          ‖X.connectedMoment β (128 * t) (64 * t)‖)
        ≤ Real.sqrt ((1 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt h_in_sqrt2
      _ = 1 / 10 := Real.sqrt_sq (by norm_num)
  linarith [hcov_b, h_term1, h_term2]

/-- **Contrapositive Femto-Volume / Small-Torus No-Go Criterion**:
Whenever a width-`0` spatial test observable `X` (e.g., a spatial Polyakov loop) with unit-bounded
moments on `(128 * t, S)` satisfies `2001 / 10000 < ‖X.connectedMoment β (128 * t) (32 * t)‖`,
it is impossible for `(WilsonThermal.transfer N S hβ).defect t ≤ 1 / 16` to hold. -/
theorem wilsonThermal_defect_gt_sixteenth_of_connectedMoment
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    {β : ℝ} (hβ : 0 ≤ β) (t : ℕ) [NeZero t]
    (X : WilsonThermal.SpatialTest S N 0)
    (hc0 : ‖X.connectedMoment β (128 * t) 0‖ ≤ 1)
    (hc2 : ‖X.connectedMoment β (128 * t) (64 * t)‖ ≤ 1)
    (h4 : X.fourthMoment β (128 * t) ≤ 1)
    (hcorr : (2001 : ℝ) / 10000 < ‖X.connectedMoment β (128 * t) (32 * t)‖) :
    1 / 16 < (WilsonThermal.transfer N S hβ).defect t := by
  by_contra! hle
  have hub := wilsonThermal_connectedMoment_128_le N S hβ t hle X hc0 hc2 h4
  linarith

/-- **Variance-Normalized Spatial-Test Correlation Upper Bound (`≤ (2801 / 10000) * v₀`)**:
For slice-averaged observables (such as the slice-averaged spatial Polyakov loop) whose variance
`v₀ ≥ 0` satisfies `v₀ ≪ 1` while fourth moment satisfies kurtosis bound `fourthMoment ≤ 9 * v₀²`,
`defect t ≤ 1 / 16` forces `‖X.connectedMoment β (128 * t) (32 * t)‖ ≤ (2801 / 10000) * v₀`. -/
theorem wilsonThermal_connectedMoment_128_le_kurtosis
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    {β v₀ : ℝ} (hβ : 0 ≤ β) (hv₀ : 0 ≤ v₀) (t : ℕ) [NeZero t]
    (hdef : (WilsonThermal.transfer N S hβ).defect t ≤ 1 / 16)
    (X : WilsonThermal.SpatialTest S N 0)
    (hc0 : ‖X.connectedMoment β (128 * t) 0‖ ≤ v₀)
    (hc2 : ‖X.connectedMoment β (128 * t) (64 * t)‖ ≤ v₀)
    (h4 : X.fourthMoment β (128 * t) ≤ 9 * v₀ ^ 2) :
    ‖X.connectedMoment β (128 * t) (32 * t)‖ ≤ (2801 / 10000) * v₀ := by
  let T := WilsonThermal.transfer N S hβ
  have ht_pos : 0 < t := NeZero.pos t
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  have hd128 : T.defect (128 * t) ≤ 1 / 10000 :=
    wilsonThermal_defect_128_le_inv_10000 N S hβ t hdef
  set b : ℝ := (1 / 10 : ℝ) ^ ((1 : ℝ) / (32 * (t : ℝ)))
  have hb_nn : 0 ≤ b := Real.rpow_nonneg (by norm_num) _
  have hb_32 : b ^ (32 * t) = 1 / 10 := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    have hexp : (1 : ℝ) / (32 * (t : ℝ)) * ((32 * t : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [ht_ne]
    rw [hexp, Real.rpow_one]
  have hb_128 : b ^ (128 * t) = 1 / 10000 := by
    have hmul : 128 * t = (32 * t) * 4 := by omega
    rw [hmul, pow_mul, hb_32]; norm_num
  have he_b : T.defect (128 * t) ≤ b ^ (128 * t) := by rwa [hb_128]
  have hcov_b := T.covariance_bound (p := 128 * t) (w := 0) (n := 32 * t)
    (by omega) (by omega) hb_nn he_b (X.op β)
  rw [X.covariance_eq hβ (by omega), X.covariance_eq hβ (by omega),
    show 2 * (32 * t) = 64 * t by omega, X.covariance_eq hβ (by omega),
    X.fourth_eq hβ (by omega), hb_32] at hcov_b
  have h4_nn : 0 ≤ X.fourthMoment β (128 * t) := norm_nonneg _
  have h_add_le : T.defect (128 * t) + 1 / 10 ≤ 1001 / 10000 := by linarith [hd128]
  have h_term1 : (T.defect (128 * t) + 1 / 10) * ‖X.connectedMoment β (128 * t) 0‖ ≤
      (1001 / 10000) * v₀ :=
    mul_le_mul h_add_le hc0 (norm_nonneg _) (by norm_num)
  have h_in_sqrt1 : T.defect (128 * t) * X.fourthMoment β (128 * t) ≤ ((3 / 100) * v₀) ^ 2 := by
    calc
      T.defect (128 * t) * X.fourthMoment β (128 * t)
          ≤ (1 / 10000) * (9 * v₀ ^ 2) := mul_le_mul hd128 h4 h4_nn (by norm_num)
      _ = ((3 / 100) * v₀) ^ 2 := by ring
  have h_sqrt1 : Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t)) ≤ (3 / 100) * v₀ := by
    calc
      Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t))
          ≤ Real.sqrt (((3 / 100) * v₀) ^ 2) := Real.sqrt_le_sqrt h_in_sqrt1
      _ = (3 / 100) * v₀ := Real.sqrt_sq (by positivity)
  have h_in_sqrt2 : Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t)) *
      ‖X.connectedMoment β (128 * t) (64 * t)‖ ≤ ((18 / 100) * v₀) ^ 2 := by
    calc
      Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t)) *
          ‖X.connectedMoment β (128 * t) (64 * t)‖
        ≤ ((3 / 100) * v₀) * v₀ := mul_le_mul h_sqrt1 hc2 (norm_nonneg _) (by positivity)
      _ ≤ ((18 / 100) * v₀) ^ 2 := by nlinarith [sq_nonneg v₀]
  have h_term2 : Real.sqrt (Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t)) *
      ‖X.connectedMoment β (128 * t) (64 * t)‖) ≤ (18 / 100) * v₀ := by
    calc
      Real.sqrt (Real.sqrt (T.defect (128 * t) * X.fourthMoment β (128 * t)) *
          ‖X.connectedMoment β (128 * t) (64 * t)‖)
        ≤ Real.sqrt (((18 / 100) * v₀) ^ 2) := Real.sqrt_le_sqrt h_in_sqrt2
      _ = (18 / 100) * v₀ := Real.sqrt_sq (by positivity)
  linarith [hcov_b, h_term1, h_term2]

/-- **Contrapositive Variance-Normalized Autocorrelation No-Go Criterion**:
Whenever a slice-averaged spatial test observable `X` with `fourthMoment ≤ 9 * v₀²` exhibits
normalized autocorrelation `‖connectedMoment (32 * t)‖ > (2801 / 10000) * v₀` (such as the
femto-volume deconfined spatial Polyakov ratio `> 0.66` measured across `β ≥ 2.4`),
`(WilsonThermal.transfer N S hβ).defect t > 1 / 16` holds rigorously. -/
theorem wilsonThermal_defect_gt_sixteenth_of_kurtosis_moment
    (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    {β v₀ : ℝ} (hβ : 0 ≤ β) (hv₀ : 0 ≤ v₀) (t : ℕ) [NeZero t]
    (X : WilsonThermal.SpatialTest S N 0)
    (hc0 : ‖X.connectedMoment β (128 * t) 0‖ ≤ v₀)
    (hc2 : ‖X.connectedMoment β (128 * t) (64 * t)‖ ≤ v₀)
    (h4 : X.fourthMoment β (128 * t) ≤ 9 * v₀ ^ 2)
    (hcorr : (2801 / 10000) * v₀ < ‖X.connectedMoment β (128 * t) (32 * t)‖) :
    1 / 16 < (WilsonThermal.transfer N S hβ).defect t := by
  by_contra! hle
  have hub := wilsonThermal_connectedMoment_128_le_kurtosis N S hβ hv₀ t hle X hc0 hc2 h4
  linarith

end FemtoVolumeObstruction

section GlobalCenterSymmetry

open CenterFlux

/-- Global center-flip cochain on all links in direction `d` crossing hyperplane `x d = v`
across all coordinates in the remaining `3` directions. -/
def globalHyperplaneSeam {L : Fin 4 → ℕ} (d : Fin 4) (v : ZMod (L d)) (e : Link4D L) : Bool :=
  decide (e.2 = d ∧ e.1 d = v)

/-- Flipping all `d`-links across a complete 3D hyperplane `x d = v` produces zero boundary twist
on every 4D plaquette (`boundarySign = false`). -/
theorem boundarySign_globalHyperplaneSeam {L : Fin 4 → ℕ}
    (d : Fin 4) (v : ZMod (L d)) (p : Plaquette4D L) :
    boundarySign (globalHyperplaneSeam d v) p = false := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  have hμν : μ ≠ ν := ne_of_lt hlt
  by_cases hμ : μ = d
  · subst hμ
    have hν : ν ≠ μ := hμν.symm
    simp [boundarySign, globalHyperplaneSeam, shiftSite, hμν, hν]
  · by_cases hν : ν = d
    · subst hν
      simp [boundarySign, globalHyperplaneSeam, shiftSite, hμ,
        Function.update_of_ne (Ne.symm hμ)]
    · simp [boundarySign, globalHyperplaneSeam, hμ, hν]

/-- Exact invariance of the 4D `SU(2)` periodic Boltzmann weight under global center-flip
across any hyperplane `x d = v`. -/
theorem boltzmannWeight_flipConfig_globalHyperplaneSeam
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (d : Fin 4) (v : ZMod (L d))
    (U : GaugeConfig 2 L) :
    boltzmannWeight β (flipConfig (globalHyperplaneSeam d v) U) = boltzmannWeight β U := by
  rw [← twistedWeight_false β (flipConfig _ U), twistedWeight_flipConfig]
  simp [boundarySign_globalHyperplaneSeam, twistedWeight_false]

/-- **Exact Zero Expectation of Center-Odd Observables (Spatial & Temporal Polyakov Loops)**:
On any 4D periodic `SU(2)` torus `L` and at any coupling `β ∈ ℝ`, every observable
`F : GaugeConfig 2 L → ℝ` that is odd under `flipConfig (globalHyperplaneSeam d v)`
(`∀ U, F (flipConfig (globalHyperplaneSeam d v) U) = -F U`, e.g., any fundamental Polyakov loop
winding once around axis `d`) satisfies `wilsonExpectation 2 L β F = 0` identically. -/
theorem wilsonExpectation_eq_zero_of_globalHyperplaneSeam_odd
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (d : Fin 4) (v : ZMod (L d))
    (F : GaugeConfig 2 L → ℝ)
    (hodd : ∀ U, F (flipConfig (globalHyperplaneSeam d v) U) = -F U) :
    wilsonExpectation 2 L β F = 0 := by
  unfold wilsonExpectation
  let s := globalHyperplaneSeam d v
  let c : GaugeConfig 2 L := fun e => signElement (s e)
  have hflip_eq : ∀ U : GaugeConfig 2 L, flipConfig s U = c * U := fun _ => rfl
  have htrans := integral_mul_left_eq_self (μ := configHaar 2 L)
    (fun U : GaugeConfig 2 L => F U * boltzmannWeight β U) c
  have hneg : (fun U : GaugeConfig 2 L => F (c * U) * boltzmannWeight β (c * U)) =
      fun U => -(F U * boltzmannWeight β U) := by
    funext U
    rw [← hflip_eq U, hodd U, boltzmannWeight_flipConfig_globalHyperplaneSeam β d v U]
    ring
  rw [hneg, integral_neg] at htrans
  have h0 : ∫ U, F U * boltzmannWeight β U ∂configHaar 2 L = 0 := by linarith
  rw [h0, zero_div]

end GlobalCenterSymmetry

/-! ## Section 4: Eight-Sector Electric-Flux Parseval Purity & Twisted-Partition Obstruction -/

section EightSectorElectricParseval

/-- Binary Walsh–Hadamard character `(-1)^(e₁∧ζ₁ + e₂∧ζ₂ + e₃∧ζ₃)` on `Bool³`. -/
def walshSign3 (e₁ e₂ e₃ ζ₁ ζ₂ ζ₃ : Bool) : ℝ :=
  (if e₁ && ζ₁ then (-1 : ℝ) else 1) *
    (if e₂ && ζ₂ then (-1 : ℝ) else 1) *
    (if e₃ && ζ₃ then (-1 : ℝ) else 1)

/-- Dual twisted partition sum `Z_tw(z; ζ₁, ζ₂, ζ₃) = ∑_{e ∈ Bool³} (-1)^(e · ζ) z(e)` of an
8-sector electric-flux partition decomposition `z : Bool → Bool → Bool → ℝ`. -/
def eightSectorDual (z : Bool → Bool → Bool → ℝ) (ζ₁ ζ₂ ζ₃ : Bool) : ℝ :=
  ∑ e₁ : Bool, ∑ e₂ : Bool, ∑ e₃ : Bool, walshSign3 e₁ e₂ e₃ ζ₁ ζ₂ ζ₃ * z e₁ e₂ e₃

/-- At zero twist `(false, false, false)`, `eightSectorDual` equals the untwisted sum of all
eight electric-flux sector partition functions. -/
theorem eightSectorDual_false (z : Bool → Bool → Bool → ℝ) :
    eightSectorDual z false false false =
      ∑ e₁ : Bool, ∑ e₂ : Bool, ∑ e₃ : Bool, z e₁ e₂ e₃ := by
  simp [eightSectorDual, walshSign3]

/-- **Exact Eight-Sector Walsh–Hadamard Parseval Identity on `(ℤ/2ℤ)³`**:
The sum of squares of the `8` dual twisted partition functions equals `8` times the sum of
squares of the `8` electric-flux sector partition functions. -/
theorem eightSectorDual_parseval (z : Bool → Bool → Bool → ℝ) :
    (∑ ζ₁ : Bool, ∑ ζ₂ : Bool, ∑ ζ₃ : Bool, (eightSectorDual z ζ₁ ζ₂ ζ₃) ^ 2) =
      8 * (∑ e₁ : Bool, ∑ e₂ : Bool, ∑ e₃ : Bool, (z e₁ e₂ e₃) ^ 2) := by
  let d₁ : Bool → Bool → Bool → ℝ := fun ζ₁ e₂ e₃ =>
    z false e₂ e₃ + if ζ₁ then -z true e₂ e₃ else z true e₂ e₃
  let d₂ : Bool → Bool → Bool → ℝ := fun ζ₁ ζ₂ e₃ =>
    d₁ ζ₁ false e₃ + if ζ₂ then -d₁ ζ₁ true e₃ else d₁ ζ₁ true e₃
  let d₃ : Bool → Bool → Bool → ℝ := fun ζ₁ ζ₂ ζ₃ =>
    d₂ ζ₁ ζ₂ false + if ζ₃ then -d₂ ζ₁ ζ₂ true else d₂ ζ₁ ζ₂ true
  have hfact : ∀ ζ₁ ζ₂ ζ₃ : Bool, eightSectorDual z ζ₁ ζ₂ ζ₃ = d₃ ζ₁ ζ₂ ζ₃ := by
    intro ζ₁ ζ₂ ζ₃
    cases ζ₁ <;> cases ζ₂ <;> cases ζ₃ <;>
      simp only [eightSectorDual, walshSign3, Fintype.sum_bool, d₃, d₂, d₁,
        Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false] <;> ring
  simp_rw [hfact]
  have hs3 : ∀ ζ₁ ζ₂ : Bool,
      (∑ ζ₃ : Bool, (d₃ ζ₁ ζ₂ ζ₃) ^ 2) = 2 * ((d₂ ζ₁ ζ₂ true) ^ 2 + (d₂ ζ₁ ζ₂ false) ^ 2) := by
    intro ζ₁ ζ₂
    simp only [Fintype.sum_bool, d₃, Bool.false_eq_true, ite_true, ite_false]
    ring
  have hs2 : ∀ ζ₁ : Bool,
      (∑ ζ₂ : Bool, 2 * ((d₂ ζ₁ ζ₂ true) ^ 2 + (d₂ ζ₁ ζ₂ false) ^ 2)) =
        4 * (∑ e₂ : Bool, ∑ e₃ : Bool, (d₁ ζ₁ e₂ e₃) ^ 2) := by
    intro ζ₁
    simp only [Fintype.sum_bool, d₂, Bool.false_eq_true, ite_true, ite_false]
    ring
  simp_rw [hs3, hs2]
  simp only [Fintype.sum_bool, d₁, Bool.false_eq_true, ite_true, ite_false]
  ring

/-- Sum of squared ratios `(Z_tw(ζ) / Z_tw(0))²` over the `7` non-trivial temporal twists
`ζ ∈ Bool³ \ {(false, false, false)}`. -/
noncomputable def sevenTwistRatioSqSum (z : Bool → Bool → Bool → ℝ) : ℝ :=
  (∑ ζ₁ : Bool, ∑ ζ₂ : Bool, ∑ ζ₃ : Bool,
    (eightSectorDual z ζ₁ ζ₂ ζ₃ / eightSectorDual z false false false) ^ 2) - 1

/-- Identity `1 + sevenTwistRatioSqSum z = (∑_ζ Z_tw(ζ)²) / Z_tw(0)²`. -/
theorem one_add_sevenTwistRatioSqSum (z : Bool → Bool → Bool → ℝ) :
    1 + sevenTwistRatioSqSum z =
      (∑ ζ₁ : Bool, ∑ ζ₂ : Bool, ∑ ζ₃ : Bool, (eightSectorDual z ζ₁ ζ₂ ζ₃) ^ 2) /
        (eightSectorDual z false false false) ^ 2 := by
  unfold sevenTwistRatioSqSum
  simp only [Fintype.sum_bool, div_pow]
  ring

/-- Non-negativity of the `7`-twist squared ratio sum whenever `Z_tw(0) ≠ 0`. -/
theorem sevenTwistRatioSqSum_nonneg (z : Bool → Bool → Bool → ℝ)
    (hZ₀ : eightSectorDual z false false false ≠ 0) :
    0 ≤ sevenTwistRatioSqSum z := by
  unfold sevenTwistRatioSqSum
  simp only [Fintype.sum_bool, div_self hZ₀, one_pow]
  have hcancel :
      (eightSectorDual z true true true / eightSectorDual z false false false) ^ 2 +
        (eightSectorDual z true true false / eightSectorDual z false false false) ^ 2 +
        ((eightSectorDual z true false true / eightSectorDual z false false false) ^ 2 +
          (eightSectorDual z true false false / eightSectorDual z false false false) ^ 2) +
        ((eightSectorDual z false true true / eightSectorDual z false false false) ^ 2 +
          (eightSectorDual z false true false / eightSectorDual z false false false) ^ 2 +
          ((eightSectorDual z false false true / eightSectorDual z false false false) ^ 2 + 1)) -
        1 =
      (eightSectorDual z true true true / eightSectorDual z false false false) ^ 2 +
        (eightSectorDual z true true false / eightSectorDual z false false false) ^ 2 +
        (eightSectorDual z true false true / eightSectorDual z false false false) ^ 2 +
        (eightSectorDual z true false false / eightSectorDual z false false false) ^ 2 +
        (eightSectorDual z false true true / eightSectorDual z false false false) ^ 2 +
        (eightSectorDual z false true false / eightSectorDual z false false false) ^ 2 +
        (eightSectorDual z false false true / eightSectorDual z false false false) ^ 2 := by
    ring
  rw [hcancel]
  positivity

/-- For any family of `8` reflection-positive `ThermalTransfer` sector structures, the sum of
doubled-period traces `∑_e Z_e(2t)` is bounded above by `∑_e Z_e(t)²`. -/
theorem eight_thermalTransfer_sum_double_le
    {H : Bool → Bool → Bool → Type*}
    [∀ e₁ e₂ e₃, NormedAddCommGroup (H e₁ e₂ e₃)]
    [∀ e₁ e₂ e₃, InnerProductSpace ℂ (H e₁ e₂ e₃)]
    [∀ e₁ e₂ e₃, CompleteSpace (H e₁ e₂ e₃)]
    (T : ∀ e₁ e₂ e₃, ThermalTransfer (H e₁ e₂ e₃)) {t : ℕ} (ht : 0 < t) :
    (∑ e₁ : Bool, ∑ e₂ : Bool, ∑ e₃ : Bool, (T e₁ e₂ e₃).Z (2 * t)) ≤
      ∑ e₁ : Bool, ∑ e₂ : Bool, ∑ e₃ : Bool, ((T e₁ e₂ e₃).Z t) ^ 2 := by
  refine Finset.sum_le_sum fun e₁ _ => Finset.sum_le_sum fun e₂ _ => Finset.sum_le_sum fun e₃ _ => ?_
  have hd := (T e₁ e₂ e₃).defect_nonneg ht
  have hz2 : 0 < (T e₁ e₂ e₃).Z (2 * t) := (T e₁ e₂ e₃).pos (2 * t) (by omega)
  unfold ThermalTransfer.defect at hd
  have h1 : 1 ≤ ((T e₁ e₂ e₃).Z t) ^ 2 / (T e₁ e₂ e₃).Z (2 * t) := by linarith
  simpa only [one_mul] using (le_div_iff₀ hz2).mp h1

/-- **Non-Perturbative Eight-Sector Electric-Flux Purity Lower Bound**:
Whenever `Z₁ = ∑_{e ∈ Bool³} z(e) > 0` and `0 < Z₂ ≤ ∑_{e ∈ Bool³} z(e)²`, the periodic doubling
ratio satisfies
`8 / (1 + sevenTwistRatioSqSum z) ≤ Z₁² / Z₂`. -/
theorem eightSector_purity_ge (z : Bool → Bool → Bool → ℝ) {Z₁ Z₂ : ℝ}
    (hZ₁ : Z₁ = eightSectorDual z false false false)
    (hZ₁_pos : 0 < Z₁) (hZ₂_pos : 0 < Z₂)
    (hZ₂_le : Z₂ ≤ ∑ e₁ : Bool, ∑ e₂ : Bool, ∑ e₃ : Bool, (z e₁ e₂ e₃) ^ 2) :
    8 / (1 + sevenTwistRatioSqSum z) ≤ Z₁ ^ 2 / Z₂ := by
  have hZ₀_ne : eightSectorDual z false false false ≠ 0 := by rw [← hZ₁]; exact hZ₁_pos.ne'
  have hden_pos : 0 < 1 + sevenTwistRatioSqSum z := by
    have hnn := sevenTwistRatioSqSum_nonneg z hZ₀_ne
    linarith
  have hpars : 8 * Z₂ ≤
      ∑ ζ₁ : Bool, ∑ ζ₂ : Bool, ∑ ζ₃ : Bool, (eightSectorDual z ζ₁ ζ₂ ζ₃) ^ 2 := by
    calc
      8 * Z₂ ≤ 8 * (∑ e₁ : Bool, ∑ e₂ : Bool, ∑ e₃ : Bool, (z e₁ e₂ e₃) ^ 2) :=
        mul_le_mul_of_nonneg_left hZ₂_le (by norm_num)
      _ = ∑ ζ₁ : Bool, ∑ ζ₂ : Bool, ∑ ζ₃ : Bool, (eightSectorDual z ζ₁ ζ₂ ζ₃) ^ 2 :=
        (eightSectorDual_parseval z).symm
  have hdiv : 8 * Z₂ / Z₁ ^ 2 ≤ 1 + sevenTwistRatioSqSum z := by
    rw [one_add_sevenTwistRatioSqSum, ← hZ₁]
    exact div_le_div_of_nonneg_right hpars (sq_nonneg Z₁)
  rw [div_le_div_iff₀ hden_pos hZ₂_pos]
  have hmul := (div_le_iff₀ (sq_pos_of_pos hZ₁_pos)).mp hdiv
  linarith

/-- **Non-Perturbative Eight-Sector Electric-Flux Defect Lower Bound**:
Under the hypotheses of `eightSector_purity_ge`, the periodic doubling defect satisfies
`(7 - sevenTwistRatioSqSum z) / (1 + sevenTwistRatioSqSum z) ≤ Z₁² / Z₂ - 1`. -/
theorem eightSector_defect_ge (z : Bool → Bool → Bool → ℝ) {Z₁ Z₂ : ℝ}
    (hZ₁ : Z₁ = eightSectorDual z false false false)
    (hZ₁_pos : 0 < Z₁) (hZ₂_pos : 0 < Z₂)
    (hZ₂_le : Z₂ ≤ ∑ e₁ : Bool, ∑ e₂ : Bool, ∑ e₃ : Bool, (z e₁ e₂ e₃) ^ 2) :
    (7 - sevenTwistRatioSqSum z) / (1 + sevenTwistRatioSqSum z) ≤ Z₁ ^ 2 / Z₂ - 1 := by
  have hZ₀_ne : eightSectorDual z false false false ≠ 0 := by rw [← hZ₁]; exact hZ₁_pos.ne'
  have hden_ne : 1 + sevenTwistRatioSqSum z ≠ 0 := by
    have hnn := sevenTwistRatioSqSum_nonneg z hZ₀_ne
    linarith
  have hpur := eightSector_purity_ge z hZ₁ hZ₁_pos hZ₂_pos hZ₂_le
  have halg : (7 - sevenTwistRatioSqSum z) / (1 + sevenTwistRatioSqSum z) =
      8 / (1 + sevenTwistRatioSqSum z) - 1 := by
    field_simp [hden_ne]
    ring
  linarith

/-- **General-Threshold Twisted-Partition Femto-Volume No-Go Theorem**:
For any target defect ceiling `ε > -1` (including `ε = 1 / 16` for `(t, (4t)³)` and every shape-two
threshold `ε ∈ [0.03096, 0.06100]` for `(t, (2t)³)`), whenever the `7` non-trivial twisted-to-untwisted
squared ratios sum to strictly less than `(7 - ε) / (1 + ε)` (which approaches `0 ≪ (7 - ε)/(1 + ε)`
at rate `O((β^(3/2) ln β)⁻²)` on any fixed finite torus due to the `Q₈` vs Cartan flat-manifold
dimension mismatch), `Z₁² / Z₂ - 1 > ε` holds rigorously. -/
theorem eightSector_defect_gt_eps (z : Bool → Bool → Bool → ℝ) {Z₁ Z₂ ε : ℝ}
    (hZ₁ : Z₁ = eightSectorDual z false false false)
    (hZ₁_pos : 0 < Z₁) (hZ₂_pos : 0 < Z₂) (hε : -1 < ε)
    (hZ₂_le : Z₂ ≤ ∑ e₁ : Bool, ∑ e₂ : Bool, ∑ e₃ : Bool, (z e₁ e₂ e₃) ^ 2)
    (htw : sevenTwistRatioSqSum z < (7 - ε) / (1 + ε)) :
    ε < Z₁ ^ 2 / Z₂ - 1 := by
  have hZ₀_ne : eightSectorDual z false false false ≠ 0 := by rw [← hZ₁]; exact hZ₁_pos.ne'
  have hden_pos : 0 < 1 + sevenTwistRatioSqSum z := by
    have hnn := sevenTwistRatioSqSum_nonneg z hZ₀_ne
    linarith
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hlt_mul : sevenTwistRatioSqSum z * (1 + ε) < 7 - ε :=
    (lt_div_iff₀ h1ε_pos).mp htw
  have hε_lt : ε < (7 - sevenTwistRatioSqSum z) / (1 + sevenTwistRatioSqSum z) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  exact hε_lt.trans_le (eightSector_defect_ge z hZ₁ hZ₁_pos hZ₂_pos hZ₂_le)

/-- Specialization to the `1 / 16` dyadic threshold (`(7 - 1/16) / (1 + 1/16) = 111 / 17`). -/
theorem eightSector_defect_gt_sixteenth (z : Bool → Bool → Bool → ℝ) {Z₁ Z₂ : ℝ}
    (hZ₁ : Z₁ = eightSectorDual z false false false)
    (hZ₁_pos : 0 < Z₁) (hZ₂_pos : 0 < Z₂)
    (hZ₂_le : Z₂ ≤ ∑ e₁ : Bool, ∑ e₂ : Bool, ∑ e₃ : Bool, (z e₁ e₂ e₃) ^ 2)
    (htw : sevenTwistRatioSqSum z < 111 / 17) :
    1 / 16 < Z₁ ^ 2 / Z₂ - 1 := by
  have hrew : (111 : ℝ) / 17 = (7 - (1 / 16 : ℝ)) / (1 + (1 / 16 : ℝ)) := by norm_num
  rw [hrew] at htw
  exact eightSector_defect_gt_eps z hZ₁ hZ₁_pos hZ₂_pos (by norm_num) hZ₂_le htw

end EightSectorElectricParseval

end TruthMines.Core.MeasureTheory.GaugeTheory
