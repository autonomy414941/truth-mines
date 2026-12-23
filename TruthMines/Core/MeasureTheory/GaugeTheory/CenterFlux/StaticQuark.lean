module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Correlator
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Representative
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.GeometricBound

/-!
# The finite-volume Tomboulis–Yaffe static-quark criterion at every separation

For separation `r ≤ M` on a torus of separation-axis period `2M`, the actual
normalized two-Polyakov-line expectation satisfies
`|G(r)|^(2M) ≤ (4 F)^r`, where `F = (1-Z⁻/Z)/2`.
This is the exponential (hence zero-safe) form of Appendix I, (A1.9), in
Tomboulis–Yaffe (1985). No behavior of the vortex partition function as the
volume or inverse coupling tends to infinity is assumed or concluded.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

open _root_.MeasureTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem correlation_zero_bound (β : ℝ) (d : Fin 4) (x : Site4D L) :
    |correlation β d x 0| ≤ 1 := by
  let f := windingTrace d (slice x 0)
  have cf := continuous_windingTrace d (slice x 0)
  have hf : Integrable (fun U => f U * f U) (wilsonMeasure 2 L β) :=
    (cf.mul cf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold correlation
  rw [← integral_wilsonMeasure, abs_of_nonneg (integral_nonneg fun U => mul_self_nonneg _)]
  calc
    _ ≤ ∫ _ : GaugeConfig 2 L, (1:ℝ) ∂wilsonMeasure 2 L β := integral_mono hf (integrable_const _)
      (fun U => by
        change f U * f U ≤ 1
        obtain ⟨a,b⟩ := abs_le.mp (abs_windingTrace_le d (slice x 0) U)
        change -1 ≤ f U at a; change f U ≤ 1 at b
        nlinarith [mul_nonneg (sub_nonneg.mpr b) (by linarith : 0 ≤ 1+f U)])
    _ = _ := by simp

private theorem correlation_half_sq {M : ℕ} (he : L 0 = 2*M) (β : ℝ)
    (d : Fin 4) (hd : d ≠ 0) (x : Site4D L) :
    correlation β d x (M : ZMod (L 0)) ^ 2 ≤ 4 * electricFlux β d (x d) := by
  have hm := NeZero.pos (L 0)
  have h := tomboulisYaffe_half_period_sq he β d hd (slice x 0) (slice x M)
    (slice_zero_coord x 0) (by simpa only [slice_zero_coord] using
      (ZMod.val_natCast_of_lt (by omega : M < L 0)))
  simpa only [correlation, slice, Function.update_of_ne hd] using h

/-- Uniform finite-volume criterion without division by a possibly zero correlation:
any rate dominating the endpoint electric flux controls every smaller separation. -/
theorem tomboulisYaffe_static_rate {M : ℕ} (he : L 0 = 2*M) {β : ℝ} (hβ : 0 ≤ β)
    (d : Fin 4) (hd : d ≠ 0) (x : Site4D L) {s : ℝ} (hs : 0 ≤ s)
    (hflux : 4 * electricFlux β d (x d) ≤ s^(2*M)) (r : ℕ) (hr : r ≤ M) :
    |correlation β d x (r : ZMod (L 0))| ≤ s^r := by
  have hm := NeZero.pos (L 0)
  have endpt : |correlation β d x (M : ZMod (L 0))| ≤ s^M := by
    have h := (correlation_half_sq he β d hd x).trans hflux
    rw [mul_comm 2 M, pow_mul] at h
    exact (sq_le_sq₀ (abs_nonneg _) (pow_nonneg hs _)).mp (by simpa only [sq_abs] using h)
  by_cases hz : r = 0
  · subst r; simpa using correlation_zero_bound β d x
  by_cases hlast : r = M
  · subst r; exact endpt
  have hM2 : 2 ≤ M := by omega
  have pos := correlation_nonneg he hM2 hβ d hd x
  rw [abs_of_nonneg (pos r hr)]
  apply geometric_bound (g := fun i : ℕ => correlation β d x i) (M := M) hs pos
    (correlation_logConvex he hM2 hβ d hd x) _ _ r hr
  · simpa using (le_abs_self (correlation β d x 0)).trans (correlation_zero_bound β d x)
  · exact (le_abs_self _).trans endpt

/-- **Tomboulis–Yaffe, Appendix I, (A1.9)**, in a form equivalent to the
free-energy bound when logarithms exist but also valid when a sector
or correlator vanishes. No dyadic restrictions on the distance or period. -/
theorem tomboulisYaffe_static_quark {M : ℕ} (he : L 0 = 2*M) {β : ℝ} (hβ : 0 ≤ β)
    (d : Fin 4) (hd : d ≠ 0) (x : Site4D L) (r : ℕ) (hr : r ≤ M) :
    |correlation β d x (r : ZMod (L 0))|^(2*M) ≤ (4 * electricFlux (L := L) β d 0)^r := by
  let K := 4 * electricFlux (L := L) β d 0
  have hhalf := correlation_half_sq he β d hd x
  rw [electricFlux_eq_zero_sheet β d hd (x d)] at hhalf
  have hK : 0 ≤ K := (sq_nonneg _).trans hhalf
  let s : ℝ := K ^ (((2*M : ℕ) : ℝ)⁻¹)
  have hs : 0 ≤ s := Real.rpow_nonneg hK _
  have hpow : s^(2*M) = K := Real.rpow_inv_natCast_pow hK (by have := NeZero.pos (L 0); omega)
  have h := tomboulisYaffe_static_rate he hβ d hd x hs (by
    rw [electricFlux_eq_zero_sheet β d hd (x d)]
    exact hpow.ge) r hr
  have h' := pow_le_pow_left₀ (abs_nonneg _) h (2*M)
  calc
    _ ≤ (s^r)^(2*M) := h'
    _ = (s^(2*M))^r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm r]
    _ = _ := by rw [hpow]

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
