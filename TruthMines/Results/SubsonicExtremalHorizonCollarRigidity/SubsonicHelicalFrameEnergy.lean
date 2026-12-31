/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameEquation
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveLowerOrder5

/-!
# Periodic genuine curvature and angular component energy

The actual coordinate Riemann tensor inherits the metric period; the
periodic affine parallel frame and calibrated boost retain it. Ordinary
generator derivatives consequently have exact zero period integral.
The full mixed-slot helical equation bounds the angular generator
energy by the generator derivative energy and the component energy,
with no freeness or no-axis assumption.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

variable {S : HorizonShell4} (c : NormalChart4 S)

lemma affineRiemann_periodic {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0) {z : E}
    (hz : z ∈ c.spacetimeDomain) :
    c.affineRiemann g (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z) =
      c.affineRiemann g z := by
  funext a i
  have hD (a b j k : I) :
      D k (fun y => c.Γc g y a j b) (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z) =
        D k (fun y => c.Γc g y a j b) z :=
    c.D_periodic_translation (c.connection_smooth hg a j b)
      (fun _ hy => c.connection_periodic_translation hg hΩ hy a j b) hz k
  unfold affineRiemann Coordinate.riemann
  simp only [hD, c.connection_periodic_translation hg hΩ hz]

lemma affineFrameRiemann_periodic {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    {B : E → Matrix I I ℝ} {z : E} (hz : z ∈ c.spacetimeDomain)
    (hB : B (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z) = B z) :
    c.affineFrameRiemann g (B (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z))
      (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z) =
        c.affineFrameRiemann g (B z) z := by
  rw [affineFrameRiemann, affineFrameRiemann, hB, c.affineRiemann_periodic hg hΩ hz]

/-- The actual radius-zero initial parameter of the affine frame. -/
def radiusZeroParameter (z : E) : E := z - z 1 • e 1

lemma radiusZeroParameter_time_translate (P : ℝ) (z : E) :
    radiusZeroParameter (HorizonShell4.vTranslationFlow P z) =
      HorizonShell4.vTranslationFlow P (radiusZeroParameter z) := by
  have ht : HorizonShell4.vTranslationFlow P z 1 = z 1 := rfl
  simp only [radiusZeroParameter, ht, HorizonShell4.vTranslationFlow_eq_add]
  abel

lemma calibratedBoost_time_translate (Γ : E4 → ℝ) (P : ℝ) (z : E) :
    c.calibratedBoost Γ (HorizonShell4.vTranslationFlow P z) =
      c.calibratedBoost Γ z := by
  have ht : HorizonShell4.vTranslationFlow P z 1 = z 1 := rfl
  rw [calibratedBoost, calibratedBoost, ht]
  simp [spacetimeInverse, HorizonShell4.vTranslationFlow]

/-- Actual periodic affine parallel columns followed by the precise
signed calibrated boost of the specified normal chart. -/
def periodicBoostedFrame {P : ℝ} (hP : 0 < P)
    (Γ : E4 → ℝ) (F : ℝ → E → I → E) (z : E) : Matrix I I ℝ :=
  affineFrameMatrix (periodicRadialFrame hP F) (z 1) (radiusZeroParameter z) *
    c.calibratedBoost Γ z

theorem periodicBoostedFrame_periodic {P : ℝ} (hP : 0 < P)
    (Γ : E4 → ℝ) (F : ℝ → E → I → E) (z : E) :
    c.periodicBoostedFrame hP Γ F (HorizonShell4.vTranslationFlow P z) =
      c.periodicBoostedFrame hP Γ F z := by
  have ht : HorizonShell4.vTranslationFlow P z 1 = z 1 := rfl
  unfold periodicBoostedFrame
  rw [ht, radiusZeroParameter_time_translate, c.calibratedBoost_time_translate]
  have h := periodicRadialFrame_translate hP F (z 1) 1 (radiusZeroParameter z)
  simp only [one_zsmul] at h
  have he : affineFrameMatrix (periodicRadialFrame hP F) (z 1)
      (HorizonShell4.vTranslationFlow P (radiusZeroParameter z)) =
      affineFrameMatrix (periodicRadialFrame hP F) (z 1) (radiusZeroParameter z) := by
    ext a i
    exact congrFun (congrFun h i) a
  rw [he]

/-- Exact zero period integral for the ordinary generator derivative
of a genuine periodic component. All quantities are the specified
coordinate partial derivatives. -/
theorem ordinaryGeneratorDerivative_zero_mean {n : ℕ} {P : ℝ}
    {T : E → I → (Fin n → I) → ℝ} (z : E) (k : I) (i : Fin n → I)
    (hT : ∀ v : ℝ, ContDiffAt ℝ 1 (fun x => T x k i) (HorizonShell4.vTranslationFlow v z))
    (hper : T (HorizonShell4.vTranslationFlow P z) k i = T z k i) :
    ∫ v in 0..P,
      ordinaryGeneratorDerivative T (HorizonShell4.vTranslationFlow v z) k i = 0 := by
  let f : ℝ → ℝ := fun v => T (HorizonShell4.vTranslationFlow v z) k i
  let u : ℝ → ℝ := fun v => ordinaryGeneratorDerivative T (HorizonShell4.vTranslationFlow v z) k i
  have hline : ContDiff ℝ 1 (fun v : ℝ => HorizonShell4.vTranslationFlow v z) := by
    simp only [HorizonShell4.vTranslationFlow_eq_add]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hf : ContDiff ℝ 1 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro v
    have hh := (hT v).comp v hline.contDiffAt
    exact hh
  have hdu : deriv f = u := by
    funext v
    let γ : ℝ → E := fun t => HorizonShell4.vTranslationFlow t z
    have hγ : HasDerivAt γ (e 0) v := by
      simp only [γ, HorizonShell4.vTranslationFlow_eq_add]
      simpa using ((hasDerivAt_id v).smul_const (e 0)).const_add z
    have hh := ((hT v).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v hγ
    change HasDerivAt f (u v) v at hh
    exact hh.deriv
  have hcont : Continuous u := by
    rw [← hdu]
    exact hf.continuous_deriv (by simp)
  have hi := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := P) f hdu
    (fun v _ => hf.differentiable (by simp) v) hcont.continuousOn
  change (∫ v in 0..P, u v) = f P - f 0 at hi
  change (∫ v in 0..P, u v) = 0
  rw [hi]
  have hzero : HorizonShell4.vTranslationFlow 0 z = z := by
    simp [HorizonShell4.vTranslationFlow_eq_add]
  simp only [f, hper, hzero, sub_self]

/-- The fully actual periodic frame Riemann derivative has zero mean
for every component, including at rotation axes. -/
theorem periodicFrameCurvature_zero_mean {Ω : ℝ} {g : MetricField}
    (hg : GaussianNullVacuumData4 S Ω g) (hΩ : Ω ≠ 0)
    (Γ : E4 → ℝ) (F : ℝ → E → I → E) {z : E}
    (hz : z ∈ c.spacetimeDomain) (k : I) (i : Fin 3 → I)
    (hT : ∀ v : ℝ, ContDiffAt ℝ 1
      (fun x => c.affineFrameRiemann g (c.periodicBoostedFrame
        (HorizonShell4.period_pos hΩ) Γ F x) x k i) (HorizonShell4.vTranslationFlow v z)) :
    ∫ v in 0..HorizonShell4.period Ω,
      ordinaryGeneratorDerivative (fun x => c.affineFrameRiemann g
        (c.periodicBoostedFrame (HorizonShell4.period_pos hΩ) Γ F x) x)
      (HorizonShell4.vTranslationFlow v z) k i = 0 := by
  apply ordinaryGeneratorDerivative_zero_mean z k i hT
  exact congrFun (congrFun (c.affineFrameRiemann_periodic hg hΩ hz
    (c.periodicBoostedFrame_periodic (HorizonShell4.period_pos hΩ) Γ F z)) k) i

end NormalChart4

/-- Squared Euclidean component energy for a mixed curvature tensor. -/
def curvatureComponentEnergy (T : I → (Fin 3 → I) → ℝ) : ℝ :=
  ∑ k : I, ∑ i : Fin 3 → I, T k i ^ 2

lemma curvatureComponentEnergy_nonneg (T : I → (Fin 3 → I) → ℝ) :
    0 ≤ curvatureComponentEnergy T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma curvatureComponent_abs_le (T : I → (Fin 3 → I) → ℝ) (k : I) (i : Fin 3 → I) :
    |T k i| ≤ Real.sqrt (curvatureComponentEnergy T) := by
  have h : (T k i)^2 ≤ curvatureComponentEnergy T :=
    (single_le_sum (fun (j : Fin 3 → I) _ => sq_nonneg (T k j)) (mem_univ i)).trans
      (single_le_sum (fun (a : I) _ => sum_nonneg (fun (j : Fin 3 → I) _ => sq_nonneg (T a j)))
        (mem_univ k))
  have hs := Real.sq_sqrt (curvatureComponentEnergy_nonneg T)
  have ha := abs_nonneg (T k i)
  have hb := Real.sqrt_nonneg (curvatureComponentEnergy T)
  have hc : |T k i| ^ 2 ≤ (Real.sqrt (curvatureComponentEnergy T)) ^ 2 := by
    rw [sq_abs, hs]
    exact h
  nlinarith

/-- A quantitative full-slot bound, in the actual finite curvature
component energy. Under the helical differential equation, the angular
term is controlled with the ordinary generator derivative; no
freeness assumption enters the estimate. -/
theorem helical_curvatureComponent_energy_bound {Ω C : ℝ}
    (hC : 0 ≤ C) {K : Matrix I I ℝ} (hK : ∀ a b : I, |K a b| ≤ C)
    {U V W : I → (Fin 3 → I) → ℝ}
    (he : ∀ k i, V k i + Ω * W k i = frameSlotAction5 K U k i) :
    Ω ^ 2 * curvatureComponentEnergy W ≤
      2 * curvatureComponentEnergy V + 1250 * (20 * C)^2 * curvatureComponentEnergy U := by
  have hE := curvatureComponentEnergy_nonneg U
  have hcomp (k : I) (i : Fin 3 → I) :
      Ω ^ 2 * (W k i)^2 ≤ 2 * (V k i)^2 + 2 * (20 * C)^2 * curvatureComponentEnergy U := by
    have h := frameSlotAction_bound5 K U hC hK (curvatureComponent_abs_le U) k i
    have h' : |frameSlotAction5 K U k i| ≤ 20 * C * Real.sqrt (curvatureComponentEnergy U) := by
      convert h using 1; ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h' 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hE] at hsq
    have hsum : (Ω * W k i)^2 ≤ 2 * (V k i)^2 + 2 * (frameSlotAction5 K U k i)^2 := by
      rw [show Ω * W k i = frameSlotAction5 K U k i - V k i by linarith [he k i] ]
      nlinarith [sq_nonneg (V k i + frameSlotAction5 K U k i)]
    rw [mul_pow] at hsum
    linarith
  calc
    Ω ^ 2 * curvatureComponentEnergy W =
        ∑ k : I, ∑ i : Fin 3 → I, Ω ^ 2 * (W k i)^2 := by
      simp only [curvatureComponentEnergy, Finset.mul_sum]
    _ ≤ ∑ k : I, ∑ i : Fin 3 → I,
        (2 * (V k i)^2 + 2 * (20 * C)^2 * curvatureComponentEnergy U) :=
      sum_le_sum fun k _ => sum_le_sum fun i _ => hcomp k i
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fun, nsmul_eq_mul, curvatureComponentEnergy]
      ring


/-- The desired unscaled angular energy estimate for a nonzero helical
speed. Its constant depends only on that speed and the uniform
angular-Jacobian derivative bound. -/
theorem helical_curvatureComponent_energy_bound_divided {Ω C : ℝ}
    (hΩ : Ω ≠ 0) (hC : 0 ≤ C) {K : Matrix I I ℝ} (hK : ∀ a b : I, |K a b| ≤ C)
    {U V W : I → (Fin 3 → I) → ℝ}
    (he : ∀ k i, V k i + Ω * W k i = frameSlotAction5 K U k i) :
    curvatureComponentEnergy W ≤
      ((2 + 1250 * (20 * C)^2) / Ω^2) *
        (curvatureComponentEnergy V + curvatureComponentEnergy U) := by
  let A : ℝ := 1250 * (20 * C)^2
  have hA : 0 ≤ A := by positivity
  have hV := curvatureComponentEnergy_nonneg V
  have hU := curvatureComponentEnergy_nonneg U
  have h := helical_curvatureComponent_energy_bound hC hK he
  change Ω^2 * curvatureComponentEnergy W ≤
    2 * curvatureComponentEnergy V + A * curvatureComponentEnergy U at h
  change curvatureComponentEnergy W ≤ ((2 + A) / Ω^2) *
    (curvatureComponentEnergy V + curvatureComponentEnergy U)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_ne_zero hΩ)).mpr
  rw [mul_comm (curvatureComponentEnergy W)]
  refine h.trans ?_
  calc
    _ ≤ 2 * curvatureComponentEnergy V + A * curvatureComponentEnergy U +
        (A * curvatureComponentEnergy V + 2 * curvatureComponentEnergy U) :=
      le_add_of_nonneg_right (add_nonneg (mul_nonneg hA hV) (mul_nonneg (by norm_num) hU))
    _ = _ := by ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
