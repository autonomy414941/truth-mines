module

public import TruthMines.Results.MorreyAnisotropicDM.Basic
public import TruthMines.Results.MorreyAnisotropicDM.SchmudgenCertificate

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Periodic Heat-Semigroup Monotonicity and Sufficient Condition for Morrey Quasiconvexity

This module closes the sufficient implication (`threshold → Quasiconvex`) for the two-parameter
divergence/curl-anisotropic Dacorogna–Marcellini quartic family `anisoDM α γ` on `ℝ^{2×2}`:

* For `0 ≤ α ≤ 1` and `3 γ² + 2 α γ + 4 α - 4 ≤ 0`, evolving any finite 2D trigonometric-polynomial
  Jacobian perturbation `jacTrigPoly t L` along the periodic heat semigroup `∂_t = Δ` yields
  monotone energy dissipation `E'(t) ≤ 0` via integration by parts on `(0, 1)²`, vanishing of the
  11 periodic scalar-Jacobian null Lagrangians, and `pointwise_calibrated_dissipation_nonneg`.
* Sending `t → +∞` gives `anisoDM α γ A ≤ E(0)` for every finite trigonometric polynomial `L`.
* Convolving any compactly supported `C¹` test map `φ` (`tsupport φ ⊆ (0, 1)²`) against the
  nonnegative trigonometric cosine-power kernel `((1 + cos(2π s)) / 2)^N / Z_N` produces explicit
  finite trigonometric polynomials whose spatial Jacobians converge uniformly on `[0, 1]²` to
  `jac φ`, proving `Quasiconvex (anisoDM α γ)` for `0 ≤ α ≤ 1`.
* Finally, sign-flip duality `anisoDM (-β) γ X = anisoDM β γ (rot90 * X)` lifts quasiconvexity
  from `0 ≤ α ≤ 1` to all `|α| ≤ 1`.
-/

@[expose] public section
noncomputable section

open Filter Function Matrix MeasureTheory Set Topology
open scoped Interval

namespace TruthMines.Results.MorreyAnisotropicDM

/-! ### 1. Unit-square iterated integral bridge and 1-periodic derivative vanishing -/

private def closedUnitSquare : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1

private lemma isCompact_closedUnitSquare : IsCompact closedUnitSquare :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma unitSquare_subset_closedUnitSquare : unitSquare ⊆ closedUnitSquare := by
  intro x hx i hi
  exact Ioo_subset_Icc_self (hx i hi)

private lemma vec2_mem_closedUnitSquare {x₀ x₁ : ℝ}
    (h0 : x₀ ∈ Set.Icc (0 : ℝ) 1) (h1 : x₁ ∈ Set.Icc (0 : ℝ) 1) :
    ![x₀, x₁] ∈ closedUnitSquare := by
  intro i _
  fin_cases i <;> simpa using ‹_›

private lemma continuous_vec2 : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

private lemma volume_unitSquare_toReal : (volume unitSquare).toReal = 1 := by
  unfold unitSquare
  rw [Real.volume_pi_Ioo_toReal (fun _ => zero_le_one)]
  norm_num

private lemma volume_unitSquare_ne_top : volume unitSquare ≠ ⊤ := by
  unfold unitSquare
  rw [Real.volume_pi_Ioo]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private instance isFiniteMeasure_restrict_unitSquare :
    IsFiniteMeasure (volume.restrict unitSquare) :=
  ⟨by simpa using volume_unitSquare_ne_top.lt_top⟩

private lemma integral_unitSquare_eq_iterated {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    (∫ x in unitSquare, g x) = ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, g ![x₀, x₁] := by
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have hmp : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).symm
  have he_apply : ∀ p : ℝ × ℝ, e p = ![p.1, p.2] := by
    intro p
    ext i
    fin_cases i <;> rfl
  have himg : e '' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) = unitSquare := by
    ext x
    constructor
    · rintro ⟨⟨x₀, x₁⟩, ⟨h0, h1⟩, rfl⟩ i _
      rw [he_apply]
      fin_cases i <;> simpa
    · intro hx
      refine ⟨(x 0, x 1), ⟨hx 0 (mem_univ _), hx 1 (mem_univ _)⟩, ?_⟩
      ext i
      rw [he_apply]
      fin_cases i <;> rfl
  rw [← himg, hmp.setIntegral_image_emb e.measurableEmbedding g]
  have hcomp : Continuous (fun p : ℝ × ℝ => g (e p)) := by
    have h1 : (fun p : ℝ × ℝ => g (e p)) = g ∘ fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ) := by
      ext p; exact congrArg g (he_apply p)
    rw [h1]
    exact hg.comp continuous_vec2
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => g (e p))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) :=
    (hcomp.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  change (∫ x in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, g (e x) ∂(volume.prod volume)) = _
  rw [MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => g (e p)) hint_prod]
  simp_rw [he_apply]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun x₀ _ => ?_
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_swap_01 {h : ℝ → ℝ → ℝ}
    (hh : Continuous (fun p : ℝ × ℝ => h p.1 p.2)) :
    (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, h x₀ x₁) =
      ∫ x₁ in (0 : ℝ)..1, ∫ x₀ in (0 : ℝ)..1, h x₀ x₁ := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hint : Integrable (uncurry h)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    change IntegrableOn (uncurry h) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) volume
    exact (hh.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma integral_partial0_eq_zero (H H' : (Fin 2 → ℝ) → ℝ)
    (hH' : Continuous H')
    (hderiv : ∀ x₀ x₁ : ℝ, HasDerivAt (fun s => H ![s, x₁]) (H' ![x₀, x₁]) x₀)
    (hper : ∀ x₁ : ℝ, H ![1, x₁] = H ![0, x₁]) :
    (∫ x in unitSquare, H' x) = 0 := by
  rw [integral_unitSquare_eq_iterated hH',
    intervalIntegral_swap_01 (hH'.comp continuous_vec2)]
  have hzero : ∀ x₁ : ℝ, (∫ x₀ in (0 : ℝ)..1, H' ![x₀, x₁]) = 0 := by
    intro x₁
    have hcont : Continuous (fun x₀ : ℝ => H' ![x₀, x₁]) :=
      hH'.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x₀ _ => hderiv x₀ x₁) (hcont.intervalIntegrable 0 1), hper x₁, sub_self]
  simp [hzero]

private lemma integral_partial1_eq_zero (H H' : (Fin 2 → ℝ) → ℝ)
    (hH' : Continuous H')
    (hderiv : ∀ x₀ x₁ : ℝ, HasDerivAt (fun s => H ![x₀, s]) (H' ![x₀, x₁]) x₁)
    (hper : ∀ x₀ : ℝ, H ![x₀, 1] = H ![x₀, 0]) :
    (∫ x in unitSquare, H' x) = 0 := by
  rw [integral_unitSquare_eq_iterated hH']
  have hzero : ∀ x₀ : ℝ, (∫ x₁ in (0 : ℝ)..1, H' ![x₀, x₁]) = 0 := by
    intro x₀
    have hcont : Continuous (fun x₁ : ℝ => H' ![x₀, x₁]) :=
      hH'.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x₁ _ => hderiv x₀ x₁) (hcont.intervalIntegrable 0 1), hper x₀, sub_self]
  simp [hzero]

/-! ### 2. Chain-rule derivatives of `anisoNullPair` and `anisoDM` -/

/-- First directional derivative `(d/dt)|_{t=0} anisoDM α γ (X + t V)`. -/
def anisoDMDeriv (α γ : ℝ) (X V : Mat2) : ℝ :=
  anisoQuadBilin α X V * (anisoQuad α X - 2 * γ * X.det) -
    γ * anisoQuad α X * detBilin X V

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' s₀ : ℝ}
       (hg : HasDerivAt g g' s₀) (hf : ∀ s, f s = g s) (hf' : f' = g') :
       HasDerivAt f f' s₀ := by
  have hfg : f = g := funext hf
  subst hfg hf'
  exact hg

private lemma hasDerivAt_spin_coords {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => divTrace (Y s)) (divTrace V) s₀ ∧
    HasDerivAt (fun s => curlSkew (Y s)) (curlSkew V) s₀ ∧
    HasDerivAt (fun s => shearDiag (Y s)) (shearDiag V) s₀ ∧
    HasDerivAt (fun s => shearOff (Y s)) (shearOff V) s₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hasDerivAt_congr ((hY 0 0).add (hY 1 1)) (fun s => by simp [divTrace]) rfl
  · exact hasDerivAt_congr ((hY 1 0).sub (hY 0 1)) (fun s => by simp [curlSkew]) rfl
  · exact hasDerivAt_congr ((hY 0 0).sub (hY 1 1)) (fun s => by simp [shearDiag]) rfl
  · exact hasDerivAt_congr ((hY 0 1).add (hY 1 0)) (fun s => by simp [shearOff]) rfl

private lemma hasDerivAt_nullPair_Φ (r : Fin 11) {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => (anisoNullPair r).Φ (Y s)) ((anisoNullPair r).dΦ (Y s₀) V) s₀ := by
  obtain ⟨hd, hw, hzr, hzi⟩ := hasDerivAt_spin_coords hY
  fin_cases r
  · exact hasDerivAt_congr (hzr.mul (hd.pow 2))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zr_d2]; ring)
  · exact hasDerivAt_congr (hzi.mul (hd.pow 2))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zi_d2]; ring)
  · exact hasDerivAt_congr (hzr.mul (hw.pow 2))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zr_w2]; ring)
  · exact hasDerivAt_congr (hzi.mul (hw.pow 2))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zi_w2]; ring)
  · exact hasDerivAt_congr (hzr.mul ((hzr.pow 2).add (hzi.pow 2)))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zr_z2]; ring)
  · exact hasDerivAt_congr (hzi.mul ((hzr.pow 2).add (hzi.pow 2)))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zi_z2]; ring)
  · exact hasDerivAt_congr ((hzr.mul hd).mul hw)
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zr_dw]; ring)
  · exact hasDerivAt_congr ((hzi.mul hd).mul hw)
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_zi_dw]; ring)
  · exact hasDerivAt_congr (hd.pow 3)
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_d3])
  · exact hasDerivAt_congr (hd.mul (hw.pow 2))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_d_w2]; ring)
  · exact hasDerivAt_congr (hd.mul ((hzr.pow 2).add (hzi.pow 2)))
      (fun s => by simp [anisoNullPair]) (by simp [anisoNullPair, d_d_z2]; ring)

private lemma hasDerivAt_nullPair_dΨ (r : Fin 11) {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ}
    (hW : ∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) :
    HasDerivAt (fun s => (anisoNullPair r).dΨ (Y s) (W s))
      ((anisoNullPair r).dΨ (Y s₀) W') s₀ := by
  obtain ⟨_, hw, hzr, hzi⟩ := hasDerivAt_spin_coords hW
  fin_cases r <;> simpa [anisoNullPair]

private lemma hasDerivAt_anisoQuad (α : ℝ) {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => anisoQuad α (Y s)) (2 * anisoQuadBilin α (Y s₀) V) s₀ := by
  obtain ⟨hd, hw, hzr, hzi⟩ := hasDerivAt_spin_coords hY
  exact hasDerivAt_congr
    ((((hd.pow 2).const_mul (1 + α)).add ((hw.pow 2).const_mul (1 - α))).add
      ((hzr.pow 2).add (hzi.pow 2)))
    (fun s => by simp [anisoQuad, shearNormSq, shearDiag, shearOff])
    (by simp [anisoQuadBilin]; ring)

private lemma hasDerivAt_det {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => (Y s).det) (detBilin (Y s₀) V) s₀ := by
  exact hasDerivAt_congr (((hY 0 0).mul (hY 1 1)).sub ((hY 0 1).mul (hY 1 0)))
    (fun s => by simp [Matrix.det_fin_two])
    (by simp [detBilin]; ring)

private lemma hasDerivAt_anisoDM (α γ : ℝ) {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) :
    HasDerivAt (fun s => anisoDM α γ (Y s)) (anisoDMDeriv α γ (Y s₀) V) s₀ := by
  have hQ := hasDerivAt_anisoQuad α hY
  have hD := hasDerivAt_det hY
  exact hasDerivAt_congr
    ((hQ.const_mul (1 / 4 : ℝ)).mul (hQ.sub (hD.const_mul (4 * γ))))
    (fun s => by simp [anisoDM])
    (by simp [anisoDMDeriv]; ring)

private lemma hasDerivAt_anisoDMDeriv_self (α γ : ℝ) {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ}
    (hY : ∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀)
    (hW : ∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) :
    HasDerivAt (fun s => anisoDMDeriv α γ (Y s) (W s))
      (anisoDMHessQuad α γ (Y s₀) (W s₀) + anisoDMDeriv α γ (Y s₀) W') s₀ := by
  obtain ⟨hdY, hwY, hzrY, hziY⟩ := hasDerivAt_spin_coords hY
  obtain ⟨hdW, hwW, hzrW, hziW⟩ := hasDerivAt_spin_coords hW
  have hQ := hasDerivAt_anisoQuad α hY
  have hD := hasDerivAt_det hY
  have hBQ : HasDerivAt (fun s => anisoQuadBilin α (Y s) (W s))
      (anisoQuad α (W s₀) + anisoQuadBilin α (Y s₀) W') s₀ :=
    hasDerivAt_congr
      (((((hdY.const_mul (1 + α)).mul hdW).add
          ((hwY.const_mul (1 - α)).mul hwW)).add
          (hzrY.mul hzrW)).add (hziY.mul hziW))
      (fun s => by simp [anisoQuadBilin])
      (by simp [anisoQuad, shearNormSq, shearDiag, shearOff, anisoQuadBilin]; ring)
  have hBD : HasDerivAt (fun s => detBilin (Y s) (W s))
      (2 * (W s₀).det + detBilin (Y s₀) W') s₀ :=
    hasDerivAt_congr
      (((((hY 0 0).mul (hW 1 1)).add ((hY 1 1).mul (hW 0 0))).sub
          ((hY 0 1).mul (hW 1 0))).sub ((hY 1 0).mul (hW 0 1)))
      (fun s => by simp [detBilin])
      (by simp [Matrix.det_fin_two, detBilin]; ring)
  exact hasDerivAt_congr
    ((hBQ.mul (hQ.sub (hD.const_mul (2 * γ)))).sub ((hQ.const_mul γ).mul hBD))
    (fun s => by simp [anisoDMDeriv])
    (by simp [anisoDMHessQuad, anisoDMDeriv]; ring)

/-! ### 3. Finite 2D trigonometric-heat Jacobian semigroup and energy monotonicity -/

/-- A single 2D vector Fourier mode `(m₀, m₁) ∈ ℤ²` with vector amplitudes `a, b : Fin 2 → ℝ`. -/
structure TrigMode2D where
  m0 : ℤ
  m1 : ℤ
  a : Fin 2 → ℝ
  b : Fin 2 → ℝ

private def modeFreq0 (M : TrigMode2D) : ℝ := 2 * Real.pi * (M.m0 : ℝ)
private def modeFreq1 (M : TrigMode2D) : ℝ := 2 * Real.pi * (M.m1 : ℝ)
private def modeRate (M : TrigMode2D) : ℝ := modeFreq0 M ^ 2 + modeFreq1 M ^ 2
private def modePhase (M : TrigMode2D) (x : Fin 2 → ℝ) : ℝ :=
  modeFreq0 M * x 0 + modeFreq1 M * x 1

private def modeFreq (M : TrigMode2D) (j : Fin 2) : ℝ :=
  if j = 0 then modeFreq0 M else modeFreq1 M

private def jacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j *
      (M.b i * Real.cos (modePhase M x) - M.a i * Real.sin (modePhase M x))

private def d0JacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j * modeFreq0 M *
      (-M.b i * Real.sin (modePhase M x) - M.a i * Real.cos (modePhase M x))

private def d1JacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j * modeFreq1 M *
      (-M.b i * Real.sin (modePhase M x) - M.a i * Real.cos (modePhase M x))

private def d00JacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j * modeFreq0 M ^ 2 *
      (-M.b i * Real.cos (modePhase M x) + M.a i * Real.sin (modePhase M x))

private def d11JacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j * modeFreq1 M ^ 2 *
      (-M.b i * Real.cos (modePhase M x) + M.a i * Real.sin (modePhase M x))

private def d01JacTrigMode (t : ℝ) (M : TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j =>
    Real.exp (-modeRate M * t) * modeFreq M j * modeFreq0 M * modeFreq1 M *
      (-M.b i * Real.cos (modePhase M x) + M.a i * Real.sin (modePhase M x))

private def sumMatModes (f : TrigMode2D → Mat2) : List TrigMode2D → Mat2
  | [] => 0
  | M :: rest => f M + sumMatModes f rest

private lemma sumMatModes_apply (f : TrigMode2D → Mat2) (L : List TrigMode2D) (i j : Fin 2) :
    sumMatModes f L i j = (L.map (fun M => f M i j)).sum := by
  induction L with
  | nil => simp [sumMatModes]
  | cons M rest ih => simp [sumMatModes, ih]

private def jacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => jacTrigMode t M x) L

private def d0JacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => d0JacTrigMode t M x) L

private def d1JacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => d1JacTrigMode t M x) L

private def d00JacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => d00JacTrigMode t M x) L

private def d11JacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => d11JacTrigMode t M x) L

private def d01JacTrigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) : Mat2 :=
  sumMatModes (fun M => d01JacTrigMode t M x) L

private lemma modePhase_per0 (M : TrigMode2D) (x₁ : ℝ) :
    Real.cos (modePhase M ![1, x₁]) = Real.cos (modePhase M ![0, x₁]) ∧
    Real.sin (modePhase M ![1, x₁]) = Real.sin (modePhase M ![0, x₁]) := by
  have hph : modePhase M ![1, x₁] = modePhase M ![0, x₁] + (M.m0 : ℝ) * (2 * Real.pi) := by
    simp [modePhase, modeFreq0, modeFreq1]; ring
  rw [hph]
  exact ⟨Real.cos_add_int_mul_two_pi _ M.m0, Real.sin_add_int_mul_two_pi _ M.m0⟩

private lemma modePhase_per1 (M : TrigMode2D) (x₀ : ℝ) :
    Real.cos (modePhase M ![x₀, 1]) = Real.cos (modePhase M ![x₀, 0]) ∧
    Real.sin (modePhase M ![x₀, 1]) = Real.sin (modePhase M ![x₀, 0]) := by
  have hph : modePhase M ![x₀, 1] = modePhase M ![x₀, 0] + (M.m1 : ℝ) * (2 * Real.pi) := by
    simp [modePhase, modeFreq0, modeFreq1]; ring
  rw [hph]
  exact ⟨Real.cos_add_int_mul_two_pi _ M.m1, Real.sin_add_int_mul_two_pi _ M.m1⟩

private lemma trigPoly_per0 (t : ℝ) (L : List TrigMode2D) (x₁ : ℝ) :
    jacTrigPoly t L ![1, x₁] = jacTrigPoly t L ![0, x₁] ∧
    d0JacTrigPoly t L ![1, x₁] = d0JacTrigPoly t L ![0, x₁] ∧
    d1JacTrigPoly t L ![1, x₁] = d1JacTrigPoly t L ![0, x₁] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    simp only [jacTrigPoly, d0JacTrigPoly, d1JacTrigPoly, sumMatModes_apply]
    congr 1
    refine List.map_congr_left fun M _ => ?_
    obtain ⟨hc, hs⟩ := modePhase_per0 M x₁
    simp [jacTrigMode, d0JacTrigMode, d1JacTrigMode, hc, hs]

private lemma trigPoly_per1 (t : ℝ) (L : List TrigMode2D) (x₀ : ℝ) :
    jacTrigPoly t L ![x₀, 1] = jacTrigPoly t L ![x₀, 0] ∧
    d0JacTrigPoly t L ![x₀, 1] = d0JacTrigPoly t L ![x₀, 0] ∧
    d1JacTrigPoly t L ![x₀, 1] = d1JacTrigPoly t L ![x₀, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    simp only [jacTrigPoly, d0JacTrigPoly, d1JacTrigPoly, sumMatModes_apply]
    congr 1
    refine List.map_congr_left fun M _ => ?_
    obtain ⟨hc, hs⟩ := modePhase_per1 M x₀
    simp [jacTrigMode, d0JacTrigMode, d1JacTrigMode, hc, hs]

private lemma isCurlFreeJet_trigPoly (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ) :
    IsCurlFreeJet (d0JacTrigPoly t L x) (d1JacTrigPoly t L x) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_⟩ <;>
  · simp only [d0JacTrigPoly, d1JacTrigPoly, sumMatModes_apply]
    congr 1
    refine List.map_congr_left fun M _ => ?_
    simp only [d0JacTrigMode, d1JacTrigMode, modeFreq, Matrix.of_apply, h10, ↓reduceIte]
    ring

private lemma hasDerivAt_list_sum {α' : Type*} (L : List α') (f : α' → ℝ → ℝ) (f' : α' → ℝ)
    {s₀ : ℝ} (hf : ∀ a ∈ L, HasDerivAt (f a) (f' a) s₀) :
    HasDerivAt (fun s => (L.map (fun a => f a s)).sum) ((L.map f').sum) s₀ := by
  induction L with
  | nil => simpa using hasDerivAt_const s₀ (0 : ℝ)
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact hasDerivAt_congr
      ((hf a (by simp)).add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb)))
      (fun s => by simp) rfl

private lemma hasDerivAt_modePhase0 (M : TrigMode2D) (x₀ x₁ : ℝ) :
    HasDerivAt (fun s => modePhase M ![s, x₁]) (modeFreq0 M) x₀ :=
  hasDerivAt_congr
    (((hasDerivAt_id' x₀).const_mul (modeFreq0 M)).add
      (hasDerivAt_const x₀ (modeFreq1 M * x₁)))
    (fun s => by simp [modePhase])
    (by ring)

private lemma hasDerivAt_modePhase1 (M : TrigMode2D) (x₀ x₁ : ℝ) :
    HasDerivAt (fun s => modePhase M ![x₀, s]) (modeFreq1 M) x₁ :=
  hasDerivAt_congr
    ((hasDerivAt_const x₁ (modeFreq0 M * x₀)).add
      ((hasDerivAt_id' x₁).const_mul (modeFreq1 M)))
    (fun s => by simp [modePhase])
    (by ring)

private lemma hasDerivAt_trigPoly_x0 (t : ℝ) (L : List TrigMode2D) (x₀ x₁ : ℝ)
    (i j : Fin 2) :
    HasDerivAt (fun s => jacTrigPoly t L ![s, x₁] i j)
      (d0JacTrigPoly t L ![x₀, x₁] i j) x₀ ∧
    HasDerivAt (fun s => d0JacTrigPoly t L ![s, x₁] i j)
      (d00JacTrigPoly t L ![x₀, x₁] i j) x₀ ∧
    HasDerivAt (fun s => d1JacTrigPoly t L ![s, x₁] i j)
      (d01JacTrigPoly t L ![x₀, x₁] i j) x₀ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [jacTrigPoly, d0JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => jacTrigMode t M ![s, x₁] i j)
      (fun M => d0JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase0 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.cos.const_mul (M.b i)).sub (hp.sin.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j))
      (fun s => by simp [jacTrigMode])
      (by simp [d0JacTrigMode]; ring)
  · simp only [d0JacTrigPoly, d00JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => d0JacTrigMode t M ![s, x₁] i j)
      (fun M => d00JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase0 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.sin.const_mul (-M.b i)).sub (hp.cos.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j * modeFreq0 M))
      (fun s => by simp [d0JacTrigMode])
      (by simp [d00JacTrigMode]; ring)
  · simp only [d1JacTrigPoly, d01JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => d1JacTrigMode t M ![s, x₁] i j)
      (fun M => d01JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase0 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.sin.const_mul (-M.b i)).sub (hp.cos.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j * modeFreq1 M))
      (fun s => by simp [d1JacTrigMode])
      (by simp [d01JacTrigMode]; ring)

private lemma hasDerivAt_trigPoly_x1 (t : ℝ) (L : List TrigMode2D) (x₀ x₁ : ℝ)
    (i j : Fin 2) :
    HasDerivAt (fun s => jacTrigPoly t L ![x₀, s] i j)
      (d1JacTrigPoly t L ![x₀, x₁] i j) x₁ ∧
    HasDerivAt (fun s => d1JacTrigPoly t L ![x₀, s] i j)
      (d11JacTrigPoly t L ![x₀, x₁] i j) x₁ ∧
    HasDerivAt (fun s => d0JacTrigPoly t L ![x₀, s] i j)
      (d01JacTrigPoly t L ![x₀, x₁] i j) x₁ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [jacTrigPoly, d1JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => jacTrigMode t M ![x₀, s] i j)
      (fun M => d1JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase1 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.cos.const_mul (M.b i)).sub (hp.sin.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j))
      (fun s => by simp [jacTrigMode])
      (by simp [d1JacTrigMode]; ring)
  · simp only [d1JacTrigPoly, d11JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => d1JacTrigMode t M ![x₀, s] i j)
      (fun M => d11JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase1 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.sin.const_mul (-M.b i)).sub (hp.cos.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j * modeFreq1 M))
      (fun s => by simp [d1JacTrigMode])
      (by simp [d11JacTrigMode]; ring)
  · simp only [d0JacTrigPoly, d01JacTrigPoly, sumMatModes_apply]
    refine hasDerivAt_list_sum L (fun M s => d0JacTrigMode t M ![x₀, s] i j)
      (fun M => d01JacTrigMode t M ![x₀, x₁] i j) fun M _ => ?_
    have hp := hasDerivAt_modePhase1 M x₀ x₁
    exact hasDerivAt_congr
      (((hp.sin.const_mul (-M.b i)).sub (hp.cos.const_mul (M.a i))).const_mul
        (Real.exp (-modeRate M * t) * modeFreq M j * modeFreq0 M))
      (fun s => by simp [d0JacTrigMode])
      (by simp [d01JacTrigMode]; ring)

private lemma hasDerivAt_jacTrigPoly_t (t : ℝ) (L : List TrigMode2D) (x : Fin 2 → ℝ)
    (i j : Fin 2) :
    HasDerivAt (fun s => jacTrigPoly s L x i j)
      ((d00JacTrigPoly t L x + d11JacTrigPoly t L x) i j) t := by
  simp only [jacTrigPoly, Matrix.add_apply, d00JacTrigPoly, d11JacTrigPoly, sumMatModes_apply,
    ← List.sum_map_add]
  refine hasDerivAt_list_sum L (fun M s => jacTrigMode s M x i j)
    (fun M => d00JacTrigMode t M x i j + d11JacTrigMode t M x i j) fun M _ => ?_
  have hexp : HasDerivAt (fun s => Real.exp (-modeRate M * s))
      (Real.exp (-modeRate M * t) * (-modeRate M)) t :=
    hasDerivAt_congr (((hasDerivAt_id' t).const_mul (-modeRate M)).exp)
      (fun _ => rfl) (by ring)
  exact hasDerivAt_congr
    (hexp.mul_const
      (modeFreq M j * (M.b i * Real.cos (modePhase M x) - M.a i * Real.sin (modePhase M x))))
    (fun s => by simp [jacTrigMode]; ring)
    (by simp [d00JacTrigMode, d11JacTrigMode, modeRate]; ring)

private lemma continuous_list_sum {X : Type*} [TopologicalSpace X] (L : List TrigMode2D)
    {f : TrigMode2D → X → ℝ} (hf : ∀ M ∈ L, Continuous (f M)) :
    Continuous (fun x => (L.map (fun M => f M x)).sum) := by
  induction L with
  | nil => simpa using continuous_const
  | cons M rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf M (by simp)).add (ih fun M' hM' => hf M' (List.mem_cons_of_mem _ hM'))

private lemma continuous_modePhase (M : TrigMode2D) : Continuous (modePhase M) :=
  (continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))

private lemma continuous_trigPoly_entries (t : ℝ) (L : List TrigMode2D) (i j : Fin 2) :
    Continuous (fun x => jacTrigPoly t L x i j) ∧
    Continuous (fun x => d0JacTrigPoly t L x i j) ∧
    Continuous (fun x => d1JacTrigPoly t L x i j) ∧
    Continuous (fun x => d00JacTrigPoly t L x i j) ∧
    Continuous (fun x => d11JacTrigPoly t L x i j) ∧
    Continuous (fun x => d01JacTrigPoly t L x i j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [jacTrigPoly, d0JacTrigPoly, d1JacTrigPoly, d00JacTrigPoly, d11JacTrigPoly,
      d01JacTrigPoly, sumMatModes_apply]
    refine continuous_list_sum L fun M _ => ?_
    have hp := continuous_modePhase M
    simp only [jacTrigMode, d0JacTrigMode, d1JacTrigMode, d00JacTrigMode, d11JacTrigMode,
      d01JacTrigMode, Matrix.of_apply]
    continuity

private lemma continuous_mat_entry (i j : Fin 2) : Continuous (fun X : Mat2 => X i j) := by
  have h1 : Continuous (fun X : Fin 2 → Fin 2 → ℝ => X i) := continuous_apply i
  have h2 : Continuous (fun r : Fin 2 → ℝ => r j) := continuous_apply j
  exact h2.comp h1

private lemma continuous_comp2 {W α' β' γ' : Type*}
    [TopologicalSpace W] [TopologicalSpace α'] [TopologicalSpace β'] [TopologicalSpace γ']
    {F : α' → β' → γ'} (hF : Continuous (fun p : α' × β' => F p.1 p.2))
    {f : W → α'} {g : W → β'} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun w => F (f w) (g w)) :=
  hF.comp (hf.prodMk hg)

/-- Continuity of the two-parameter quartic polynomial `anisoDM α γ` on `ℝ^{2×2}`. -/
lemma continuous_anisoDM (α γ : ℝ) : Continuous (anisoDM α γ) := by
  have c00 := continuous_mat_entry 0 0
  have c01 := continuous_mat_entry 0 1
  have c10 := continuous_mat_entry 1 0
  have c11 := continuous_mat_entry 1 1
  have hd : Continuous divTrace := c00.add c11
  have hw : Continuous curlSkew := c10.sub c01
  have hzr : Continuous shearDiag := c00.sub c11
  have hzi : Continuous shearOff := c01.add c10
  have hdet : Continuous (fun X : Mat2 => X.det) := by
    have h1 : (fun X : Mat2 => X.det) = fun X => X 0 0 * X 1 1 - X 0 1 * X 1 0 := by
      ext X; exact Matrix.det_fin_two X
    rw [h1]
    exact (c00.mul c11).sub (c01.mul c10)
  have hQ : Continuous (anisoQuad α) := by
    have h1 : anisoQuad α = fun X =>
        (1 + α) * divTrace X ^ 2 + (1 - α) * curlSkew X ^ 2 +
          (shearDiag X ^ 2 + shearOff X ^ 2) := by
      ext X; simp [anisoQuad, shearNormSq, shearDiag, shearOff]
    rw [h1]
    exact ((continuous_const.mul (hd.pow 2)).add (continuous_const.mul (hw.pow 2))).add
      ((hzr.pow 2).add (hzi.pow 2))
  unfold anisoDM
  exact (continuous_const.mul hQ).mul (hQ.sub (continuous_const.mul hdet))

private lemma continuous_mat_of_entries {X : Type*} [TopologicalSpace X] {F : X → Mat2}
    (hF : ∀ i j : Fin 2, Continuous (fun x => F x i j)) : Continuous F :=
  continuous_pi fun i => continuous_pi fun j => hF i j

private lemma continuous_nullPair_Φ (r : Fin 11) : Continuous (anisoNullPair r).Φ := by
  have c00 := continuous_mat_entry 0 0
  have c01 := continuous_mat_entry 0 1
  have c10 := continuous_mat_entry 1 0
  have c11 := continuous_mat_entry 1 1
  have hd : Continuous divTrace := c00.add c11
  have hw : Continuous curlSkew := c10.sub c01
  have hzr : Continuous shearDiag := c00.sub c11
  have hzi : Continuous shearOff := c01.add c10
  fin_cases r <;> dsimp only [anisoNullPair]
  · exact hzr.mul (hd.pow 2)
  · exact hzi.mul (hd.pow 2)
  · exact hzr.mul (hw.pow 2)
  · exact hzi.mul (hw.pow 2)
  · exact hzr.mul ((hzr.pow 2).add (hzi.pow 2))
  · exact hzi.mul ((hzr.pow 2).add (hzi.pow 2))
  · exact (hzr.mul hd).mul hw
  · exact (hzi.mul hd).mul hw
  · exact hd.pow 3
  · exact hd.mul (hw.pow 2)
  · exact hd.mul ((hzr.pow 2).add (hzi.pow 2))

private lemma continuous_nullPair_dΦ (r : Fin 11) :
    Continuous (fun p : Mat2 × Mat2 => (anisoNullPair r).dΦ p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  have dx : Continuous (fun p : Mat2 × Mat2 => divTrace p.1) := x00.add x11
  have wx : Continuous (fun p : Mat2 × Mat2 => curlSkew p.1) := x10.sub x01
  have zrx : Continuous (fun p : Mat2 × Mat2 => shearDiag p.1) := x00.sub x11
  have zix : Continuous (fun p : Mat2 × Mat2 => shearOff p.1) := x01.add x10
  have dv : Continuous (fun p : Mat2 × Mat2 => divTrace p.2) := v00.add v11
  have wv : Continuous (fun p : Mat2 × Mat2 => curlSkew p.2) := v10.sub v01
  have zrv : Continuous (fun p : Mat2 × Mat2 => shearDiag p.2) := v00.sub v11
  have ziv : Continuous (fun p : Mat2 × Mat2 => shearOff p.2) := v01.add v10
  fin_cases r <;>
    dsimp only [anisoNullPair, d_zr_d2, d_zi_d2, d_zr_w2, d_zi_w2, d_zr_z2, d_zi_z2,
      d_zr_dw, d_zi_dw, d_d3, d_d_w2, d_d_z2]
  · exact (zrv.mul (dx.pow 2)).add (((continuous_const.mul zrx).mul dx).mul dv)
  · exact (ziv.mul (dx.pow 2)).add (((continuous_const.mul zix).mul dx).mul dv)
  · exact (zrv.mul (wx.pow 2)).add (((continuous_const.mul zrx).mul wx).mul wv)
  · exact (ziv.mul (wx.pow 2)).add (((continuous_const.mul zix).mul wx).mul wv)
  · exact (((continuous_const.mul (zrx.pow 2)).add (zix.pow 2)).mul zrv).add
      (((continuous_const.mul zrx).mul zix).mul ziv)
  · exact ((((continuous_const.mul zrx).mul zix).mul zrv)).add
      (((zrx.pow 2).add (continuous_const.mul (zix.pow 2))).mul ziv)
  · exact (((zrv.mul dx).mul wx).add ((zrx.mul dv).mul wx)).add ((zrx.mul dx).mul wv)
  · exact (((ziv.mul dx).mul wx).add ((zix.mul dv).mul wx)).add ((zix.mul dx).mul wv)
  · exact (continuous_const.mul (dx.pow 2)).mul dv
  · exact (dv.mul (wx.pow 2)).add (((continuous_const.mul dx).mul wx).mul wv)
  · exact (dv.mul ((zrx.pow 2).add (zix.pow 2))).add
      ((continuous_const.mul dx).mul ((zrx.mul zrv).add (zix.mul ziv)))

private lemma continuous_nullPair_dΨ (r : Fin 11) :
    Continuous (fun p : Mat2 × Mat2 => (anisoNullPair r).dΨ p.1 p.2) := by
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  have wv : Continuous (fun p : Mat2 × Mat2 => curlSkew p.2) := v10.sub v01
  have zrv : Continuous (fun p : Mat2 × Mat2 => shearDiag p.2) := v00.sub v11
  have ziv : Continuous (fun p : Mat2 × Mat2 => shearOff p.2) := v01.add v10
  fin_cases r <;> dsimp only [anisoNullPair]
  · exact ziv
  · exact zrv
  · exact ziv
  · exact zrv
  · exact ziv
  · exact zrv
  · exact zrv
  · exact ziv
  · exact wv
  · exact wv
  · exact wv

private lemma continuous_anisoQuad_fst (α : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => anisoQuad α p.1) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have h1 : (fun p : Mat2 × Mat2 => anisoQuad α p.1) = fun p =>
      (1 + α) * (p.1 0 0 + p.1 1 1) ^ 2 + (1 - α) * (p.1 1 0 - p.1 0 1) ^ 2 +
        ((p.1 0 0 - p.1 1 1) ^ 2 + (p.1 0 1 + p.1 1 0) ^ 2) := by
    ext p; simp [anisoQuad, divTrace, curlSkew, shearNormSq]
  rw [h1]
  exact ((continuous_const.mul ((x00.add x11).pow 2)).add
    (continuous_const.mul ((x10.sub x01).pow 2))).add
    (((x00.sub x11).pow 2).add ((x01.add x10).pow 2))

private lemma continuous_anisoQuad_snd (α : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => anisoQuad α p.2) := by
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  have h1 : (fun p : Mat2 × Mat2 => anisoQuad α p.2) = fun p =>
      (1 + α) * (p.2 0 0 + p.2 1 1) ^ 2 + (1 - α) * (p.2 1 0 - p.2 0 1) ^ 2 +
        ((p.2 0 0 - p.2 1 1) ^ 2 + (p.2 0 1 + p.2 1 0) ^ 2) := by
    ext p; simp [anisoQuad, divTrace, curlSkew, shearNormSq]
  rw [h1]
  exact ((continuous_const.mul ((v00.add v11).pow 2)).add
    (continuous_const.mul ((v10.sub v01).pow 2))).add
    (((v00.sub v11).pow 2).add ((v01.add v10).pow 2))

private lemma continuous_anisoQuadBilin (α : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => anisoQuadBilin α p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  unfold anisoQuadBilin divTrace curlSkew shearDiag shearOff
  exact ((((continuous_const.mul (x00.add x11)).mul (v00.add v11)).add
    ((continuous_const.mul (x10.sub x01)).mul (v10.sub v01))).add
    ((x00.sub x11).mul (v00.sub v11))).add
    ((x01.add x10).mul (v01.add v10))

private lemma continuous_detBilin :
    Continuous (fun p : Mat2 × Mat2 => detBilin p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  unfold detBilin
  exact (((x00.mul v11).add (x11.mul v00)).sub (x01.mul v10)).sub (x10.mul v01)

private lemma continuous_anisoDMDeriv (α γ : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => anisoDMDeriv α γ p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have hdx : Continuous (fun p : Mat2 × Mat2 => p.1.det) := by
    have h1 : (fun p : Mat2 × Mat2 => p.1.det) =
        fun p => p.1 0 0 * p.1 1 1 - p.1 0 1 * p.1 1 0 := by
      ext p; exact Matrix.det_fin_two p.1
    rw [h1]
    exact (x00.mul x11).sub (x01.mul x10)
  have hqx := continuous_anisoQuad_fst α
  have hbq := continuous_anisoQuadBilin α
  have hbd := continuous_detBilin
  unfold anisoDMDeriv
  exact (hbq.mul (hqx.sub (continuous_const.mul hdx))).sub
    ((continuous_const.mul hqx).mul hbd)

private lemma continuous_anisoDMHessQuad (α γ : ℝ) :
    Continuous (fun p : Mat2 × Mat2 => anisoDMHessQuad α γ p.1 p.2) := by
  have x00 : Continuous (fun p : Mat2 × Mat2 => p.1 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_fst
  have x01 : Continuous (fun p : Mat2 × Mat2 => p.1 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_fst
  have x10 : Continuous (fun p : Mat2 × Mat2 => p.1 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_fst
  have x11 : Continuous (fun p : Mat2 × Mat2 => p.1 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_fst
  have v00 : Continuous (fun p : Mat2 × Mat2 => p.2 0 0) :=
    (continuous_mat_entry 0 0).comp continuous_snd
  have v01 : Continuous (fun p : Mat2 × Mat2 => p.2 0 1) :=
    (continuous_mat_entry 0 1).comp continuous_snd
  have v10 : Continuous (fun p : Mat2 × Mat2 => p.2 1 0) :=
    (continuous_mat_entry 1 0).comp continuous_snd
  have v11 : Continuous (fun p : Mat2 × Mat2 => p.2 1 1) :=
    (continuous_mat_entry 1 1).comp continuous_snd
  have hdx : Continuous (fun p : Mat2 × Mat2 => p.1.det) := by
    have h1 : (fun p : Mat2 × Mat2 => p.1.det) =
        fun p => p.1 0 0 * p.1 1 1 - p.1 0 1 * p.1 1 0 := by
      ext p; exact Matrix.det_fin_two p.1
    rw [h1]; exact (x00.mul x11).sub (x01.mul x10)
  have hdv : Continuous (fun p : Mat2 × Mat2 => p.2.det) := by
    have h1 : (fun p : Mat2 × Mat2 => p.2.det) =
        fun p => p.2 0 0 * p.2 1 1 - p.2 0 1 * p.2 1 0 := by
      ext p; exact Matrix.det_fin_two p.2
    rw [h1]; exact (v00.mul v11).sub (v01.mul v10)
  have hqx := continuous_anisoQuad_fst α
  have hqv := continuous_anisoQuad_snd α
  have hbq := continuous_anisoQuadBilin α
  have hbd := continuous_detBilin
  unfold anisoDMHessQuad
  exact (((hqx.mul hqv).sub (continuous_const.mul ((hqx.mul hdv).add (hqv.mul hdx)))).add
    (continuous_const.mul (hbq.pow 2))).sub
    (((continuous_const.mul hbq).mul hbd))

private lemma integral_nullPair_trigPoly_eq_zero (r : Fin 11) (A : Mat2) (t : ℝ)
    (L : List TrigMode2D) :
    (∫ x in unitSquare, evalNullPair (anisoNullPair r)
      (A + jacTrigPoly t L x) (d0JacTrigPoly t L x) (d1JacTrigPoly t L x)) = 0 := by
  let X : (Fin 2 → ℝ) → Mat2 := fun x => A + jacTrigPoly t L x
  let D₁ : (Fin 2 → ℝ) → Mat2 := d0JacTrigPoly t L
  let D₂ : (Fin 2 → ℝ) → Mat2 := d1JacTrigPoly t L
  let D₁₂ : (Fin 2 → ℝ) → Mat2 := d01JacTrigPoly t L
  let P := anisoNullPair r
  have hX_cont : Continuous X := continuous_const.add
    (continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).1)
  have hD1_cont : Continuous D₁ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).2.1
  have hD2_cont : Continuous D₂ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).2.2.1
  have hD12_cont : Continuous D₁₂ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).2.2.2.2.2
  let H₀ : (Fin 2 → ℝ) → ℝ := fun x => P.Φ (X x) * P.dΨ (X x) (D₂ x)
  let H₀' : (Fin 2 → ℝ) → ℝ := fun x =>
    P.dΦ (X x) (D₁ x) * P.dΨ (X x) (D₂ x) + P.Φ (X x) * P.dΨ (X x) (D₁₂ x)
  let H₁ : (Fin 2 → ℝ) → ℝ := fun x => P.Φ (X x) * P.dΨ (X x) (D₁ x)
  let H₁' : (Fin 2 → ℝ) → ℝ := fun x =>
    P.dΦ (X x) (D₂ x) * P.dΨ (X x) (D₁ x) + P.Φ (X x) * P.dΨ (X x) (D₁₂ x)
  have hH0'_cont : Continuous H₀' :=
    (((continuous_nullPair_dΦ r).comp (hX_cont.prodMk hD1_cont)).mul
      ((continuous_nullPair_dΨ r).comp (hX_cont.prodMk hD2_cont))).add
      (((continuous_nullPair_Φ r).comp hX_cont).mul
        ((continuous_nullPair_dΨ r).comp (hX_cont.prodMk hD12_cont)))
  have hH1'_cont : Continuous H₁' :=
    (((continuous_nullPair_dΦ r).comp (hX_cont.prodMk hD2_cont)).mul
      ((continuous_nullPair_dΨ r).comp (hX_cont.prodMk hD1_cont))).add
      (((continuous_nullPair_Φ r).comp hX_cont).mul
        ((continuous_nullPair_dΨ r).comp (hX_cont.prodMk hD12_cont)))
  have hint0 : (∫ x in unitSquare, H₀' x) = 0 := by
    refine integral_partial0_eq_zero H₀ H₀' hH0'_cont (fun x₀ x₁ => ?_) (fun x₁ => ?_)
    · have hX0 : ∀ i j : Fin 2, HasDerivAt (fun s => X ![s, x₁] i j) (D₁ ![x₀, x₁] i j) x₀ :=
        fun i j => (hasDerivAt_trigPoly_x0 t L x₀ x₁ i j).1.const_add (A i j)
      have hD20 : ∀ i j : Fin 2, HasDerivAt (fun s => D₂ ![s, x₁] i j) (D₁₂ ![x₀, x₁] i j) x₀ :=
        fun i j => (hasDerivAt_trigPoly_x0 t L x₀ x₁ i j).2.2
      exact hasDerivAt_congr ((hasDerivAt_nullPair_Φ r hX0).mul (hasDerivAt_nullPair_dΨ r hD20))
        (fun _ => rfl) rfl
    · obtain ⟨hJ, _, h2⟩ := trigPoly_per0 t L x₁
      dsimp only [H₀, X, D₂]
      rw [hJ, h2]
  have hint1 : (∫ x in unitSquare, H₁' x) = 0 := by
    refine integral_partial1_eq_zero H₁ H₁' hH1'_cont (fun x₀ x₁ => ?_) (fun x₀ => ?_)
    · have hX1 : ∀ i j : Fin 2, HasDerivAt (fun s => X ![x₀, s] i j) (D₂ ![x₀, x₁] i j) x₁ :=
        fun i j => (hasDerivAt_trigPoly_x1 t L x₀ x₁ i j).1.const_add (A i j)
      have hD11 : ∀ i j : Fin 2, HasDerivAt (fun s => D₁ ![x₀, s] i j) (D₁₂ ![x₀, x₁] i j) x₁ :=
        fun i j => (hasDerivAt_trigPoly_x1 t L x₀ x₁ i j).2.2
      exact hasDerivAt_congr ((hasDerivAt_nullPair_Φ r hX1).mul (hasDerivAt_nullPair_dΨ r hD11))
        (fun _ => rfl) rfl
    · obtain ⟨hJ, h1, _⟩ := trigPoly_per1 t L x₀
      dsimp only [H₁, X, D₁]
      rw [hJ, h1]
  have hdiff : (fun x => evalNullPair P (X x) (D₁ x) (D₂ x)) = fun x => H₀' x - H₁' x := by
    ext x; dsimp only [evalNullPair, H₀', H₁']; ring
  have hint_H0 : IntegrableOn H₀' unitSquare volume :=
    (hH0'_cont.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  have hint_H1 : IntegrableOn H₁' unitSquare volume :=
    (hH1'_cont.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  change (∫ x in unitSquare, evalNullPair P (X x) (D₁ x) (D₂ x)) = 0
  rw [hdiff, MeasureTheory.integral_sub hint_H0 hint_H1, hint0, hint1, sub_self]

private lemma integral_sum_nullPair_trigPoly_eq_zero (coeff : Fin 11 → ℝ) (A : Mat2) (t : ℝ)
    (L : List TrigMode2D) :
    (∫ x in unitSquare, ∑ r : Fin 11, coeff r *
      evalNullPair (anisoNullPair r)
        (A + jacTrigPoly t L x) (d0JacTrigPoly t L x) (d1JacTrigPoly t L x)) = 0 := by
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [MeasureTheory.integral_const_mul, integral_nullPair_trigPoly_eq_zero, mul_zero]
  · intro r _
    have hX : Continuous (fun x => A + jacTrigPoly t L x) := continuous_const.add
      (continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).1)
    have hD1 : Continuous (d0JacTrigPoly t L) :=
      continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).2.1
    have hD2 : Continuous (d1JacTrigPoly t L) :=
      continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).2.2.1
    have hcont : Continuous (fun x => coeff r * evalNullPair (anisoNullPair r)
        (A + jacTrigPoly t L x) (d0JacTrigPoly t L x) (d1JacTrigPoly t L x)) :=
      continuous_const.mul
        ((((continuous_nullPair_dΦ r).comp (hX.prodMk hD1)).mul
          ((continuous_nullPair_dΨ r).comp (hX.prodMk hD2))).sub
         (((continuous_nullPair_dΦ r).comp (hX.prodMk hD2)).mul
          ((continuous_nullPair_dΨ r).comp (hX.prodMk hD1))))
    exact (hcont.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare

private def genTrigIntegrand (f : Mat2 → ℝ) (A : Mat2) (L : List TrigMode2D) (t : ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  f (A + jacTrigPoly t L x)

private def genTrigIntegrandDeriv (df : Mat2 → Mat2 → ℝ) (A : Mat2) (L : List TrigMode2D) (t : ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  df (A + jacTrigPoly t L x) (d00JacTrigPoly t L x + d11JacTrigPoly t L x)

private def genTrigEnergy (f : Mat2 → ℝ) (A : Mat2) (L : List TrigMode2D) (t : ℝ) : ℝ :=
  ∫ x in unitSquare, genTrigIntegrand f A L t x

private lemma hasDerivAt_genTrigEnergy
    {f : Mat2 → ℝ} {df : Mat2 → Mat2 → ℝ}
    (hf_cont : Continuous f)
    (hdf_cont : Continuous (fun p : Mat2 × Mat2 => df p.1 p.2))
    (hdf_chain : ∀ {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) →
        HasDerivAt (fun s => f (Y s)) (df (Y s₀) V) s₀)
    (A : Mat2) (L : List TrigMode2D) (t₀ : ℝ) :
    HasDerivAt (genTrigEnergy f A L)
      (∫ x in unitSquare, genTrigIntegrandDeriv df A L t₀ x) t₀ := by
  have hJ_joint : Continuous (fun p : ℝ × (Fin 2 → ℝ) => A + jacTrigPoly p.1 L p.2) := by
    refine continuous_const.add (continuous_mat_of_entries fun i j => ?_)
    simp only [jacTrigPoly, sumMatModes_apply]
    refine continuous_list_sum L fun M _ => ?_
    have hp : Continuous (fun p : ℝ × (Fin 2 → ℝ) => modePhase M p.2) :=
      (continuous_modePhase M).comp continuous_snd
    simp only [jacTrigMode, Matrix.of_apply]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      continuous_const).mul
      ((continuous_const.mul (Real.continuous_cos.comp hp)).sub
        (continuous_const.mul (Real.continuous_sin.comp hp)))
  have hLap_joint : Continuous (fun p : ℝ × (Fin 2 → ℝ) =>
      d00JacTrigPoly p.1 L p.2 + d11JacTrigPoly p.1 L p.2) := by
    refine (continuous_mat_of_entries fun i j => ?_).add
      (continuous_mat_of_entries fun i j => ?_)
    · simp only [d00JacTrigPoly, sumMatModes_apply]
      refine continuous_list_sum L fun M _ => ?_
      have hp : Continuous (fun p : ℝ × (Fin 2 → ℝ) => modePhase M p.2) :=
        (continuous_modePhase M).comp continuous_snd
      simp only [d00JacTrigMode, Matrix.of_apply]
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        continuous_const).mul continuous_const).mul
        ((continuous_const.mul (Real.continuous_cos.comp hp)).add
          (continuous_const.mul (Real.continuous_sin.comp hp)))
    · simp only [d11JacTrigPoly, sumMatModes_apply]
      refine continuous_list_sum L fun M _ => ?_
      have hp : Continuous (fun p : ℝ × (Fin 2 → ℝ) => modePhase M p.2) :=
        (continuous_modePhase M).comp continuous_snd
      simp only [d11JacTrigMode, Matrix.of_apply]
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        continuous_const).mul continuous_const).mul
        ((continuous_const.mul (Real.continuous_cos.comp hp)).add
          (continuous_const.mul (Real.continuous_sin.comp hp)))
  have hF'_joint : Continuous (fun p : ℝ × (Fin 2 → ℝ) => genTrigIntegrandDeriv df A L p.1 p.2) :=
    continuous_comp2 hdf_cont hJ_joint hLap_joint
  have hF_cont : ∀ t : ℝ, Continuous (genTrigIntegrand f A L t) := fun t =>
    hf_cont.comp (continuous_const.add
      (continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t L i j).1))
  have hF'_cont : ∀ t : ℝ, Continuous (genTrigIntegrandDeriv df A L t) := fun t =>
    continuous_comp2 hF'_joint continuous_const continuous_id
  have hs_nhds : Set.Icc (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_closedUnitSquare).exists_bound_of_continuousOn
    (f := fun p : ℝ × (Fin 2 → ℝ) => genTrigIntegrandDeriv df A L p.1 p.2) hF'_joint.continuousOn
  have hbound : ∀ᵐ x ∂(volume.restrict unitSquare),
      ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1), ‖genTrigIntegrandDeriv df A L t x‖ ≤ B := by
    have hmeas_sq : MeasurableSet unitSquare := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    rw [ae_restrict_iff' hmeas_sq]
    exact Eventually.of_forall fun x hx t ht =>
      hB (t, x) ⟨ht, unitSquare_subset_closedUnitSquare hx⟩
  have hdiff_pt : ∀ᵐ x ∂(volume.restrict unitSquare),
      ∀ t ∈ Set.Icc (t₀ - 1) (t₀ + 1),
        HasDerivAt (fun s => genTrigIntegrand f A L s x) (genTrigIntegrandDeriv df A L t x) t :=
    Eventually.of_forall fun x t _ =>
      hdf_chain fun i j => (hasDerivAt_jacTrigPoly_t t L x i j).const_add (A i j)
  have hF0_int : Integrable (genTrigIntegrand f A L t₀) (volume.restrict unitSquare) :=
    ((hF_cont t₀).continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable)
    hF0_int (hF'_cont t₀).aestronglyMeasurable hbound (integrable_const B) hdiff_pt).2

private lemma integral_genTrigIntegrandDeriv_nonpos
    {df hfq : Mat2 → Mat2 → ℝ} (coeff : Fin 11 → ℝ)
    (hdf_cont : Continuous (fun p : Mat2 × Mat2 => df p.1 p.2))
    (hdf_add : ∀ X V₁ V₂ : Mat2, df X (V₁ + V₂) = df X V₁ + df X V₂)
    (hhfq_cont : Continuous (fun p : Mat2 × Mat2 => hfq p.1 p.2))
    (hdf_self : ∀ {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀) →
      (∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) →
        HasDerivAt (fun s => df (Y s) (W s)) (hfq (Y s₀) (W s₀) + df (Y s₀) W') s₀)
    (hcal : ∀ X D₁ D₂ : Mat2, IsCurlFreeJet D₁ D₂ →
      0 ≤ hfq X D₁ + hfq X D₂ + ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) X D₁ D₂)
    (A : Mat2) (L : List TrigMode2D) (t₀ : ℝ) :
    (∫ x in unitSquare, genTrigIntegrandDeriv df A L t₀ x) ≤ 0 := by
  let X : (Fin 2 → ℝ) → Mat2 := fun x => A + jacTrigPoly t₀ L x
  let D₁ : (Fin 2 → ℝ) → Mat2 := d0JacTrigPoly t₀ L
  let D₂ : (Fin 2 → ℝ) → Mat2 := d1JacTrigPoly t₀ L
  let D₁₁ : (Fin 2 → ℝ) → Mat2 := d00JacTrigPoly t₀ L
  let D₂₂ : (Fin 2 → ℝ) → Mat2 := d11JacTrigPoly t₀ L
  have hX_c : Continuous X := continuous_const.add
    (continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t₀ L i j).1)
  have hD1_c : Continuous D₁ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t₀ L i j).2.1
  have hD2_c : Continuous D₂ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t₀ L i j).2.2.1
  have hD11_c : Continuous D₁₁ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t₀ L i j).2.2.2.1
  have hD22_c : Continuous D₂₂ :=
    continuous_mat_of_entries fun i j => (continuous_trigPoly_entries t₀ L i j).2.2.2.2.1
  let G₀ : (Fin 2 → ℝ) → ℝ := fun x => df (X x) (D₁ x)
  let G₀' : (Fin 2 → ℝ) → ℝ := fun x => hfq (X x) (D₁ x) + df (X x) (D₁₁ x)
  let G₁ : (Fin 2 → ℝ) → ℝ := fun x => df (X x) (D₂ x)
  let G₁' : (Fin 2 → ℝ) → ℝ := fun x => hfq (X x) (D₂ x) + df (X x) (D₂₂ x)
  have hG0'_c : Continuous G₀' :=
    (continuous_comp2 hhfq_cont hX_c hD1_c).add (continuous_comp2 hdf_cont hX_c hD11_c)
  have hG1'_c : Continuous G₁' :=
    (continuous_comp2 hhfq_cont hX_c hD2_c).add (continuous_comp2 hdf_cont hX_c hD22_c)
  have hintG0 : (∫ x in unitSquare, G₀' x) = 0 := by
    refine integral_partial0_eq_zero G₀ G₀' hG0'_c (fun x₀ x₁ => ?_) (fun x₁ => ?_)
    · exact hdf_self
        (fun i j => (hasDerivAt_trigPoly_x0 t₀ L x₀ x₁ i j).1.const_add (A i j))
        (fun i j => (hasDerivAt_trigPoly_x0 t₀ L x₀ x₁ i j).2.1)
    · obtain ⟨hJ, h1, _⟩ := trigPoly_per0 t₀ L x₁
      dsimp only [G₀, X, D₁]; rw [hJ, h1]
  have hintG1 : (∫ x in unitSquare, G₁' x) = 0 := by
    refine integral_partial1_eq_zero G₁ G₁' hG1'_c (fun x₀ x₁ => ?_) (fun x₀ => ?_)
    · exact hdf_self
        (fun i j => (hasDerivAt_trigPoly_x1 t₀ L x₀ x₁ i j).1.const_add (A i j))
        (fun i j => (hasDerivAt_trigPoly_x1 t₀ L x₀ x₁ i j).2.1)
    · obtain ⟨hJ, _, h2⟩ := trigPoly_per1 t₀ L x₀
      dsimp only [G₁, X, D₂]; rw [hJ, h2]
  let Diss : (Fin 2 → ℝ) → ℝ := fun x => hfq (X x) (D₁ x) + hfq (X x) (D₂ x)
  have hDiss_c : Continuous Diss :=
    (continuous_comp2 hhfq_cont hX_c hD1_c).add (continuous_comp2 hhfq_cont hX_c hD2_c)
  have hF'_eq : genTrigIntegrandDeriv df A L t₀ = fun x => G₀' x + G₁' x - Diss x := by
    ext x
    dsimp only [genTrigIntegrandDeriv, G₀', G₁', Diss, X, D₁, D₂, D₁₁, D₂₂]
    rw [hdf_add]
    ring
  have hint_G0 : IntegrableOn G₀' unitSquare volume :=
    (hG0'_c.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  have hint_G1 : IntegrableOn G₁' unitSquare volume :=
    (hG1'_c.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  have hint_Diss : IntegrableOn Diss unitSquare volume :=
    (hDiss_c.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  have hE'_eq : (∫ x in unitSquare, genTrigIntegrandDeriv df A L t₀ x) =
      -(∫ x in unitSquare, Diss x) := by
    have hint_G01 : IntegrableOn (fun x => G₀' x + G₁' x) unitSquare volume :=
      hint_G0.add hint_G1
    rw [hF'_eq, MeasureTheory.integral_sub hint_G01 hint_Diss,
      MeasureTheory.integral_add hint_G0 hint_G1, hintG0, hintG1]
    ring
  have hNull0 := integral_sum_nullPair_trigPoly_eq_zero coeff A t₀ L
  have hNull_c : Continuous (fun x => ∑ r : Fin 11,
      coeff r * evalNullPair (anisoNullPair r) (X x) (D₁ x) (D₂ x)) :=
    continuous_finsetSum _ fun r _ => continuous_const.mul
      ((((continuous_nullPair_dΦ r).comp (hX_c.prodMk hD1_c)).mul
        ((continuous_nullPair_dΨ r).comp (hX_c.prodMk hD2_c))).sub
       (((continuous_nullPair_dΦ r).comp (hX_c.prodMk hD2_c)).mul
        ((continuous_nullPair_dΨ r).comp (hX_c.prodMk hD1_c))))
  have hint_Null : IntegrableOn
      (fun x => ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) (X x) (D₁ x) (D₂ x))
      unitSquare volume :=
    (hNull_c.continuousOn.integrableOn_compact isCompact_closedUnitSquare).mono_set
      unitSquare_subset_closedUnitSquare
  have hCal_nn : 0 ≤ ∫ x in unitSquare,
      (Diss x + ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) (X x) (D₁ x) (D₂ x)) := by
    refine MeasureTheory.setIntegral_nonneg
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun x _ => ?_
    exact hcal (X x) (D₁ x) (D₂ x) (isCurlFreeJet_trigPoly t₀ L x)
  rw [MeasureTheory.integral_add hint_Diss hint_Null, hNull0, add_zero] at hCal_nn
  linarith

private lemma genTrigEnergy_le_zero
    {f : Mat2 → ℝ} {df hfq : Mat2 → Mat2 → ℝ} (coeff : Fin 11 → ℝ)
    (hf_cont : Continuous f)
    (hdf_cont : Continuous (fun p : Mat2 × Mat2 => df p.1 p.2))
    (hdf_add : ∀ X V₁ V₂ : Mat2, df X (V₁ + V₂) = df X V₁ + df X V₂)
    (hdf_chain : ∀ {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) →
        HasDerivAt (fun s => f (Y s)) (df (Y s₀) V) s₀)
    (hhfq_cont : Continuous (fun p : Mat2 × Mat2 => hfq p.1 p.2))
    (hdf_self : ∀ {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀) →
      (∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) →
        HasDerivAt (fun s => df (Y s) (W s)) (hfq (Y s₀) (W s₀) + df (Y s₀) W') s₀)
    (hcal : ∀ X D₁ D₂ : Mat2, IsCurlFreeJet D₁ D₂ →
      0 ≤ hfq X D₁ + hfq X D₂ + ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) X D₁ D₂)
    (A : Mat2) (L : List TrigMode2D) {T : ℝ} (hT : 0 ≤ T) :
    genTrigEnergy f A L T ≤ genTrigEnergy f A L 0 := by
  have hdiff : Differentiable ℝ (genTrigEnergy f A L) := fun t =>
    (hasDerivAt_genTrigEnergy hf_cont hdf_cont hdf_chain A L t).differentiableAt
  have hanti : AntitoneOn (genTrigEnergy f A L) (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t _ => by
        rw [(hasDerivAt_genTrigEnergy hf_cont hdf_cont hdf_chain A L t).deriv]
        exact integral_genTrigIntegrandDeriv_nonpos coeff hdf_cont hdf_add hhfq_cont
          hdf_self hcal A L t
  exact hanti ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩ hT

private def matToVec4 (M : Mat2) : Fin 4 → ℝ :=
  ![M 0 0, M 0 1, M 1 0, M 1 1]

private def vec4ToMat (v : Fin 4 → ℝ) : Mat2 :=
  !![v 0, v 1; v 2, v 3]

private lemma vec4ToMat_matToVec4 (M : Mat2) : vec4ToMat (matToVec4 M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma continuous_matToVec4 : Continuous matToVec4 := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · simpa [matToVec4] using continuous_mat_entry 0 0
  · simpa [matToVec4] using continuous_mat_entry 0 1
  · simpa [matToVec4] using continuous_mat_entry 1 0
  · simpa [matToVec4] using continuous_mat_entry 1 1

private lemma continuous_vec4ToMat : Continuous vec4ToMat := by
  refine continuous_mat_of_entries fun i j => ?_
  fin_cases i <;> fin_cases j
  · simpa [vec4ToMat] using continuous_apply (0 : Fin 4)
  · simpa [vec4ToMat] using continuous_apply (1 : Fin 4)
  · simpa [vec4ToMat] using continuous_apply (2 : Fin 4)
  · simpa [vec4ToMat] using continuous_apply (3 : Fin 4)

private lemma tendsto_unitSquare_of_unif {ι : Type*} {l : Filter ι}
    {f : Mat2 → ℝ} (hf_cont : Continuous f) (A : Mat2)
    {J : (Fin 2 → ℝ) → Mat2} {Jk : ι → (Fin 2 → ℝ) → Mat2}
    (hJ_cont : Continuous J) (hJk_cont : ∀ k, Continuous (Jk k))
    (hunif : ∀ δ > 0, ∀ᶠ k in l, ∀ x ∈ closedUnitSquare, ∀ i j : Fin 2,
      |Jk k x i j - J x i j| ≤ δ) :
    Tendsto (fun k => ∫ x in unitSquare, f (A + Jk k x)) l
      (𝓝 (∫ x in unitSquare, f (A + J x))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let F4 : (Fin 4 → ℝ) → ℝ := fun v => f (vec4ToMat v)
  have hF4_c : Continuous F4 := hf_cont.comp continuous_vec4ToMat
  obtain ⟨R, hR⟩ := isCompact_closedUnitSquare.exists_bound_of_continuousOn
    (continuous_matToVec4.comp (continuous_const.add hJ_cont)).continuousOn
  have hK : IsCompact (Metric.closedBall (0 : Fin 4 → ℝ) (|R| + 2)) :=
    isCompact_closedBall (0 : Fin 4 → ℝ) (|R| + 2)
  have huc := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF4_c.continuousOn)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (ε / 2) (half_pos hε)
  set δ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) zero_lt_one
  filter_upwards [hunif δ hδ_pos] with k hk
  have hpt : ∀ x ∈ unitSquare,
      ‖f (A + Jk k x) - f (A + J x)‖ ≤ ε / 2 := by
    intro x hx
    have hxc : x ∈ closedUnitSquare := unitSquare_subset_closedUnitSquare hx
    have hdist_le : dist (matToVec4 (A + Jk k x)) (matToVec4 (A + J x)) ≤ δ := by
      rw [dist_pi_le_iff hδ_pos.le]
      intro idx
      fin_cases idx
      · simpa [matToVec4, Real.dist_eq] using hk x hxc 0 0
      · simpa [matToVec4, Real.dist_eq] using hk x hxc 0 1
      · simpa [matToVec4, Real.dist_eq] using hk x hxc 1 0
      · simpa [matToVec4, Real.dist_eq] using hk x hxc 1 1
    have hdist : dist (matToVec4 (A + Jk k x)) (matToVec4 (A + J x)) < δ₀ :=
      lt_of_le_of_lt hdist_le (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
    have hAJ_mem : matToVec4 (A + J x) ∈ Metric.closedBall (0 : Fin 4 → ℝ) (|R| + 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖matToVec4 (A + J x)‖ ≤ R := hR x hxc
      linarith [le_abs_self R]
    have hAJk_mem : matToVec4 (A + Jk k x) ∈ Metric.closedBall (0 : Fin 4 → ℝ) (|R| + 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖matToVec4 (A + J x)‖ ≤ R := hR x hxc
      have h2 : dist (matToVec4 (A + Jk k x)) (matToVec4 (A + J x)) ≤ 1 :=
        hdist_le.trans (min_le_right _ _)
      have htri : ‖matToVec4 (A + Jk k x)‖ ≤
          dist (matToVec4 (A + Jk k x)) (matToVec4 (A + J x)) + ‖matToVec4 (A + J x)‖ := by
        simpa [dist_eq_norm] using
          norm_add_le (matToVec4 (A + Jk k x) - matToVec4 (A + J x)) (matToVec4 (A + J x))
      linarith [le_abs_self R]
    have hd_f := hδ₀ (matToVec4 (A + Jk k x)) hAJk_mem (matToVec4 (A + J x)) hAJ_mem hdist
    dsimp only [F4] at hd_f
    rw [vec4ToMat_matToVec4, vec4ToMat_matToVec4, Real.dist_eq] at hd_f
    rw [Real.norm_eq_abs]
    exact le_of_lt hd_f
  have hint_k : IntegrableOn (fun x => f (A + Jk k x)) unitSquare volume :=
    ((hf_cont.comp (continuous_const.add (hJk_cont k))).continuousOn.integrableOn_compact
      isCompact_closedUnitSquare).mono_set unitSquare_subset_closedUnitSquare
  have hint_0 : IntegrableOn (fun x => f (A + J x)) unitSquare volume :=
    ((hf_cont.comp (continuous_const.add hJ_cont)).continuousOn.integrableOn_compact
      isCompact_closedUnitSquare).mono_set unitSquare_subset_closedUnitSquare
  rw [Real.dist_eq, ← MeasureTheory.integral_sub hint_k hint_0, ← Real.norm_eq_abs]
  have hnorm_le : ‖∫ x in unitSquare, (f (A + Jk k x) - f (A + J x))‖ ≤
      (ε / 2) * (volume unitSquare).toReal := by
    have hr := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      volume_unitSquare_ne_top.lt_top hpt
    simpa [Measure.real, volume_unitSquare_toReal] using hr
  rw [volume_unitSquare_toReal, mul_one] at hnorm_le
  linarith

private lemma mode_bound_exp_decay (M : TrigMode2D) {t : ℝ} (ht : 0 ≤ t)
    (x : Fin 2 → ℝ) (i j : Fin 2) :
    |jacTrigMode t M x i j| ≤
      (|modeFreq M j| * (|M.b i| + |M.a i|)) * Real.exp (-(4 * Real.pi ^ 2) * t) := by
  by_cases hm0 : M.m0 = 0 ∧ M.m1 = 0
  · have hfreq0 : modeFreq M j = 0 := by
      rcases hm0 with ⟨h0, h1⟩
      by_cases hj : j = 0 <;> simp [modeFreq, modeFreq0, modeFreq1, hj, h0, h1]
    simp [jacTrigMode, hfreq0]
  · have hsq_ge1 : (1 : ℝ) ≤ (M.m0 : ℝ) ^ 2 + (M.m1 : ℝ) ^ 2 := by
      have hz : (1 : ℤ) ≤ M.m0 ^ 2 + M.m1 ^ 2 := by
        rcases not_and_or.mp hm0 with h0 | h1
        · have : 0 < M.m0 ^ 2 := sq_pos_of_ne_zero h0
          linarith [sq_nonneg M.m1]
        · have : 0 < M.m1 ^ 2 := sq_pos_of_ne_zero h1
          linarith [sq_nonneg M.m0]
      exact_mod_cast hz
    have hrate_ge : 4 * Real.pi ^ 2 ≤ modeRate M := by
      dsimp only [modeRate, modeFreq0, modeFreq1]
      have hpi2 : 0 ≤ 4 * Real.pi ^ 2 := by positivity
      calc 4 * Real.pi ^ 2 = 4 * Real.pi ^ 2 * 1 := by ring
        _ ≤ 4 * Real.pi ^ 2 * ((M.m0 : ℝ) ^ 2 + (M.m1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_ge1 hpi2
        _ = (2 * Real.pi * (M.m0 : ℝ)) ^ 2 + (2 * Real.pi * (M.m1 : ℝ)) ^ 2 := by ring
    have hexp_le : Real.exp (-modeRate M * t) ≤ Real.exp (-(4 * Real.pi ^ 2) * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have htrig_le : |M.b i * Real.cos (modePhase M x) - M.a i * Real.sin (modePhase M x)| ≤
        |M.b i| + |M.a i| := by
      calc |M.b i * Real.cos (modePhase M x) - M.a i * Real.sin (modePhase M x)|
          ≤ |M.b i * Real.cos (modePhase M x)| + |M.a i * Real.sin (modePhase M x)| :=
            abs_sub _ _
        _ = |M.b i| * |Real.cos (modePhase M x)| + |M.a i| * |Real.sin (modePhase M x)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |M.b i| * 1 + |M.a i| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
        _ = |M.b i| + |M.a i| := by ring
    simp only [jacTrigMode, Matrix.of_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-modeRate M * t) * |modeFreq M j| *
          |M.b i * Real.cos (modePhase M x) - M.a i * Real.sin (modePhase M x)|
        ≤ Real.exp (-(4 * Real.pi ^ 2) * t) * |modeFreq M j| * (|M.b i| + |M.a i|) := by
          have h1 : Real.exp (-modeRate M * t) * |modeFreq M j| ≤
              Real.exp (-(4 * Real.pi ^ 2) * t) * |modeFreq M j| :=
            mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
          exact mul_le_mul h1 htrig_le (abs_nonneg _) (by positivity)
      _ = (|modeFreq M j| * (|M.b i| + |M.a i|)) * Real.exp (-(4 * Real.pi ^ 2) * t) := by ring

private lemma le_genTrigEnergy_zero
    {f : Mat2 → ℝ} {df hfq : Mat2 → Mat2 → ℝ} (coeff : Fin 11 → ℝ)
    (hf_cont : Continuous f)
    (hdf_cont : Continuous (fun p : Mat2 × Mat2 => df p.1 p.2))
    (hdf_add : ∀ X V₁ V₂ : Mat2, df X (V₁ + V₂) = df X V₁ + df X V₂)
    (hdf_chain : ∀ {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) →
        HasDerivAt (fun s => f (Y s)) (df (Y s₀) V) s₀)
    (hhfq_cont : Continuous (fun p : Mat2 × Mat2 => hfq p.1 p.2))
    (hdf_self : ∀ {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀) →
      (∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) →
        HasDerivAt (fun s => df (Y s) (W s)) (hfq (Y s₀) (W s₀) + df (Y s₀) W') s₀)
    (hcal : ∀ X D₁ D₂ : Mat2, IsCurlFreeJet D₁ D₂ →
      0 ≤ hfq X D₁ + hfq X D₂ + ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) X D₁ D₂)
    (A : Mat2) (L : List TrigMode2D) :
    f A ≤ genTrigEnergy f A L 0 := by
  let C : ℝ := (L.map (fun M =>
    (|modeFreq M 0| + |modeFreq M 1|) * (|M.b 0| + |M.a 0| + |M.b 1| + |M.a 1|))).sum
  have hbound_L : ∀ {t : ℝ}, 0 ≤ t → ∀ x : Fin 2 → ℝ, ∀ i j : Fin 2,
      |jacTrigPoly t L x i j| ≤ C * Real.exp (-(4 * Real.pi ^ 2) * t) := by
    intro t ht x i j
    dsimp only [jacTrigPoly, C]
    rw [sumMatModes_apply]
    induction L with
    | nil => simp
    | cons M rest ih =>
      simp only [List.map_cons, List.sum_cons]
      calc |jacTrigMode t M x i j + (rest.map (fun M' => jacTrigMode t M' x i j)).sum|
          ≤ |jacTrigMode t M x i j| + |(rest.map (fun M' => jacTrigMode t M' x i j)).sum| :=
            abs_add_le _ _
        _ ≤ (|modeFreq M j| * (|M.b i| + |M.a i|)) * Real.exp (-(4 * Real.pi ^ 2) * t) +
              (rest.map (fun M' => (|modeFreq M' 0| + |modeFreq M' 1|) *
                (|M'.b 0| + |M'.a 0| + |M'.b 1| + |M'.a 1|))).sum *
                Real.exp (-(4 * Real.pi ^ 2) * t) :=
            add_le_add (mode_bound_exp_decay M ht x i j) ih
        _ ≤ ((|modeFreq M 0| + |modeFreq M 1|) * (|M.b 0| + |M.a 0| + |M.b 1| + |M.a 1|)) *
              Real.exp (-(4 * Real.pi ^ 2) * t) +
              (rest.map (fun M' => (|modeFreq M' 0| + |modeFreq M' 1|) *
                (|M'.b 0| + |M'.a 0| + |M'.b 1| + |M'.a 1|))).sum *
                Real.exp (-(4 * Real.pi ^ 2) * t) := by
            refine add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (le_refl _)
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · fin_cases j <;> simp [abs_nonneg]
            · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
                linarith [abs_nonneg (M.b 0), abs_nonneg (M.a 0),
                  abs_nonneg (M.b 1), abs_nonneg (M.a 1)]
        _ = (((|modeFreq M 0| + |modeFreq M 1|) * (|M.b 0| + |M.a 0| + |M.b 1| + |M.a 1|)) +
              (rest.map (fun M' => (|modeFreq M' 0| + |modeFreq M' 1|) *
                (|M'.b 0| + |M'.a 0| + |M'.b 1| + |M'.a 1|))).sum) *
                Real.exp (-(4 * Real.pi ^ 2) * t) := by ring
  have htend_exp : Tendsto (fun n : ℕ => C * Real.exp (-(4 * Real.pi ^ 2) * (n : ℝ)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hC_nn : 0 ≤ C := by
      dsimp only [C]
      refine List.sum_nonneg ?_
      intro y hy
      rcases List.mem_map.mp hy with ⟨M, _, rfl⟩
      positivity
    set a : ℝ := 4 * Real.pi ^ 2
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((|C| + 1) / (a * ε))
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast ( Nat.lt_of_lt_of_le Nat.zero_lt_one hn1 )
    have hexp_ge : a * (n : ℝ) < Real.exp (a * (n : ℝ)) := by
      have := Real.add_one_le_exp (a * (n : ℝ))
      linarith
    have hexp_le : Real.exp (-a * (n : ℝ)) ≤ 1 / (a * (n : ℝ)) := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (mul_pos ha_pos hn_pos) hexp_ge.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (Real.exp_pos _).le)]
    have h1 : C * Real.exp (-a * (n : ℝ)) ≤ (|C| + 1) / (a * (n : ℝ)) := by
      calc C * Real.exp (-a * (n : ℝ))
          ≤ C * (1 / (a * (n : ℝ))) := mul_le_mul_of_nonneg_left hexp_le hC_nn
        _ ≤ (|C| + 1) * (1 / (a * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
        _ = (|C| + 1) / (a * (n : ℝ)) := by ring
    have h2 : (|C| + 1) / (a * (n : ℝ)) < ε := by
      rw [div_lt_iff₀ (mul_pos ha_pos hn_pos)]
      have h3 : (|C| + 1) / (a * ε) < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hn0)
      rw [div_lt_iff₀ (mul_pos ha_pos hε)] at h3
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hunif : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ closedUnitSquare, ∀ i j : Fin 2,
      |jacTrigPoly (n : ℝ) L x i j - (0 : Mat2) i j| ≤ δ := by
    intro δ hδ
    have hev := (Metric.tendsto_nhds.mp htend_exp) δ hδ
    filter_upwards [hev] with n hn x _ i j
    rw [Real.dist_eq, sub_zero] at hn
    simp only [Matrix.zero_apply, sub_zero]
    exact (hbound_L (Nat.cast_nonneg n) x i j).trans ((le_abs_self _).trans hn.le)
  have htendE : Tendsto (fun n : ℕ => genTrigEnergy f A L (n : ℝ)) atTop
      (𝓝 (∫ x in unitSquare, f (A + 0))) :=
    tendsto_unitSquare_of_unif hf_cont A continuous_const
      (fun n => continuous_mat_of_entries fun i j => (continuous_trigPoly_entries (n : ℝ) L i j).1)
      hunif
  have hconst_int : (∫ x in unitSquare, f (A + 0)) = f A := by
    simp [add_zero, Measure.real, volume_unitSquare_toReal]
  rw [hconst_int] at htendE
  exact le_of_tendsto htendE (Eventually.of_forall fun n =>
    genTrigEnergy_le_zero coeff hf_cont hdf_cont hdf_add hdf_chain hhfq_cont hdf_self hcal
      A L (Nat.cast_nonneg n))

/-! ### 4. Cosine-power trigonometric convolution and uniform `C¹` Jacobian approximation -/

private def cosKernel (N : ℕ) (s : ℝ) : ℝ :=
  ((1 + Real.cos (2 * Real.pi * s)) / 2) ^ N

private def cosKernelNorm (N : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, cosKernel N s

private lemma cosKernel_nonneg (N : ℕ) (s : ℝ) : 0 ≤ cosKernel N s := by
  unfold cosKernel
  refine pow_nonneg ?_ N
  linarith [Real.neg_one_le_cos (2 * Real.pi * s)]

private lemma cosKernel_periodic (N : ℕ) : Function.Periodic (cosKernel N) 1 := by
  intro s
  unfold cosKernel
  have h1 : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [h1, Real.cos_add_int_mul_two_pi]

private lemma continuous_cosKernel (N : ℕ) : Continuous (cosKernel N) := by
  unfold cosKernel; continuity

private lemma integral_cosKernel_shift (N : ℕ) (x₀ : ℝ) :
    (∫ u in (0 : ℝ)..1, cosKernel N (x₀ - u)) = cosKernelNorm N := by
  rw [intervalIntegral.integral_comp_sub_left (cosKernel N) x₀, sub_zero]
  have hper := (cosKernel_periodic N).intervalIntegral_add_eq (x₀ - 1) 0
  have h1 : x₀ - 1 + 1 = x₀ := by ring
  have h2 : (0 : ℝ) + 1 = 1 := by ring
  rw [h1, h2] at hper
  exact hper

private lemma one_sub_le_cos {θ : ℝ} (hθ : 0 ≤ θ) : 1 - θ ≤ Real.cos θ := by
  have hftc : ∫ t in (0 : ℝ)..θ, (-Real.sin t) = Real.cos θ - Real.cos 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => Real.hasDerivAt_cos t)
      (Real.continuous_sin.neg.intervalIntegrable 0 θ)
  rw [Real.cos_zero] at hftc
  have hle : ∫ t in (0 : ℝ)..θ, (-1 : ℝ) ≤ ∫ t in (0 : ℝ)..θ, (-Real.sin t) :=
    intervalIntegral.integral_mono_on hθ (intervalIntegrable_const)
      (Real.continuous_sin.neg.intervalIntegrable 0 θ)
      (fun t _ => neg_le_neg (Real.sin_le_one t))
  have hc : (∫ t in (0 : ℝ)..θ, (-1 : ℝ)) = -θ := by simp
  linarith

private lemma bernoulli_sub_le_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * a ≤ (1 - a) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have ih := bernoulli_sub_le_pow ha0 ha1 n
    have h1ma : 0 ≤ 1 - a := by linarith
    have hmul : (1 - (n : ℝ) * a) * (1 - a) ≤ (1 - a) ^ n * (1 - a) :=
      mul_le_mul_of_nonneg_right ih h1ma
    have hna : 0 ≤ (n : ℝ) * a ^ 2 := by positivity
    nlinarith

private lemma cosKernelNorm_ge (N : ℕ) :
    3 / (16 * Real.pi * ((N : ℝ) + 1)) ≤ cosKernelNorm N := by
  set r : ℝ := 1 / (4 * Real.pi * ((N : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := by
    have hden : (1 : ℝ) ≤ 4 * Real.pi * ((N : ℝ) + 1) := by
      have : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    exact div_le_one_of_le₀ hden (by positivity)
  have hge_on : ∀ s ∈ Set.Icc (0 : ℝ) r, (3 / 4 : ℝ) ≤ cosKernel N s := by
    intro s ⟨hs0, hsr⟩
    unfold cosKernel
    have h2pi_s : 2 * Real.pi * s ≤ 1 / (2 * ((N : ℝ) + 1)) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      calc 2 * Real.pi * s ≤ 2 * Real.pi * r :=
            mul_le_mul_of_nonneg_left hsr (by positivity)
        _ = 1 / (2 * ((N : ℝ) + 1)) := by
            dsimp only [r]; field_simp; ring
    have hcos : 1 - 1 / (2 * ((N : ℝ) + 1)) ≤ Real.cos (2 * Real.pi * s) := by
      have h1 := one_sub_le_cos (by positivity : 0 ≤ 2 * Real.pi * s)
      linarith
    have hbase : 1 - 1 / (4 * ((N : ℝ) + 1)) ≤ (1 + Real.cos (2 * Real.pi * s)) / 2 := by
      have hrew : 1 - 1 / (2 * ((N : ℝ) + 1)) = 1 - 2 * (1 / (4 * ((N : ℝ) + 1))) := by
        field_simp; ring
      rw [hrew] at hcos
      linarith
    have ha0 : 0 ≤ 1 / (4 * ((N : ℝ) + 1)) := by positivity
    have ha1 : 1 / (4 * ((N : ℝ) + 1)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    have hbern := bernoulli_sub_le_pow ha0 ha1 N
    have hpow : (1 - 1 / (4 * ((N : ℝ) + 1))) ^ N ≤
        ((1 + Real.cos (2 * Real.pi * s)) / 2) ^ N :=
      pow_le_pow_left₀ (by linarith) hbase N
    have hN_frac : (N : ℝ) * (1 / (4 * ((N : ℝ) + 1))) ≤ 1 / 4 := by
      have hd : (0 : ℝ) < 4 * ((N : ℝ) + 1) := by positivity
      rw [mul_one_div, div_le_iff₀ hd]
      linarith
    linarith
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    ((continuous_cosKernel N).intervalIntegrable (μ := volume) 0 r)
    ((continuous_cosKernel N).intervalIntegrable (μ := volume) r 1)).symm
  unfold cosKernelNorm
  rw [hsplit]
  have htail_nn : 0 ≤ ∫ s in r..1, cosKernel N s :=
    intervalIntegral.integral_nonneg hr_le1 (fun s _ => cosKernel_nonneg N s)
  have hhead_ge : ∫ s in (0 : ℝ)..r, (3 / 4 : ℝ) ≤ ∫ s in (0 : ℝ)..r, cosKernel N s :=
    intervalIntegral.integral_mono_on hr_pos.le intervalIntegrable_const
      ((continuous_cosKernel N).intervalIntegrable 0 r) hge_on
  have hhead_val : (∫ s in (0 : ℝ)..r, (3 / 4 : ℝ)) = 3 / (16 * Real.pi * ((N : ℝ) + 1)) := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, r]
    field_simp; ring
  linarith

private lemma cosKernelNorm_pos (N : ℕ) : 0 < cosKernelNorm N :=
  lt_of_lt_of_le (by positivity) (cosKernelNorm_ge N)

private lemma cosKernel_le_on_away {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ (N : ℕ) {s : ℝ}, δ ≤ |s| → |s| ≤ 1 - δ → cosKernel N s ≤ q ^ N := by
  set q : ℝ := (1 + Real.cos (2 * Real.pi * δ)) / 2
  have h2pi_δ_pos : 0 < 2 * Real.pi * δ := by positivity
  have h2pi_δ_lt_pi : 2 * Real.pi * δ < Real.pi := by nlinarith [Real.pi_pos]
  have hq0 : 0 ≤ q := by
    dsimp only [q]; linarith [Real.neg_one_le_cos (2 * Real.pi * δ)]
  have hq1 : q < 1 := by
    have hlt : Real.cos (2 * Real.pi * δ) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
        ⟨h2pi_δ_pos.le, h2pi_δ_lt_pi.le⟩ h2pi_δ_pos
    rw [Real.cos_zero] at hlt
    dsimp only [q]; linarith
  refine ⟨q, hq0, hq1, fun N s hs1 hs2 => ?_⟩
  unfold cosKernel
  refine pow_le_pow_left₀ (by linarith [Real.neg_one_le_cos (2 * Real.pi * s)]) ?_ N
  have hcos_abs : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * |s|) := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, mul_neg, Real.cos_neg]
  rw [hcos_abs]
  set u := 2 * Real.pi * |s|
  have hu_ge : 2 * Real.pi * δ ≤ u :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  have hu_le : u ≤ 2 * Real.pi - 2 * Real.pi * δ := by
    calc u ≤ 2 * Real.pi * (1 - δ) := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = 2 * Real.pi - 2 * Real.pi * δ := by ring
  have hcos_le : Real.cos u ≤ Real.cos (2 * Real.pi * δ) := by
    rcases le_total u Real.pi with hupi | hpiu
    · exact Real.strictAntiOn_cos.antitoneOn
        ⟨h2pi_δ_pos.le, h2pi_δ_lt_pi.le⟩ ⟨by linarith, hupi⟩ hu_ge
    · rw [← Real.cos_two_pi_sub u]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨h2pi_δ_pos.le, h2pi_δ_lt_pi.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  dsimp only [q]; linarith

private lemma tendsto_pow_div_cosKernelNorm {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun N : ℕ => q ^ N / cosKernelNorm N) atTop (𝓝 0) := by
  by_cases hqz : q = 0
  · subst hqz
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    simp [zero_pow (Nat.one_le_iff_ne_zero.mp hN), hε]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
    set a : ℝ := (1 - q) / q
    have ha_pos : 0 < a := div_pos (by linarith) hq_pos
    have h1pa : 1 + a = 1 / q := by dsimp only [a]; field_simp; ring
    have hquad : ∀ n : ℕ, 2 ≤ n → ((n : ℝ) * ((n : ℝ) - 1) / 2) * a ^ 2 ≤ (1 + a) ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm2 : 2 ≤ m
        · rw [pow_succ (1 + a) m]
          push_cast
          have h1 := ih hm2
          have hlin : 1 + (m : ℝ) * a ≤ (1 + a) ^ m := by
            have hsub : ∀ k : ℕ, 1 + (k : ℝ) * a ≤ (1 + a) ^ k := by
              intro k
              induction k with
              | zero => simp
              | succ k' ihk =>
                rw [pow_succ (1 + a) k']
                push_cast
                have : (1 + (k' : ℝ) * a) * (1 + a) ≤ (1 + a) ^ k' * (1 + a) :=
                  mul_le_mul_of_nonneg_right ihk (by positivity)
                nlinarith [sq_nonneg a]
            exact hsub m
          have hstep : (((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2) * a ^ 2 =
              ((m : ℝ) * ((m : ℝ) - 1) / 2) * a ^ 2 + ((m : ℝ) * a) * a := by ring
          rw [hstep]
          have hmul : ((1 + a) ^ m) * (1 + a) = (1 + a) ^ m + (1 + a) ^ m * a := by ring
          rw [hmul]
          have h2 : ((m : ℝ) * a) * a ≤ (1 + a) ^ m * a :=
            mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
          linarith
        · have hm1 : m = 1 := by omega
          subst hm1
          norm_num
          nlinarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K : ℝ := 32 * Real.pi / a ^ 2
    have hK_pos : 0 < K := by positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K / ε)
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with N hN
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN_gt : K / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hNN0)
    have hN_real2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hq_pow : q ^ N ≤ 2 / (a ^ 2 * (N : ℝ) * ((N : ℝ) - 1)) := by
      have h1 : ((N : ℝ) * ((N : ℝ) - 1) / 2) * a ^ 2 ≤ (1 / q) ^ N := by
        rw [← h1pa]; exact hquad N hN2
      have hqN_pos : 0 < q ^ N := pow_pos hq_pos N
      have hd_pos : 0 < a ^ 2 * (N : ℝ) * ((N : ℝ) - 1) := by positivity
      rw [one_div_pow] at h1
      rw [le_div_iff₀ hd_pos]
      have hmul := mul_le_mul_of_nonneg_right h1 hqN_pos.le
      rw [one_div_mul_cancel (ne_of_gt hqN_pos)] at hmul
      linarith
    have hZ := cosKernelNorm_ge N
    have hZ_pos := cosKernelNorm_pos N
    have hratio : q ^ N / cosKernelNorm N ≤ K / (N : ℝ) := by
      have h1 : q ^ N / cosKernelNorm N ≤
          (2 / (a ^ 2 * (N : ℝ) * ((N : ℝ) - 1))) /
            (3 / (16 * Real.pi * ((N : ℝ) + 1))) := by
        refine div_le_div₀ (by positivity) hq_pow (by positivity) hZ
      refine h1.trans ?_
      dsimp only [K]
      have hd1 : 0 < 3 * a ^ 2 * (N : ℝ) * ((N : ℝ) - 1) := by positivity
      have hsimp : (2 / (a ^ 2 * (N : ℝ) * ((N : ℝ) - 1))) /
          (3 / (16 * Real.pi * ((N : ℝ) + 1))) =
          (32 * Real.pi * ((N : ℝ) + 1)) / (3 * a ^ 2 * (N : ℝ) * ((N : ℝ) - 1)) := by
        field_simp; norm_num
      rw [hsimp, div_le_div_iff₀ hd1 hN_pos]
      have hpoly : 32 * Real.pi * ((N : ℝ) + 1) * (N : ℝ) ≤
          32 * Real.pi * (3 * (N : ℝ) * ((N : ℝ) - 1)) := by
        have hquad_N : ((N : ℝ) + 1) * (N : ℝ) ≤ 3 * (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
        have hpi_nn : (0 : ℝ) ≤ 32 * Real.pi := by positivity
        calc 32 * Real.pi * ((N : ℝ) + 1) * (N : ℝ)
            = (32 * Real.pi) * (((N : ℝ) + 1) * (N : ℝ)) := by ring
          _ ≤ (32 * Real.pi) * (3 * (N : ℝ) * ((N : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hquad_N hpi_nn
      have hrew : 32 * Real.pi / a ^ 2 * (3 * a ^ 2 * (N : ℝ) * ((N : ℝ) - 1)) =
          32 * Real.pi * (3 * (N : ℝ) * ((N : ℝ) - 1)) := by
        have ha_ne : a ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ha_pos)
        field_simp
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg hq0 N) hZ_pos.le)]
    have hKN_lt : K / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hN_pos]
      rw [div_lt_iff₀ hε] at hN_gt
      linarith
    exact lt_of_le_of_lt hratio hKN_lt

private def evalCos1D (C : List (ℤ × ℝ)) (s : ℝ) : ℝ :=
  (C.map (fun p => p.2 * Real.cos (2 * Real.pi * (p.1 : ℝ) * s))).sum

private def stepCosModes : List (ℤ × ℝ) → List (ℤ × ℝ)
  | [] => []
  | (m, w) :: rest =>
    (m, w / 2) :: (m + 1, w / 4) :: (m - 1, w / 4) :: stepCosModes rest

private def cosPowModes : ℕ → List (ℤ × ℝ)
  | 0 => [(0, 1)]
  | n + 1 => stepCosModes (cosPowModes n)

private lemma evalCos1D_stepCosModes (C : List (ℤ × ℝ)) (s : ℝ) :
    evalCos1D (stepCosModes C) s =
      evalCos1D C s * ((1 + Real.cos (2 * Real.pi * s)) / 2) := by
  induction C with
  | nil => simp [stepCosModes, evalCos1D]
  | cons p rest ih =>
    rcases p with ⟨m, w⟩
    simp only [stepCosModes, evalCos1D, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hp1 : 2 * Real.pi * ((m + 1 : ℤ) : ℝ) * s =
        2 * Real.pi * (m : ℝ) * s + 2 * Real.pi * s := by push_cast; ring
    have hm1 : 2 * Real.pi * ((m - 1 : ℤ) : ℝ) * s =
        2 * Real.pi * (m : ℝ) * s - 2 * Real.pi * s := by push_cast; ring
    rw [hp1, hm1, Real.cos_add, Real.cos_sub]
    ring

private lemma evalCos1D_cosPowModes (N : ℕ) (s : ℝ) :
    evalCos1D (cosPowModes N) s = cosKernel N s := by
  induction N with
  | zero => simp [cosPowModes, evalCos1D, cosKernel]
  | succ n ih =>
    simp only [cosPowModes, evalCos1D_stepCosModes, ih, cosKernel, pow_succ]

private def mkFourierMode (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (c : ℝ) (m0 m1 : ℤ) :
    TrigMode2D where
  m0 := m0
  m1 := m1
  a := fun i => c * ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
    φ ![u₀, u₁] i * Real.cos (2 * Real.pi * ((m0 : ℝ) * u₀ + (m1 : ℝ) * u₁))
  b := fun i => c * ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
    φ ![u₀, u₁] i * Real.sin (2 * Real.pi * ((m0 : ℝ) * u₀ + (m1 : ℝ) * u₁))

private def convTrigModes (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (N : ℕ) : List TrigMode2D :=
  let z2 := cosKernelNorm N ^ 2
  (cosPowModes N).flatMap fun p0 =>
    (cosPowModes N).flatMap fun p1 =>
      let c := p0.2 * p1.2 / (2 * z2)
      [mkFourierMode φ c p0.1 p1.1, mkFourierMode φ c p0.1 (-p1.1)]

private lemma hasDerivAt_φ_coord0 {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (u₀ u₁ : ℝ) (i : Fin 2) :
    HasDerivAt (fun s : ℝ => φ ![s, u₁] i) (jac φ ![u₀, u₁] i 0) u₀ := by
  have hline : HasDerivAt (fun s : ℝ => (![s, u₁] : Fin 2 → ℝ)) (Pi.single 0 1) u₀ := by
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa using hasDerivAt_id' u₀
    · simpa using hasDerivAt_const u₀ u₁
  have hf : HasFDerivAt φ (fderiv ℝ φ ![u₀, u₁]) ![u₀, u₁] :=
    (hφ.differentiable one_ne_zero ![u₀, u₁]).hasFDerivAt
  have hcomp := hf.comp_hasDerivAt u₀ hline
  exact (hasDerivAt_pi.mp hcomp) i

private lemma hasDerivAt_φ_coord1 {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (u₀ u₁ : ℝ) (i : Fin 2) :
    HasDerivAt (fun s : ℝ => φ ![u₀, s] i) (jac φ ![u₀, u₁] i 1) u₁ := by
  have hline : HasDerivAt (fun s : ℝ => (![u₀, s] : Fin 2 → ℝ)) (Pi.single 1 1) u₁ := by
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa using hasDerivAt_const u₁ u₀
    · simpa using hasDerivAt_id' u₁
  have hf : HasFDerivAt φ (fderiv ℝ φ ![u₀, u₁]) ![u₀, u₁] :=
    (hφ.differentiable one_ne_zero ![u₀, u₁]).hasFDerivAt
  have hcomp := hf.comp_hasDerivAt u₁ hline
  exact (hasDerivAt_pi.mp hcomp) i

private lemma continuous_jac_entry {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (i j : Fin 2) :
    Continuous (fun x => jac φ x i j) := by
  have hfd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hev : Continuous (fun x => fderiv ℝ φ x (Pi.single j 1)) :=
    hfd.clm_apply continuous_const
  exact (continuous_apply i).comp hev

private lemma φ_boundary_zero {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsupp : tsupport φ ⊆ unitSquare) (u : ℝ) :
    φ ![0, u] = 0 ∧ φ ![1, u] = 0 ∧ φ ![u, 0] = 0 ∧ φ ![u, 1] = 0 := by
  have h0 : (![0, u] : Fin 2 → ℝ) ∉ tsupport φ := fun h => by
    have := hsupp h 0 (mem_univ 0); simp at this
  have h1 : (![1, u] : Fin 2 → ℝ) ∉ tsupport φ := fun h => by
    have := hsupp h 0 (mem_univ 0); simp at this
  have h2 : (![u, 0] : Fin 2 → ℝ) ∉ tsupport φ := fun h => by
    have := hsupp h 1 (mem_univ 1); simp at this
  have h3 : (![u, 1] : Fin 2 → ℝ) ∉ tsupport φ := fun h => by
    have := hsupp h 1 (mem_univ 1); simp at this
  exact ⟨image_eq_zero_of_notMem_tsupport h0, image_eq_zero_of_notMem_tsupport h1,
    image_eq_zero_of_notMem_tsupport h2, image_eq_zero_of_notMem_tsupport h3⟩

private lemma jacTrigMode_mkFourierMode_eq {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ unitSquare)
    (c : ℝ) (m0 m1 : ℤ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    jacTrigMode 0 (mkFourierMode φ c m0 m1) x i j =
      c * ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        jac φ ![u₀, u₁] i j *
          Real.cos (2 * Real.pi * ((m0 : ℝ) * (x 0 - u₀) + (m1 : ℝ) * (x 1 - u₁))) := by
  have hφ_c : Continuous (fun y => φ y i) := (continuous_apply i).comp hφ.continuous
  let θu : ℝ → ℝ → ℝ := fun u₀ u₁ => 2 * Real.pi * ((m0 : ℝ) * u₀ + (m1 : ℝ) * u₁)
  have hθu_c : Continuous (fun p : ℝ × ℝ => θu p.1 p.2) := by dsimp only [θu]; continuity
  let θx : ℝ := 2 * Real.pi * ((m0 : ℝ) * x 0 + (m1 : ℝ) * x 1)
  have hfreq_ibp :
      modeFreq (mkFourierMode φ c m0 m1) j *
          (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁)) =
        (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j * Real.cos (θu u₀ u₁)) ∧
      -(modeFreq (mkFourierMode φ c m0 m1) j *
          (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁))) =
        (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j * Real.sin (θu u₀ u₁)) := by
    fin_cases j
    · -- j = 0: swap u₀ and u₁, integrate by parts in u₀, swap back
      simp only [Fin.zero_eta, Fin.isValue]
      have hsw_fs : (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁)) =
          ∫ u₁ in (0 : ℝ)..1, ∫ u₀ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁) :=
        intervalIntegral_swap_01 ((hφ_c.comp continuous_vec2).mul (Real.continuous_sin.comp hθu_c))
      have hsw_fc : (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁)) =
          ∫ u₁ in (0 : ℝ)..1, ∫ u₀ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁) :=
        intervalIntegral_swap_01 ((hφ_c.comp continuous_vec2).mul (Real.continuous_cos.comp hθu_c))
      have hjac0_c := continuous_jac_entry hφ i 0
      have hsw_jc : (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.cos (θu u₀ u₁)) =
          ∫ u₁ in (0 : ℝ)..1, ∫ u₀ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.cos (θu u₀ u₁) :=
        intervalIntegral_swap_01 ((hjac0_c.comp continuous_vec2).mul (Real.continuous_cos.comp hθu_c))
      have hsw_js : (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.sin (θu u₀ u₁)) =
          ∫ u₁ in (0 : ℝ)..1, ∫ u₀ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.sin (θu u₀ u₁) :=
        intervalIntegral_swap_01 ((hjac0_c.comp continuous_vec2).mul (Real.continuous_sin.comp hθu_c))
      have hibp1 : ∀ u₁ : ℝ,
          (2 * Real.pi * (m0 : ℝ)) * (∫ u₀ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁)) =
            ∫ u₀ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.cos (θu u₀ u₁) := by
        intro u₁
        let g : ℝ → ℝ := fun s => -φ ![s, u₁] i * Real.cos (θu s u₁)
        let f1 : ℝ → ℝ := fun s => -(jac φ ![s, u₁] i 0 * Real.cos (θu s u₁))
        let f2 : ℝ → ℝ := fun s => (2 * Real.pi * (m0 : ℝ)) * (φ ![s, u₁] i * Real.sin (θu s u₁))
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (f1 s + f2 s) s := by
          intro s
          have hf0 := (hasDerivAt_φ_coord0 hφ s u₁ i).neg
          have hth : HasDerivAt (fun r => θu r u₁) (2 * Real.pi * (m0 : ℝ)) s :=
            hasDerivAt_congr
              (((hasDerivAt_id' s).const_mul (2 * Real.pi * (m0 : ℝ))).add
                (hasDerivAt_const s (2 * Real.pi * (m1 : ℝ) * u₁)))
              (fun r => by dsimp only [θu]; simp; ring)
              (by ring)
          exact hasDerivAt_congr (hf0.mul hth.cos)
            (fun r => by simp [g])
            (by dsimp only [f1, f2]; simp; ring)
        have hc1 : Continuous (fun s => jac φ ![s, u₁] i 0 * Real.cos (θu s u₁)) :=
          (hjac0_c.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))).mul
            (Real.continuous_cos.comp (hθu_c.comp (continuous_id.prodMk continuous_const)))
        have hc2 : Continuous (fun s => φ ![s, u₁] i * Real.sin (θu s u₁)) :=
          (hφ_c.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))).mul
            (Real.continuous_sin.comp (hθu_c.comp (continuous_id.prodMk continuous_const)))
        have hf1 : Continuous f1 := hc1.neg
        have hf2 : Continuous f2 := continuous_const.mul hc2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hg_deriv s) ((hf1.add hf2).intervalIntegrable 0 1)
        obtain ⟨hb0, hb1, _, _⟩ := φ_boundary_zero hsupp u₁
        have hg01 : g 1 - g 0 = 0 := by simp [g, hb0, hb1]
        rw [hg01, intervalIntegral.integral_add (hf1.intervalIntegrable 0 1)
          (hf2.intervalIntegrable 0 1)] at hftc
        dsimp only [f1, f2] at hftc
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
        linarith
      have hibp2 : ∀ u₁ : ℝ,
          -((2 * Real.pi * (m0 : ℝ)) * (∫ u₀ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁))) =
            ∫ u₀ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 0 * Real.sin (θu u₀ u₁) := by
        intro u₁
        let g : ℝ → ℝ := fun s => φ ![s, u₁] i * Real.sin (θu s u₁)
        let f1 : ℝ → ℝ := fun s => jac φ ![s, u₁] i 0 * Real.sin (θu s u₁)
        let f2 : ℝ → ℝ := fun s => (2 * Real.pi * (m0 : ℝ)) * (φ ![s, u₁] i * Real.cos (θu s u₁))
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (f1 s + f2 s) s := by
          intro s
          have hf0 := hasDerivAt_φ_coord0 hφ s u₁ i
          have hth : HasDerivAt (fun r => θu r u₁) (2 * Real.pi * (m0 : ℝ)) s :=
            hasDerivAt_congr
              (((hasDerivAt_id' s).const_mul (2 * Real.pi * (m0 : ℝ))).add
                (hasDerivAt_const s (2 * Real.pi * (m1 : ℝ) * u₁)))
              (fun r => by dsimp only [θu]; simp; ring)
              (by ring)
          exact hasDerivAt_congr (hf0.mul hth.sin)
            (fun r => by simp [g])
            (by dsimp only [f1, f2]; ring)
        have hf1 : Continuous f1 :=
          (hjac0_c.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))).mul
            (Real.continuous_sin.comp (hθu_c.comp (continuous_id.prodMk continuous_const)))
        have hc2 : Continuous (fun s => φ ![s, u₁] i * Real.cos (θu s u₁)) :=
          (hφ_c.comp (continuous_vec2.comp (continuous_id.prodMk continuous_const))).mul
            (Real.continuous_cos.comp (hθu_c.comp (continuous_id.prodMk continuous_const)))
        have hf2 : Continuous f2 := continuous_const.mul hc2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hg_deriv s) ((hf1.add hf2).intervalIntegrable 0 1)
        obtain ⟨hb0, hb1, _, _⟩ := φ_boundary_zero hsupp u₁
        have hg01 : g 1 - g 0 = 0 := by simp [g, hb0, hb1]
        rw [hg01, intervalIntegral.integral_add (hf1.intervalIntegrable 0 1)
          (hf2.intervalIntegrable 0 1)] at hftc
        dsimp only [f1, f2] at hftc
        rw [intervalIntegral.integral_const_mul] at hftc
        linarith
      have hmf0 : modeFreq (mkFourierMode φ c m0 m1) 0 = 2 * Real.pi * (m0 : ℝ) := rfl
      rw [hmf0, hsw_fs, hsw_fc, hsw_jc, hsw_js, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact ⟨intervalIntegral.integral_congr fun u₁ _ => hibp1 u₁,
        intervalIntegral.integral_congr fun u₁ _ => hibp2 u₁⟩
    · -- j = 1: integrate by parts directly in the inner u₁ integral
      simp only [Fin.mk_one, Fin.isValue]
      have hjac1_c := continuous_jac_entry hφ i 1
      have hibp1 : ∀ u₀ : ℝ,
          (2 * Real.pi * (m1 : ℝ)) * (∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁)) =
            ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 1 * Real.cos (θu u₀ u₁) := by
        intro u₀
        let g : ℝ → ℝ := fun s => -φ ![u₀, s] i * Real.cos (θu u₀ s)
        let f1 : ℝ → ℝ := fun s => -(jac φ ![u₀, s] i 1 * Real.cos (θu u₀ s))
        let f2 : ℝ → ℝ := fun s => (2 * Real.pi * (m1 : ℝ)) * (φ ![u₀, s] i * Real.sin (θu u₀ s))
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (f1 s + f2 s) s := by
          intro s
          have hf1 := (hasDerivAt_φ_coord1 hφ u₀ s i).neg
          have hth : HasDerivAt (fun r => θu u₀ r) (2 * Real.pi * (m1 : ℝ)) s :=
            hasDerivAt_congr
              ((hasDerivAt_const s (2 * Real.pi * (m0 : ℝ) * u₀)).add
                ((hasDerivAt_id' s).const_mul (2 * Real.pi * (m1 : ℝ))))
              (fun r => by dsimp only [θu]; simp; ring)
              (by ring)
          exact hasDerivAt_congr (hf1.mul hth.cos)
            (fun r => by simp [g])
            (by dsimp only [f1, f2]; simp; ring)
        have hc1 : Continuous (fun s => jac φ ![u₀, s] i 1 * Real.cos (θu u₀ s)) :=
          (hjac1_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
            (Real.continuous_cos.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))
        have hc2 : Continuous (fun s => φ ![u₀, s] i * Real.sin (θu u₀ s)) :=
          (hφ_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
            (Real.continuous_sin.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))
        have hf1 : Continuous f1 := hc1.neg
        have hf2 : Continuous f2 := continuous_const.mul hc2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hg_deriv s) ((hf1.add hf2).intervalIntegrable 0 1)
        obtain ⟨_, _, hb2, hb3⟩ := φ_boundary_zero hsupp u₀
        have hg01 : g 1 - g 0 = 0 := by simp [g, hb2, hb3]
        rw [hg01, intervalIntegral.integral_add (hf1.intervalIntegrable 0 1)
          (hf2.intervalIntegrable 0 1)] at hftc
        dsimp only [f1, f2] at hftc
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
        linarith
      have hibp2 : ∀ u₀ : ℝ,
          -((2 * Real.pi * (m1 : ℝ)) * (∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁))) =
            ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i 1 * Real.sin (θu u₀ u₁) := by
        intro u₀
        let g : ℝ → ℝ := fun s => φ ![u₀, s] i * Real.sin (θu u₀ s)
        let f1 : ℝ → ℝ := fun s => jac φ ![u₀, s] i 1 * Real.sin (θu u₀ s)
        let f2 : ℝ → ℝ := fun s => (2 * Real.pi * (m1 : ℝ)) * (φ ![u₀, s] i * Real.cos (θu u₀ s))
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (f1 s + f2 s) s := by
          intro s
          have hf1 := hasDerivAt_φ_coord1 hφ u₀ s i
          have hth : HasDerivAt (fun r => θu u₀ r) (2 * Real.pi * (m1 : ℝ)) s :=
            hasDerivAt_congr
              ((hasDerivAt_const s (2 * Real.pi * (m0 : ℝ) * u₀)).add
                ((hasDerivAt_id' s).const_mul (2 * Real.pi * (m1 : ℝ))))
              (fun r => by dsimp only [θu]; simp; ring)
              (by ring)
          exact hasDerivAt_congr (hf1.mul hth.sin)
            (fun r => by simp [g])
            (by dsimp only [f1, f2]; ring)
        have hf1 : Continuous f1 :=
          (hjac1_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
            (Real.continuous_sin.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))
        have hc2 : Continuous (fun s => φ ![u₀, s] i * Real.cos (θu u₀ s)) :=
          (hφ_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
            (Real.continuous_cos.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))
        have hf2 : Continuous f2 := continuous_const.mul hc2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hg_deriv s) ((hf1.add hf2).intervalIntegrable 0 1)
        obtain ⟨_, _, hb2, hb3⟩ := φ_boundary_zero hsupp u₀
        have hg01 : g 1 - g 0 = 0 := by simp [g, hb2, hb3]
        rw [hg01, intervalIntegral.integral_add (hf1.intervalIntegrable 0 1)
          (hf2.intervalIntegrable 0 1)] at hftc
        dsimp only [f1, f2] at hftc
        rw [intervalIntegral.integral_const_mul] at hftc
        linarith
      have hmf1 : modeFreq (mkFourierMode φ c m0 m1) 1 = 2 * Real.pi * (m1 : ℝ) := rfl
      rw [hmf1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_neg]
      exact ⟨intervalIntegral.integral_congr fun u₀ _ => hibp1 u₀,
        intervalIntegral.integral_congr fun u₀ _ => hibp2 u₀⟩
  obtain ⟨hibp_cos, hibp_sin⟩ := hfreq_ibp
  have hjac_c : Continuous (fun y => jac φ y i j) := continuous_jac_entry hφ i j
  have hph_x : modePhase (mkFourierMode φ c m0 m1) x = θx := by
    simp [modePhase, mkFourierMode, modeFreq0, modeFreq1, θx]; ring
  simp only [jacTrigMode, Matrix.of_apply, mul_zero, Real.exp_zero, one_mul, hph_x]
  have hlin : modeFreq (mkFourierMode φ c m0 m1) j *
      ((mkFourierMode φ c m0 m1).b i * Real.cos θx -
        (mkFourierMode φ c m0 m1).a i * Real.sin θx) =
      c * ((modeFreq (mkFourierMode φ c m0 m1) j *
          (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.sin (θu u₀ u₁))) *
            Real.cos θx +
        (-(modeFreq (mkFourierMode φ c m0 m1) j *
          (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1, φ ![u₀, u₁] i * Real.cos (θu u₀ u₁)))) *
            Real.sin θx) := by
    dsimp only [mkFourierMode, θu]; ring
  rw [hlin, hibp_cos, hibp_sin]
  congr 1
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  have hint_c : Continuous (fun u₀ : ℝ =>
      (∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j * Real.cos (θu u₀ u₁)) * Real.cos θx) := by
    have h1 : Continuous (fun p : ℝ × ℝ => jac φ ![p.1, p.2] i j * Real.cos (θu p.1 p.2)) :=
      (hjac_c.comp continuous_vec2).mul (Real.continuous_cos.comp hθu_c)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u₀ u₁ => jac φ ![u₀, u₁] i j * Real.cos (θu u₀ u₁)) h1 0 1).mul
      continuous_const
  have hint_s : Continuous (fun u₀ : ℝ =>
      (∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j * Real.sin (θu u₀ u₁)) * Real.sin θx) := by
    have h1 : Continuous (fun p : ℝ × ℝ => jac φ ![p.1, p.2] i j * Real.sin (θu p.1 p.2)) :=
      (hjac_c.comp continuous_vec2).mul (Real.continuous_sin.comp hθu_c)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u₀ u₁ => jac φ ![u₀, u₁] i j * Real.sin (θu u₀ u₁)) h1 0 1).mul
      continuous_const
  rw [← intervalIntegral.integral_add (hint_c.intervalIntegrable 0 1)
    (hint_s.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun u₀ _ => ?_
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  have huc : Continuous (fun u₁ : ℝ => jac φ ![u₀, u₁] i j * Real.cos (θu u₀ u₁) * Real.cos θx) :=
    ((hjac_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
      (Real.continuous_cos.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))).mul
      continuous_const
  have hus : Continuous (fun u₁ : ℝ => jac φ ![u₀, u₁] i j * Real.sin (θu u₀ u₁) * Real.sin θx) :=
    ((hjac_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))).mul
      (Real.continuous_sin.comp (hθu_c.comp (continuous_const.prodMk continuous_id)))).mul
      continuous_const
  rw [← intervalIntegral.integral_add (huc.intervalIntegrable 0 1) (hus.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun u₁ _ => ?_
  have hsub : 2 * Real.pi * ((m0 : ℝ) * (x 0 - u₀) + (m1 : ℝ) * (x 1 - u₁)) =
      θx - θu u₀ u₁ := by dsimp only [θx, θu]; ring
  rw [hsub, Real.cos_sub]
  ring

private lemma list_sum_flatMap {α' β' : Type*} (xs : List α') (f : α' → List β') (g : β' → ℝ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun a => ((f a).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma continuous_list_map_sum {α' : Type*} (xs : List α') (f : α' → ℝ → ℝ)
    (hf : ∀ a ∈ xs, Continuous (f a)) :
    Continuous (fun s => (xs.map (fun a => f a s)).sum) := by
  induction xs with
  | nil => simpa using continuous_const
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a (by simp)).add (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

private lemma intervalIntegral_list_sum {α' : Type*} (xs : List α') (f : α' → ℝ → ℝ)
    (hf : ∀ a ∈ xs, Continuous (f a)) :
    (xs.map (fun a => ∫ s in (0 : ℝ)..1, f a s)).sum =
      ∫ s in (0 : ℝ)..1, (xs.map (fun a => f a s)).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hrest_c := continuous_list_map_sum rest f (fun b hb => hf b (List.mem_cons_of_mem a hb))
    rw [ih (fun b hb => hf b (List.mem_cons_of_mem a hb)),
      ← intervalIntegral.integral_add ((hf a (by simp)).intervalIntegrable 0 1)
        (hrest_c.intervalIntegrable 0 1)]

private lemma jacTrigPoly_convTrigModes_eq {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ unitSquare)
    (N : ℕ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    jacTrigPoly 0 (convTrigModes φ N) x i j =
      (1 / cosKernelNorm N ^ 2) * ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        jac φ ![u₀, u₁] i j * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
  have hjac_c := continuous_jac_entry hφ i j
  dsimp only [jacTrigPoly, convTrigModes]
  rw [sumMatModes_apply, list_sum_flatMap]
  have hinner1 : ∀ p0 : ℤ × ℝ,
      (((cosPowModes N).flatMap fun p1 =>
        [mkFourierMode φ (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) p0.1 p1.1,
         mkFourierMode φ (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) p0.1 (-p1.1)]).map
          (fun M => jacTrigMode 0 M x i j)).sum =
      (1 / cosKernelNorm N ^ 2) * ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        jac φ ![u₀, u₁] i j *
          (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))) *
          cosKernel N (x 1 - u₁) := by
    intro p0
    rw [list_sum_flatMap]
    have hpair : ∀ p1 : ℤ × ℝ,
        (([mkFourierMode φ (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) p0.1 p1.1,
           mkFourierMode φ (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) p0.1 (-p1.1)].map
            (fun M => jacTrigMode 0 M x i j)).sum) =
        ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
          (1 / cosKernelNorm N ^ 2) * jac φ ![u₀, u₁] i j *
            (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))) *
            (p1.2 * Real.cos (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁))) := by
      intro p1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [jacTrigMode_mkFourierMode_eq hφ hsupp _ p0.1 p1.1 x i j,
          jacTrigMode_mkFourierMode_eq hφ hsupp _ p0.1 (-p1.1) x i j,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have hc_pos : Continuous (fun u₀ : ℝ => (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) *
          ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + (p1.1 : ℝ) * (x 1 - u₁)))) := by
        have h1 : Continuous (fun q : ℝ × ℝ => jac φ ![q.1, q.2] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - q.1) + (p1.1 : ℝ) * (x 1 - q.2)))) :=
          (hjac_c.comp continuous_vec2).mul (by continuity)
        exact continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun u₀ u₁ => jac φ ![u₀, u₁] i j *
              Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + (p1.1 : ℝ) * (x 1 - u₁))))
            h1 0 1)
      have hc_neg : Continuous (fun u₀ : ℝ => (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) *
          ∫ u₁ in (0 : ℝ)..1, jac φ ![u₀, u₁] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + ((-p1.1 : ℤ) : ℝ) * (x 1 - u₁)))) := by
        have h1 : Continuous (fun q : ℝ × ℝ => jac φ ![q.1, q.2] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - q.1) + ((-p1.1 : ℤ) : ℝ) * (x 1 - q.2)))) :=
          (hjac_c.comp continuous_vec2).mul (by continuity)
        exact continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun u₀ u₁ => jac φ ![u₀, u₁] i j *
              Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + ((-p1.1 : ℤ) : ℝ) * (x 1 - u₁))))
            h1 0 1)
      rw [← intervalIntegral.integral_add (hc_pos.intervalIntegrable 0 1)
        (hc_neg.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun u₀ _ => ?_
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have h1 : Continuous (fun u₁ : ℝ => (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) *
          (jac φ ![u₀, u₁] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + (p1.1 : ℝ) * (x 1 - u₁))))) :=
        continuous_const.mul ((hjac_c.comp (continuous_vec2.comp
          (continuous_const.prodMk continuous_id))).mul (by continuity))
      have h2 : Continuous (fun u₁ : ℝ => (p0.2 * p1.2 / (2 * cosKernelNorm N ^ 2)) *
          (jac φ ![u₀, u₁] i j *
            Real.cos (2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + ((-p1.1 : ℤ) : ℝ) * (x 1 - u₁))))) :=
        continuous_const.mul ((hjac_c.comp (continuous_vec2.comp
          (continuous_const.prodMk continuous_id))).mul (by continuity))
      rw [← intervalIntegral.integral_add (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun u₁ _ => ?_
      have ha1 : 2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + (p1.1 : ℝ) * (x 1 - u₁)) =
          (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀)) + (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁)) := by
        ring
      have ha2 : 2 * Real.pi * ((p0.1 : ℝ) * (x 0 - u₀) + ((-p1.1 : ℤ) : ℝ) * (x 1 - u₁)) =
          (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀)) - (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁)) := by
        push_cast; ring
      rw [ha1, ha2, Real.cos_add, Real.cos_sub]
      ring
    simp_rw [hpair]
    rw [intervalIntegral_list_sum (cosPowModes N)]
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u₀ _ => ?_
      rw [intervalIntegral_list_sum (cosPowModes N)]
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u₁ _ => ?_
        rw [← evalCos1D_cosPowModes N (x 1 - u₁)]
        dsimp only [evalCos1D]
        have hmul : ∀ (xs : List (ℤ × ℝ)) (A_c : ℝ),
            (xs.map (fun p1 => A_c * (p1.2 * Real.cos (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁))))).sum =
              A_c * (xs.map (fun p1 => p1.2 * Real.cos (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁)))).sum := by
          intro xs A_c
          induction xs with
          | nil => simp
          | cons q rs ihr => simp [ihr]; ring
        have := hmul (cosPowModes N)
          ((1 / cosKernelNorm N ^ 2) * jac φ ![u₀, u₁] i j *
            (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))))
        linarith
      · intro p1 _
        exact ((continuous_const.mul (hjac_c.comp (continuous_vec2.comp
          (continuous_const.prodMk continuous_id)))).mul continuous_const).mul (by continuity)
    · intro p1 _
      have h1 : Continuous (fun q : ℝ × ℝ => (1 / cosKernelNorm N ^ 2) * jac φ ![q.1, q.2] i j *
          (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - q.1))) *
          (p1.2 * Real.cos (2 * Real.pi * (p1.1 : ℝ) * (x 1 - q.2)))) :=
        ((continuous_const.mul (hjac_c.comp continuous_vec2)).mul (by continuity)).mul
          (by continuity)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u₀ u₁ => (1 / cosKernelNorm N ^ 2) * jac φ ![u₀, u₁] i j *
          (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))) *
          (p1.2 * Real.cos (2 * Real.pi * (p1.1 : ℝ) * (x 1 - u₁)))) h1 0 1
  simp_rw [hinner1]
  have hpull : ∀ (xs : List (ℤ × ℝ)) (f : ℤ × ℝ → ℝ),
      (xs.map (fun p => (1 / cosKernelNorm N ^ 2) * f p)).sum =
        (1 / cosKernelNorm N ^ 2) * (xs.map f).sum := by
    intro xs f
    induction xs with
    | nil => simp
    | cons q rs ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
  rw [hpull, intervalIntegral_list_sum (cosPowModes N)]
  · congr 1
    refine intervalIntegral.integral_congr fun u₀ _ => ?_
    rw [intervalIntegral_list_sum (cosPowModes N)]
    · refine intervalIntegral.integral_congr fun u₁ _ => ?_
      rw [← evalCos1D_cosPowModes N (x 0 - u₀)]
      dsimp only [evalCos1D]
      have hmul0 : ∀ xs : List (ℤ × ℝ),
          (xs.map (fun p0 => jac φ ![u₀, u₁] i j *
            (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))) *
            cosKernel N (x 1 - u₁))).sum =
          jac φ ![u₀, u₁] i j *
            (xs.map (fun p0 => p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀)))).sum *
            cosKernel N (x 1 - u₁) := by
        intro xs
        induction xs with
        | nil => simp
        | cons q rs ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      exact hmul0 (cosPowModes N)
    · intro p0 _
      exact ((hjac_c.comp (continuous_vec2.comp
        (continuous_const.prodMk continuous_id))).mul continuous_const).mul
        ((continuous_cosKernel N).comp (continuous_const.sub continuous_id))
  · intro p0 _
    have h1 : Continuous (fun q : ℝ × ℝ => jac φ ![q.1, q.2] i j *
        (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - q.1))) *
        cosKernel N (x 1 - q.2)) :=
      ((hjac_c.comp continuous_vec2).mul (by continuity)).mul
        ((continuous_cosKernel N).comp (continuous_const.sub continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u₀ u₁ => jac φ ![u₀, u₁] i j *
        (p0.2 * Real.cos (2 * Real.pi * (p0.1 : ℝ) * (x 0 - u₀))) *
        cosKernel N (x 1 - u₁)) h1 0 1

private lemma exists_margin_tsupport_unitSquare {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsupp : tsupport φ ⊆ unitSquare) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧
      ∀ y : Fin 2 → ℝ, (y 0 < η ∨ 1 - η < y 0 ∨ y 1 < η ∨ 1 - η < y 1) → jac φ y = 0 := by
  have hK : IsCompact (tsupport φ) :=
    isCompact_closedUnitSquare.of_isClosed_subset (isClosed_tsupport φ)
      (hsupp.trans unitSquare_subset_closedUnitSquare)
  have hzero_outside : ∀ y ∉ tsupport φ, jac φ y = 0 := by
    intro y hy
    ext i j
    unfold jac
    rw [fderiv_of_notMem_tsupport ℝ hy]
    simp
  by_cases hne : (tsupport φ).Nonempty
  · let d : (Fin 2 → ℝ) → ℝ := fun y =>
      min (min (y 0) (1 - y 0)) (min (y 1) (1 - y 1))
    have hd_c : Continuous d :=
      ((continuous_apply 0).min (continuous_const.sub (continuous_apply 0))).min
        ((continuous_apply 1).min (continuous_const.sub (continuous_apply 1)))
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK.exists_isMinOn hne hd_c.continuousOn
    have hy₀_sq := hsupp hy₀_mem
    have hy00 := hy₀_sq 0 (mem_univ 0)
    have hy01 := hy₀_sq 1 (mem_univ 1)
    have hd_pos : 0 < d y₀ := by
      dsimp only [d]
      refine lt_min (lt_min hy00.1 (by linarith [hy00.2]))
        (lt_min hy01.1 (by linarith [hy01.2]))
    set η := min (d y₀ / 2) (1 / 8)
    refine ⟨η, lt_min (half_pos hd_pos) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun y hy => ?_⟩
    refine hzero_outside y fun hmem => ?_
    have hle : d y₀ ≤ d y := hy₀_min hmem
    have hη_lt : η < d y := lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self hd_pos) hle)
    dsimp only [d] at hη_lt
    rcases hy with h | h | h | h
    · linarith [lt_of_lt_of_le hη_lt ((min_le_left _ _).trans (min_le_left _ _))]
    · linarith [lt_of_lt_of_le hη_lt ((min_le_left _ _).trans (min_le_right _ _))]
    · linarith [lt_of_lt_of_le hη_lt ((min_le_right _ _).trans (min_le_left _ _))]
    · linarith [lt_of_lt_of_le hη_lt ((min_le_right _ _).trans (min_le_right _ _))]
  · refine ⟨1 / 8, by norm_num, by norm_num, fun y _ => hzero_outside y ?_⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma conv_cosKernel_approx_bound
    {g : (Fin 2 → ℝ) → ℝ} (hg_c : Continuous g)
    {ε Mg q : ℝ} (hMg_pos : 0 < Mg)
    (N : ℕ) (x : Fin 2 → ℝ)
    (hN : q ^ N / cosKernelNorm N < ε / (8 * Mg))
    (hpt_bound : ∀ u₀ ∈ Set.Icc (0 : ℝ) 1, ∀ u₁ ∈ Set.Icc (0 : ℝ) 1,
      |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) ≤
        (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
        2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
        2 * Mg * cosKernel N (x 0 - u₀) * q ^ N) :
    |(1 / cosKernelNorm N ^ 2) *
      (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        g ![u₀, u₁] * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) - g x| ≤ ε := by
  have hZ_pos := cosKernelNorm_pos N
  have hZ_ne : cosKernelNorm N ≠ 0 := ne_of_gt hZ_pos
  have hgx_id : g x = (1 / cosKernelNorm N ^ 2) *
      ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        g x * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
    have h1 : ∀ u₀ : ℝ,
        (∫ u₁ in (0 : ℝ)..1, g x * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) =
          (g x * cosKernel N (x 0 - u₀)) * cosKernelNorm N := by
      intro u₀
      rw [intervalIntegral.integral_const_mul, integral_cosKernel_shift]
    simp_rw [h1]
    have h2 : (∫ u₀ in (0 : ℝ)..1, g x * cosKernel N (x 0 - u₀) * cosKernelNorm N) =
        (g x * cosKernelNorm N) * ∫ u₀ in (0 : ℝ)..1, cosKernel N (x 0 - u₀) := by
      have hrw : (fun u₀ => g x * cosKernel N (x 0 - u₀) * cosKernelNorm N) =
          fun u₀ => (g x * cosKernelNorm N) * cosKernel N (x 0 - u₀) := by
        ext u₀; ring
      rw [hrw, intervalIntegral.integral_const_mul]
    rw [h2, integral_cosKernel_shift]
    field_simp
  have k1 : Continuous (fun p : ℝ × ℝ => cosKernel N (x 0 - p.1)) :=
    (continuous_cosKernel N).comp (continuous_const.sub continuous_fst)
  have k2 : Continuous (fun p : ℝ × ℝ => cosKernel N (x 1 - p.2)) :=
    (continuous_cosKernel N).comp (continuous_const.sub continuous_snd)
  have k2_u1 : Continuous (fun u₁ : ℝ => cosKernel N (x 1 - u₁)) :=
    (continuous_cosKernel N).comp (continuous_const.sub continuous_id)
  have hsub_eq : (1 / cosKernelNorm N ^ 2) *
      (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        g ![u₀, u₁] * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) - g x =
      (1 / cosKernelNorm N ^ 2) *
        ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
          (g ![u₀, u₁] - g x) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
    conv_lhs => rw [hgx_id]
    rw [← mul_sub]
    congr 1
    have hcA : Continuous (fun p : ℝ × ℝ =>
        g ![p.1, p.2] * cosKernel N (x 0 - p.1) * cosKernel N (x 1 - p.2)) :=
      ((hg_c.comp continuous_vec2).mul k1).mul k2
    have hcB : Continuous (fun p : ℝ × ℝ =>
        g x * cosKernel N (x 0 - p.1) * cosKernel N (x 1 - p.2)) :=
      (continuous_const.mul k1).mul k2
    have hoA := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume)
      (f := fun u₀ u₁ => g ![u₀, u₁] * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) hcA 0 1
    have hoB := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume)
      (f := fun u₀ u₁ => g x * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) hcB 0 1
    rw [← intervalIntegral.integral_sub (hoA.intervalIntegrable 0 1)
      (hoB.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u₀ _ => ?_
    have g_u1 : Continuous (fun u₁ : ℝ => g ![u₀, u₁]) :=
      hg_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))
    have hiA : Continuous (fun u₁ => g ![u₀, u₁] * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) :=
      (g_u1.mul continuous_const).mul k2_u1
    have hiB : Continuous (fun u₁ => g x * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) :=
      continuous_const.mul k2_u1
    rw [← intervalIntegral.integral_sub (hiA.intervalIntegrable 0 1)
      (hiB.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u₁ _ => by ring
  rw [hsub_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / cosKernelNorm N ^ 2)]
  have hcDiff : Continuous (fun p : ℝ × ℝ =>
      (g ![p.1, p.2] - g x) * cosKernel N (x 0 - p.1) * cosKernel N (x 1 - p.2)) :=
    (((hg_c.comp continuous_vec2).sub continuous_const).mul k1).mul k2
  have hcAbs : Continuous (fun p : ℝ × ℝ =>
      |g ![p.1, p.2] - g x| * cosKernel N (x 0 - p.1) * cosKernel N (x 1 - p.2)) :=
    (((hg_c.comp continuous_vec2).sub continuous_const).abs.mul k1).mul k2
  have hcRHS : Continuous (fun p : ℝ × ℝ =>
      (ε / 2) * cosKernel N (x 0 - p.1) * cosKernel N (x 1 - p.2) +
      2 * Mg * q ^ N * cosKernel N (x 1 - p.2) +
      2 * Mg * cosKernel N (x 0 - p.1) * q ^ N) :=
    (((continuous_const.mul k1).mul k2).add (continuous_const.mul k2)).add
      ((continuous_const.mul k1).mul continuous_const)
  have hoDiff := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume)
    (f := fun u₀ u₁ => (g ![u₀, u₁] - g x) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁))
    hcDiff 0 1
  have hoAbs := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume)
    (f := fun u₀ u₁ => |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁))
    hcAbs 0 1
  have hoRHS := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume)
    (f := fun u₀ u₁ =>
      (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
      2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
      2 * Mg * cosKernel N (x 0 - u₀) * q ^ N) hcRHS 0 1
  have habs_int :
      |∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        (g ![u₀, u₁] - g x) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)| ≤
      ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
    calc |∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
            (g ![u₀, u₁] - g x) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)|
        ≤ ∫ u₀ in (0 : ℝ)..1,
            |∫ u₁ in (0 : ℝ)..1,
              (g ![u₀, u₁] - g x) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
            |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hoDiff.abs.intervalIntegrable 0 1) (hoAbs.intervalIntegrable 0 1) fun u₀ _ => ?_
          refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
          refine le_of_eq (intervalIntegral.integral_congr fun u₁ _ => ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (cosKernel_nonneg N _),
            abs_of_nonneg (cosKernel_nonneg N _)]
  have hmono_int :
      (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) ≤
      ∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        ((ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
         2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
         2 * Mg * cosKernel N (x 0 - u₀) * q ^ N) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hoAbs.intervalIntegrable 0 1) (hoRHS.intervalIntegrable 0 1) fun u₀ hu₀ => ?_
    have g_u1 : Continuous (fun u₁ : ℝ => g ![u₀, u₁]) :=
      hg_c.comp (continuous_vec2.comp (continuous_const.prodMk continuous_id))
    have hiAbs : Continuous (fun u₁ : ℝ =>
        |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) :=
      (((g_u1.sub continuous_const).abs).mul continuous_const).mul k2_u1
    have hiRHS : Continuous (fun u₁ : ℝ =>
        (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
        2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
        2 * Mg * cosKernel N (x 0 - u₀) * q ^ N) :=
      ((continuous_const.mul k2_u1).add (continuous_const.mul k2_u1)).add continuous_const
    exact intervalIntegral.integral_mono_on zero_le_one
      (hiAbs.intervalIntegrable 0 1) (hiRHS.intervalIntegrable 0 1)
      fun u₁ hu₁ => hpt_bound u₀ hu₀ u₁ hu₁
  have hrhs_eval :
      (∫ u₀ in (0 : ℝ)..1, ∫ u₁ in (0 : ℝ)..1,
        ((ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
         2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
         2 * Mg * cosKernel N (x 0 - u₀) * q ^ N)) =
      (ε / 2) * cosKernelNorm N ^ 2 + 4 * Mg * q ^ N * cosKernelNorm N := by
    have hinner_u1 : ∀ u₀ : ℝ,
        (∫ u₁ in (0 : ℝ)..1,
          ((ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
           2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
           2 * Mg * cosKernel N (x 0 - u₀) * q ^ N)) =
        ((ε / 2) * cosKernelNorm N + 2 * Mg * q ^ N) * cosKernel N (x 0 - u₀) +
          2 * Mg * q ^ N * cosKernelNorm N := by
      intro u₀
      have t1 : Continuous (fun u₁ : ℝ =>
          (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁)) :=
        continuous_const.mul k2_u1
      have t2 : Continuous (fun u₁ : ℝ => 2 * Mg * q ^ N * cosKernel N (x 1 - u₁)) :=
        continuous_const.mul k2_u1
      have t12 : Continuous (fun u₁ : ℝ =>
          (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) +
            2 * Mg * q ^ N * cosKernel N (x 1 - u₁)) :=
        t1.add t2
      rw [intervalIntegral.integral_add (t12.intervalIntegrable 0 1)
          intervalIntegrable_const,
        intervalIntegral.integral_add (t1.intervalIntegrable 0 1) (t2.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cosKernel_shift, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      ring
    simp_rw [hinner_u1]
    have k1_c : Continuous (fun u₀ : ℝ =>
        ((ε / 2) * cosKernelNorm N + 2 * Mg * q ^ N) * cosKernel N (x 0 - u₀)) :=
      continuous_const.mul ((continuous_cosKernel N).comp (continuous_const.sub continuous_id))
    rw [intervalIntegral.integral_add (k1_c.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_cosKernel_shift,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  have htot := habs_int.trans (hmono_int.trans (le_of_eq hrhs_eval))
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / cosKernelNorm N ^ 2)
  have hsimp : (1 / cosKernelNorm N ^ 2) *
      ((ε / 2) * cosKernelNorm N ^ 2 + 4 * Mg * q ^ N * cosKernelNorm N) =
      ε / 2 + 4 * Mg * (q ^ N / cosKernelNorm N) := by
    field_simp
  rw [hsimp] at hmul
  have htail_lt : 4 * Mg * (q ^ N / cosKernelNorm N) < ε / 2 := by
    have h1 := mul_lt_mul_of_pos_left hN (by positivity : 0 < 4 * Mg)
    have h2 : 4 * Mg * (ε / (8 * Mg)) = ε / 2 := by
      have : Mg ≠ 0 := ne_of_gt hMg_pos
      field_simp; ring
    rwa [h2] at h1
  linarith

private lemma tendsto_unif_jacTrigPoly_convTrigModes {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ unitSquare) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedUnitSquare, ∀ i j : Fin 2,
      |jacTrigPoly 0 (convTrigModes φ N) x i j - jac φ x i j| ≤ ε := by
  obtain ⟨η, hη_pos, hη_lt4, hjac_zero⟩ := exists_margin_tsupport_unitSquare hsupp
  intro ε hε
  have hunif_ij : ∀ i j : Fin 2, ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedUnitSquare,
      |jacTrigPoly 0 (convTrigModes φ N) x i j - jac φ x i j| ≤ ε := by
    intro i j
    let g : (Fin 2 → ℝ) → ℝ := fun y => jac φ y i j
    have hg_c : Continuous g := continuous_jac_entry hφ i j
    have hg_zero : ∀ y : Fin 2 → ℝ,
        (y 0 < η ∨ 1 - η < y 0 ∨ y 1 < η ∨ 1 - η < y 1) → g y = 0 := by
      intro y hy; simp [g, hjac_zero y hy]
    obtain ⟨M, hM⟩ := isCompact_closedUnitSquare.exists_bound_of_continuousOn hg_c.continuousOn
    set Mg : ℝ := max M 1
    have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hg_bound : ∀ y ∈ closedUnitSquare, |g y| ≤ Mg := fun y hy => by
      have h1 := hM y hy
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    have huc := Metric.uniformContinuousOn_iff.mp
      (isCompact_closedUnitSquare.uniformContinuousOn_of_continuous hg_c.continuousOn)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (ε / 2) (half_pos hε)
    set δ := min (δ₀ / 2) (η / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hη_pos)
    have hδ_lt4 : δ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨q, hq0, hq1, hq_ker⟩ := cosKernel_le_on_away hδ_pos hδ_lt4
    have htend := (Metric.tendsto_nhds.mp (tendsto_pow_div_cosKernelNorm hq0 hq1))
      (ε / (8 * Mg)) (div_pos hε (by positivity))
    filter_upwards [htend] with N hN x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (pow_nonneg hq0 N) (cosKernelNorm_pos N).le)] at hN
    rw [jacTrigPoly_convTrigModes_eq hφ hsupp N x i j]
    refine conv_cosKernel_approx_bound hg_c hMg_pos N x hN ?_
    intro u₀ hu₀ u₁ hu₁
    have hu_mem : ![u₀, u₁] ∈ closedUnitSquare := vec2_mem_closedUnitSquare hu₀ hu₁
    have hk0_nn := cosKernel_nonneg N (x 0 - u₀)
    have hk1_nn := cosKernel_nonneg N (x 1 - u₁)
    have hx0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx 0 (mem_univ 0)
    have hx1 : x 1 ∈ Set.Icc (0 : ℝ) 1 := hx 1 (mem_univ 1)
    by_cases hfar0 : 1 - η < |x 0 - u₀|
    · have hgx0 : g x = 0 := by
        refine hg_zero x ?_
        by_contra hc
        push Not at hc
        rcases hc with ⟨h1, h2, _, _⟩
        have : |x 0 - u₀| ≤ 1 - η := abs_le.mpr ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩
        linarith
      have hgu0 : g ![u₀, u₁] = 0 := by
        refine hg_zero ![u₀, u₁] ?_
        by_contra hc
        push Not at hc
        rcases hc with ⟨h1, h2, _, _⟩
        simp only [Matrix.cons_val_zero] at h1 h2
        have : |x 0 - u₀| ≤ 1 - η := abs_le.mpr ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
        linarith
      rw [hgx0, hgu0, sub_self, abs_zero, zero_mul, zero_mul]
      positivity
    · by_cases hfar1 : 1 - η < |x 1 - u₁|
      · have hgx0 : g x = 0 := by
          refine hg_zero x ?_
          by_contra hc
          push Not at hc
          rcases hc with ⟨_, _, h3, h4⟩
          have : |x 1 - u₁| ≤ 1 - η := abs_le.mpr ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩
          linarith
        have hgu0 : g ![u₀, u₁] = 0 := by
          refine hg_zero ![u₀, u₁] ?_
          by_contra hc
          push Not at hc
          rcases hc with ⟨_, _, h3, h4⟩
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h3 h4
          have : |x 1 - u₁| ≤ 1 - η := abs_le.mpr ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
          linarith
        rw [hgx0, hgu0, sub_self, abs_zero, zero_mul, zero_mul]
        positivity
      · push Not at hfar0 hfar1
        have h1mδ : 1 - η ≤ 1 - δ := by
          have : δ ≤ η := (min_le_right _ _).trans (by linarith)
          linarith
        by_cases hd0 : δ ≤ |x 0 - u₀|
        · have hk0_q : cosKernel N (x 0 - u₀) ≤ q ^ N :=
            hq_ker N hd0 (hfar0.trans h1mδ)
          have hdiff_2M : |g ![u₀, u₁] - g x| ≤ 2 * Mg :=
            (abs_sub _ _).trans (by linarith [hg_bound ![u₀, u₁] hu_mem, hg_bound x hx])
          have h1 : |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) ≤
              2 * Mg * q ^ N * cosKernel N (x 1 - u₁) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hdiff_2M hk0_q hk0_nn (by positivity)) hk1_nn
          have hnn_a : 0 ≤ (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
            positivity
          have hnn_b : 0 ≤ 2 * Mg * cosKernel N (x 0 - u₀) * q ^ N := by positivity
          linarith
        · by_cases hd1 : δ ≤ |x 1 - u₁|
          · have hk1_q : cosKernel N (x 1 - u₁) ≤ q ^ N :=
              hq_ker N hd1 (hfar1.trans h1mδ)
            have hdiff_2M : |g ![u₀, u₁] - g x| ≤ 2 * Mg :=
              (abs_sub _ _).trans (by linarith [hg_bound ![u₀, u₁] hu_mem, hg_bound x hx])
            have h1 : |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) ≤
                2 * Mg * cosKernel N (x 0 - u₀) * q ^ N :=
              mul_le_mul (mul_le_mul_of_nonneg_right hdiff_2M hk0_nn) hk1_q hk1_nn
                (by positivity)
            have hnn_a : 0 ≤ (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) := by
              positivity
            have hnn_b : 0 ≤ 2 * Mg * q ^ N * cosKernel N (x 1 - u₁) := by positivity
            linarith
          · push Not at hd0 hd1
            have hdist : dist (![u₀, u₁] : Fin 2 → ℝ) x < δ₀ := by
              have hle : dist (![u₀, u₁] : Fin 2 → ℝ) x ≤ δ := by
                rw [dist_pi_le_iff hδ_pos.le]
                intro k
                fin_cases k
                · simpa [Real.dist_eq, abs_sub_comm] using hd0.le
                · simpa [Real.dist_eq, abs_sub_comm] using hd1.le
              exact lt_of_le_of_lt hle
                (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
            have hclose := hδ₀ ![u₀, u₁] hu_mem x hx hdist
            rw [Real.dist_eq] at hclose
            have h1 : |g ![u₀, u₁] - g x| * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) ≤
                (ε / 2) * cosKernel N (x 0 - u₀) * cosKernel N (x 1 - u₁) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hclose.le hk0_nn) hk1_nn
            have hextra_nn : 0 ≤ 2 * Mg * q ^ N * cosKernel N (x 1 - u₁) +
                2 * Mg * cosKernel N (x 0 - u₀) * q ^ N := by positivity
            linarith
  filter_upwards [hunif_ij 0 0, hunif_ij 0 1, hunif_ij 1 0, hunif_ij 1 1] with
    N h00 h01 h10 h11 x hx i j
  fin_cases i <;> fin_cases j
  · exact h00 x hx
  · exact h01 x hx
  · exact h10 x hx
  · exact h11 x hx

/-- General periodic heat-flow and null-Lagrangian calibration bridge to Morrey quasiconvexity on
`ℝ^{2×2}`: any continuous integrand `f : Mat2 → ℝ` with continuous first and second directional
derivatives `df, hfq` whose heat-flow dissipation `hfq X D₁ + hfq X D₂` is nonnegative on curl-free
1-jets modulo a linear combination of the 11 cubic-linear Jacobian null Lagrangians `anisoNullPair`
is Morrey quasiconvex on `ℝ^{2×2}`. -/
theorem quasiconvex_of_anisoNullPair_heatFlow
    {f : Mat2 → ℝ} {df hfq : Mat2 → Mat2 → ℝ} (coeff : Fin 11 → ℝ)
    (hf_cont : Continuous f)
    (hdf_cont : Continuous (fun p : Mat2 × Mat2 => df p.1 p.2))
    (hdf_add : ∀ X V₁ V₂ : Mat2, df X (V₁ + V₂) = df X V₁ + df X V₂)
    (hdf_chain : ∀ {Y : ℝ → Mat2} {V : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (V i j) s₀) →
        HasDerivAt (fun s => f (Y s)) (df (Y s₀) V) s₀)
    (hhfq_cont : Continuous (fun p : Mat2 × Mat2 => hfq p.1 p.2))
    (hdf_self : ∀ {Y W : ℝ → Mat2} {W' : Mat2} {s₀ : ℝ},
      (∀ i j : Fin 2, HasDerivAt (fun s => Y s i j) (W s₀ i j) s₀) →
      (∀ i j : Fin 2, HasDerivAt (fun s => W s i j) (W' i j) s₀) →
        HasDerivAt (fun s => df (Y s) (W s)) (hfq (Y s₀) (W s₀) + df (Y s₀) W') s₀)
    (hcal : ∀ X D₁ D₂ : Mat2, IsCurlFreeJet D₁ D₂ →
      0 ≤ hfq X D₁ + hfq X D₂ + ∑ r : Fin 11, coeff r * evalNullPair (anisoNullPair r) X D₁ D₂) :
    Quasiconvex f := by
  intro A φ hφ hsupp
  have htend : Tendsto (fun N : ℕ => genTrigEnergy f A (convTrigModes φ N) 0) atTop
      (𝓝 (∫ x in unitSquare, f (A + jac φ x))) :=
    tendsto_unitSquare_of_unif hf_cont A
      (continuous_mat_of_entries fun i j => continuous_jac_entry hφ i j)
      (fun N => continuous_mat_of_entries fun i j =>
        (continuous_trigPoly_entries 0 (convTrigModes φ N) i j).1)
      (tendsto_unif_jacTrigPoly_convTrigModes hφ hsupp)
  exact ge_of_tendsto htend (Eventually.of_forall fun N =>
    le_genTrigEnergy_zero coeff hf_cont hdf_cont hdf_add hdf_chain hhfq_cont hdf_self hcal
      A (convTrigModes φ N))

private lemma threshold_imp_quasiconvex_nonneg
    {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 ≤ 0) :
    Quasiconvex (anisoDM α γ) := by
  refine quasiconvex_of_anisoNullPair_heatFlow (pairCoeff α γ)
    (continuous_anisoDM α γ)
    (continuous_anisoDMDeriv α γ)
    (fun X V₁ V₂ => by
      simp only [anisoDMDeriv, anisoQuadBilin, detBilin, divTrace, curlSkew, shearDiag, shearOff,
        Matrix.add_apply]
      ring)
    (fun hY => hasDerivAt_anisoDM α γ hY)
    (continuous_anisoDMHessQuad α γ)
    (fun hY hW => hasDerivAt_anisoDMDeriv_self α γ hY hW)
    (fun X D₁ D₂ hcf => ?_)
  rw [← sum_nullGen_eq_sum_nullPair α γ X D₁ D₂]
  exact pointwise_calibrated_dissipation_nonneg hα0 hα1 hbd X D₁ D₂ hcf

/-! ### 5. Sign-flip reduction from `0 ≤ α ≤ 1` to all `|α| ≤ 1` -/

private def rotMap90 (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then -φ x 1 else φ x 0

private lemma contDiff_rotMap90 {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (rotMap90 φ) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = 0
  · subst hi
    change ContDiff ℝ 1 (fun x => -((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) (φ x)))
    exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).contDiff.comp hφ).neg
  · have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    change ContDiff ℝ 1 ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) ∘ φ)
    exact (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).contDiff.comp hφ

private lemma tsupport_rotMap90_subset {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hsupp : tsupport φ ⊆ unitSquare) :
    tsupport (rotMap90 φ) ⊆ unitSquare := by
  refine (closure_mono ?_).trans hsupp
  intro x hx hφx
  apply hx
  ext i
  by_cases hi : i = 0 <;> simp [rotMap90, hi, hφx]

private lemma jac_rotMap90_eq {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hφ : ContDiff ℝ 1 φ)
    (x : Fin 2 → ℝ) :
    jac (rotMap90 φ) x = rot90 * jac φ x := by
  have hrot := contDiff_rotMap90 hφ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · have h1 := hasDerivAt_φ_coord0 hrot (x 0) (x 1) 0
    have h2 := (hasDerivAt_φ_coord0 hφ (x 0) (x 1) 1).neg
    have hvec : (![x 0, x 1] : Fin 2 → ℝ) = x := by ext k; fin_cases k <;> rfl
    rw [hvec] at h1 h2
    simp only [rotMap90, ↓reduceIte] at h1
    rw [h1.unique h2]
    simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 := hasDerivAt_φ_coord1 hrot (x 0) (x 1) 0
    have h2 := (hasDerivAt_φ_coord1 hφ (x 0) (x 1) 1).neg
    have hvec : (![x 0, x 1] : Fin 2 → ℝ) = x := by ext k; fin_cases k <;> rfl
    rw [hvec] at h1 h2
    simp only [rotMap90, ↓reduceIte] at h1
    rw [h1.unique h2]
    simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 := hasDerivAt_φ_coord0 hrot (x 0) (x 1) 1
    have h2 := hasDerivAt_φ_coord0 hφ (x 0) (x 1) 0
    have hvec : (![x 0, x 1] : Fin 2 → ℝ) = x := by ext k; fin_cases k <;> rfl
    rw [hvec] at h1 h2
    simp only [rotMap90, h10, ↓reduceIte] at h1
    rw [h1.unique h2]
    simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 := hasDerivAt_φ_coord1 hrot (x 0) (x 1) 1
    have h2 := hasDerivAt_φ_coord1 hφ (x 0) (x 1) 0
    have hvec : (![x 0, x 1] : Fin 2 → ℝ) = x := by ext k; fin_cases k <;> rfl
    rw [hvec] at h1 h2
    simp only [rotMap90, h10, ↓reduceIte] at h1
    rw [h1.unique h2]
    simp [rot90, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Sufficient Condition (`threshold → Quasiconvex`)**:
For all `|α| ≤ 1` and `γ ∈ ℝ` satisfying `3 γ² + 2 |α| γ + 4 |α| - 4 ≤ 0`, the
divergence/curl-anisotropic Dacorogna–Marcellini quartic energy `anisoDM α γ` is Morrey
quasiconvex on `ℝ^{2×2}`. -/
theorem threshold_imp_quasiconvex_anisoDM
    {α γ : ℝ} (hα : |α| ≤ 1) (hbd : 3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0) :
    Quasiconvex (anisoDM α γ) := by
  by_cases hα0 : 0 ≤ α
  · rw [abs_of_nonneg hα0] at hα hbd
    exact threshold_imp_quasiconvex_nonneg hα0 hα hbd
  · have hα_neg : α < 0 := lt_of_not_ge hα0
    set β := -α
    have hβ0 : 0 ≤ β := by linarith
    have hα_abs : |α| = β := abs_of_neg hα_neg
    rw [hα_abs] at hα hbd
    have hqc_β := threshold_imp_quasiconvex_nonneg hβ0 hα hbd
    intro A φ hφ hsupp
    have hα_eq : α = -β := by dsimp only [β]; ring
    rw [hα_eq, anisoDM_neg_alpha β γ A]
    have hstep := hqc_β (rot90 * A) (rotMap90 φ) (contDiff_rotMap90 hφ)
      (tsupport_rotMap90_subset hsupp)
    refine hstep.trans (le_of_eq ?_)
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [jac_rotMap90_eq hφ x, ← Matrix.mul_add, ← anisoDM_neg_alpha β γ (A + jac φ x)]

end TruthMines.Results.MorreyAnisotropicDM
