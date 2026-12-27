/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.UnadaptedTwistDrift5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.CollingCalibration5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- Directional derivative formula in the actual compact-parameter
integration underlying the smoothness theorem already used by Colling. -/
theorem fderiv_intervalIntegral_eval {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {U : Set H} (hOpen : IsOpen U) {a b ε_s : ℝ} (hab : a≤b) (hε_s : 0<ε_s)
    {F : H×ℝ→ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U×ˢ Ioo (a-ε_s) (b+ε_s)))
    {x₀ : H} (hx₀ : x₀∈U) (v : H) :
    fderiv ℝ (fun x => ∫ s in a..b,F (x,s)) x₀ v =
      ∫ s in a..b, fderiv ℝ F (x₀,s) (v,0) := by
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  have hOpenP : IsOpen (U ×ˢ Ioo (a - ε_s) (b + ε_s)) := hOpen.prod isOpen_Ioo
  have hIcc_sub : Icc a b ⊆ Ioo (a - ε_s) (b + ε_s) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rcases Metric.isOpen_iff.mp hOpen x₀ hx₀ with ⟨r_U, hr_U, hball_U⟩
  let δ : ℝ := r_U / 2
  have hδ_pos : 0 < δ := half_pos hr_U
  let B : Set H := Metric.closedBall x₀ δ
  have hB_sub : B ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr_U)).trans hball_U
  have hB_nhds : B ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ hδ_pos
  have hB_comp : IsCompact B := isCompact_closedBall x₀ δ
  let F' : H → ℝ → H →L[ℝ] ℝ :=
    fun x s => (fderiv ℝ F (x, s)).comp (ContinuousLinearMap.inl ℝ H ℝ)
  let inlComp : ((H × ℝ) →L[ℝ] ℝ) →L[ℝ] (H →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ H (H × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ H ℝ)
  have hF'_cont : ContinuousOn (fun p : H × ℝ => F' p.1 p.2) (U ×ˢ Ioo (a - ε_s) (b + ε_s)) := by
    have hc0 := inlComp.continuous.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen hOpenP (by simp))
    exact hc0.congr fun p _ => rfl
  obtain ⟨M, hM⟩ := (hB_comp.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'_cont.mono (Set.prod_mono hB_sub hIcc_sub))
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun s => F (x, s)) (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [hOpen.mem_nhds hx₀] with x hx
    rw [Set.uIoc_of_le hab]
    have hc : ContinuousOn (fun s => F (x, s)) (Icc a b) :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨hx, hIcc_sub hs⟩
    exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF_int : IntervalIntegrable (fun s => F (x₀, s)) volume a b := by
    have hc : ContinuousOn (fun s => F (x₀, s)) (Icc a b) :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨hx₀, hIcc_sub hs⟩
    exact hc.intervalIntegrable_of_Icc hab
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc_of_le hab]
    have hc : ContinuousOn (F' x₀) (Icc a b) :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨hx₀, hIcc_sub hs⟩
    exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  have h_bound : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → ∀ x ∈ B, ‖F' x s‖ ≤ M := by
    filter_upwards with s hs x hx
    rw [Set.uIoc_of_le hab] at hs
    exact hM (x, s) ⟨hx, ⟨hs.1.le, hs.2⟩⟩
  have h_diff : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → ∀ x ∈ B,
      HasFDerivAt (fun y => F (y, s)) (F' x s) x := by
    filter_upwards with s hs x hx
    rw [Set.uIoc_of_le hab] at hs
    have hp : (x, s) ∈ U ×ˢ Ioo (a - ε_s) (b + ε_s) := ⟨hB_sub hx, hIcc_sub ⟨hs.1.le, hs.2⟩⟩
    have hd : DifferentiableAt ℝ F (x, s) :=
      (hF.contDiffAt (hOpenP.mem_nhds hp)).differentiableAt (by simp)
    exact hd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x))
  have hfd := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) hB_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  have hF'_int : IntervalIntegrable (F' x₀) volume a b := by
    have hc : ContinuousOn (F' x₀) (Icc a b) :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨hx₀,hIcc_sub hs⟩
    exact hc.intervalIntegrable_of_Icc hab
  rw [hfd.fderiv,ContinuousLinearMap.intervalIntegral_apply hF'_int]
  rfl

/-- A true normalized Haar box integral for two angular coordinates. -/
def boxAverage (f : ℝ→ℝ→ℝ) : ℝ :=
  ((2*Real.pi)^2)⁻¹ * (∫ a in (0:ℝ)..(2*Real.pi), ∫ b in (0:ℝ)..(2*Real.pi), f a b)

theorem boxAverage_const (c : ℝ) : boxAverage (fun _ _ => c)=c := by
  unfold boxAverage
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem contDiffOn_boxAverage {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {U : Set H} (hU : IsOpen U) {F : (H×ℝ)×ℝ→ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F ((U×ˢ univ)×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => boxAverage (fun a b => F ((x,a),b))) U := by
  let T := 2*Real.pi
  have hT : 0<T := mul_pos (by norm_num) Real.pi_pos
  have hInner : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : H×ℝ => ∫ b in (0:ℝ)..T,F (p,b)) (U×ˢ univ) :=
    contDiffOn_intervalIntegral_finiteDim (hU.prod isOpen_univ) hT.le (ε_s := 1) zero_lt_one
      (hF.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  have hOuter := contDiffOn_intervalIntegral_finiteDim hU hT.le (ε_s := 1) zero_lt_one
    (hInner.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  exact contDiffOn_const.mul hOuter

/-- Differentiate the actual two-angle average in a physical parameter,
with no regularity assumptions at infinity. -/
theorem fderiv_boxAverage {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] {U : Set H} (hU : IsOpen U) {F : (H×ℝ)×ℝ→ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F ((U×ˢ univ)×ˢ univ))
    {x : H} (hx : x∈U) (v : H) :
    fderiv ℝ (fun y => boxAverage (fun a b => F ((y,a),b))) x v =
      boxAverage (fun a b => fderiv ℝ F ((x,a),b) ((v,0),0)) := by
  let T := 2*Real.pi
  have hT : 0<T := mul_pos (by norm_num) Real.pi_pos
  let c := (T^2)⁻¹
  let I := fun p : H×ℝ => ∫ b in (0:ℝ)..T,F (p,b)
  have hInner : ContDiffOn ℝ (⊤ : ℕ∞) I (U×ˢ univ) :=
    contDiffOn_intervalIntegral_finiteDim (hU.prod isOpen_univ) hT.le (ε_s := 1) zero_lt_one
      (hF.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  let O := fun x : H => ∫ a in (0:ℝ)..T,I (x,a)
  have hOuter : ContDiffOn ℝ (⊤ : ℕ∞) O U :=
    contDiffOn_intervalIntegral_finiteDim hU hT.le (ε_s := 1) zero_lt_one
      (hInner.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  have hd := (hOuter.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  change fderiv ℝ (fun y => c*O y) x v =
    c*(∫ a in (0:ℝ)..T,∫ b in (0:ℝ)..T,fderiv ℝ F ((x,a),b) ((v,0),0))
  rw [(hd.hasFDerivAt.const_mul c).fderiv]
  simp only [_root_.smul_apply,smul_eq_mul]
  congr 1
  rw [fderiv_intervalIntegral_eval hU hT.le (ε_s := 1) zero_lt_one
    (hInner.mono (Set.prod_mono subset_rfl (Set.subset_univ _))) hx v]
  apply intervalIntegral.integral_congr
  intro a _ha
  exact fderiv_intervalIntegral_eval (hU.prod isOpen_univ) hT.le (ε_s := 1) zero_lt_one
    (hF.mono (Set.prod_mono subset_rfl (Set.subset_univ _))) ⟨hx,mem_univ a⟩ (v,0)

theorem boxAverage_translate {f : ℝ→ℝ→ℝ}
    (h₁ : ∀ b, Function.Periodic (fun a => f a b) (2*Real.pi))
    (h₂ : ∀ a, Function.Periodic (f a) (2*Real.pi)) (a₀ b₀ : ℝ) :
    boxAverage (fun a b => f (a+a₀) (b+b₀))=boxAverage f := by
  unfold boxAverage
  congr 1
  have hinner (a : ℝ) :
      (∫ b in (0:ℝ)..(2*Real.pi), f (a+a₀) (b+b₀))=
        ∫ b in (0:ℝ)..(2*Real.pi), f (a+a₀) b := by
    rw [intervalIntegral.integral_comp_add_right,zero_add]
    simpa only [add_comm (2*Real.pi) b₀,zero_add] using (h₂ (a+a₀)).intervalIntegral_add_eq b₀ 0
  simp_rw [hinner]
  have hp : Function.Periodic (fun a => ∫ b in (0:ℝ)..(2*Real.pi), f a b) (2*Real.pi) := by
    intro a
    exact intervalIntegral.integral_congr fun b _ => h₁ b a
  let g := fun a : ℝ => ∫ b in (0:ℝ)..(2*Real.pi), f a b
  change (∫ a in (0:ℝ)..(2*Real.pi), g (a+a₀))=∫ a in (0:ℝ)..(2*Real.pi), g a
  rw [intervalIntegral.integral_comp_add_right,zero_add]
  simpa only [add_comm (2*Real.pi) a₀,zero_add] using hp.intervalIntegral_add_eq a₀ 0


end UnadaptedReslicing

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
