module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowEnergy
public import TruthMines.Results.SubextremalKerrHorizonGluing.UniformOpticalControl

/-!
# Positive lapse for the actual exponential-area control interval

The lapse is defined by integrating the exact sum of the optical
costs. Its smooth Sobolev representative preserves the angular
regularity, and the lower bounds are uniform both in angle and in
nearby external parameters.
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ} {P : Patch}
    {f : Field X}

theorem Rep.uniform_abs (h : Rep P s f) (hP : P.lo<P.hi) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ x in 𝓝 0,∀ z∈P.face,|f x z|≤M := by
  have hnear := h.uniform_near hP (by norm_num : (0:ℝ)<1)
  obtain ⟨U,hU,hu⟩ := h
  let V (q : X×ℝ) := U (q.1,P.lo+(P.hi-P.lo)*q.2)
  have hV : Continuous V := by unfold V; fun_prop
  let W := Parametric.paths hV
  let M := sphereSupConst*‖W 0‖+1
  have hM : 0<M := by
    have hN := mul_nonneg sphereSupConst_nonneg (norm_nonneg (W 0))
    dsimp [M]; linarith
  refine ⟨M,hM,?_⟩
  have hzero := (near_iff.mp hu).self_of_nhds
  have hbase (z : Vec4) (hz : z∈P.face) :
      |f 0 z|≤sphereSupConst*‖W 0‖ := by
    let τ : Parametric.Window := ⟨(z 1-P.lo)/(P.hi-P.lo),
      div_nonneg (sub_nonneg.mpr hz.1.1.1.le) (sub_nonneg.mpr hP.le),
      (div_le_one (sub_pos.mpr hP)).mpr (by linarith [hz.1.1.2])⟩
    have ht : P.lo+(P.hi-P.lo)*(τ:ℝ)=z 1 := by
      dsimp [τ]; field_simp [sub_ne_zero.mpr hP.ne']; ring
    have hval : W 0 τ=U (0,z 1) := by
      change V (0,(τ:ℝ))=_
      rw [show V (0,(τ:ℝ))=U (0,P.lo+(P.hi-P.lo)*(τ:ℝ)) from rfl,ht]
    rw [hzero z hz,read,eval_apply,← hval]
    have hA := abs_evalChartH_le_sphereSupConst (s:=s+5) (by omega) (W 0 τ) P.chart (angle z)
    exact hA.trans (mul_le_mul_of_nonneg_left ((W 0).norm_coe_le_norm τ) sphereSupConst_nonneg)
  filter_upwards [hnear] with x hx z hz
  have h' := abs_add_le (f x z-f 0 z) (f 0 z)
  rw [sub_add_cancel] at h'
  exact h'.trans (by dsimp [M]; linarith [hx z hz,hbase z hz])

lemma CutLower.slab {f : Data X} (h : CutLower P.chart f) :
    Lower P (fun x z=>f x (angle z)) := by
  obtain ⟨δ,hδ,h⟩ := h
  exact ⟨δ,hδ,near_iff.mpr (h.mono fun _ hx _ hz=>hx _ hz.1.2)⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s n : ℕ}

namespace WindowPack

variable (pack : WindowPack X s n)

def lapse (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (z : Vec4) :=
  C c x (angle z)*Real.exp (rayIntegral a (pack.expense c) x z)

theorem lapse_rep (P : Patch) {a : X→ℝ} (ha : ContDiff ℝ ∞ a) (ha₀ : a 0∈Ioo P.lo P.hi)
    {C : Bool→Data X} (hC : CutRep P.chart s (C P.chart)) :
    Rep P s (pack.lapse a C P.chart) :=
  (hC.slab P rfl).mul (((pack.expense_rep P).rayIntegral ha ha₀).exp)

theorem lapse_lower (P : Patch) {a : X→ℝ} (ha : ContDiff ℝ ∞ a) (ha₀ : a 0∈Ioo P.lo P.hi)
    {C : Bool→Data X} (hC : CutLower P.chart (C P.chart)) :
    Lower P (pack.lapse a C P.chart) := by
  obtain ⟨M,hM,hbd⟩ := ((pack.expense_rep P).rayIntegral ha ha₀).uniform_abs (ha₀.1.trans ha₀.2)
  have hp : Lower P (fun x z=>Real.exp (rayIntegral a (pack.expense P.chart) x z)) := by
    refine ⟨Real.exp (-M),Real.exp_pos _,near_iff.mpr ?_⟩
    filter_upwards [hbd] with x hx z hz
    exact Real.exp_le_exp.mpr (abs_le.mp (hx z hz)).1
  exact hC.slab.mul hp

lemma angular_weight_lower (p : Pt2) (hp : normSq2 p<4) : (4/25:ℝ)≤roundAreaWeight2 p := by
  unfold roundAreaWeight2
  have h₁ : 0<1+normSq2 p := by linarith [normSq2_nonneg p]
  apply (le_div_iff₀ (by positivity : 0<(1+normSq2 p)^2)).mpr
  have h₂ : (1+normSq2 p)^2≤(5:ℝ)^2 := (sq_le_sq₀ h₁.le (by norm_num)).mpr (by linarith)
  nlinarith

theorem metricDet_lower (P : Patch) :
    Lower P (fun x z=>pack.metricField P.chart x z 0*pack.metricField P.chart x z 2-
      (pack.metricField P.chart x z 1)^2) := by
  let d := Real.exp P.lo*(4/25:ℝ)
  have hd : 0<d := mul_pos (Real.exp_pos _) (by norm_num)
  refine ⟨d^2,by positivity,near_iff.mpr (Eventually.of_forall fun x z hz=>?_ )⟩
  change d^2≤angularDet (pack.metricField P.chart x z)
  rw [pack.metricField_det]
  have h₁ : Real.exp P.lo≤density z := Real.exp_le_exp.mpr hz.1.1.1.le
  have h₂ := angular_weight_lower (angle z) hz.1.2
  exact pow_le_pow_left₀ hd.le (mul_le_mul h₁ h₂ (by norm_num) (Real.exp_pos _).le) 2

theorem metricXX_lower (P : Patch) (hP : P.lo<P.hi) :
    Lower P (fun x z=>pack.metricField P.chart x z 0) := by
  obtain ⟨M,hM,hbd⟩ := (pack.metricField_rep P 2).uniform_abs hP
  obtain ⟨d,hd,hdet⟩ := pack.metricDet_lower P
  refine ⟨d/M,div_pos hd hM,?_⟩
  have hbd' : ∀ᶠ q in P.near X,|pack.metricField P.chart q.1 q.2 2|≤M := near_iff.mpr hbd
  filter_upwards [hbd',hdet] with q hb hq
  have hpos := pack.metricField_pos P.chart q.1 q.2
  apply (div_le_iff₀ hM).mpr
  have he := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hb) hpos.le
  linarith [sq_nonneg (pack.metricField P.chart q.1 q.2 1),he]

lemma lapse_proj (a : X→ℝ) (C : Bool→Data X) (c : Bool) (x : X) (z : Vec4) :
    pack.lapse a C c x (projH4 z)=pack.lapse a C c x z := by
  simp [lapse,angle,rayIntegral]

theorem lapse_time {a : X→ℝ} {C : Bool→Data X}
    (c : Bool) (x : X) {P : Patch} (ha : a x∈Ioo P.lo P.hi)
    (hE : ContinuousOn (pack.expense c x) (cylH4 P.lo P.hi))
    {z : Vec4} (hz : z∈cylH4 P.lo P.hi)
    (hI : DifferentiableAt ℝ (rayIntegral a (pack.expense c) x) z)
    (hC : DifferentiableAt ℝ (fun w=>C c x (angle w)) z) :
    pderiv4 1 (pack.lapse a C c x) z=pack.lapse a C c x z*pack.expense c x (projH4 z) := by
  have hI' : PD 1 z (rayIntegral a (pack.expense c) x) (pack.expense c x (projH4 z)) :=
    ⟨hI,pderiv4_one_v_integral ha hE hz hI⟩
  have hC' : PD 1 z (fun w=>C c x (angle w)) 0 := by
    refine ⟨hC,pderiv4_eq_zero_of_indep hC ?_⟩
    intro t
    simp [angle,basisVec4_apply]
  exact (hC'.mul hI'.exp).value (by unfold lapse; ring) |>.eq

end WindowPack

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
