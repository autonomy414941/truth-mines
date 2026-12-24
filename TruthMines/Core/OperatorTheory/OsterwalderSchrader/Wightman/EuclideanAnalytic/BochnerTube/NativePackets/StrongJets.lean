module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.NativePointGram
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Strong real state derivatives from the actual reflected mixed Gram. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory Complex
open scoped Topology BigOperators InnerProductSpace Interval NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.StrongPointTaylor

private def localBox (r : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < r ∧ |p.2| < r}

private theorem localBox_open (r : ℝ) : IsOpen (localBox r) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

private theorem unit_coord_bound {s u r : ℝ} (hs : |s| < r) (hu : u ∈ Icc (0:ℝ) 1) :
    |s*u| < r := by
  rw [abs_mul,abs_of_nonneg hu.1]
  exact ((mul_le_mul_of_nonneg_left hu.2 (abs_nonneg s)).trans_eq (mul_one _)).trans_lt hs

private theorem normalized_unit_integral (f df : ℝ → ℂ) {s : ℝ} (hs : s ≠ 0)
    (hD : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt f (df (s*u)) (s*u))
    (hC : ContinuousOn (fun u => df (s*u)) (Icc (0:ℝ) 1)) :
    (∫ u : ℝ in 0..1, df (s*u)) = s⁻¹ • (f s - f 0) := by
  have hI : IntervalIntegrable (fun u => s • df (s*u)) volume 0 1 :=
    (hC.const_smul (s:ℝ)).intervalIntegrable_of_Icc zero_le_one
  have hD' (u : ℝ) (hu : u ∈ [[(0:ℝ),1]]) :
      HasDerivAt (fun u => f (s*u)) (s • df (s*u)) u := by
    have hu' : u ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hu
    have hg : HasDerivAt (fun v : ℝ => s*v) s u := by
      simpa only [mul_one,id_eq] using (hasDerivAt_id u).const_mul s
    exact (hD u hu').scomp u hg
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hD' hI
  simp only [mul_zero,mul_one,intervalIntegral.integral_smul] at e
  rw [← e,smul_smul,inv_mul_cancel₀ hs,one_smul]

private theorem unit_average_close (f : ℝ → ℂ) (hC : ContinuousOn f (Icc (0:ℝ) 1))
    (z : ℂ) (ε : ℝ) (h : ∀ u ∈ Icc (0:ℝ) 1, ‖f u-z‖ ≤ ε) :
    ‖(∫ u : ℝ in 0..1, f u) - z‖ ≤ ε := by
  have e : (∫ _u : ℝ in 0..1, z) = z := by simp
  rw [← e, ← intervalIntegral.integral_sub (hC.intervalIntegrable_of_Icc zero_le_one)
    intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => h u ?_)).trans_eq ?_
  · have hh := uIoc_subset_uIcc hu
    rwa [uIcc_of_le zero_le_one] at hh
  · simp

/-- Cancellation of the mixed divided difference is controlled locally by
the actual continuous mixed derivative, with no relation between the two
step sizes. This is the scalar input to the strong point derivative. -/
private theorem mixed_difference_limit (K D₁ D₁₂ : ℝ → ℝ → ℂ) {r : ℝ} (hr : 0 < r)
    (hc₁ : ContinuousOn (fun p : ℝ × ℝ => D₁ p.1 p.2) (localBox r))
    (hc₂ : ContinuousOn (fun p : ℝ × ℝ => D₁₂ p.1 p.2) (localBox r))
    (hD₁ : ∀ x y, (x,y) ∈ localBox r → HasDerivAt (fun x => K x y) (D₁ x y) x)
    (hD₂ : ∀ x y, (x,y) ∈ localBox r → HasDerivAt (D₁ x) (D₁₂ x y) y) :
    Tendsto (fun st : ℝ × ℝ => (st.1⁻¹*st.2⁻¹ : ℝ) •
      ((K st.1 st.2-K 0 st.2)-(K st.1 0-K 0 0)))
      (𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ)) (𝓝 (D₁₂ 0 0)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have ho := localBox_open r
  have h00 : ((0:ℝ),(0:ℝ)) ∈ localBox r := by simp [localBox,hr]
  have het := hc₂.continuousAt (ho.mem_nhds h00)
  obtain ⟨δ,hδ,hδD⟩ := Metric.continuousAt_iff.1 het (ε/2) (by positivity)
  let η := min r δ
  have hη : 0 < η := lt_min hr hδ
  have hBound (s t : ℝ) (hs : |s| < η) (ht : |t| < η) :
      ‖D₁₂ s t-D₁₂ 0 0‖ ≤ ε/2 := by
    have hDist : dist ((s,t):ℝ×ℝ) ((0,0):ℝ×ℝ) < δ := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_lt_iff]
      exact ⟨hs.trans_le (min_le_right _ _),ht.trans_le (min_le_right _ _)⟩
    simpa only [dist_eq_norm] using (hδD hDist).le
  have hAbs : Tendsto (fun x : ℝ => |x|) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have ev₁ : ∀ᶠ p : ℝ × ℝ in 𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ), |p.1| < η :=
    tendsto_fst.eventually (hAbs.eventually (gt_mem_nhds hη))
  have ev₂ : ∀ᶠ p : ℝ × ℝ in 𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ), |p.2| < η :=
    tendsto_snd.eventually (hAbs.eventually (gt_mem_nhds hη))
  have enz : ∀ᶠ v : ℝ in 𝓝[≠] (0:ℝ), v ≠ 0 := self_mem_nhdsWithin
  filter_upwards [ev₁,ev₂,tendsto_fst.eventually enz,tendsto_snd.eventually enz] with st hs ht hsn htn
  let s := st.1
  let t := st.2
  have hsR : |s| < r := hs.trans_le (min_le_left _ _)
  have htR : |t| < r := ht.trans_le (min_le_left _ _)
  have h00r : |(0:ℝ)| < r := by simpa only [abs_zero] using hr
  let B := Icc (0:ℝ) 1
  have hB (v : ℝ) (hv : v ∈ B) : |s*v| < r := unit_coord_bound hsR hv
  have hBx (x : ℝ) (hx : |x| < r) :
      ContinuousOn (fun v : ℝ => D₁₂ x (t*v)) B := by
    let e : ℝ → ℝ × ℝ := fun v => (x,t*v)
    have he : Continuous e := by dsimp [e]; fun_prop
    have he' : MapsTo e B (localBox r) := fun v hv => ⟨hx,unit_coord_bound htR hv⟩
    exact hc₂.comp he.continuousOn he'
  have avg₂ (u : ℝ) (hu : u ∈ B) :
      (∫ v : ℝ in 0..1, D₁₂ (s*u) (t*v)) = t⁻¹ • (D₁ (s*u) t-D₁ (s*u) 0) :=
    normalized_unit_integral (D₁ (s*u)) (D₁₂ (s*u)) htn
      (fun v hv => hD₂ _ _ ⟨hB u hu,unit_coord_bound htR hv⟩) (hBx _ (hB u hu))
  have hsc (v : ℝ) (hv : |v| < r) : ContinuousOn (fun u : ℝ => D₁ (s*u) v) B := by
    let e : ℝ → ℝ × ℝ := fun u => (s*u,v)
    have he : Continuous e := by dsimp [e]; fun_prop
    have he' : MapsTo e B (localBox r) := fun j hj => ⟨hB j hj,hv⟩
    exact hc₁.comp he.continuousOn he'
  let D (u : ℝ) := t⁻¹ • (D₁ (s*u) t-D₁ (s*u) 0)
  have hd : ContinuousOn D B := ((hsc t htR).sub (hsc 0 h00r)).const_smul (t⁻¹:ℝ)
  have avg₁ (v : ℝ) (hv : |v| < r) :
      (∫ u : ℝ in 0..1, D₁ (s*u) v) = s⁻¹ • (K s v-K 0 v) :=
    normalized_unit_integral (fun u => K u v) (fun u => D₁ u v) hsn
      (fun u hu => hD₁ _ _ ⟨hB u hu,hv⟩) (hsc v hv)
  have hh : (∫ u : ℝ in 0..1, D u) = (s⁻¹*t⁻¹:ℝ) • ((K s t-K 0 t)-(K s 0-K 0 0)) := by
    dsimp only [D]
    rw [intervalIntegral.integral_smul,
      intervalIntegral.integral_sub ((hsc t htR).intervalIntegrable_of_Icc zero_le_one)
        ((hsc 0 h00r).intervalIntegrable_of_Icc zero_le_one),
      avg₁ t htR,avg₁ 0 h00r,← smul_sub,smul_smul,mul_comm]
  have hclose := unit_average_close D hd (D₁₂ 0 0) (ε/2) (fun u hu => by
    change ‖t⁻¹ • (D₁ (s*u) t-D₁ (s*u) 0)-D₁₂ 0 0‖ ≤ _
    rw [← avg₂ u hu]
    exact unit_average_close _ (hBx _ (hB u hu)) _ _
      (fun v hv => hBound (s*u) (t*v) (unit_coord_bound hs hu) (unit_coord_bound ht hv)))
  change dist ((s⁻¹*t⁻¹:ℝ) • ((K s t-K 0 t)-(K s 0-K 0 0))) (D₁₂ 0 0) < ε
  rw [← hh,dist_eq_norm]
  exact hclose.trans_lt (by linarith)

private theorem inner_normalized_difference {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ℝ → H) (s t : ℝ) :
    inner ℂ (s⁻¹ • (v s-v 0)) (t⁻¹ • (v t-v 0)) =
      (s⁻¹*t⁻¹:ℝ) • ((inner ℂ (v s) (v t)-inner ℂ (v 0) (v t)) -
        (inner ℂ (v s) (v 0)-inner ℂ (v 0) (v 0))) := by
  change inner ℂ (((s⁻¹:ℝ):ℂ) • (v s-v 0)) (((t⁻¹:ℝ):ℂ) • (v t-v 0)) = _
  rw [inner_smul_left,inner_smul_right,inner_sub_right,inner_sub_left,inner_sub_left]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.conj_ofReal]
  ring

/-- Positive point states with a genuinely C² mixed Gram kernel have a
strong Hilbert derivative, realized by the independent finite differences. -/
private theorem hasDerivAt_of_C2_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : ℝ → H) (D₁ D₁₂ : ℝ → ℝ → ℂ) {r : ℝ} (hr : 0 < r)
    (hc₁ : ContinuousOn (fun p : ℝ × ℝ => D₁ p.1 p.2) (localBox r))
    (hc₂ : ContinuousOn (fun p : ℝ × ℝ => D₁₂ p.1 p.2) (localBox r))
    (hD₁ : ∀ x y, (x,y) ∈ localBox r → HasDerivAt (fun x => inner ℂ (v x) (v y)) (D₁ x y) x)
    (hD₂ : ∀ x y, (x,y) ∈ localBox r → HasDerivAt (D₁ x) (D₁₂ x y) y) :
    ∃ V : H, HasDerivAt v V 0 := by
  let w (t : ℝ) := t⁻¹ • (v t-v 0)
  have hCross : Tendsto (fun p : ℝ × ℝ => inner ℂ (w p.1) (w p.2))
      (𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ)) (𝓝 (D₁₂ 0 0)) := by
    simp only [w,inner_normalized_difference]
    exact mixed_difference_limit (fun x y => inner ℂ (v x) (v y)) D₁ D₁₂ hr hc₁ hc₂ hD₁ hD₂
  obtain ⟨V,hV⟩ := TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BoundaryGram.has_norm_limit_of_double_gram w _ hCross
  exact ⟨V,hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa [w] using hV)⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.StrongPointTaylor


namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.StrongPointTaylor

/-- Direct instantiation for a real analytic Gram germ of the original
point state. The mixed derivative is extracted, not extra input data. -/
theorem hasDerivAt_of_analytic_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : ℝ → H)
    (hv : AnalyticAt ℝ (fun p : ℝ × ℝ => inner ℂ (v p.1) (v p.2)) (0,0)) :
    ∃ V : H, HasDerivAt v V 0 := by
  let K (p : ℝ × ℝ) := inner ℂ (v p.1) (v p.2)
  have he : ∀ᶠ p in 𝓝 (0,0), AnalyticAt ℝ K p := hv.eventually_analyticAt
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.1 he
  have hAn : AnalyticOnNhd ℝ K (localBox r) := by
    intro p hp
    apply hR
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_lt_iff]
    exact hp
  have hK : ContDiffOn ℝ 2 K (localBox r) :=
    hAn.contDiffOn (localBox_open r).uniqueDiffOn
  let D₁ (x y : ℝ) := fderiv ℝ K (x,y) (1,0)
  let L (p : ℝ × ℝ) := D₁ p.1 p.2
  let D₁₂ (x y : ℝ) := fderiv ℝ L (x,y) (0,1)
  have h₁ : ContDiffOn ℝ 1 L (localBox r) :=
    (hK.fderiv_of_isOpen (localBox_open r) (by norm_num)).clm_apply contDiffOn_const
  have h₂ : ContDiffOn ℝ 0 (fun p : ℝ × ℝ => D₁₂ p.1 p.2) (localBox r) :=
    (h₁.fderiv_of_isOpen (localBox_open r) (by norm_num)).clm_apply contDiffOn_const
  have hD₁ (x y : ℝ) (hxy : (x,y) ∈ localBox r) :
      HasDerivAt (fun x => inner ℂ (v x) (v y)) (D₁ x y) x := by
    have hf := ((hK.differentiableOn (by norm_num)) (x,y) hxy).differentiableAt
      ((localBox_open r).mem_nhds hxy)
    have hg : HasDerivAt (fun t : ℝ => (t,y)) (1,0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact hf.hasFDerivAt.comp_hasDerivAt x hg
  have hD₂ (x y : ℝ) (hxy : (x,y) ∈ localBox r) :
      HasDerivAt (D₁ x) (D₁₂ x y) y := by
    have hf := ((h₁.differentiableOn (by norm_num)) (x,y) hxy).differentiableAt
      ((localBox_open r).mem_nhds hxy)
    have hg : HasDerivAt (fun t : ℝ => (x,t)) (0,1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact hf.hasFDerivAt.comp_hasDerivAt y hg
  exact hasDerivAt_of_C2_gram v D₁ D₁₂ hr h₁.continuousOn h₂.continuousOn hD₁ hD₂

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.StrongPointTaylor



noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def stateGram (u v : E → H) (p : E × E) : ℂ :=
  inner ℂ (u p.1) (v p.2)

def stateJet (v : E → H) : List E → E → H
  | [] => v
  | e :: es => fun x => _root_.lineDeriv ℝ (stateJet v es) x e

/-- The same real directional derivative is used for the original Gram and
the real restriction of its complex continuation. -/
def kernelDir (e : E) (K : E → ℂ) (p : E) : ℂ :=
  fderiv ℝ K p e

def kernelJet (K : E → ℂ) : List E → E → ℂ
  | [] => K
  | e :: es => kernelDir e (kernelJet K es)

private theorem affine_analytic (x e : E) :
    AnalyticAt ℝ (fun t : ℝ => x+t • e) 0 := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  exact analyticAt_const.add (L.analyticAt (0:ℝ))

/-- The actual sharp state has a strong directional derivative, deduced
from its original analytic Gram germ. -/
theorem hasDerivAt_stateDir {v : E → H} {x : E}
    (h : AnalyticAt ℝ (stateGram v v) (x,x)) (e : E) :
    HasDerivAt (fun t : ℝ => v (x+t • e)) (_root_.lineDeriv ℝ v x e) 0 := by
  let f (p : ℝ × ℝ) := (x+p.1 • e,x+p.2 • e)
  have h₁ : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) (0,0) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (0,0)
  have h₂ : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) (0,0) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (0,0)
  have hf : AnalyticAt ℝ f (0,0) :=
    ((affine_analytic x e).comp_of_eq h₁ rfl).prod
      ((affine_analytic x e).comp_of_eq h₂ rfl)
  have hx : f (0,0) = (x,x) := by simp [f]
  have hg := h.comp_of_eq hf hx
  obtain ⟨V,hV⟩ :=
    TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.StrongPointTaylor.hasDerivAt_of_analytic_gram (fun t : ℝ => v (x+t • e)) hg
  unfold _root_.lineDeriv
  rwa [hV.deriv]

private theorem apply_kernelDir_analytic {S : Set (E×E)} {K : E×E → ℂ}
    (hK : AnalyticOnNhd ℝ K S) (e : E×E) :
    AnalyticOnNhd ℝ (kernelDir e K) S := by
  intro p hp
  let J : ((E×E) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ e
  change AnalyticAt ℝ (J ∘ fderiv ℝ K) p
  exact (J.analyticAt _).comp (hK.fderiv p hp)

omit [CompleteSpace H] in
private theorem stateGram_right {u v : E → H} {x y : E} (e : E)
    (hK : AnalyticAt ℝ (stateGram u v) (x,y))
    (hv : HasDerivAt (fun t : ℝ => v (y+t • e)) (_root_.lineDeriv ℝ v y e) 0) :
    stateGram u (fun z => _root_.lineDeriv ℝ v z e) (x,y) = kernelDir (0,e) (stateGram u v) (x,y) := by
  have h₁ := (hasDerivAt_const (0:ℝ) (u x)).inner ℂ hv
  simp only [inner_zero_left,add_zero] at h₁
  have hL : HasDerivAt (fun t : ℝ => (x,y+t • e)) (0,e) 0 :=
    (hasDerivAt_const (0:ℝ) x).prodMk (show HasDerivAt (fun t : ℝ => y+t • e) e 0 from by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add y)
  have hEq : (x,y) = (x,y+(0:ℝ) • e) := by simp
  have h' : HasFDerivAt (stateGram u v) (fderiv ℝ (stateGram u v) (x,y)) (x,y) :=
    hK.differentiableAt.hasFDerivAt
  have h₂ : HasDerivAt ((stateGram u v) ∘ fun t : ℝ => (x,y+t • e))
      (fderiv ℝ (stateGram u v) (x,y) (0,e)) 0 :=
    h'.comp_hasDerivAt_of_eq 0 hL hEq
  change HasDerivAt (fun t : ℝ => inner ℂ (u x) (v (y+t • e)))
    (kernelDir (0,e) (stateGram u v) (x,y)) 0 at h₂
  exact h₁.unique h₂

omit [CompleteSpace H] in
private theorem stateGram_left {u v : E → H} {x y : E} (e : E)
    (hK : AnalyticAt ℝ (stateGram u v) (x,y))
    (hu : HasDerivAt (fun t : ℝ => u (x+t • e)) (_root_.lineDeriv ℝ u x e) 0) :
    stateGram (fun z => _root_.lineDeriv ℝ u z e) v (x,y) = kernelDir (e,0) (stateGram u v) (x,y) := by
  have h₁ := hu.inner ℂ (hasDerivAt_const (0:ℝ) (v y))
  simp only [inner_zero_right,zero_add] at h₁
  have hL : HasDerivAt (fun t : ℝ => (x+t • e,y)) (e,0) 0 :=
    (show HasDerivAt (fun t : ℝ => x+t • e) e 0 from by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x).prodMk (hasDerivAt_const (0:ℝ) y)
  have hEq : (x,y) = (x+(0:ℝ) • e,y) := by simp
  have h' : HasFDerivAt (stateGram u v) (fderiv ℝ (stateGram u v) (x,y)) (x,y) :=
    hK.differentiableAt.hasFDerivAt
  have h₂ : HasDerivAt ((stateGram u v) ∘ fun t : ℝ => (x+t • e,y))
      (fderiv ℝ (stateGram u v) (x,y) (e,0)) 0 :=
    h'.comp_hasDerivAt_of_eq 0 hL hEq
  change HasDerivAt (fun t : ℝ => inner ℂ (u (x+t • e)) (v y))
    (kernelDir (e,0) (stateGram u v) (x,y)) 0 at h₂
  exact h₁.unique h₂

private theorem analytic_stateGram_right {U : Set E} (hU : IsOpen U) {u v : E → H}
    (hK : AnalyticOnNhd ℝ (stateGram u v) (U ×ˢ U))
    (hv : AnalyticOnNhd ℝ (stateGram v v) (U ×ˢ U)) (e : E) :
    AnalyticOnNhd ℝ (stateGram u (fun z => _root_.lineDeriv ℝ v z e)) (U ×ˢ U) := by
  intro p hp
  apply (apply_kernelDir_analytic hK (0,e) p hp).congr
  filter_upwards [(hU.prod hU).mem_nhds hp] with q hq
  exact (stateGram_right e (hK q hq) (hasDerivAt_stateDir (hv _ ⟨hq.2,hq.2⟩) e)).symm

private theorem analytic_stateGram_left {U : Set E} (hU : IsOpen U) {u v : E → H}
    (hK : AnalyticOnNhd ℝ (stateGram u v) (U ×ˢ U))
    (hu : AnalyticOnNhd ℝ (stateGram u u) (U ×ˢ U)) (e : E) :
    AnalyticOnNhd ℝ (stateGram (fun z => _root_.lineDeriv ℝ u z e) v) (U ×ˢ U) := by
  intro p hp
  apply (apply_kernelDir_analytic hK (e,0) p hp).congr
  filter_upwards [(hU.prod hU).mem_nhds hp] with q hq
  exact (stateGram_left e (hK q hq) (hasDerivAt_stateDir (hu _ ⟨hq.1,hq.1⟩) e)).symm

private theorem analytic_stateGram_jet_self {U : Set E} (hU : IsOpen U) {v : E → H}
    (hK : AnalyticOnNhd ℝ (stateGram v v) (U ×ˢ U)) (ds : List E) :
    AnalyticOnNhd ℝ (stateGram (stateJet v ds) (stateJet v ds)) (U ×ˢ U) := by
  induction ds with
  | nil => exact hK
  | cons e es ih =>
    exact analytic_stateGram_left hU (analytic_stateGram_right hU ih ih e) ih e

/-- All arbitrary finite orders and mixed directions of the states retain
locally analytic Grams, on the very same product of open configurations. -/
theorem analytic_stateGram_jet {U : Set E} (hU : IsOpen U) {u v : E → H}
    (hK : AnalyticOnNhd ℝ (stateGram u v) (U ×ˢ U))
    (hu : AnalyticOnNhd ℝ (stateGram u u) (U ×ˢ U))
    (hv : AnalyticOnNhd ℝ (stateGram v v) (U ×ˢ U)) (us vs : List E) :
    AnalyticOnNhd ℝ (stateGram (stateJet u us) (stateJet v vs)) (U ×ˢ U) := by
  induction us with
  | nil =>
    induction vs with
    | nil => exact hK
    | cons e es ih =>
      exact analytic_stateGram_right hU ih (analytic_stateGram_jet_self hU hv es) e
  | cons e es ih =>
    exact analytic_stateGram_left hU ih (analytic_stateGram_jet_self hU hu es) e

theorem kernelDir_eqOn {U : Set E} (hU : IsOpen U)
    {G K : E → ℂ} (h : EqOn G K U) (e : E) :
    EqOn (kernelDir e G) (kernelDir e K) U := by
  intro p hp
  have he : G =ᶠ[𝓝 p] K := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact h hq
  rw [kernelDir,kernelDir,he.fderiv_eq]

theorem kernelJet_eqOn {U : Set E} (hU : IsOpen U)
    {G K : E → ℂ} (h : EqOn G K U) (ds : List E) :
    EqOn (kernelJet G ds) (kernelJet K ds) U := by
  induction ds with
  | nil => exact h
  | cons e es ih =>
    exact kernelDir_eqOn hU ih e

/-- The strong vector jet has exactly the mixed coefficients of the
original analytic Gram, rather than an unrelated growth certificate. -/
theorem stateGram_jet_eq {U : Set E} (hU : IsOpen U) {u v : E → H}
    (hK : AnalyticOnNhd ℝ (stateGram u v) (U ×ˢ U))
    (hu : AnalyticOnNhd ℝ (stateGram u u) (U ×ˢ U))
    (hv : AnalyticOnNhd ℝ (stateGram v v) (U ×ˢ U)) (us vs : List E) :
    EqOn (stateGram (stateJet u us) (stateJet v vs))
      (kernelJet (stateGram u v) ((us.map fun e => (e,0)) ++ (vs.map fun e => (0,e)))) (U ×ˢ U) := by
  have hope := hU.prod hU
  induction us with
  | nil =>
    induction vs with
    | nil => exact fun _ _ => rfl
    | cons e es ih =>
      intro p hp
      have hA := analytic_stateGram_jet hU hK hu hv [] es
      have hB := analytic_stateGram_jet_self hU hv es
      exact (stateGram_right e (hA p hp) (hasDerivAt_stateDir (hB _ ⟨hp.2,hp.2⟩) e)).trans
        (kernelDir_eqOn hope ih (0,e) hp)
  | cons e es ih =>
    intro p hp
    have hA := analytic_stateGram_jet hU hK hu hv es vs
    have hB := analytic_stateGram_jet_self hU hu es
    exact (stateGram_left e (hA p hp) (hasDerivAt_stateDir (hB _ ⟨hp.1,hp.1⟩) e)).trans
      (kernelDir_eqOn hope ih (e,0) hp)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.RealJets
