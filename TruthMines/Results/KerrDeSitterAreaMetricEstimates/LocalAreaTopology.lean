module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.CompactAreaDistance
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.DistanceScalarTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! # Coordinate regularity of the collapsed distance off the axes

Smooth compactly supported differential tests control the two
coordinate functions near every point with nonzero area density.
These local inverse estimates make the metric-geodesic parametrization
locally Lipschitz in the genuine orbit coordinates, without extending
the positive definite metric across a collapsed edge. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped ENNReal NNReal Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates

private theorem flatSpeed_lower (μ : ℝ) (v : OrbitPlane) :
    min |μ| 1*‖v‖ ≤ Real.sqrt ((μ*v.1)^2+v.2^2) := by
  have h1:|μ*v.1|≤Real.sqrt ((μ*v.1)^2+v.2^2) := by
    rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h2:|v.2|≤Real.sqrt ((μ*v.1)^2+v.2^2) := by
    rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  rw [Prod.norm_def,mul_max_of_nonneg _ _ (show 0≤min |μ| 1 by positivity)]
  change max (min |μ| 1*|v.1|) (min |μ| 1*|v.2|)≤_
  rw [abs_mul] at h1
  exact max_le
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans h1)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans (by simpa using h2))

private theorem local_test_bound {μ : ℝ} (hm : 0<μ) {F : Fields} {D B : Set OrbitPlane}
    {p : OrbitPlane} (hp : p∈D) (hK : IsCompact D)
    {c : ℝ} (hc : 0<c) (low : ∀z∈D, z∈B → c≤ |completionDensity F z|)
    {u:OrbitPlane→ℝ} (hu : ContDiff ℝ 1 u) (hs : tsupport u⊆B) :
    ∃ C : ℝ, 0<C ∧ ∀ z∈D, ∀ v:OrbitPlane, |fderiv ℝ u z v| ≤ C*areaSpeed μ F z v := by
  obtain ⟨x,hx,hM⟩:=hK.exists_isMaxOn ⟨p,hp⟩ ((hu.continuous_fderiv (by norm_num)).norm.continuousOn)
  let M:=‖fderiv ℝ u x‖+1
  let m:=min |μ| 1
  have hm0:0<m:=lt_min (abs_pos.mpr hm.ne') zero_lt_one
  let C:=M/(m*c)
  have M0:0<M:=by dsimp [M];positivity
  refine ⟨C,by dsimp [C];positivity,fun z hz v=>?_⟩
  by_cases hB:z∈B
  · have S:=flatSpeed_lower μ v
    have hS : M*‖v‖≤C*areaSpeed μ F z v := by
      unfold areaSpeed C
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (mul_pos hm0 hc)).2
      have h1:=mul_le_mul_of_nonneg_left S hc.le
      have h2:=mul_le_mul_of_nonneg_right (low z hz hB) (Real.sqrt_nonneg ((μ*v.1)^2+v.2^2))
      have h3:(m*c)*‖v‖≤ |completionDensity F z| *Real.sqrt ((μ*v.1)^2+v.2^2) := by
        dsimp only [m];nlinarith only [h1,h2]
      nlinarith only [mul_le_mul_of_nonneg_left h3 M0.le]
    calc _ ≤ ‖fderiv ℝ u z‖*‖v‖ := (fderiv ℝ u z).le_opNorm v
         _ ≤ M*‖v‖ := mul_le_mul_of_nonneg_right ((hM hz).trans (by dsimp [M];linarith)) (norm_nonneg _)
         _ ≤ _ := hS
  · have ne:z∉tsupport u := fun h=>hB (hs h)
    rw [fderiv_of_notMem_tsupport ℝ ne]
    simp only [ContinuousLinearMap.zero_apply,abs_zero]
    exact mul_nonneg (div_nonneg M0.le (mul_nonneg hm0.le hc.le)) (areaSpeed_nonneg μ F z v)

/-- Local topology comparison at any regular point of the closed orbit
rectangle (including a horizon point away from an axial corner).
The constants depend on the local positive metric; no curvature or
uniform boundary regularity is asserted by this lemma. -/
theorem regular_areaDistance_controls_coordinates {μ : ℝ} (hm : 0<μ)
    {F : Fields} {D : Set OrbitPlane} (hD : Convex ℝ D) (hK : IsCompact D)
    (hF : ContinuousOn (completionDensity F) D)
    {p:OrbitPlane} (hp:p∈D) (regular : completionDensity F p≠0) :
    ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ q∈D,
      finiteAreaDistance μ F D p q<δ → dist p q≤K*finiteAreaDistance μ F D p q := by
  let c:=|completionDensity F p| / 2
  have hc:0<c:=by dsimp [c]; exact half_pos (abs_pos.mpr regular)
  have N : {z | c< |completionDensity F z|}∈𝓝[D] p :=
    (hF.abs p hp).tendsto.eventually (eventually_gt_nhds (show c< |completionDensity F p| by dsimp [c];exact half_lt_self (abs_pos.mpr regular)))
  obtain ⟨U,hU,hUD⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp N
  obtain ⟨ε,hε,hεU⟩:=Metric.mem_nhds_iff.mp hU
  let b : ContDiffBump p := ⟨ε/4,ε/2,by positivity,by linarith⟩
  let B:=closedBall p (ε/2)
  have low (z : OrbitPlane) (hz : z∈D) (hB : z∈B) : c≤ |completionDensity F z| := by
    have hB':dist z p≤ε/2:=hB
    exact (hUD ⟨hεU (show z∈ball p ε from lt_of_le_of_lt hB' (half_lt_self hε)),hz⟩).le
  let u:=fun z:OrbitPlane=>b z*(z.1-p.1)
  let v:=fun z:OrbitPlane=>b z*(z.2-p.2)
  have rb:ContDiff ℝ 1 (b:OrbitPlane→ℝ) := b.contDiff
  have ru:ContDiff ℝ 1 u:=rb.mul (contDiff_fst.sub contDiff_const)
  have rv:ContDiff ℝ 1 v:=rb.mul (contDiff_snd.sub contDiff_const)
  have sb:tsupport (b:OrbitPlane→ℝ)⊆B := by rw [b.tsupport_eq]
  obtain ⟨Cb,hb,bb⟩:=local_test_bound hm hp hK hc low rb sb
  obtain ⟨Cu,hu,bu⟩:=local_test_bound hm hp hK hc low ru (tsupport_mul_subset_left.trans sb)
  obtain ⟨Cv,hv,bv⟩:=local_test_bound hm hp hK hc low rv (tsupport_mul_subset_left.trans sb)
  obtain ⟨C,bc⟩:=exists_areaDistance_bound (μ:=μ) hD hK hF
  have b0:b p=1 := b.one_of_mem_closedBall (by simp [b]; positivity)
  refine ⟨1/(2*Cb),2*(Cu+Cv),by positivity,by positivity,fun q hq near=>?_⟩
  have fin:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bc p hp q hq)
  let r:=finiteAreaDistance μ F D p q
  have r0:0≤r:=ENNReal.toReal_nonneg
  have h1:|b q-b p|≤Cb*r := areaDistance_test_bound hF (fun z _=>rb.contDiffAt) hb.le bb fin
  have h2:|u q-u p|≤Cu*r := areaDistance_test_bound hF (fun z _=>ru.contDiffAt) hu.le bu fin
  have h3:|v q-v p|≤Cv*r := areaDistance_test_bound hF (fun z _=>rv.contDiffAt) hv.le bv fin
  have Cbsmall:Cb*r<1/2 := by
    have h: r*(2*Cb)<1 := (lt_div_iff₀ (by positivity : 0<2*Cb)).mp near
    nlinarith only [h]
  have bbig:1/2≤b q := by rw [b0] at h1; have h:=(abs_le.mp h1).1; linarith
  have u0:u p=0 := by simp [u]
  have v0:v p=0 := by simp [v]
  rw [u0,sub_zero] at h2
  rw [v0,sub_zero] at h3
  simp only [u,abs_mul,abs_of_nonneg (le_trans (by norm_num : (0:ℝ)≤1/2) bbig)] at h2
  simp only [v,abs_mul,abs_of_nonneg (le_trans (by norm_num : (0:ℝ)≤1/2) bbig)] at h3
  have h4:=mul_le_mul_of_nonneg_right bbig (abs_nonneg (q.1-p.1))
  have h5:=mul_le_mul_of_nonneg_right bbig (abs_nonneg (q.2-p.2))
  rw [dist_comm,dist_eq_norm,Prod.norm_def]
  change max |q.1-p.1| |q.2-p.2|≤2*(Cu+Cv)*r
  exact max_le (by nlinarith only [h2,h4,mul_nonneg hv.le r0])
    (by nlinarith only [h3,h5,mul_nonneg hu.le r0])

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
