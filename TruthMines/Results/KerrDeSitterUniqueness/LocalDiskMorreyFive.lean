/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientSup
public import TruthMines.Core.Analysis.HolderSpaces.Basic
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientSup
import Mathlib.Tactic

/-! Genuine planar Morrey estimate at exponent five. The disk mean
deviation is the previously verified segment FTC and actual
polar inverse-distance integral, paired with the literal
L^{5/4} inverse kernel. A common small disk for two points gives
the exponent 3/5. The cutoff for local inputs agrees on all
integration disks, so no outer regularity or moment is assumed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def morreyFiveDeviationConstant:ℝ:=
  4/surfaceMass*(surfaceMass/(3/4))^(4/5:ℝ)*(2:ℝ)^(3/5:ℝ)

theorem morreyFiveDeviationConstant_nonneg:0≤morreyFiveDeviationConstant:=by
  unfold morreyFiveDeviationConstant
  have :=surfaceMass_pos
  positivity

theorem diskMean_deviation_five {R M:ℝ}(hR:0<R)(_hM:0≤M)
    (c:Plane)(u:Plane→ℝ)(hu:ContDiff ℝ ∞ u)
    (hGrad:(∫ y in ball c (3*R),‖fderiv ℝ u y‖^(5:ℝ))≤M)
    {x:Plane}(hx:x∈ball c R):
    |u x-diskMean u c R|≤morreyFiveDeviationConstant*M^(1/5:ℝ)*R^(3/5:ℝ):=by
  have hc:(5:ℝ).HolderConjugate (5/4):=Real.holderConjugate_iff.mpr (by norm_num)
  obtain ⟨hK,HK⟩:=inverseDiskKernel_shifted_Lp (D:=2*R) (by positivity)
    (q:=5/4) (by norm_num) (by norm_num) x
  obtain ⟨hF,HF⟩:=diskGradient_power_Lp hu c (3*R) (t:=5) (by norm_num)
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=(volume:Measure Plane)) hc
    (Eventually.of_forall (diskGradient_nonneg u c (3*R)))
    (Eventually.of_forall fun y=>inverseDiskKernel_nonneg (2*R) (x-y)) hF hK
  rw [HF,HK] at H
  have A0:0≤surfaceMass*((2*R)^(2-(5/4:ℝ))/(2-(5/4:ℝ))):=by
    have :=surfaceMass_pos
    positivity
  have hH:(∫ y,inverseDiskKernel (2*R) (x-y)*diskGradient u c (3*R) y)≤
      M^(1/5:ℝ)*(surfaceMass*((2*R)^(2-(5/4:ℝ))/(2-(5/4:ℝ))))^(1/(5/4:ℝ)):=by
    simp_rw [mul_comm (inverseDiskKernel (2*R) _)]
    exact H.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
        (fun y _=>Real.rpow_nonneg (norm_nonneg _) _)) hGrad (by positivity))
      (Real.rpow_nonneg A0 _))
  have J: |u x-diskMean u c R|≤4/surfaceMass*
      (M^(1/5:ℝ)*(surfaceMass*((2*R)^(2-(5/4:ℝ))/(2-(5/4:ℝ))))^(1/(5/4:ℝ))):=
    (diskMean_deviation_le_kernel hu hR hx).trans
      (mul_le_mul_of_nonneg_left hH (div_nonneg (by norm_num) surfaceMass_pos.le))
  refine J.trans_eq ?_
  have E:surfaceMass*((2*R)^(2-(5/4:ℝ))/(2-(5/4:ℝ)))=
      (surfaceMass/(3/4))*((2*R)^(3/4:ℝ)):=by
    rw [show (2-(5/4:ℝ))=3/4 by norm_num]
    ring
  rw [E,show (1/(5/4:ℝ))=4/5 by norm_num,
    Real.mul_rpow (div_nonneg surfaceMass_pos.le (by norm_num : (0:ℝ)≤3/4))
      (Real.rpow_nonneg (by positivity : 0≤2*R) _),
    ←Real.rpow_mul (by positivity : 0≤2*R),show (3/4:ℝ)*(4/5)=3/5 by norm_num,
    Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hR.le]
  unfold morreyFiveDeviationConstant
  ring

/-- Local quantitative Morrey estimate on an actual inner disk.
The ordinary fifth power gradient moment is an integrable moment,
not a total integral convention for divergent functions. -/
theorem disk_morrey_five_local_uniform_center {R M:ℝ}(hR:0<R)(hM:0≤M):
    ∃C:ℝ≥0,∀(c:Plane)(u:Plane→ℝ),
      ContDiffOn ℝ ∞ u (ball c (2*R))→
      IntegrableOn (fun y=>‖fderiv ℝ u y‖^(5:ℝ)) (ball c (2*R))→
      (∫ y in ball c (2*R),‖fderiv ℝ u y‖^(5:ℝ))≤M→
      HolderOnWith C (3/5:ℝ≥0) u (closedBall c (R/4)):=by
  let C:ℝ≥0:=⟨2*morreyFiveDeviationConstant*M^(1/5:ℝ),
    mul_nonneg (mul_nonneg (by norm_num) morreyFiveDeviationConstant_nonneg)
      (Real.rpow_nonneg hM _)⟩
  refine ⟨C,?_⟩
  intro c u hu hInt hMoment
  let b:ContDiffBump c:=⟨7*R/4,15*R/8,by positivity,by linarith⟩
  let g:Plane→ℝ:=fun x=>b x*u x
  have hg:ContDiff ℝ ∞ g:=by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx:x∈ball c (2*R)
    · exact b.contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hn:x∉tsupport b:=by
        rw [b.tsupport_eq]
        exact fun h=>hx (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (by dsimp [b];linarith)))
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      simp [g,image_eq_zero_of_notMem_tsupport hy]
  have he:EqOn g u (closedBall c (7*R/4)):=by
    intro z hz
    simp [g,b.one_of_mem_closedBall (show z∈closedBall c b.rIn from hz)]
  have hder (z:Plane)(hz:z∈ball c (7*R/4)):fderiv ℝ g z=fderiv ℝ u z:=by
    have E:g=ᶠ[𝓝 z]u:=by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact he (ball_subset_closedBall hw)
    exact E.fderiv_eq
  intro x hx y hy
  by_cases hxy:x=y
  · subst y;simp
  let d:=dist x y
  have hd:0<d:=dist_pos.mpr hxy
  have hdt:d≤R/2:=by
    have hx':dist x c≤R/4:=mem_closedBall.mp hx
    have hy':dist y c≤R/4:=mem_closedBall.mp hy
    dsimp [d]
    linarith [dist_triangle x c y,dist_comm c y]
  let m:=((1/2:ℝ)•x)+((1/2:ℝ)•y)
  have hmc:dist m c≤R/4:=by
    have H: m-c=(1/2:ℝ)•(x-c)+(1/2:ℝ)•(y-c):=by dsimp [m];module
    rw [dist_eq_norm,H]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/2:ℝ)),←dist_eq_norm,←dist_eq_norm]
    linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
  have hxm:dist x m=d/2:=by
    have H:x-m=(1/2:ℝ)•(x-y):=by dsimp [m];module
    rw [dist_eq_norm,H,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/2:ℝ)),←dist_eq_norm]
    dsimp [d];ring
  have hym:dist y m=d/2:=by
    have H:y-m=(1/2:ℝ)•(y-x):=by dsimp [m];module
    rw [dist_eq_norm,H,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/2:ℝ)),←dist_eq_norm,dist_comm y x]
    dsimp [d];ring
  have hx':x∈ball m d:=mem_ball.mpr (by rw [hxm];linarith)
  have hy':y∈ball m d:=mem_ball.mpr (by rw [hym];linarith)
  have hsub:ball m (3*d)⊆ball c (7*R/4):=by
    intro z hz
    have hz':dist z m<3*d:=mem_ball.mp hz
    exact mem_ball.mpr (by linarith [dist_triangle z m c])
  have hsub2:ball m (3*d)⊆ball c (2*R):=hsub.trans (ball_subset_ball (by linarith))
  have hG:(∫ z in ball m (3*d),‖fderiv ℝ g z‖^(5:ℝ))≤M:=by
    have H:(∫ z in ball m (3*d),‖fderiv ℝ g z‖^(5:ℝ))=
        ∫ z in ball m (3*d),‖fderiv ℝ u z‖^(5:ℝ):=by
      apply setIntegral_congr_fun measurableSet_ball
      intro z hz
      change ‖fderiv ℝ g z‖^(5:ℝ)=‖fderiv ℝ u z‖^(5:ℝ)
      rw [hder z (hsub hz)]
    rw [H]
    exact (setIntegral_mono_set hInt (Eventually.of_forall fun _=>Real.rpow_nonneg (norm_nonneg _) _)
      hsub2.eventuallySubset).trans hMoment
  have Hx:=diskMean_deviation_five hd hM m g hg hG hx'
  have Hy:=diskMean_deviation_five hd hM m g hg hG hy'
  have ex:g x=u x:=he (closedBall_subset_closedBall (by linarith) hx)
  have ey:g y=u y:=he (closedBall_subset_closedBall (by linarith) hy)
  have hα:((3/5:ℝ≥0):ℝ)=3/5:=by norm_num
  rw [edist_dist,edist_dist,hα,ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num : (0:ℝ)≤3/5),
    ←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul C.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq,←ex,←ey]
  have H:|g x-g y|≤|g x-diskMean g m d|+|g y-diskMean g m d|:=by
    have J:=abs_add_le (g x-diskMean g m d) (diskMean g m d-g y)
    rw [abs_sub_comm (diskMean g m d) (g y)] at J
    convert J using 1 ; ring
  refine H.trans ((add_le_add Hx Hy).trans_eq ?_)
  change _=2*morreyFiveDeviationConstant*M^(1/5:ℝ)*d^(3/5:ℝ)
  ring

/-- Fixed-center form of the uniform estimate. -/
theorem disk_morrey_five_local {R M:ℝ}(hR:0<R)(hM:0≤M)(c:Plane):
    ∃C:ℝ≥0,∀u:Plane→ℝ,
      ContDiffOn ℝ ∞ u (ball c (2*R))→
      IntegrableOn (fun y=>‖fderiv ℝ u y‖^(5:ℝ)) (ball c (2*R))→
      (∫ y in ball c (2*R),‖fderiv ℝ u y‖^(5:ℝ))≤M→
      HolderOnWith C (3/5:ℝ≥0) u (closedBall c (R/4)):=by
  obtain ⟨C,H⟩:=disk_morrey_five_local_uniform_center hR hM
  exact ⟨C,H c⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
