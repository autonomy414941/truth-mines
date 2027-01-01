/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEvenPotential
public import TruthMines.Results.KerrDeSitterUniqueness.NativeScalarWeakConductivityUnweighting
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticRegularRadialC1
import all TruthMines.Core.Analysis.EllipticRegularity.InteriorH2Regularity
import Mathlib.Tactic

/-! # Actual C² regularity of the radial regular field

The genuine four-dimensional density lift restricts to the
three-dimensional lift by a linear isometric section. The original
weighted weak equation transfers to the continuous C¹ representative,
using the actual almost-everywhere value and derivative equalities and
the genuine folded potential. Positive conductivity can then be removed.
The ordinary weak source is Hölder, and the interior Schauder theorem
gives a bounded C² Hölder extension agreeing with the original field
off the axis. No original totalized axis value or evenness of the
conformal extension is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.DivergenceEllipticOp
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Genuine linear embedding of the three-dimensional radial lift
into the four-dimensional lift, preserving the radial/time pair. -/
def staticDensitySection34:E₃→L[ℝ]E₄:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,z 1,0,z 2]
    map_add':=by intro x y;ext i;fin_cases i <;> simp
    map_smul':=by intro a z;ext i;fin_cases i <;> simp}:E₃→ₗ[ℝ]E₄).toContinuousLinearMap

theorem staticDensitySection34_norm (z:E₃):‖staticDensitySection34 z‖=‖z‖:=by
  have E:‖staticDensitySection34 z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_three]
    simp [staticDensitySection34,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (staticDensitySection34 z),norm_nonneg z]

theorem staticDensitySection34_radialPoint (z:E₃):
    radialPoint4 (staticDensitySection34 z)=radialPoint z:=by
  apply Prod.ext
  · change ‖radialProj4 (staticDensitySection34 z)‖=‖radialProj z‖
    have E:=radialNorm4_sq (staticDensitySection34 z)
    have H:‖radialProj4 (staticDensitySection34 z)‖^2=‖radialProj z‖^2:=by
      rw [E,radialNorm_sq]
      simp [staticDensitySection34]
    nlinarith [H,norm_nonneg (radialProj4 (staticDensitySection34 z)),norm_nonneg (radialProj z)]
  · rfl

theorem staticDensitySection34_lift (g:OrbitPlane→ℝ):lift3 g=(lift4 g)∘staticDensitySection34:=by
  funext z
  change g (radialPoint z)=g (radialPoint4 (staticDensitySection34 z))
  rw [staticDensitySection34_radialPoint]

private theorem static_radial_holder_from_dist {E A:Type*}[PseudoMetricSpace E][PseudoMetricSpace A]
    {K:Set E}{u:E→A}{C α:ℝ≥0}
    (h:∀x∈K,∀y∈K,dist (u x) (u y)≤(C:ℝ)*(dist x y)^(α:ℝ)):
    HolderOnWith C α u K:=by
  intro x hx y hy
  rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ←ENNReal.coe_mul,ENNReal.coe_le_coe]
  exact_mod_cast h x hx y hy

private theorem staticDensity_lift3_C1_holder_from_lift4 {R:ℝ}(hR:0<R)
    (g:OrbitPlane→ℝ){H:ℝ≥0}
    (h4:ContDiffOn ℝ 1 (lift4 g) (ball (0:E₄) (2*R)))
    (hH:HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ (lift4 g)) (closedBall (0:E₄) (3*R/2))):
    ContDiffOn ℝ 1 (lift3 g) (ball (0:E₃) (2*R))∧
    HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ (lift3 g)) (closedBall (0:E₃) (3*R/2)):=by
  let J:=staticDensitySection34
  have hJ:‖J‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z;rw [one_mul,staticDensitySection34_norm]
  have hdist(x y:E₃):dist (J x) (J y)=dist x y:=by
    rw [dist_eq_norm,dist_eq_norm,←map_sub,staticDensitySection34_norm]
  have hU:MapsTo J (ball (0:E₃) (2*R)) (ball (0:E₄) (2*R)):=by
    intro z hz
    change dist (J z) 0<2*R
    rw [←map_zero J,hdist]
    exact hz
  have hK:MapsTo J (closedBall (0:E₃) (3*R/2)) (closedBall (0:E₄) (3*R/2)):=by
    intro z hz
    change dist (J z) 0≤3*R/2
    rw [←map_zero J,hdist]
    exact hz
  have hD(z:E₃)(hz:z∈ball (0:E₃) (2*R)):
      fderiv ℝ (lift3 g) z=(fderiv ℝ (lift4 g) (J z)).comp J:=by
    rw [staticDensitySection34_lift,fderiv_comp z
      ((h4.contDiffAt (isOpen_ball.mem_nhds (hU hz))).differentiableAt one_ne_zero)
      J.differentiableAt,J.fderiv]
  have hsub:closedBall (0:E₃) (3*R/2)⊆ball (0:E₃) (2*R):=
    closedBall_subset_ball (by linarith)
  refine ⟨?_,?_⟩
  · rw [staticDensitySection34_lift]
    exact h4.comp J.contDiff.contDiffOn hU
  · apply static_radial_holder_from_dist
    intro x hx y hy
    have HH:=hH.dist_le (hK hx) (hK hy)
    rw [hdist,dist_eq_norm] at HH
    rw [dist_eq_norm,hD x (hsub hx),hD y (hsub hy),
      show ((fderiv ℝ (lift4 g) (J x)).comp J)-((fderiv ℝ (lift4 g) (J y)).comp J)=
        (fderiv ℝ (lift4 g) (J x)-fderiv ℝ (lift4 g) (J y)).comp J by ext z;rfl]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hJ).trans HH)

private theorem static_lift3_holder_downgrade {R:ℝ}(hsmall:3*R≤1)
    {E:Type*}[PseudoMetricSpace E]{u:E₃→E}{K:ℝ≥0}
    (h:HolderOnWith K (4/5:ℝ≥0) u (closedBall (0:E₃) (3*R/2))):
    HolderOnWith K (1/3:ℝ≥0) u (closedBall (0:E₃) (3*R/2)):=by
  apply static_radial_holder_from_dist
  intro x hx y hy
  by_cases H:x=y
  · subst y;simp
  have Hxy:dist x y≤1:=by
    have hx':dist x 0≤3*R/2:=hx
    have hy':dist y 0≤3*R/2:=hy
    linarith [dist_triangle x 0 y,dist_comm (0:E₃) y]
  exact (h.dist_le hx hy).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr H) Hxy (by norm_num)) K.coe_nonneg)

private theorem static_control_inv {K:Set E₃}{g:E₃→ℝ}{m:ℝ}
    (hm:0<m)(hfloor:∀x∈K,m≤g x)(h:LocalControl (1/3:ℝ≥0) K g):
    LocalControl (1/3:ℝ≥0) K (fun x=>(g x)⁻¹):=by
  obtain ⟨C,hC,hB,hH⟩:=h
  let D:=m⁻¹+C/(m*m)
  have hD:0≤D:=by dsimp [D];positivity
  refine ⟨D,hD,?_,?_⟩
  · intro x hx
    have hp:0<g x:=hm.trans_le (hfloor x hx)
    rw [abs_of_pos (inv_pos.mpr hp)]
    have H: (g x)⁻¹≤m⁻¹:=(inv_le_inv₀ hp hm).mpr (hfloor x hx)
    exact H.trans (le_add_of_nonneg_right (div_nonneg hC (mul_nonneg hm.le hm.le)))
  · intro x hx y hy
    have hx0:=hm.trans_le (hfloor x hx)
    have hy0:=hm.trans_le (hfloor y hy)
    have hden: m*m≤g x*g y:=mul_le_mul (hfloor x hx) (hfloor y hy) hm.le hx0.le
    rw [show (g x)⁻¹-(g y)⁻¹=(g y-g x)/(g x*g y) by field_simp [hx0.ne',hy0.ne'],
      abs_div,abs_of_pos (mul_pos hx0 hy0),abs_sub_comm]
    calc
      _≤(C*(dist x y)^((1/3:ℝ≥0):ℝ))/(g x*g y):=
        div_le_div_of_nonneg_right (hH x hx y hy) (mul_nonneg hx0.le hy0.le)
      _≤(C*(dist x y)^((1/3:ℝ≥0):ℝ))/(m*m):=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hm hm) hden
      _=(C/(m*m))*(dist x y)^((1/3:ℝ≥0):ℝ):=by ring
      _≤D*(dist x y)^((1/3:ℝ≥0):ℝ):=mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (inv_nonneg.mpr hm.le)) (Real.rpow_nonneg dist_nonneg _)

private theorem static_radial_source_holder {R m L:ℝ}(hR:0<R)(hsmall:3*R≤1)(hm:0<m)(hL:0≤L)
    (a w Q:E₃→ℝ){A H:ℝ≥0}
    (ha:ContDiffOn ℝ 1 a (ball (0:E₃) (2*R)))
    (hw:ContDiffOn ℝ 1 w (ball (0:E₃) (2*R)))
    (hfloor:∀z∈ball (0:E₃) (2*R),m≤a z)
    (hA:HolderOnWith A (1/3:ℝ≥0) (fderiv ℝ a) (closedBall (0:E₃) (3*R/2)))
    (hH:HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ w) (closedBall (0:E₃) (3*R/2)))
    (hQ:∀x∈closedBall (0:E₃) (2*R),∀y∈closedBall (0:E₃) (2*R),
      |Q x-Q y|≤L*dist x y):
    ∃C:ℝ≥0,HolderOnWith C (1/3:ℝ≥0)
      (fun z=> -Q z/2-∑i:Fin 3,partialDeriv i a z*partialDeriv i w z/a z)
      (closedBall (0:E₃) (3*R/2)):=by
  let K:=closedBall (0:E₃) (3*R/2)
  have hK:IsCompact K:=isCompact_closedBall _ _
  have hKU:K⊆ball (0:E₃) (2*R):=closedBall_subset_ball (by linarith)
  have hK2:K⊆closedBall (0:E₃) (2*R):=closedBall_subset_closedBall (by linarith)
  obtain ⟨ae,hae,hEa⟩:=exists_C1_disk_extension (by positivity:0<7*R/4) (by linarith:7*R/4<2*R) ha
  obtain ⟨we,hwe,hEw⟩:=exists_C1_disk_extension (by positivity:0<7*R/4) (by linarith:7*R/4<2*R) hw
  have hAE(z:E₃)(hz:z∈K):fderiv ℝ ae z=fderiv ℝ a z:=by
    have H:ae=ᶠ[𝓝 z]a:=hEa.eventuallyEq_of_mem
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith:3*R/2<7*R/4) hz)) ball_subset_closedBall)
    exact H.fderiv_eq
  have hWE(z:E₃)(hz:z∈K):fderiv ℝ we z=fderiv ℝ w z:=by
    have H:we=ᶠ[𝓝 z]w:=hEw.eventuallyEq_of_mem
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith:3*R/2<7*R/4) hz)) ball_subset_closedBall)
    exact H.fderiv_eq
  have hAa:HolderOnWith A (1/3:ℝ≥0) (fderiv ℝ ae) K:=by
    intro x hx y hy
    rw [hAE x hx,hAE y hy]
    exact hA x hx y hy
  have hHw:HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ we) K:=by
    intro x hx y hy
    rw [hWE x hx,hWE y hy]
    exact hH x hx y hy
  have hca:LocalControl (1/3:ℝ≥0) K a:=by
    obtain ⟨C,hC,hB,hD⟩:=control_C1 (α:=(1/3:ℝ≥0)) (by exact_mod_cast (show (1:ℝ)/3≤1 by norm_num)) (0:E₃) (3*R/2) hae
    refine ⟨C,hC,fun z hz=>?_,fun x hx y hy=>?_⟩
    · rw [←hEa (closedBall_subset_closedBall (by linarith:3*R/2≤7*R/4) hz)]
      exact hB z hz
    · rw [←hEa (closedBall_subset_closedBall (by linarith:3*R/2≤7*R/4) hx),
        ←hEa (closedBall_subset_closedBall (by linarith:3*R/2≤7*R/4) hy)]
      exact hD x hx y hy
  have hci:=static_control_inv hm (fun z hz=>hfloor z (hKU hz)) hca
  have hPa(i:Fin 3):LocalControl (1/3:ℝ≥0) K (partialDeriv i a):=by
    obtain ⟨C,hC,hB,hD⟩:=control_partial hK hae hAa i
    refine ⟨C,hC,fun z hz=>?_,fun x hx y hy=>?_⟩
    · unfold partialDeriv
      rw [←hAE z hz];exact hB z hz
    · unfold partialDeriv
      rw [←hAE x hx,←hAE y hy];exact hD x hx y hy
  have hPw(i:Fin 3):LocalControl (1/3:ℝ≥0) K (partialDeriv i w):=by
    obtain ⟨C,hC,hB,hD⟩:=control_partial hK hwe hHw i
    refine ⟨C,hC,fun z hz=>?_,fun x hx y hy=>?_⟩
    · unfold partialDeriv
      rw [←hWE z hz];exact hB z hz
    · unfold partialDeriv
      rw [←hWE x hx,←hWE y hy];exact hD x hx y hy
  let L0:ℝ≥0:=⟨L,hL⟩
  have hQH:HolderOnWith L0 (1/3:ℝ≥0) Q K:=by
    apply static_radial_holder_from_dist
    intro x hx y hy
    by_cases Hxy:x=y
    · subst y;simp
    have hxy:dist x y≤1:=by
      have hx':dist x 0≤3*R/2:=hx
      have hy':dist y 0≤3*R/2:=hy
      linarith [dist_triangle x 0 y,dist_comm (0:E₃) y]
    rw [Real.dist_eq]
    have HH:dist x y≤(dist x y)^((1/3:ℝ≥0):ℝ):=by
      calc
        dist x y=(dist x y)^(1:ℝ):=(Real.rpow_one _).symm
        _≤_:=Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr Hxy) hxy (by norm_num)
    exact (hQ x (hK2 hx) y (hK2 hy)).trans (mul_le_mul_of_nonneg_left HH hL)
  have hQc:=control_holder (by norm_num:0<(1/3:ℝ≥0)) hK hQH
  have hfirst:LocalControl (1/3:ℝ≥0) K (fun z=> -Q z/2):=by
    have HH:=control_mul (control_const (1/3:ℝ≥0) K (-1/2)) hQc
    convert HH using 1
    funext z;ring
  have hterm(i:Fin 3):LocalControl (1/3:ℝ≥0) K
      (fun z=>partialDeriv i a z*partialDeriv i w z/a z):=by
    simpa only [div_eq_mul_inv] using control_mul (control_mul (hPa i) (hPw i)) hci
  have hsum:LocalControl (1/3:ℝ≥0) K
      (fun z=>∑i:Fin 3,partialDeriv i a z*partialDeriv i w z/a z):=by
    simpa only [Fin.sum_univ_three] using control_add (control_add (hterm 0) (hterm 1)) (hterm 2)
  obtain ⟨C,hC,_,hHC⟩:=control_sub hfirst hsum
  refine ⟨⟨C,hC⟩,?_⟩
  apply static_radial_holder_from_dist
  intro x hx y hy
  rw [Real.dist_eq]
  exact hHC x hx y hy

/-- Transfer the genuine native weak equation to the actual C¹
representative and the new forcing by explicit almost-everywhere data. -/
private theorem static_radial_weak_transfer {Z B:Set E₃}(hZ:IsOpen Z)(hB:IsOpen B)(hBZ:B⊆Z)
    (a u w F Fnew:E₃→ℝ)
    (hsol:(scalarConductivityOperator a).IsWeakSolutionWithGradOn Z F u (fun i=>partialDeriv i u))
    (huw:w=ᵐ[volume.restrict B]u)(hF:F=ᵐ[volume.restrict B]Fnew):
    (scalarConductivityOperator a).IsWeakSolutionWithGradOn B Fnew w (fun i=>partialDeriv i u):=by
  have H:=isWeakSolutionWithGradOn_mono_open hZ hB hBZ hsol
  have h1:HasH1GradOn B w (fun i=>partialDeriv i u):=by
    refine ⟨(memLp_congr_ae huw).mpr H.1.1,fun i=>⟨(H.1.2 i).1,?_⟩⟩
    exact (H.1.2 i).2.congr huw.symm (EventuallyEq.rfl)
  refine ⟨h1,fun φ hφ=>?_⟩
  have E:(scalarConductivityOperator a).bilinearIntegrand w (fun i=>partialDeriv i u) φ
      (fun j=>partialDeriv j φ)=
    (scalarConductivityOperator a).bilinearIntegrand u (fun i=>partialDeriv i u) φ
      (fun j=>partialDeriv j φ):=by
    funext z
    unfold scalarConductivityOperator DivergenceEllipticOp.bilinearIntegrand
    simp
  have HF:(fun z=>F z*φ z)=ᵐ[volume.restrict B](fun z=>Fnew z*φ z):=
    hF.mono fun z hz=>by change F z*φ z=Fnew z*φ z;rw [hz]
  have HH:=H.2 φ hφ
  refine ⟨?_,HH.2.1.congr HF,?_⟩
  · rw [E];exact HH.1
  · unfold DivergenceEllipticOp.bilinearFormOn at HH ⊢
    rw [E,←integral_congr_ae HF]
    exact HH.2.2

/-- The actual regular-field radial representative becomes C² Hölder on
a smaller true ball once the folded potential and the actual C¹ radial
density are known. All inputs are the literal preceding weak and C¹
data. Equality with the old totalized function is only asserted away
from the null radial axis. -/
theorem staticCorner_regular_radial_C2_holder
    {r R width m Λ Dstar M W:ℝ}(hr:0<r)(hR:0<R)(hRr:2*R≤r/2)(hsmall:3*R≤1)
    (hwidth:0<width)(hwidthR:4*(2*R)≤width/4)
    (hm:0<m)(hΛ:0<Λ)(hD:0<Dstar)(hM:0≤M)(hW:0≤W)
    (v p σ Sconf:E₂→ℝ)(t:ℝ)(upper:Bool)
    (hS:ContDiffOn ℝ 1 Sconf (nativeCornerStrip (-width/2) (width/2)))
    (hB:∀z:E₂,|z 1|≤width/4→|Sconf z|≤M∧‖fderiv ℝ Sconf z‖≤W)
    (he:∀z∈nativeCornerStrip 0 (width/2),
      Sconf z=σ (polarAffine 0 (cornerNormalOffset upper) upper z))
    (w:E₃→ℝ)(A H:ℝ≥0):
    let gp:=staticEdgeCoefficient v t upper
    let u:=lift3 (cornerStaticRegularField v p upper∘staticEdgeOrbitChart t upper)
    let Qe:=cornerStaticPotential Λ Dstar σ∘staticEdgeOrbitChart t upper
    let F:=lift3 (fun q=>gp q*Qe q/2)
    let g:=lift3 gp
    let Q:=staticCornerEvenPotential3 Λ Dstar t Sconf
    let Z:=radialOpenCylinder r (-r) r
    let B:=ball (0:E₃) (2*R)
    ContDiffOn ℝ 1 (lift4 gp) (ball (0:E₄) (2*R))→
    HolderOnWith A (4/5:ℝ≥0) (fderiv ℝ (lift4 gp)) (closedBall (0:E₄) (3*R/2))→
    (∀z∈Z,m≤g z)→
    (scalarConductivityOperator g).IsWeakSolutionWithGradOn Z F u (fun i=>partialDeriv i u)→
    w=ᵐ[volume.restrict B]u→
    (∀i,partialDeriv i u=ᵐ[volume.restrict B]partialDeriv i w)→
    ContDiffOn ℝ 1 w B→
    HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ w) (closedBall (0:E₃) (3*R/2))→
    EqOn w u (B∩{z|radialProj z≠0})→
    (∀z∈B,∀z'∈B,radialPoint z=radialPoint z'→w z=w z')→
    ∃U:BoundedHolder E₃ ℝ 2 (1/3:ℝ≥0),
      EqOn (U:E₃→ℝ) w (ball (0:E₃) R)∧
      EqOn (U:E₃→ℝ) u (ball (0:E₃) R∩{z|radialProj z≠0})∧
      (∀z∈ball (0:E₃) R,∀z'∈ball (0:E₃) R,radialPoint z=radialPoint z'→U z=U z')∧
      ∀z∈ball (0:E₃) R,Laplacian.laplacian (U:E₃→ℝ) z=
        -Q z/2-∑i:Fin 3,partialDeriv i g z*partialDeriv i (U:E₃→ℝ) z/g z:=by
  intro gp u Qe F g Q Z B h4 h4H hfloor hsol hAE huD hw hwH heq hrad
  have hBZ:B⊆Z:= (ball_subset_ball hRr).trans (staticEdge_ball_in_cylinder hr)
  obtain ⟨hg,hgH⟩:=staticDensity_lift3_C1_holder_from_lift4 hR gp h4 h4H
  have hgH':HolderOnWith A (1/3:ℝ≥0) (fderiv ℝ g) (closedBall (0:E₃) (3*R/2)):=
    static_lift3_holder_downgrade hsmall hgH
  have hgb(z:E₃)(hz:z∈B):m≤g z:=hfloor z (hBZ hz)
  have hQ:=staticCornerEvenPotential_radial_bounds hΛ hD hwidth (by positivity:0<2*R)
    hwidthR hM hW Sconf hS hB t
  let L:=16*Λ*Dstar*Real.exp (2*M)*W
  have hL:0≤L:=by dsimp [L];positivity
  have hQlip:∀x∈closedBall (0:E₃) (2*R),∀y∈closedBall (0:E₃) (2*R),
      |Q x-Q y|≤L*dist x y:=hQ.2.1
  let Fnew(z:E₃):=g z*Q z/2
  have hFAE:F=ᵐ[volume.restrict B]Fnew:=
    (staticCornerEvenPotential_radial_source_ae (by positivity:0<2*R)
      (by linarith:2*R≤width/2) v σ Sconf t upper he).1
  have hsol' :=static_radial_weak_transfer (radialOpenCylinder_open r (-r) r)
    isOpen_ball hBZ g u w F Fnew hsol hAE hFAE
  have hFK:HolderOnWith (⟨L,hL⟩:ℝ≥0) 1 Q (closedBall (0:E₃) (2*R)):=by
    apply static_radial_holder_from_dist
    intro x hx y hy
    change dist (Q x) (Q y)≤L*(dist x y)^(1:ℝ)
    rw [Real.dist_eq,Real.rpow_one]
    exact hQlip x hx y hy
  have hFc:ContinuousOn Fnew B:=(hg.continuousOn.mul
    ((hFK.continuousOn (by norm_num)).mono ball_subset_closedBall)).div_const 2
  have hF:LocallyIntegrableOn Fnew B volume:=hFc.locallyIntegrableOn isOpen_ball.measurableSet
  have hweak0:=scalar_conductivity_weak_poisson isOpen_ball g w Fnew hg hw
    (fun z hz=>hm.trans_le (hgb z hz)) hF (fun i=>partialDeriv i u) huD hsol'
  let f(z:E₃):= -Q z/2-∑i:Fin 3,partialDeriv i g z*partialDeriv i w z/g z
  have hweak(φ:E₃→ℝ)(hφ:IsSmoothTestOn B φ):
      (∫z,w z*Laplacian.laplacian φ z)=∫z,f z*φ z:=by
    rw [hweak0 φ hφ]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz:z∈B
    · dsimp [f,Fnew]
      field_simp [(hm.trans_le (hgb z hz)).ne']
    · rw [hφ.eq_zero_of_notMem hz,mul_zero,mul_zero]
  obtain ⟨C,hC⟩:=static_radial_source_holder hR hsmall hm hL g w Q hg hw hgb hgH' hwH hQlip
  obtain ⟨U,hU,hEq⟩:=euclidean_local_weak_poisson_schauder (n:=3) (by norm_num)
    (α:=(1/3:ℝ≥0)) (by norm_num) (by norm_num) hR (0:E₃) w f hw hC hwH hweak
  have hsub:ball (0:E₃) R⊆B:=ball_subset_ball (by linarith)
  refine ⟨U,hU,?_,?_,?_⟩
  · intro z hz
    rw [hU hz.1,heq ⟨hsub hz.1,hz.2⟩]
  · intro z hz z' hz' hp
    rw [hU hz,hU hz',hrad z (hsub hz) z' (hsub hz') hp]
  · intro z hz
    have hUd:(U:E₃→ℝ)=ᶠ[𝓝 z]w:=hU.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hd(i:Fin 3):partialDeriv i (U:E₃→ℝ) z=partialDeriv i w z:=by
      unfold partialDeriv
      rw [hUd.fderiv_eq]
    rw [hEq z hz]
    simp [f,hd]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
