/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticUniformRegularRadialC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticSignedRegularC1
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalRegularGlue
import Mathlib.Tactic

/-! # Uniform signed regular representatives on the whole edge

Restrict the actual radial continuous representatives to the
isometric signed section and apply the existing global gluing
theorem. The original regular fields are matched only on the
positive side, not at their totalized axis values. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual regular field in time and inward-normal coordinates. -/
def staticRegularTimeNormal (v p:E₂→ℝ)(upper:Bool)(q:OrbitPlane):ℝ:=
  cornerStaticRegularField v p upper
    (microscopicEuclidean (q.1,if upper then Real.pi/2-q.2 else q.2))

/-- Uniform radial data give both genuine global signed regular
representatives, with the same bounds and modulus on a fixed strip. -/
theorem cornerStatic_regular_uniform_signed_global_of_radial
    {ρ S W:ℝ}(hρ:0<ρ)(v p:E₂→ℝ)(K:ℝ≥0)
    (hLocal:∀t:ℝ,∀upper:Bool,
      let h:=cornerStaticRegularField v p upper∘staticEdgeOrbitChart t upper
      let u:=lift3 h
      ∃w:E₃→ℝ,
        ContDiffOn ℝ 1 w (ball (0:E₃) (2*ρ))∧
        HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ w) (closedBall (0:E₃) ρ)∧
        (∀z∈closedBall (0:E₃) ρ,‖fderiv ℝ w z‖≤W∧|w z|≤S)∧
        EqOn w u (ball (0:E₃) (2*ρ)∩{z|radialProj z≠0})∧
        (∀z∈ball (0:E₃) (2*ρ),∀z'∈ball (0:E₃) (2*ρ),
          radialPoint z=radialPoint z'→w z=w z')):
    ∃g:Bool→E₂→ℝ,∀upper:Bool,
      ContDiffOn ℝ 1 (g upper) (nativeCornerStrip (-ρ/4) (ρ/4))∧
      (∀z:E₂,|z 1|≤ρ/4→|g upper z|≤S∧‖fderiv ℝ (g upper) z‖≤W)∧
      (∀t:ℝ,partialDeriv 1 (g upper) (microscopicEuclidean (t,0))=0)∧
      (∀t:ℝ,HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ (g upper))
        (closedBall (microscopicEuclidean (t,0)) (ρ/4)))∧
      (∀z:E₂,0<z 1→g upper z=staticRegularTimeNormal v p upper (z 0,z 1)):=by
  let w:=fun (t:ℝ)(upper:Bool)=>Classical.choose (hLocal t upper)
  let J:=staticRegularSection3
  let f:=fun (upper:Bool)(t:ℝ)=>w t upper∘J
  have hJ:‖J‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    rw [one_mul]
    exact (staticRegularSection3_norm z).le
  have hMap(z:E₂)(hz:z∈closedBall (0:E₂) (ρ/2)):J z∈closedBall (0:E₃) ρ:=by
    rw [mem_closedBall,dist_zero_right] at hz ⊢
    change ‖staticRegularSection3 z‖≤ρ
    rw [staticRegularSection3_norm]
    exact hz.trans (by linarith)
  have hb:ball (0:E₃) ρ⊆ball (0:E₃) (2*ρ):=ball_subset_ball (by linarith)
  have hinp(upper:Bool)(t:ℝ):
      ContDiffOn ℝ 1 (f upper t) (ball (0:E₂) ρ)∧
      (∀z∈closedBall (0:E₂) (ρ/2),|f upper t z|≤S∧‖fderiv ℝ (f upper t) z‖≤W)∧
      HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ (f upper t)) (closedBall (0:E₂) (ρ/2))∧
      (∀z∈ball (0:E₂) ρ,0<z 0→f upper t z=staticRegularTimeNormal v p upper (t+z 1,z 0))∧
      (∀d s:ℝ,microscopicEuclidean (d,s)∈ball (0:E₂) ρ→
        f upper t (microscopicEuclidean (-d,s))=f upper t (microscopicEuclidean (d,s)))∧
      (∀s:ℝ,|s|<ρ→partialDeriv 0 (f upper t) (microscopicEuclidean (0,s))=0):=by
    let h:=cornerStaticRegularField v p upper∘staticEdgeOrbitChart t upper
    obtain ⟨hwC,hwH,hwB,hEq,hRad⟩:=Classical.choose_spec (hLocal t upper)
    have hwC':ContDiffOn ℝ 1 (w t upper) (ball (0:E₃) ρ):=hwC.mono hb
    have hwH':HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ (w t upper)) (ball (0:E₃) ρ):=
      hwH.mono ball_subset_closedBall
    have hEq':EqOn (w t upper) (lift3 h) (ball (0:E₃) ρ∩{z|radialProj z≠0}):=
      hEq.mono (inter_subset_inter hb (Subset.refl _))
    obtain ⟨hfC,hfH,hfPos,hfEven,hfD⟩:=
      signedRadialRegular_C1_holder_of_rep h (w t upper) K hwC' hwH' hEq'
        (fun z hz z' hz' eq=>hRad z (hb hz) z' (hb hz') eq)
    have hSmall:closedBall (0:E₂) (ρ/2)⊆ball (0:E₂) ρ:=
      closedBall_subset_ball (by linarith)
    refine ⟨hfC,?_,hfH.mono hSmall,?_,hfEven,hfD⟩
    · intro z hz
      have hzJ:=hMap z hz
      have hJopen:J z∈ball (0:E₃) (2*ρ):=closedBall_subset_ball (by linarith) hzJ
      have hDer:fderiv ℝ (f upper t) z=(fderiv ℝ (w t upper) (J z)).comp J:=by
        change fderiv ℝ (w t upper∘J) z=_
        rw [fderiv_comp z ((hwC.contDiffAt (isOpen_ball.mem_nhds hJopen)).differentiableAt one_ne_zero)
          J.differentiableAt,J.fderiv]
      refine ⟨(hwB _ hzJ).2,?_⟩
      rw [hDer]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hJ).trans (hwB _ hzJ).1)
    · intro z hz hd
      rw [show f upper t z=h (z 0,z 1) from hfPos z hz hd]
      simp only [h,Function.comp_apply,staticEdgeOrbitChart_coords,staticRegularTimeNormal]
  refine ⟨fun upper=>staticSignedRegularGlobal (staticRegularTimeNormal v p upper) (f upper),?_⟩
  intro upper
  exact (staticSignedRegularGlobal_C1_of_uniform_local hρ
    (staticRegularTimeNormal v p upper) (f upper) K (hinp upper)).2

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
