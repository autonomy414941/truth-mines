module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalNormalAngle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! # Local smooth inversion of the actual wave-front coordinates

Orthogonality and nonzero longitudinal speed make the actual two
coordinate derivatives linearly independent. The normal vector
field and its smooth angle are transported by the true inverse
function, rather than being assumed in the curvature identity. -/
@[expose] public noncomputable section
open Filter Set
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open Comparison
local notation "Plane" => (ℝ × ℝ)

theorem wavefront_local_inverse {μ:ℝ}{b:Plane→ℝ}{Φ:Plane→Plane}{z:Plane}
    (reg:ContDiffAt ℝ 3 Φ z)
    (regular:planeD 0 Φ z≠0)
    (unit:conformalAreaPair μ b (Φ z) (planeD 1 Φ z) (planeD 1 Φ z)=1)
    (orth:conformalAreaPair μ b (Φ z) (planeD 0 Φ z) (planeD 1 Φ z)=0):
    ∃I:Plane→Plane,ContDiffAt ℝ 3 I (Φ z) ∧
      (∀ᶠ x in 𝓝 z,I (Φ x)=x) ∧ (∀ᶠ p in 𝓝 (Φ z),Φ (I p)=p) := by
  let L:=fderiv ℝ Φ z
  let S:=planeD 0 Φ z
  let V:=planeD 1 Φ z
  let P:=conformalAreaPair μ b (Φ z)
  have eqL(w:Plane):L w=w.1•S+w.2•V:=by
    conv_lhs=>rw [show w=w.1•planarBasis 0+w.2•planarBasis 1 by ext <;> simp [planarBasis]]
    rw [map_add,map_smul,map_smul]
    dsimp only [S,V]
    rw [planeD_eq_fderiv 0 (reg.differentiableAt (by norm_num)),planeD_eq_fderiv 1 (reg.differentiableAt (by norm_num))]
  have ort':P V S=0:=by
    change conformalAreaPair μ b (Φ z) V S=0
    rw [pair_eval]
    change conformalAreaPair μ b (Φ z) S V=0 at orth
    rw [pair_eval] at orth
    linear_combination orth
  have one:P V V=1:=unit
  have ker(w:Plane)(h:L w=0):w=0:=by
    rw [eqL] at h
    have val:=congrArg (fun q=>P V q) h
    simp only [map_add,map_smul,map_zero,ort',one,smul_eq_mul,mul_zero,zero_add,mul_one] at val
    have W2:w.2=0:=val
    rw [W2,zero_smul,add_zero] at h
    have W1:w.1=0:=(smul_eq_zero.mp h).resolve_right regular
    exact Prod.ext W1 W2
  have inj:Function.Injective L:=by
    intro x y h
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,h,sub_self]))
  let e:Plane≃L[ℝ]Plane:=(LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv
  have eq:e.toContinuousLinearMap=L:=by
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have D:HasFDerivAt Φ e.toContinuousLinearMap z:=by
    rw [eq];exact (reg.differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨reg.localInverse D (by simp),reg.to_localInverse D (by simp),?_⟩
  exact ⟨(reg.hasStrictFDerivAt' D (by simp)).eventually_left_inverse,
    (reg.hasStrictFDerivAt' D (by simp)).eventually_right_inverse⟩

/-- After local inversion the genuine time velocity is a smooth
unit optical vector field. Its local real angle is available even
when the tangent rotates around the entire initial curve. -/
theorem wavefront_actual_local_angle {μ:ℝ}(hm:μ≠0){b:Plane→ℝ}{Φ:Plane→Plane}{z:Plane}
    (reg:ContDiffAt ℝ 3 Φ z)(hb:ContDiffAt ℝ 2 b (Φ z))
    (regular:planeD 0 Φ z≠0)
    (unit:∀ᶠ x in 𝓝 z,conformalAreaPair μ b (Φ x) (planeD 1 Φ x) (planeD 1 Φ x)=1)
    (orth:conformalAreaPair μ b (Φ z) (planeD 0 Φ z) (planeD 1 Φ z)=0):
    ∃(θ:Plane→ℝ)(I:Plane→Plane),ContDiffAt ℝ 2 θ (Φ z) ∧ ContDiffAt ℝ 3 I (Φ z) ∧
      (∀ᶠ p in 𝓝 (Φ z),Φ (I p)=p) ∧
      (∀ᶠ x in 𝓝 z,I (Φ x)=x ∧
        (planeD 1 Φ x).1=normalFrame μ b θ (Φ x) 0 ∧
        (planeD 1 Φ x).2=normalFrame μ b θ (Φ x) 1) := by
  obtain ⟨I,hI,LI,RI⟩:=wavefront_local_inverse reg regular unit.self_of_nhds orth
  have Iz:I (Φ z)=z:=LI.self_of_nhds
  let W:=fun p=>planeD 1 Φ (I p)
  have d1:ContDiffAt ℝ 2 (planeD 1 Φ) z:=
    ((reg.fst.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const).prodMk
      ((reg.snd.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const)
  have hW:ContDiffAt ℝ 2 W (Φ z):=
    (show ContDiffAt ℝ 2 (planeD 1 Φ) (I (Φ z)) by rw [Iz];exact d1).comp _ (hI.of_le (by norm_num))
  have IT:Tendsto I (𝓝 (Φ z)) (𝓝 z):=by
    have k:=hI.continuousAt.tendsto
    rw [Iz] at k
    exact k
  have U:∀ᶠ p in 𝓝 (Φ z),conformalAreaPair μ b p (W p) (W p)=1 :=by
    filter_upwards [IT.eventually unit,RI] with p h e
    calc conformalAreaPair μ b p (W p) (W p) = conformalAreaPair μ b (Φ (I p)) (W p) (W p) :=
      congrArg (fun q=>conformalAreaPair μ b q (W p) (W p)) e.symm
         _ = 1 := h
  obtain ⟨θ,hθ,E⟩:=smooth_optical_normal_angle hm hb hW U
  refine ⟨θ,I,hθ,hI,RI,?_⟩
  filter_upwards [reg.continuousAt.tendsto.eventually E,LI] with x e h
  dsimp [W] at e
  rw [h] at e
  exact ⟨h,e⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
