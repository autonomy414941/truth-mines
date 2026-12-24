module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TangentMap
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.PatchFamily

/-!
# The parameter derivatives of point and tangent on the interior disks
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

structure Variation (P Q : Params → A) (a r : ℂ) : Prop where
  hP : AnalyticAt ℂ P 0
  hQ : AnalyticAt ℂ Q 0
  initP : P 0 = r • Z
  initQ : Q 0 = 0
  normal : HasFDerivAt Q (motion a r) 0

theorem Patches.variation {ι : Type} [Fintype ι] {h g : Germ ι} {r : ℂ} {c : ι → ℂ}
    {ε : ℝ} {X Y P Q : Pieces ι} (e : Patches c h g r ε X Y P Q) (i : ι) :
    Variation (P i) (Q i) (c i) r :=
  ⟨e.hP i,e.hQ i,e.initP i,e.initQ i,e.tangent i⟩

variable {P Q : Params → A} {a r : ℂ}

namespace Variation

variable (e : Variation P Q a r) (hr : r ≠ 0)
include e hr

theorem analytic : AnalyticAt ℂ (tangentMap P Q) 0 :=
  (analytic_read e.hP).prod ((analytic_read e.hQ).prod ((analytic_speed e.hQ).div
    (analytic_speed e.hP) (by rw [speed_initial e.hP e.initP]; exact hr)))

theorem in_disk : fderiv ℂ (tangentMap P Q) 0 (1,0) = (r,0) := by
  have h := (hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) (0:Params))
  have h' : HasDerivAt (fun z => (r*z,(0:Params))) (r,0) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul r).prodMk (hasDerivAt_const (0:ℂ) (0:Params))
  exact ((e.analytic hr).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f:=fun z : ℂ => (z,(0:Params))) 0 h).unique
    (h'.congr_of_eventuallyEq (central_tangent e.initP e.hQ e.initQ))

theorem in_parameters (v : Params) :
    (fderiv ℂ (tangentMap P Q) 0 (0,v)).2 = (v.1+v.2*a,v.2) := by
  let ι : Params →L[ℂ] Frame := (0 : Params →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ Params)
  have hd := ((e.analytic hr).differentiableAt.hasFDerivAt.comp 0 ι.hasFDerivAt).snd
  have h₀ : linearCoeff (P 0) ≠ 0 := by
    rw [e.initP,map_smul,linear_Z,smul_eq_mul,mul_one]
    exact hr
  have hp := ((linearCoeff.analyticAt _).comp e.hP).inv h₀
  have hq := (linearCoeff.hasFDerivAt.comp 0 e.normal).mul hp.differentiableAt.hasFDerivAt
  have ha := (constant.hasFDerivAt.comp 0 e.normal).prodMk hq
  have eq := hd.unique (ha.congr_of_eventuallyEq (by
    filter_upwards [speed_center e.hP,speed_center e.hQ] with b hb hc
    change (extend (Q b).val 0,speed Q (0,b) / speed P (0,b)) =
      (constant (Q b),linearCoeff (Q b) * (linearCoeff (P b))⁻¹)
    rw [at_zero,hb,hc,div_eq_mul_inv]))
  have ht := DFunLike.congr_fun eq v
  change (fderiv ℂ (tangentMap P Q) 0 (0,v)).2 =
    (constant (motion a r v),_) at ht
  rw [ht,motion_constant]
  simp [Function.comp_apply,e.initP,e.initQ,linear_Z,motion_linear]
  field_simp

end Variation

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
