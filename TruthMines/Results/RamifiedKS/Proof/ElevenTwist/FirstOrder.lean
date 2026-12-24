module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.AffineMode
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.JointValue

/-!
# Reading the first two Taylor coefficients of the normal variations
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

abbrev Frame := ℂ × Params

def linearCoeff : A →L[ℂ] ℂ := constant.comp shift

theorem at_zero (x : A) : extend x.val 0 = constant x := by
  unfold extend
  rw [separate_value x,clip_val (mem_closedBall_self zero_le_one),zero_mul,add_zero]
  rfl

theorem first_at_zero (x : A) : HasDerivAt (extend x.val) (linearCoeff x) 0 := by
  have ha : AnalyticAt ℂ (extend (shift x).val) 0 :=
    (analytic_evaluation (shift x)).comp (f:=fun z => (z,shift x))
      (analyticAt_id.prod analyticAt_const)
  have hd := (hasDerivAt_const (0:ℂ) (constant x)).add
    ((hasDerivAt_id' 0).mul ha.differentiableAt.hasDerivAt)
  simp only [one_mul,at_zero,zero_mul,add_zero,zero_add] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [closedBall_mem_nhds (0:ℂ) one_pos] with z hz
  change x.val (clip z) = constant x + z * (shift x).val (clip z)
  rw [separate_value x,clip_val hz]
  rfl

theorem constant_one : constant 1 = 1 := (at_zero _).symm

theorem separate_Z : separate Z = (0,1) := by
  have he : assembleA (0,1) = Z := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    change Seam.assemble (0,1) z = z.val
    rw [Seam.assembled]
    change 0 + z.val*1 = z.val
    ring
  rw [← he]
  exact separate.apply_symm_apply _

theorem linear_one : linearCoeff 1 = 0 := by
  exact (first_at_zero _).unique (hasDerivAt_const (0:ℂ) (1:ℂ))

theorem linear_Z : linearCoeff Z = 1 := by
  change constant (separate Z).2 = _
  rw [separate_Z]
  exact constant_one

theorem constant_Z : constant Z = 0 := congrArg Prod.fst separate_Z

theorem motion_constant (a r : ℂ) (v : Params) :
    constant (motion a r v) = v.1+v.2*a := by
  change constant ((v.1+v.2*a) • (1:A) + v.2 • (r • Z)) = _
  simp [constant_one,constant_Z]

theorem motion_linear (a r : ℂ) (v : Params) :
    linearCoeff (motion a r v) = v.2*r := by
  change linearCoeff ((v.1+v.2*a) • (1:A) + v.2 • (r • Z)) = _
  simp [linear_one,linear_Z]

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
