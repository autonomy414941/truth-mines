module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.DiskSpace

/-!
# The compact overlap and its positive and negative parts

The two coordinates have product one quarter, so the two boundary
circles give complementary bounds without a Fourier multiplier.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def region : Set (D × D) := {x | x.1.val*x.2.val = (1:ℂ)/4}
abbrev Band := ↥region

instance : CompactSpace Band :=
  isCompact_iff_compactSpace.mp (isClosed_eq (by fun_prop : Continuous (fun x : D × D => x.1.val*x.2.val))
    (continuous_const (y := (1:ℂ)/4))).isCompact

def left : C(Band,D) := ⟨fun x => x.val.1,by fun_prop⟩
def right : C(Band,D) := ⟨fun x => x.val.2,by fun_prop⟩
def p : C(Band,ℂ) := coord.comp left
def q : C(Band,ℂ) := coord.comp right

theorem relation (x : Band) : p x * q x = (1:ℂ)/4 := x.property

def paired (z : D) (hz : ‖z.val‖ = 1) : D :=
  ⟨(4*z.val)⁻¹,by
    simp only [mem_closedBall_iff_norm,sub_zero,norm_inv,norm_mul,hz,mul_one]
    norm_num⟩

theorem paired_norm (z : D) (hz : ‖z.val‖ = 1) :
    ‖(paired z hz).val‖ = 1/4 := by
  simp [paired,hz,one_div]

theorem paired_mul (z : D) (hz : ‖z.val‖ = 1) : z.val * (paired z hz).val = 1/4 := by
  have ne : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  simp only [paired]
  field_simp

def outerPoint (z : D) (hz : ‖z.val‖ = 1) : Band := ⟨(z,paired z hz),paired_mul z hz⟩

def innerPoint (z : D) (hz : ‖z.val‖ = 1) : Band :=
  ⟨(paired z hz,z),(mul_comm _ _).trans (paired_mul z hz)⟩

def atLeft : A →L[ℂ] C(Band,ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ left).comp A.toSubmodule.subtypeL

def atRight : A →L[ℂ] C(Band,ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ right).comp A.toSubmodule.subtypeL

def join : A × A →L[ℂ] C(Band,ℂ) where
  toFun x := atLeft x.1 + q * atRight x.2
  map_add' x y := by simp [mul_add]; abel
  map_smul' c x := by simp [smul_add]
  cont := by fun_prop

theorem join_val (f g : A) (x : Band) :
    join (f,g) x = f.val (left x) + q x * g.val (right x) := rfl

theorem outer_bound (f g : A) : ‖f‖ ≤ ‖join (f,g)‖ + (1/4)*‖g‖ := by
  apply disk_norm _ (by positivity)
  intro z hz
  let x := outerPoint z hz
  have hx := (join (f,g)).norm_coe_le_norm x
  rw [join_val] at hx
  have ht := norm_sub_le (f.val z + q x * g.val (right x)) (q x * g.val (right x))
  rw [add_sub_cancel_right,norm_mul,show ‖q x‖ = 1/4 from paired_norm z hz] at ht
  exact ht.trans (add_le_add hx
    (mul_le_mul_of_nonneg_left (g.val.norm_coe_le_norm _) (by norm_num)))

theorem inner_bound (f g : A) : ‖g‖ ≤ ‖join (f,g)‖ + ‖f‖ := by
  apply disk_norm _ (by positivity)
  intro z hz
  let x := innerPoint z hz
  have hx := (join (f,g)).norm_coe_le_norm x
  rw [join_val] at hx
  have ht := norm_sub_le (f.val (left x) + q x * g.val z) (f.val (left x))
  rw [add_sub_cancel_left,norm_mul,show ‖q x‖ = 1 from hz,one_mul] at ht
  exact ht.trans (add_le_add hx (f.val.norm_coe_le_norm _))

theorem join_lower : AntilipschitzWith 3 join := by
  apply join.antilipschitz_of_bound
  rintro ⟨f,g⟩
  rw [Prod.norm_def]
  push_cast
  exact max_le (by linarith [outer_bound f g,inner_bound f g,norm_nonneg (join (f,g))])
    (by linarith [outer_bound f g,inner_bound f g,norm_nonneg (join (f,g))])

theorem join_closed : IsClosed (Set.range join) := join_lower.isClosed_range join.uniformContinuous

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
