module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.SeamSolution

/-!
# Recovering chart values from the matching equations
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

theorem project_pair {x y w : L} (hw : polar w = 0)
    (h : x + negative (y - x) = w) :
    regular x = regular w ∧ polar y = 0 := by
  have ha := congrArg regular h
  have hb := congrArg polar h
  simp only [map_add,reg_negative,add_zero] at ha
  simp only [map_add,pol_negative,map_sub,hw] at hb
  exact ⟨ha,by rwa [add_comm,sub_add_cancel] at hb⟩

variable {H G : L × L → L} {r b : ℂ} {x : L × L}

theorem split_match (he : matching H G x = dataAt r b) :
    regular x.1 = r • Z ∧ polar (H x) = 0 ∧ regular (x.1*x.2) = b • (1:A) ∧
      polar (G x) = 0 := by
  have hb : polar (b • (1:L)) = 0 := by rw [← inc_one,map_smul,pol_inc,smul_zero]
  have hb' : regular (b • (1:L)) = b • (1:A) := by rw [← inc_one,map_smul,reg_inc]
  obtain ⟨h₁,h₂⟩ := project_pair (x := x.1) (y := H x) (polar_ring r) (congrArg Prod.fst he)
  obtain ⟨h₃,h₄⟩ := project_pair (x := x.1*x.2) (y := G x) hb (congrArg Prod.snd he)
  exact ⟨h₁.trans (regular_ring r),h₂,h₃.trans hb',h₄⟩

def outerT (r : ℂ) (X : A) (k : Band) := r * p k + q k * X.val (right k)
def outerD (b : ℂ) (Y : A) (k : Band) := b + q k * Y.val (right k)

theorem matching_values (he : matching H G x = dataAt r b) (k : Band) :
    ev L k x.1 = outerT r (polar x.1) k ∧
    ev L k x.1 * ev L k x.2 = outerD b (polar (x.1*x.2)) k ∧
    ev L k (H x) = (regular (H x)).val (left k) ∧
    ev L k (G x) = (regular (G x)).val (left k) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := split_match he
  have et := on_band x.1 k
  have ed := on_band (x.1*x.2) k
  have ep := on_band (H x) k
  have eq := on_band (G x) k
  rw [h₁] at et
  rw [h₃] at ed
  simp only [h₂,h₄,ZeroMemClass.coe_zero,ContinuousMap.zero_apply,mul_zero,add_zero] at ep eq
  exact ⟨et,by simpa [outerD,ev] using! ed,ep,eq⟩

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
