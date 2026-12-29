module

public import TruthMines.Results.NullFaceAttachment.Statement
import TruthMines.Results.NullFaceAttachment.Spacetime
import TruthMines.Results.NullFaceAttachment.PulseTarget
import TruthMines.Results.NullFaceAttachment.PulseEnergy

namespace TruthMines.Results.NullFaceAttachment

open TruthMines.Results.WeakNullPatchEnergy

public theorem null_face_in_spacetime : Claim.null_face_in_spacetime :=
  Atlas.attachment

public theorem null_face_attachment : Claim.null_face_attachment := by
  refine ⟨fun _ _ _ _ hC hg ht h =>
    ⟨geometry hC hg ht h,patch_energy hC ht h⟩,?_⟩
  have ha := Concentration.admissible
  obtain ⟨hr,_,_,D,_,hD,_,_,_,hb,_⟩ := id ha
  exact ⟨Concentration.pulse,Pulse.Y,Pulse.M,max 10 D,hD.trans (le_max_right _ _),
    optical_mono (Longitudinal.bounds hr hb) (zero_lt_one.trans_le hD) (le_max_right _ _),
    target_mono Pulse.control (by norm_num) (le_max_left _ _),Pulse.attached,ha,Pulse.first,
    fun _ _ => ⟨rfl,rfl⟩,Concentration.finite_rays,Concentration.infinite_patch,Pulse.obstruction⟩

end TruthMines.Results.NullFaceAttachment
