module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.SourceMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! An outgoing private logical change at one player, at arbitrary nonzero amplitudes. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


public theorem localError_nonneg (q : ℕ) : 0 ≤ localError q :=
  mul_nonneg (Real.sqrt_nonneg _) (Interlace.chord_pos _)

public theorem private_change_verified : Claim.private_change := by
  intro α β _ _ _ _ q M E hq h
  obtain ⟨_,f,hf,ht⟩ := interlace_verified β (M.hidden E q) (M.erases h hq)
  have ha := Frame.paired hf
  have hU := M.refl_herm f
  have hs := Frame.refl_sq h.1 ha
  refine ⟨M.reflection f,hU,hs, Frame.refl_fix h.1 ha, fun _ hg => Frame.preserves_passive hf hg,?_⟩
  intro G H hp v
  obtain ⟨hG,hg,hH,hh,F,A,ρ,z,hF,hA,he,_,hz,h1,h2⟩ := hp
  obtain ⟨g,hb,hd⟩ := ht F hF
  obtain ⟨hk,hk'⟩ := Frame.preserves_parent hb hA he
  obtain ⟨hc,hc'⟩ := Frame.paired_kernels h.1 ha (Frame.paired hb)
    (Interlace.chord_pos q) (le_refl (localError q)) hd (K := fun x => A *ᵥ x = 0)
    hk hk' hz (ρ := ρ) h1 h2
  have h0 := localError_nonneg q
  have hi := SharpAngle.conjugate_bound hU hs hG hg hH hh h0 hc v
  have hj := SharpAngle.conjugate_bound hU hs hH hh hG hg h0 hc' (M.reflection f *ᵥ v)
  rw [SharpAngle.twice hs, SharpAngle.iso hU hs] at hj
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end TruthMines.Results.DistributedReadoutBarrier
