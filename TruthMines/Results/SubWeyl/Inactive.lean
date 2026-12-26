module

public import TruthMines.Results.SubWeyl.Cut

/-!
# Arbitrary words at places of zero limiting frequency
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology

variable {L : Scale} {f : Window}

theorem Light.flip {V : Test} (hV : ∀ {g}, Light L g → V 0 g)
    (hf : Light L f) : Flip L V 0 f := by
  obtain ⟨r,hr⟩ := hf.cut_radius
  refine ⟨fun _ => 1,_,?_,hV ((mask_light r).mul hf.hat_symbol),?_,fun h => (lt_irrefl _ h).elim⟩
  · simpa using L.size_const zero_lt_one
  · have he : outputs f (fun _ => 1) = hat f := by
      funext n x
      simp [outputs,packet,hat]
    rw [he]
    exact mask_error r hr

theorem Light.accept (w : Word) (hf : Light L f) : Accept L w 0 f := by
  induction w generalizing f with
  | start => exact hf.base 0
  | B w ih => exact ⟨hf.base 0,hf.flip (fun h => ih h)⟩
  | A w ih =>
    refine ⟨hf.base 0,hf.flip (fun h => h.base 0),?_⟩
    intro h s _ hs _
    rw [max_eq_left (by linarith : 0-s ≤ 0)]
    exact ih (hf.delta_light h)

end TruthMines.Results.SubWeyl
