module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Return
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Auxiliary

/-!
# Simultaneous ramification with no upper bound on the number of primes
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

theorem eleven (h k : ℕ) (hh : 0 < h) (e : (h : ZMod 11) = 1) :
    Spin.Ramified 11 66 (Q h k) := by
  have hu : ∃ u : ℚ_[11], u^2 = h := by
    have he : ((h : ℤ) : ZMod 11) = 1 := by simpa using e
    simpa using square_unit (p := 11) (by decide) (z := h)
      (by rw [he];exact one_ne_zero) (by rw [he];exact IsSquare.one)
  have hv : ∃ v : ℚ_[11], v^2 = ((1 + 5016*(k : ℤ) : ℤ) : ℚ_[11]) := by
    have he : ((1 + 5016*(k : ℤ) : ℤ) : ZMod 11) = 1 := by
      push_cast
      rw [show (5016 : ZMod 11) = 0 by decide]
      ring
    exact square_unit (p := 11) (by decide) (by rw [he];exact one_ne_zero)
      (by rw [he];exact IsSquare.one)
  have hf : (factor k : ZMod 11) = 1 := by
    unfold factor
    push_cast
    rw [show (12177 : ZMod 11) = 0 by decide,show (18435681 : ZMod 11) = 0 by decide]
    ring
  obtain ⟨w,hw⟩ := unit_factor hf (by decide)
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  have ha : (a k : ℚ_[11]) = 198*v^2 := by rw [hv,a];push_cast;ring
  obtain ⟨f⟩ := return_isometry h k hh hu ha hw
  obtain ⟨⟨g⟩,hd⟩ := atEleven
  exact ⟨⟨(Spin.evenEquiv f).trans g⟩,hd⟩

theorem unbounded {S : Finset ℕ} (hs : Admissible S) :
    ∃ t : ℕ, (height t : ZMod 7) = 1 ∧
    ∀ n : ℕ, let q := Q (height t) (n^2*height t); Spin.Ramified 3 (coeff (height t)) q ∧ Spin.Ramified 11 66 q ∧
              ∀ p ∈ S, ∀ [Fact (Nat.Prime p)], Spin.Ramified p (coeff (height t)) q := by
  obtain ⟨t,h₇,h₁₁,ht⟩ := hs.choose
  refine ⟨t,by simp [height_mod,h₇],fun n => ⟨three t _,eleven _ _ (height_pos t) ?_,?_⟩⟩
  · simp [height_mod,h₁₁]
  · intro p hp _
    exact auxiliary n (hs p hp).2 (ht p hp)

end Pencil

end Bend

end

end TruthMines.ElevenTwist
