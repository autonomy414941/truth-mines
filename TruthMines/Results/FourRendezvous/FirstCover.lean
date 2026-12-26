module

public import TruthMines.Results.FourRendezvous.JointCharges
public import TruthMines.Results.FourRendezvous.ShortOmissions
public import TruthMines.Results.FourRendezvous.PowerScales

/-!
# The preliminary cover

The subquadratic triple bound supplies long omission words. A
polynomial base price suffices to find a cell surviving longer than
all these words. This also supplies linear-length omission words.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing
namespace TruthMines.Results.FourRendezvous.Cover

namespace Scale
variable {n N : ℕ} (s : Scale n N)
include s

lemma long_size : 30*n ≤ 2^22*N^57 ∧
    2*(2^31*N^57) ≤ N^62 ∧
    1024*N^63 + 2^31*N^57 + n ≤ 2048*N^63 := by
  have hn := s.size.trans (s.pow_le (by decide : 32 ≤ 57))
  have := s.absorb (by decide : 2^32 ≤ 2^60) (by decide : 57 < 62)
  have := s.pow_le (by decide : 62 ≤ 63)
  omega

lemma long_diam : 2*(2^22*N^57)+1 + 2*n*N^31 + N^62*(180*N+2) ≤ 512*N^63 := by
  have hh : 2*n*N^31 ≤ 2*N^63 := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 s.size)).trans ?_
    exact le_of_eq (by ring)
  have := s.absorb (by decide : 2^23 ≤ 2^60) (by decide : 57 < 63)
  have := s.pow_le (by decide : 62 ≤ 63)
  have := s.one (i := 63)
  rw [show N^62*(180*N+2) = 180*N^63 + 2*N^62 by ring]
  omega

lemma long_joint :
    512*N^63 + 2^31*N^57 + n + 1 + 2*n*(N^4)^2 + N^62*(180*N+2) ≤ 1024*N^63 := by
  have hh : 2*n*(N^4)^2 ≤ 2*N^40 := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 s.size)).trans ?_
    exact le_of_eq (by ring)
  have := s.absorb (by decide : 2^31 ≤ 2^60) (by decide : 57 < 63)
  have := s.size.trans (s.pow_le (by decide : 32 ≤ 63))
  have := s.pow_le (by decide : 62 ≤ 63)
  have := s.pow_le (by decide : 40 ≤ 63)
  have := s.one (i := 63)
  rw [show N^62*(180*N+2) = 180*N^63 + 2*N^62 by ring]
  omega

end Scale

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {N : ℕ}

lemma first_cover [Nonempty Q] (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (s : Scale (Fintype.card Q) N) (hf : NoFour A (2048*N^63)) :
    ∃ (F : Finset Q) (v : Q → List α), time A F ≤ 1024*N^63 ∧
      Mandatory A (2^22*N^57) F ∧
      Omits A (4*Fintype.card Q) (1024*N^63 + 2^22*N^57) v := by
  have hn : 3 ≤ Fintype.card Q := le_trans (by decide) s.four
  have hh := s.long_size
  have h₀ := s.pos
  have h₁ := s.absorb (by decide : 2^31 ≤ 2^60) (by decide : 57 < 63)
  have ht := s.size.trans (s.pow_le (by decide : 32 ≤ 57))
  obtain ⟨u,hu⟩ := long_omissions hs hc hn hf (B := 1024*N^63+2^22*N^57+4*Fintype.card Q)
    (by omega) s.mark_length
  have hu' : Omits A (2^22*N^57) (512*N^63) u := by
    intro x
    exact ⟨(hu x).1.trans (by omega),(hu.mono (show 512*N^63 ≤ _ by omega) x).2⟩
  obtain ⟨v,hv⟩ := marks_exist hs hc hn
  obtain ⟨c,hc',C,I,J⟩ := joint_control hs hf hu' hv (by positivity) s.poly_price
    (by positivity) hh.2.1 hh.2.2 s.long_diam s.long_joint
  obtain ⟨B⟩ := book_exists hc'
  have hg := TwoHorizons.estimate C B I s.large s.size hh.1 (by omega) le_rfl le_rfl
  obtain ⟨F,hF,hm⟩ := C.mandatory B (by omega) hg s.heavy_small
  obtain ⟨r,hr⟩ := short_omissions hs hc s.four hm hf (by omega) (by omega) hu
  exact ⟨F,r,J _ hF,hm,hr⟩

end TruthMines.Results.FourRendezvous.Cover
