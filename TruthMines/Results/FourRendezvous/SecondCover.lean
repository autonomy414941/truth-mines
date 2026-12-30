module

public import TruthMines.Results.FourRendezvous.FirstCover
public import TruthMines.Results.FourRendezvous.Deadlines

/-!
# A mandatory set with short joint merging time

Repeat the joint price construction with short omissions. The new
set is initially known to be mandatory for a shorter interval. Its
merging time is small enough that the first mandatory set recognizes
it as a preimage, restoring a long interval of protection.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Core.Automata.SubsetReset
namespace TruthMines.Results.FourRendezvous.Cover

namespace Scale
variable {n N : ℕ} (s : Scale n N)
include s

lemma short_size : 2*(3000*N^50) ≤ 512*N^55 ∧
    2^19*N^56 + 3000*N^50 + n ≤ 2048*N^63 := by
  have := s.absorb (by decide : 6000 ≤ 2^60) (by decide : 50 < 55)
  have := s.absorb (by decide : 2^19 ≤ 2^60) (by decide : 56 < 63)
  have := s.size.trans (s.pow_le (by decide : 32 ≤ 50))
  have := s.pow_le (by decide : 55 ≤ 63)
  omega

lemma short_diam : 2*(4*n)+1 + 2*n*N^10 + 512*N^55*(180*N+2) ≤ 2^17*N^56 := by
  have hh : 2*n*N^10 ≤ 2*N^42 := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 s.size)).trans ?_
    exact le_of_eq (by ring)
  have := s.size.trans (s.pow_le (by decide : 32 ≤ 42))
  have := s.pow_le (by decide : 42 ≤ 56)
  have := s.pow_le (by decide : 55 ≤ 56)
  have := s.one (i := 56)
  rw [show 512*N^55*(180*N+2) = 92160*N^56 + 1024*N^55 by ring]
  omega

lemma short_joint : 2^17*N^56 + 3000*N^50 + n + 1 + 2*n*(N^10)^2 +
    512*N^55*(180*N+2) ≤ 2^19*N^56 := by
  have hh : 2*n*(N^10)^2 ≤ 2*N^52 := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 s.size)).trans ?_
    exact le_of_eq (by ring)
  have := s.size.trans (s.pow_le (by decide : 32 ≤ 50))
  have := s.pow_le (by decide : 50 ≤ 56)
  have := s.pow_le (by decide : 52 ≤ 56)
  have := s.pow_le (by decide : 55 ≤ 56)
  have := s.one (i := 56)
  rw [show 512*N^55*(180*N+2) = 92160*N^56 + 1024*N^55 by ring]
  omega

end Scale

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {N : ℕ}

lemma short_discount {L : ℝ} {D b l : ℕ} {u v : Q → List α} {c : Charges Q L}
    (s : Scale (Fintype.card Q) N)
    (C : Control A c (3000*N^50) b D D (4*Fintype.card Q) l u v)
    (B : Book L c.cost) (hl : l ≤ 4*Fintype.card Q)
    (hd : 0 < D) (hb : 512*N^40 ≤ b) (hp : D*b = 512*N^65)
    (hk : L ≤ 2^(128*N^17)) :
    ∀ w : List α, w.length ≤ 8*N^33 → B.gross A w ≤ 2 := by
  have hn := s.size.trans (s.pow_le (by decide : 32 ≤ 33))
  have h₀ := s.pos
  refine C.discount B (by positivity) hl (by omega) hd ?_ ?_ s.discount_time (s.discount_init hk)
  · have := s.pow_le (by decide : 33 ≤ 40)
    omega
  · rw [hp]
    refine (Nat.mul_le_mul_left _ s.size).trans ?_
    rw [show 32*(8*N^33)*N^32 = 256*N^65 by ring]
    omega

lemma second_cover [Nonempty Q] (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (s : Scale (Fintype.card Q) N) (hf : NoFour A (2048*N^63)) :
    ∃ (F : Finset Q) (u : Q → List α), time A F ≤ 2^19*N^56 ∧
      Mandatory A (2^19*N^57) F ∧ Omits A (4*Fintype.card Q) (2^20*N^57) u := by
  obtain ⟨G,u,hg,hm,hu⟩ := first_cover hs hc s hf
  have h₀ := s.pos
  have hn := s.size.trans (s.pow_le (by decide : 32 ≤ 33))
  have h₁ := s.pow_le (by decide : 33 ≤ 57)
  have h₂ := s.pow_le (by decide : 56 ≤ 57)
  have hu' := hu.mono (show 2^17*N^56 ≤ _ by omega)
  obtain ⟨v,hv⟩ := marks_exist hs hc ((show 3 ≤ 4 by decide).trans s.four)
  obtain ⟨c,hc',C,_,J⟩ := joint_control hs hf hu' hv (by positivity) s.poly_price
    (by positivity) s.short_size.1 s.short_size.2 s.short_diam s.short_joint
  obtain ⟨B⟩ := book_exists hc'
  have hg' := short_discount s C B (by omega) (by positivity)
    (Nat.mul_le_mul_left _ (s.pow_le (by decide : 40 ≤ 55))) (by ring) s.high_price
  obtain ⟨F,hF,hF'⟩ := C.mandatory B s.first_time hg' s.gain
  have hmerge := J _ hF
  obtain ⟨w,hw,he⟩ := hm.identify hu hs hc (by omega)
    (show time A F + Fintype.card Q ≤ 2^22*N^57 by omega)
    (fun r hr => (hF' r (by omega)).1)
  refine ⟨F,u,hmerge,?_,hu.mono (by omega)⟩
  intro r hr
  rw [← he,← Automaton.preimage_append]
  exact hm _ (by rw [List.length_append]; omega)

end TruthMines.Results.FourRendezvous.Cover
