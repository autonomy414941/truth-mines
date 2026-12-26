module

public import TruthMines.Results.FourRendezvous.SecondCover
public import TruthMines.Results.FourRendezvous.MixedCharges

/-!
# An exponentially precise balance equation

Use the deadline charge at the third choice of scales. We can now
take enough excluded levels for the charging bound while still
allowing `128 N^17` doublings in the price.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing
namespace TruthMines.Results.FourRendezvous.Cover

namespace Scale
variable {n N : ℕ} (s : Scale n N)
include s

lemma final_size :
    2^17*N^57 + 3000*N^50 + 2^17*N^57 + 9*n ≤ 2^19*N^57 ∧
    2^19*N^56 + 2^19*N^57 ≤ 2^20*N^57 ∧
    8*n+1 ≤ 2^19*N^56 + 10*n := by
  have := s.size.trans (s.pow_le (by decide : 32 ≤ 50))
  have := s.pow_le (by decide : 50 ≤ 57)
  have := s.pow_le (by decide : 56 ≤ 57)
  have := s.four
  omega

lemma final_charges :
    2^19*N^56 + 10*n + 2*n*N^25 + 512*N^40*(128*N^17+2) ≤ 2^17*N^57 ∧
    1 + (n+n*N^25) + 512*N^40*(128*N^17+2) + (3000*N^50+20*n) ≤ 2^17*N^57 := by
  have hh : n*N^25 ≤ N^57 := (Nat.mul_le_mul_right _ s.size).trans (le_of_eq (by ring))
  have := s.absorb (by decide : 2^19 ≤ 2^60) (by decide : 56 < 57)
  have := s.size.trans (s.pow_le (by decide : 32 ≤ 57))
  have := s.pow_le (by decide : 40 ≤ 57)
  have := s.pow_le (by decide : 50 ≤ 57)
  have := s.one (i := 57)
  rw [show 512*N^40*(128*N^17+2) = 65536*N^57 + 1024*N^40 by ring,mul_assoc 2 n]
  omega

end Scale

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α} {N : ℕ}

lemma last_cover [Nonempty Q] (hs : A.IsSynchronizing) (hc : A.IsStronglyConnected)
    (s : Scale (Fintype.card Q) N) (hf : NoFour A (2048*N^63)) :
    ∃ (F : Finset Q) (p : Q → ℝ) (L : ℝ), F.card ≤ 3 ∧ 2^(128*N^17) ≤ L ∧
      (∀ x, 0 ≤ p x ∧ p x ≤ L) ∧ ∀ w : List α, w.length ≤ 8*N^33 →
        |load p (A.preimage F w)-L| ≤ 3*(Fintype.card Q:ℝ)^3*2 := by
  obtain ⟨G,u,ht,hm,hu⟩ := second_cover hs hc s hf
  have h₀ := s.pos
  have h₁ := s.final_size
  obtain ⟨c,hc',C⟩ := mixed_control hs hc s.four hm hu (L := 2^(128*N^17))
    (by positivity) le_rfl (by positivity) (by omega) (by omega) h₁.1 (by omega)
    h₁.2.2 s.final_charges.1 s.final_charges.2
  obtain ⟨B⟩ := book_exists hc'
  have hg := short_discount s C B le_rfl (by positivity) le_rfl (by ring) le_rfl
  obtain ⟨i,hi⟩ := B.heavy
  have hbase := c.base (B.valid i).1
  exact ⟨B.cell i,B.p,_,(B.valid i).2.1,hbase,fun x => ⟨B.pos x,(B.le x).trans hbase⟩,
    fun w hw => C.imbalance B hi (hw.trans s.first_time) (hg w hw)⟩

end TruthMines.Results.FourRendezvous.Cover
