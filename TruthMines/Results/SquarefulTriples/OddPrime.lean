module

public import TruthMines.Results.SquarefulTriples.Tangent

/-!
# Local unit density at odd primes
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples.Coord

variable {l : Coord} {p : ℕ}

def GoodRow (p : ℕ) (l : Coord) :=
  (p : ℤ)^3 ∣ l.cone ∧ ∃ u, ¬(p : ℤ) ∣ l.dot u

lemma GoodRow.turn (h : GoodRow p l) (b : Bool) : GoodRow p (l.turn b) := by
  obtain ⟨hd,u,hu⟩ := h
  refine ⟨by rwa [turn_cone],u.turn b,?_⟩
  have he : (l.turn b).dot (u.turn b) = l.dot u := by
    cases b <;> simp [Coord.turn,dot,add_comm]
  rwa [he]

lemma GoodRow.primitive (h : GoodRow p l) (hx : (l.x : ZMod p) = 0)
    (hy : (l.y : ZMod p) = 0) (hz : (l.z : ZMod p) = 0) : False := by
  obtain ⟨u,hu⟩ := h.2
  apply hu
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,dot]
  push_cast
  simp [hx,hy,hz]

lemma GoodRow.determinant (h : GoodRow p l) :
    (l.z+(l.x : ZMod p))*(l.z-(l.x : ZMod p)) = (l.y : ZMod p)^2 := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)).trans h.1)
  unfold cone at he
  push_cast at he
  linear_combination -he

lemma GoodRow.nonzero (h : GoodRow p l) (hp : p.Prime) (ho : p ≠ 2) :
    l.z+(l.x : ZMod p) ≠ 0 ∨ (l.y : ZMod p) ≠ 0 ∨ l.z-(l.x : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : (2 : ZMod p) ≠ 0 := by
    have hu : ¬(p : ℤ) ∣ ((2 : ℕ) : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      exact fun he => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
    simpa using hu
  by_contra! hbad
  obtain ⟨hx,hy,hz⟩ := hbad
  have hm : (l.z : ZMod p) = l.x := sub_eq_zero.mp hz
  have hz' : (l.z : ZMod p) = 0 := by
    apply (mul_eq_zero.mp (show (2 : ZMod p)*l.z = 0 by linear_combination hx + hz)).resolve_left ht
  exact h.primitive (hm ▸ hz') hy hz'

theorem odd_density (h : GoodRow p l) (hp : p.Prime) (ho : p ≠ 2) (b : Bool) :
    ModDensity p (fun w => ¬(p : ℤ) ∣ l.dot (py b w)) (1-1/(p:ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have ht := h.turn b
  refine ⟨_,Tangent.complement (ht.nonzero hp ho) ht.determinant,?_⟩
  intro w
  simp only [mem_filter,mem_univ,true_and,← ZMod.intCast_zmod_eq_zero_iff_dvd,dot_py]
  push_cast
  rfl

end SquarefulTriples.Coord
