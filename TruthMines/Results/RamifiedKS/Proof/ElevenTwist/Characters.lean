module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Coefficients
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Local quadratic characters on the progression 67 modulo 8360

We need five nonsquare tests and two square tests on the same
progression. The first pair also identifies 11/2 as a square.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

variable {p : ℕ} [Fact p.Prime]

def Progression (p : ℕ) : Prop := p % 8360 = 67

omit [Fact p.Prime] in
theorem Progression.bound (h : Progression p) : 67 ≤ p := by
  unfold Progression at h
  omega

theorem small_unit {p a : ℕ} (ha : 0 < a) (h : a < p) : (a : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt ha h

theorem pair_square {x y : ZMod p} (hx : ¬IsSquare x) (hy : ¬IsSquare y) :
    IsSquare (x*y) := by
  have l : legendreSym p (x.val : ℤ) = -1 :=
    (legendreSym.eq_neg_one_iff' p).mpr (by simpa using hx)
  have r : legendreSym p (y.val : ℤ) = -1 :=
    (legendreSym.eq_neg_one_iff' p).mpr (by simpa using hy)
  by_contra e
  have f : legendreSym p ((x.val : ℤ) * y.val) = -1 :=
    (legendreSym.eq_neg_one_iff p).mpr (by simpa using e)
  rw [legendreSym.mul,l,r] at f
  norm_num at f

structure Characters (p : ℕ) : Prop where
  two : ¬IsSquare (2 : ZMod p)
  five : ¬IsSquare (5 : ZMod p)
  unit : (2 : ZMod p) ≠ 0
  scale : IsSquare (22 : ZMod p)
  neg : IsSquare (-5 : ZMod p)
  disc : IsSquare (-95 : ZMod p)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem Progression.characters (h : Progression p) : Characters p := by
  have hp := h.bound
  unfold Progression at h
  have h₈ : p % 8 = 3 := by omega
  have h₄ : p % 4 = 3 := by omega
  have h₂ : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2),h₈]
    decide
  have h₁ : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff,h₄]
    simp
  have h₅ : ¬ IsSquare (5 : ZMod p) := by
    change ¬IsSquare ((5 : ℕ) : ZMod p)
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (by decide : 5 % 4 = 1) (by omega : p ≠ 2),← ZMod.natCast_mod,show p%5 = 2 by omega]
    rintro ⟨x,e⟩
    revert e x
    decide
  have h₁₁ : ¬ IsSquare (11 : ZMod p) := by
    change ¬IsSquare ((11 : ℕ) : ZMod p)
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h₄
      (by decide : 11 % 4 = 3) (by omega),← ZMod.natCast_mod,show p%11 = 1 by omega]
    exact not_not.mpr ⟨1,by decide⟩
  have h₁₉ : IsSquare (19 : ZMod p) := by
    change IsSquare ((19 : ℕ) : ZMod p)
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h₄
      (by decide : 19 % 4 = 3) (by omega),← ZMod.natCast_mod,show p%19 = 10 by omega]
    rintro ⟨x,e⟩
    revert e x
    decide
  have hn : IsSquare (-5 : ZMod p) := by simpa using pair_square h₁ h₅
  refine ⟨h₂,h₅,small_unit (a := 2) (by decide) (by omega),?_,hn,?_⟩
  · rw [show (22 : ZMod p) = 2*11 by norm_num]
    exact pair_square h₂ h₁₁
  · rw [show (-95 : ZMod p) = (-5)*19 by norm_num]
    exact hn.mul h₁₉

end Pencil

end Bend

end

end TruthMines.ElevenTwist
