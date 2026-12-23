module

public import TruthMines.OddTrace.Sections
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The second chart and the two points at infinity

For a section f of pole bound n give the polynomial representing
f/x^n in the coordinates (1/x, y/x^3). The expression is required
to be nonzero at both points at infinity. This condition is stable
under products and makes ratios of equal bound units at infinity.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Divisors

open Polynomial
open scoped Matrix

universe u

variable {k : Type u} [Field k] {g σ : k}

def chart {L : Type u} [Field L] (i : Coord g σ →+* L) : MvPolynomial (Fin 2) k →+* L :=
  let x := i (base g σ X)
  MvPolynomial.eval₂Hom (i.comp ((base g σ).comp C)) ![x⁻¹,i (ordinate g σ)/x^3]

def FullPole (n : ℕ) (f : Coord g σ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) k,
    (∀ (L : Type u) [Field L] (i : Coord g σ →+* L),
      i (base g σ X) ≠ 0 → chart i P = i f / i (base g σ X)^n) ∧
    ∀ j : k, j^2 = 1 → MvPolynomial.eval ![0,j] P ≠ 0

theorem FullPole.one (g σ : k) : FullPole 0 (1 : Coord g σ) := by
  exact ⟨1,by intros; simp,by intros; simp⟩

theorem FullPole.mul {n m : ℕ} {f t : Coord g σ} (hf : FullPole n f) (ht : FullPole m t) :
    FullPole (n+m) (f*t) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := ht
  refine ⟨p*q,?_,?_⟩
  · intro L _ i hx
    rw [map_mul,hp L i hx,hq L i hx,map_mul,pow_add,div_mul_div_comm]
  · intro j hj
    rw [map_mul]
    exact mul_ne_zero (hp' j hj) (hq' j hj)

theorem simple_pole (g σ c : k) : FullPole 1 (base g σ (X-C c)) := by
  refine ⟨1 - MvPolynomial.C c * MvPolynomial.X 0,?_,?_⟩
  · intro L _ i hx
    simp [chart,map_sub]
    field_simp
  · intro t _
    simp

end Divisors

end Twist

end

end TruthMines.OddTrace
