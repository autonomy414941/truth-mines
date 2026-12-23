module

public import TruthMines.OddTrace.Rows
public import TruthMines.OddTrace.PolynomialRelation

/-!
# Composition on cycles with generic support

We show that the action extracted from the prime and its transpose
preserves generic support. This permits iteration of the action while
keeping its identification with the rotation correspondence.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial AlgebraicGeometry Branch
open scoped Classical

variable {F L : Type*} [Field F] [Field L]

def Above (F : Type*) [Field F] [Algebra F L] {g j : L} (z : Cycles g j) : Prop :=
  ∀ x ∈ z.support, Transcendental F x.x

variable [Algebra F L] {g j l : L}

theorem split_points (z : Cycles g j) :
    z = ∑ x ∈ z.support, z x • pt x := by
  simp only [pt,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact (Finsupp.sum_single z).symm

theorem Above.compare {z : Cycles g j} (hz : Above F z) {f t : Correspondence g j l}
    (h : ∀ x : Surface g j, Transcendental F x.x → ∀ y, f (pt x) y = t (pt x) y) :
    f z = t z := by
  rw [split_points z,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun x hx => by
    rw [map_smul,map_smul,Finsupp.ext (h x (hz x hx))])

theorem Above.mapped {z : Cycles g j} (hz : Above F z) (f : Correspondence g j l)
    (h : ∀ x : Surface g j, Transcendental F x.x → Above F (f (pt x))) :
    Above F (f z) := by
  intro y hy
  by_contra hn
  apply Finsupp.mem_support_iff.mp hy
  have h₁ : f z = ∑ x ∈ z.support, z x • f (pt x) := by
    conv => lhs; rw [split_points z]
    simp only [map_sum,map_smul]
  rw [h₁,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro x hx
  have h₀ : f (pt x) y = 0 := by
    by_contra he
    exact hn (h x (hz x hx) y (Finsupp.mem_support_iff.mpr he))
  rw [Finsupp.smul_apply,h₀,smul_zero]

theorem Above.rotated [CharZero F] [CharZero L] [IsAlgClosed L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ 5) (hj : j^2 = 1) (hl : l^2 = 1)
    {i : ℤ} (hi : ¬ (5:ℤ) ∣ 2*i) {z : Cycles g j} (hz : Above F z) :
    Above F (link hζ g hj hl i z) := by
  apply hz.mapped
  intro x hx y hy
  rw [Finsupp.mem_support_iff,link_coeff hζ hj hl hi] at hy
  split_ifs at hy with he
  · exact dominant hj hl (fifth_power hζ i) (distinct hζ hi) he hx
  · exact False.elim (hy rfl)

end Graph

end Twist

end

end TruthMines.OddTrace
