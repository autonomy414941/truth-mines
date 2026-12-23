module

public import TruthMines.OddTrace.DegreeZero
public import TruthMines.OddTrace.Gram

/-!
# The quadratic identity as a principal divisor

The calculation is integral. For the return operator A induced by the
correspondence and its transpose, A²-5A+5 acts on a degree-zero divisor
by the divisor of a rational function on the complete generic curve.
The two rational pencils account for the exact correction.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Divisors

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g σ τ ζ : k}
  (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1) (ht : τ^2 = 1)

def gramMap (g : k) : Correspondence g σ σ :=
  (link h g ht hs (-2)).comp (link h g hs ht 2)

theorem gram_eq (he : σ = -τ) (z : Cycles g σ) :
    gramMap h hs ht g z = 2 • z + flipCycle g σ (adjacent h g hs z) := by
  rw [gramMap,LinearMap.comp_apply,second_gram h hs ht he]
  simp only [hyper,LinearMap.add_apply,LinearMap.id_apply]
  abel

theorem correction (he : σ = -τ) (z : Cycles g σ) :
    let A := gramMap h hs ht g
    A (A z) - 5 • A z + 5 • z =
      pentagon h g hs z - hyper g σ (adjacent h g hs z) := by
  dsimp only
  rw [gram_eq h hs ht he,gram_eq h hs ht he]
  simp only [map_add,map_nsmul,adjacent,flip_link,flip_twice]
  change _ + (_ + adjacent h g hs (adjacent h g hs z)) - _ + _ = _
  rw [adjacency_sq]
  simp only [pentagon,hyper,LinearMap.add_apply,LinearMap.id_apply]
  abel

theorem divisor_polynomial (he : σ = -τ) (hg : g ≠ 2*σ)
    {z : Cycles g σ} (hz : degree g σ z = 0) :
    let A := gramMap h hs ht g
    Principal (A (A z) - 5 • A z + 5 • z) := by
  have := domain hs hg
  have ha : degree g σ (adjacent h g hs z) = 0 := by
    rw [adjacent,degree_link,hz,smul_zero]
  dsimp only
  rw [correction h hs ht he]
  exact (two_pencils h hs hg hz).2.sub (two_pencils h hs hg ha).1

end Divisors

end Twist

end

end TruthMines.OddTrace
