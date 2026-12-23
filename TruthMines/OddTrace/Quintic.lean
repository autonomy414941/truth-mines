module

public import TruthMines.OddTrace.Cubic
public import TruthMines.OddTrace.IdealProduct
public import TruthMines.OddTrace.Multiplicity
public import Mathlib.Tactic.ComputeDegree

/-!
# All five moving zeros, with their multiplicities

The rotation orbit gives five different abscissas and accounts for
the full quintic. The remaining fixed point is a simple zero at the
intersection with the line component of the branch divisor.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Divisors

open Polynomial Branch Cover
open scoped Function

variable {k : Type*} [Field k] {g σ ζ : k}

theorem quintic (c : k) : (phi c).Monic ∧ (phi c).natDegree = 5 := by
  constructor
  · rw [phi,sub_eq_add_neg,add_assoc,add_assoc]
    apply monic_X_pow_add
    compute_degree!
  · unfold phi
    compute_degree!

variable [CharZero k] (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1)

theorem xs_injective (a : Cover g) :
    Function.Injective (fun i => (vertex h hs a i).x) := by
  intro i j he
  exact vertex_injective h hs a (same_plane hs _ _ he
    ((vertex_plane h hs a i).trans (vertex_plane h hs a j).symm))

theorem xs_product (hg : g ≠ 2*σ) (a : Cover g) :
    phi (-dickson (project hs a).x) = ∏ i, (X-C (vertex h hs a i).x) := by
  let x := fun i => (vertex h hs a i).x
  let p := phi (-dickson (project hs a).x)
  have hv : ∀ i, p.eval (x i) = 0 := by
    intro i
    have hd : dickson (vertex h hs a i).x = dickson (project hs a).x := by
      rw [plane_dickson hs hg,vertex_plane,← plane_dickson hs hg]
    change (phi (-dickson (project hs a).x)).eval (vertex h hs a i).x = 0
    simpa [phi,dickson,sub_eq_add_neg] using sub_eq_zero.mpr hd
  have hd := (product_dvd _ (xs_injective h hs a) p).mpr hv
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C x _) (quintic _).1 hd
  rw [(quintic _).2,natDegree_prod _ _ (by intros;exact X_sub_C_ne_zero _)]
  simp

end Divisors

end Twist

end

end TruthMines.OddTrace
