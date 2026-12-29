module

public import TruthMines.Results.GeometricFractions.Splitting
public import TruthMines.Results.GeometricFractions.Tangent
public import Mathlib.RingTheory.PowerSeries.Order

/-!
# Successive fractional linear changes and coefficient sections

We pass a relation down one step and record how fast the orders of
its partial derivatives decrease.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

structure Orbit (I K : Type) [Field K] where
  q : ℕ → ℕ
  grow : ∀ n, 2 ≤ q n
  t : ℕ → I → K
  unit : ∀ n i, 1 + t n i ≠ 0
  y : ℕ → I → K⟦X⟧
  w : ℕ → I → K⟦X⟧
  scale : ∀ n, y n = dilate (lt_of_lt_of_le (by decide : 0 < 2) (grow n)) (w n)
  change : ∀ n i, let A := Frame.step (PowerSeries.C (t n i))
                  A.low (y (n+1) i) * w n i = A.high (y (n+1) i)

variable {I K : Type} [Field K]

namespace Orbit

variable (o : Orbit I K)

theorem pos (n : ℕ) : 0 < o.q n := lt_of_lt_of_le (by decide : 0 < 2) (o.grow n)

theorem origin (n : ℕ) (i : I) : PowerSeries.constantCoeff (o.y n i) = 0 := by
  rw [o.scale]
  simp [dilate]

def A (n : ℕ) (i : I) := Frame.step (Polynomial.C (o.t n i))

def L (n : ℕ) (i : I) := ((o.A n i).map Polynomial.coeToPowerSeries.ringHom).low (o.y (n+1) i)

theorem L_zero (n : ℕ) (i : I) :
    PowerSeries.constantCoeff (o.L n i) = 1 + o.t n i := by
  simp [L,A,Frame.low,Frame.map,Frame.step,o.origin]

theorem L_change (n : ℕ) (i : I) :
    o.L n i * o.w n i = ((o.A n i).map Polynomial.coeToPowerSeries.ringHom).high (o.y (n+1) i) := by
  simpa only [L,A,Frame.map_step,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C]
    using o.change n i

variable [Fintype I] {o} {n r : ℕ} {P Q : Form I K} {d : I → ℕ}

def transfer (o : Orbit I K) (n r : ℕ) (d : I → ℕ) (P : Form I K) :=
  pull d (o.A n) (pieces (o.q n) r true P)

theorem transfer_box (o : Orbit I K) (n r : ℕ) (hp : InBox d P) :
    InBox d (o.transfer n r d P) :=
  pull_box _ (pieces_box (o.pos n) _ _ hp)

theorem pass (hp : Holds (o.y n) d P) (hr : r < o.q n) :
    read (o.w n) (pieces (o.q n) r true P) = 0 :=
  split_read (o.pos n) (o.w n) hr P (by rw [← o.scale]; exact hp.2.1)

theorem transfer_zero (hp : Holds (o.y n) d P) (hr : r < o.q n) :
    read (o.y (n+1)) (o.transfer n r d P) = 0 := by
  rw [transfer,read,eval_pull _ _ _ (o.w n) (o.L_change n) (pieces_box (o.pos n) _ _ hp.2.2)]
  rw [show eval₂Hom _ _ _ = _ from pass hp hr,mul_zero]

def factor (o : Orbit I K) (n : ℕ) (d : I → ℕ) := ∏ j, (o.L n j) ^ d j

theorem factor_zero (o : Orbit I K) (n : ℕ) (d : I → ℕ) :
    PowerSeries.constantCoeff (o.factor n d) ≠ 0 := by
  rw [factor,map_prod]
  exact prod_ne_zero_iff.mpr fun i _ => by rw [map_pow,o.L_zero]; exact pow_ne_zero _ (o.unit n i)

theorem transfer_partial (hp : Holds (o.y n) d P) (hr : r < o.q n) (i : I) :
    (o.L n i)^2 * read (o.y (n+1)) (pderiv i (o.transfer n r d P)) =
      o.factor n d * read (o.w n) (pderiv i (pieces (o.q n) r true P)) :=
  partial_pull _ _ _ _ (fun j => by simp [A]) (o.L_change n)
    (pieces_box (o.pos n) _ _ hp.2.2) (pass hp hr) i

end Orbit

end TruthMines.GeometricFractions
