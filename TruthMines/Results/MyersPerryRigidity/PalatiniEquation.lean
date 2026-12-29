module
public import TruthMines.Results.MyersPerryRigidity.PalatiniPowers
public import TruthMines.Results.MyersPerryRigidity.PalatiniSymbol
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three powers in the Ricci variation on arbitrary, fixed Cartesian pairs. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Palatini
variable {m H K : Sym2Field5} {s : Scalar} {U : Set Vec5} {x : Vec5}

def lead (m : Sym2Field5) (s : Scalar) (H : Sym2Field5) := contract s (symbol m s H)

def middle (m : Sym2Field5) (s : Scalar) (H : Sym2Field5) : Sym2Field5 :=
  fun x => contract s (changeConn m H) x + ric m (symbol m s H) x

def rest (m H : Sym2Field5) := ric m (changeConn m H)

def test (A : Sym2Field5) (u v x : Vec5) := bilinForm5 (A x) u v

theorem smooth_test (h : Smooth2 U H) (u v : Vec5) : ContDiffOn ℝ ∞ (test H u v) U :=
  LC.smooth_inner h (contDiffOn_const (c := u)) (contDiffOn_const (c := v))

theorem smooth_lead (M : Patch m U) (hs : ContDiffOn ℝ ∞ s U) (h : Smooth2 U H) :
    Smooth2 U (lead m s H) := smooth_contract M hs (smooth_symbol M hs h)

theorem smooth_middle (M : Patch m U) (hs : ContDiffOn ℝ ∞ s U) (h : Smooth2 U H) :
    Smooth2 U (middle m s H) :=
  fun i j => (smooth_contract M hs (smooth_conn M h) i j).add
    (smooth_ric M (smooth_symbol M hs h) i j)

theorem smooth_rest (M : Patch m U) (h : Smooth2 U H) :
    Smooth2 U (rest m H) := smooth_ric M (smooth_conn M h)

theorem test_eq (M : Patch m U) (hx : x ∈ U) (hs : ContDiffOn ℝ ∞ s U)
    (h : Smooth2 U H) (n : ℕ)
    (he : ∀ y ∈ U, ∀ i j, K y i j = s y ^ (n+1) * H y i j)
    (hv : ∀ i j, ric m (changeConn m K) x i j = 0)
    (hne : s x ≠ 0) (u v : Vec5) :
    s x ^ 2 * test (rest m H) u v x +
      (n+1:ℝ) * s x * test (middle m s H) u v x +
      (n:ℝ) * (n+1) * test (lead m s H) u v x = 0 := by
  simp only [test,bilinForm5,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  unfold rest middle lead
  rw [Matrix.add_apply]
  linear_combination (u i * v j) * equation M hx hs h n he hv hne i j

end Palatini

end TruthMines.Results.MyersPerryRigidity
