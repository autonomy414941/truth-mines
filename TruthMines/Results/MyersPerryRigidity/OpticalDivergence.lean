module
public import TruthMines.Results.MyersPerryRigidity.OpticalAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! The divergence of the acceleration in the actual five-dimensional connection. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Multiplier
namespace Optics

variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {Y : Current}

def deriv (m : Sym2Field5) (Y : Current) (x : Vec5) : Mat :=
  of fun i j => pderiv5 j (fun z => Y z i) x + ∑ k, christoffel5 m x i j k * Y x k

def divergence (m : Sym2Field5) (Y : Current) (x : Vec5) : ℝ :=
  ∑ i, deriv m Y x i i

def acceleration (m : Sym2Field5) (Y : Current) (x : Vec5) (i : I) : ℝ :=
  ∑ j, Y x j * deriv m Y x i j

theorem cd_deriv_entry (h : Patch m U)
    (hy : ∀ i, ContDiffOn ℝ ∞ (fun z => Y z i) U) (i j : I) :
    ContDiffOn ℝ ∞ (fun z => deriv m Y z i j) U :=
  (cd_deriv h (hy i) j).add (ContDiffOn.sum fun k _ =>
    (contDiffOn_christoffel5 h.ho h.hg h.hd i j k).mul (hy k))

private theorem derivative_entry (h : Patch m U) (hx : x ∈ U)
    (hy : ∀ i, ContDiffOn ℝ ∞ (fun z => Y z i) U) (i j a : I) :
    pderiv5 a (fun z => deriv m Y z i j) x =
      pderiv5 a (pderiv5 j (fun z => Y z i)) x +
      ∑ k, (pderiv5 a (fun z => christoffel5 m z i j k) x * Y x k +
        christoffel5 m x i j k * pderiv5 a (fun z => Y z k) x) := by
  have hc (k) := contDiffOn_christoffel5 h.ho h.hg h.hd i j k
  let f := fun k z => christoffel5 m z i j k * Y z k
  have hd (k) := diff h hx ((hc k).mul (hy k))
  have he : ContDiffOn ℝ ∞ (fun z => ∑ k, f k z) U :=
    ContDiffOn.sum fun k _ => (hc k).mul (hy k)
  exact (Coordinate.partialAlong_add basisVec5 (diff h hx (cd_deriv h (hy i) j)) (diff h hx he) a).trans
    (congrArg (_ + ·) ((pd_sum f hd _).trans
      (Finset.sum_congr rfl fun k _ => pd_prod (diff h hx (hc k)) (diff h hx (hy k)) a)))

/-- Antisymmetrize the derivative indices before tracing. -/
theorem commutator (h : Patch m U) (hx : x ∈ U)
    (hy : ∀ i, ContDiffOn ℝ ∞ (fun z => Y z i) U) (i a b : I) :
    pderiv5 a (fun z => deriv m Y z i b) x - pderiv5 b (fun z => deriv m Y z i a) x +
      (∑ k, christoffel5 m x i a k * deriv m Y x k b) -
      (∑ k, christoffel5 m x i b k * deriv m Y x k a) =
      ∑ j, riemann5 m x i j a b * Y x j := by
  have hs : pderiv5 a (pderiv5 b (fun z => Y z i)) x =
      pderiv5 b (pderiv5 a (fun z => Y z i)) x :=
    Coordinate.partial_comm basisVec5 h.ho (hy i) hx _ _
  have swap (a b : I) :
      (∑ j, ∑ k, christoffel5 m x i a k * (christoffel5 m x k b j * Y x j)) =
      ∑ k, ∑ j, christoffel5 m x i a k * (christoffel5 m x k b j * Y x j) := Finset.sum_comm
  rw [derivative_entry h hx hy,derivative_entry h hx hy,hs]
  simp only [deriv,of_apply,riemann5,Coordinate.riemann,add_mul,mul_add,sub_mul,Finset.mul_sum,
    Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_assoc,swap a b,swap b a]
  ring

private theorem traced (h : Patch m U) (hx : x ∈ U)
    (hy : ∀ i, ContDiffOn ℝ ∞ (fun z => Y z i) U) (hv : ∀ i j, ricci5 m x i j = 0) (j : I) :
    (∑ i, pderiv5 i (fun z => deriv m Y z i j) x) +
      (∑ i, ∑ k, christoffel5 m x i i k * deriv m Y x k j) =
    pderiv5 j (divergence m Y) x +
      ∑ i, ∑ k, christoffel5 m x i j k * deriv m Y x k i := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => commutator h hx hy i i j
  have hz : (∑ i, ∑ k, riemann5 m x i k i j * Y x k) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => by rw [← Finset.sum_mul]; exact mul_eq_zero_of_left (hv k j) _
  rw [hz] at he
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at he
  unfold divergence
  rw [pd_sum (fun i y => deriv m Y y i i) (fun i => diff h hx (cd_deriv_entry h hy _ _))]
  linarith only [he]

private theorem trace_square (h : Patch m U) (hx : x ∈ U) (Y : Current) :
    ((deriv m Y x) * (deriv m Y x)).trace =
      (∑ i, ∑ j, pderiv5 i (fun z => Y z j) x * deriv m Y x i j) +
      ∑ j, Y x j * (∑ i, ∑ k, christoffel5 m x i j k * deriv m Y x k i) := by
  have he (i j) : deriv m Y x j i * deriv m Y x i j =
      pderiv5 i (fun z => Y z j) x * deriv m Y x i j +
      ∑ k, christoffel5 m x j i k * Y x k * deriv m Y x i j := by
    rw [← Finset.sum_mul,← add_mul]
    rfl
  simp only [trace,diag_apply,mul_apply,he,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_comm
  · simp only [Finset.mul_sum]
    calc
      _ = ∑ i, ∑ j, ∑ k, christoffel5 m x i k j * Y x j * deriv m Y x k i :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [christoffel5_symm h.ho h.hs hx i k j]
        ring

private theorem accel_slot (h : Patch m U) (hx : x ∈ U)
    (hy : ∀ i, ContDiffOn ℝ ∞ (fun z => Y z i) U) (i : I) :
    deriv m (acceleration m Y) x i i =
      (∑ j, pderiv5 i (fun z => Y z j) x * deriv m Y x i j) +
      ∑ j, Y x j * (pderiv5 i (fun z => deriv m Y z i j) x +
        ∑ k, christoffel5 m x i i k * deriv m Y x k j) := by
  have ha (j) := cd_deriv_entry h hy i j
  have hp : pderiv5 i (fun z => acceleration m Y z i) x =
      ∑ j, (pderiv5 i (fun z => Y z j) x * deriv m Y x i j +
        Y x j * pderiv5 i (fun z => deriv m Y z i j) x) := by
    unfold acceleration
    rw [pd_sum (fun j z => Y z j * deriv m Y z i j)
      (fun j => diff h hx ((hy j).mul (ha j))) i]
    exact Finset.sum_congr rfl fun j _ => pd_prod (diff h hx (hy j)) (diff h hx (ha j)) _
  rw [deriv,of_apply,hp,Finset.sum_add_distrib,add_assoc]
  apply congrArg (_ + ·)
  simp only [acceleration,mul_add, Finset.mul_sum,Finset.sum_add_distrib]
  apply congrArg (_ + ·)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem acceleration_div (h : Patch m U) (hx : x ∈ U)
    (hy : ∀ i, ContDiffOn ℝ ∞ (fun z => Y z i) U) (hv : ∀ i j, ricci5 m x i j = 0) :
    divergence m (acceleration m Y) x =
      ((deriv m Y x) * (deriv m Y x)).trace + ∑ j, Y x j * pderiv5 j (divergence m Y) x := by
  rw [trace_square h hx,add_assoc]
  unfold divergence
  simp only [accel_slot h hx hy,Finset.sum_add_distrib]
  apply congrArg (_ + ·)
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib,traced h hx hy hv, mul_add,add_comm]
  rfl

end Optics

end TruthMines.Results.MyersPerryRigidity
