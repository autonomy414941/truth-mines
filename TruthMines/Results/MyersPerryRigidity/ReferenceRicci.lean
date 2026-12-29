module
public import TruthMines.Results.MyersPerryRigidity.ReferenceConnection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Symmetric Ricci contractions using the polynomial connection numerators. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
namespace Ref

open Entry TruthMines.Core.Geometry.Lorentzian Filter Topology

def dDen (a b : ℝ) (y : Vec5) (i : I) :=
  (tr a b i).f y + 4*y 1*(1-y 2-y 2)*S a b y * e 2 i

def ricciNum (a b m : ℝ) (y : Vec5) (i j : I) : ℝ :=
  let C := connection a b m
  4*y 1*y 2*(1-y 2)*((C 1 j i).dr y + (C 2 j i).dz y - rate (tr a b i) j y) -
    4*y 1*(1-y 2-y 2)*S a b y*(C 2 j i).f y + (tr a b i).f y * dDen a b y j -
    ∑ l, ∑ k, (C l j k).f y * (C k l i).f y

private theorem mixed_rate (a b : ℝ) (y : Vec5) (i j : I) :
    (tr a b i).f y * dDen a b y j - 4*y 1*y 2*(1-y 2)*rate (tr a b i) j y =
    (tr a b j).f y * dDen a b y i - 4*y 1*y 2*(1-y 2)*rate (tr a b j) i y := by
  fin_cases i <;> fin_cases j <;> simp [dDen, rate, tr, R, Z, e, area] <;> ring

private theorem ricci_symm (a b m : ℝ) (y : Vec5) (i j : I) :
    ricciNum a b m y i j = ricciNum a b m y j i := by
  have eq : (∑ l, ∑ k, (connection a b m l j k).f y * (connection a b m k l i).f y) =
      ∑ l, ∑ k, (connection a b m l i k).f y * (connection a b m k l j).f y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [symm_conn a b m l j k, symm_conn a b m k l i, mul_comm]
  unfold ricciNum
  dsimp only
  rw [eq, symm_conn a b m 1 j i, symm_conn a b m 2 j i]
  linear_combination mixed_rate a b y i j

/- After multiplication by d² these are polynomial identities. The
height m/Σ² is kept as a single scalar during ring normalization. -/
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 4096 in
private theorem ricci_triangle (a b m : ℝ) (y : Vec5) (i j : I) (hij : i ≤ j) :
    ricciNum a b m y i j = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    simp [ricciNum, connection, rate, tr, dDen, Fin.sum_univ_five, e, R, Z, H, area]
  all_goals try unfold S sigma
  all_goals ring

theorem zero_num (a b m : ℝ) (y : Vec5) (i j : I) : ricciNum a b m y i j = 0 := by
  rcases le_total i j with h|h
  · exact ricci_triangle a b m y i j h
  · rw [ricci_symm]
    exact ricci_triangle a b m y j i h

theorem den_rate (a b : ℝ) (y : Vec5) (i : I) :
    rate (den a b) i y = S a b y * dDen a b y i := by
  fin_cases i <;> simp [rate, den, dDen, tr, e, Z, R, area] <;> ring

theorem d_quot {a b : ℝ} (p : Entry a b) {y : Vec5} (hy : y ∈ belt) (i : I) :
    (den a b).f y ^ 2 * pderiv5 i (fun x => p.f x / (den a b).f x) y =
      4*y 1*y 2*(1-y 2) * rate p i y - p.f y * dDen a b y i := by
  let d := den a b
  have hd := den_pos a b hy
  have hs := S_pos a b hy
  let q := quotient p d (fun _ hx => (den_pos a b hx).ne')
  have he := q.rate y hy i
  change S a b y * pderiv5 i (fun x => p.f x / d.f x) y =
    e 1 i * ((p.dr y * d.f y - p.f y * d.dr y) / d.f y ^ 2) +
    e 2 i * ((p.dz y * d.f y - p.f y * d.dz y) / d.f y ^ 2) at he
  have hh : d.f y ≠ 0 := hd.ne'
  field_simp at he
  have hr : e 1 i * d.dr y + e 2 i * d.dz y = S a b y * dDen a b y i :=
    den_rate a b y i
  apply mul_left_cancel₀ hs.ne'
  unfold rate
  change S a b y * (d.f y ^ 2 * pderiv5 i (fun x => p.f x / d.f x) y) = _
  have hw : d.f y = 4*y 1*y 2*(1-y 2)*S a b y := den_f a b y
  linear_combination he - p.f y * hr +
    (e 1 i * p.dr y + e 2 i * p.dz y) * hw
end Ref

end TruthMines.Results.MyersPerryRigidity
