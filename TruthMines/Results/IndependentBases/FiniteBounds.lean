module

public import TruthMines.Results.IndependentBases.Pivot
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Finite places of the monomial square

At every finite place the upper corner has the smallest absolute
value. Congruences of both variables to one pass to all coordinates.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.NumberTheory.Transcendence.CurvePeriods

namespace Grid

variable {D p : ℕ} [Fact p.Prime] {x y : ℚ} {r : ℝ} {S : Marks ℚ}

theorem finite_bound (hx : (primePlace p).abv x ≤ 1) (hy : (primePlace p).abv y ≤ 1)
    (i : Index D) :
    (primePlace p).abv (point x y i) ≤ (primePlace p).abv (monomial x y i.val) := by
  refine prime_sub le_rfl ?_
  simp only [monomial,corner,Fin.val_last,map_mul,map_pow]
  exact mul_le_mul (pow_le_pow_of_le_one (by positivity) hx (Nat.le_of_lt_succ i.val.1.isLt))
    (pow_le_pow_of_le_one (by positivity) hy (Nat.le_of_lt_succ i.val.2.isLt))
    (by positivity) (by positivity)

private theorem product_close (hx : (primePlace p).abv x ≤ 1)
    (h₁ : (primePlace p).abv (x-1) ≤ r) (h₂ : (primePlace p).abv (y-1) ≤ r) :
    (primePlace p).abv (x*y-1) ≤ r := by
  rw [show x*y-1 = x*(y-1) + (x-1) by ring]
  refine prime_add ?_ h₁
  rw [map_mul]
  exact (mul_le_of_le_one_left (by positivity) hx).trans h₂

private theorem powers_close (hx : (primePlace p).abv x ≤ 1)
    (h : (primePlace p).abv (x-1) ≤ r) (k : ℕ) :
    (primePlace p).abv (x^k-1) ≤ r := by
  induction k with
  | zero =>
    rw [pow_zero,sub_self,map_zero]
    exact (AbsoluteValue.nonneg _ _).trans h
  | succ k ih =>
    rw [pow_succ']
    exact product_close hx h ih

theorem point_close (hx : (primePlace p).abv x ≤ 1) (hy : (primePlace p).abv y ≤ 1)
    (h₁ : (primePlace p).abv (x-1) ≤ r) (h₂ : (primePlace p).abv (y-1) ≤ r)
    (i : Index D) : (primePlace p).abv (point x y i) ≤ r := by
  have hh (j : Square D) : (primePlace p).abv (monomial x y j - 1) ≤ r := by
    refine product_close ?_ (powers_close hx h₁ _) (powers_close hy h₂ _)
    rw [map_pow]
    exact pow_le_one₀ (by positivity) hx
  rw [point,← sub_sub_sub_cancel_right _ _ (1:ℚ)]
  exact prime_sub (hh _) (hh _)

private theorem charge {F : ℝ} (hF : 0 < F) (hD : 0 < D)
    (hs : Supported S x) (ht : Supported S y)
    (hx : ∀ p : ℕ, ∀ [Fact p.Prime], (primePlace p).abv x ≤ 1)
    (hy : ∀ p : ℕ, ∀ [Fact p.Prime], (primePlace p).abv y ≤ 1)
    (i : Index D) (hne : point x y i ≠ 0)
    (he : F ≤ realPlace.abv (monomial x y (if i = origin hD then corner D else i.val))) :
    (infinity S).val.weight * log F - vector S (point x y i) (infinity S) +
      (∑ v, vector S (point x y i) v) ≤
        if i = origin hD then log (realPlace.abv (monomial x y (corner D))) else 0 := by
  let m := monomial x y i.val
  let z := point x y i
  have hm : Supported S m := (hs.pow _).mul (ht.pow _)
  let c := if i = origin hD then log (realPlace.abv (monomial x y (corner D))) else 0
  have hw : (infinity S).val.weight * log F ≤ vector S m (infinity S) + c := by
    have hh := log_le_log hF he
    simp only [vector,localSize,Place.rat_weight,one_mul,infinity,c,m]
    by_cases hi : i = origin hD
    · simpa only [hi,ite_true,origin_value,map_one,log_one,zero_add] using hh
    · simpa only [ite_eq_right hi,add_zero] using hh
  have hh : ∑ v, (vector S z v - vector S m v) ≤
      vector S z (infinity S) - vector S m (infinity S) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (infinity S))]
    refine add_le_of_nonpos_right (Finset.sum_nonpos fun v hv' => ?_)
    have hv := (Finset.mem_erase.mp hv').1
    obtain ⟨p,hp,hvp⟩ := prime_of_not_real (show v.val ≠ realPlace from
      fun ht => hv (Subtype.ext ht))
    rw [sub_nonpos,vector,vector,localSize,localSize,hvp,Place.rat_weight,one_mul,one_mul]
    exact log_le_log (AbsoluteValue.pos _ hne) (finite_bound (hx p) (hy p) i)
  rw [Finset.sum_sub_distrib,hm.sum,sub_zero] at hh
  change _ - vector S z _ + (∑ v, vector S z v) ≤ c
  linarith only [hh,hw]

theorem total_charge {F : Index D → ℝ} (hF : ∀ i, 0 < F i) (hD : 0 < D)
    (hs : Supported S x) (ht : Supported S y)
    (hx : ∀ p : ℕ, ∀ [Fact p.Prime], (primePlace p).abv x ≤ 1)
    (hy : ∀ p : ℕ, ∀ [Fact p.Prime], (primePlace p).abv y ≤ 1)
    (hne : ∀ i : Index D, point x y i ≠ 0)
    (he : ∀ i, F i ≤ realPlace.abv (monomial x y (if i = origin hD then corner D else i.val))) :
    (∑ i, ((infinity S).val.weight * log (F i) - vector S (point x y i) (infinity S) +
      ∑ v, vector S (point x y i) v)) ≤ log (realPlace.abv (monomial x y (corner D))) := by
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      charge (hF i) hD hs ht hx hy i (hne i) (he i)

end Grid

end TruthMines.IndependentBases
