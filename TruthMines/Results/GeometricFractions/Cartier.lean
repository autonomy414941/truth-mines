module

public import TruthMines.Results.GeometricFractions.Box

/-!
# Extracting a residue class of coefficients

A factor in T^q passes through coefficient extraction, with T^q
replaced by T. The scale q may change at each step.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

variable {K : Type} [Field K] {q r : ℕ}

def takeClass (q r : ℕ) (p : K[X]) : K[X] :=
  ∑ j ∈ range (p.natDegree + 1), Polynomial.monomial j (p.coeff (q*j+r))

theorem take_coeff (hq : 0 < q) (r : ℕ) (p : K[X]) (k : ℕ) :
    (takeClass q r p).coeff k = p.coeff (q*k+r) := by
  simp only [takeClass,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  rw [sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [mem_range] at h
    have := Nat.le_mul_of_pos_left k hq
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

open PowerSeries

theorem take_mul (hq : 0 < q) (hr : r < q) (p : K[X]) (g : K⟦X⟧) (n : ℕ) :
    coeff n (g * (takeClass q r p : K⟦X⟧)) =
      coeff (q*n+r) (expand q hq.ne' g * (p : K⟦X⟧)) := by
  have prod (f g : K⟦X⟧) (n : ℕ) : coeff n (f * g) =
      ∑ i ∈ range n.succ, coeff i f * coeff (n-i) g := by
    rw [coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g) n
  rw [prod,prod]
  refine sum_of_injOn (fun i => q*i) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h)
    ?_ ?_ ?_
  · intro i hi
    have := Nat.mul_le_mul_left q (Nat.le_of_lt_succ (mem_range.mp hi))
    exact mem_range.mpr (by dsimp; omega)
  · intro i hi hne
    have h : ¬ q ∣ i := by
      rintro ⟨j,rfl⟩
      apply hne
      refine ⟨j,mem_range.mpr ?_,rfl⟩
      by_contra! h
      have hh := Nat.mul_le_mul_left q h
      rw [Nat.mul_succ] at hh
      rw [mem_range] at hi
      omega
    rw [coeff_expand_of_not_dvd q hq.ne' g h,zero_mul]
  · intro i hi
    have h := Nat.mul_le_mul_left q (Nat.le_of_lt_succ (mem_range.mp hi))
    have he : q*(n-i)+r = q*n+r-q*i := by rw [Nat.mul_sub]; omega
    rw [coeff_expand_mul,Polynomial.coeff_coe,Polynomial.coeff_coe,take_coeff hq,he]

end TruthMines.GeometricFractions
