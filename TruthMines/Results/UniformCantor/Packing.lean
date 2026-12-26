module

public import TruthMines.Results.UniformCantor.Statement
public import TruthMines.Results.UniformCantor.Collision
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Encoding the integer words by polynomials
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UniformCantor

open scoped Classical
open Finset

open PowerSeries

def castSeries := PowerSeries.map (Int.castRingHom ℝ)

variable {S : Finset ℕ} {q : ℕ}

def pack (x : Words S q) : Polynomial ℤ :=
  ∑ i : S, Polynomial.C (value (x i)) * Polynomial.X ^ i.val

theorem pack_at (x : Words S q) (i : S) : (pack x).coeff i.val = value (x i) := by
  simp [pack,Polynomial.finsetSum_coeff]

theorem pack_inj : Function.Injective (pack (S := S) (q := q)) := by
  intro x y he
  funext i
  apply value_inj
  rw [← pack_at,← pack_at,he]

private theorem pack_outside (x : Words S q) {i : ℕ} (hi : i ∉ S) : (pack x).coeff i = 0 := by
  rw [pack,Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun j _ => ?_
  have h : i ≠ j.val := fun he => hi (he ▸ j.property)
  rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right h]

theorem length_sub (x y : Words S q) : length (pack x - pack y) ≤ #S * (2*q) := by
  have hs : (pack x - pack y).support ⊆ S := by
    intro i hi
    by_contra h
    exact (Polynomial.mem_support_iff.mp hi) (by
      rw [Polynomial.coeff_sub,pack_outside x h,pack_outside y h,sub_self])
  rw [length]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans ?_
  rw [← sum_const_nat (s := S) (m := 2*q) (f := fun _ => 2*q) (by simp)]
  refine sum_le_sum fun i hi => ?_
  let j : S := ⟨i,hi⟩
  have hx : (pack x).coeff i = value (x j) := pack_at x j
  have hy : (pack y).coeff i = value (y j) := pack_at y j
  rw [Polynomial.coeff_sub,hx,hy]
  have h₁ := abs_le.mp (value_bound (x j))
  have h₂ := abs_le.mp (value_bound (y j))
  omega

def offset (H : PowerSeries ℝ) (n s : ℕ) : ℝ := if s ≤ n then coeff (n-s) H else 0

theorem pack_mul (x : Words S q) (H : PowerSeries ℝ) (n : ℕ) :
    coeff n (castSeries ↑(pack x) * H) =
      ∑ i : S, offset H n i.val * value (x i) := by
  rw [pack,← Polynomial.coeToPowerSeries.ringHom_apply,map_sum,map_sum,sum_mul,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_pow,Polynomial.coe_X,castSeries,
    map_mul (PowerSeries.map (Int.castRingHom ℝ)),map_C,map_pow (PowerSeries.map _),map_X,
    mul_assoc,coeff_C_mul,coeff_X_pow_mul',Int.coe_castRingHom,offset,mul_comm]

end TruthMines.Results.UniformCantor
