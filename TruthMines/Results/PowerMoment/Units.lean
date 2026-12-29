module

public import TruthMines.Results.PowerMoment.Integral
public import TruthMines.Core.NumberTheory.AdelicPlaceCharges

/-! # A primitive vector has a unit at every finite place -/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open TruthMines.Core.NumberTheory.AdelicPlaceCharges (contribution contribution_fin contribution_inf contribution_mean
  ord ord_dvd ord_nat int_le step_le_ord)
open scoped Classical
noncomputable section
namespace PowerMoment

private lemma gcd_small (v : FinPlace ℚ) (m n : ℕ) (hm : v.abv m < 1) (hn : v.abv n < 1) :
    v.abv (m.gcd n) < 1 := by
  have he : (m.gcd n : ℚ) = (m:ℚ)*m.gcdA n + (n:ℚ)*m.gcdB n := by
    exact_mod_cast Nat.gcd_eq_gcd_ab m n
  rw [he]
  refine (v.isNonarchimedean _ _).trans_lt ?_
  rw [map_mul,map_mul]
  exact max_lt
    ((mul_le_of_le_one_right (v.abv.nonneg _) (int_le v _)).trans_lt hm)
    ((mul_le_of_le_one_right (v.abv.nonneg _) (int_le v _)).trans_lt hn)

lemma Primitive.unit {x : Triple} (h : Primitive x) (v : FinPlace ℚ) :
    ∃ k, v.abv (x k) = 1 := by
  by_contra! hn
  have hs (k) := (TruthMines.Core.NumberTheory.AdelicPlaceCharges.nat_le v (x k)).lt_of_ne (hn k)
  have he : Nat.gcd (x 0) (Nat.gcd (x 1) (x 2)) = 1 := by
    apply h
    intro k
    fin_cases k
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have ht := gcd_small v _ _ (hs 0) (gcd_small v _ _ (hs 1) (hs 2))
  rw [he,Nat.cast_one,map_one] at ht
  exact lt_irrefl _ ht

lemma unit_signed {z : Dirs} (h : Primitive (fun k => (z k).natAbs)) (v : FinPlace ℚ) :
    ∃ k, v.abv (z k) = 1 := by
  obtain ⟨k,hk⟩ := h.unit v
  refine ⟨k,?_⟩
  rw [← Int.cast_natCast,Int.natCast_natAbs] at hk
  rcases le_total 0 (z k) with hh|hh
  · rwa [abs_of_nonneg hh] at hk
  · rwa [abs_of_nonpos hh,Int.cast_neg,map_neg_eq_map] at hk

end PowerMoment
