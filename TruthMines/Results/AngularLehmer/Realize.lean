module

public import TruthMines.Results.AngularLehmer.Threshold
public import Mathlib.NumberTheory.MahlerMeasure

/-!
# Unequal Mahler measures force a nonzero integral first exponent
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

/-- The power sums for a monic polynomial. Roots at zero are harmless. -/
structure Traces (p : Polynomial ℤ) (U : Series) : Prop where
  monic : p.Monic
  logder : reciprocal p * U = -euler (reciprocal p)

def Realized (U : Series) :=
  ∃ (p q : Polynomial ℤ) (u v : Series), Traces p u ∧ Traces q v ∧
    (overC p).mahlerMeasure ≠ (overC q).mahlerMeasure ∧ U = u-v

variable {p q : Polynomial ℤ} {u v U : Series}

theorem Traces.one (h : Traces p u) : constantCoeff (reciprocal p) = 1 := by
  rw [reciprocal_constant,h.monic.leadingCoeff,Int.cast_one]

theorem Traces.zero (h : Traces p u) : constantCoeff u = 0 := by
  have he := congrArg constantCoeff h.logder
  simpa [euler,h.one] using he

theorem Traces.mul (h : Traces p u) (g : Traces q v) : Traces (p*q) (u+v) := by
  refine ⟨h.monic.mul g.monic,?_⟩
  have eq : reciprocal (p*q) = reciprocal p * reciprocal q := by
    simp only [reciprocal,overC,Polynomial.map_mul,Polynomial.reverse_mul_of_domain,Polynomial.coe_mul]
  rw [eq,euler_mul]
  linear_combination reciprocal q * h.logder + reciprocal p * g.logder

theorem measure_pow (p : Polynomial ℂ) (n : ℕ) :
    (p ^ n).mahlerMeasure = p.mahlerMeasure ^ n := by
  induction n <;> simp [pow_succ,Polynomial.mahlerMeasure_mul, *]

private theorem pad (p : Polynomial ℂ) (n : ℕ) :
    (p * Polynomial.X^n).mahlerMeasure = p.mahlerMeasure := by
  have hx : (Polynomial.X : Polynomial ℂ).mahlerMeasure = 1 := by
    simpa using Polynomial.mahlerMeasure_X_sub_C (0 : ℂ)
  rw [Polynomial.mahlerMeasure_mul,measure_pow,hx,one_pow,mul_one]

private theorem apart (h : Traces p u) (g : Traces q v)
    (ne : (overC p).mahlerMeasure ≠ (overC q).mahlerMeasure) :
    reciprocal p ≠ reciprocal q := by
  intro he
  let a := overC p
  let b := overC q
  have ha : a ≠ 0 := (h.monic.map _).ne_zero
  have hb : b ≠ 0 := (g.monic.map _).ne_zero
  have hr : (a * Polynomial.X^b.natDegree).reverse = (b * Polynomial.X^a.natDegree).reverse := by
    rw [Polynomial.reverse_mul_X_pow,Polynomial.reverse_mul_X_pow]
    exact Polynomial.coe_injective ℂ he
  have hw : a * Polynomial.X^b.natDegree = b * Polynomial.X^a.natDegree := by
    rw [Polynomial.reverse,Polynomial.reverse,Polynomial.natDegree_mul ha (by simp),
      Polynomial.natDegree_mul hb (by simp),Polynomial.natDegree_X_pow,
      Polynomial.natDegree_X_pow,add_comm b.natDegree] at hr
    simpa only [Polynomial.reflect_reflect] using congrArg (Polynomial.reflect (a.natDegree+b.natDegree)) hr
  apply ne
  exact (pad a _).symm.trans ((congrArg Polynomial.mahlerMeasure hw).trans (pad b _))

private theorem integral (p : Polynomial ℤ) (n : ℕ) :
    ∃ a : ℤ, coeff n (reciprocal p) = a := by
  rw [reciprocal,Polynomial.coeff_coe,Polynomial.coeff_reverse,overC,Polynomial.coeff_map]
  exact ⟨_,rfl⟩

theorem Realized.first (h : Realized U) :
    ∃ n : ℕ, ∃ a : ℤ, 0 < n ∧ a ≠ 0 ∧ ZeroBelow n U ∧ coeff n U = a * (n:ℂ) := by
  obtain ⟨p,q,u,v,hp,hq,ne,rfl⟩ := h
  have ex : ∃ n, coeff n (reciprocal p - reciprocal q) ≠ 0 := by
    by_contra! h
    exact apart hp hq ne (sub_eq_zero.mp (by ext n; rw [h n,map_zero]))
  let n := Nat.find ex
  have hne : coeff n (reciprocal p - reciprocal q) ≠ 0 := Nat.find_spec ex
  have hmin : ZeroBelow n (reciprocal p - reciprocal q) :=
    fun j hj => by_contra (Nat.find_min ex hj)
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro en; rw [en] at hne; simp [hp.one,hq.one] at hne)
  have hx : (u-v) * reciprocal p =
      -euler (reciprocal p - reciprocal q) - (reciprocal p - reciprocal q) * v := by
    rw [show euler (reciprocal p - reciprocal q) =
      euler (reciprocal p) - euler (reciprocal q) by simp [euler,mul_sub]]
    linear_combination hp.logder - hq.logder
  have hv (i : ℕ) (hi : i ≤ n) : coeff i ((u-v) * reciprocal p) =
      -(coeff i (reciprocal p - reciprocal q) * i) := by
    rw [hx,map_sub,map_neg,coeff_euler,
      (show ZeroBelow i (reciprocal p - reciprocal q) from fun j hj => hmin j (hj.trans_le hi)).nth,
      hq.zero,mul_zero,sub_zero]
  have hz : ZeroBelow n (u-v) := by
    apply zeroBelow_of_mul (show constantCoeff (reciprocal p) ≠ 0 by rw [hp.one]; simp)
    intro k hk; rw [hv k hk.le,hmin k hk,zero_mul,neg_zero]
  obtain ⟨a,ha⟩ := integral p n
  obtain ⟨b,hb⟩ := integral q n
  rw [map_sub,ha,hb] at hne
  refine ⟨n,b-a,hn,sub_ne_zero.mpr (fun e => hne (by rw [e,sub_self])),hz,?_⟩
  have he := hv n le_rfl
  rw [hz.nth,hp.one,mul_one,map_sub,map_sub,ha,hb] at he
  rw [map_sub,he,Int.cast_sub]; ring

end TruthMines.Results.AngularLehmer
