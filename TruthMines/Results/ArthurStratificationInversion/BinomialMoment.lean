-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.DynkinTwoKloosterman
public import TruthMines.Results.ArthurStratificationInversion.FiberEvaluation
import Mathlib.Tactic

/-! Evaluation of the surviving binomial quotient characters. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial
open scoped BigOperators Classical Polynomial

/-- A signed separator moment, before inflation from the residue field. -/
def signedSeparator {q a b₀ : ℕ} (ζ : Fin (b₀ - 1) → ℤ) (i : Fin (b₀ - 1)) : ZMod q :=
  (-1 : ZMod q) ^ ((i.1 + 1) * a) * (ζ i : ZMod q)

def binomialRelation {q : ℕ} (a : ℕ) (t : (ZMod q)ˣ) : (ZMod q)[X] :=
  X ^ a - C (t : ZMod q)

theorem binomialRelation_monic {q : ℕ} (a : ℕ) (ha : a ≠ 0) (t : (ZMod q)ˣ) :
    (binomialRelation a t).Monic := monic_X_pow_sub_C _ ha

theorem binomialRelation_natDegree {q : ℕ} [Fact (1 < q)] (a : ℕ)
    (t : (ZMod q)ˣ) : (binomialRelation a t).natDegree = a :=
  natDegree_X_pow_sub_C

theorem binomialRoot_pow {q : ℕ} (a : ℕ) (t : (ZMod q)ˣ) :
    let P := binomialRelation a t
    AdjoinRoot.root P ^ a = AdjoinRoot.of P (t : ZMod q) := by
  let P := binomialRelation a t
  have h := AdjoinRoot.eval₂_root P
  change (X ^ a - C (t : ZMod q)).eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P) = 0 at h
  apply sub_eq_zero.mp
  simpa [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] using h

theorem binomialRoot_isUnit {q : ℕ} {a : ℕ} (ha : 0 < a) (t : (ZMod q)ˣ) :
    IsUnit (AdjoinRoot.root (binomialRelation a t)) := by
  let P := binomialRelation a t
  let x := AdjoinRoot.root P
  let y := x ^ (a - 1) * AdjoinRoot.of P (↑t⁻¹ : ZMod q)
  have hxy : x * y = 1 := by
    dsimp [y]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha,
      show x ^ a = AdjoinRoot.of P (t : ZMod q) from binomialRoot_pow a t,
      ← map_mul, Units.mul_inv, map_one]
  exact ⟨⟨x, y, hxy, (mul_comm _ _).trans hxy⟩, rfl⟩

/-- A root power reduces to one standard basis vector, with a scalar from the binomial. -/
theorem binomialRoot_any_pow {q : ℕ} (a : ℕ) (t : (ZMod q)ˣ) (p : ℕ) :
    let P := binomialRelation a t
    AdjoinRoot.root P ^ p =
      AdjoinRoot.of P ((t : ZMod q) ^ (p / a)) * AdjoinRoot.root P ^ (p % a) := by
  let P := binomialRelation a t
  let x := AdjoinRoot.root P
  calc
    x ^ p = x ^ (a * (p / a) + p % a) := by rw [Nat.div_add_mod]
    _ = _ := by
      rw [pow_add, pow_mul, binomialRoot_pow, map_pow]

/-- Functional supported only at the basis coordinate 1. -/
def binomialMoment {q : ℕ} (a : ℕ) (ha : a ≠ 0) (t : (ZMod q)ˣ) (m₀ : ZMod q) :
    AdjoinRoot (binomialRelation a t) →ₗ[ZMod q] ZMod q :=
  rootLinearMoment q (binomialRelation a t) (binomialRelation_monic a ha t)
    (fun i => if i.1 = 0 then m₀ else 0)

theorem binomialMoment_pow {q : ℕ} [Fact (1 < q)] (a : ℕ) (ha : 0 < a)
    (t : (ZMod q)ˣ) (m₀ : ZMod q) (p : ℕ) :
    binomialMoment a ha.ne' t m₀ (AdjoinRoot.root (binomialRelation a t) ^ p) =
      if a ∣ p then (t : ZMod q) ^ (p / a) * m₀ else 0 := by
  let P := binomialRelation a t
  let m : Fin P.natDegree → ZMod q := fun i => if i.1 = 0 then m₀ else 0
  have hi : p % a < P.natDegree := by rw [binomialRelation_natDegree]; exact Nat.mod_lt _ ha
  unfold binomialMoment
  rw [binomialRoot_any_pow a t p, rootLinearMoment_mul_scalar]
  have hm := rootLinearMoment_pow q P (binomialRelation_monic a ha.ne' t) m ⟨p % a, hi⟩
  change rootLinearMoment q P (binomialRelation_monic a ha.ne' t) m
    (AdjoinRoot.root P ^ (p % a)) = m ⟨p % a, hi⟩ at hm
  rw [hm]
  simp [m, Nat.dvd_iff_mod_eq_zero]

end TruthMines.Results.ArthurStratificationInversion
