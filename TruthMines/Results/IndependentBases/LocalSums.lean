module

public import TruthMines.Results.IndependentBases.Ordinary

/-!
# Coincidence of integer power series at a prime

For each truncation we record equality modulo the corresponding
power of the base in the local integers. This formulation also
allows the two truncation lengths to be different.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith PadicDynamics Filter Real Topology
open scoped Classical

open Core.Combinatorics.Words TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

variable {a p : ℕ} [hp : Fact p.Prime] {d e : ℕ → ℤ}

theorem prime_add {x y : ℚ} {r : ℝ} (h : (primePlace p).abv x ≤ r)
    (h' : (primePlace p).abv y ≤ r) : (primePlace p).abv (x+y) ≤ r :=
  ((primePlace p).isNonarchimedean (by simp [primePlace]) _ _).trans (max_le h h')

theorem prime_sub {x y : ℚ} {r : ℝ} (h : (primePlace p).abv x ≤ r)
    (h' : (primePlace p).abv y ≤ r) : (primePlace p).abv (x-y) ≤ r := by
  rw [sub_eq_add_neg]
  exact prime_add h (by rwa [map_neg_eq_map])

theorem prime_int (p : ℕ) [Fact p.Prime] (x : ℤ) : (primePlace p).abv x ≤ 1 := by
  rw [at_prime,Rat.cast_intCast]
  exact Padic.norm_int_le_one _

theorem prime_nat (p : ℕ) [Fact p.Prime] (x : ℕ) : (primePlace p).abv x ≤ 1 := by
  simpa only [Int.cast_natCast] using prime_int p x

theorem chunk_unit (p : ℕ) [Fact p.Prime] (a : ℕ) (d : ℕ → ℤ) (i m : ℕ) :
    (primePlace p).abv (chunk (a : ℚ) Int.cast d i m) ≤ 1 := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [chunk_succ]
    exact prime_add (prime_int p _) (by
      rw [map_mul]
      exact (mul_le_of_le_one_left ((primePlace p).abv.nonneg _) (prime_nat p a)).trans (ih _))

def series (a : ℕ) (d : ℕ → ℤ) (m : ℕ) : ℚ := chunk a Int.cast d 0 m

def agreesAt (p : ℕ) [Fact p.Prime] (a : ℕ) (d e : ℕ → ℤ) : Prop :=
  ∀ m : ℕ, (primePlace p).abv (series a d m - series a e m) ≤ (primePlace p).abv a ^ m

theorem truncate (p : ℕ) [Fact p.Prime] (a : ℕ) (d : ℕ → ℤ) {m k : ℕ} (h : m ≤ k) :
    (primePlace p).abv (series a d k - series a d m) ≤ (primePlace p).abv a ^ m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [series,series,chunk_add,add_sub_cancel_left,map_mul,map_pow]
  exact mul_le_of_le_one_right (by positivity) (chunk_unit p a d _ j)

theorem agreesAt.truncate (h : agreesAt p a d e) {m k l : ℕ} (hk : m ≤ k) (hl : m ≤ l) :
    (primePlace p).abv (series a d k - series a e l) ≤ (primePlace p).abv a ^ m := by
  rw [show series a d k - series a e l =
    (series a d k - series a d m) + (series a d m - series a e m) -
      (series a e l - series a e m) by abel]
  exact prime_sub (prime_add (IndependentBases.truncate p a d hk) (h m))
    (IndependentBases.truncate p a e hl)

theorem agreesAt.of_truncations [Sampling] {k l : ℕ → ℕ}
    (hk : Tendsto k along atTop) (hl : Tendsto l along atTop)
    {x : ℕ → ℚ} (he : ∀ᶠ n in along, x n = series a d (k n) - series a e (l n))
    (hv : Tendsto (fun n => (primePlace p).abv (x n)) along (𝓝 0)) (ha : a ≠ 0) :
    agreesAt p a d e := by
  intro m
  have hp' : 0 < (primePlace p).abv a ^ m :=
    pow_pos ((primePlace p).abv.pos (Nat.cast_ne_zero.mpr ha)) _
  obtain ⟨n,hk',hl',he',hb⟩ := ((hk.eventually (eventually_ge_atTop m)).and
    ((hl.eventually (eventually_ge_atTop m)).and (he.and (hv.eventually (ge_mem_nhds hp'))))).exists
  rw [show series a d m - series a e m =
    x n + (series a e (l n) - series a e m) - (series a d (k n) - series a d m)
    by rw [he']; abel]
  exact prime_sub (prime_add hb (IndependentBases.truncate p a e hl'))
    (IndependentBases.truncate p a d hk')

end TruthMines.IndependentBases
