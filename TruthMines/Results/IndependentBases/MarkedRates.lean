module

public import TruthMines.Results.IndependentBases.Divisors
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# The product formula on growth rates

For two sequences of S-units over the rationals, agreement of
all the finite growth rates forces agreement at infinity.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open Core.NumberTheory Arith Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.NumberTheory.Transcendence.CurvePeriods

def infinity (S : Marks ℚ) : S := ⟨realPlace,trivial⟩

theorem prime_of_not_real {v : Place ℚ} (hv : v ≠ realPlace) :
    ∃ (p : ℕ) (_ : Fact p.Prime), v = primePlace p := by
  cases h : v.base with
  | none => exact (hv (Place.rat_base_injective h)).elim
  | some p =>
    let : Fact p.val.Prime := ⟨p.property⟩
    refine ⟨p.val,inferInstance,Place.rat_base_injective ?_⟩
    rw [h,primePlace,Place.base_fin]
    exact congrArg some (Subtype.ext (PPlace.ofHom p.val (algebraMap ℚ ℚ_[p.val])).property.symm)

variable [Sampling] {x y : ℕ → ℚ}

theorem marked_limit (S : Marks ℚ) (hx : Moderate x) :
    Tendsto (fun n => (∑ v, vector S (x n) v) / n) along
      (𝓝 (∑ v : S, rate v.val x)) := by
  simp only [Finset.sum_div,vector,localSize,Place.rat_weight,one_mul]
  exact tendsto_finsetSum _ fun v _ => rate_limit _ hx

private theorem sum_rates {S : Marks ℚ} (hx : Moderate x) (h : ∀ n, Supported S (x n)) :
    ∑ v : S, rate v.val x = 0 := by
  apply tendsto_nhds_unique (marked_limit S hx)
  simpa only [(h _).sum,zero_div] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := along))

theorem same_real (hx : x ∈ shifts ℚ) (hy : y ∈ shifts ℚ)
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], rate (primePlace p) x = rate (primePlace p) y) :
    rate realPlace x = rate realPlace y := by
  let u (b : Bool) := if b then x else y
  have hu : ∀ b, u b ∈ shifts ℚ := by intro b; cases b; exact hy; exact hx
  obtain ⟨S,hS⟩ := common_marks hu
  have hx' := sum_rates hx.1 (hS true)
  have hy' := sum_rates hy.1 (hS false)
  have hs : (∑ v : S, (rate v.val x - rate v.val y)) = 0 := by
    rw [Finset.sum_sub_distrib,hx',hy',sub_self]
  rw [Finset.sum_eq_single (infinity S) ?_ (by simp)] at hs
  · exact sub_eq_zero.mp hs
  · intro v _ hv
    obtain ⟨p,hp,he⟩ := prime_of_not_real (show v.val ≠ realPlace from
      fun ht => hv (Subtype.ext ht))
    rw [he,h p,sub_self]

theorem marked_limit_of_small_primes (S : Marks ℚ) (hx : Moderate x)
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], rate (primePlace p) x = 0) :
    Tendsto (fun n => (∑ v, vector S (x n) v) / n) along (𝓝 (rate realPlace x)) := by
  have ht := marked_limit S hx
  rw [Finset.sum_eq_single (infinity S) ?_ (by simp)] at ht
  · exact ht
  · intro v _ hv
    obtain ⟨p,hp,he⟩ := prime_of_not_real (show v.val ≠ realPlace from
      fun hh => hv (Subtype.ext hh))
    rw [he,h p]

end TruthMines.IndependentBases
