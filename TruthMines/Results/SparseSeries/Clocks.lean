module

public import TruthMines.Results.SparseSeries.Budget
public import TruthMines.Results.MahlerPeriods.AnalyticValues

/-!
# Powers of small algebraic parameters

A fixed finite list of small parameters pays for every quotient in
the exponent division. Include a second parameter at each base to
pay back the common scaling on multiplication of the constant row.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)
open scoped Classical Topology

variable {K I ι : Type} [Field K] [NumberField K] [Fintype I] (σ : K →ₐ[ℚ] ℂ)
    (α : I → K) {H : ℝ} (s : Scaling K H) {L p : ℕ}

def tick (β : K) (n : ℕ) := σ (β ^ n)

theorem tick_generated (β : K) : Generated (tick σ β) := by
  apply generated_of_linearHeight (u := fun n => β^n)
  exact ⟨height β, height_nonneg _, Eventually.of_forall fun n => by rw [height_pow, mul_comm]⟩

theorem tick_small [Sampling] {β : K} (h : ‖σ β‖ ≤ exp (-1)) :
    tick σ β ∈ growth (-1) := by
  apply mem_growth
  apply Eventually.of_forall
  intro n
  rw [tick, map_pow, norm_pow, scale, mul_comm, exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem uniform_power (hα : ∀ i, ‖σ (α i)‖ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ ∀ i, ‖σ (α i ^ L)‖ ≤ δ := by
  have ht (i : I) := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg _) (hα i)).eventually (ge_mem_nhds hδ)
  obtain ⟨L,hL,he⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr ht)).exists
  exact ⟨L,hL,fun i => by rw [map_pow, norm_pow]; exact he i⟩

theorem scaled_power (hα : ∀ i, ‖σ (α i ^ L)‖ ≤ exp (-1)) :
    ∃ p : ℕ, 0 < p ∧ ∀ i, ‖σ ((s.B : K) * (α i ^ L)^p)‖ ≤ exp (-1) := by
  have hb : (0 : ℝ) < s.B := by exact_mod_cast s.pos
  obtain ⟨p,hp,h⟩ := uniform_power σ (fun i => α i ^ L)
    (fun i => (hα i).trans_lt (exp_lt_one_iff.mpr (by norm_num)))
    (div_pos (exp_pos (-1)) hb)
  refine ⟨p,hp, fun i => ?_⟩
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_comm]
  exact (le_div_iff₀ hb).mp (h i)

variable [Sampling] {F : IntermediateField ℚ ℂ} {x : ι → ℕ → ℚ}

structure Clocks (L p : ℕ) (F : IntermediateField ℚ ℂ) (x : ι → ℕ → ℚ) : Prop where
  regular : ∀ i, tick σ (α i ^ L) ∈ parameters F x
  scaled : ∀ i, tick σ ((s.B : K) * (α i ^ L)^p) ∈ parameters F x

private theorem powers {z : ℕ → ℂ} (hz : z ∈ parameters F x) (q : ℕ) :
    z^q ∈ level F x 0 := by
  apply Submodule.mem_iSup_of_mem q
  rw [pow_zero, one_mul]
  exact Submodule.pow_mem_pow _ hz _

variable {α σ s}

theorem Clocks.product (h : Clocks σ α s L p F x) (q : I → ℕ) :
    (fun n => σ (removed α (L*n) q)) ∈ level F x 0 := by
  have he : (fun n => σ (removed α (L*n) q)) =
      ∏ i, tick σ (α i ^ L) ^ (q i) := by
    funext n
    simp only [removed, pow_mul, map_prod, map_pow, Finset.prod_apply, Pi.pow_apply, tick]
  rw [he]
  have hm (t : Finset I) : ∏ i ∈ t, tick σ (α i ^ L) ^ (q i) ∈ level F x 0 := by
    induction t using Finset.induction_on with
    | empty => rw [prod_empty]; exact level_one F x 0
    | @insert i t hi ih =>
      rw [prod_insert hi]
      exact level_mul (k := 0) (l := 0) (Submodule.mul_mem_mul (powers (h.regular i) _) ih)
  exact hm univ

theorem Clocks.funded (h : Clocks σ α s L p F x) (q : I → ℕ) (i : I) (hi : p ≤ q i) :
    (fun n => (s.B : ℂ)^n * σ (removed α (L*n) q)) ∈ level F x 0 := by
  let r (k : I) := q k - if k = i then p else 0
  have hr (k : I) : q k = (if k = i then p else 0) + r k := by
    unfold r
    split
    · subst k; omega
    · omega
  have he : (fun n => (s.B : ℂ)^n * σ (removed α (L*n) q)) =
      tick σ ((s.B : K) * (α i ^ L)^p) * (fun n => σ (removed α (L*n) r)) := by
    funext n
    have hc : removed α (L*n) q = (α i ^ L)^(p*n) * removed α (L*n) r := by
      unfold removed
      conv_lhs => arg 2; ext k; rw [hr k, pow_add]
      rw [prod_mul_distrib]
      simp [← pow_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hc, Pi.mul_apply, tick, mul_pow, pow_mul _ p n]
    simp only [map_mul, map_pow, map_natCast, mul_assoc]
  rw [he]
  have hz : tick σ ((s.B : K) * (α i ^ L)^p) ∈ level F x 0 := by
    simpa only [pow_one] using powers (h.scaled i) 1
  exact level_mul (k := 0) (l := 0) (Submodule.mul_mem_mul hz (h.product r))

end TruthMines.SparseSeries
