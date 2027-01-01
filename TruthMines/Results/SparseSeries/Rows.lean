module

public import TruthMines.Results.SparseSeries.IntegralBudget
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ResidueFamily

/-!
# From algebraic products to rational residue families

Keep every coordinate in an integral basis and also the unscaled
constant one. The scaling base depends only on the height budget
and the field.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith.IntegralBasisHeight
open Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables (Powers)
open TruthMines.Core.Combinatorics.Words (Sampling along along_le)
open scoped Classical Topology NumberField

variable {K J : Type} [Field K] [NumberField K] {H : ℝ} {m : ℕ}

structure Scaling (K : Type) [Field K] [NumberField K] (H : ℝ) where
  B : ℕ
  pos : 0 < B
  bound : ∀ n : ℕ, 1 ≤ n → ∀ x : K, height x ≤ H * n → ∀ i, ‖(NumberField.integralBasis K).repr x i‖ ≤ (B : ℝ) ^ n

theorem scaling_exists (K : Type) [Field K] [NumberField K] (H : ℝ) :
    Nonempty (Scaling K H) := by
  obtain ⟨B,hB,h⟩ := coordinate_scale K H
  exact ⟨B,hB,h⟩

abbrev index (K : Type) [Field K] [NumberField K] (J : Type) (m : ℕ) :=
  Option (Free.ChooseBasisIndex ℤ (𝓞 K) × Powers J m)

def counts (a : Powers J m) (j : J) : ℕ := (a j).val

variable (s : Scaling K H) (u : (J → ℕ) → ℕ → K)

def row (m : ℕ) : index K J m → ℕ → ℚ
  | none => 1
  | some (i,a) => fun n => (NumberField.integralBasis K).repr (u (counts a) n) i / (s.B : ℚ)^n

private theorem row_norm {n d : ℕ} (hn : 1 ≤ n)
    (h : ∀ a : Powers J m, Covers d (H*n) (u (counts a) n)) :
    ∀ i : index K J m, ‖row s u m i n‖ ≤ 1 := by
  rintro (_|⟨i,a⟩)
  · simp [row]
  change ‖(NumberField.integralBasis K).repr _ i / (s.B : ℚ)^n‖ ≤ 1
  rw [norm_div, norm_pow, ← Rat.norm_cast_real (s.B : ℚ), Rat.cast_natCast, Real.norm_natCast]
  rw [div_le_one (by have := s.pos; positivity)]
  exact s.bound n hn _ (h a).ht i

private theorem row_den {n d : ℕ}
    (h : ∀ a : Powers J m, Covers d (H*n) (u (counts a) n)) :
    ∀ i : index K J m, ∃ p : ℤ, (p : ℚ) = ((d * s.B^n : ℕ) : ℚ) * row s u m i n := by
  rintro (_|⟨i,a⟩)
  · exact ⟨(d * s.B^n : ℕ), by simp [row]⟩
  obtain ⟨p,hp⟩ := integral_coord _ d (h a).integral i
  refine ⟨p, ?_⟩
  rw [hp, Nat.cast_mul, Nat.cast_pow, row, mul_assoc,
    mul_div_cancel₀ _ (by have := s.pos; positivity)]

variable [Sampling]

def Covered : Prop := ∀ m : ℕ, ∀ᶠ n : ℕ in along, ∃ d : ℕ,
    ∀ a : Powers J m, Covers d (H*n) (u (counts a) n)

variable {u}

theorem Covered.bounded (hu : Covered (H := H) u) (m : ℕ) (i : index K J m) :
    complexify (row s u m i) ∈ growth 0 := by
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [hu m, (eventually_ge_atTop 1).filter_mono along_le] with n hn h1
  obtain ⟨d,hd⟩ := hn
  rw [complexify_apply, Complex.norm_ratCast, ← Real.norm_eq_abs, Rat.norm_cast_real,
    scale_zero, one_mul]
  exact row_norm s u h1 hd i

theorem Covered.height (hu : Covered (H := H) u) (m : ℕ) :
    HeightBound (row s u m) (H + log s.B) := by
  obtain ⟨E,hE,h⟩ := eventually_iff_exists_mem.mp (hu m)
  choose! d hd using h
  choose! p hp using fun n hn => row_den s u (hd n hn)
  refine ⟨fun n => (d n * s.B^n : ℕ), p, ?_⟩
  filter_upwards [hE, (eventually_ge_atTop 1).filter_mono along_le] with n hn h1
  have ha := hd n hn 0
  have hb : (d n : ℝ) ≤ scale H n :=
    (log_le_iff_le_exp (by exact_mod_cast ha.pos)).mp ha.small
  have hb' : ((d n * s.B^n : ℕ) : ℝ) ≤ scale (H + log s.B) n := by
    rw [scale_add, Nat.cast_mul, Nat.cast_pow, scale, scale, mul_comm (log _),
      exp_nat_mul, exp_log (by exact_mod_cast s.pos)]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have := s.pos
  have := ha.pos
  refine ⟨by positivity, by rw [Int.norm_natCast]; exact hb', fun i => ?_⟩
  rw [Int.cast_natCast]
  refine ⟨hp n hn i, ?_⟩
  rw [← Int.norm_cast_rat, hp n hn i, norm_mul,
    ← Rat.norm_cast_real ((d n * s.B^n : ℕ) : ℚ), Rat.cast_natCast, Real.norm_natCast]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (row_norm s u h1 (hd n hn) i)).trans hb'

def family [Fintype J] (hH : 0 ≤ H) (hu : Covered (H := H) u) :
    ResidueFamily (H + log s.B) where
  I := index K J
  v := row s u
  nonneg := add_nonneg hH (log_natCast_nonneg _)
  one _ := ⟨none,rfl⟩
  mono := by
    intro m l h
    rintro _ ⟨(_|⟨i,a⟩),rfl⟩
    · exact ⟨none,rfl⟩
    exact ⟨some (i, fun j => ⟨(a j).val, (a j).isLt.trans_le (Nat.succ_le_succ h)⟩),rfl⟩
  bounded := hu.bounded s
  height := hu.height s
  poly := by
    refine ⟨Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) + 1, Fintype.card J, fun m => ?_⟩
    change Fintype.card (Option (Free.ChooseBasisIndex ℤ (𝓞 K) × (J → Fin (m + 1)))) ≤ _
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, add_mul, one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _

end TruthMines.SparseSeries
