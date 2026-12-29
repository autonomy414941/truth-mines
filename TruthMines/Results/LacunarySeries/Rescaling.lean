module

public import TruthMines.Results.LacunarySeries.Representatives

/-!
# Changing the point within a power class

When `z ^ d = β ^ m`, write the exponents on one residue class as
`r + d * q k`. The new exponents `m * q k` have at least the original
gap ratio. The two logarithmic cutoffs differ only by a fixed offset,
which cannot change the germ of the prefix on a filter avoiding the
original support.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open Filter
open scoped Classical Topology

variable {z : ℂ} {G : Filter ℝ} {β : ℂ} {d m r : ℕ} {v q : ℕ → ℕ} {a : ℝ}

theorem logRate_pow (z : ℂ) (d : ℕ) : logRate (z ^ d) = d * logRate z := by
  rw [logRate,norm_pow,Real.log_pow,logRate,mul_neg]

private theorem gaps_rescaled (hv : Hadamard v a) (hd : 0 < d) (hm : 0 < m)
    (he : ∀ k, r + d * q k = v k) (hq : ∀ k, 0 < q k) :
    Hadamard (fun k => m * q k) a := by
  refine ⟨hv.gt,fun k => mul_pos hm (hq k),fun k => ?_⟩
  have hh := hv.step k
  rw [← he k,← he (k+1)] at hh
  push_cast at hh ⊢
  have hr := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) r) hv.gt.le
  have hq' : a * (q k : ℝ) ≤ q (k+1) := by
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr hd)).mp
    linarith
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg _)

private theorem compare_offsets (hz : z ∈ points) (hβ : β ∈ points)
    (hm : 0 < m) (hpow : z ^ d = β ^ m)
    (he : ∀ k, r + d * q k = v k) (k : ℕ) (t : ℝ) :
    (v k : ℝ) - t / logRate z =
      r + ((d : ℝ) / m) * (((m * q k : ℕ) : ℝ) - t / logRate β) := by
  have hp := congrArg logRate hpow
  rw [logRate_pow, logRate_pow] at hp
  have h₁ := (logRate_pos hz.2.1 hz.2.2).ne'
  have h₂ := (logRate_pos hβ.2.1 hβ.2.2).ne'
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [← he k]
  push_cast
  field_simp
  linear_combination t * hp

private theorem align (hz : z ∈ points) (hβ : β ∈ points)
    (hd : 0 < d) (hm : 0 < m) (hpow : z ^ d = β ^ m)
    (he : ∀ k, r + d * q k = v k) (ha : Avoids G z v) :
    Avoids G β (fun k => m * q k) ∧
      ∀ᶠ t in G, ∀ k, ((v k : ℝ) ≤ t / logRate z ↔
        ((m * q k : ℕ) : ℝ) ≤ t / logRate β) := by
  have hdm : 0 < (d : ℝ) / m := by positivity
  have hoff := compare_offsets hz hβ hm hpow he
  constructor
  · intro D
    filter_upwards [ha (r + (d : ℝ) / m * D)] with t ht k
    have hh := ht k
    rw [hoff] at hh
    have h := hh.trans (abs_add_le _ _)
    rw [abs_mul, abs_of_pos hdm, Nat.abs_cast] at h
    exact (mul_le_mul_iff_right₀ hdm).mp (le_of_add_le_add_left h)
  · filter_upwards [ha (r + (1:ℝ))] with t ht k
    rw [← sub_nonpos, ← sub_nonpos (b := t / logRate β), hoff]
    constructor
    · intro h
      exact nonpos_of_mul_nonpos_right (by linarith [(Nat.cast_nonneg (α := ℝ) r)] :
        (d : ℝ)/m * (((m * q k : ℕ) : ℝ) - t / logRate β) ≤ 0) hdm
    · intro h
      have hh := ht k
      rw [hoff] at hh
      by_contra! hpos
      rw [abs_of_pos hpos] at hh
      linarith [mul_nonpos_of_nonneg_of_nonpos hdm.le h]

theorem constant_record_mem (hz : z ∈ points) (hβ : β ∈ representatives)
    (hd : 0 < d) (hm : 0 < m) (hpow : z ^ d = β ^ m)
    (hv : Hadamard v a) (he : ∀ k, r + d * q k = v k) (hq : ∀ k, 0 < q k)
    (ha : Avoids G z v) (b : PeriodComplex) :
    seriesRecord G z v (fun _ => b) ∈ recordSpace G := by
  let w (k : ℕ) := m * q k
  obtain ⟨hw,halign⟩ := align hz (representatives_subset hβ) hd hm hpow he ha
  have hmem : pureRecord G β w ∈ recordSpace G :=
    Submodule.subset_span (Set.mem_insert_of_mem _ ⟨β,hβ,w,a,gaps_rescaled hv hd hm he hq,hw,rfl⟩)
  let c : PeriodComplex := b * ⟨z ^ r, pow_mem (algebraic_period hz.1) _⟩
  have heq (k : ℕ) : (b : ℂ) * z ^ v k =
      (c : ℂ) * ((1 : PeriodComplex) : ℂ) * β ^ w k := by
    rw [← he k,pow_add,pow_mul,hpow,← pow_mul]
    simp [c,w,mul_assoc]
  suffices seriesRecord G z v (fun _ => b) = c • pureRecord G β w by
    rw [this]
    exact (recordSpace G).smul_mem _ hmem
  rw [pureRecord, seriesRecord, seriesRecord, smul_record, record_eq]
  constructor
  · unfold alphabetValue
    rw [← tsum_mul_left]
    exact tsum_congr fun k => (heq k).trans (mul_assoc _ _ _)
  · filter_upwards [halign] with t ht
    unfold alphabetPrefix
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp only [w]
    simp only [ht k, heq, mul_assoc, mul_ite, mul_zero]
    rfl

end TruthMines.LacunarySeries
