module

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import TruthMines.Results.OneDimDirichletSpectrum.GapCertificate

/-!
# Supporting Multiplicative Hall Ray Infrastructure for `sInf` Non-Vacuity

Provides the supporting continued-fraction realization and multiplicative Hall bridge infrastructure
used in `RayRealization.lean` to prove `{ R : ℝ | Set.Ici R ⊆ dirichletSpectrum }.Nonempty` without
unproved axioms (discharging `sInf ∅ = 0` vacuity in `dirichletRayOrigin_ge_6011`; sharper upper
bounds on `μ` near `18.48` are known in Ivanov 1982 and Lavrov `arXiv:2610.03787v1`, October 2026,
so `[52, +∞) ⊆ 𝒟` is proved solely as supporting nonemptiness infrastructure):
1. Every sequence of positive integers `a : ℕ → ℕ` (`1 ≤ a n` for `n ≥ 1`) is realized as the
   continued-fraction partial-quotient sequence `cfDigit α n = a n` of an irrational `α ∈ ℝ \ ℚ`.
2. For every `N ≥ 7` and `N' ∈ {N, N + 1}`, the Cantor sets
   `K_N = { [N; b₀, b₁, ...] : bⱼ ∈ {1, 2, 3, 4} }` and `K_{N'}` satisfy a monotone-gap
   multiplicative Hall bridge theorem (`K_N · K_{N'} = [min K_N · min K_{N'}, max K_N · max K_{N'}]`),
   enabling `RayRealization.lean` to realize `[52, +∞) ⊆ dirichletSpectrum` and combine
   `{ R : ℝ | Set.Ici R ⊆ dirichletSpectrum }.Nonempty` with `dirichletSpectrum_inter_Ioo_empty`
   (`𝒟 ∩ (6.008, 6.011) = ∅`) to obtain `(6011 / 1000 : ℝ) ≤ dirichletRayOrigin` (`μ ≥ 6.011`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.OneDimDirichletSpectrum

/-! ## Section 1: Realizing Any Sequence of Positive Partial Quotients by an Irrational -/

/-- If `Int.fract (gaussIter α n) ≠ 0` for all `n : ℕ`, then `α` is irrational
(by Euclidean descent on rational denominators). -/
lemma irrational_of_forall_fract_gaussIter_ne_zero {α : ℝ}
    (hfr : ∀ n : ℕ, Int.fract (gaussIter α n) ≠ 0) : Irrational α := by
  intro ⟨q0, hq0⟩
  have hdesc : ∀ (d : ℕ) (q : ℚ), q.den ≤ d →
      ¬ (∀ n : ℕ, Int.fract (gaussIter (q : ℝ) n) ≠ 0) := by
    intro d
    induction d with
    | zero =>
      intro q hqd
      exact absurd hqd (Nat.not_le_of_gt q.pos)
    | succ d ih =>
      intro q hqd hall
      have h0 : Int.fract (q : ℝ) ≠ 0 := hall 0
      have hfr_cast : ((Int.fract q : ℚ) : ℝ) = Int.fract (q : ℝ) := by
        simp only [Int.fract]
        push_cast
        rw [Rat.floor_cast]
      have hfrq_ne : Int.fract q ≠ 0 := by
        intro h; apply h0; rw [← hfr_cast, h, Rat.cast_zero]
      have hfrq_pos : (0 : ℚ) < Int.fract q :=
        lt_of_le_of_ne (Int.fract_nonneg q) (Ne.symm hfrq_ne)
      have hfrq_lt : Int.fract q < 1 := Int.fract_lt_one q
      let r : ℚ := (Int.fract q)⁻¹
      have hr_den : r.den ≤ d := by
        have hnum_pos : 0 < (Int.fract q).num := Rat.num_pos.mpr hfrq_pos
        have hden_eq : (Int.fract q).den = q.den := by
          simp only [Int.fract]
          have : (q - (⌊q⌋ : ℚ)).den = q.den := by
            rw [sub_eq_add_neg, ← Int.cast_neg]
            exact Rat.add_intCast_den q (-⌊q⌋)
          exact this
        have hnum_lt : (Int.fract q).num < (q.den : ℤ) := by
          have hlt1 : ((Int.fract q).num : ℚ) / ((Int.fract q).den : ℚ) < 1 := by
            rwa [Rat.num_div_den]
          have hden_pos : (0 : ℚ) < ((Int.fract q).den : ℚ) := by
            exact_mod_cast (Int.fract q).pos
          rw [div_lt_one hden_pos] at hlt1
          rw [← hden_eq]
          exact_mod_cast hlt1
        have hr_eq : r = ((Int.fract q).den : ℚ) / ((Int.fract q).num : ℚ) := by
          conv_lhs => simp only [r]; rw [← Rat.num_div_den (Int.fract q), inv_div]
        have hdiv_den : r.den ∣ (Int.fract q).num.natAbs := by
          have hq : (r.num : ℚ) / (r.den : ℚ) =
              ((Int.fract q).den : ℚ) / ((Int.fract q).num : ℚ) := by
            rw [Rat.num_div_den, hr_eq]
          have hrden0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt r.pos
          have hnum0 : ((Int.fract q).num : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hnum_pos
          rw [div_eq_div_iff hrden0 hnum0] at hq
          have h1 : r.num * (Int.fract q).num = ((Int.fract q).den : ℤ) * (r.den : ℤ) := by
            exact_mod_cast hq
          have hcop : Nat.Coprime r.den r.num.natAbs := r.reduced.symm
          have hdvdZ : (r.den : ℤ) ∣ r.num * (Int.fract q).num :=
            ⟨(Int.fract q).den, by linarith⟩
          have hdvdN : r.den ∣ (r.num * (Int.fract q).num).natAbs := by
            have := Int.natAbs_dvd_natAbs.mpr hdvdZ
            rwa [Int.natAbs_natCast] at this
          rw [Int.natAbs_mul, Nat.mul_comm] at hdvdN
          exact hcop.dvd_of_dvd_mul_right hdvdN
        have hle_abs : r.den ≤ (Int.fract q).num.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr (ne_of_gt hnum_pos)) hdiv_den
        omega
      have hr_shift : ∀ n : ℕ, gaussIter (r : ℝ) n = gaussIter (q : ℝ) (n + 1) := by
        intro n
        induction n with
        | zero =>
          simp only [gaussIter, r, Rat.cast_inv, hfr_cast]
        | succ n ihn =>
          simp only [gaussIter, ihn]
      refine ih r hr_den (fun n => ?_)
      rw [hr_shift n]
      exact hall (n + 1)
  exact hdesc q0.den q0 le_rfl (by simpa [hq0] using hfr)

/-- Finite prefix `[a m, a (m + 1), ..., a (m + k - 1)]` evaluated at tail `2`. -/
noncomputable def cfSeqApprox (a : ℕ → ℕ) (m k : ℕ) : ℝ :=
  evalCFWithTail ((List.range k).map fun i => a (m + i)) 2

lemma cfSeqApprox_step (a : ℕ → ℕ) (m k : ℕ) :
    cfSeqApprox a m (k + 1) = (a m : ℝ) + (cfSeqApprox a (m + 1) k)⁻¹ := by
  simp only [cfSeqApprox, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.add_zero, evalCFWithTail]
  congr 1
  congr 1
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1; omega

lemma cfSeqApprox_ge_one {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) (m k : ℕ) :
    (1 : ℝ) ≤ cfSeqApprox a m k := by
  apply evalCFWithTail_ge_one
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact ha (m + i)
  · norm_num

lemma cfSeqApprox_succ_bounds {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) (m k : ℕ) :
    (a m : ℝ) ≤ cfSeqApprox a m (k + 1) ∧ cfSeqApprox a m (k + 1) ≤ (a m : ℝ) + 1 := by
  rw [cfSeqApprox_step]
  have hge1 : (1 : ℝ) ≤ cfSeqApprox a (m + 1) k := cfSeqApprox_ge_one ha (m + 1) k
  have hinv0 : (0 : ℝ) ≤ (cfSeqApprox a (m + 1) k)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv1 : (cfSeqApprox a (m + 1) k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  constructor <;> linarith

lemma cfSeqApprox_split (a : ℕ → ℕ) (m p r : ℕ) :
    cfSeqApprox a m (p + r) =
      evalCFWithTail ((List.range p).map fun i => a (m + i)) (cfSeqApprox a (m + p) r) := by
  simp only [cfSeqApprox]
  rw [List.range_add, List.map_append, evalCFWithTail_append, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1; omega

lemma cauchySeq_cfSeqApprox {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) (m : ℕ) :
    CauchySeq (cfSeqApprox a m) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hpow : Filter.Tendsto (fun k : ℕ => ((1 / 4 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨K, hK⟩ := hpow ε hε
  refine ⟨2 * K + 1, fun i hi j hj => ?_⟩
  have hi_split := cfSeqApprox_split a m (2 * K) (i - 2 * K)
  have hj_split := cfSeqApprox_split a m (2 * K) (j - 2 * K)
  rw [Nat.add_sub_of_le (by omega)] at hi_split
  rw [Nat.add_sub_of_le (by omega)] at hj_split
  obtain ⟨ri, hri⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i - 2 * K ≠ 0)
  obtain ⟨rj, hrj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - 2 * K ≠ 0)
  have hbi := cfSeqApprox_succ_bounds ha (m + 2 * K) ri
  have hbj := cfSeqApprox_succ_bounds ha (m + 2 * K) rj
  rw [← Nat.succ_eq_add_one, ← hri] at hbi
  rw [← Nat.succ_eq_add_one, ← hrj] at hbj
  have h1 : (1 : ℝ) ≤ (a (m + 2 * K) : ℝ) := by exact_mod_cast ha (m + 2 * K)
  have hcontr := evalCFWithTail_contraction_even K
    ((List.range (2 * K)).map fun l => a (m + l)) (by simp)
    (fun x hx => by
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨l, _, rfl⟩ := hx; exact ha (m + l))
    (by linarith : (1 : ℝ) ≤ cfSeqApprox a (m + 2 * K) (i - 2 * K))
    (by linarith : (1 : ℝ) ≤ cfSeqApprox a (m + 2 * K) (j - 2 * K))
  have hdiff : |cfSeqApprox a (m + 2 * K) (i - 2 * K) -
      cfSeqApprox a (m + 2 * K) (j - 2 * K)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hK' := hK K le_rfl
  simp only [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ K)] at hK'
  rw [Real.dist_eq, hi_split, hj_split]
  have hdiv : |cfSeqApprox a (m + 2 * K) (i - 2 * K) - cfSeqApprox a (m + 2 * K) (j - 2 * K)| /
      (4 : ℝ) ^ K ≤ (1 / 4 : ℝ) ^ K := by
    calc |cfSeqApprox a (m + 2 * K) (i - 2 * K) - cfSeqApprox a (m + 2 * K) (j - 2 * K)| /
          (4 : ℝ) ^ K
        ≤ 1 / (4 : ℝ) ^ K := div_le_div_of_nonneg_right hdiff (by positivity)
      _ = (1 / 4 : ℝ) ^ K := by rw [one_div_pow]
  linarith

/-- Limit tail `cfSeqVal a m = [a m; a (m + 1), a (m + 2), ...]` for `1 ≤ a n`. -/
noncomputable def cfSeqVal (a : ℕ → ℕ) (m : ℕ) : ℝ :=
  Filter.atTop.limUnder (cfSeqApprox a m)

lemma tendsto_cfSeqApprox {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) (m : ℕ) :
    Filter.Tendsto (cfSeqApprox a m) Filter.atTop (nhds (cfSeqVal a m)) :=
  (cauchySeq_cfSeqApprox ha m).tendsto_limUnder

lemma cfSeqVal_bounds {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) (m : ℕ) :
    (a m : ℝ) ≤ cfSeqVal a m ∧ cfSeqVal a m ≤ (a m : ℝ) + 1 := by
  have ht := (tendsto_cfSeqApprox ha m).comp (Filter.tendsto_add_atTop_nat 1)
  refine ⟨ge_of_tendsto ht ?_, le_of_tendsto ht ?_⟩ <;>
    filter_upwards with k
  · exact (cfSeqApprox_succ_bounds ha m k).1
  · exact (cfSeqApprox_succ_bounds ha m k).2

lemma cfSeqVal_step {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) (m : ℕ) :
    cfSeqVal a m = (a m : ℝ) + (cfSeqVal a (m + 1))⁻¹ := by
  have ht0 := (tendsto_cfSeqApprox ha m).comp (Filter.tendsto_add_atTop_nat 1)
  have ht1 := tendsto_cfSeqApprox ha (m + 1)
  have hpos1 : cfSeqVal a (m + 1) ≠ 0 := by
    have h1 : (1 : ℝ) ≤ (a (m + 1) : ℝ) := by exact_mod_cast ha (m + 1)
    have hb := (cfSeqVal_bounds ha (m + 1)).1
    linarith
  have hrhs : Filter.Tendsto (fun k => (a m : ℝ) + (cfSeqApprox a (m + 1) k)⁻¹)
      Filter.atTop (nhds ((a m : ℝ) + (cfSeqVal a (m + 1))⁻¹)) :=
    tendsto_const_nhds.add (ht1.inv₀ hpos1)
  have heq : (fun k => cfSeqApprox a m (k + 1)) =
      (fun k => (a m : ℝ) + (cfSeqApprox a (m + 1) k)⁻¹) :=
    funext (cfSeqApprox_step a m)
  change Filter.Tendsto (fun k => cfSeqApprox a m (k + 1)) Filter.atTop _ at ht0
  rw [heq] at ht0
  exact tendsto_nhds_unique ht0 hrhs

lemma one_lt_cfSeqVal {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) (m : ℕ) :
    1 < cfSeqVal a m := by
  rw [cfSeqVal_step ha m]
  have ha1 : (1 : ℝ) ≤ (a m : ℝ) := by exact_mod_cast ha m
  have hb := cfSeqVal_bounds ha (m + 1)
  have ha2 : (1 : ℝ) ≤ (a (m + 1) : ℝ) := by exact_mod_cast ha (m + 1)
  have hinv : 0 < (cfSeqVal a (m + 1))⁻¹ := inv_pos.mpr (by linarith)
  linarith

/-- **Realization Theorem for Arbitrary Positive Partial Quotients**:
For any sequence `a : ℕ → ℕ` with `1 ≤ a n` for all `n`, `α := (cfSeqVal a 1)⁻¹ ∈ (0, 1)` is
irrational and satisfies `gaussIter α (n + 1) = cfSeqVal a (n + 1)` and
`cfDigit α (n + 1) = a (n + 1)` for every `n : ℕ`. -/
theorem exists_irrational_with_cfDigit {a : ℕ → ℕ} (ha : ∀ n, 1 ≤ a n) :
    ∃ α : ℝ, Irrational α ∧
      ∀ n : ℕ, gaussIter α (n + 1) = cfSeqVal a (n + 1) ∧ cfDigit α (n + 1) = a (n + 1) := by
  let α : ℝ := (cfSeqVal a 1)⁻¹
  have hgt1 : ∀ m, 1 < cfSeqVal a m := one_lt_cfSeqVal ha
  have hα_pos : 0 < α := inv_pos.mpr (by linarith [hgt1 1])
  have hα_lt1 : α < 1 := inv_lt_one_of_one_lt₀ (hgt1 1)
  have hgauss : ∀ n : ℕ, gaussIter α (n + 1) = cfSeqVal a (n + 1) := by
    intro n
    induction n with
    | zero =>
      have hfl0 : ⌊α⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      simp only [gaussIter, Int.fract, hfl0, Int.cast_zero, sub_zero, α, inv_inv]
    | succ n ih =>
      change (Int.fract (gaussIter α (n + 1)))⁻¹ = cfSeqVal a (n + 2)
      rw [ih, cfSeqVal_step ha (n + 1)]
      have hinv_pos : 0 < (cfSeqVal a (n + 2))⁻¹ := inv_pos.mpr (by linarith [hgt1 (n + 2)])
      have hinv_lt1 : (cfSeqVal a (n + 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hgt1 (n + 2))
      have hfl : ⌊(a (n + 1) : ℝ) + (cfSeqVal a (n + 2))⁻¹⌋ = (a (n + 1) : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      simp only [Int.fract, hfl, Int.cast_natCast, add_sub_cancel_left, inv_inv]
  have hirr : Irrational α := by
    apply irrational_of_forall_fract_gaussIter_ne_zero
    intro n
    cases n with
    | zero =>
      have hfl0 : ⌊α⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      simp only [gaussIter, Int.fract, hfl0, Int.cast_zero, sub_zero]
      exact ne_of_gt hα_pos
    | succ n =>
      rw [hgauss n, cfSeqVal_step ha (n + 1)]
      have hinv_pos : 0 < (cfSeqVal a (n + 2))⁻¹ := inv_pos.mpr (by linarith [hgt1 (n + 2)])
      have hinv_lt1 : (cfSeqVal a (n + 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hgt1 (n + 2))
      have hfl : ⌊(a (n + 1) : ℝ) + (cfSeqVal a (n + 2))⁻¹⌋ = (a (n + 1) : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      simp only [Int.fract, hfl, Int.cast_natCast, add_sub_cancel_left]
      exact ne_of_gt hinv_pos
  refine ⟨α, hirr, fun n => ⟨hgauss n, ?_⟩⟩
  simp only [cfDigit, hgauss n]
  rw [cfSeqVal_step ha (n + 1)]
  have hinv_pos : 0 < (cfSeqVal a (n + 2))⁻¹ := inv_pos.mpr (by linarith [hgt1 (n + 2)])
  have hinv_lt1 : (cfSeqVal a (n + 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hgt1 (n + 2))
  have hfl : ⌊(a (n + 1) : ℝ) + (cfSeqVal a (n + 2))⁻¹⌋ = (a (n + 1) : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hfl, Int.toNat_natCast]

/-! ## Section 2: Abstract Monotone-Gap Multiplicative Hall Bridge Theorem -/

/-- For `0 < a ≤ b` and `0 < c ≤ d`, every `z ∈ [a * c, b * d]` factors as `x * y` with
`x ∈ [a, b]` and `y ∈ [c, d]`. -/
lemma mem_mul_Icc_of_mem {a b c d z : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (hcd : c ≤ d) (hz : z ∈ Set.Icc (a * c) (b * d)) :
    ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc c d, x * y = z := by
  by_cases h : z ≤ a * d
  · refine ⟨a, ⟨le_rfl, hab⟩, z / a, ⟨?_, ?_⟩, mul_div_cancel₀ z (ne_of_gt ha)⟩
    · rw [le_div_iff₀ ha]; linarith [hz.1]
    · rw [div_le_iff₀ ha]; linarith
  · have h' : a * d < z := lt_of_not_ge h
    have hd : 0 < d := lt_of_lt_of_le hc hcd
    refine ⟨z / d, ⟨?_, ?_⟩, d, ⟨hcd, le_rfl⟩, div_mul_cancel₀ z (ne_of_gt hd)⟩
    · rw [le_div_iff₀ hd]; linarith
    · rw [div_le_iff₀ hd]; linarith [hz.2]

/-- A binary bridge tree of closed positive intervals `[lo ν, hi ν]` satisfying the
monotone-gap multiplicative thickness conditions:
- `0 < lo ν < hi (left ν) < lo (right ν) < hi ν`, `lo (left ν) = lo ν`, `hi (right ν) = hi ν`,
- Left/right thickness: `gap ν ≤ span (left ν)` and `gap ν ≤ span (right ν)`,
- Monotone gap: `gap (left ν) ≤ gap ν` and `gap (right ν) ≤ gap ν`. -/
structure MultBridgeTree (α : Type*) where
  lo : α → ℝ
  hi : α → ℝ
  left : α → α
  right : α → α
  valid : α → Prop
  valid_left : ∀ ν, valid ν → valid (left ν)
  valid_right : ∀ ν, valid ν → valid (right ν)
  lo_pos : ∀ ν, valid ν → 0 < lo ν
  lo_left : ∀ ν, valid ν → lo (left ν) = lo ν
  hi_right : ∀ ν, valid ν → hi (right ν) = hi ν
  split_lt : ∀ ν, valid ν → hi (left ν) < lo (right ν)
  left_lt : ∀ ν, valid ν → lo ν < hi (left ν)
  right_lt : ∀ ν, valid ν → lo (right ν) < hi ν
  thick_left : ∀ ν, valid ν →
    lo (right ν) / hi (left ν) ≤ hi (left ν) / lo (left ν)
  thick_right : ∀ ν, valid ν →
    lo (right ν) / hi (left ν) ≤ hi (right ν) / lo (right ν)
  mono_left : ∀ ν, valid ν →
    lo (right (left ν)) / hi (left (left ν)) ≤ lo (right ν) / hi (left ν)
  mono_right : ∀ ν, valid ν →
    lo (right (right ν)) / hi (left (right ν)) ≤ lo (right ν) / hi (left ν)

namespace MultBridgeTree

/-- Multiplicative span `hi ν / lo ν` of node `ν`. -/
noncomputable def span {α : Type*} (T : MultBridgeTree α) (ν : α) : ℝ :=
  T.hi ν / T.lo ν

/-- Multiplicative gap `lo (right ν) / hi (left ν)` of node `ν`. -/
noncomputable def gap {α : Type*} (T : MultBridgeTree α) (ν : α) : ℝ :=
  T.lo (T.right ν) / T.hi (T.left ν)

lemma lo_lt_hi {α : Type*} (T : MultBridgeTree α) {ν : α} (h : T.valid ν) :
    T.lo ν < T.hi ν :=
  lt_trans (T.left_lt ν h) (lt_trans (T.split_lt ν h) (T.right_lt ν h))

lemma hi_left_pos {α : Type*} (T : MultBridgeTree α) {ν : α} (h : T.valid ν) :
    0 < T.hi (T.left ν) :=
  lt_trans (T.lo_pos ν h) (T.left_lt ν h)

lemma one_lt_gap {α : Type*} (T : MultBridgeTree α) {ν : α} (h : T.valid ν) :
    1 < T.gap ν := by
  simp only [gap]
  exact (one_lt_div (T.hi_left_pos h)).mpr (T.split_lt ν h)

lemma gap_le_span {α : Type*} (T : MultBridgeTree α) {ν : α} (h : T.valid ν) :
    T.gap ν ≤ T.span ν := by
  simp only [gap, span]
  have hlo : 0 < T.lo ν := T.lo_pos ν h
  have hhl : T.lo ν < T.hi (T.left ν) := T.left_lt ν h
  have hhr : T.lo (T.right ν) < T.hi ν := T.right_lt ν h
  rw [div_le_div_iff₀ (lt_trans hlo hhl) hlo]
  have h1 : T.lo (T.right ν) ≤ T.hi ν := le_of_lt hhr
  have h2 : T.lo ν ≤ T.hi (T.left ν) := le_of_lt hhl
  exact mul_le_mul h1 h2 (le_of_lt hlo) (le_of_lt (lt_trans (lt_trans hlo hhl) (lt_trans (T.split_lt ν h) hhr)))

/-- Joint Hall invariant for a pair `(μ, ν)` of nodes in `T₁ × T₂` covering `z`. -/
def PairInv {α β : Type*} (T₁ : MultBridgeTree α) (T₂ : MultBridgeTree β)
    (z : ℝ) (μ : α) (ν : β) : Prop :=
  T₁.valid μ ∧ T₂.valid ν ∧
  T₁.lo μ * T₂.lo ν ≤ z ∧ z ≤ T₁.hi μ * T₂.hi ν ∧
  T₁.gap μ ≤ T₂.span ν ∧ T₂.gap ν ≤ T₁.span μ

/-- One step of the monotone-gap multiplicative Hall algorithm: splits whichever of `(μ, ν)` has
the larger multiplicative gap ratio while preserving `PairInv`. -/
noncomputable def hallStep {α β : Type*} (T₁ : MultBridgeTree α) (T₂ : MultBridgeTree β)
    (z : ℝ) (p : α × β) : α × β :=
  open Classical in
  if T₂.gap p.2 ≤ T₁.gap p.1 then
    if z ≤ T₁.hi (T₁.left p.1) * T₂.hi p.2 then (T₁.left p.1, p.2)
    else (T₁.right p.1, p.2)
  else
    if z ≤ T₁.hi p.1 * T₂.hi (T₂.left p.2) then (p.1, T₂.left p.2)
    else (p.1, T₂.right p.2)

lemma hallStep_preserves {α β : Type*} (T₁ : MultBridgeTree α) (T₂ : MultBridgeTree β)
    {z : ℝ} {p : α × β} (hinv : PairInv T₁ T₂ z p.1 p.2) :
    PairInv T₁ T₂ z (hallStep T₁ T₂ z p).1 (hallStep T₁ T₂ z p).2 := by
  rcases p with ⟨μ, ν⟩
  rcases hinv with ⟨hμ, hν, hz_lo, hz_hi, hgap1, hgap2⟩
  simp only [hallStep]
  split_ifs with hcmp hleft1 hleft2
  · -- Case 1a: `T₂.gap ν ≤ T₁.gap μ` and `z ≤ hi (left μ) * hi ν`
    refine ⟨T₁.valid_left μ hμ, hν, ?_, hleft1, ?_, ?_⟩
    · rw [T₁.lo_left μ hμ]; exact hz_lo
    · exact le_trans (T₁.mono_left μ hμ) hgap1
    · exact le_trans hcmp (T₁.thick_left μ hμ)
  · -- Case 1b: `T₂.gap ν ≤ T₁.gap μ` and `hi (left μ) * hi ν < z`
    have hleft1' : T₁.hi (T₁.left μ) * T₂.hi ν < z := lt_of_not_ge hleft1
    have hbridge : T₁.lo (T₁.right μ) * T₂.lo ν ≤ T₁.hi (T₁.left μ) * T₂.hi ν := by
      have hg := hgap1
      simp only [gap, span] at hg
      rw [div_le_div_iff₀ (T₁.hi_left_pos hμ) (T₂.lo_pos ν hν)] at hg
      linarith
    refine ⟨T₁.valid_right μ hμ, hν, le_trans hbridge (le_of_lt hleft1'), ?_, ?_, ?_⟩
    · rw [T₁.hi_right μ hμ]; exact hz_hi
    · exact le_trans (T₁.mono_right μ hμ) hgap1
    · exact le_trans hcmp (T₁.thick_right μ hμ)
  · -- Case 2a: `T₁.gap μ < T₂.gap ν` and `z ≤ hi μ * hi (left ν)`
    have hcmp' : T₁.gap μ < T₂.gap ν := lt_of_not_ge hcmp
    refine ⟨hμ, T₂.valid_left ν hν, ?_, hleft2, ?_, ?_⟩
    · rw [T₂.lo_left ν hν]; exact hz_lo
    · exact le_trans (le_of_lt hcmp') (T₂.thick_left ν hν)
    · exact le_trans (T₂.mono_left ν hν) hgap2
  · -- Case 2b: `T₁.gap μ < T₂.gap ν` and `hi μ * hi (left ν) < z`
    have hcmp' : T₁.gap μ < T₂.gap ν := lt_of_not_ge hcmp
    have hleft2' : T₁.hi μ * T₂.hi (T₂.left ν) < z := lt_of_not_ge hleft2
    have hbridge : T₁.lo μ * T₂.lo (T₂.right ν) ≤ T₁.hi μ * T₂.hi (T₂.left ν) := by
      have hg := hgap2
      simp only [gap, span] at hg
      rw [div_le_div_iff₀ (T₂.hi_left_pos hν) (T₁.lo_pos μ hμ)] at hg
      linarith
    refine ⟨hμ, T₂.valid_right ν hν, le_trans hbridge (le_of_lt hleft2'), ?_, ?_, ?_⟩
    · rw [T₂.hi_right ν hν]; exact hz_hi
    · exact le_trans (le_of_lt hcmp') (T₂.thick_right ν hν)
    · exact le_trans (T₂.mono_right ν hν) hgap2

end MultBridgeTree
/-! ## Section 3: `F(4)` Endpoints, Continuant Möbius Maps, and `K_N` Binary Bridge Tree -/

/-- Minimum of `F(4) = { [a₀; a₁, ...] : aⱼ ∈ {1, 2, 3, 4} }`: `m = (1 + √2) / 2`. -/
noncomputable def mF4 : ℝ := (1 + Real.sqrt 2) / 2

/-- Maximum of `F(4) = { [a₀; a₁, ...] : aⱼ ∈ {1, 2, 3, 4} }`: `M = 2 + 2 √2`. -/
noncomputable def MF4 : ℝ := 2 + 2 * Real.sqrt 2

lemma sqrt2_bounds : (1414 / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

lemma mF4_MF4_bounds :
    (1207 / 1000 : ℝ) < mF4 ∧ mF4 < 12075 / 10000 ∧
    (4828 / 1000 : ℝ) < MF4 ∧ MF4 < 4830 / 1000 ∧
    (2070 / 10000 : ℝ) < MF4⁻¹ ∧ MF4⁻¹ < 2072 / 10000 ∧
    (8281 / 10000 : ℝ) < mF4⁻¹ ∧ mF4⁻¹ < 8286 / 10000 := by
  obtain ⟨hs1, hs2⟩ := sqrt2_bounds
  have hm1 : (1207 / 1000 : ℝ) < mF4 := by unfold mF4; linarith
  have hm2 : mF4 < 12075 / 10000 := by unfold mF4; linarith
  have hM1 : (4828 / 1000 : ℝ) < MF4 := by unfold MF4; linarith
  have hM2 : MF4 < 4830 / 1000 := by unfold MF4; linarith
  refine ⟨hm1, hm2, hM1, hM2, ?_, ?_, ?_, ?_⟩
  · rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
  · rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  · rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
  · rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith

lemma MF4_eq : MF4 = 4 + mF4⁻¹ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hm : 0 < 1 + Real.sqrt 2 := by linarith [sqrt2_bounds.1]
  unfold MF4 mF4
  field_simp
  nlinarith

lemma mF4_eq : mF4 = 1 + MF4⁻¹ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hM : 0 < 2 + 2 * Real.sqrt 2 := by linarith [sqrt2_bounds.1]
  unfold MF4 mF4
  field_simp
  nlinarith

/-- Lower endpoint `d + MF4⁻¹` of the digit-`d` subcylinder in `[mF4, MF4]`. -/
noncomputable def tailLo (d : ℕ) : ℝ := (d : ℝ) + MF4⁻¹

/-- Upper endpoint `d + mF4⁻¹` of the digit-`d` subcylinder in `[mF4, MF4]`. -/
noncomputable def tailHi (d : ℕ) : ℝ := (d : ℝ) + mF4⁻¹

lemma tailLo_one : tailLo 1 = mF4 := by
  simp [tailLo, mF4_eq]

lemma tailHi_four : tailHi 4 = MF4 := by
  simp [tailHi, MF4_eq]

/-- Continuant 2×2 matrix `(p, p', q, q')` representing `x ↦ (p * x + p') / (q * x + q')`. -/
@[ext]
structure CFMat where
  p : ℕ
  p' : ℕ
  q : ℕ
  q' : ℕ

/-- Continuant matrix of a finite continued-fraction prefix `w`. -/
def cfMat : List ℕ → CFMat
  | [] => ⟨1, 0, 0, 1⟩
  | a :: w =>
    let M := cfMat w
    ⟨a * M.p + M.q, a * M.p' + M.q', M.p, M.p'⟩

lemma cfMat_invariants {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) :
    1 ≤ (cfMat w).p ∧ (cfMat w).p' ≤ (cfMat w).p ∧
      ((w = [] ∧ (cfMat w).q = 0 ∧ (cfMat w).q' = 1) ∨ (cfMat w).q' ≤ (cfMat w).q) := by
  induction w with
  | nil => simp [cfMat]
  | cons a w ih =>
    have ha : 1 ≤ a := hw a (by simp)
    obtain ⟨hp1, hpp, hq_cases⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem a hx))
    refine ⟨?_, ?_, Or.inr hpp⟩
    · simp only [cfMat]; nlinarith
    · rcases hq_cases with ⟨rfl, hq0, hq1⟩ | hqq
      · simp only [cfMat] at hp1 hpp hq0 hq1 ⊢
        omega
      · simp only [cfMat]
        nlinarith

lemma cfMat_cons_q {a : ℕ} {w : List ℕ} (hw : ∀ b ∈ w, 1 ≤ b) :
    1 ≤ (cfMat (a :: w)).q ∧ (cfMat (a :: w)).q' ≤ (cfMat (a :: w)).q := by
  obtain ⟨hp1, hpp, _⟩ := cfMat_invariants hw
  exact ⟨hp1, hpp⟩

lemma cfMat_append_singleton (w : List ℕ) (d : ℕ) :
    cfMat (w ++ [d]) =
      let M := cfMat w
      ⟨d * M.p + M.p', M.p, d * M.q + M.q', M.q⟩ := by
  induction w with
  | nil => simp [cfMat]
  | cons a w ih =>
    ext
    · simp only [List.cons_append, cfMat, ih]; ring
    · simp only [List.cons_append, cfMat, ih]
    · simp only [List.cons_append, cfMat, ih]
    · simp only [List.cons_append, cfMat, ih]

lemma cfMat_det (w : List ℕ) :
    ((cfMat w).p : ℝ) * (cfMat w).q' - (cfMat w).p' * (cfMat w).q = (-1 : ℝ) ^ w.length := by
  induction w with
  | nil => simp [cfMat]
  | cons a w ih =>
    simp only [cfMat, List.length_cons, pow_succ]
    push_cast
    linarith [ih]

lemma evalCFWithTail_eq_cfMat {w : List ℕ} (hw : ∀ b ∈ w, 1 ≤ b) {x : ℝ} (hx : 0 < x) :
    0 < ((cfMat w).q : ℝ) * x + (cfMat w).q' ∧
    evalCFWithTail w x =
      (((cfMat w).p : ℝ) * x + (cfMat w).p') / (((cfMat w).q : ℝ) * x + (cfMat w).q') := by
  induction w with
  | nil =>
    simp [cfMat, evalCFWithTail]
  | cons a w ih =>
    have hw' : ∀ b ∈ w, 1 ≤ b := fun b hb => hw b (List.mem_cons_of_mem a hb)
    obtain ⟨hden_old, heq_old⟩ := ih hw'
    obtain ⟨hp1, _, _⟩ := cfMat_invariants hw'
    have hp1R : (1 : ℝ) ≤ (cfMat w).p := by exact_mod_cast hp1
    have hp'0 : (0 : ℝ) ≤ (cfMat w).p' := Nat.cast_nonneg _
    have hden_new : 0 < ((cfMat w).p : ℝ) * x + (cfMat w).p' := by nlinarith
    refine ⟨hden_new, ?_⟩
    simp only [evalCFWithTail, heq_old, cfMat]
    push_cast
    have h1 : (((cfMat w).q : ℝ) * x + (cfMat w).q') ≠ 0 := ne_of_gt hden_old
    have h2 : (((cfMat w).p : ℝ) * x + (cfMat w).p') ≠ 0 := ne_of_gt hden_new
    field_simp
    ring

lemma evalCFWithTail_diff_even {w : List ℕ} (hw : ∀ b ∈ w, 1 ≤ b) (heven : Even w.length)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    evalCFWithTail w y - evalCFWithTail w x =
      (y - x) / ((((cfMat w).q : ℝ) * x + (cfMat w).q') *
        (((cfMat w).q : ℝ) * y + (cfMat w).q')) := by
  obtain ⟨hdx, hex⟩ := evalCFWithTail_eq_cfMat hw hx
  obtain ⟨hdy, hey⟩ := evalCFWithTail_eq_cfMat hw hy
  have hdet := cfMat_det w
  rw [heven.neg_one_pow] at hdet
  rw [hey, hex]
  have h1 : (((cfMat w).q : ℝ) * x + (cfMat w).q') ≠ 0 := ne_of_gt hdx
  have h2 : (((cfMat w).q : ℝ) * y + (cfMat w).q') ≠ 0 := ne_of_gt hdy
  rw [div_sub_div _ _ h2 h1]
  have hnum : (((cfMat w).p : ℝ) * y + (cfMat w).p') * (((cfMat w).q : ℝ) * x + (cfMat w).q') -
      (((cfMat w).q : ℝ) * y + (cfMat w).q') * (((cfMat w).p : ℝ) * x + (cfMat w).p') =
      (((cfMat w).p : ℝ) * (cfMat w).q' - (cfMat w).p' * (cfMat w).q) * (y - x) := by ring
  rw [hnum, hdet, one_mul, mul_comm (((cfMat w).q : ℝ) * y + (cfMat w).q')]

lemma evalCFWithTail_diff_odd {w : List ℕ} (hw : ∀ b ∈ w, 1 ≤ b) (hodd : Odd w.length)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    evalCFWithTail w x - evalCFWithTail w y =
      (y - x) / ((((cfMat w).q : ℝ) * x + (cfMat w).q') *
        (((cfMat w).q : ℝ) * y + (cfMat w).q')) := by
  obtain ⟨hdx, hex⟩ := evalCFWithTail_eq_cfMat hw hx
  obtain ⟨hdy, hey⟩ := evalCFWithTail_eq_cfMat hw hy
  have hdet := cfMat_det w
  rw [hodd.neg_one_pow] at hdet
  rw [hey, hex]
  have h1 : (((cfMat w).q : ℝ) * x + (cfMat w).q') ≠ 0 := ne_of_gt hdx
  have h2 : (((cfMat w).q : ℝ) * y + (cfMat w).q') ≠ 0 := ne_of_gt hdy
  rw [div_sub_div _ _ h1 h2]
  have hnum : (((cfMat w).p : ℝ) * x + (cfMat w).p') * (((cfMat w).q : ℝ) * y + (cfMat w).q') -
      (((cfMat w).q : ℝ) * x + (cfMat w).q') * (((cfMat w).p : ℝ) * y + (cfMat w).p') =
      (-(((cfMat w).p : ℝ) * (cfMat w).q' - (cfMat w).p' * (cfMat w).q)) * (y - x) := by ring
  rw [hnum, hdet, neg_neg, one_mul]

lemma evalCFWithTail_N_bounds {N : ℕ} (u : List ℕ) (hu : ∀ b ∈ u, 1 ≤ b)
    {x : ℝ} (hx : 1 ≤ x) :
    (N : ℝ) ≤ evalCFWithTail (N :: u) x ∧ evalCFWithTail (N :: u) x ≤ (N : ℝ) + 1 := by
  simp only [evalCFWithTail]
  have hge1 : 1 ≤ evalCFWithTail u x := evalCFWithTail_ge_one u hu hx
  have hinv0 : (0 : ℝ) ≤ (evalCFWithTail u x)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv1 : (evalCFWithTail u x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  constructor <;> linarith

/-- Elementary helper converting additive `4 / 5` thickness on `[X, X + 1]` (`X ≥ 7`) into
multiplicative left/right thickness. -/
lemma mult_thick_of_add_four_fifths {X a u v b : ℝ} (hX : 7 ≤ X)
    (ha : X ≤ a) (hau : a < u) (huv : u < v) (hvb : v < b) (hb : b ≤ X + 1)
    (hL : v - u ≤ (4 / 5) * (u - a)) (hR : v - u ≤ (4 / 5) * (b - v)) :
    v / u ≤ u / a ∧ v / u ≤ b / v := by
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  constructor
  · rw [div_le_div_iff₀ hu0 ha0]
    nlinarith
  · rw [div_le_div_iff₀ hu0 hv0]
    nlinarith

/-- Elementary helper converting additive `4 / 5` gap contraction on `[X, X + 1]` (`X ≥ 7`) into
multiplicative gap monotonicity `v' / u' ≤ v / u`. -/
lemma mult_mono_of_add_four_fifths {X u v u' v' : ℝ} (hX : 7 ≤ X)
    (hu : X ≤ u) (huv : u < v) (hv : v ≤ X + 1)
    (hu' : X ≤ u') (hu'v' : u' < v') (_hv' : v' ≤ X + 1)
    (hsub : v' - u' ≤ (4 / 5) * (v - u)) :
    v' / u' ≤ v / u := by
  have hu0 : 0 < u := by linarith
  have hu'0 : 0 < u' := by linarith
  rw [div_le_div_iff₀ hu'0 hu0]
  nlinarith

/-! ## Section 4: Binary Bridge Tree on `K_N` (`N ≥ 7`) and Multiplicative Hall Product Theorem -/

/-- Three binary split stages within each 4-ary cylinder of `K_N`. -/
inductive KNStage
  | s0 | s1 | s2
  deriving DecidableEq

/-- Node in the binary bridge tree of `K_N`. -/
structure KNNode where
  word : List ℕ
  stage : KNStage
  deriving DecidableEq

/-- Validity predicate: all digits of `ν.word` belong to `{1, 2, 3, 4}`. -/
def knValid (ν : KNNode) : Prop :=
  ∀ a ∈ ν.word, 1 ≤ a ∧ a ≤ 4

/-- Four ordered tail points `(x0, x1, x2, x3)` in `[mF4, MF4]` for each `KNStage`. -/
noncomputable def stagePts : KNStage → ℝ × ℝ × ℝ × ℝ
  | .s0 => (tailLo 1, tailHi 1, tailLo 2, tailHi 4)
  | .s1 => (tailLo 2, tailHi 2, tailLo 3, tailHi 4)
  | .s2 => (tailLo 3, tailHi 3, tailLo 4, tailHi 4)

lemma stagePts_bounds (st : KNStage) :
    let pts := stagePts st
    1 < pts.1 ∧ pts.1 < pts.2.1 ∧ pts.2.1 < pts.2.2.1 ∧ pts.2.2.1 < pts.2.2.2 ∧
    pts.2.2.2 = MF4 ∧
    (6209 / 10000 : ℝ) < pts.2.1 - pts.1 ∧
    pts.2.2.1 - pts.2.1 < 3791 / 10000 ∧
    pts.2.2.1 - pts.2.1 = 1 - (mF4⁻¹ - MF4⁻¹) := by
  have hb := mF4_MF4_bounds
  cases st <;>
    (dsimp only [stagePts, tailLo, tailHi];
     refine ⟨by norm_num; linarith, by norm_num; linarith, by norm_num; linarith,
       by norm_num; linarith, ?_, by norm_num; linarith, by norm_num; linarith, by ring⟩;
     exact tailHi_four)

/-- Peeled single-digit subcylinder child of `ν`. -/
def pieceA (ν : KNNode) : KNNode :=
  match ν.stage with
  | .s0 => ⟨ν.word ++ [1], .s0⟩
  | .s1 => ⟨ν.word ++ [2], .s0⟩
  | .s2 => ⟨ν.word ++ [3], .s0⟩

/-- Remaining subcylinder child of `ν`. -/
def pieceB (ν : KNNode) : KNNode :=
  match ν.stage with
  | .s0 => ⟨ν.word, .s1⟩
  | .s1 => ⟨ν.word, .s2⟩
  | .s2 => ⟨ν.word ++ [4], .s0⟩

/-- Lower endpoint of node `ν` in `K_N`. -/
noncomputable def knLo (N : ℕ) (ν : KNNode) : ℝ :=
  if ν.word.length % 2 == 0 then
    evalCFWithTail (N :: ν.word) (stagePts ν.stage).2.2.2
  else
    evalCFWithTail (N :: ν.word) (stagePts ν.stage).1

/-- Upper endpoint of node `ν` in `K_N`. -/
noncomputable def knHi (N : ℕ) (ν : KNNode) : ℝ :=
  if ν.word.length % 2 == 0 then
    evalCFWithTail (N :: ν.word) (stagePts ν.stage).1
  else
    evalCFWithTail (N :: ν.word) (stagePts ν.stage).2.2.2

/-- Left child (smaller real values) of `ν` in `K_N`. -/
def knLeft (ν : KNNode) : KNNode :=
  if ν.word.length % 2 == 0 then pieceB ν else pieceA ν

/-- Right child (larger real values) of `ν` in `K_N`. -/
def knRight (ν : KNNode) : KNNode :=
  if ν.word.length % 2 == 0 then pieceA ν else pieceB ν

lemma knValid_pieceA {ν : KNNode} (h : knValid ν) : knValid (pieceA ν) := by
  cases hst : ν.stage <;>
    (intro a ha; simp only [pieceA, hst, List.mem_append, List.mem_singleton] at ha;
     rcases ha with ha | rfl; exact h a ha; omega)

lemma knValid_pieceB {ν : KNNode} (h : knValid ν) : knValid (pieceB ν) := by
  cases hst : ν.stage
  · intro a ha; simp only [pieceB, hst] at ha; exact h a ha
  · intro a ha; simp only [pieceB, hst] at ha; exact h a ha
  · intro a ha
    simp only [pieceB, hst, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl; exact h a ha; omega

lemma knValid_left {ν : KNNode} (h : knValid ν) : knValid (knLeft ν) := by
  unfold knLeft
  split_ifs
  · exact knValid_pieceB h
  · exact knValid_pieceA h

lemma knValid_right {ν : KNNode} (h : knValid ν) : knValid (knRight ν) := by
  unfold knRight
  split_ifs
  · exact knValid_pieceA h
  · exact knValid_pieceB h

lemma append_singleton_mod2_beq_zero (u : List ℕ) (d : ℕ) :
    ((u ++ [d]).length % 2 == 0) = !(u.length % 2 == 0) := by
  simp only [List.length_append, List.length_singleton]
  rcases Nat.mod_two_eq_zero_or_one u.length with h0 | h1
  · have h2 : (u.length + 1) % 2 = 1 := by omega
    simp [h0, h2]
  · have h2 : (u.length + 1) % 2 = 0 := by omega
    simp [h1, h2]

lemma evalCFWithTail_append_digit_tails (N : ℕ) (u : List ℕ) (d : ℕ) :
    evalCFWithTail (N :: (u ++ [d])) (tailLo 1) = evalCFWithTail (N :: u) (tailHi d) ∧
    evalCFWithTail (N :: (u ++ [d])) (tailHi 4) = evalCFWithTail (N :: u) (tailLo d) := by
  have hcons : N :: (u ++ [d]) = (N :: u) ++ [d] := rfl
  rw [hcons, evalCFWithTail_append, evalCFWithTail_append]
  simp only [evalCFWithTail]
  rw [tailLo_one, tailHi_four]
  exact ⟨rfl, rfl⟩

lemma kn_endpoints_even (N : ℕ) (ν : KNNode) (he : (ν.word.length % 2 == 0) = true) :
    let pts := stagePts ν.stage
    let f := evalCFWithTail (N :: ν.word)
    knLo N ν = f pts.2.2.2 ∧
    knHi N ν = f pts.1 ∧
    knLo N (knLeft ν) = f pts.2.2.2 ∧
    knHi N (knLeft ν) = f pts.2.2.1 ∧
    knLo N (knRight ν) = f pts.2.1 ∧
    knHi N (knRight ν) = f pts.1 := by
  dsimp only
  have hl : knLeft ν = pieceB ν := by simp [knLeft, he]
  have hr : knRight ν = pieceA ν := by simp [knRight, he]
  rw [hl, hr]
  cases hst : ν.stage
  · have hA := evalCFWithTail_append_digit_tails N ν.word 1
    have hparA := append_singleton_mod2_beq_zero ν.word 1
    rw [he] at hparA
    dsimp only [knLo, knHi, pieceA, pieceB]; rw [hst]; dsimp only [stagePts]
    simp only [he, hparA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA.1, hA.2, and_self]
  · have hA := evalCFWithTail_append_digit_tails N ν.word 2
    have hparA := append_singleton_mod2_beq_zero ν.word 2
    rw [he] at hparA
    dsimp only [knLo, knHi, pieceA, pieceB]; rw [hst]; dsimp only [stagePts]
    simp only [he, hparA, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA.1, hA.2, and_self]
  · have hA := evalCFWithTail_append_digit_tails N ν.word 3
    have hB := evalCFWithTail_append_digit_tails N ν.word 4
    have hparA := append_singleton_mod2_beq_zero ν.word 3
    have hparB := append_singleton_mod2_beq_zero ν.word 4
    rw [he] at hparA hparB
    dsimp only [knLo, knHi, pieceA, pieceB]; rw [hst]; dsimp only [stagePts]
    simp only [he, hparA, hparB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hA.1, hA.2, hB.1, hB.2, and_self]

lemma kn_endpoints_odd (N : ℕ) (ν : KNNode) (ho : (ν.word.length % 2 == 0) = false) :
    let pts := stagePts ν.stage
    let f := evalCFWithTail (N :: ν.word)
    knLo N ν = f pts.1 ∧
    knHi N ν = f pts.2.2.2 ∧
    knLo N (knLeft ν) = f pts.1 ∧
    knHi N (knLeft ν) = f pts.2.1 ∧
    knLo N (knRight ν) = f pts.2.2.1 ∧
    knHi N (knRight ν) = f pts.2.2.2 := by
  dsimp only
  have hl : knLeft ν = pieceA ν := by simp [knLeft, ho]
  have hr : knRight ν = pieceB ν := by simp [knRight, ho]
  rw [hl, hr]
  cases hst : ν.stage
  · have hA := evalCFWithTail_append_digit_tails N ν.word 1
    have hparA := append_singleton_mod2_beq_zero ν.word 1
    rw [ho] at hparA
    dsimp only [knLo, knHi, pieceA, pieceB]; rw [hst]; dsimp only [stagePts]
    simp only [ho, hparA, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hA.1, hA.2, and_self]
  · have hA := evalCFWithTail_append_digit_tails N ν.word 2
    have hparA := append_singleton_mod2_beq_zero ν.word 2
    rw [ho] at hparA
    dsimp only [knLo, knHi, pieceA, pieceB]; rw [hst]; dsimp only [stagePts]
    simp only [ho, hparA, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hA.1, hA.2, and_self]
  · have hA := evalCFWithTail_append_digit_tails N ν.word 3
    have hB := evalCFWithTail_append_digit_tails N ν.word 4
    have hparA := append_singleton_mod2_beq_zero ν.word 3
    have hparB := append_singleton_mod2_beq_zero ν.word 4
    rw [ho] at hparA hparB
    dsimp only [knLo, knHi, pieceA, pieceB]; rw [hst]; dsimp only [stagePts]
    simp only [ho, hparA, hparB, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      hA.1, hA.2, hB.1, hB.2, and_self]

lemma kn_gap_width_eq {N : ℕ} (hN : 7 ≤ N) {ν : KNNode} (hν : knValid ν) :
    let M := cfMat (N :: ν.word)
    let pts := stagePts ν.stage
    knLo N (knRight ν) - knHi N (knLeft ν) =
      (1 - (mF4⁻¹ - MF4⁻¹)) / (((M.q : ℝ) * pts.2.1 + M.q') * ((M.q : ℝ) * pts.2.2.1 + M.q')) := by
  dsimp only
  have hw_pos : ∀ b ∈ N :: ν.word, 1 ≤ b := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · omega
    · exact (hν b hb').1
  have hpts := stagePts_bounds ν.stage
  have hx1 : 0 < (stagePts ν.stage).2.1 := by linarith [hpts.1, hpts.2.1]
  have hx2 : 0 < (stagePts ν.stage).2.2.1 := by linarith [hpts.1, hpts.2.1, hpts.2.2.1]
  cases hpar : (ν.word.length % 2 == 0)
  · have hend := kn_endpoints_odd N ν hpar
    have heven : Even (N :: ν.word).length := by
      simp only [List.length_cons]
      have hmod : ν.word.length % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one ν.word.length with h0 | h1
        · simp [h0] at hpar
        · exact h1
      rw [Nat.even_iff]; omega
    rw [hend.2.2.2.2.1, hend.2.2.2.1, evalCFWithTail_diff_even hw_pos heven hx1 hx2, hpts.2.2.2.2.2.2.2]
  · have hend := kn_endpoints_even N ν hpar
    have hodd : Odd (N :: ν.word).length := by
      simp only [List.length_cons]
      have hmod : ν.word.length % 2 = 0 := by simpa using hpar
      rw [Nat.odd_iff]; omega
    rw [hend.2.2.2.2.1, hend.2.2.2.1, evalCFWithTail_diff_odd hw_pos hodd hx1 hx2, hpts.2.2.2.2.2.2.2]

lemma kn_add_thickness {N : ℕ} (hN : 7 ≤ N) {ν : KNNode} (hν : knValid ν) :
    knLo N (knRight ν) - knHi N (knLeft ν) ≤ (4 / 5) * (knHi N (knLeft ν) - knLo N ν) ∧
    knLo N (knRight ν) - knHi N (knLeft ν) ≤ (4 / 5) * (knHi N ν - knLo N (knRight ν)) := by
  have hw_pos : ∀ b ∈ N :: ν.word, 1 ≤ b := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · omega
    · exact (hν b hb').1
  obtain ⟨hq1, hqq⟩ := cfMat_cons_q (a := N) (fun b hb => (hν b hb).1)
  have hQ1 : (1 : ℝ) ≤ (cfMat (N :: ν.word)).q := by exact_mod_cast hq1
  have hQQ : ((cfMat (N :: ν.word)).q' : ℝ) ≤ (cfMat (N :: ν.word)).q := by exact_mod_cast hqq
  have hQ'0 : (0 : ℝ) ≤ (cfMat (N :: ν.word)).q' := Nat.cast_nonneg _
  have hpts := stagePts_bounds ν.stage
  set pts := stagePts ν.stage
  set Q : ℝ := ((cfMat (N :: ν.word)).q : ℝ)
  set Q' : ℝ := ((cfMat (N :: ν.word)).q' : ℝ)
  have hx0 : 0 < pts.1 := by linarith [hpts.1]
  have hx1 : 0 < pts.2.1 := by linarith [hpts.1, hpts.2.1]
  have hx2 : 0 < pts.2.2.1 := by linarith [hpts.1, hpts.2.1, hpts.2.2.1]
  have hx3 : 0 < pts.2.2.2 := by linarith [hpts.1, hpts.2.1, hpts.2.2.1, hpts.2.2.2.1]
  have hd0 : 0 < Q * pts.1 + Q' := by nlinarith
  have hd1 : 0 < Q * pts.2.1 + Q' := by nlinarith
  have hd2 : 0 < Q * pts.2.2.1 + Q' := by nlinarith
  have hd3 : 0 < Q * pts.2.2.2 + Q' := by nlinarith
  -- Bound 1: `(x2 - x1) / (d1 * d2) ≤ (4/5) * (x1 - x0) / (d0 * d1)`
  have hineq1 : (pts.2.2.1 - pts.2.1) / ((Q * pts.2.1 + Q') * (Q * pts.2.2.1 + Q')) ≤
      (4 / 5) * ((pts.2.1 - pts.1) / ((Q * pts.1 + Q') * (Q * pts.2.1 + Q'))) := by
    rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hd1 hd2) (mul_pos hd0 hd1)]
    have hlin : (pts.2.2.1 - pts.2.1) * (Q * pts.1 + Q') ≤
        (4 / 5) * (pts.2.1 - pts.1) * (Q * pts.2.2.1 + Q') := by
      have hw1 : pts.2.2.1 - pts.2.1 < 3791 / 10000 := hpts.2.2.2.2.2.2.1
      have hw0 : (6209 / 10000 : ℝ) < pts.2.1 - pts.1 := hpts.2.2.2.2.2.1
      have hle_d : Q * pts.1 + Q' ≤ Q * pts.2.2.1 + Q' := by nlinarith [hpts.2.1, hpts.2.2.1]
      nlinarith
    nlinarith
  -- Bound 2: `(x2 - x1) / (d1 * d2) ≤ (4/5) * (x3 - x2) / (d2 * d3)`
  have hineq2 : (pts.2.2.1 - pts.2.1) / ((Q * pts.2.1 + Q') * (Q * pts.2.2.1 + Q')) ≤
      (4 / 5) * ((pts.2.2.2 - pts.2.2.1) / ((Q * pts.2.2.1 + Q') * (Q * pts.2.2.2 + Q'))) := by
    rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hd1 hd2) (mul_pos hd2 hd3)]
    have hlin : (pts.2.2.1 - pts.2.1) * (Q * pts.2.2.2 + Q') ≤
        (4 / 5) * (pts.2.2.2 - pts.2.2.1) * (Q * pts.2.1 + Q') := by
      have ⟨_, _, _, _, hMlo, hMhi, hmlo, hmhi⟩ := mF4_MF4_bounds
      have hW_hi : pts.2.2.1 - pts.2.1 ≤ 38 / 100 := le_of_lt (lt_trans hpts.2.2.2.2.2.2.1 (by norm_num))
      have hW_nn : 0 ≤ pts.2.2.1 - pts.2.1 := le_of_lt (sub_pos.mpr hpts.2.2.1)
      have hx3_hi : pts.2.2.2 ≤ 483 / 100 := by
        rw [hpts.2.2.2.2.1]; linarith [mF4_MF4_bounds.2.2.2.1]
      have hd3_nn : 0 ≤ Q * pts.2.2.2 + Q' := le_of_lt hd3
      have hd1_nn : 0 ≤ Q * pts.2.1 + Q' := le_of_lt hd1
      have h1 : (pts.2.2.1 - pts.2.1) * (Q * pts.2.2.2 + Q') ≤
          (38 / 100) * (Q * (483 / 100) + Q') := by
        have hQx3 : Q * pts.2.2.2 + Q' ≤ Q * (483 / 100) + Q' := by
          linarith [mul_le_mul_of_nonneg_left hx3_hi (by linarith : 0 ≤ Q)]
        exact mul_le_mul hW_hi hQx3 hd3_nn (by norm_num)
      have h2 : (38 / 100) * (Q * (483 / 100) + Q') ≤
          (4 / 5) * (pts.2.2.2 - pts.2.2.1) * (Q * pts.2.1 + Q') := by
        dsimp only [pts]
        cases hst : ν.stage
        · dsimp only [stagePts, tailLo, tailHi]; push_cast
          have ha : (262 / 100 : ℝ) ≤ 4 + mF4⁻¹ - (2 + MF4⁻¹) := by linarith
          have hb : (182 / 100 : ℝ) * Q + Q' ≤ Q * (1 + mF4⁻¹) + Q' := by
            linarith [mul_le_mul_of_nonneg_left (le_of_lt hmlo) (by linarith : 0 ≤ Q)]
          have hm : (4 / 5) * (262 / 100) * ((182 / 100) * Q + Q') ≤
              (4 / 5) * (4 + mF4⁻¹ - (2 + MF4⁻¹)) * (Q * (1 + mF4⁻¹) + Q') :=
            mul_le_mul (by linarith) hb (by linarith) (by linarith)
          linarith
        · dsimp only [stagePts, tailLo, tailHi]; push_cast
          have ha : (162 / 100 : ℝ) ≤ 4 + mF4⁻¹ - (3 + MF4⁻¹) := by linarith
          have hb : (282 / 100 : ℝ) * Q + Q' ≤ Q * (2 + mF4⁻¹) + Q' := by
            linarith [mul_le_mul_of_nonneg_left (le_of_lt hmlo) (by linarith : 0 ≤ Q)]
          have hm : (4 / 5) * (162 / 100) * ((282 / 100) * Q + Q') ≤
              (4 / 5) * (4 + mF4⁻¹ - (3 + MF4⁻¹)) * (Q * (2 + mF4⁻¹) + Q') :=
            mul_le_mul (by linarith) hb (by linarith) (by linarith)
          linarith
        · dsimp only [stagePts, tailLo, tailHi]; push_cast
          have ha : (6209 / 10000 : ℝ) ≤ 4 + mF4⁻¹ - (4 + MF4⁻¹) := by linarith
          have hb : (3828 / 1000 : ℝ) * Q + Q' ≤ Q * (3 + mF4⁻¹) + Q' := by
            linarith [mul_le_mul_of_nonneg_left (le_of_lt hmlo) (by linarith : 0 ≤ Q)]
          have hm : (4 / 5) * (6209 / 10000) * ((3828 / 1000) * Q + Q') ≤
              (4 / 5) * (4 + mF4⁻¹ - (4 + MF4⁻¹)) * (Q * (3 + mF4⁻¹) + Q') :=
            mul_le_mul (by linarith) hb (by linarith) (by linarith)
          linarith
      exact le_trans h1 h2
    have hd2_nn : 0 ≤ Q * pts.2.2.1 + Q' := le_of_lt hd2
    calc (pts.2.2.1 - pts.2.1) * ((Q * pts.2.2.1 + Q') * (Q * pts.2.2.2 + Q'))
        = ((pts.2.2.1 - pts.2.1) * (Q * pts.2.2.2 + Q')) * (Q * pts.2.2.1 + Q') := by ring
      _ ≤ ((4 / 5) * (pts.2.2.2 - pts.2.2.1) * (Q * pts.2.1 + Q')) * (Q * pts.2.2.1 + Q') :=
          mul_le_mul_of_nonneg_right hlin hd2_nn
      _ = (4 / 5) * (pts.2.2.2 - pts.2.2.1) * ((Q * pts.2.1 + Q') * (Q * pts.2.2.1 + Q')) := by ring
  cases hpar : (ν.word.length % 2 == 0)
  · have hend := kn_endpoints_odd N ν hpar
    have heven : Even (N :: ν.word).length := by
      simp only [List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one ν.word.length with h0 | h1
      · simp [h0] at hpar
      · rw [Nat.even_iff]; omega
    rw [hend.1, hend.2.1, hend.2.2.2.1, hend.2.2.2.2.1,
      evalCFWithTail_diff_even hw_pos heven hx1 hx2,
      evalCFWithTail_diff_even hw_pos heven hx0 hx1,
      evalCFWithTail_diff_even hw_pos heven hx2 hx3]
    exact ⟨hineq1, hineq2⟩
  · have hend := kn_endpoints_even N ν hpar
    have hodd : Odd (N :: ν.word).length := by
      simp only [List.length_cons]
      have h0 : ν.word.length % 2 = 0 := by simpa using hpar
      rw [Nat.odd_iff]; omega
    rw [hend.1, hend.2.1, hend.2.2.2.1, hend.2.2.2.2.1,
      evalCFWithTail_diff_odd hw_pos hodd hx1 hx2,
      evalCFWithTail_diff_odd hw_pos hodd hx2 hx3,
      evalCFWithTail_diff_odd hw_pos hodd hx0 hx1]
    exact ⟨hineq2, hineq1⟩

lemma kn_add_mono {N : ℕ} (hN : 7 ≤ N) {ν : KNNode} (hν : knValid ν) :
    knLo N (knRight (pieceA ν)) - knHi N (knLeft (pieceA ν)) ≤
      (4 / 5) * (knLo N (knRight ν) - knHi N (knLeft ν)) ∧
    knLo N (knRight (pieceB ν)) - knHi N (knLeft (pieceB ν)) ≤
      (4 / 5) * (knLo N (knRight ν) - knHi N (knLeft ν)) := by
  obtain ⟨_, _, _, _, hMlo, hMhi, hmlo, hmhi⟩ := mF4_MF4_bounds
  obtain ⟨hq1, hqq⟩ := cfMat_cons_q (a := N) (fun b h => (hν b h).1)
  have hW_pos : 0 < 1 - (mF4⁻¹ - MF4⁻¹) := by linarith
  rw [kn_gap_width_eq hN hν, kn_gap_width_eq hN (knValid_pieceA hν),
    kn_gap_width_eq hN (knValid_pieceB hν)]
  set Q : ℝ := ((cfMat (N :: ν.word)).q : ℝ)
  set Q' : ℝ := ((cfMat (N :: ν.word)).q' : ℝ)
  have hQ1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hq1
  have hQQ : Q' ≤ Q := Nat.cast_le.mpr hqq
  have hQ'0 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hdiv_helper : ∀ {A B C D : ℝ} (c1 c2 : ℝ),
      0 < A → 0 < B → (5 / 4 : ℝ) ≤ c1 * c2 → 0 ≤ c1 → 0 ≤ c2 →
      c1 * A ≤ C → c2 * B ≤ D →
      (1 - (mF4⁻¹ - MF4⁻¹)) / (C * D) ≤ (4 / 5) * ((1 - (mF4⁻¹ - MF4⁻¹)) / (A * B)) := by
    intro A B C D c1 c2 hA hB hc hc1 hc2 hf1 hf2
    have hAB : 0 < A * B := mul_pos hA hB
    have hle : (5 / 4) * (A * B) ≤ C * D := calc
      (5 / 4) * (A * B) ≤ (c1 * c2) * (A * B) := mul_le_mul_of_nonneg_right hc (le_of_lt hAB)
      _ = (c1 * A) * (c2 * B) := by ring
      _ ≤ C * D := mul_le_mul hf1 hf2 (mul_nonneg hc2 (le_of_lt hB)) (le_trans (mul_nonneg hc1 (le_of_lt hA)) hf1)
    have hCD : 0 < C * D := lt_of_lt_of_le (by positivity) hle
    rw [mul_div_assoc', div_le_div_iff₀ hCD hAB]
    linarith [mul_le_mul_of_nonneg_left hle (le_of_lt hW_pos)]
  have hQm_lo : (8281 / 10000 : ℝ) * Q ≤ Q * mF4⁻¹ := by
    linarith [mul_le_mul_of_nonneg_left (le_of_lt hmlo) (by linarith : 0 ≤ Q)]
  have hQm_hi : Q * mF4⁻¹ ≤ (8286 / 10000 : ℝ) * Q := by
    linarith [mul_le_mul_of_nonneg_left (le_of_lt hmhi) (by linarith : 0 ≤ Q)]
  have hQM_lo : (2070 / 10000 : ℝ) * Q ≤ Q * MF4⁻¹ := by
    linarith [mul_le_mul_of_nonneg_left (le_of_lt hMlo) (by linarith : 0 ≤ Q)]
  have hQM_hi : Q * MF4⁻¹ ≤ (2072 / 10000 : ℝ) * Q := by
    linarith [mul_le_mul_of_nonneg_left (le_of_lt hMhi) (by linarith : 0 ≤ Q)]
  have hQ'm_lo : (8281 / 10000 : ℝ) * Q' ≤ Q' * mF4⁻¹ := by
    linarith [mul_le_mul_of_nonneg_left (le_of_lt hmlo) hQ'0]
  have hQ'M_lo : (2070 / 10000 : ℝ) * Q' ≤ Q' * MF4⁻¹ := by
    linarith [mul_le_mul_of_nonneg_left (le_of_lt hMlo) hQ'0]
  cases hst : ν.stage
  · have hmatA := cfMat_append_singleton (N :: ν.word) 1
    dsimp only [pieceA, pieceB]; rw [hst]; dsimp only [stagePts, tailLo, tailHi]
    simp only [List.cons_append] at hmatA ⊢
    rw [hmatA]; dsimp only
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    constructor
    · exact hdiv_helper (5 / 4) 1 (by linarith) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by linarith) (by linarith)
    · exact hdiv_helper (5 / 4) 1 (by linarith) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by linarith) (by linarith)
  · have hmatA := cfMat_append_singleton (N :: ν.word) 2
    dsimp only [pieceA, pieceB]; rw [hst]; dsimp only [stagePts, tailLo, tailHi]
    simp only [List.cons_append] at hmatA ⊢
    rw [hmatA]; dsimp only
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    constructor
    · exact hdiv_helper (5 / 4) 1 (by linarith) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by linarith) (by linarith)
    · exact hdiv_helper (483 / 383) (521 / 421) (by linarith) (by linarith) (by norm_num)
        (by norm_num) (by norm_num) (by linarith) (by linarith)
  · have hmatA := cfMat_append_singleton (N :: ν.word) 3
    have hmatB := cfMat_append_singleton (N :: ν.word) 4
    dsimp only [pieceA, pieceB]; rw [hst]; dsimp only [stagePts, tailLo, tailHi]
    simp only [List.cons_append] at hmatA hmatB ⊢
    rw [hmatA, hmatB]; dsimp only
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    constructor
    · exact hdiv_helper (5 / 4) 1 (by linarith) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by linarith) (by linarith)
    · exact hdiv_helper (5 / 4) 1 (by linarith) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by linarith) (by linarith)

lemma kn_order_and_box {N : ℕ} (hN : 7 ≤ N) {ν : KNNode} (hν : knValid ν) :
    (N : ℝ) ≤ knLo N ν ∧
    knLo N (knLeft ν) = knLo N ν ∧
    knHi N (knRight ν) = knHi N ν ∧
    knLo N ν < knHi N (knLeft ν) ∧
    knHi N (knLeft ν) < knLo N (knRight ν) ∧
    knLo N (knRight ν) < knHi N ν ∧
    knHi N ν ≤ (N : ℝ) + 1 := by
  have hw_pos : ∀ b ∈ N :: ν.word, 1 ≤ b := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · omega
    · exact (hν b hb').1
  have hu_pos : ∀ b ∈ ν.word, 1 ≤ b := fun b hb => (hν b hb).1
  have hpts := stagePts_bounds ν.stage
  set pts := stagePts ν.stage
  obtain ⟨hq1, _⟩ := cfMat_cons_q (a := N) hu_pos
  have hQ1 : (1 : ℝ) ≤ (cfMat (N :: ν.word)).q := by exact_mod_cast hq1
  have hQ'0 : (0 : ℝ) ≤ (cfMat (N :: ν.word)).q' := Nat.cast_nonneg _
  have hx0 : 1 ≤ pts.1 := le_of_lt hpts.1
  have hx3 : 1 ≤ pts.2.2.2 := by linarith [hpts.1, hpts.2.1, hpts.2.2.1, hpts.2.2.2.1]
  cases hpar : (ν.word.length % 2 == 0)
  · have hend := kn_endpoints_odd N ν hpar
    have heven : Even (N :: ν.word).length := by
      simp only [List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one ν.word.length with h0 | h1
      · simp [h0] at hpar
      · rw [Nat.even_iff]; omega
    have hd01 := evalCFWithTail_diff_even hw_pos heven (by linarith : 0 < pts.1) (by linarith [hpts.2.1] : 0 < pts.2.1)
    have hd12 := evalCFWithTail_diff_even hw_pos heven (by linarith [hpts.2.1] : 0 < pts.2.1) (by linarith [hpts.2.1, hpts.2.2.1] : 0 < pts.2.2.1)
    have hd23 := evalCFWithTail_diff_even hw_pos heven (by linarith [hpts.2.1, hpts.2.2.1] : 0 < pts.2.2.1) (by linarith : 0 < pts.2.2.2)
    have hp01 : 0 < evalCFWithTail (N :: ν.word) pts.2.1 - evalCFWithTail (N :: ν.word) pts.1 := by
      rw [hd01]; exact div_pos (by linarith [hpts.2.1]) (mul_pos (by nlinarith) (by nlinarith [hpts.2.1]))
    have hp12 : 0 < evalCFWithTail (N :: ν.word) pts.2.2.1 - evalCFWithTail (N :: ν.word) pts.2.1 := by
      rw [hd12]; exact div_pos (by linarith [hpts.2.2.1]) (mul_pos (by nlinarith [hpts.2.1]) (by nlinarith [hpts.2.1, hpts.2.2.1]))
    have hp23 : 0 < evalCFWithTail (N :: ν.word) pts.2.2.2 - evalCFWithTail (N :: ν.word) pts.2.2.1 := by
      rw [hd23]; exact div_pos (by linarith [hpts.2.2.2.1]) (mul_pos (by nlinarith [hpts.2.1, hpts.2.2.1]) (by nlinarith))
    rw [hend.1, hend.2.1, hend.2.2.1, hend.2.2.2.1, hend.2.2.2.2.1, hend.2.2.2.2.2]
    exact ⟨(evalCFWithTail_N_bounds ν.word hu_pos hx0).1, rfl, rfl,
      by linarith, by linarith, by linarith, (evalCFWithTail_N_bounds ν.word hu_pos hx3).2⟩
  · have hend := kn_endpoints_even N ν hpar
    have hodd : Odd (N :: ν.word).length := by
      simp only [List.length_cons]
      have h0 : ν.word.length % 2 = 0 := by simpa using hpar
      rw [Nat.odd_iff]; omega
    have hd01 := evalCFWithTail_diff_odd hw_pos hodd (by linarith : 0 < pts.1) (by linarith [hpts.2.1] : 0 < pts.2.1)
    have hd12 := evalCFWithTail_diff_odd hw_pos hodd (by linarith [hpts.2.1] : 0 < pts.2.1) (by linarith [hpts.2.1, hpts.2.2.1] : 0 < pts.2.2.1)
    have hd23 := evalCFWithTail_diff_odd hw_pos hodd (by linarith [hpts.2.1, hpts.2.2.1] : 0 < pts.2.2.1) (by linarith : 0 < pts.2.2.2)
    have hp01 : 0 < evalCFWithTail (N :: ν.word) pts.1 - evalCFWithTail (N :: ν.word) pts.2.1 := by
      rw [hd01]; exact div_pos (by linarith [hpts.2.1]) (mul_pos (by nlinarith) (by nlinarith [hpts.2.1]))
    have hp12 : 0 < evalCFWithTail (N :: ν.word) pts.2.1 - evalCFWithTail (N :: ν.word) pts.2.2.1 := by
      rw [hd12]; exact div_pos (by linarith [hpts.2.2.1]) (mul_pos (by nlinarith [hpts.2.1]) (by nlinarith [hpts.2.1, hpts.2.2.1]))
    have hp23 : 0 < evalCFWithTail (N :: ν.word) pts.2.2.1 - evalCFWithTail (N :: ν.word) pts.2.2.2 := by
      rw [hd23]; exact div_pos (by linarith [hpts.2.2.2.1]) (mul_pos (by nlinarith [hpts.2.1, hpts.2.2.1]) (by nlinarith))
    rw [hend.1, hend.2.1, hend.2.2.1, hend.2.2.2.1, hend.2.2.2.2.1, hend.2.2.2.2.2]
    exact ⟨(evalCFWithTail_N_bounds ν.word hu_pos hx3).1, rfl, rfl,
      by linarith, by linarith, by linarith, (evalCFWithTail_N_bounds ν.word hu_pos hx0).2⟩

/-- The `MultBridgeTree` instance on `K_N` for `N ≥ 7`. -/
noncomputable def knTree (N : ℕ) (hN : 7 ≤ N) : MultBridgeTree KNNode where
  lo := knLo N
  hi := knHi N
  left := knLeft
  right := knRight
  valid := knValid
  valid_left := fun _ h => knValid_left h
  valid_right := fun _ h => knValid_right h
  lo_pos := fun ν h => by
    have h7 : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [(kn_order_and_box hN h).1]
  lo_left := fun ν h => (kn_order_and_box hN h).2.1
  hi_right := fun ν h => (kn_order_and_box hN h).2.2.1
  split_lt := fun ν h => (kn_order_and_box hN h).2.2.2.2.1
  left_lt := fun ν h => (kn_order_and_box hN h).2.2.2.1
  right_lt := fun ν h => (kn_order_and_box hN h).2.2.2.2.2.1
  thick_left := fun ν h => by
    have h7 : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hob := kn_order_and_box hN h
    have hadd := kn_add_thickness hN h
    rw [hob.2.1]
    exact (mult_thick_of_add_four_fifths h7 hob.1 hob.2.2.2.1 hob.2.2.2.2.1
      hob.2.2.2.2.2.1 hob.2.2.2.2.2.2 hadd.1 hadd.2).1
  thick_right := fun ν h => by
    have h7 : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hob := kn_order_and_box hN h
    have hadd := kn_add_thickness hN h
    rw [hob.2.2.1]
    exact (mult_thick_of_add_four_fifths h7 hob.1 hob.2.2.2.1 hob.2.2.2.2.1
      hob.2.2.2.2.2.1 hob.2.2.2.2.2.2 hadd.1 hadd.2).2
  mono_left := fun ν h => by
    have h7 : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hob := kn_order_and_box hN h
    have hobl := kn_order_and_box hN (knValid_left h)
    have hm := kn_add_mono hN h
    have hsub : knLo N (knRight (knLeft ν)) - knHi N (knLeft (knLeft ν)) ≤
        (4 / 5) * (knLo N (knRight ν) - knHi N (knLeft ν)) := by
      cases hpar : (ν.word.length % 2 == 0)
      · have hl : knLeft ν = pieceA ν := by simp [knLeft, hpar]
        conv_lhs => rw [hl]
        exact hm.1
      · have hl : knLeft ν = pieceB ν := by simp [knLeft, hpar]
        conv_lhs => rw [hl]
        exact hm.2
    exact mult_mono_of_add_four_fifths h7
      (le_trans hob.1 (le_of_lt hob.2.2.2.1)) hob.2.2.2.2.1
      (le_trans (le_of_lt hob.2.2.2.2.2.1) hob.2.2.2.2.2.2)
      (le_trans hobl.1 (le_of_lt hobl.2.2.2.1)) hobl.2.2.2.2.1
      (le_trans (le_of_lt hobl.2.2.2.2.2.1) hobl.2.2.2.2.2.2) hsub
  mono_right := fun ν h => by
    have h7 : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hob := kn_order_and_box hN h
    have hobr := kn_order_and_box hN (knValid_right h)
    have hm := kn_add_mono hN h
    have hsub : knLo N (knRight (knRight ν)) - knHi N (knLeft (knRight ν)) ≤
        (4 / 5) * (knLo N (knRight ν) - knHi N (knLeft ν)) := by
      cases hpar : (ν.word.length % 2 == 0)
      · have hr : knRight ν = pieceB ν := by simp [knRight, hpar]
        conv_lhs => rw [hr]
        exact hm.2
      · have hr : knRight ν = pieceA ν := by simp [knRight, hpar]
        conv_lhs => rw [hr]
        exact hm.1
    exact mult_mono_of_add_four_fifths h7
      (le_trans hob.1 (le_of_lt hob.2.2.2.1)) hob.2.2.2.2.1
      (le_trans (le_of_lt hob.2.2.2.2.2.1) hob.2.2.2.2.2.2)
      (le_trans hobr.1 (le_of_lt hobr.2.2.2.1)) hobr.2.2.2.2.1
      (le_trans (le_of_lt hobr.2.2.2.2.2.1) hobr.2.2.2.2.2.2) hsub
