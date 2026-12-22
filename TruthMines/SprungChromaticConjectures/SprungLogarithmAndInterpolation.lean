module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Rigid-Analytic Sprung Uncompleted Logarithm Matrix on the Open `p`-adic Unit Disc

This module constructs Sprung's literal rigid-analytic `2 × 2` uncompleted logarithm matrix
`Log_{α,β}(1 + X) = H(X) [[1, 1], [-α⁻¹, -β⁻¹]]` (`H(X) = lim_{n → ∞} H_n(X) A^{-(n + c(p))}`)
on the open ultrametric unit disc (`OpenUnitDiscSeries K`), proves Ultrametric Gauss's Lemma,
Sprung's Convergence Lemma 4.4, and finite root stabilization
`evalDisc_sprungH0Matrix_of_pow_eq_one` ([Sprung 2012, Proposition 6.5 / Lemma 6.7](https://arxiv.org/pdf/0903.3419#page=15))
with zero `sorry`.
-/

@[expose] public section

noncomputable section

open scoped Matrix PowerSeries BigOperators Topology
open Filter PowerSeries

namespace TruthMines.SprungChromaticConjectures
/-! ## Section 1: Rigid-Analytic Power Series on the Open Ultrametric Unit Disc -/

section OpenUnitDisc

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- Formal power series `f ∈ K⟦X⟧` converging on every closed subdisc `|z| ≤ r < 1` of the open
unit disc (`∀ r ∈ (0, 1), Summable (fun n ↦ ‖coeff n f‖ * r^n)`). -/
def IsOpenUnitDiscConvergent (f : K⟦X⟧) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ ‖coeff n f‖ * r ^ n

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_of_bdd_at_all_radii {f : K⟦X⟧}
    (hbdd : ∀ s : ℝ, 0 < s → s < 1 → ∃ B : ℝ, ∀ n : ℕ, ‖coeff n f‖ * s ^ n ≤ B) :
    IsOpenUnitDiscConvergent K f := by
  intro r hr0 hr1
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = (r + 1) / 2 := ⟨(r + 1) / 2, rfl⟩
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hrs : r < s := by linarith
  obtain ⟨B, hB⟩ := hbdd s hs0 hs1
  let M : ℝ := max B 0
  have hq0 : 0 ≤ r / s := div_nonneg hr0.le hs0.le
  have hq1 : r / s < 1 := (div_lt_one hs0).mpr hrs
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n))
    (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
  have hs_ne : s ^ n ≠ 0 := pow_ne_zero n hs0.ne'
  calc ‖coeff n f‖ * r ^ n
      = (‖coeff n f‖ * s ^ n) * (r / s) ^ n := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ hs_ne]
    _ ≤ M * (r / s) ^ n :=
        mul_le_mul_of_nonneg_right ((hB n).trans (le_max_left B 0)) (pow_nonneg hq0 n)

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_zero : IsOpenUnitDiscConvergent K 0 := by
  intro r _ _
  simp only [map_zero, norm_zero, zero_mul]
  exact summable_zero

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_C (c : K) : IsOpenUnitDiscConvergent K (C c) := by
  refine isOpenUnitDiscConvergent_of_bdd_at_all_radii K fun s hs0 _ ↦ ⟨‖c‖, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [coeff_C, hn]

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_X : IsOpenUnitDiscConvergent K X := by
  refine isOpenUnitDiscConvergent_of_bdd_at_all_radii K fun s hs0 _ ↦ ⟨s, fun n ↦ ?_⟩
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [coeff_X, hn, hs0.le]

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_of_norm_coeff_le {f : K⟦X⟧} {B : ℝ}
    (hB : ∀ n : ℕ, ‖coeff n f‖ ≤ B) : IsOpenUnitDiscConvergent K f := by
  refine isOpenUnitDiscConvergent_of_bdd_at_all_radii K fun s hs0 hs1 ↦ ⟨max B 0, fun n ↦ ?_⟩
  calc ‖coeff n f‖ * s ^ n
      ≤ max B 0 * 1 := mul_le_mul ((hB n).trans (le_max_left B 0))
          (pow_le_one₀ hs0.le hs1.le) (pow_nonneg hs0.le n) (le_max_right B 0)
    _ = max B 0 := mul_one _

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_add {f g : K⟦X⟧}
    (hf : IsOpenUnitDiscConvergent K f) (hg : IsOpenUnitDiscConvergent K g) :
    IsOpenUnitDiscConvergent K (f + g) := by
  intro r hr0 hr1
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n))
    (fun n ↦ ?_) ((hf r hr0 hr1).add (hg r hr0 hr1))
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr0.le n)

lemma isOpenUnitDiscConvergent_mul {f g : K⟦X⟧}
    (hf : IsOpenUnitDiscConvergent K f) (hg : IsOpenUnitDiscConvergent K g) :
    IsOpenUnitDiscConvergent K (f * g) := by
  refine isOpenUnitDiscConvergent_of_bdd_at_all_radii K fun s hs0 hs1 ↦ ?_
  obtain ⟨Bf, hBf⟩ := (hf s hs0 hs1).tendsto_atTop_zero.bddAbove_range
  obtain ⟨Bg, hBg⟩ := (hg s hs0 hs1).tendsto_atTop_zero.bddAbove_range
  have hBf0 : 0 ≤ Bf := le_trans (by positivity) (hBf ⟨0, rfl⟩)
  have hBg0 : 0 ≤ Bg := le_trans (by positivity) (hBg ⟨0, rfl⟩)
  refine ⟨Bf * Bg, fun n ↦ ?_⟩
  rw [coeff_mul]
  have hs_pos : 0 < s ^ n := pow_pos hs0 n
  rw [← le_div_iff₀ hs_pos]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg hBf0 hBg0) hs_pos.le) fun ij hij ↦ ?_
  rw [le_div_iff₀ hs_pos, norm_mul, ← Finset.mem_antidiagonal.mp hij, pow_add]
  calc ‖coeff ij.1 f‖ * ‖coeff ij.2 g‖ * (s ^ ij.1 * s ^ ij.2)
      = (‖coeff ij.1 f‖ * s ^ ij.1) * (‖coeff ij.2 g‖ * s ^ ij.2) := by ring
    _ ≤ Bf * Bg := mul_le_mul (hBf ⟨ij.1, rfl⟩) (hBg ⟨ij.2, rfl⟩)
        (mul_nonneg (norm_nonneg _) (pow_nonneg hs0.le _)) hBf0

/-- The `K`-subalgebra `A(K) ⊂ K⟦X⟧` of rigid-analytic power series on the open unit disc
([Sprung 2012, Definition 6.10](https://arxiv.org/pdf/0903.3419#page=16)). -/
def OpenUnitDiscSeries : Subalgebra K K⟦X⟧ where
  carrier := { f | IsOpenUnitDiscConvergent K f }
  mul_mem' {f g} hf hg := isOpenUnitDiscConvergent_mul K hf hg
  one_mem' := by change IsOpenUnitDiscConvergent K 1; simpa using isOpenUnitDiscConvergent_C K 1
  add_mem' {f g} hf hg := isOpenUnitDiscConvergent_add K hf hg
  zero_mem' := isOpenUnitDiscConvergent_zero K
  algebraMap_mem' c := isOpenUnitDiscConvergent_C K c

variable {K}

lemma discSeries_summable (f : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖coeff n f.1‖ * r ^ n :=
  f.property r hr0 hr1

lemma discSeries_tendsto_zero (f : OpenUnitDiscSeries K) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ ‖coeff n f.1‖ * r ^ n) atTop (nhds 0) :=
  (discSeries_summable f hr0 hr1).tendsto_atTop_zero

lemma discSeries_bddAbove (f : OpenUnitDiscSeries K) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    BddAbove (Set.range fun n : ℕ ↦ ‖coeff n f.1‖ * r ^ n) :=
  (discSeries_tendsto_zero f hr0 hr1).bddAbove_range

/-- Coordinate variable `X ∈ A(K)`. -/
def discX (K : Type*) [NormedField K] [IsUltrametricDist K] : OpenUnitDiscSeries K :=
  ⟨X, isOpenUnitDiscConvergent_X K⟩

/-- Constant scalar `C c ∈ A(K)`. -/
def discC {K : Type*} [NormedField K] [IsUltrametricDist K] (c : K) : OpenUnitDiscSeries K :=
  algebraMap K (OpenUnitDiscSeries K) c

@[simp]
lemma coe_discX : ((discX K : OpenUnitDiscSeries K) : K⟦X⟧) = X := rfl

@[simp]
lemma coe_discC (c : K) : ((discC c : OpenUnitDiscSeries K) : K⟦X⟧) = C c := rfl

/-- Supremum norm `|f|_r = sup_{n ≥ 0} ‖c_n‖ r^n` on the closed disc of radius `r ∈ (0, 1)`
([Sprung 2012, Definition 4.1](https://arxiv.org/pdf/0903.3419#page=10)). -/
def discNorm (f : OpenUnitDiscSeries K) (r : ℝ) : ℝ :=
  ⨆ n : ℕ, ‖coeff n f.1‖ * r ^ n

lemma coeff_norm_mul_pow_le_discNorm (f : OpenUnitDiscSeries K) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ‖coeff n f.1‖ * r ^ n ≤ discNorm f r :=
  le_ciSup (discSeries_bddAbove f hr0 hr1) n

lemma discNorm_nonneg (f : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ discNorm f r :=
  le_trans (by positivity) (coeff_norm_mul_pow_le_discNorm f hr0 hr1 0)

lemma discNorm_le_iff (f : OpenUnitDiscSeries K) {r B : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (_hB : 0 ≤ B) :
    discNorm f r ≤ B ↔ ∀ n : ℕ, ‖coeff n f.1‖ * r ^ n ≤ B := by
  constructor
  · intro h n; exact (coeff_norm_mul_pow_le_discNorm f hr0 hr1 n).trans h
  · intro h; exact ciSup_le h

@[simp]
lemma discNorm_zero (r : ℝ) : discNorm (0 : OpenUnitDiscSeries K) r = 0 := by
  simp [discNorm]

@[simp]
lemma discNorm_neg (f : OpenUnitDiscSeries K) (r : ℝ) : discNorm (-f) r = discNorm f r := by
  unfold discNorm
  congr 1; ext n; simp

lemma discNorm_C (c : K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discC c) r = ‖c‖ := by
  apply le_antisymm
  · refine (discNorm_le_iff (discC c) hr0 hr1 (norm_nonneg c)).mpr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [coeff_C, hn]
  · simpa using coeff_norm_mul_pow_le_discNorm (discC c) hr0 hr1 0

lemma discNorm_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (1 : OpenUnitDiscSeries K) r = 1 := by
  have h1 : (1 : OpenUnitDiscSeries K) = discC 1 := (map_one _).symm
  rw [h1, discNorm_C 1 hr0 hr1, norm_one]

lemma discNorm_X {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discX K) r = r := by
  apply le_antisymm
  · refine (discNorm_le_iff (discX K) hr0 hr1 hr0.le).mpr fun n ↦ ?_
    change ‖coeff n (X : K⟦X⟧)‖ * r ^ n ≤ r
    rcases eq_or_ne n 1 with rfl | hn
    · simp
    · simp [coeff_X, hn, hr0.le]
  · have h1 := coeff_norm_mul_pow_le_discNorm (discX K) hr0 hr1 1
    change ‖coeff 1 (X : K⟦X⟧)‖ * r ^ 1 ≤ discNorm (discX K) r at h1
    simpa using h1

lemma discNorm_eq_zero_iff (f : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm f r = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext n
    have hn := coeff_norm_mul_pow_le_discNorm f hr0 hr1 n
    rw [h] at hn
    have hpow : 0 < r ^ n := pow_pos hr0 n
    have hnorm0 : ‖coeff n f.1‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left hn hpow) (norm_nonneg _)
    simpa using norm_eq_zero.mp hnorm0
  · rintro rfl; exact discNorm_zero r

/-! ## Section 2: Ultrametric Gauss's Lemma and Evaluation on `|z| < 1` -/

lemma discNorm_add_le (f g : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (f + g) r ≤ max (discNorm f r) (discNorm g r) := by
  refine (discNorm_le_iff (f + g) hr0 hr1
    (le_max_of_le_left (discNorm_nonneg f hr0 hr1))).mpr fun n ↦ ?_
  change ‖coeff n (f.1 + g.1)‖ * r ^ n ≤ _
  rw [map_add]
  calc ‖coeff n f.1 + coeff n g.1‖ * r ^ n
      ≤ max ‖coeff n f.1‖ ‖coeff n g.1‖ * r ^ n :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr0.le n)
    _ = max (‖coeff n f.1‖ * r ^ n) (‖coeff n g.1‖ * r ^ n) :=
        max_mul_of_nonneg _ _ (pow_nonneg hr0.le n)
    _ ≤ max (discNorm f r) (discNorm g r) :=
        max_le_max (coeff_norm_mul_pow_le_discNorm f hr0 hr1 n)
          (coeff_norm_mul_pow_le_discNorm g hr0 hr1 n)

lemma discNorm_sum_le {ι : Type*} (s : Finset ι) (F : ι → OpenUnitDiscSeries K)
    {r B : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, discNorm (F i) r ≤ B) :
    discNorm (∑ i ∈ s, F i) r ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB0
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (discNorm_add_le (F a) (∑ i ∈ t, F i) hr0 hr1).trans
        (max_le (hB a (Finset.mem_insert_self a t))
          (ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)))

/-- Every nonzero `f ∈ A(K)` attains `|f|_r` at a unique largest degree `i₀ : ℕ`. -/
lemma exists_greatest_coeff_eq_discNorm {f : OpenUnitDiscSeries K} (hf : f ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ i₀ : ℕ, ‖coeff i₀ f.1‖ * r ^ i₀ = discNorm f r ∧
      ∀ i : ℕ, i₀ < i → ‖coeff i f.1‖ * r ^ i < discNorm f r := by
  have hpos : 0 < discNorm f r :=
    lt_of_le_of_ne (discNorm_nonneg f hr0 hr1)
      (Ne.symm ((discNorm_eq_zero_iff f hr0 hr1).not.mpr hf))
  have hhalf_lt : discNorm f r / 2 < discNorm f r := half_lt_self hpos
  have hev : ∀ᶠ n : ℕ in atTop, ‖coeff n f.1‖ * r ^ n < discNorm f r / 2 :=
    (discSeries_tendsto_zero f hr0 hr1).eventually (gt_mem_nhds (half_pos hpos))
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  let S := Finset.range (N + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  obtain ⟨m, hm_gt⟩ := exists_lt_of_lt_ciSup hhalf_lt
  have hm_lt : m < N + 1 := by
    by_contra! hge
    exact not_lt_of_ge (hN m (by omega)).le hm_gt
  have hsup_eq : S.sup' hS_ne (fun n : ℕ ↦ ‖coeff n f.1‖ * r ^ n) = discNorm f r := by
    apply le_antisymm
    · exact Finset.sup'_le hS_ne _ fun n _ ↦ coeff_norm_mul_pow_le_discNorm f hr0 hr1 n
    · refine (discNorm_le_iff f hr0 hr1 ?_).mpr fun n ↦ ?_
      · exact le_trans (by positivity)
          (Finset.le_sup' (f := fun k : ℕ ↦ ‖coeff k f.1‖ * r ^ k) (Finset.mem_range.mpr hm_lt))
      · by_cases hn : n < N + 1
        · exact Finset.le_sup' (f := fun k : ℕ ↦ ‖coeff k f.1‖ * r ^ k) (Finset.mem_range.mpr hn)
        · have h1 : ‖coeff n f.1‖ * r ^ n < discNorm f r / 2 := hN n (by omega)
          have h2 : discNorm f r / 2 < S.sup' hS_ne (fun k : ℕ ↦ ‖coeff k f.1‖ * r ^ k) :=
            lt_of_lt_of_le hm_gt
              (Finset.le_sup' (f := fun k : ℕ ↦ ‖coeff k f.1‖ * r ^ k) (Finset.mem_range.mpr hm_lt))
          exact (h1.trans h2).le
  obtain ⟨j, hjS, hj_eq⟩ := S.exists_mem_eq_sup' hS_ne (fun n : ℕ ↦ ‖coeff n f.1‖ * r ^ n)
  rw [hsup_eq] at hj_eq
  let T := S.filter fun n : ℕ ↦ ‖coeff n f.1‖ * r ^ n = discNorm f r
  have hT_ne : T.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hjS, hj_eq.symm⟩⟩
  let i₀ := T.max' hT_ne
  have hi₀_mem : i₀ ∈ T := Finset.max'_mem T hT_ne
  refine ⟨i₀, (Finset.mem_filter.mp hi₀_mem).2, fun i hi ↦ ?_⟩
  by_cases hiS : i ∈ S
  · have hle := coeff_norm_mul_pow_le_discNorm f hr0 hr1 i
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    exact not_le_of_gt hi (Finset.le_max' T i (Finset.mem_filter.mpr ⟨hiS, heq⟩))
  · have hiN : N ≤ i := by
      rw [Finset.mem_range] at hiS
      omega
    exact (hN i hiN).trans hhalf_lt

/-- **Ultrametric Gauss's Lemma** on `OpenUnitDiscSeries K`:
`|f * g|_r = |f|_r * |g|_r` for all `f, g ∈ A(K)` and `r ∈ (0, 1)`. -/
theorem discNorm_mul (f g : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (f * g) r = discNorm f r * discNorm g r := by
  by_cases hf : f = 0
  · subst hf; simp
  by_cases hg : g = 0
  · subst hg; simp
  have hle : discNorm (f * g) r ≤ discNorm f r * discNorm g r := by
    refine (discNorm_le_iff (f * g) hr0 hr1
      (mul_nonneg (discNorm_nonneg f hr0 hr1) (discNorm_nonneg g hr0 hr1))).mpr fun n ↦ ?_
    change ‖coeff n (f.1 * g.1)‖ * r ^ n ≤ _
    rw [coeff_mul]
    have hpow_pos : 0 < r ^ n := pow_pos hr0 n
    rw [← le_div_iff₀ hpow_pos]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (mul_nonneg (discNorm_nonneg f hr0 hr1) (discNorm_nonneg g hr0 hr1)) hpow_pos.le)
      fun ij hij ↦ ?_
    rw [le_div_iff₀ hpow_pos, norm_mul, ← Finset.mem_antidiagonal.mp hij, pow_add]
    calc ‖coeff ij.1 f.1‖ * ‖coeff ij.2 g.1‖ * (r ^ ij.1 * r ^ ij.2)
        = (‖coeff ij.1 f.1‖ * r ^ ij.1) * (‖coeff ij.2 g.1‖ * r ^ ij.2) := by ring
      _ ≤ discNorm f r * discNorm g r :=
        mul_le_mul (coeff_norm_mul_pow_le_discNorm f hr0 hr1 ij.1)
          (coeff_norm_mul_pow_le_discNorm g hr0 hr1 ij.2)
          (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
          (discNorm_nonneg f hr0 hr1)
  refine le_antisymm hle ?_
  obtain ⟨i₀, hi₀_eq, hi₀_gt⟩ := exists_greatest_coeff_eq_discNorm hf hr0 hr1
  obtain ⟨j₀, hj₀_eq, hj₀_gt⟩ := exists_greatest_coeff_eq_discNorm hg hr0 hr1
  have hfn_pos : 0 < discNorm f r :=
    lt_of_le_of_ne (discNorm_nonneg f hr0 hr1)
      (Ne.symm ((discNorm_eq_zero_iff f hr0 hr1).not.mpr hf))
  have hgn_pos : 0 < discNorm g r :=
    lt_of_le_of_ne (discNorm_nonneg g hr0 hr1)
      (Ne.symm ((discNorm_eq_zero_iff g hr0 hr1).not.mpr hg))
  let n₀ := i₀ + j₀
  suffices h_at_n₀ : ‖coeff n₀ (f * g).1‖ * r ^ n₀ = discNorm f r * discNorm g r by
    rw [← h_at_n₀]
    exact coeff_norm_mul_pow_le_discNorm (f * g) hr0 hr1 n₀
  change ‖coeff n₀ (f.1 * g.1)‖ * r ^ n₀ = _
  rw [coeff_mul]
  have hmem : (i₀, j₀) ∈ Finset.antidiagonal n₀ := Finset.mem_antidiagonal.mpr rfl
  rw [← Finset.add_sum_erase _ _ hmem]
  let main := coeff i₀ f.1 * coeff j₀ g.1
  let rest := ∑ ij ∈ (Finset.antidiagonal n₀).erase (i₀, j₀), coeff ij.1 f.1 * coeff ij.2 g.1
  have hmain_norm : ‖main‖ * r ^ n₀ = discNorm f r * discNorm g r := by
    dsimp [main, n₀]
    rw [norm_mul, pow_add]
    calc ‖coeff i₀ f.1‖ * ‖coeff j₀ g.1‖ * (r ^ i₀ * r ^ j₀)
        = (‖coeff i₀ f.1‖ * r ^ i₀) * (‖coeff j₀ g.1‖ * r ^ j₀) := by ring
      _ = discNorm f r * discNorm g r := by rw [hi₀_eq, hj₀_eq]
  have hterm_lt : ∀ ij ∈ (Finset.antidiagonal n₀).erase (i₀, j₀),
      ‖coeff ij.1 f.1 * coeff ij.2 g.1‖ * r ^ n₀ < discNorm f r * discNorm g r := by
    intro ij hij
    rcases Finset.mem_erase.mp hij with ⟨hij_ne, hij_anti⟩
    have hsum_ij : ij.1 + ij.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hij_anti
    have hne_pair : ij.1 ≠ i₀ ∨ ij.2 ≠ j₀ := by
      by_contra! heq
      exact hij_ne (Prod.ext heq.1 heq.2)
    have hstrict : i₀ < ij.1 ∨ j₀ < ij.2 := by omega
    dsimp [n₀]
    rw [norm_mul, ← hsum_ij, pow_add]
    have hprod_eq :
        ‖coeff ij.1 f.1‖ * ‖coeff ij.2 g.1‖ * (r ^ ij.1 * r ^ ij.2) =
          (‖coeff ij.1 f.1‖ * r ^ ij.1) * (‖coeff ij.2 g.1‖ * r ^ ij.2) := by ring
    rw [hprod_eq]
    rcases hstrict with hi_lt | hj_lt
    · have h1 := hi₀_gt ij.1 hi_lt
      have h2 := coeff_norm_mul_pow_le_discNorm g hr0 hr1 ij.2
      rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg (coeff ij.2 g.1)) (pow_nonneg hr0.le ij.2))
        with h20 | h2pos
      · rw [← h20, mul_zero]; exact mul_pos hfn_pos hgn_pos
      · exact (mul_lt_mul_of_pos_right h1 h2pos).trans_le
          (mul_le_mul_of_nonneg_left h2 hfn_pos.le)
    · have h1 := coeff_norm_mul_pow_le_discNorm f hr0 hr1 ij.1
      have h2 := hj₀_gt ij.2 hj_lt
      rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg (coeff ij.1 f.1)) (pow_nonneg hr0.le ij.1))
        with h10 | h1pos
      · rw [← h10, zero_mul]; exact mul_pos hfn_pos hgn_pos
      · exact (mul_lt_mul_of_pos_left h2 h1pos).trans_le
          (mul_le_mul_of_nonneg_right h1 hgn_pos.le)
  have hrest_lt : ‖rest‖ * r ^ n₀ < ‖main‖ * r ^ n₀ := by
    rw [hmain_norm]
    have hsum_lt : ∀ (S : Finset (ℕ × ℕ)),
        (∀ ij ∈ S, ‖coeff ij.1 f.1 * coeff ij.2 g.1‖ * r ^ n₀ < discNorm f r * discNorm g r) →
        ‖∑ ij ∈ S, coeff ij.1 f.1 * coeff ij.2 g.1‖ * r ^ n₀ < discNorm f r * discNorm g r := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
          intro _
          rw [Finset.sum_empty, norm_zero, zero_mul]
          exact mul_pos hfn_pos hgn_pos
      | insert a t ha ih =>
          intro hS
          rw [Finset.sum_insert ha]
          calc ‖coeff a.1 f.1 * coeff a.2 g.1 + ∑ ij ∈ t, coeff ij.1 f.1 * coeff ij.2 g.1‖ * r ^ n₀
              ≤ max ‖coeff a.1 f.1 * coeff a.2 g.1‖
                  ‖∑ ij ∈ t, coeff ij.1 f.1 * coeff ij.2 g.1‖ * r ^ n₀ :=
                mul_le_mul_of_nonneg_right
                  (IsUltrametricDist.norm_add_le_max
                    (coeff a.1 f.1 * coeff a.2 g.1)
                    (∑ ij ∈ t, coeff ij.1 f.1 * coeff ij.2 g.1))
                  (pow_nonneg hr0.le n₀)
            _ = max (‖coeff a.1 f.1 * coeff a.2 g.1‖ * r ^ n₀)
                  (‖∑ ij ∈ t, coeff ij.1 f.1 * coeff ij.2 g.1‖ * r ^ n₀) :=
                max_mul_of_nonneg _ _ (pow_nonneg hr0.le n₀)
            _ < discNorm f r * discNorm g r :=
                max_lt (hS a (Finset.mem_insert_self a t))
                  (ih fun ij hij ↦ hS ij (Finset.mem_insert_of_mem hij))
    exact hsum_lt _ hterm_lt
  have hpow_pos : 0 < r ^ n₀ := pow_pos hr0 n₀
  have hrest_lt' : ‖rest‖ < ‖main‖ := lt_of_mul_lt_mul_right hrest_lt hpow_pos.le
  change ‖main + rest‖ * r ^ n₀ = _
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest_lt'.ne', max_eq_left hrest_lt'.le,
    hmain_norm]

section CompleteEval

variable [CompleteSpace K]

lemma summable_evalDisc (f : OpenUnitDiscSeries K) {z : K} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ coeff n f.1 * z ^ n := by
  set r : ℝ := (‖z‖ + 1) / 2 with hr_def
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hzr : ‖z‖ ≤ r := by linarith
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (discSeries_summable f hr0 hr1)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzr n) (norm_nonneg _)

/-- Evaluation ring homomorphism `f ↦ f(z) = ∑'_{n ≥ 0} c_n z^n` at any `z ∈ K` with `‖z‖ < 1`. -/
def evalDiscHom {z : K} (hz : ‖z‖ < 1) : OpenUnitDiscSeries K →+* K where
  toFun f := ∑' n : ℕ, coeff n f.1 * z ^ n
  map_zero' := by simp
  map_one' := by
    change (∑' n : ℕ, coeff n (1 : K⟦X⟧) * z ^ n) = 1
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [coeff_one, hn]
  map_add' f g := by
    change (∑' n : ℕ, coeff n (f.1 + g.1) * z ^ n) = _
    simp only [map_add, add_mul]
    exact (summable_evalDisc f hz).tsum_add (summable_evalDisc g hz)
  map_mul' f g := by
    set r : ℝ := (‖z‖ + 1) / 2 with hr_def
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hr0 : 0 < r := by linarith
    have hr1 : r < 1 := by linarith
    have hzr : ‖z‖ ≤ r := by linarith
    have hfn : Summable fun n : ℕ ↦ ‖coeff n f.1 * z ^ n‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (discSeries_summable f hr0 hr1)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzr n) (norm_nonneg _)
    have hgn : Summable fun n : ℕ ↦ ‖coeff n g.1 * z ^ n‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (discSeries_summable g hr0 hr1)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzr n) (norm_nonneg _)
    symm
    calc (∑' n : ℕ, coeff n f.1 * z ^ n) * (∑' n : ℕ, coeff n g.1 * z ^ n)
        = ∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n,
            (coeff ij.1 f.1 * z ^ ij.1) * (coeff ij.2 g.1 * z ^ ij.2) :=
          tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
      _ = ∑' n : ℕ, coeff n (f.1 * g.1) * z ^ n := by
          congr 1; ext n
          rw [coeff_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          rw [← Finset.mem_antidiagonal.mp hij, pow_add]
          ring

@[simp]
lemma evalDiscHom_C {z : K} (hz : ‖z‖ < 1) (c : K) :
    evalDiscHom hz (discC c) = c := by
  change (∑' n : ℕ, coeff n (C c) * z ^ n) = c
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [coeff_C, hn]

@[simp]
lemma evalDiscHom_X {z : K} (hz : ‖z‖ < 1) :
    evalDiscHom hz (discX K) = z := by
  have h : (∑' n : ℕ, coeff n (X : K⟦X⟧) * z ^ n) = z := by
    rw [tsum_eq_single 1]
    · simp
    · intro n hn; simp [coeff_X, hn]
  exact h

/-- Ultrametric Maximum Modulus Inequality: `‖f(z)‖ ≤ |f|_r` whenever `‖z‖ ≤ r < 1`. -/
theorem norm_evalDiscHom_le (f : OpenUnitDiscSeries K) {z : K} (hz : ‖z‖ < 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hzr : ‖z‖ ≤ r) :
    ‖evalDiscHom hz f‖ ≤ discNorm f r := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (discNorm_nonneg f hr0 hr1)
    fun n ↦ ?_
  rw [norm_mul, norm_pow]
  calc ‖coeff n f.1‖ * ‖z‖ ^ n
      ≤ ‖coeff n f.1‖ * r ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr n) (norm_nonneg _)
    _ ≤ discNorm f r := coeff_norm_mul_pow_le_discNorm f hr0 hr1 n

end CompleteEval

end OpenUnitDisc

/-! ## Section 2B: Sprung's Uncompleted Step Matrices `A`, `A⁻¹`, `Ỹ`, and `Φ_{i+1}(1 + X)` -/

section SprungMatrices

variable (K : Type*) [Field K]

/-- Cyclotomic series `Φ_{i+1}(1 + X) = ∑_{h=0}^{p-1} (1 + X)^{p^i h} ∈ K⟦X⟧` (`0`-indexed `i ≥ 0`). -/
def sprungPhiSeries (p i : ℕ) : K⟦X⟧ :=
  ∑ h ∈ Finset.range p, (1 + X : K⟦X⟧) ^ (p ^ i * h)

/-- Sprung's specialization matrix `A = A(0) = [[a, p], [-1, 0]]`
([Sprung 2012, Definition 2.1](https://arxiv.org/pdf/0903.3419#page=5)). -/
def sprungConstMatrix (p : ℕ) (a : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  !![(a : K), (p : K); -1, 0]

/-- Explicit inverse `A⁻¹ = p⁻¹ [[0, -p], [1, a]]` when `p ≠ 0`. -/
def sprungConstMatrixInv (p : ℕ) (a : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  (p : K)⁻¹ • !![(0 : K), -(p : K); 1, (a : K)]

/-- Sprung's sign-alignment matrix `Ỹ = [[0, 1], [-1, -a]]`
([Sprung 2012, Notation 3.7](https://arxiv.org/pdf/0903.3419#page=9)). -/
def sprungYtilde (a : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  !![(0 : K), 1; -1, -(a : K)]

lemma matrix_map_ringHom_mul {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (φ : R₁ →+* R₂) (M N : Matrix (Fin 2) (Fin 2) R₁) :
    (M * N).map φ = M.map φ * N.map φ := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.mul_apply, Fin.sum_univ_two]

variable [CharZero K]

lemma sprungConstMatrix_mul_inv {p : ℕ} (hp : p ≠ 0) (a : ℤ) :
    sprungConstMatrix K p a * sprungConstMatrixInv K p a = 1 := by
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sprungConstMatrix, sprungConstMatrixInv, hpK]

end SprungMatrices
/-! ## Section 3: Ultrametric Completeness, Convergence Lemma 4.4, and Root Stabilization -/

section SprungRigidLogarithm

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma norm_natCast_le_one_ultra (m : ℕ) : ‖(m : K)‖ ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max (m : K) 1).trans (by simpa using ih)

lemma norm_intCast_le_one_ultra (z : ℤ) : ‖(z : K)‖ ≤ 1 := by
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · simpa using norm_natCast_le_one_ultra (K := K) m
  · simpa using norm_natCast_le_one_ultra (K := K) m

lemma norm_natCast_le_inv_of_dvd {p m : ℕ} (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hdvd : p ∣ m) : ‖(m : K)‖ ≤ (p : ℝ)⁻¹ := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Nat.cast_mul, norm_mul, hp_norm]
  have hp0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  calc (p : ℝ)⁻¹ * ‖(q : K)‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (norm_natCast_le_one_ultra q) hp0
    _ = (p : ℝ)⁻¹ := mul_one _

/-! ### Ultrametric Completeness of `OpenUnitDiscSeries K` -/

section DiscLimit

variable [CompleteSpace K]

lemma summable_coeff_diff_of_summable_discNorm {F : ℕ → OpenUnitDiscSeries K}
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    (d : ℕ) :
    Summable fun n : ℕ ↦ coeff d (F (n + 1)).1 - coeff d (F n).1 := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ d := pow_pos hr0 d
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hsum (1 / 2) hr0 hr1).mul_left (((1 / 2 : ℝ) ^ d)⁻¹))
  rw [← map_sub, inv_mul_eq_div, le_div_iff₀ hpow]
  exact coeff_norm_mul_pow_le_discNorm (F (n + 1) - F n) hr0 hr1 d

omit [CompleteSpace K] in
lemma discNorm_telescoping_le (F : ℕ → OpenUnitDiscSeries K)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N m : ℕ) :
    discNorm (F (N + m) - F N) r ≤
      ∑ k ∈ Finset.range m, discNorm (F (N + k + 1) - F (N + k)) r := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hsplit : F (N + (m + 1)) - F N =
          (F (N + m) - F N) + (F (N + m + 1) - F (N + m)) := by
        rw [Nat.add_assoc]; abel
      rw [hsplit, Finset.sum_range_succ]
      calc discNorm ((F (N + m) - F N) + (F (N + m + 1) - F (N + m))) r
          ≤ max (discNorm (F (N + m) - F N) r) (discNorm (F (N + m + 1) - F (N + m)) r) :=
            discNorm_add_le _ _ hr0 hr1
        _ ≤ (∑ k ∈ Finset.range m, discNorm (F (N + k + 1) - F (N + k)) r) +
              discNorm (F (N + m + 1) - F (N + m)) r := by
            have h1 : 0 ≤ discNorm (F (N + m + 1) - F (N + m)) r :=
              discNorm_nonneg _ hr0 hr1
            have h2 : 0 ≤ ∑ k ∈ Finset.range m, discNorm (F (N + k + 1) - F (N + k)) r :=
              Finset.sum_nonneg fun k _ ↦ discNorm_nonneg _ hr0 hr1
            exact max_le (ih.trans (le_add_of_nonneg_right h1)) (le_add_of_nonneg_left h2)

/-- Limit in `OpenUnitDiscSeries K` of any sequence `F : ℕ → OpenUnitDiscSeries K` with summable
`discNorm` increments at every radius `r ∈ (0, 1)`. -/
def discLimitOfSummableDiff (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r) :
    OpenUnitDiscSeries K :=
  ⟨PowerSeries.mk fun d : ℕ ↦
      coeff d (F 0).1 + ∑' n : ℕ, (coeff d (F (n + 1)).1 - coeff d (F n).1),
    isOpenUnitDiscConvergent_of_bdd_at_all_radii K fun s hs0 hs1 ↦ by
      refine ⟨discNorm (F 0) s + ∑' n : ℕ, discNorm (F (n + 1) - F n) s, fun d ↦ ?_⟩
      rw [coeff_mk]
      have htend : Tendsto (fun m : ℕ ↦ coeff d (F m).1) atTop
          (nhds (coeff d (F 0).1 + ∑' n : ℕ, (coeff d (F (n + 1)).1 - coeff d (F n).1))) := by
        have hhas := (summable_coeff_diff_of_summable_discNorm hsum d).hasSum.tendsto_sum_nat
        have htel : ∀ m : ℕ,
            coeff d (F 0).1 + (∑ n ∈ Finset.range m, (coeff d (F (n + 1)).1 - coeff d (F n).1)) =
              coeff d (F m).1 := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; abel
        simpa only [htel] using (tendsto_const_nhds (x := coeff d (F 0).1)).add hhas
      have hnorm_tend : Tendsto (fun m : ℕ ↦ ‖coeff d (F m).1‖ * s ^ d) atTop
          (nhds (‖coeff d (F 0).1 + ∑' n : ℕ, (coeff d (F (n + 1)).1 - coeff d (F n).1)‖ * s ^ d)) :=
        htend.norm.mul_const (s ^ d)
      refine le_of_tendsto' hnorm_tend fun m ↦ ?_
      have hsplit : coeff d (F m).1 = coeff d (F 0).1 + coeff d (F (0 + m) - F 0).1 := by
        simp [map_sub]
      rw [hsplit]
      calc ‖coeff d (F 0).1 + coeff d (F (0 + m) - F 0).1‖ * s ^ d
          ≤ (‖coeff d (F 0).1‖ + ‖coeff d (F (0 + m) - F 0).1‖) * s ^ d :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hs0.le d)
        _ = ‖coeff d (F 0).1‖ * s ^ d + ‖coeff d (F (0 + m) - F 0).1‖ * s ^ d := add_mul _ _ _
        _ ≤ discNorm (F 0) s + discNorm (F (0 + m) - F 0) s :=
            add_le_add (coeff_norm_mul_pow_le_discNorm (F 0) hs0 hs1 d)
              (coeff_norm_mul_pow_le_discNorm _ hs0 hs1 d)
        _ ≤ discNorm (F 0) s + ∑ k ∈ Finset.range m, discNorm (F (k + 1) - F k) s := by
            gcongr
            simpa using discNorm_telescoping_le F hs0 hs1 0 m
        _ ≤ discNorm (F 0) s + ∑' n : ℕ, discNorm (F (n + 1) - F n) s := by
            gcongr
            exact (hsum s hs0 hs1).sum_le_tsum (Finset.range m) fun k _ ↦
              discNorm_nonneg _ hs0 hs1⟩

lemma tendsto_coeff_discLimit (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    (d : ℕ) :
    Tendsto (fun m : ℕ ↦ coeff d (F m).1) atTop
      (nhds (coeff d (discLimitOfSummableDiff F hsum).1)) := by
  unfold discLimitOfSummableDiff
  rw [coeff_mk]
  have hhas := (summable_coeff_diff_of_summable_discNorm hsum d).hasSum.tendsto_sum_nat
  have htel : ∀ m : ℕ,
      coeff d (F 0).1 + (∑ n ∈ Finset.range m, (coeff d (F (n + 1)).1 - coeff d (F n).1)) =
        coeff d (F m).1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; abel
  simpa only [htel] using (tendsto_const_nhds (x := coeff d (F 0).1)).add hhas

lemma discNorm_discLimit_sub_le_tsum (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    discNorm (discLimitOfSummableDiff F hsum - F N) r ≤
      ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r := by
  have htail_sum : Summable fun k : ℕ ↦ discNorm (F (N + k + 1) - F (N + k)) r := by
    have heq : (fun k : ℕ ↦ discNorm (F (N + k + 1) - F (N + k)) r) =
        fun k : ℕ ↦ discNorm (F (k + N + 1) - F (k + N)) r := by
      ext k; rw [Nat.add_comm N k]
    rw [heq]
    exact (summable_nat_add_iff N).mpr (hsum r hr0 hr1)
  have hB0 : 0 ≤ ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r :=
    tsum_nonneg fun k ↦ discNorm_nonneg _ hr0 hr1
  refine (discNorm_le_iff _ hr0 hr1 hB0).mpr fun d ↦ ?_
  change ‖coeff d ((discLimitOfSummableDiff F hsum).1 - (F N).1)‖ * r ^ d ≤ _
  rw [map_sub]
  have hshift : Tendsto (fun m : ℕ ↦ coeff d (F (N + m)).1) atTop
      (nhds (coeff d (discLimitOfSummableDiff F hsum).1)) := by
    simpa only [Function.comp_def, Nat.add_comm _ N] using
      (tendsto_coeff_discLimit F hsum d).comp (tendsto_add_atTop_nat N)
  have htend : Tendsto (fun m : ℕ ↦ ‖coeff d (F (N + m)).1 - coeff d (F N).1‖ * r ^ d) atTop
      (nhds (‖coeff d (discLimitOfSummableDiff F hsum).1 - coeff d (F N).1‖ * r ^ d)) :=
    (hshift.sub (tendsto_const_nhds (x := coeff d (F N).1))).norm.mul_const (r ^ d)
  refine le_of_tendsto' htend fun m ↦ ?_
  have hsub_m : coeff d (F (N + m)).1 - coeff d (F N).1 = coeff d (F (N + m) - F N).1 := by
    change coeff d (F (N + m)).1 - coeff d (F N).1 = coeff d ((F (N + m)).1 - (F N).1)
    rw [map_sub]
  calc ‖coeff d (F (N + m)).1 - coeff d (F N).1‖ * r ^ d
      = ‖coeff d (F (N + m) - F N).1‖ * r ^ d := by rw [hsub_m]
    _ ≤ discNorm (F (N + m) - F N) r := coeff_norm_mul_pow_le_discNorm _ hr0 hr1 d
    _ ≤ ∑ k ∈ Finset.range m, discNorm (F (N + k + 1) - F (N + k)) r :=
        discNorm_telescoping_le F hr0 hr1 N m
    _ ≤ ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r :=
        htail_sum.sum_le_tsum (Finset.range m) fun k _ ↦ discNorm_nonneg _ hr0 hr1

lemma tendsto_discNorm_discLimit (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ ↦ discNorm (discLimitOfSummableDiff F hsum - F N) r) atTop (nhds 0) := by
  have htail_zero :
      Tendsto (fun N : ℕ ↦ ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r) atTop (nhds 0) := by
    have h1 := tendsto_sum_nat_add (fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    have h2 : ∀ N : ℕ,
        (∑' k : ℕ, discNorm (F (k + N + 1) - F (k + N)) r) =
          ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r := by
      intro N; congr 1; ext k; rw [Nat.add_comm k N]
    simpa only [h2] using h1
  exact squeeze_zero (fun N ↦ discNorm_nonneg _ hr0 hr1)
    (discNorm_discLimit_sub_le_tsum F hsum hr0 hr1) htail_zero

lemma tendsto_evalDisc_discLimit (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    {z : K} (hz : ‖z‖ < 1) :
    Tendsto (fun N : ℕ ↦ evalDiscHom hz (F N)) atTop
      (nhds (evalDiscHom hz (discLimitOfSummableDiff F hsum))) := by
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = (‖z‖ + 1) / 2 := ⟨(‖z‖ + 1) / 2, rfl⟩
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hzr : ‖z‖ ≤ r := by linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_discNorm_discLimit F hsum hr0 hr1)
  rw [← norm_neg, neg_sub, ← map_sub]
  exact norm_evalDiscHom_le _ hz hr0 hr1 hzr

end DiscLimit

/-! ### Sprung's Rigid-Analytic Logarithm Matrix `Log_{α,β}(1 + X)` and Convergence Lemma 4.4 -/

/-- `(1 + X)^{p^k} - 1 ∈ OpenUnitDiscSeries K`. -/
def discOmega (p k : ℕ) : OpenUnitDiscSeries K :=
  (1 + discX K) ^ (p ^ k) - 1

/-- Cyclotomic step polynomial `Φ_{i+1}(1 + X) = ∑_{h < p} (1 + X)^{p^i h} ∈ OpenUnitDiscSeries K`. -/
def sprungPhiDisc (p i : ℕ) : OpenUnitDiscSeries K :=
  ∑ h ∈ Finset.range p, (1 + discX K) ^ (p ^ i * h)

/-- Step matrix `A_{i+1}(X) ∈ M₂(OpenUnitDiscSeries K)`. -/
def sprungStepDisc (p : ℕ) (a : ℤ) (i : ℕ) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  !![discC (a : K), sprungPhiDisc p i; -1, 0]

/-- Finite zero-finding matrix `H_n(X) = Ỹ A_1(X) ⋯ A_n(X) ∈ M₂(OpenUnitDiscSeries K)`. -/
def sprungHnDisc (p : ℕ) (a : ℤ) : ℕ → Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K)
  | 0 => (sprungYtilde K a).map discC
  | n + 1 => sprungHnDisc p a n * sprungStepDisc p a n

/-- Normalized finite approximation `H_n(X) A^{-n} ∈ M₂(OpenUnitDiscSeries K)`. -/
def sprungH0Approx (K : Type*) [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (a : ℤ) (n : ℕ) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  sprungHnDisc p a n * ((sprungConstMatrixInv K p a) ^ n).map discC

@[simp]
lemma coe_sprungPhiDisc (p i : ℕ) :
    ((sprungPhiDisc (K := K) p i : OpenUnitDiscSeries K) : K⟦X⟧) = sprungPhiSeries K p i := by
  unfold sprungPhiDisc sprungPhiSeries
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp

lemma discNorm_one_add_X {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (1 + discX K) r ≤ 1 := by
  calc discNorm (1 + discX K) r
      ≤ max (discNorm (1 : OpenUnitDiscSeries K) r) (discNorm (discX K) r) :=
        discNorm_add_le _ _ hr0 hr1
    _ = max 1 r := by rw [discNorm_one hr0 hr1, discNorm_X hr0 hr1]
    _ = 1 := max_eq_left hr1.le

lemma discNorm_sprungPhiDisc_le_one (p i : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (sprungPhiDisc (K := K) p i) r ≤ 1 := by
  unfold sprungPhiDisc
  refine discNorm_sum_le _ _ hr0 hr1 zero_le_one fun h _ ↦ ?_
  have hpow : ∀ m : ℕ, discNorm ((1 + discX K) ^ m) r ≤ 1 := by
    intro m
    induction m with
    | zero => rw [pow_zero, discNorm_one hr0 hr1]
    | succ m ih =>
        rw [pow_succ, discNorm_mul _ _ hr0 hr1]
        calc discNorm ((1 + discX K) ^ m) r * discNorm (1 + discX K) r
            ≤ 1 * 1 := mul_le_mul ih (discNorm_one_add_X hr0 hr1)
                (discNorm_nonneg _ hr0 hr1) zero_le_one
          _ = 1 := one_mul 1
  exact hpow _

lemma discNorm_sprungStepDisc_le_one (p : ℕ) (a : ℤ) (i : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (i₁ i₂ : Fin 2) :
    discNorm (sprungStepDisc (K := K) p a i i₁ i₂) r ≤ 1 := by
  fin_cases i₁ <;> fin_cases i₂
  · change discNorm (discC (a : K)) r ≤ 1
    rw [discNorm_C _ hr0 hr1]; exact norm_intCast_le_one_ultra a
  · exact discNorm_sprungPhiDisc_le_one p i hr0 hr1
  · change discNorm (-1 : OpenUnitDiscSeries K) r ≤ 1
    rw [discNorm_neg, discNorm_one hr0 hr1]
  · change discNorm (0 : OpenUnitDiscSeries K) r ≤ 1
    rw [discNorm_zero]; exact zero_le_one

lemma discNorm_sprungHnDisc_le_one (p : ℕ) (a : ℤ) (n : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (i₁ i₂ : Fin 2) :
    discNorm (sprungHnDisc (K := K) p a n i₁ i₂) r ≤ 1 := by
  induction n generalizing i₁ i₂ with
  | zero =>
      fin_cases i₁ <;> fin_cases i₂ <;>
        simp [sprungHnDisc, sprungYtilde, discNorm_C _ hr0 hr1, norm_intCast_le_one_ultra]
  | succ n ih =>
      change discNorm (∑ k : Fin 2, sprungHnDisc p a n i₁ k * sprungStepDisc p a n k i₂) r ≤ 1
      refine discNorm_sum_le _ _ hr0 hr1 zero_le_one fun k _ ↦ ?_
      rw [discNorm_mul _ _ hr0 hr1]
      calc discNorm (sprungHnDisc p a n i₁ k) r * discNorm (sprungStepDisc p a n k i₂) r
          ≤ 1 * 1 := mul_le_mul (ih i₁ k) (discNorm_sprungStepDisc_le_one p a n hr0 hr1 k i₂)
              (discNorm_nonneg _ hr0 hr1) zero_le_one
        _ = 1 := one_mul 1

lemma norm_sprungConstMatrixInv_pow_le {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a) :
    ∀ (n : ℕ) (i j : Fin 2),
      ‖((sprungConstMatrixInv K p a ^ n) i j)‖ ≤ (p : ℝ) ^ ((n + 1) / 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have hpK_ne : (p : K) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hp_norm; exact (inv_pos.mpr hp_pos).ne hp_norm
  have hnorm_pinv : ‖(p : K)⁻¹‖ = (p : ℝ) := by rw [norm_inv, hp_norm, inv_inv]
  rcases ha with ⟨b, rfl⟩
  have h1 : ∀ i j : Fin 2, ‖sprungConstMatrixInv K p ((p : ℤ) * b) i j‖ ≤ (p : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, sprungConstMatrixInv, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
    · simp [hp_pos.le]
    · rw [mul_neg, inv_mul_cancel₀ hpK_ne, norm_neg, norm_one]; exact hp_ge1
    · rw [mul_one, hnorm_pinv]
    · push_cast; rw [inv_mul_cancel_left₀ hpK_ne]; exact (norm_intCast_le_one_ultra b).trans hp_ge1
  have h2 : ∀ i j : Fin 2, ‖((sprungConstMatrixInv K p ((p : ℤ) * b) ^ 2) i j)‖ ≤ (p : ℝ) := by
    intro i j
    rw [sq]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, sprungConstMatrixInv, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    · have : (p : K)⁻¹ * 0 * ((p : K)⁻¹ * 0) + (p : K)⁻¹ * -(p : K) * ((p : K)⁻¹ * 1) =
          -(p : K)⁻¹ := by field_simp [hpK_ne]; ring
      rw [this, norm_neg, hnorm_pinv]
    · have : (p : K)⁻¹ * 0 * ((p : K)⁻¹ * -(p : K)) +
          (p : K)⁻¹ * -(p : K) * ((p : K)⁻¹ * (((p : ℤ) * b : ℤ) : K)) = -(b : K) := by
        push_cast; field_simp [hpK_ne]; ring
      rw [this, norm_neg]; exact (norm_intCast_le_one_ultra b).trans hp_ge1
    · have : (p : K)⁻¹ * 1 * ((p : K)⁻¹ * 0) +
          (p : K)⁻¹ * (((p : ℤ) * b : ℤ) : K) * ((p : K)⁻¹ * 1) = (p : K)⁻¹ * (b : K) := by
        push_cast; field_simp [hpK_ne]; ring
      rw [this, norm_mul, hnorm_pinv]
      exact mul_le_of_le_one_right hp_pos.le (norm_intCast_le_one_ultra b)
    · have : (p : K)⁻¹ * 1 * ((p : K)⁻¹ * -(p : K)) +
          (p : K)⁻¹ * (((p : ℤ) * b : ℤ) : K) * ((p : K)⁻¹ * (((p : ℤ) * b : ℤ) : K)) =
            (p : K)⁻¹ * (((p : ℤ) * b ^ 2 - 1 : ℤ) : K) := by
        push_cast; field_simp [hpK_ne]; ring
      rw [this, norm_mul, hnorm_pinv]
      exact mul_le_of_le_one_right hp_pos.le (norm_intCast_le_one_ultra _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | _ | m
      · intro i j
        fin_cases i <;> fin_cases j <;> simp
      · intro i j
        simpa using h1 i j
      · intro i j
        have hpow_split : sprungConstMatrixInv K p ((p : ℤ) * b) ^ (m + 2) =
            (sprungConstMatrixInv K p ((p : ℤ) * b) ^ m) *
              (sprungConstMatrixInv K p ((p : ℤ) * b) ^ 2) := pow_add _ m 2
        rw [hpow_split, Matrix.mul_apply]
        have hdiv : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        have hp_pow0 : (0 : ℝ) ≤ (p : ℝ) ^ ((m + 1) / 2) * (p : ℝ) :=
          mul_nonneg (pow_nonneg hp_pos.le _) hp_pos.le
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp_pow0 fun k _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (ih m (by omega) i k) (h2 k j) (norm_nonneg _)
          (pow_nonneg hp_pos.le ((m + 1) / 2))

lemma discNorm_pow_eq (f : OpenUnitDiscSeries K) (m : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (f ^ m) r = (discNorm f r) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, discNorm_one hr0 hr1]
  | succ m ih => rw [pow_succ, pow_succ, discNorm_mul _ _ hr0 hr1, ih]

lemma discOmega_succ {p : ℕ} (k : ℕ) :
    discOmega (K := K) p (k + 1) = (1 + discOmega p k) ^ p - 1 := by
  unfold discOmega
  rw [add_sub_cancel, pow_succ, pow_mul]

lemma discNorm_discOmega_zero (p : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discOmega (K := K) p 0) r = r := by
  unfold discOmega
  rw [pow_zero, pow_one, add_sub_cancel_left, discNorm_X hr0 hr1]

lemma discNorm_discOmega_le_r (p k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discOmega (K := K) p k) r ≤ r := by
  induction k with
  | zero => rw [discNorm_discOmega_zero p hr0 hr1]
  | succ k ih =>
      rw [discOmega_succ]
      rcases eq_or_ne p 0 with rfl | hp0
      · simp [hr0.le]
      · have hexp : (1 + discOmega (K := K) p k) ^ p - 1 =
            ∑ j ∈ (Finset.range (p + 1)).erase 0,
              discC (p.choose j : K) * (discOmega p k) ^ j := by
          rw [add_comm (1 : OpenUnitDiscSeries K), add_pow]
          simp only [one_pow, mul_one]
          have h0_mem : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
          rw [← Finset.add_sum_erase _ _ h0_mem]
          simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
            add_sub_cancel_left]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm]; rfl
        rw [hexp]
        refine discNorm_sum_le _ _ hr0 hr1 hr0.le fun j hj ↦ ?_
        rcases Finset.mem_erase.mp hj with ⟨hj0, _⟩
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        rw [discNorm_mul _ _ hr0 hr1, discNorm_C _ hr0 hr1,
          discNorm_pow_eq (discOmega (K := K) p k) j hr0 hr1]
        have hpow_le : (discNorm (discOmega (K := K) p k) r) ^ j ≤ r ^ j :=
          pow_le_pow_left₀ (discNorm_nonneg _ hr0 hr1) ih j
        calc ‖(p.choose j : K)‖ * (discNorm (discOmega p k) r) ^ j
            ≤ 1 * r ^ j := mul_le_mul (norm_natCast_le_one_ultra _) hpow_le
                (pow_nonneg (discNorm_nonneg _ hr0 hr1) j) zero_le_one
          _ = r ^ j := one_mul _
          _ ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1.le hj1
          _ = r := pow_one r

lemma discNorm_discOmega_succ_le {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discOmega (K := K) p (k + 1)) r ≤
      max ((p : ℝ)⁻¹ * discNorm (discOmega (K := K) p k) r)
        ((discNorm (discOmega (K := K) p k) r) ^ p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hu_le_r : discNorm (discOmega (K := K) p k) r ≤ r := discNorm_discOmega_le_r p k hr0 hr1
  have hu0 : 0 ≤ discNorm (discOmega (K := K) p k) r :=
    discNorm_nonneg (discOmega (K := K) p k) hr0 hr1
  have hexp : discOmega (K := K) p (k + 1) =
      (discOmega p k) ^ p +
        ∑ j ∈ (Finset.range p).erase 0, discC (p.choose j : K) * (discOmega p k) ^ j := by
    rw [discOmega_succ, add_comm (1 : OpenUnitDiscSeries K), add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
    have h0_mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    rw [← Finset.add_sum_erase _ _ h0_mem]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hcomm : (∑ j ∈ (Finset.range p).erase 0, (discOmega (K := K) p k) ^ j * (p.choose j : OpenUnitDiscSeries K)) =
        ∑ j ∈ (Finset.range p).erase 0, discC (p.choose j : K) * (discOmega p k) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm]; simp [discC]
    rw [hcomm]
    abel
  rw [hexp]
  refine (discNorm_add_le ((discOmega (K := K) p k) ^ p)
    (∑ j ∈ (Finset.range p).erase 0, discC (p.choose j : K) * (discOmega p k) ^ j) hr0 hr1).trans ?_
  rw [discNorm_pow_eq (discOmega (K := K) p k) p hr0 hr1, max_comm]
  refine max_le_max ?_ (le_refl _)
  refine discNorm_sum_le _ _ hr0 hr1 (mul_nonneg hp_inv_pos.le hu0) fun j hj ↦ ?_
  rcases Finset.mem_erase.mp hj with ⟨hj0, hjp⟩
  rw [Finset.mem_range] at hjp
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  have hdvd : p ∣ p.choose j := hp.dvd_choose_self hj0 hjp
  rw [discNorm_mul _ _ hr0 hr1, discNorm_C _ hr0 hr1,
    discNorm_pow_eq (discOmega (K := K) p k) j hr0 hr1]
  exact mul_le_mul (norm_natCast_le_inv_of_dvd hp_norm hdvd)
    (by simpa using pow_le_pow_of_le_one hu0 (hu_le_r.trans hr1.le) hj1)
    (pow_nonneg hu0 j) hp_inv_pos.le

lemma discNorm_discOmega_geometric_le {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discOmega (K := K) p k) r ≤ (max (p : ℝ)⁻¹ (r ^ (p - 1))) ^ k * r := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 ≤ max (p : ℝ)⁻¹ (r ^ (p - 1)) := le_max_of_le_left (inv_nonneg.mpr hp_pos.le)
  induction k with
  | zero => simp [discNorm_discOmega_zero p hr0 hr1]
  | succ k ih =>
      have hu0 : 0 ≤ discNorm (discOmega (K := K) p k) r :=
        discNorm_nonneg (discOmega (K := K) p k) hr0 hr1
      have hu_r : discNorm (discOmega (K := K) p k) r ≤ r := discNorm_discOmega_le_r p k hr0 hr1
      have hstep := discNorm_discOmega_succ_le (K := K) hp hp_norm k hr0 hr1
      have hp_split : (discNorm (discOmega (K := K) p k) r) ^ p =
          (discNorm (discOmega (K := K) p k) r) ^ (p - 1) *
            discNorm (discOmega (K := K) p k) r := by
        rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      have hmax_le : max ((p : ℝ)⁻¹ * discNorm (discOmega (K := K) p k) r)
          ((discNorm (discOmega (K := K) p k) r) ^ p) ≤
            max (p : ℝ)⁻¹ (r ^ (p - 1)) * discNorm (discOmega (K := K) p k) r := by
        rw [hp_split]
        refine max_le ?_ ?_
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hu0
        · exact mul_le_mul_of_nonneg_right
            ((pow_le_pow_left₀ hu0 hu_r (p - 1)).trans (le_max_right _ _)) hu0
      calc discNorm (discOmega (K := K) p (k + 1)) r
          ≤ max (p : ℝ)⁻¹ (r ^ (p - 1)) * discNorm (discOmega p k) r := hstep.trans hmax_le
        _ ≤ max (p : ℝ)⁻¹ (r ^ (p - 1)) * ((max (p : ℝ)⁻¹ (r ^ (p - 1))) ^ k * r) :=
            mul_le_mul_of_nonneg_left ih hq0
        _ = (max (p : ℝ)⁻¹ (r ^ (p - 1))) ^ (k + 1) * r := by rw [pow_succ']; ring

lemma discNorm_discOmega_phase2_le {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hN : discNorm (discOmega (K := K) p N) r ≤ ((p : ℝ)⁻¹) ^ 2) (t : ℕ) :
    discNorm (discOmega (K := K) p (N + t)) r ≤ ((p : ℝ)⁻¹) ^ (t + 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_inv0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hp_inv1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.pos)
  induction t with
  | zero => simpa using hN
  | succ t ih =>
      rw [← Nat.add_assoc]
      refine (discNorm_discOmega_succ_le hp hp_norm (N + t) hr0 hr1).trans (max_le ?_ ?_)
      · calc (p : ℝ)⁻¹ * discNorm (discOmega p (N + t)) r
            ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ (t + 2) := mul_le_mul_of_nonneg_left ih hp_inv0
          _ = ((p : ℝ)⁻¹) ^ (t + 1 + 2) := by rw [pow_succ']; ring
      · have hu0 : 0 ≤ discNorm (discOmega (K := K) p (N + t)) r := discNorm_nonneg _ hr0 hr1
        calc (discNorm (discOmega p (N + t)) r) ^ p
            ≤ (((p : ℝ)⁻¹) ^ (t + 2)) ^ p := pow_le_pow_left₀ hu0 ih p
          _ = ((p : ℝ)⁻¹) ^ ((t + 2) * p) := (pow_mul _ _ _).symm
          _ ≤ ((p : ℝ)⁻¹) ^ (t + 1 + 2) := by
              have hexp : t + 1 + 2 ≤ (t + 2) * p := by
                have hp2 := hp.two_le
                nlinarith
              exact pow_le_pow_of_le_one hp_inv0 hp_inv1 hexp

lemma discNorm_sprungPhiDisc_sub_p_le (p k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (sprungPhiDisc (K := K) p k - discC (p : K)) r ≤
      discNorm (discOmega (K := K) p k) r := by
  have hu0 : 0 ≤ discNorm (discOmega (K := K) p k) r := discNorm_nonneg _ hr0 hr1
  have hu1 : discNorm (discOmega (K := K) p k) r ≤ 1 :=
    (discNorm_discOmega_le_r p k hr0 hr1).trans hr1.le
  have hdiff : sprungPhiDisc (K := K) p k - discC (p : K) =
      ∑ h ∈ Finset.range p, ((1 + discOmega p k) ^ h - 1) := by
    unfold sprungPhiDisc discOmega
    have hpC : (discC (p : K) : OpenUnitDiscSeries K) = ∑ _h ∈ Finset.range p, 1 := by
      simp [discC]
    rw [hpC, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [add_sub_cancel, pow_mul]
  rw [hdiff]
  have hterm_le : ∀ h : ℕ,
      discNorm ((1 + discOmega (K := K) p k) ^ h - 1) r ≤
        discNorm (discOmega (K := K) p k) r := by
    intro h
    induction h with
    | zero => rw [pow_zero, sub_self, discNorm_zero]; exact hu0
    | succ h ih =>
        have hstep : (1 + discOmega (K := K) p k) ^ (h + 1) - 1 =
            ((1 + discOmega (K := K) p k) ^ h - 1) * (1 + discOmega (K := K) p k) +
              discOmega (K := K) p k := by
          rw [pow_succ]; ring
        rw [hstep]
        have h1u : discNorm (1 + discOmega (K := K) p k) r ≤ 1 := by
          refine (discNorm_add_le (1 : OpenUnitDiscSeries K)
            (discOmega (K := K) p k) hr0 hr1).trans ?_
          rw [discNorm_one hr0 hr1]
          exact max_le le_rfl hu1
        refine (discNorm_add_le
          (((1 + discOmega (K := K) p k) ^ h - 1) * (1 + discOmega (K := K) p k))
          (discOmega (K := K) p k) hr0 hr1).trans (max_le ?_ le_rfl)
        rw [discNorm_mul _ _ hr0 hr1]
        exact mul_le_of_le_one_right hu0 h1u |>.trans'
          (mul_le_mul_of_nonneg_right ih (discNorm_nonneg (1 + discOmega (K := K) p k) hr0 hr1))
  exact discNorm_sum_le _ _ hr0 hr1 hu0 fun h _ ↦ hterm_le h

lemma matrix_map_discC_mul (A B : Matrix (Fin 2) (Fin 2) K) :
    (A * B).map (discC (K := K)) = A.map discC * B.map discC := by
  ext r s
  simp [Matrix.mul_apply, Fin.sum_univ_two, discC]

lemma discNorm_sprungH0Approx_diff_le [CharZero K] {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a) (n : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (i j : Fin 2) :
    discNorm ((sprungH0Approx K p a (n + 1) - sprungH0Approx K p a n) i j) r ≤
      discNorm (discOmega (K := K) p n) r * (p : ℝ) ^ ((n + 2) / 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hstep_eq :
      sprungH0Approx K p a (n + 1) - sprungH0Approx K p a n =
        sprungHnDisc p a n *
          (sprungStepDisc p a n - (sprungConstMatrix K p a).map discC) *
          ((sprungConstMatrixInv K p a) ^ (n + 1)).map discC := by
    change sprungHnDisc p a n * sprungStepDisc p a n *
        ((sprungConstMatrixInv K p a) ^ (n + 1)).map discC -
          sprungHnDisc p a n * ((sprungConstMatrixInv K p a) ^ n).map discC = _
    have hA_inv : (sprungConstMatrix K p a).map (discC (K := K)) *
        ((sprungConstMatrixInv K p a) ^ (n + 1)).map (discC (K := K)) =
          ((sprungConstMatrixInv K p a) ^ n).map (discC (K := K)) := by
      rw [pow_succ', matrix_map_discC_mul, ← Matrix.mul_assoc, ← matrix_map_discC_mul,
        sprungConstMatrix_mul_inv K hp.ne_zero a]
      have h1 : (1 : Matrix (Fin 2) (Fin 2) K).map (discC (K := K)) = 1 := by
        ext i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> simp [discC]
      rw [h1, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc (sprungHnDisc p a n) ((sprungConstMatrix K p a).map discC), hA_inv]
  have hentry :
      (sprungH0Approx K p a (n + 1) - sprungH0Approx K p a n) i j =
        sprungHnDisc p a n i 0 * (sprungPhiDisc p n - discC (p : K)) *
          discC (((sprungConstMatrixInv K p a) ^ (n + 1)) 1 j) := by
    rw [hstep_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, sprungStepDisc, sprungConstMatrix, discC]
  rw [Matrix.sub_apply] at hentry
  change discNorm (sprungH0Approx K p a (n + 1) i j - sprungH0Approx K p a n i j) r ≤ _
  rw [hentry, discNorm_mul _ _ hr0 hr1, discNorm_mul _ _ hr0 hr1, discNorm_C _ hr0 hr1]
  have hH : discNorm (sprungHnDisc (K := K) p a n i 0) r ≤ 1 :=
    discNorm_sprungHnDisc_le_one p a n hr0 hr1 i 0
  have hPhi : discNorm (sprungPhiDisc (K := K) p n - discC (p : K)) r ≤
      discNorm (discOmega (K := K) p n) r :=
    discNorm_sprungPhiDisc_sub_p_le p n hr0 hr1
  have hA : ‖((sprungConstMatrixInv K p a ^ (n + 1)) 1 j)‖ ≤ (p : ℝ) ^ ((n + 2) / 2) :=
    norm_sprungConstMatrixInv_pow_le hp hp_norm ha (n + 1) 1 j
  calc discNorm (sprungHnDisc p a n i 0) r *
        discNorm (sprungPhiDisc p n - discC (p : K)) r *
        ‖((sprungConstMatrixInv K p a ^ (n + 1)) 1 j)‖
      ≤ (1 * discNorm (discOmega p n) r) * (p : ℝ) ^ ((n + 2) / 2) := by
        refine mul_le_mul (mul_le_mul hH hPhi (discNorm_nonneg _ hr0 hr1) zero_le_one) hA
          (norm_nonneg _) (mul_nonneg zero_le_one (discNorm_nonneg _ hr0 hr1))
    _ = discNorm (discOmega p n) r * (p : ℝ) ^ ((n + 2) / 2) := by rw [one_mul]

/-- **Sprung Convergence Lemma 4.4** ([Sprung 2012, Lemma 4.4](https://arxiv.org/pdf/0903.3419#page=10)):
when `p` is prime, `‖(p : K)‖ = p⁻¹`, and `p ∣ a`, the sequence `H_n(X) A^{-n}` has summable
`discNorm` increments on every closed subdisc `|z| ≤ r < 1`. -/
theorem summable_sprungH0Approx_diff [CharZero K] {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a) (i j : Fin 2)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦
      discNorm (sprungH0Approx K p a (n + 1) i j - sprungH0Approx K p a n i j) r := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  let q := max (p : ℝ)⁻¹ (r ^ (p - 1))
  have hq0 : 0 ≤ q := le_max_of_le_left hp_inv_pos.le
  have hq1 : q < 1 := max_lt hp_inv_lt (pow_lt_one₀ hr0.le hr1 (by have := hp.two_le; omega))
  have hlim0 : Tendsto (fun k : ℕ ↦ q ^ k * r) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const r
  have hev := hlim0.eventually (gt_mem_nhds (pow_pos hp_inv_pos 2))
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN_lt⟩
  have hN : discNorm (discOmega (K := K) p N) r ≤ ((p : ℝ)⁻¹) ^ 2 :=
    (discNorm_discOmega_geometric_le hp hp_norm N hr0 hr1).trans (hN_lt N le_rfl).le
  rw [← summable_nat_add_iff N]
  let C : ℝ := (p : ℝ) ^ ((N + 3) / 2)
  have hgeom_even : Summable fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m :=
    summable_geometric_of_lt_one hp_inv_pos.le hp_inv_lt
  have hhalf_sum : Summable fun t : ℕ ↦ C * ((p : ℝ)⁻¹) ^ (t / 2) := by
    have hpair : Summable fun m : ℕ ↦ C * ((p : ℝ)⁻¹) ^ m + C * ((p : ℝ)⁻¹) ^ m :=
      (hgeom_even.mul_left C).add (hgeom_even.mul_left C)
    refine summable_of_sum_le (f := fun t : ℕ ↦ C * ((p : ℝ)⁻¹) ^ (t / 2))
      (c := ∑' m : ℕ, (C * ((p : ℝ)⁻¹) ^ m + C * ((p : ℝ)⁻¹) ^ m))
      (fun _ ↦ by positivity) fun s ↦ ?_
    classical
    let B := (s.sup id) / 2 + 1
    have hsub : s ⊆ (Finset.range B).biUnion fun m ↦ {2 * m, 2 * m + 1} := by
      intro t ht
      rw [Finset.mem_biUnion]
      refine ⟨t / 2, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : t ≤ s.sup id := Finset.le_sup (f := id) ht
        omega
      · simp; omega
    calc ∑ t ∈ s, C * ((p : ℝ)⁻¹) ^ (t / 2)
        ≤ ∑ t ∈ (Finset.range B).biUnion (fun m ↦ {2 * m, 2 * m + 1}),
            C * ((p : ℝ)⁻¹) ^ (t / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ m ∈ Finset.range B, (C * ((p : ℝ)⁻¹) ^ m + C * ((p : ℝ)⁻¹) ^ m) := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_pair (by omega)]
            have hdiv1 : (2 * m) / 2 = m := by omega
            have hdiv2 : (2 * m + 1) / 2 = m := by omega
            rw [hdiv1, hdiv2]
          · intro m₁ _ m₂ _ hne
            simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
            rintro x (rfl | rfl) (h | h) <;> omega
      _ ≤ ∑' m : ℕ, (C * ((p : ℝ)⁻¹) ^ m + C * ((p : ℝ)⁻¹) ^ m) :=
          hpair.sum_le_tsum (Finset.range B) fun _ _ ↦ by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ discNorm_nonneg _ hr0 hr1) (fun t ↦ ?_) hhalf_sum
  have h1 := discNorm_sprungH0Approx_diff_le hp hp_norm ha (t + N) hr0 hr1 i j
  rw [Matrix.sub_apply] at h1
  have h2 := discNorm_discOmega_phase2_le hp hp_norm hr0 hr1 hN t
  calc discNorm (sprungH0Approx K p a (t + N + 1) i j - sprungH0Approx K p a (t + N) i j) r
      ≤ discNorm (discOmega p (N + t)) r * (p : ℝ) ^ ((N + t + 2) / 2) := by
        simpa only [Nat.add_comm t N, Nat.add_assoc] using h1
    _ ≤ ((p : ℝ)⁻¹) ^ (t + 2) * (p : ℝ) ^ ((N + t + 2) / 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ C * ((p : ℝ)⁻¹) ^ (t / 2) := by
        dsimp [C]
        have hpos1 : (0 : ℝ) < (p : ℝ) ^ (t + 2) := pow_pos hp_pos (t + 2)
        have hpos2 : (0 : ℝ) < (p : ℝ) ^ (t / 2) := pow_pos hp_pos (t / 2)
        have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
        refine le_of_mul_le_mul_right ?_ (mul_pos hpos1 hpos2)
        rw [inv_pow, inv_pow]
        have hl : ((p : ℝ) ^ (t + 2))⁻¹ * (p : ℝ) ^ ((N + t + 2) / 2) *
            ((p : ℝ) ^ (t + 2) * (p : ℝ) ^ (t / 2)) =
              (p : ℝ) ^ ((N + t + 2) / 2 + t / 2) := by
          field_simp [pow_ne_zero (t + 2) hp_ne]
          rw [← pow_add]
        have hr_eq : (p : ℝ) ^ ((N + 3) / 2) * ((p : ℝ) ^ (t / 2))⁻¹ *
            ((p : ℝ) ^ (t + 2) * (p : ℝ) ^ (t / 2)) =
              (p : ℝ) ^ ((N + 3) / 2 + (t + 2)) := by
          field_simp [pow_ne_zero (t / 2) hp_ne]
          rw [← pow_add]
        rw [hl, hr_eq]
        exact pow_le_pow_right₀ (by exact_mod_cast hp.pos) (by omega)

section CompleteSprungMatrix

variable [CompleteSpace K] [CharZero K]

/-- Exponent offset `c(p)` in Sprung's logarithm normalization (`c(2) = 2`, `c(p) = 1` for `p ≠ 2`,
[Sprung 2012, Notation 6.3 / Definition 6.8](https://arxiv.org/pdf/0903.3419#page=16)). -/
def sprungCExp (p : ℕ) : ℕ :=
  if p = 2 then 2 else 1

/-- Unshifted rigid-analytic limit matrix `H_0(X) = lim_{n → ∞} H_n(X) A^{-n} ∈ M₂(A(K))`. -/
def sprungH0Matrix (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (ha : (p : ℤ) ∣ a) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  fun i j ↦ discLimitOfSummableDiff (fun n ↦ sprungH0Approx K p a n i j)
    (summable_sprungH0Approx_diff hp hp_norm ha i j)

/-- Sprung's literal rigid-analytic `H(X) = lim_{n → ∞} H_n(X) A^{-(n + c(p))} ∈ M₂(A(K))`
([Sprung 2012, Definition 6.8](https://arxiv.org/pdf/0903.3419#page=16)). -/
def sprungHMatrix (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (ha : (p : ℤ) ∣ a) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  sprungH0Matrix K p a hp hp_norm ha *
    ((sprungConstMatrixInv K p a) ^ sprungCExp p).map discC

/-- Sprung's literal `2 × 2` rigid-analytic logarithm matrix
`Log_{α,β}(1 + X) = H(X) [[1, 1], [-α⁻¹, -β⁻¹]] ∈ M₂(A(K))`
([Sprung 2012, Definition 6.8 / Main Theorem 6.12](https://arxiv.org/pdf/0903.3419#page=16)). -/
def sprungLogMatrix (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (ha : (p : ℤ) ∣ a) (α β : K) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  sprungHMatrix K p a hp hp_norm ha * (!![(1 : K), 1; -α⁻¹, -β⁻¹]).map discC

/-- **Finite Stabilization of `H_0(X)` at `p^m`-th Roots of Unity**
([Sprung 2012, Proposition 6.5 / Lemma 6.7](https://arxiv.org/pdf/0903.3419#page=15)):
whenever `ζ^(p^m) = 1` and `‖ζ - 1‖ < 1`, evaluating `H_0(X)` at `z = ζ - 1` stabilizes exactly at
level `m`: `H_0(ζ - 1) = H_m(ζ - 1) A^{-m}`. -/
theorem evalDisc_sprungH0Matrix_of_pow_eq_one {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a)
    {m : ℕ} {ζ : K} (hζ : ζ ^ (p ^ m) = 1) (hz : ‖ζ - 1‖ < 1) :
    (sprungH0Matrix K p a hp hp_norm ha).map (evalDiscHom hz) =
      (sprungHnDisc (K := K) p a m).map (evalDiscHom hz) *
        (sprungConstMatrixInv K p a) ^ m := by
  have hstep_eval : ∀ k : ℕ, m ≤ k →
      (sprungStepDisc (K := K) p a k).map (evalDiscHom hz) = sprungConstMatrix K p a := by
    intro k hmk
    have hζk : ζ ^ (p ^ k) = 1 := by
      have hk : k = m + (k - m) := (Nat.add_sub_of_le hmk).symm
      rw [hk, pow_add, pow_mul, hζ, one_pow]
    have hphi : evalDiscHom hz (sprungPhiDisc (K := K) p k) = (p : K) := by
      unfold sprungPhiDisc
      rw [map_sum]
      have h1x : evalDiscHom hz (1 + discX K) = ζ := by
        rw [map_add, map_one, evalDiscHom_X]; ring
      have hterm : ∀ h ∈ Finset.range p,
          evalDiscHom hz ((1 + discX K) ^ (p ^ k * h)) = (1 : K) := by
        intro h _
        rw [map_pow, h1x, pow_mul, hζk, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [sprungStepDisc, sprungConstMatrix, hphi]
  have hconst_from_m : ∀ k : ℕ, m ≤ k →
      (sprungH0Approx K p a k).map (evalDiscHom hz) =
        (sprungHnDisc (K := K) p a m).map (evalDiscHom hz) *
          (sprungConstMatrixInv K p a) ^ m := by
    have hmap_const : ∀ M : Matrix (Fin 2) (Fin 2) K,
        (M.map (discC (K := K))).map (evalDiscHom hz) = M := by
      intro M; ext r s; simp
    intro k hmk
    induction k, hmk using Nat.le_induction with
    | base =>
        unfold sprungH0Approx
        rw [matrix_map_ringHom_mul (evalDiscHom hz), hmap_const]
    | succ k hmk ih =>
        change ((sprungHnDisc p a k * sprungStepDisc p a k) *
          ((sprungConstMatrixInv K p a) ^ (k + 1)).map discC).map (evalDiscHom hz) = _
        rw [matrix_map_ringHom_mul (evalDiscHom hz), matrix_map_ringHom_mul (evalDiscHom hz),
          hstep_eval k hmk, hmap_const, pow_succ', ← Matrix.mul_assoc, Matrix.mul_assoc _ (sprungConstMatrix K p a),
          sprungConstMatrix_mul_inv K hp.ne_zero a, Matrix.mul_one]
        unfold sprungH0Approx at ih
        rw [matrix_map_ringHom_mul (evalDiscHom hz), hmap_const] at ih
        exact ih
  ext i j
  have htend := tendsto_evalDisc_discLimit
    (fun n ↦ sprungH0Approx K p a n i j)
    (summable_sprungH0Approx_diff hp hp_norm ha i j) hz
  have hev : Tendsto (fun n ↦ evalDiscHom hz (sprungH0Approx K p a n i j)) atTop
      (nhds (((sprungHnDisc (K := K) p a m).map (evalDiscHom hz) *
        (sprungConstMatrixInv K p a) ^ m) i j)) := by
    refine tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨m, fun k hmk ↦ ?_⟩)
    have hk := congrFun (congrFun (hconst_from_m k hmk) i) j
    simpa using hk
  unfold sprungH0Matrix
  exact tendsto_nhds_unique htend hev

end CompleteSprungMatrix

end SprungRigidLogarithm

end TruthMines.SprungChromaticConjectures
end
