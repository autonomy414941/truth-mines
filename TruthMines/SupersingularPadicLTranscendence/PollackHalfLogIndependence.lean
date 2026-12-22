module

public import TruthMines.SupersingularPadicLTranscendence.Defs
public import TruthMines.SprungChromaticConjectures.CuspFormSignedExistence
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Algebraic Independence of Pollack's Half-Logarithms `(s₁, s₂)` over `BoundedMeromorphicField ℂ_[p]`

Proves (`0 sorry`, zero Hahn–Banach, zero Weierstrass preparation) that for every prime `p`,
Pollack's normalized supersingular half-logarithms
`(toMero (pollackPlusHalfLog ℂ_[p] p ...), toMero (pollackMinusHalfLog ℂ_[p] p ...))`
are algebraically independent over `BoundedMeromorphicField ℂ_[p]`, so
`ℬ_p(s₁, s₂)` has exact transcendence degree `2` over `ℬ_p = BoundedMeromorphicField ℂ_[p]` and
exact transcendence degree `1` over `ℬ_p(log_p(1 + X))`.

The proof proceeds in four direct steps:
1. **Gauss's Lemma (`discNorm_mul`) & Exact Mahler Radius Pullback (`discNorm_mahlerSubstDisc_eq`)**:
   proves `discNorm (f * g) r = discNorm f r * discNorm g r` over any ultrametric `NormedField K`
   and `discNorm (mahlerSubstDisc K p f) r = discNorm f (r ^ p)` whenever `p⁻¹ < r ^ p < 1`,
   yielding exact evaluations along `r_m = θ^(p^(-m))` (`θ = (1 + p⁻¹) / 2`) and injectivity of
   `mahlerSubstDisc K p`.
2. **Linear Root Division & Finite Vanishing Multiplicity (`rootOrd`) on `OpenUnitDiscSeries K`**:
   proves `(discX K - discC z) ∣ h ↔ evalDiscHom hz h = 0` for `‖z‖ < 1`, establishes finite
   vanishing order `rootOrd hz h : ℕ` via the two-radii inequality between `‖z‖ / 2` and
   `(‖z‖ + 1) / 2`, and proves `rootOrd hz (mahlerSubstDisc K p h) = rootOrd hw h` for `1 + z ≠ 0`.
3. **Impossibility of Nontrivial Bounded Meromorphic Multiplicative Mahler Solutions**:
   rules out `ψ(R) / R = (p / F₂)^a * (p / F₁)^b` (`(a, b) ≠ (0, 0)`, `R ∈ ℬ_pˣ`) by `discNorm`
   iteration at `r_{2k}` when `a + b ≠ 0` and by alternating primitive `p^n`-th root multiplicities
   plus the Gauss-norm lower bound `|h₀|_{r_{2K+ε}} ≥ θ * p^K * ‖h₀(0)‖` when `a + b = 0, a ≠ 0`.
4. **Minimal-Support Mahler Wronskian Descent (`pollackHalfLogs_algebraicIndependent`)**:
   reduces any nontrivial polynomial relation over `ℬ_p` between `(s₁, s₂)` to a nontrivial
   multiplicative relation for `R ∈ ℬ_pˣ` and derives the exact transcendence degrees `2` over
   `ℬ_p` and `1` over `ℬ_p(log_p(1 + X))`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix PowerSeries BigOperators Topology
open Filter PowerSeries IntermediateField

namespace TruthMines.SupersingularPadicLTranscendence

section GaussLemmaAndMahlerNorm

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma discNorm_mono (f : OpenUnitDiscSeries K) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    discNorm f r₁ ≤ discNorm f r₂ := by
  have hr₂0 : 0 < r₂ := hr₁.trans_le h12
  refine (discNorm_le_iff f hr₁ (h12.trans_lt hr₂) (discNorm_nonneg f hr₂0 hr₂)).mpr fun n ↦ ?_
  calc ‖coeff n (f : K⟦X⟧)‖ * r₁ ^ n
      ≤ ‖coeff n (f : K⟦X⟧)‖ * r₂ ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le h12 n) (norm_nonneg _)
    _ ≤ discNorm f r₂ := coeff_norm_mul_pow_le_discNorm f hr₂0 hr₂ n

lemma discNorm_pos_of_ne_zero {f : OpenUnitDiscSeries K} (hf : f ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < discNorm f r :=
  lt_of_le_of_ne (discNorm_nonneg f hr0 hr1)
    (fun h0 ↦ hf ((discNorm_eq_zero_iff f hr0 hr1).mp h0.symm))

/-- Ultrametric strict domination on `discNorm`: if `discNorm g r < discNorm f r`, then
`discNorm (f + g) r = discNorm f r`. -/
lemma discNorm_add_eq_left_of_lt {f g : OpenUnitDiscSeries K} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hlt : discNorm g r < discNorm f r) :
    discNorm (f + g) r = discNorm f r := by
  refine le_antisymm ?_ ?_
  · exact (discNorm_add_le f g hr0 hr1).trans (max_eq_left hlt.le).le
  · have hsub : discNorm f r ≤ max (discNorm (f + g) r) (discNorm (-g) r) := by
      have heq : f = (f + g) + (-g) := by ring
      conv_lhs => rw [heq]
      exact discNorm_add_le (f + g) (-g) hr0 hr1
    rw [discNorm_neg] at hsub
    rcases max_choice (discNorm (f + g) r) (discNorm g r) with hmax | hmax
    · rw [hmax] at hsub; exact hsub
    · rw [hmax] at hsub; exact absurd hsub hlt.not_ge

/-- Existence of an index attaining `discNorm f r` (even over densely valued fields such as
`ℂ_[p]`), since `‖coeff n f‖ * r^n → 0`. -/
lemma exists_coeff_eq_discNorm {f : OpenUnitDiscSeries K} (hf : f ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ n : ℕ, ‖coeff n (f : K⟦X⟧)‖ * r ^ n = discNorm f r := by
  have hA : 0 < discNorm f r := discNorm_pos_of_ne_zero hf hr0 hr1
  have ht := discSeries_tendsto_zero f hr0 hr1
  have hev : ∀ᶠ n in atTop, ‖coeff n (f : K⟦X⟧)‖ * r ^ n < discNorm f r / 2 :=
    ht.eventually (gt_mem_nhds (half_pos hA))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have hle : discNorm f r ≤ discNorm f r / 2 :=
      (discNorm_le_iff f hr0 hr1 (half_pos hA).le).mpr fun n ↦ (hN n (Nat.zero_le n)).le
    linarith
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image (Finset.range N) (fun n ↦ ‖coeff n (f : K⟦X⟧)‖ * r ^ n)
      ⟨0, Finset.mem_range.mpr hNpos⟩
  refine ⟨m, le_antisymm (coeff_norm_mul_pow_le_discNorm f hr0 hr1 m) ?_⟩
  refine (discNorm_le_iff f hr0 hr1 (by positivity)).mpr fun n ↦ ?_
  by_cases hn : n < N
  · exact hm_max n (Finset.mem_range.mpr hn)
  · have hlt : ‖coeff n (f : K⟦X⟧)‖ * r ^ n < discNorm f r / 2 := hN n (Nat.not_lt.mp hn)
    by_contra hnot
    push Not at hnot
    have hle_all : ∀ k : ℕ, ‖coeff k (f : K⟦X⟧)‖ * r ^ k ≤ discNorm f r / 2 := by
      intro k
      by_cases hk : k < N
      · exact (hm_max k (Finset.mem_range.mpr hk)).trans (hnot.trans hlt).le
      · exact (hN k (Nat.not_lt.mp hk)).le
    have hA_le : discNorm f r ≤ discNorm f r / 2 :=
      (discNorm_le_iff f hr0 hr1 (half_pos hA).le).mpr hle_all
    linarith

/-- Ultrametric norm of a finite sum is strictly bounded if every summand is strictly bounded. -/
lemma norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (F : ι → K) {B : ℝ}
    (hB : 0 < B) (h : ∀ i ∈ s, ‖F i‖ < B) :
    ‖∑ i ∈ s, F i‖ < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
    exact max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Gauss's Lemma for `discNorm` over Arbitrary Ultrametric Normed Fields**:
`discNorm (f * g) r = discNorm f r * discNorm g r` for all `f, g ∈ OpenUnitDiscSeries K` and
`0 < r < 1`. -/
theorem discNorm_mul (f g : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (f * g) r = discNorm f r * discNorm g r := by
  classical
  by_cases hf : f = 0
  · subst hf; simp [discNorm_zero]
  by_cases hg : g = 0
  · subst hg; simp [discNorm_zero]
  refine le_antisymm (discNorm_mul_le f g hr0 hr1) ?_
  have hex_f := exists_coeff_eq_discNorm hf hr0 hr1
  have hex_g := exists_coeff_eq_discNorm hg hr0 hr1
  let i₀ := Nat.find hex_f
  let j₀ := Nat.find hex_g
  have hi₀_eq : ‖coeff i₀ (f : K⟦X⟧)‖ * r ^ i₀ = discNorm f r := Nat.find_spec hex_f
  have hj₀_eq : ‖coeff j₀ (g : K⟦X⟧)‖ * r ^ j₀ = discNorm g r := Nat.find_spec hex_g
  have hi₀_lt : ∀ i < i₀, ‖coeff i (f : K⟦X⟧)‖ * r ^ i < discNorm f r := fun i hi ↦
    lt_of_le_of_ne (coeff_norm_mul_pow_le_discNorm f hr0 hr1 i) (Nat.find_min hex_f hi)
  have hj₀_lt : ∀ j < j₀, ‖coeff j (g : K⟦X⟧)‖ * r ^ j < discNorm g r := fun j hj ↦
    lt_of_le_of_ne (coeff_norm_mul_pow_le_discNorm g hr0 hr1 j) (Nat.find_min hex_g hj)
  have hA : 0 < discNorm f r := discNorm_pos_of_ne_zero hf hr0 hr1
  have hB : 0 < discNorm g r := discNorm_pos_of_ne_zero hg hr0 hr1
  have hr_pow_pos : 0 < r ^ (i₀ + j₀) := pow_pos hr0 (i₀ + j₀)
  have hmain_norm :
      ‖coeff i₀ (f : K⟦X⟧) * coeff j₀ (g : K⟦X⟧)‖ * r ^ (i₀ + j₀) =
        discNorm f r * discNorm g r := by
    rw [norm_mul, pow_add]
    calc ‖coeff i₀ (f : K⟦X⟧)‖ * ‖coeff j₀ (g : K⟦X⟧)‖ * (r ^ i₀ * r ^ j₀)
        = (‖coeff i₀ (f : K⟦X⟧)‖ * r ^ i₀) * (‖coeff j₀ (g : K⟦X⟧)‖ * r ^ j₀) := by ring
      _ = discNorm f r * discNorm g r := by rw [hi₀_eq, hj₀_eq]
  have hmain_pos : 0 < ‖coeff i₀ (f : K⟦X⟧) * coeff j₀ (g : K⟦X⟧)‖ := by
    by_contra h0
    have hnorm0 : ‖coeff i₀ (f : K⟦X⟧) * coeff j₀ (g : K⟦X⟧)‖ = 0 :=
      le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [hnorm0, zero_mul] at hmain_norm
    exact (mul_pos hA hB).ne hmain_norm
  let S := (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀)
  have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := Finset.mem_antidiagonal.mpr rfl
  have hcoeff_split :
      coeff (i₀ + j₀) ((f * g : OpenUnitDiscSeries K) : K⟦X⟧) =
        coeff i₀ (f : K⟦X⟧) * coeff j₀ (g : K⟦X⟧) +
          ∑ p ∈ S, coeff p.1 (f : K⟦X⟧) * coeff p.2 (g : K⟦X⟧) := by
    change coeff (i₀ + j₀) ((f : K⟦X⟧) * (g : K⟦X⟧)) = _
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have hrest_lt :
      ‖∑ p ∈ S, coeff p.1 (f : K⟦X⟧) * coeff p.2 (g : K⟦X⟧)‖ <
        ‖coeff i₀ (f : K⟦X⟧) * coeff j₀ (g : K⟦X⟧)‖ := by
    refine norm_sum_lt_of_forall_lt S _ hmain_pos fun p hp ↦ ?_
    have hne : p ≠ (i₀, j₀) := (Finset.mem_erase.mp hp).1
    have hsum : p.1 + p.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
    have hlt_prod :
        (‖coeff p.1 (f : K⟦X⟧)‖ * r ^ p.1) * (‖coeff p.2 (g : K⟦X⟧)‖ * r ^ p.2) <
          discNorm f r * discNorm g r := by
      rcases lt_trichotomy p.1 i₀ with h1 | h1 | h1
      · exact mul_lt_mul_of_nonneg_of_pos (hi₀_lt p.1 h1)
          (coeff_norm_mul_pow_le_discNorm g hr0 hr1 p.2)
          (by positivity) hB
      · exfalso; apply hne; ext
        · exact h1
        · omega
      · have h2 : p.2 < j₀ := by omega
        exact mul_lt_mul' (coeff_norm_mul_pow_le_discNorm f hr0 hr1 p.1)
          (hj₀_lt p.2 h2) (by positivity) hA
    have hrew :
        (‖coeff p.1 (f : K⟦X⟧)‖ * r ^ p.1) * (‖coeff p.2 (g : K⟦X⟧)‖ * r ^ p.2) =
          ‖coeff p.1 (f : K⟦X⟧) * coeff p.2 (g : K⟦X⟧)‖ * r ^ (i₀ + j₀) := by
      rw [norm_mul, ← hsum, pow_add]; ring
    rw [hrew, ← hmain_norm] at hlt_prod
    exact lt_of_mul_lt_mul_right hlt_prod hr_pow_pos.le
  have hdom :
      ‖coeff (i₀ + j₀) ((f * g : OpenUnitDiscSeries K) : K⟦X⟧)‖ =
        ‖coeff i₀ (f : K⟦X⟧) * coeff j₀ (g : K⟦X⟧)‖ := by
    rw [hcoeff_split, add_comm]
    exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest_lt.ne |>.trans
      (max_eq_right hrest_lt.le)
  calc discNorm f r * discNorm g r
      = ‖coeff (i₀ + j₀) ((f * g : OpenUnitDiscSeries K) : K⟦X⟧)‖ * r ^ (i₀ + j₀) := by
        rw [hdom, hmain_norm]
    _ ≤ discNorm (f * g) r := coeff_norm_mul_pow_le_discNorm (f * g) hr0 hr1 (i₀ + j₀)

lemma discNorm_pow (f : OpenUnitDiscSeries K) (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (f ^ m) r = discNorm f r ^ m := by
  induction m with
  | zero => simp [discNorm_one hr0 hr1]
  | succ m ih => rw [pow_succ, discNorm_mul _ _ hr0 hr1, ih, pow_succ]

lemma discNorm_prod {ι : Type*} (s : Finset ι) (F : ι → OpenUnitDiscSeries K)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (∏ i ∈ s, F i) r = ∏ i ∈ s, discNorm (F i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [discNorm_one hr0 hr1]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, discNorm_mul _ _ hr0 hr1, ih, Finset.prod_insert ha]

end GaussLemmaAndMahlerNorm

section MahlerExactPullback

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Shifted tail `∑_{k ≥ 0} c_{M + k}(f) X^k ∈ OpenUnitDiscSeries K`. -/
def discTail (f : OpenUnitDiscSeries K) (M : ℕ) : OpenUnitDiscSeries K :=
  ⟨PowerSeries.mk fun k ↦ coeff (M + k) (f : K⟦X⟧), fun r hr0 hr1 ↦ by
    have hsum : Summable fun k : ℕ ↦ ‖coeff (k + M) (f : K⟦X⟧)‖ * r ^ (k + M) :=
      (summable_nat_add_iff M).mpr (discSeries_summable f hr0 hr1)
    have hmul := hsum.mul_left ((r ^ M)⁻¹)
    refine hmul.congr fun k ↦ ?_
    rw [coeff_mk, add_comm k M, pow_add]
    have hrM : r ^ M ≠ 0 := pow_ne_zero M hr0.ne'
    field_simp [hrM]⟩

lemma disc_eq_head_add_X_pow_mul_tail (f : OpenUnitDiscSeries K) (M : ℕ) :
    f = (∑ n ∈ Finset.range M, discC (coeff n (f : K⟦X⟧)) * (discX K) ^ n) +
      (discX K) ^ M * discTail f M := by
  apply Subtype.ext
  ext k
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, coe_discX,
    map_add, coeff_X_pow_mul']
  have hsum_coe :
      ((∑ n ∈ Finset.range M, discC (coeff n (f : K⟦X⟧)) * (discX K) ^ n :
          OpenUnitDiscSeries K) : K⟦X⟧) =
        ∑ n ∈ Finset.range M, C (coeff n (f : K⟦X⟧)) * X ^ n := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Subalgebra.coe_add, ih]
      rfl
  rw [hsum_coe, map_sum]
  by_cases hk : k < M
  · have hite : ¬ M ≤ k := not_le.mpr hk
    rw [ite_eq_right hite, add_zero, Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hb), mul_zero]
    · intro hk_not
      exact absurd (Finset.mem_range.mpr hk) hk_not
  · have hle : M ≤ k := Nat.not_lt.mp hk
    rw [ite_eq_left hle]
    have h0 : ∑ x ∈ Finset.range M, (coeff k) (C ((coeff x) (f : K⟦X⟧)) * X ^ x) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbk : k ≠ b := by have := Finset.mem_range.mp hb; omega
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right hbk, mul_zero]
    rw [h0, zero_add]
    change coeff k (f : K⟦X⟧) = coeff (k - M) (PowerSeries.mk fun j ↦ coeff (M + j) (f : K⟦X⟧))
    rw [coeff_mk, Nat.add_sub_of_le hle]

lemma discNorm_discTail_le (f : OpenUnitDiscSeries K) (M : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discTail f M) r ≤ (r ^ M)⁻¹ * discNorm f r := by
  have hrM : 0 < r ^ M := pow_pos hr0 M
  refine (discNorm_le_iff _ hr0 hr1 (mul_nonneg (inv_nonneg.mpr hrM.le)
    (discNorm_nonneg f hr0 hr1))).mpr fun k ↦ ?_
  change ‖coeff k (PowerSeries.mk fun j ↦ coeff (M + j) (f : K⟦X⟧))‖ * r ^ k ≤ _
  rw [coeff_mk, le_inv_mul_iff₀ hrM]
  calc r ^ M * (‖coeff (M + k) (f : K⟦X⟧)‖ * r ^ k)
      = ‖coeff (M + k) (f : K⟦X⟧)‖ * r ^ (M + k) := by rw [pow_add]; ring
    _ ≤ discNorm f r := coeff_norm_mul_pow_le_discNorm f hr0 hr1 (M + k)

lemma coeff_discOmega_one (p j : ℕ) :
    coeff j ((discOmega (K := K) p 1 : OpenUnitDiscSeries K) : K⟦X⟧) =
      if j = 0 then 0 else if j ≤ p then ((p.choose j : ℕ) : K) else 0 := by
  rw [coe_discOmega_one p]
  unfold mahlerArg
  have hpow : (1 + X : K⟦X⟧) ^ p =
      ∑ i ∈ Finset.range (p + 1), C ((p.choose i : ℕ) : K) * X ^ i := by
    rw [add_comm (1 : K⟦X⟧) X, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, mul_comm (X ^ i), ← map_natCast (C : K →+* K⟦X⟧)]
  rw [hpow, map_sub, map_sum, coeff_one]
  by_cases hj0 : j = 0
  · subst hj0
    rw [ite_eq_left rfl, ite_eq_left rfl, Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hb), mul_zero]
    · simp
  · rw [ite_eq_right hj0, ite_eq_right hj0, sub_zero]
    by_cases hjp : j ≤ p
    · rw [ite_eq_left hjp, Finset.sum_eq_single j]
      · simp
      · intro b _ hb; rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hb), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hjp]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbj : j ≠ b := by have := Finset.mem_range.mp hb; omega
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right hbj, mul_zero]

lemma coeff_discOmega_one_pow_gt (p n k : ℕ) (hk : p * n < k) :
    coeff k (((discOmega (K := K) p 1) ^ n : OpenUnitDiscSeries K) : K⟦X⟧) = 0 := by
  induction n generalizing k with
  | zero =>
    have hk0 : k ≠ 0 := by omega
    change coeff k (1 : K⟦X⟧) = 0
    rw [coeff_one, ite_eq_right hk0]
  | succ n ih =>
    change coeff k (((discOmega (K := K) p 1 : OpenUnitDiscSeries K) : K⟦X⟧) ^ n *
      ((discOmega (K := K) p 1 : OpenUnitDiscSeries K) : K⟦X⟧)) = 0
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    by_cases h2 : p < ij.2
    · have h0 : coeff ij.2 ((discOmega (K := K) p 1 : OpenUnitDiscSeries K) : K⟦X⟧) = 0 := by
        rw [coeff_discOmega_one, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h0, mul_zero]
    · have h1 : p * n < ij.1 := by nlinarith
      have h0 : coeff ij.1 (((discOmega (K := K) p 1) ^ n : OpenUnitDiscSeries K) : K⟦X⟧) = 0 :=
        ih ij.1 h1
      change coeff ij.1 (((discOmega (K := K) p 1) ^ n : OpenUnitDiscSeries K) : K⟦X⟧) * _ = 0
      rw [h0, zero_mul]

lemma coeff_discOmega_one_pow_top {p : ℕ} (hp : 0 < p) (n : ℕ) :
    coeff (p * n) (((discOmega (K := K) p 1) ^ n : OpenUnitDiscSeries K) : K⟦X⟧) = 1 := by
  induction n with
  | zero =>
    simp only [mul_zero, pow_zero]
    change coeff 0 (1 : K⟦X⟧) = 1
    simp
  | succ n ih =>
    have htop_idx : p * (n + 1) = p * n + p := by ring
    rw [htop_idx]
    change coeff (p * n + p)
      ((((discOmega (K := K) p 1) ^ n : OpenUnitDiscSeries K) : K⟦X⟧) *
        ((discOmega (K := K) p 1 : OpenUnitDiscSeries K) : K⟦X⟧)) = 1
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (p * n, p)]
    · rw [ih, one_mul, coeff_discOmega_one, ite_eq_right hp.ne', ite_eq_left le_rfl,
        Nat.choose_self, Nat.cast_one]
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = p * n + p := Finset.mem_antidiagonal.mp hij
      by_cases h2 : p < ij.2
      · rw [coeff_discOmega_one, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
      · have h1 : p * n < ij.1 := by
          rcases Nat.lt_or_eq_of_le (Nat.not_lt.mp h2) with hlt | heq
          · omega
          · exfalso; apply hne; ext <;> omega
        rw [coeff_discOmega_one_pow_gt p n ij.1 h1, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : p * n + p = p * n + p)) hnot

lemma discNorm_discOmega_one_of_inv_lt {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hrp : (p : ℝ)⁻¹ < r ^ p) :
    discNorm (discOmega (K := K) p 1) r = r ^ p := by
  refine le_antisymm ?_ ?_
  · refine (discNorm_le_iff _ hr0 hr1 (pow_nonneg hr0.le p)).mpr fun j ↦ ?_
    rw [coeff_discOmega_one]
    by_cases hj0 : j = 0
    · simp [hj0, pow_nonneg hr0.le p]
    · rw [ite_eq_right hj0]
      by_cases hjp : j ≤ p
      · rw [ite_eq_left hjp]
        rcases lt_or_eq_of_le hjp with hlt | rfl
        · have hdvd : p ∣ p.choose j := hp.dvd_choose_self hj0 hlt
          have hnorm : ‖((p.choose j : ℕ) : K)‖ ≤ (p : ℝ)⁻¹ :=
            norm_natCast_le_inv_of_dvd hp_norm hdvd
          calc ‖((p.choose j : ℕ) : K)‖ * r ^ j
              ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul hnorm (pow_le_one₀ hr0.le hr1.le)
                (pow_nonneg hr0.le j) (inv_nonneg.mpr (Nat.cast_nonneg p))
            _ = (p : ℝ)⁻¹ := mul_one _
            _ ≤ r ^ p := hrp.le
        · simp [Nat.choose_self]
      · simp [hjp, pow_nonneg hr0.le p]
  · have hc : coeff p ((discOmega (K := K) p 1 : OpenUnitDiscSeries K) : K⟦X⟧) = 1 := by
      rw [coeff_discOmega_one, ite_eq_right hp.ne_zero, ite_eq_left le_rfl, Nat.choose_self,
        Nat.cast_one]
    calc r ^ p = ‖coeff p ((discOmega (K := K) p 1 : OpenUnitDiscSeries K) : K⟦X⟧)‖ * r ^ p := by
          rw [hc, norm_one, one_mul]
      _ ≤ discNorm (discOmega (K := K) p 1) r :=
          coeff_norm_mul_pow_le_discNorm _ hr0 hr1 p

/-- **Exact Mahler Radius Pullback**: whenever `(p : ℝ)⁻¹ < r ^ p` and `r < 1`,
`discNorm (mahlerSubstDisc K p f) r = discNorm f (r ^ p)` for every `f ∈ OpenUnitDiscSeries K`. -/
theorem discNorm_mahlerSubstDisc_eq {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) (f : OpenUnitDiscSeries K)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hrp : (p : ℝ)⁻¹ < r ^ p) :
    discNorm (mahlerSubstDisc K p f) r = discNorm f (r ^ p) := by
  classical
  have hrp0 : 0 < r ^ p := pow_pos hr0 p
  have hrp1 : r ^ p < 1 := pow_lt_one₀ hr0.le hr1 hp.ne_zero
  by_cases hf : f = 0
  · subst hf; simp [discNorm_zero]
  have hM_pos : 0 < discNorm f (r ^ p) := discNorm_pos_of_ne_zero hf hrp0 hrp1
  have ht := discSeries_tendsto_zero f hrp0 hrp1
  have hev : ∀ᶠ n in atTop, ‖coeff n (f : K⟦X⟧)‖ * (r ^ p) ^ n < discNorm f (r ^ p) / 2 :=
    ht.eventually (gt_mem_nhds (half_pos hM_pos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨m₀, hm₀_eq⟩ := exists_coeff_eq_discNorm hf hrp0 hrp1
  have hm₀_lt : m₀ < N₀ := by
    by_contra hge
    have hlt := hN₀ m₀ (Nat.not_lt.mp hge)
    linarith
  let S := (Finset.range N₀).filter fun n ↦
    ‖coeff n (f : K⟦X⟧)‖ * (r ^ p) ^ n = discNorm f (r ^ p)
  have hS_ne : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm₀_lt, hm₀_eq⟩⟩
  let n₀ := S.max' hS_ne
  have hn₀_mem : n₀ ∈ S := Finset.max'_mem S hS_ne
  have hn₀_eq : ‖coeff n₀ (f : K⟦X⟧)‖ * (r ^ p) ^ n₀ = discNorm f (r ^ p) :=
    (Finset.mem_filter.mp hn₀_mem).2
  have hn₀_gt : ∀ n > n₀, ‖coeff n (f : K⟦X⟧)‖ * (r ^ p) ^ n < discNorm f (r ^ p) := by
    intro n hn
    refine lt_of_le_of_ne (coeff_norm_mul_pow_le_discNorm f hrp0 hrp1 n) fun heq ↦ ?_
    by_cases hnN : n < N₀
    · have hmem : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, heq⟩
      exact hn.not_ge (Finset.le_max' S n hmem)
    · have hlt := hN₀ n (Nat.not_lt.mp hnN)
      linarith
  have hr_pm1_lt : r ^ (p - 1) < 1 :=
    pow_lt_one₀ hr0.le hr1 (Nat.sub_ne_zero_of_lt hp.one_lt)
  have hr_pm1_nonneg : 0 ≤ r ^ (p - 1) := pow_nonneg hr0.le (p - 1)
  have ht_tail : Tendsto (fun L : ℕ ↦ (r ^ (p - 1)) ^ L * discNorm f r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pm1_nonneg hr_pm1_lt).mul_const
      (discNorm f r)
  have hev_tail := (ht_tail.eventually (gt_mem_nhds hM_pos))
  rw [Filter.eventually_atTop] at hev_tail
  obtain ⟨L₁, hL₁⟩ := hev_tail
  let L := max (n₀ + 1) (L₁ + 1)
  have hL_gt_n₀ : n₀ < L := lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_left _ _)
  have hL_ge_L₁ : L₁ ≤ L := (Nat.le_succ L₁).trans (le_max_right _ _)
  have hsplit := congrArg (mahlerSubstDisc K p) (disc_eq_head_add_X_pow_mul_tail f L)
  have hω : mahlerSubstDisc K p (discX K) = discOmega p 1 := by
    rw [mahlerSubstDisc_X]
    unfold discOmega
    rw [pow_one]
  rw [map_add, map_sum, map_mul, map_pow, hω] at hsplit
  have hsum_simp :
      (∑ x ∈ Finset.range L, mahlerSubstDisc K p (discC (coeff x (f : K⟦X⟧)) * (discX K) ^ x)) =
        ∑ x ∈ Finset.range L, discC (coeff x (f : K⟦X⟧)) * (discOmega (K := K) p 1) ^ x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, mahlerSubstDisc_C, map_pow, hω]
  rw [hsum_simp] at hsplit
  let head := ∑ x ∈ Finset.range L, discC (coeff x (f : K⟦X⟧)) * (discOmega (K := K) p 1) ^ x
  let tail := (discOmega (K := K) p 1) ^ L * mahlerSubstDisc K p (discTail f L)
  have hω_norm : discNorm (discOmega (K := K) p 1) r = r ^ p :=
    discNorm_discOmega_one_of_inv_lt hp hp_norm hr0 hr1 hrp
  have hhead_le : discNorm head r ≤ discNorm f (r ^ p) := by
    refine discNorm_sum_le (Finset.range L) _ hr0 hr1 hM_pos.le fun x _ ↦ ?_
    rw [discNorm_mul _ _ hr0 hr1, discNorm_C _ hr0 hr1, discNorm_pow _ _ hr0 hr1, hω_norm]
    exact coeff_norm_mul_pow_le_discNorm f hrp0 hrp1 x
  have hhead_ge : discNorm f (r ^ p) ≤ discNorm head r := by
    have hmem_n₀ : n₀ ∈ Finset.range L := Finset.mem_range.mpr hL_gt_n₀
    let S' := (Finset.range L).erase n₀
    have hhead_coeff :
        coeff (p * n₀) (head : K⟦X⟧) =
          coeff n₀ (f : K⟦X⟧) +
            ∑ x ∈ S', coeff x (f : K⟦X⟧) *
              coeff (p * n₀) (((discOmega (K := K) p 1) ^ x : OpenUnitDiscSeries K) : K⟦X⟧) := by
      have hhead_coe :
          (head : K⟦X⟧) =
            ∑ x ∈ Finset.range L,
              C (coeff x (f : K⟦X⟧)) * (((discOmega (K := K) p 1) ^ x : OpenUnitDiscSeries K) : K⟦X⟧) := by
        dsimp [head]
        rw [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun x _ ↦ rfl
      rw [hhead_coe, map_sum, ← Finset.add_sum_erase _ _ hmem_n₀]
      congr 1
      · rw [coeff_C_mul, coeff_discOmega_one_pow_top hp.pos n₀, mul_one]
      · refine Finset.sum_congr rfl fun x _ ↦ coeff_C_mul _ _ _
    have hcn₀_pos : 0 < ‖coeff n₀ (f : K⟦X⟧)‖ := by
      by_contra h0
      have hz : ‖coeff n₀ (f : K⟦X⟧)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      rw [hz, zero_mul] at hn₀_eq
      exact hM_pos.ne hn₀_eq
    have hrest_lt :
        ‖∑ x ∈ S', coeff x (f : K⟦X⟧) *
            coeff (p * n₀) (((discOmega (K := K) p 1) ^ x : OpenUnitDiscSeries K) : K⟦X⟧)‖ <
          ‖coeff n₀ (f : K⟦X⟧)‖ := by
      refine norm_sum_lt_of_forall_lt S' _ hcn₀_pos fun x hx ↦ ?_
      have hx_ne : x ≠ n₀ := (Finset.mem_erase.mp hx).1
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · have h0 := coeff_discOmega_one_pow_gt (K := K) p x (p * n₀)
          (Nat.mul_lt_mul_of_pos_left hlt hp.pos)
        rw [h0, mul_zero, norm_zero]
        exact hcn₀_pos
      · have hterm_lt :
            discNorm (discC (coeff x (f : K⟦X⟧)) * (discOmega (K := K) p 1) ^ x) r <
              discNorm f (r ^ p) := by
          rw [discNorm_mul _ _ hr0 hr1, discNorm_C _ hr0 hr1, discNorm_pow _ _ hr0 hr1, hω_norm]
          exact hn₀_gt x hgt
        have hcoeff_le := coeff_norm_mul_pow_le_discNorm
          (discC (coeff x (f : K⟦X⟧)) * (discOmega (K := K) p 1) ^ x) hr0 hr1 (p * n₀)
        have hcoe :
            coeff (p * n₀)
              ((discC (coeff x (f : K⟦X⟧)) * (discOmega (K := K) p 1) ^ x :
                  OpenUnitDiscSeries K) : K⟦X⟧) =
              coeff x (f : K⟦X⟧) *
                coeff (p * n₀) (((discOmega (K := K) p 1) ^ x : OpenUnitDiscSeries K) : K⟦X⟧) := by
          change coeff (p * n₀) (C (coeff x (f : K⟦X⟧)) * _) = _
          exact coeff_C_mul _ _ _
        rw [hcoe] at hcoeff_le
        have hlt' :
            ‖coeff x (f : K⟦X⟧) *
                coeff (p * n₀) (((discOmega (K := K) p 1) ^ x : OpenUnitDiscSeries K) : K⟦X⟧)‖ *
              r ^ (p * n₀) <
              ‖coeff n₀ (f : K⟦X⟧)‖ * r ^ (p * n₀) := by
          calc _ ≤ discNorm (discC (coeff x (f : K⟦X⟧)) * (discOmega (K := K) p 1) ^ x) r := hcoeff_le
            _ < discNorm f (r ^ p) := hterm_lt
            _ = ‖coeff n₀ (f : K⟦X⟧)‖ * (r ^ p) ^ n₀ := hn₀_eq.symm
            _ = ‖coeff n₀ (f : K⟦X⟧)‖ * r ^ (p * n₀) := by rw [pow_mul]
        exact lt_of_mul_lt_mul_right hlt' (pow_nonneg hr0.le (p * n₀))
    have hdom : ‖coeff (p * n₀) (head : K⟦X⟧)‖ = ‖coeff n₀ (f : K⟦X⟧)‖ := by
      rw [hhead_coeff, add_comm]
      exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest_lt.ne).trans
        (max_eq_right hrest_lt.le)
    calc discNorm f (r ^ p)
        = ‖coeff n₀ (f : K⟦X⟧)‖ * (r ^ p) ^ n₀ := hn₀_eq.symm
      _ = ‖coeff (p * n₀) (head : K⟦X⟧)‖ * r ^ (p * n₀) := by rw [hdom, pow_mul]
      _ ≤ discNorm head r := coeff_norm_mul_pow_le_discNorm head hr0 hr1 (p * n₀)
  have hhead_eq : discNorm head r = discNorm f (r ^ p) := le_antisymm hhead_le hhead_ge
  have htail_lt : discNorm tail r < discNorm head r := by
    rw [hhead_eq]
    dsimp [tail]
    rw [discNorm_mul _ _ hr0 hr1, discNorm_pow _ _ hr0 hr1, hω_norm]
    have h1 := discNorm_mahlerSubstDisc_le p (discTail f L) hr0 hr1
    have h2 := discNorm_discTail_le f L hr0 hr1
    have hpow_Id : (r ^ p) ^ L * (r ^ L)⁻¹ = (r ^ (p - 1)) ^ L := by
      have hrL : r ^ L ≠ 0 := pow_ne_zero L hr0.ne'
      rw [← pow_mul, ← pow_mul]
      have hp_eq : p * L = (p - 1) * L + L := by
        have hp1 : 1 ≤ p := hp.one_lt.le
        calc p * L = (p - 1 + 1) * L := by rw [Nat.sub_add_cancel hp1]
          _ = (p - 1) * L + L := by ring
      rw [hp_eq, pow_add]
      field_simp [hrL]
    calc (r ^ p) ^ L * discNorm (mahlerSubstDisc K p (discTail f L)) r
        ≤ (r ^ p) ^ L * ((r ^ L)⁻¹ * discNorm f r) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = (r ^ (p - 1)) ^ L * discNorm f r := by rw [← mul_assoc, hpow_Id]
      _ < discNorm f (r ^ p) := hL₁ L hL_ge_L₁
  rw [hsplit]
  exact (discNorm_add_eq_left_of_lt hr0 hr1 htail_lt).trans hhead_eq

/-- Base Mahler test radius `θ(p) = (1 + p⁻¹) / 2 ∈ (p⁻¹, 1)`. -/
def mahlerBaseTheta (p : ℕ) : ℝ := (1 + (p : ℝ)⁻¹) / 2

/-- Sequence of Mahler test radii `r_m = θ(p)^(p^(-m)) ∈ [θ(p), 1)`. -/
def mahlerRadius (p m : ℕ) : ℝ := (mahlerBaseTheta p) ^ (((p ^ m : ℕ) : ℝ)⁻¹)

lemma mahlerBaseTheta_bounds {p : ℕ} (hp : Nat.Prime p) :
    0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < mahlerBaseTheta p ∧ mahlerBaseTheta p < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  unfold mahlerBaseTheta
  exact ⟨hinv_pos, by linarith, by linarith⟩

lemma mahlerRadius_zero (p : ℕ) : mahlerRadius p 0 = mahlerBaseTheta p := by
  simp [mahlerRadius]

lemma mahlerRadius_succ_pow {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    (mahlerRadius p (m + 1)) ^ p = mahlerRadius p m := by
  obtain ⟨h0, h1, _⟩ := mahlerBaseTheta_bounds hp
  have hθ_pos : 0 < mahlerBaseTheta p := h0.trans h1
  unfold mahlerRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le]
  congr 1
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpm_ne : ((p : ℝ) ^ m) ≠ 0 := pow_ne_zero m hp_ne
  rw [pow_succ', Nat.cast_mul, Nat.cast_pow]
  field_simp [hp_ne, hpm_ne]

lemma mahlerRadius_pow_self {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    (mahlerRadius p m) ^ (p ^ m) = mahlerBaseTheta p := by
  induction m with
  | zero => simp [mahlerRadius_zero]
  | succ m ih =>
    rw [pow_succ', pow_mul, mahlerRadius_succ_pow hp m, ih]

lemma mahlerRadius_bounds {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    0 < mahlerRadius p m ∧ mahlerBaseTheta p ≤ mahlerRadius p m ∧ mahlerRadius p m < 1 := by
  obtain ⟨hinv0, hinvlt, hθ1⟩ := mahlerBaseTheta_bounds hp
  have hθ0 : 0 < mahlerBaseTheta p := hinv0.trans hinvlt
  have hpm_pos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos m
  have hpm_ge1 : (1 : ℝ) ≤ ((p ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow m p hp.pos
  have hexp_pos : 0 < ((p ^ m : ℕ) : ℝ)⁻¹ := inv_pos.mpr hpm_pos
  have hexp_le1 : ((p ^ m : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpm_ge1
  unfold mahlerRadius
  refine ⟨Real.rpow_pos_of_pos hθ0 _, ?_, Real.rpow_lt_one hθ0.le hθ1 hexp_pos⟩
  calc mahlerBaseTheta p = (mahlerBaseTheta p) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (mahlerBaseTheta p) ^ (((p ^ m : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le hexp_le1

theorem discNorm_iterate_mahlerSubstDisc {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) (f : OpenUnitDiscSeries K) (m : ℕ) :
    discNorm ((mahlerSubstDisc K p)^[m] f) (mahlerRadius p m) =
      discNorm f (mahlerBaseTheta p) := by
  induction m generalizing f with
  | zero => simp [mahlerRadius_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hr0, _, hr1⟩ := mahlerRadius_bounds hp (m + 1)
    obtain ⟨_, hinv_lt, _⟩ := mahlerBaseTheta_bounds hp
    obtain ⟨_, hθ_le, _⟩ := mahlerRadius_bounds hp m
    have hrp : (p : ℝ)⁻¹ < (mahlerRadius p (m + 1)) ^ p := by
      rw [mahlerRadius_succ_pow hp m]
      exact hinv_lt.trans_le hθ_le
    rw [discNorm_mahlerSubstDisc_eq hp hp_norm _ hr0 hr1 hrp,
      mahlerRadius_succ_pow hp m, ih]

/-- `mahlerSubstDisc K p` is injective on `OpenUnitDiscSeries K`. -/
theorem mahlerSubstDisc_injective {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    Function.Injective (mahlerSubstDisc K p) := by
  intro f g hfg
  have hsub : mahlerSubstDisc K p (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  have hnorm := discNorm_iterate_mahlerSubstDisc hp hp_norm (f - g) 1
  simp only [Function.iterate_one, hsub, discNorm_zero] at hnorm
  obtain ⟨hinv0, hinvlt, hθ1⟩ := mahlerBaseTheta_bounds hp
  exact sub_eq_zero.mp
    ((discNorm_eq_zero_iff (f - g) (hinv0.trans hinvlt) hθ1).mp hnorm.symm)

lemma iterate_mahlerSubstDisc_X (p k : ℕ) :
    (mahlerSubstDisc K p)^[k] (discX K) = discOmega p k := by
  induction k with
  | zero =>
    apply Subtype.ext
    simp [discOmega, coe_discX]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Subtype.ext
    rw [coe_mahlerSubstDisc]
    change ((1 + X : K⟦X⟧) ^ (p ^ k) - 1).subst (mahlerArg K p) =
      (1 + X : K⟦X⟧) ^ (p ^ (k + 1)) - 1
    have h1 := hasSubst_mahlerArg K p
    rw [PowerSeries.subst_sub h1, PowerSeries.subst_pow h1, PowerSeries.subst_add h1,
      subst_one_mahlerArg p, PowerSeries.subst_X h1]
    unfold mahlerArg
    rw [add_sub_cancel, ← pow_mul, pow_succ']

lemma discOmega_mul_phiStepDisc (p k : ℕ) :
    discOmega (K := K) p k * phiStepDisc p k = discOmega p (k + 1) := by
  have hiter : ∀ j : ℕ, (mahlerSubstDisc K p)^[j] (phiStepDisc p 0) = phiStepDisc p j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, mahlerSubstDisc_phiStepDisc]
  have hmap : ∀ j : ℕ,
      (mahlerSubstDisc K p)^[j] (discX K * phiStepDisc p 0) =
        ((mahlerSubstDisc K p)^[j] (discX K)) * ((mahlerSubstDisc K p)^[j] (phiStepDisc p 0)) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_mul,
        ← Function.iterate_succ_apply' (mahlerSubstDisc K p) j (discX K),
        ← Function.iterate_succ_apply' (mahlerSubstDisc K p) j (phiStepDisc p 0)]
  have heq := congrArg ((mahlerSubstDisc K p)^[k]) (discX_mul_phiStepDisc_zero (K := K) p)
  rw [hmap k, iterate_mahlerSubstDisc_X, hiter k] at heq
  have hrhs : (mahlerSubstDisc K p)^[k] ((1 + discX K) ^ p - 1) = discOmega p (k + 1) := by
    have h1 : ((1 + discX K) ^ p - 1 : OpenUnitDiscSeries K) = mahlerSubstDisc K p (discX K) :=
      (mahlerSubstDisc_X p).symm
    rw [h1, ← Function.iterate_succ_apply, iterate_mahlerSubstDisc_X]
  rwa [hrhs] at heq

lemma discNorm_discOmega_mahlerRadius {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {k m : ℕ} (hkm : k ≤ m) :
    discNorm (discOmega (K := K) p k) (mahlerRadius p m) =
      (mahlerRadius p (m - k)) := by
  rw [← iterate_mahlerSubstDisc_X p k]
  induction k generalizing m with
  | zero =>
    obtain ⟨hr0, _, hr1⟩ := mahlerRadius_bounds hp m
    simpa using discNorm_X (K := K) hr0 hr1
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hkm' : k ≤ m := Nat.le_of_succ_le_succ hkm
      rw [Function.iterate_succ_apply']
      obtain ⟨hr0, _, hr1⟩ := mahlerRadius_bounds hp (m + 1)
      obtain ⟨_, hinv_lt, _⟩ := mahlerBaseTheta_bounds hp
      obtain ⟨_, hθ_le, _⟩ := mahlerRadius_bounds hp m
      have hrp : (p : ℝ)⁻¹ < (mahlerRadius p (m + 1)) ^ p := by
        rw [mahlerRadius_succ_pow hp m]; exact hinv_lt.trans_le hθ_le
      rw [discNorm_mahlerSubstDisc_eq hp hp_norm _ hr0 hr1 hrp,
        mahlerRadius_succ_pow hp m, Nat.succ_sub_succ, ih hkm']

lemma discNorm_phiStepDisc_mahlerRadius {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {k m : ℕ} (hkm : k < m) :
    discNorm (phiStepDisc (K := K) p k) (mahlerRadius p m) =
      mahlerRadius p (m - (k + 1)) / mahlerRadius p (m - k) := by
  obtain ⟨hr0, _, hr1⟩ := mahlerRadius_bounds hp m
  have h1 := congrArg (fun g ↦ discNorm g (mahlerRadius p m))
    (discOmega_mul_phiStepDisc (K := K) p k)
  rw [discNorm_mul _ _ hr0 hr1, discNorm_discOmega_mahlerRadius hp hp_norm hkm,
    discNorm_discOmega_mahlerRadius hp hp_norm hkm.le] at h1
  obtain ⟨hden0, _, _⟩ := mahlerRadius_bounds hp (m - k)
  refine (eq_div_iff hden0.ne').mpr ?_
  linear_combination h1

lemma mahlerRadius_le_succ {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
    mahlerRadius p j ≤ mahlerRadius p (j + 1) := by
  obtain ⟨hinv0, hinvlt, hθ1⟩ := mahlerBaseTheta_bounds hp
  have hθ0 : 0 < mahlerBaseTheta p := hinv0.trans hinvlt
  unfold mahlerRadius
  refine Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le ?_
  refine inv_anti₀ (by exact_mod_cast pow_pos hp.pos j) ?_
  exact_mod_cast Nat.pow_le_pow_right hp.pos (Nat.le_succ j)

/-- Telescoping lower bound for parity-2 cyclotomic products at `mahlerRadius p (2 * K + ε)`:
`∏_{k < K} discNorm (phiStepDisc p (2 * k + ε)) (mahlerRadius p (2 * K + ε)) ≥ mahlerBaseTheta p`. -/
theorem prod_discNorm_phiStepDisc_parity_ge_theta {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) (K₀ ε : ℕ) :
    mahlerBaseTheta p ≤
      ∏ k ∈ Finset.range K₀,
        discNorm (phiStepDisc (K := K) p (2 * k + ε)) (mahlerRadius p (2 * K₀ + ε)) := by
  let M := 2 * K₀ + ε
  have hstep : ∀ k < K₀,
      mahlerRadius p (M - (2 * (k + 1) + ε)) / mahlerRadius p (M - (2 * k + ε)) ≤
        discNorm (phiStepDisc (K := K) p (2 * k + ε)) (mahlerRadius p M) := by
    intro k hk
    have hlt : 2 * k + ε < M := by dsimp [M]; omega
    rw [discNorm_phiStepDisc_mahlerRadius hp hp_norm hlt]
    obtain ⟨hden0, _, _⟩ := mahlerRadius_bounds hp (M - (2 * k + ε))
    refine div_le_div_of_nonneg_right ?_ hden0.le
    have hidx : M - (2 * k + ε + 1) = M - (2 * (k + 1) + ε) + 1 := by dsimp [M]; omega
    rw [hidx]
    exact mahlerRadius_le_succ hp _
  have htele : ∀ j ≤ K₀,
      mahlerRadius p (M - (2 * j + ε)) / mahlerRadius p (M - ε) ≤
        ∏ k ∈ Finset.range j,
          discNorm (phiStepDisc (K := K) p (2 * k + ε)) (mahlerRadius p M) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, Finset.range_zero, Finset.prod_empty]
      obtain ⟨h0, _, _⟩ := mahlerRadius_bounds hp (M - ε)
      rw [div_self h0.ne']
    | succ j ih =>
      rw [Finset.prod_range_succ]
      have hj' : j < K₀ := Nat.lt_of_succ_le hj
      have h1 := ih hj'.le
      have h2 := hstep j hj'
      obtain ⟨hr0_mid, _, _⟩ := mahlerRadius_bounds hp (M - (2 * j + ε))
      obtain ⟨hr0_top, _, _⟩ := mahlerRadius_bounds hp (M - ε)
      obtain ⟨hr0_nxt, _, _⟩ := mahlerRadius_bounds hp (M - (2 * (j + 1) + ε))
      calc mahlerRadius p (M - (2 * (j + 1) + ε)) / mahlerRadius p (M - ε)
          = (mahlerRadius p (M - (2 * j + ε)) / mahlerRadius p (M - ε)) *
              (mahlerRadius p (M - (2 * (j + 1) + ε)) / mahlerRadius p (M - (2 * j + ε))) := by
            field_simp [hr0_mid.ne', hr0_top.ne']
        _ ≤ _ := mul_le_mul h1 h2 (by positivity)
            (Finset.prod_nonneg fun k _ ↦ by
              obtain ⟨hm0, _, hm1⟩ := mahlerRadius_bounds hp M
              exact discNorm_nonneg _ hm0 hm1)
  have hK := htele K₀ le_rfl
  have htop : M - (2 * K₀ + ε) = 0 := by dsimp [M]; omega
  rw [htop, mahlerRadius_zero] at hK
  obtain ⟨hden0, _, hden1⟩ := mahlerRadius_bounds hp (M - ε)
  obtain ⟨hinv0, hinvlt, _⟩ := mahlerBaseTheta_bounds hp
  have hθ0 : 0 < mahlerBaseTheta p := hinv0.trans hinvlt
  calc mahlerBaseTheta p ≤ mahlerBaseTheta p / mahlerRadius p (M - ε) := by
        rw [le_div_iff₀ hden0]; exact mul_le_of_le_one_right hθ0.le hden1.le
    _ ≤ _ := hK

end MahlerExactPullback

section RootDivisionAndMultiplicity

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [CompleteSpace K] in
lemma norm_tsum_le_of_forall_le {F : ℕ → K} {B : ℝ} (hB : 0 ≤ B) (hsum : Summable F)
    (hle : ∀ j : ℕ, ‖F j‖ ≤ B) :
    ‖∑' j : ℕ, F j‖ ≤ B := by
  have hfin : ∀ N : ℕ, ‖∑ j ∈ Finset.range N, F j‖ ≤ B := by
    intro N
    induction N with
    | zero => simpa using hB
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (hle N))
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat.norm (Filter.Eventually.of_forall hfin)

lemma summable_rootQuotCoeff (h : OpenUnitDiscSeries K) {z : K} (hz : ‖z‖ < 1) (n : ℕ) :
    Summable fun j : ℕ ↦ coeff (n + 1 + j) (h : K⟦X⟧) * z ^ j := by
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hzR : ‖z‖ / R < 1 := (div_lt_one hR0).mpr (by dsimp [R]; linarith)
  have hRn_pos : 0 < R ^ (n + 1) := pow_pos hR0 (n + 1)
  refine Summable.of_norm_bounded
    (g := fun j : ℕ ↦ ((R ^ (n + 1))⁻¹ * discNorm h R) * (‖z‖ / R) ^ j)
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hR0.le) hzR).mul_left _)
    fun j ↦ ?_
  rw [norm_mul, norm_pow]
  have hc := coeff_norm_mul_pow_le_discNorm h hR0 hR1 (n + 1 + j)
  have hRj : R ^ j ≠ 0 := pow_ne_zero j hR0.ne'
  have hRn : R ^ (n + 1) ≠ 0 := hRn_pos.ne'
  have hdivj : (‖z‖ / R) ^ j = ‖z‖ ^ j * (R ^ j)⁻¹ := by
    rw [div_eq_mul_inv, mul_pow, inv_pow]
  have heq : ‖coeff (n + 1 + j) (h : K⟦X⟧)‖ * ‖z‖ ^ j =
      (R ^ (n + 1))⁻¹ * (‖coeff (n + 1 + j) (h : K⟦X⟧)‖ * R ^ (n + 1 + j)) *
        (‖z‖ / R) ^ j := by
    have hRpow : R ^ (n + 1 + j) = R ^ (n + 1) * R ^ j := pow_add R (n + 1) j
    rw [hRpow, hdivj]
    calc ‖coeff (n + 1 + j) (h : K⟦X⟧)‖ * ‖z‖ ^ j
        = ‖coeff (n + 1 + j) (h : K⟦X⟧)‖ * ((R ^ (n + 1) * (R ^ (n + 1))⁻¹) *
            (R ^ j * (R ^ j)⁻¹) * ‖z‖ ^ j) := by
          rw [mul_inv_cancel₀ hRn, mul_inv_cancel₀ hRj, one_mul, one_mul]
      _ = (R ^ (n + 1))⁻¹ * (‖coeff (n + 1 + j) (h : K⟦X⟧)‖ * (R ^ (n + 1) * R ^ j)) *
            (‖z‖ ^ j * (R ^ j)⁻¹) := by
          ring
  have hle_step :
      (R ^ (n + 1))⁻¹ * (‖coeff (n + 1 + j) (h : K⟦X⟧)‖ * R ^ (n + 1 + j)) * (‖z‖ / R) ^ j ≤
        ((R ^ (n + 1))⁻¹ * discNorm h R) * (‖z‖ / R) ^ j :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hRn_pos.le))
      (pow_nonneg (div_nonneg (norm_nonneg z) hR0.le) j)
  exact heq.trans_le hle_step

/-- Explicit quotient `(h(X) - h(z)) / (X - z) ∈ OpenUnitDiscSeries K` for `‖z‖ < 1`. -/
def rootDivQuot (h : OpenUnitDiscSeries K) {z : K} (hz : ‖z‖ < 1) :
    OpenUnitDiscSeries K :=
  ⟨PowerSeries.mk fun n ↦ ∑' j : ℕ, coeff (n + 1 + j) (h : K⟦X⟧) * z ^ j, by
    refine isOpenUnitDiscConvergent_of_bdd_at_all_radii K fun r hr0 hr1 ↦ ?_
    let m : ℝ := max r ‖z‖
    have hm1 : m < 1 := max_lt hr1 hz
    let R : ℝ := (m + 1) / 2
    have hmR : m < R := by dsimp [R]; linarith
    have hrR : r < R := (le_max_left r ‖z‖).trans_lt hmR
    have hzR : ‖z‖ < R := (le_max_right r ‖z‖).trans_lt hmR
    have hR0 : 0 < R := hr0.trans hrR
    have hR1 : R < 1 := by dsimp [R]; linarith
    refine ⟨R⁻¹ * discNorm h R, fun n ↦ ?_⟩
    rw [coeff_mk]
    have hRn : 0 < R ^ (n + 1) := pow_pos hR0 (n + 1)
    have hterm_le : ∀ j : ℕ,
        ‖coeff (n + 1 + j) (h : K⟦X⟧) * z ^ j‖ ≤ (R ^ (n + 1))⁻¹ * discNorm h R := by
      intro j
      rw [norm_mul, norm_pow, le_inv_mul_iff₀ hRn]
      calc R ^ (n + 1) * (‖coeff (n + 1 + j) (h : K⟦X⟧)‖ * ‖z‖ ^ j)
          ≤ R ^ (n + 1) * (‖coeff (n + 1 + j) (h : K⟦X⟧)‖ * R ^ j) := by
            gcongr
        _ = ‖coeff (n + 1 + j) (h : K⟦X⟧)‖ * R ^ (n + 1 + j) := by rw [pow_add]; ring
        _ ≤ discNorm h R := coeff_norm_mul_pow_le_discNorm h hR0 hR1 (n + 1 + j)
    have hq_le := norm_tsum_le_of_forall_le
      (mul_nonneg (inv_nonneg.mpr hRn.le) (discNorm_nonneg h hR0 hR1))
      (summable_rootQuotCoeff h hz n) hterm_le
    calc ‖∑' j : ℕ, coeff (n + 1 + j) (h : K⟦X⟧) * z ^ j‖ * r ^ n
        ≤ ((R ^ (n + 1))⁻¹ * discNorm h R) * R ^ n :=
          mul_le_mul hq_le (pow_le_pow_left₀ hr0.le hrR.le n) (pow_nonneg hr0.le n)
            (mul_nonneg (inv_nonneg.mpr hRn.le) (discNorm_nonneg h hR0 hR1))
      _ = R⁻¹ * discNorm h R := by
          rw [pow_succ R n]
          have hRn0 : R ^ n ≠ 0 := pow_ne_zero n hR0.ne'
          field_simp [hR0.ne', hRn0]⟩

/-- Division with remainder by `discX K - discC z` in `OpenUnitDiscSeries K`:
`h = (discX K - discC z) * rootDivQuot h hz + discC (evalDiscHom hz h)`. -/
theorem eq_sub_discC_mul_rootDivQuot_add_eval
    (h : OpenUnitDiscSeries K) {z : K} (hz : ‖z‖ < 1) :
    h = (discX K - discC z) * rootDivQuot h hz + discC (evalDiscHom hz h) := by
  have hstep : ∀ n : ℕ,
      coeff n ((rootDivQuot h hz : OpenUnitDiscSeries K) : K⟦X⟧) =
        coeff (n + 1) (h : K⟦X⟧) +
          z * coeff (n + 1) ((rootDivQuot h hz : OpenUnitDiscSeries K) : K⟦X⟧) := by
    intro n
    unfold rootDivQuot
    simp only [coeff_mk]
    rw [(summable_rootQuotCoeff h hz n).tsum_eq_zero_add]
    simp only [add_zero, pow_zero, mul_one]
    congr 1
    rw [← (summable_rootQuotCoeff h hz (n + 1)).tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [show n + 1 + (j + 1) = n + 2 + j by omega, pow_succ']
    ring
  have heval0 :
      evalDiscHom hz h =
        coeff 0 (h : K⟦X⟧) + z * coeff 0 ((rootDivQuot h hz : OpenUnitDiscSeries K) : K⟦X⟧) := by
    unfold evalDiscHom rootDivQuot
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_mk]
    rw [(summable_evalDisc h hz).tsum_eq_zero_add]
    simp only [pow_zero, mul_one]
    congr 1
    rw [← (summable_rootQuotCoeff h hz 0).tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [zero_add, add_comm j 1, pow_add, pow_one]
    ring
  apply Subtype.ext
  ext k
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, AddSubgroupClass.coe_sub, coe_discX,
    coe_discC, sub_mul, map_add, map_sub, coeff_C_mul, coeff_C]
  have hX1 : X * ((rootDivQuot h hz : OpenUnitDiscSeries K) : K⟦X⟧) =
      X ^ 1 * ((rootDivQuot h hz : OpenUnitDiscSeries K) : K⟦X⟧) := by rw [pow_one]
  rw [hX1, coeff_X_pow_mul']
  cases k with
  | zero =>
    rw [ite_eq_right (by decide), zero_sub, ite_eq_left rfl, heval0]
    ring
  | succ k =>
    have h1le : 1 ≤ k + 1 := Nat.le_add_left 1 k
    rw [ite_eq_left h1le, Nat.add_sub_cancel,
      ite_eq_right (Nat.succ_ne_zero k), add_zero, hstep k]
    ring

theorem dvd_sub_discC_iff_evalDiscHom_eq_zero
    (h : OpenUnitDiscSeries K) {z : K} (hz : ‖z‖ < 1) :
    (discX K - discC z) ∣ h ↔ evalDiscHom hz h = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_sub, evalDiscHom_X, evalDiscHom_C, sub_self, zero_mul]
  · intro h0
    refine ⟨rootDivQuot h hz, ?_⟩
    have hdiv := eq_sub_discC_mul_rootDivQuot_add_eval h hz
    rwa [h0, discC_zero, add_zero] at hdiv

/-- Pairwise distinct roots in `{‖z‖ < 1}` yield simultaneous divisibility by
`∏ z ∈ S, (discX K - discC z)` in `OpenUnitDiscSeries K`. -/
theorem prod_sub_discC_dvd_of_forall_eval_zero
    (S : Finset K) (hS : ∀ z ∈ S, ‖z‖ < 1) (h : OpenUnitDiscSeries K)
    (heval : ∀ z (hz : z ∈ S), evalDiscHom (hS z hz) h = 0) :
    (∏ z ∈ S, (discX K - discC z)) ∣ h := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs_lt : ∀ z ∈ s, ‖z‖ < 1 := fun z hz ↦ hS z (Finset.mem_insert_of_mem hz)
    obtain ⟨q, hq⟩ := ih hs_lt fun z hz ↦ heval z (Finset.mem_insert_of_mem hz)
    have ha_lt : ‖a‖ < 1 := hS a (Finset.mem_insert_self a s)
    have ha0 : evalDiscHom ha_lt h = 0 := heval a (Finset.mem_insert_self a s)
    rw [hq, map_mul, map_prod] at ha0
    have hprod_ne : (∏ x ∈ s, evalDiscHom ha_lt (discX K - discC x)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun x hx ↦ ?_
      rw [map_sub, evalDiscHom_X, evalDiscHom_C]
      exact sub_ne_zero.mpr fun hax ↦ ha (hax ▸ hx)
    have hqa : evalDiscHom ha_lt q = 0 := (mul_eq_zero.mp ha0).resolve_left hprod_ne
    obtain ⟨q', rfl⟩ := (dvd_sub_discC_iff_evalDiscHom_eq_zero q ha_lt).mpr hqa
    rw [Finset.prod_insert ha]
    refine ⟨q', ?_⟩
    rw [hq]
    ring

omit [CompleteSpace K] in
/-- Upper bound on the power of `discX K - discC z` dividing a nonzero `h ∈ OpenUnitDiscSeries K`,
proved via the two-radii inequality between `‖z‖ / 2` and `(‖z‖ + 1) / 2` (and Taylor vanishing at
`z = 0`). -/
lemma exists_not_pow_sub_discC_dvd {h : OpenUnitDiscSeries K} (hh : h ≠ 0)
    {z : K} (hz : ‖z‖ < 1) :
    ∃ M : ℕ, ¬ ((discX K - discC z) ^ M ∣ h) := by
  by_cases hz0 : z = 0
  · subst hz0
    have hne_coe : (h : K⟦X⟧) ≠ 0 := fun h0 ↦ hh (Subtype.ext h0)
    have hex_c : ∃ k : ℕ, coeff k (h : K⟦X⟧) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne_coe (PowerSeries.ext hall)
    obtain ⟨k, hk⟩ := hex_c
    refine ⟨k + 1, ?_⟩
    rw [discC_zero, sub_zero]
    rintro ⟨q, hq⟩
    have hc := congrArg (fun g : OpenUnitDiscSeries K ↦ coeff k (g : K⟦X⟧)) hq
    change coeff k (h : K⟦X⟧) = coeff k (X ^ (k + 1) * (q : K⟦X⟧)) at hc
    rw [coeff_X_pow_mul', ite_eq_right (by omega)] at hc
    exact hk hc
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let r : ℝ := ‖z‖ / 2
    let R : ℝ := (‖z‖ + 1) / 2
    have hr0 : 0 < r := half_pos hz_pos
    have hrz : r < ‖z‖ := half_lt_self hz_pos
    have hr1 : r < 1 := hrz.trans hz
    have hR0 : 0 < R := by dsimp [R]; linarith
    have hzR : ‖z‖ < R := by dsimp [R]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hrR : r ≤ R := (hrz.trans hzR).le
    have hnorm_r : discNorm (discX K - discC z) r = ‖z‖ := by
      rw [sub_eq_add_neg, add_comm]
      have h1 : discNorm (-discC z) r = ‖z‖ := by rw [discNorm_neg, discNorm_C _ hr0 hr1]
      have h2 : discNorm (discX K) r = r := discNorm_X hr0 hr1
      rw [discNorm_add_eq_left_of_lt hr0 hr1 (by rw [h1, h2]; exact hrz), h1]
    have hnorm_R : discNorm (discX K - discC z) R = R := by
      rw [sub_eq_add_neg]
      have h1 : discNorm (-discC z) R = ‖z‖ := by rw [discNorm_neg, discNorm_C _ hR0 hR1]
      have h2 : discNorm (discX K) R = R := discNorm_X hR0 hR1
      rw [discNorm_add_eq_left_of_lt hR0 hR1 (by rw [h1, h2]; exact hzR), h2]
    have hhr_pos : 0 < discNorm h r := discNorm_pos_of_ne_zero hh hr0 hr1
    have hratio_lt : ‖z‖ / R < 1 := (div_lt_one hR0).mpr hzR
    have hratio_nn : 0 ≤ ‖z‖ / R := div_nonneg hz_pos.le hR0.le
    have ht : Tendsto (fun M : ℕ ↦ (‖z‖ / R) ^ M * discNorm h R) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).mul_const
        (discNorm h R)
    obtain ⟨M, hM⟩ := (Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hhr_pos)))
    refine ⟨M, ?_⟩
    rintro ⟨q, hq⟩
    have hqr := congrArg (fun g ↦ discNorm g r) hq
    rw [discNorm_mul _ _ hr0 hr1, discNorm_pow _ _ hr0 hr1, hnorm_r] at hqr
    have hqR := congrArg (fun g ↦ discNorm g R) hq
    rw [discNorm_mul _ _ hR0 hR1, discNorm_pow _ _ hR0 hR1, hnorm_R] at hqR
    have hq_mono : discNorm q r ≤ discNorm q R := discNorm_mono q hr0 hrR hR1
    have hRM : R ^ M ≠ 0 := pow_ne_zero M hR0.ne'
    have hle : discNorm h r ≤ (‖z‖ / R) ^ M * discNorm h R := by
      calc discNorm h r = ‖z‖ ^ M * discNorm q r := hqr
        _ ≤ ‖z‖ ^ M * discNorm q R := mul_le_mul_of_nonneg_left hq_mono (pow_nonneg hz_pos.le M)
        _ = (‖z‖ / R) ^ M * (R ^ M * discNorm q R) := by
            rw [div_pow]; field_simp [hRM]
        _ = (‖z‖ / R) ^ M * discNorm h R := by rw [← hqR]
    exact (hM M le_rfl).not_ge hle

/-- Exact vanishing multiplicity `rootOrd hz h : ℕ` of a nonzero `h ∈ OpenUnitDiscSeries K` at
`z ∈ K` (`‖z‖ < 1`), defined as `(Nat.find (exists_not_pow_sub_discC_dvd hh hz)) - 1`. -/
def rootOrd {h : OpenUnitDiscSeries K} (hh : h ≠ 0) {z : K} (hz : ‖z‖ < 1) : ℕ :=
  letI := Classical.decPred fun n : ℕ ↦ ¬ ((discX K - discC z) ^ n ∣ h)
  Nat.find (exists_not_pow_sub_discC_dvd hh hz) - 1

theorem rootOrd_factor {h : OpenUnitDiscSeries K} (hh : h ≠ 0)
    {z : K} (hz : ‖z‖ < 1) :
    ∃ q : OpenUnitDiscSeries K,
      h = (discX K - discC z) ^ rootOrd hh hz * q ∧ evalDiscHom hz q ≠ 0 := by
  let _ := Classical.decPred fun n : ℕ ↦ ¬ ((discX K - discC z) ^ n ∣ h)
  let hex := exists_not_pow_sub_discC_dvd hh hz
  let N := Nat.find hex
  have hN_not : ¬ ((discX K - discC z) ^ N ∣ h) := Nat.find_spec hex
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    exact hN_not (by rw [hN0, pow_zero]; exact one_dvd h)
  let r₀ := rootOrd hh hz
  have hr₀_def : r₀ = N - 1 := rfl
  have hord_eq : r₀ + 1 = N := by omega
  have hdvd : (discX K - discC z) ^ r₀ ∣ h := by
    have hlt : r₀ < N := by omega
    exact not_not.mp (Nat.find_min hex hlt)
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, hq, fun hq0 ↦ ?_⟩
  obtain ⟨q', rfl⟩ := (dvd_sub_discC_iff_evalDiscHom_eq_zero q hz).mpr hq0
  apply hN_not
  rw [← hord_eq, pow_succ]
  exact ⟨q', by rw [hq, mul_assoc]⟩

theorem rootOrd_eq_iff {h : OpenUnitDiscSeries K} (hh : h ≠ 0)
    {z : K} (hz : ‖z‖ < 1) (m : ℕ) :
    rootOrd hh hz = m ↔
      ∃ q : OpenUnitDiscSeries K, h = (discX K - discC z) ^ m * q ∧ evalDiscHom hz q ≠ 0 := by
  constructor
  · rintro rfl; exact rootOrd_factor hh hz
  · rintro ⟨q, hq, hq_ne⟩
    obtain ⟨q₀, hq₀, hq₀_ne⟩ := rootOrd_factor hh hz
    generalize hr₀ : rootOrd hh hz = r₀ at hq₀ ⊢
    have hlin_ne : discX K - discC z ≠ 0 := by
      intro h0
      have hc1 := congrArg (fun g : OpenUnitDiscSeries K ↦ coeff 1 (g : K⟦X⟧)) h0
      change coeff 1 (X - C z : K⟦X⟧) = 0 at hc1
      simp at hc1
    rcases lt_trichotomy r₀ m with hlt | heq | hgt
    · exfalso
      have hpow_eq : (discX K - discC z) ^ m =
          (discX K - discC z) ^ r₀ * (discX K - discC z) ^ (m - r₀) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      have heq_mul : (discX K - discC z) ^ r₀ * q₀ =
          (discX K - discC z) ^ r₀ * ((discX K - discC z) ^ (m - r₀) * q) := by
        rw [← hq₀, hq, hpow_eq, mul_assoc]
      have hq₀_eq := mul_left_cancel₀ (pow_ne_zero _ hlin_ne) heq_mul
      have hk_pos : 0 < m - r₀ := Nat.sub_pos_of_lt hlt
      have hev := congrArg (evalDiscHom hz) hq₀_eq
      rw [map_mul, map_pow, map_sub, evalDiscHom_X, evalDiscHom_C, sub_self,
        zero_pow hk_pos.ne', zero_mul] at hev
      exact hq₀_ne hev
    · exact heq
    · exfalso
      have hpow_eq : (discX K - discC z) ^ r₀ =
          (discX K - discC z) ^ m * (discX K - discC z) ^ (r₀ - m) := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le]
      have heq_mul : (discX K - discC z) ^ m * q =
          (discX K - discC z) ^ m * ((discX K - discC z) ^ (r₀ - m) * q₀) := by
        rw [← hq, hq₀, hpow_eq, mul_assoc]
      have hq_eq := mul_left_cancel₀ (pow_ne_zero _ hlin_ne) heq_mul
      have hk_pos : 0 < r₀ - m := Nat.sub_pos_of_lt hgt
      have hev := congrArg (evalDiscHom hz) hq_eq
      rw [map_mul, map_pow, map_sub, evalDiscHom_X, evalDiscHom_C, sub_self,
        zero_pow hk_pos.ne', zero_mul] at hev
      exact hq_ne hev

lemma rootOrd_eq_zero_iff {h : OpenUnitDiscSeries K} (hh : h ≠ 0)
    {z : K} (hz : ‖z‖ < 1) :
    rootOrd hh hz = 0 ↔ evalDiscHom hz h ≠ 0 := by
  rw [rootOrd_eq_iff hh hz 0]
  constructor
  · rintro ⟨q, hq, hq_ne⟩
    rw [pow_zero, one_mul] at hq
    rwa [hq]
  · intro hne
    exact ⟨h, (one_mul h).symm, hne⟩

theorem rootOrd_mul {h₁ h₂ : OpenUnitDiscSeries K}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) {z : K} (hz : ‖z‖ < 1) :
    rootOrd (mul_ne_zero hh₁ hh₂) hz = rootOrd hh₁ hz + rootOrd hh₂ hz := by
  obtain ⟨q₁, hq₁, hq₁_ne⟩ := rootOrd_factor hh₁ hz
  obtain ⟨q₂, hq₂, hq₂_ne⟩ := rootOrd_factor hh₂ hz
  generalize hr₁ : rootOrd hh₁ hz = r₁ at hq₁ ⊢
  generalize hr₂ : rootOrd hh₂ hz = r₂ at hq₂ ⊢
  refine (rootOrd_eq_iff (mul_ne_zero hh₁ hh₂) hz (r₁ + r₂)).mpr ⟨q₁ * q₂, ?_, ?_⟩
  · rw [hq₁, hq₂, pow_add]
    ring
  · rw [map_mul]
    exact mul_ne_zero hq₁_ne hq₂_ne

theorem rootOrd_pow {h : OpenUnitDiscSeries K} (hh : h ≠ 0)
    (m : ℕ) {z : K} (hz : ‖z‖ < 1) :
    rootOrd (pow_ne_zero m hh) hz = m * rootOrd hh hz := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    refine (rootOrd_eq_iff (pow_ne_zero 0 hh) hz 0).mpr ⟨1, by simp, ?_⟩
    rw [map_one]
    exact one_ne_zero
  | succ m ih =>
    have hm_ne : h ^ m ≠ 0 := pow_ne_zero m hh
    have hstep : rootOrd (pow_ne_zero (m + 1) hh) hz =
        rootOrd hm_ne hz + rootOrd hh hz := by
      have hmul_eq : rootOrd (mul_ne_zero hm_ne hh) hz = rootOrd hm_ne hz + rootOrd hh hz :=
        rootOrd_mul hm_ne hh hz
      have hpow_eq : h ^ (m + 1) = h ^ m * h := pow_succ h m
      have hlhs : rootOrd (pow_ne_zero (m + 1) hh) hz = rootOrd (mul_ne_zero hm_ne hh) hz := by
        congr 1
      exact hlhs.trans hmul_eq
    rw [hstep, ih, Nat.succ_mul]

omit [CompleteSpace K] in
lemma norm_mahlerPoint_lt_one {p : ℕ} (hp : 0 < p) {z : K} (hz : ‖z‖ < 1) :
    ‖(1 + z) ^ p - 1‖ < 1 := by
  have h1 : (1 + z) ^ p - 1 = z * ∑ j ∈ Finset.range p, (1 + z) ^ j := by
    have hg := geom_sum_mul (1 + z) p
    have hsub : (1 + z) - 1 = z := by ring
    rw [hsub] at hg
    rw [← hg, mul_comm]
  rw [h1, norm_mul]
  have h1z : ‖1 + z‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max 1 z).trans (by rw [norm_one]; exact max_le le_rfl hz.le)
  have hsum_le : ‖∑ j ∈ Finset.range p, (1 + z) ^ j‖ ≤ 1 := by
    clear h1
    induction p with
    | zero => simp
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [Finset.sum_range_succ]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (ih (Nat.pos_of_ne_zero hk0)) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1z))
  calc ‖z‖ * ‖∑ j ∈ Finset.range p, (1 + z) ^ j‖
      ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg z)
    _ = ‖z‖ := mul_one _
    _ < 1 := hz

/-- Evaluation of `mahlerSubstDisc K p f` at `z` (`‖z‖ < 1`) equals evaluation of `f` at
`(1 + z)^p - 1`. -/
theorem evalDiscHom_mahlerSubstDisc {p : ℕ} (hp : 0 < p) (f : OpenUnitDiscSeries K)
    {z : K} (hz : ‖z‖ < 1) :
    evalDiscHom hz (mahlerSubstDisc K p f) =
      evalDiscHom (norm_mahlerPoint_lt_one hp hz) f := by
  let w : K := (1 + z) ^ p - 1
  have hw : ‖w‖ < 1 := norm_mahlerPoint_lt_one hp hz
  let R : ℝ := (max ‖z‖ ‖w‖ + 1) / 2
  have hm1 : max ‖z‖ ‖w‖ < 1 := max_lt hz hw
  have hmR : max ‖z‖ ‖w‖ < R := by dsimp [R]; linarith
  have hzR : ‖z‖ < R := (le_max_left _ _).trans_lt hmR
  have hwR : ‖w‖ < R := (le_max_right _ _).trans_lt hmR
  have hR0 : 0 < R := (norm_nonneg z).trans_lt hzR
  have hR1 : R < 1 := by dsimp [R]; linarith
  apply eq_of_sub_eq_zero
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  have hratio_lt : ‖w‖ / R < 1 := (div_lt_one hR0).mpr hwR
  have hratio_nn : 0 ≤ ‖w‖ / R := div_nonneg (norm_nonneg w) hR0.le
  have ht : Tendsto (fun M : ℕ ↦ 2 * ((‖w‖ / R) ^ M * discNorm f R)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).mul_const
      (discNorm f R)).const_mul 2
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds ht fun M ↦ ?_
  have hsplit := disc_eq_head_add_X_pow_mul_tail f M
  have hmap_split := congrArg (mahlerSubstDisc K p) hsplit
  rw [map_add] at hmap_split
  have hev1 := congrArg (evalDiscHom hz) hmap_split
  have hev2 := congrArg (evalDiscHom hw) hsplit
  have hω_eval : evalDiscHom hz (mahlerSubstDisc K p (discX K)) = w := by
    rw [mahlerSubstDisc_X, map_sub, map_pow, map_add, map_one, evalDiscHom_X]
  have hhead_eq :
      evalDiscHom hz (mahlerSubstDisc K p
        (∑ n ∈ Finset.range M, discC (coeff n (f : K⟦X⟧)) * (discX K) ^ n)) =
      evalDiscHom hw (∑ n ∈ Finset.range M, discC (coeff n (f : K⟦X⟧)) * (discX K) ^ n) := by
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, mahlerSubstDisc_C, map_pow, map_mul, evalDiscHom_C, map_pow, hω_eval,
      map_mul, evalDiscHom_C, map_pow, evalDiscHom_X]
  rw [map_add, hhead_eq, map_mul, map_mul, map_pow, map_pow, hω_eval] at hev1
  rw [map_add, map_mul, map_pow, evalDiscHom_X] at hev2
  have hdiff :
      evalDiscHom hz (mahlerSubstDisc K p f) - evalDiscHom hw f =
        w ^ M * (evalDiscHom hz (mahlerSubstDisc K p (discTail f M)) -
          evalDiscHom hw (discTail f M)) := by
    rw [hev1, hev2]; ring
  rw [hdiff, norm_mul, norm_pow]
  have h1 : ‖evalDiscHom hz (mahlerSubstDisc K p (discTail f M))‖ ≤ (R ^ M)⁻¹ * discNorm f R :=
    (norm_evalDiscHom_le _ hz hR0 hR1 hzR.le).trans
      ((discNorm_mahlerSubstDisc_le p _ hR0 hR1).trans (discNorm_discTail_le f M hR0 hR1))
  have h2 : ‖evalDiscHom hw (discTail f M)‖ ≤ (R ^ M)⁻¹ * discNorm f R :=
    (norm_evalDiscHom_le _ hw hR0 hR1 hwR.le).trans (discNorm_discTail_le f M hR0 hR1)
  have hsub_le :
      ‖evalDiscHom hz (mahlerSubstDisc K p (discTail f M)) - evalDiscHom hw (discTail f M)‖ ≤
        2 * ((R ^ M)⁻¹ * discNorm f R) := by
    have hnorm := norm_sub_le (evalDiscHom hz (mahlerSubstDisc K p (discTail f M)))
      (evalDiscHom hw (discTail f M))
    linarith [h1, h2]
  have hRM : R ^ M ≠ 0 := pow_ne_zero M hR0.ne'
  calc ‖w‖ ^ M * ‖evalDiscHom hz (mahlerSubstDisc K p (discTail f M)) - evalDiscHom hw (discTail f M)‖
      ≤ ‖w‖ ^ M * (2 * ((R ^ M)⁻¹ * discNorm f R)) :=
        mul_le_mul_of_nonneg_left hsub_le (pow_nonneg (norm_nonneg w) M)
    _ = 2 * ((‖w‖ / R) ^ M * discNorm f R) := by
        have hdivM : (‖w‖ / R) ^ M = ‖w‖ ^ M * (R ^ M)⁻¹ := by
          rw [div_eq_mul_inv, mul_pow, inv_pow]
        rw [hdivM]; ring

/-- Mahler pullback of `rootOrd` at any `z` with `‖z‖ < 1` and `1 + z ≠ 0`:
`rootOrd (mahlerSubstDisc K p h) z = rootOrd h ((1 + z)^p - 1)`. -/
theorem rootOrd_mahlerSubstDisc [CharZero K]
    {p : ℕ} (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {h : OpenUnitDiscSeries K} (hh : h ≠ 0) {z : K} (hz : ‖z‖ < 1) (hz1 : 1 + z ≠ 0) :
    have hmh : mahlerSubstDisc K p h ≠ 0 := fun h0 ↦
      hh (mahlerSubstDisc_injective hp hp_norm (h0.trans (map_zero _).symm))
    rootOrd hmh hz = rootOrd hh (norm_mahlerPoint_lt_one hp.pos hz) := by
  intro hmh
  let hw := norm_mahlerPoint_lt_one hp.pos hz
  obtain ⟨q, hq, hq_ne⟩ := rootOrd_factor hh hw
  let m := rootOrd hh hw
  let Qz : OpenUnitDiscSeries K :=
    ∑ j ∈ Finset.range p, (1 + discX K) ^ j * discC ((1 + z) ^ (p - 1 - j))
  have hfac_lin :
      mahlerSubstDisc K p (discX K - discC ((1 + z) ^ p - 1)) =
        (discX K - discC z) * Qz := by
    rw [map_sub, mahlerSubstDisc_X, mahlerSubstDisc_C]
    have hsub1 : ((1 + discX K) ^ p - 1) - discC ((1 + z) ^ p - 1) =
        (1 + discX K) ^ p - (discC (1 + z)) ^ p := by
      unfold discC
      rw [← map_pow, map_sub, map_one]
      ring
    rw [hsub1]
    have hgeom := geom_sum₂_mul (1 + discX K) (discC (1 + z)) p
    have hbase : (1 + discX K) - discC (1 + z) = discX K - discC z := by
      unfold discC
      rw [map_add, map_one]
      ring
    rw [hbase] at hgeom
    rw [← hgeom, mul_comm]
    congr 1
    unfold Qz
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold discC
    rw [map_pow]
  have hQz_eval : evalDiscHom hz Qz = (p : K) * (1 + z) ^ (p - 1) := by
    unfold Qz
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range p,
        evalDiscHom hz ((1 + discX K) ^ j * discC ((1 + z) ^ (p - 1 - j))) =
          (1 + z) ^ (p - 1) := by
      intro j hj
      have hjp : j ≤ p - 1 := by have := Finset.mem_range.mp hj; omega
      rw [map_mul, map_pow, map_add, map_one, evalDiscHom_X, evalDiscHom_C, ← pow_add,
        Nat.add_sub_of_le hjp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hQz_ne : evalDiscHom hz Qz ≠ 0 := by
    rw [hQz_eval]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (pow_ne_zero _ hz1)
  have hmap_hq := congrArg (mahlerSubstDisc K p) hq
  rw [map_mul, map_pow, hfac_lin, mul_pow, mul_assoc] at hmap_hq
  refine (rootOrd_eq_iff hmh hz m).mpr ⟨Qz ^ m * mahlerSubstDisc K p q, hmap_hq, ?_⟩
  rw [map_mul, map_pow, evalDiscHom_mahlerSubstDisc hp.pos q hz]
  exact mul_ne_zero (pow_ne_zero m hQz_ne) hq_ne

end RootDivisionAndMultiplicity

section MultiplicativeMahlerObstruction

open TruthMines.SprungChromaticConjectures
open scoped Classical

private lemma eq_of_monic_of_dvd_of_natDegree_le {F : Type*} [Field F]
    {P Q : Polynomial F} (hP : P.Monic) (hQ : Q.Monic) (hdvd : P ∣ Q)
    (hdeg : Q.natDegree ≤ P.natDegree) :
    P = Q := by
  obtain ⟨R, rfl⟩ := hdvd
  have hR0 : R ≠ 0 := fun h0 ↦ hQ.ne_zero (by simp [h0])
  have hdegR : R.natDegree = 0 := by
    have hm := Polynomial.natDegree_mul hP.ne_zero hR0
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdegR] at hQ ⊢
  have hlead : (P * Polynomial.C (R.coeff 0)).leadingCoeff = 1 := hQ
  rw [Polynomial.leadingCoeff_mul, hP.leadingCoeff, one_mul, Polynomial.leadingCoeff_C] at hlead
  rw [hlead, map_one, mul_one]

/-- Set of shifted primitive `p^{m+1}`-th roots of unity `ζ - 1 ∈ ℂ_[p]`. -/
def primRootSet (p m : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) : Finset ℂ_[p] :=
  ((Finset.univ : Finset (ZMod (p ^ (m + 1)))).filter IsUnit).image
    (fun v ↦ ι (ZMod.stdAddChar v) - 1)

lemma mem_primRootSet_isPrimitiveRoot {p m : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {z : ℂ_[p]} (hz : z ∈ primRootSet p m ι) :
    IsPrimitiveRoot (1 + z) (p ^ (m + 1)) := by
  obtain ⟨v, hv_mem, rfl⟩ := Finset.mem_image.mp hz
  have hv : IsUnit v := (Finset.mem_filter.mp hv_mem).2
  have h1 : 1 + (ι (ZMod.stdAddChar v) - 1) = ι (ZMod.stdAddChar v) := by ring
  rw [h1]
  exact (FrickeInterpolation.root_char v hv).map_of_injective ι.injective

lemma mem_primRootSet_norm_lt_one {p m : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {z : ℂ_[p]} (hz : z ∈ primRootSet p m ι) :
    ‖z‖ < 1 := by
  have hprim := mem_primRootSet_isPrimitiveRoot ι hz
  have hsub : (1 + z) - 1 = z := by ring
  rw [← hsub]
  exact SignedReciprocity.root_small hprim.pow_eq_one

lemma mem_primRootSet_one_add_ne_zero {p m : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {z : ℂ_[p]} (hz : z ∈ primRootSet p m ι) :
    1 + z ≠ 0 := by
  have hprim := mem_primRootSet_isPrimitiveRoot ι hz
  intro h0
  have hp1 := hprim.pow_eq_one
  rw [h0, zero_pow (pow_ne_zero (m + 1) (Fact.out : p.Prime).ne_zero)] at hp1
  exact zero_ne_one hp1

lemma primRootSet_disjoint {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (primRootSet p m₁ ι) (primRootSet p m₂ ι) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have hp : p.Prime := Fact.out
  have h1 := (IsPrimitiveRoot.iff_orderOf.mp (mem_primRootSet_isPrimitiveRoot ι hz₁)).symm
  have h2 := IsPrimitiveRoot.iff_orderOf.mp (mem_primRootSet_isPrimitiveRoot ι hz₂)
  have heq : p ^ (m₁ + 1) = p ^ (m₂ + 1) := h1.trans h2
  have hm := Nat.pow_right_injective hp.one_lt heq
  omega

lemma card_primRootSet (p m : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    (primRootSet p m ι).card = p ^ m * (p - 1) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.ne_zero⟩
  unfold primRootSet
  have hinj : Function.Injective (fun v : ZMod (p ^ (m + 1)) ↦ ι (ZMod.stdAddChar v) - 1) := by
    intro v₁ v₂ h
    exact ZMod.injective_stdAddChar (ι.injective (sub_left_inj.mp h))
  rw [Finset.card_image_of_injective _ hinj]
  let sU := (Finset.univ : Finset (ZMod (p ^ (m + 1)))).filter IsUnit
  let e : ↥sU ≃ (ZMod (p ^ (m + 1)))ˣ :=
    { toFun := fun x ↦ (Finset.mem_filter.mp x.2).2.unit
      invFun := fun u ↦ ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun u ↦ by ext; simp }
  have hcard : sU.card = Fintype.card (ZMod (p ^ (m + 1)))ˣ := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr e
  change sU.card = _
  rw [hcard, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (Nat.succ_pos m),
    Nat.succ_sub_one]

/-- Exact linear factorization of `phiStepDisc p m` over `OpenUnitDiscSeries ℂ_[p]`. -/
theorem phiStepDisc_eq_prod_primRootSet (p m : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    phiStepDisc (K := ℂ_[p]) p m =
      ∏ z ∈ primRootSet p m ι, (discX ℂ_[p] - discC z) := by
  classical
  have hp : p.Prime := Fact.out
  let P : Polynomial ℂ_[p] :=
    ∑ h ∈ Finset.range p, (Polynomial.X + 1 : Polynomial ℂ_[p]) ^ (p ^ m * h)
  let Q : Polynomial ℂ_[p] :=
    ∏ z ∈ primRootSet p m ι, (Polynomial.X - Polynomial.C z)
  have hX1_monic : (Polynomial.X + 1 : Polynomial ℂ_[p]).Monic :=
    Polynomial.monic_X_add_C (1 : ℂ_[p])
  have hX1_deg : (Polynomial.X + 1 : Polynomial ℂ_[p]).natDegree = 1 :=
    Polynomial.natDegree_X_add_C (1 : ℂ_[p])
  have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_lt.le).symm
  have hP_split :
      P = (∑ h ∈ Finset.range (p - 1), (Polynomial.X + 1) ^ (p ^ m * h)) +
        (Polynomial.X + 1) ^ (p ^ m * (p - 1)) := by
    have hgen : ∀ k : ℕ, k = (p - 1) + 1 →
        (∑ h ∈ Finset.range k, (Polynomial.X + 1 : Polynomial ℂ_[p]) ^ (p ^ m * h)) =
          (∑ h ∈ Finset.range (p - 1), (Polynomial.X + 1) ^ (p ^ m * h)) +
            (Polynomial.X + 1) ^ (p ^ m * (p - 1)) := by
      rintro _ rfl; exact Finset.sum_range_succ _ (p - 1)
    exact hgen p hp_eq
  have htop_monic : ((Polynomial.X + 1 : Polynomial ℂ_[p]) ^ (p ^ m * (p - 1))).Monic :=
    hX1_monic.pow _
  have htop_deg :
      ((Polynomial.X + 1 : Polynomial ℂ_[p]) ^ (p ^ m * (p - 1))).natDegree =
        p ^ m * (p - 1) := by
    rw [Polynomial.natDegree_pow, hX1_deg, mul_one]
  have hlow_lt :
      (∑ h ∈ Finset.range (p - 1),
        (Polynomial.X + 1 : Polynomial ℂ_[p]) ^ (p ^ m * h)).natDegree <
        ((Polynomial.X + 1 : Polynomial ℂ_[p]) ^ (p ^ m * (p - 1))).natDegree := by
    rw [htop_deg]
    have hpos : 0 < p ^ m * (p - 1) :=
      Nat.mul_pos (pow_pos hp.pos m) (Nat.sub_pos_of_lt hp.one_lt)
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hpos, fun h hh ↦ ?_⟩
    dsimp [Function.comp_def]
    rw [Polynomial.natDegree_pow, hX1_deg, mul_one]
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hh) (pow_pos hp.pos m)
  have hP_monic : P.Monic := by
    rw [hP_split, add_comm]
    exact htop_monic.add_of_left (Polynomial.degree_lt_degree hlow_lt)
  have hP_deg : P.natDegree = p ^ m * (p - 1) := by
    rw [hP_split, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlow_lt, htop_deg]
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C z
  have hQ_deg : Q.natDegree = p ^ m * (p - 1) := by
    dsimp [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun z _ ↦ Polynomial.monic_X_sub_C z]
    simp [card_primRootSet p m ι]
  have hP_root : ∀ z ∈ primRootSet p m ι, P.eval z = 0 := by
    intro z hz
    have hprim := mem_primRootSet_isPrimitiveRoot ι hz
    dsimp [P]
    rw [Polynomial.eval_finsetSum]
    have hsimp :
        (∑ x ∈ Finset.range p, ((Polynomial.X + 1 : Polynomial ℂ_[p]) ^ (p ^ m * x)).eval z) =
          ∑ x ∈ Finset.range p, ((1 + z) ^ (p ^ m)) ^ x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        add_comm z 1, pow_mul]
    rw [hsimp]
    have hgeom := geom_sum_mul ((1 + z) ^ (p ^ m)) p
    rw [← pow_mul, ← pow_succ, hprim.pow_eq_one, sub_self] at hgeom
    have hne1 : (1 + z) ^ (p ^ m) - 1 ≠ 0 :=
      sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt (pow_ne_zero m hp.ne_zero)
        (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self m)))
    exact (mul_eq_zero.mp hgeom).resolve_right hne1
  have hQP_dvd : Q ∣ P := by
    dsimp [Q]
    have hgen : ∀ S : Finset ℂ_[p], (∀ z ∈ S, P.eval z = 0) →
        (∏ z ∈ S, (Polynomial.X - Polynomial.C z)) ∣ P := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hroots
        obtain ⟨R, hR⟩ := ih fun z hz ↦ hroots z (Finset.mem_insert_of_mem hz)
        have ha0 := hroots a (Finset.mem_insert_self a s)
        rw [hR, Polynomial.eval_mul, Polynomial.eval_prod] at ha0
        have hprod_ne : (∏ x ∈ s, (Polynomial.X - Polynomial.C x).eval a) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun x hx ↦ ?_
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact sub_ne_zero.mpr fun hax ↦ ha (hax ▸ hx)
        have hRa : R.IsRoot a := (mul_eq_zero.mp ha0).resolve_left hprod_ne
        obtain ⟨R', rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hRa
        rw [Finset.prod_insert ha, hR]
        exact ⟨R', by ring⟩
    exact hgen (primRootSet p m ι) hP_root
  have hQP_eq : Q = P :=
    eq_of_monic_of_dvd_of_natDegree_le hQ_monic hP_monic hQP_dvd (by rw [hP_deg, hQ_deg])
  have haeval := congrArg (Polynomial.aeval (discX ℂ_[p])) hQP_eq.symm
  have hlhs : Polynomial.aeval (discX ℂ_[p]) P = phiStepDisc (K := ℂ_[p]) p m := by
    dsimp [P, phiStepDisc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [map_pow, map_add, Polynomial.aeval_X, map_one, add_comm]
  have hrhs : Polynomial.aeval (discX ℂ_[p]) Q =
      ∏ z ∈ primRootSet p m ι, (discX ℂ_[p] - discC z) := by
    dsimp [Q]
    rw [map_prod]
    refine Finset.prod_congr rfl fun z _ ↦ ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    rfl
  rwa [hlhs, hrhs] at haeval

lemma phiStepDisc_ne_zero {p : ℕ} [Fact p.Prime] (m : ℕ) :
    phiStepDisc (K := ℂ_[p]) p m ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  have hz0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
  have hev := congrArg (evalDiscHom hz0) h0
  rw [map_zero] at hev
  unfold phiStepDisc at hev
  rw [map_sum] at hev
  have hterm : ∀ h ∈ Finset.range p,
      evalDiscHom hz0 ((1 + discX ℂ_[p]) ^ (p ^ m * h)) = (1 : ℂ_[p]) := by
    intro h _
    rw [map_pow, map_add, map_one, evalDiscHom_X, add_zero, one_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hev
  exact (Nat.cast_ne_zero.mpr hp.ne_zero) hev

lemma rootOrd_phiStepDisc_primRootSet {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (m n : ℕ) {z : ℂ_[p]} (hz : z ∈ primRootSet p n ι) :
    rootOrd (phiStepDisc_ne_zero (p := p) m) (mem_primRootSet_norm_lt_one ι hz) =
      if m = n then 1 else 0 := by
  classical
  let hzn := mem_primRootSet_norm_lt_one ι hz
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl]
    refine (rootOrd_eq_iff (phiStepDisc_ne_zero (p := p) m) hzn 1).mpr ?_
    refine ⟨∏ w ∈ (primRootSet p m ι).erase z, (discX ℂ_[p] - discC w), ?_, ?_⟩
    · rw [pow_one, phiStepDisc_eq_prod_primRootSet p m ι,
        ← Finset.mul_prod_erase _ _ hz]
    · rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun w hw ↦ ?_
      rw [map_sub, evalDiscHom_X, evalDiscHom_C]
      exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hw).1)
  · rw [ite_eq_right hmn]
    refine (rootOrd_eq_zero_iff (phiStepDisc_ne_zero (p := p) m) hzn).mpr ?_
    rw [phiStepDisc_eq_prod_primRootSet p m ι, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun w hw ↦ ?_
    rw [map_sub, evalDiscHom_X, evalDiscHom_C]
    refine sub_ne_zero.mpr fun hzw ↦ ?_
    exact Finset.disjoint_left.mp (primRootSet_disjoint ι (Ne.symm hmn)) hz (hzw ▸ hw)

/-- If a nonzero bounded power series `h ∈ BoundedPowerSeries ℂ_[p]` vanishes on `primRootSet` at
every parity-2 level `2 * k + ε`, we obtain a contradiction against Gauss's Lemma at
`mahlerRadius p (2 * K + ε)`. -/
lemma not_bounded_vanish_all_parity_primRoots {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (h : BoundedPowerSeries ℂ_[p]) (hh : h ≠ 0) (ε : ℕ)
    (hvan : ∀ k : ℕ, ∀ z (hz : z ∈ primRootSet p (2 * k + ε) ι),
      evalDiscHom (mem_primRootSet_norm_lt_one ι hz) (boundedToOpenDiscAlgHom ℂ_[p] h) = 0) :
    False := by
  classical
  have hp : p.Prime := Fact.out
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := padicComplex_norm_p p
  let hd : OpenUnitDiscSeries ℂ_[p] := boundedToOpenDiscAlgHom ℂ_[p] h
  have hhd : hd ≠ 0 := fun h0 ↦
    hh (boundedToOpenDiscAlgHom_injective ℂ_[p] (h0.trans (map_zero _).symm))
  have hz0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
  obtain ⟨h₀, hh₀_fac, hh₀_ne0⟩ := rootOrd_factor hhd hz0
  let d₀ := rootOrd hhd hz0
  have hh₀_eq : hd = (discX ℂ_[p]) ^ d₀ * h₀ := by
    simpa [discC_zero] using hh₀_fac
  obtain ⟨B, hB⟩ := h.2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨hinv0, hinvlt, hθ1⟩ := mahlerBaseTheta_bounds hp
  have hθ0 : 0 < mahlerBaseTheta p := hinv0.trans hinvlt
  let B₀ : ℝ := (mahlerBaseTheta p ^ d₀)⁻¹ * B
  have hh₀_bdd : ∀ m : ℕ, discNorm h₀ (mahlerRadius p m) ≤ B₀ := by
    intro m
    obtain ⟨hr0, hθ_le, hr1⟩ := mahlerRadius_bounds hp m
    have hd_le : discNorm hd (mahlerRadius p m) ≤ B :=
      (discNorm_le_iff hd hr0 hr1 hB0).mpr fun n ↦
        calc ‖coeff n (hd : ℂ_[p]⟦X⟧)‖ * (mahlerRadius p m) ^ n
            ≤ B * 1 := mul_le_mul (hB n) (pow_le_one₀ hr0.le hr1.le)
              (pow_nonneg hr0.le n) hB0
          _ = B := mul_one B
    have hmul := congrArg (fun g ↦ discNorm g (mahlerRadius p m)) hh₀_eq
    rw [discNorm_mul _ _ hr0 hr1, discNorm_pow _ _ hr0 hr1, discNorm_X hr0 hr1] at hmul
    have hr_pow_ge : (mahlerBaseTheta p) ^ d₀ ≤ (mahlerRadius p m) ^ d₀ :=
      pow_le_pow_left₀ hθ0.le hθ_le d₀
    have hθd_pos : 0 < (mahlerBaseTheta p) ^ d₀ := pow_pos hθ0 d₀
    rw [le_inv_mul_iff₀ hθd_pos]
    calc (mahlerBaseTheta p) ^ d₀ * discNorm h₀ (mahlerRadius p m)
        ≤ (mahlerRadius p m) ^ d₀ * discNorm h₀ (mahlerRadius p m) :=
          mul_le_mul_of_nonneg_right hr_pow_ge (discNorm_nonneg h₀ hr0 hr1)
      _ = discNorm hd (mahlerRadius p m) := hmul.symm
      _ ≤ B := hd_le
  have hh₀_van : ∀ k : ℕ, ∀ z (hz : z ∈ primRootSet p (2 * k + ε) ι),
      evalDiscHom (mem_primRootSet_norm_lt_one ι hz) h₀ = 0 := by
    intro k z hz
    have hv := hvan k z hz
    change evalDiscHom _ hd = 0 at hv
    rw [hh₀_eq, map_mul, map_pow, evalDiscHom_X] at hv
    have hz_ne0 : z ≠ 0 := by
      intro h0
      have hprim := mem_primRootSet_isPrimitiveRoot ι hz
      rw [h0, add_zero] at hprim
      exact hprim.ne_one (by exact one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)) rfl
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero d₀ hz_ne0)
  have hdvd_prod : ∀ K₀ : ℕ,
      (∏ k ∈ Finset.range K₀, phiStepDisc (K := ℂ_[p]) p (2 * k + ε)) ∣ h₀ := by
    intro K₀
    let U : Finset ℂ_[p] := (Finset.range K₀).biUnion (fun k ↦ primRootSet p (2 * k + ε) ι)
    have hU_lt : ∀ z ∈ U, ‖z‖ < 1 := by
      intro z hz
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
      exact mem_primRootSet_norm_lt_one ι hk
    have hU_van : ∀ z (hz : z ∈ U), evalDiscHom (hU_lt z hz) h₀ = 0 := by
      intro z hz
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
      exact hh₀_van k z hk
    have hdvdU := prod_sub_discC_dvd_of_forall_eval_zero U hU_lt h₀ hU_van
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range K₀) : Set ℕ)
        (fun k ↦ primRootSet p (2 * k + ε) ι) := by
      intro k₁ _ k₂ _ hne
      exact primRootSet_disjoint ι (by omega)
    rw [Finset.prod_biUnion hdisj] at hdvdU
    have hprod_eq :
        (∏ k ∈ Finset.range K₀, ∏ z ∈ primRootSet p (2 * k + ε) ι, (discX ℂ_[p] - discC z)) =
          ∏ k ∈ Finset.range K₀, phiStepDisc (K := ℂ_[p]) p (2 * k + ε) :=
      Finset.prod_congr rfl fun k _ ↦ (phiStepDisc_eq_prod_primRootSet p (2 * k + ε) ι).symm
    rwa [hprod_eq] at hdvdU
  have hc0_pos : 0 < ‖evalDiscHom hz0 h₀‖ := norm_pos_iff.mpr hh₀_ne0
  have hp1_real : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt (B₀ / (mahlerBaseTheta p * ‖evalDiscHom hz0 h₀‖))
    hp1_real
  obtain ⟨q, hq⟩ := hdvd_prod K₀
  have hev0 := congrArg (evalDiscHom hz0) hq
  rw [map_mul, map_prod] at hev0
  have hphi0 : ∀ k ∈ Finset.range K₀,
      evalDiscHom hz0 (phiStepDisc (K := ℂ_[p]) p (2 * k + ε)) = (p : ℂ_[p]) := by
    intro k _
    unfold phiStepDisc
    rw [map_sum]
    have ht : ∀ j ∈ Finset.range p,
        evalDiscHom hz0 ((1 + discX ℂ_[p]) ^ (p ^ (2 * k + ε) * j)) = (1 : ℂ_[p]) := by
      intro j _; rw [map_pow, map_add, map_one, evalDiscHom_X, add_zero, one_pow]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [Finset.prod_congr rfl hphi0, Finset.prod_const, Finset.card_range] at hev0
  have hq0_norm : ‖evalDiscHom hz0 q‖ = (p : ℝ) ^ K₀ * ‖evalDiscHom hz0 h₀‖ := by
    have hn := congrArg norm hev0
    rw [norm_mul, norm_pow, hp_norm, inv_pow] at hn
    have hpK_pos : 0 < (p : ℝ) ^ K₀ := pow_pos (by positivity) K₀
    linarith [
      show (p : ℝ) ^ K₀ * ‖evalDiscHom hz0 h₀‖ = ‖evalDiscHom hz0 q‖ by
        rw [hn]; field_simp [hpK_pos.ne']]
  obtain ⟨hr0, _, hr1⟩ := mahlerRadius_bounds hp (2 * K₀ + ε)
  have hq_ge : (p : ℝ) ^ K₀ * ‖evalDiscHom hz0 h₀‖ ≤ discNorm q (mahlerRadius p (2 * K₀ + ε)) := by
    rw [← hq0_norm, evalDiscHom_zero_eq_coeff_zero]
    simpa using coeff_norm_mul_pow_le_discNorm q hr0 hr1 0
  have hP_ge := prod_discNorm_phiStepDisc_parity_ge_theta (K := ℂ_[p]) hp hp_norm K₀ ε
  rw [← discNorm_prod _ _ hr0 hr1] at hP_ge
  have hh₀_ge : mahlerBaseTheta p * ((p : ℝ) ^ K₀ * ‖evalDiscHom hz0 h₀‖) ≤ B₀ := by
    calc mahlerBaseTheta p * ((p : ℝ) ^ K₀ * ‖evalDiscHom hz0 h₀‖)
        ≤ discNorm (∏ k ∈ Finset.range K₀, phiStepDisc (K := ℂ_[p]) p (2 * k + ε))
            (mahlerRadius p (2 * K₀ + ε)) *
          discNorm q (mahlerRadius p (2 * K₀ + ε)) :=
          mul_le_mul hP_ge hq_ge (by positivity) (discNorm_nonneg _ hr0 hr1)
      _ = discNorm h₀ (mahlerRadius p (2 * K₀ + ε)) := (discNorm_mul _ _ hr0 hr1).symm.trans
          (congrArg (fun g ↦ discNorm g _) hq.symm)
      _ ≤ B₀ := hh₀_bdd (2 * K₀ + ε)
  have hlt_B₀ : B₀ < mahlerBaseTheta p * ((p : ℝ) ^ K₀ * ‖evalDiscHom hz0 h₀‖) := by
    have hdenom_pos : 0 < mahlerBaseTheta p * ‖evalDiscHom hz0 h₀‖ := mul_pos hθ0 hc0_pos
    have h1 := (div_lt_iff₀ hdenom_pos).mp hK₀
    linarith
  exact hlt_B₀.not_ge hh₀_ge

lemma prod_discNorm_phiStepDisc_odd_at_even_ge_theta {K : Type*} [NormedField K]
    [IsUltrametricDist K] {p : ℕ} (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (k : ℕ) :
    mahlerBaseTheta p ≤
      ∏ j ∈ Finset.range k,
        discNorm (phiStepDisc (K := K) p (2 * j + 1)) (mahlerRadius p (2 * k)) := by
  let M := 2 * k
  have hstep : ∀ j < k,
      mahlerRadius p (M - 2 * (j + 1)) / mahlerRadius p (M - 2 * j) ≤
        discNorm (phiStepDisc (K := K) p (2 * j + 1)) (mahlerRadius p M) := by
    intro j hj
    have hlt : 2 * j + 1 < M := by dsimp [M]; omega
    rw [discNorm_phiStepDisc_mahlerRadius hp hp_norm hlt]
    have hidx1 : M - (2 * j + 1 + 1) = M - 2 * (j + 1) := by dsimp [M]; omega
    have hidx2 : M - 2 * j = (M - (2 * j + 1)) + 1 := by dsimp [M]; omega
    rw [hidx1]
    obtain ⟨hnum0, _, _⟩ := mahlerRadius_bounds hp (M - 2 * (j + 1))
    obtain ⟨hden0, _, _⟩ := mahlerRadius_bounds hp (M - (2 * j + 1))
    refine div_le_div_of_nonneg_left hnum0.le hden0 ?_
    rw [hidx2]
    exact mahlerRadius_le_succ hp _
  have htele : ∀ i ≤ k,
      mahlerRadius p (M - 2 * i) / mahlerRadius p M ≤
        ∏ j ∈ Finset.range i,
          discNorm (phiStepDisc (K := K) p (2 * j + 1)) (mahlerRadius p M) := by
    intro i hi
    induction i with
    | zero =>
      simp only [Nat.mul_zero, Nat.sub_zero, Finset.range_zero, Finset.prod_empty]
      obtain ⟨h0, _, _⟩ := mahlerRadius_bounds hp M
      rw [div_self h0.ne']
    | succ i ih =>
      rw [Finset.prod_range_succ]
      have hi' : i < k := Nat.lt_of_succ_le hi
      obtain ⟨hr_mid, _, _⟩ := mahlerRadius_bounds hp (M - 2 * i)
      obtain ⟨hr_top, _, _⟩ := mahlerRadius_bounds hp M
      calc mahlerRadius p (M - 2 * (i + 1)) / mahlerRadius p M
          = (mahlerRadius p (M - 2 * i) / mahlerRadius p M) *
              (mahlerRadius p (M - 2 * (i + 1)) / mahlerRadius p (M - 2 * i)) := by
            field_simp [hr_mid.ne', hr_top.ne']
        _ ≤ _ := by
            obtain ⟨hr_nxt, _, _⟩ := mahlerRadius_bounds hp (M - 2 * (i + 1))
            exact mul_le_mul (ih hi'.le) (hstep i hi') (div_nonneg hr_nxt.le hr_mid.le)
              (Finset.prod_nonneg fun j _ ↦ by
                obtain ⟨hm0, _, hm1⟩ := mahlerRadius_bounds hp M
                exact discNorm_nonneg _ hm0 hm1)
  have hk := htele k le_rfl
  rw [show M - 2 * k = 0 by dsimp [M]; omega, mahlerRadius_zero] at hk
  obtain ⟨hden0, _, hden1⟩ := mahlerRadius_bounds hp M
  obtain ⟨hinv0, hinvlt, _⟩ := mahlerBaseTheta_bounds hp
  have hθ0 : 0 < mahlerBaseTheta p := hinv0.trans hinvlt
  calc mahlerBaseTheta p ≤ mahlerBaseTheta p / mahlerRadius p M := by
        rw [le_div_iff₀ hden0]; exact mul_le_of_le_one_right hθ0.le hden1.le
    _ ≤ _ := hk

/-- Positive-sum (`a + b > 0`) case of the multiplicative Mahler obstruction in
`OpenUnitDiscSeries ℂ_[p]`: no nonzero bounded `f, g` satisfy
`discC p^(a₂+b₂) * F₂^a₁ * F₁^b₁ * ψ(f) * g = discC p^(a₁+b₁) * F₂^a₂ * F₁^b₂ * f * ψ(g)`
when `a₂ + b₂ < a₁ + b₁`. -/
lemma not_bounded_mahler_mult_pos_sum {p : ℕ} [Fact p.Prime]
    (f g : BoundedPowerSeries ℂ_[p]) (hf : f ≠ 0) (hg : g ≠ 0)
    (a₁ a₂ b₁ b₂ : ℕ) (hsum_lt : a₂ + b₂ < a₁ + b₁)
    (heq :
      discC (p : ℂ_[p]) ^ (a₂ + b₂) *
        (phiStepDisc p 1) ^ a₁ * (phiStepDisc p 0) ^ b₁ *
        ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) *
        (boundedToOpenDiscAlgHom ℂ_[p] g) =
      discC (p : ℂ_[p]) ^ (a₁ + b₁) *
        (phiStepDisc p 1) ^ a₂ * (phiStepDisc p 0) ^ b₂ *
        (boundedToOpenDiscAlgHom ℂ_[p] f) *
        ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g))) :
    False := by
  have hp : p.Prime := Fact.out
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := padicComplex_norm_p p
  let φ := mahlerSubstDisc ℂ_[p] p
  let ψ : OpenUnitDiscSeries ℂ_[p] →+* OpenUnitDiscSeries ℂ_[p] :=
    φ.toRingHom.comp φ.toRingHom
  have hψ_coe : ∀ x : OpenUnitDiscSeries ℂ_[p], ((mahlerSubstDisc ℂ_[p] p)^[2] x) = ψ x :=
    fun _ ↦ rfl
  rw [hψ_coe, hψ_coe] at heq
  let fd := boundedToOpenDiscAlgHom ℂ_[p] f
  let gd := boundedToOpenDiscAlgHom ℂ_[p] g
  have hfd : fd ≠ 0 := fun h0 ↦
    hf (boundedToOpenDiscAlgHom_injective ℂ_[p] (h0.trans (map_zero _).symm))
  have hgd : gd ≠ 0 := fun h0 ↦
    hg (boundedToOpenDiscAlgHom_injective ℂ_[p] (h0.trans (map_zero _).symm))
  have hψ_inj : Function.Injective ψ :=
    (mahlerSubstDisc_injective hp hp_norm).comp (mahlerSubstDisc_injective hp hp_norm)
  let d : ℕ := (a₁ + b₁) - (a₂ + b₂)
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hsum_lt
  have hsum_add : a₁ + b₁ = (a₂ + b₂) + d := (Nat.add_sub_of_le hsum_lt.le).symm
  let U : OpenUnitDiscSeries ℂ_[p] := (phiStepDisc p 1) ^ a₁ * (phiStepDisc p 0) ^ b₁
  let V : OpenUnitDiscSeries ℂ_[p] := (phiStepDisc p 1) ^ a₂ * (phiStepDisc p 0) ^ b₂
  have hpC_ne : discC (p : ℂ_[p]) ≠ 0 := by
    intro h0
    have hz0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
    have hc := congrArg (evalDiscHom hz0) h0
    rw [evalDiscHom_C, map_zero] at hc
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hc
  have hstep1 : U * ψ fd * gd = discC (p : ℂ_[p]) ^ d * V * fd * ψ gd := by
    apply mul_left_cancel₀ (pow_ne_zero (a₂ + b₂) hpC_ne)
    have hpow_split : discC (p : ℂ_[p]) ^ (a₁ + b₁) =
        discC (p : ℂ_[p]) ^ (a₂ + b₂) * discC (p : ℂ_[p]) ^ d := by
      rw [hsum_add, pow_add]
    calc discC (p : ℂ_[p]) ^ (a₂ + b₂) * (U * ψ fd * gd)
        = discC (p : ℂ_[p]) ^ (a₂ + b₂) * (phiStepDisc p 1) ^ a₁ * (phiStepDisc p 0) ^ b₁ *
            ψ fd * gd := by dsimp [U]; ring
      _ = discC (p : ℂ_[p]) ^ (a₁ + b₁) * (phiStepDisc p 1) ^ a₂ * (phiStepDisc p 0) ^ b₂ *
            fd * ψ gd := heq
      _ = discC (p : ℂ_[p]) ^ (a₂ + b₂) * (discC (p : ℂ_[p]) ^ d * V * fd * ψ gd) := by
          rw [hpow_split]; dsimp [V]; ring
  let ψk (m : ℕ) : OpenUnitDiscSeries ℂ_[p] →+* OpenUnitDiscSeries ℂ_[p] :=
    Nat.rec (RingHom.id _) (fun _ ih ↦ ψ.comp ih) m
  have hψk_apply : ∀ m x, ψk m x = (⇑ψ)^[m] x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; change ψ (ψk m x) = (⇑ψ)^[m + 1] x; rw [ih, Function.iterate_succ_apply']
  have hψk_C : ∀ m (c : ℂ_[p]), ψk m (discC c) = discC c := by
    intro m c
    induction m with
    | zero => rfl
    | succ m ih =>
      change ψ (ψk m (discC c)) = discC c
      rw [ih]
      change φ (φ (discC c)) = discC c
      rw [mahlerSubstDisc_C, mahlerSubstDisc_C]
  have hψk_inj : ∀ m, Function.Injective (ψk m) := by
    intro m
    induction m with
    | zero => exact Function.injective_id
    | succ m ih => exact hψ_inj.comp ih
  have hiter_eq : ∀ k : ℕ,
      (∏ j ∈ Finset.range k, ψk j U) * ψk k fd * gd =
        discC (p : ℂ_[p]) ^ (d * k) * (∏ j ∈ Finset.range k, ψk j V) * fd * ψk k gd := by
    intro k
    induction k with
    | zero => simp [ψk]
    | succ k ih =>
      have hψk_step := congrArg (ψk k) hstep1
      simp only [map_mul, map_pow, hψk_C] at hψk_step
      have hsucc_fd : ψk k (ψ fd) = ψk (k + 1) fd := by
        rw [hψk_apply k (ψ fd), hψk_apply (k + 1) fd, Function.iterate_succ_apply]
      have hsucc_gd : ψk k (ψ gd) = ψk (k + 1) gd := by
        rw [hψk_apply k (ψ gd), hψk_apply (k + 1) gd, Function.iterate_succ_apply]
      rw [hsucc_fd, hsucc_gd] at hψk_step
      have hfk_ne : ψk k fd ≠ 0 := (map_ne_zero_iff _ (hψk_inj k)).mpr hfd
      have hgk_ne : ψk k gd ≠ 0 := (map_ne_zero_iff _ (hψk_inj k)).mpr hgd
      apply mul_left_cancel₀ (mul_ne_zero hfk_ne hgk_ne)
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.mul_succ, pow_add]
      calc (ψk k fd * ψk k gd) *
            (((∏ j ∈ Finset.range k, ψk j U) * ψk k U) * ψk (k + 1) fd * gd)
          = ((∏ j ∈ Finset.range k, ψk j U) * ψk k fd * gd) *
              (ψk k U * ψk (k + 1) fd * ψk k gd) := by ring
        _ = (discC (p : ℂ_[p]) ^ (d * k) * (∏ j ∈ Finset.range k, ψk j V) * fd * ψk k gd) *
              (discC (p : ℂ_[p]) ^ d * ψk k V * ψk k fd * ψk (k + 1) gd) := by
            rw [ih, hψk_step]
        _ = (ψk k fd * ψk k gd) *
              ((discC (p : ℂ_[p]) ^ (d * k) * discC (p : ℂ_[p]) ^ d) *
                ((∏ j ∈ Finset.range k, ψk j V) * ψk k V) * fd * ψk (k + 1) gd) := by ring
  have hψk_phi : ∀ j m : ℕ,
      ψk j (phiStepDisc (K := ℂ_[p]) p m) = phiStepDisc p (2 * j + m) := by
    intro j m
    induction j with
    | zero => simp [ψk]
    | succ j ih =>
      change φ (φ (ψk j (phiStepDisc p m))) = _
      rw [ih, mahlerSubstDisc_phiStepDisc, mahlerSubstDisc_phiStepDisc]
      congr 1; omega
  have hψk_iter2 : ∀ k (g₀ : OpenUnitDiscSeries ℂ_[p]),
      ψk k g₀ = (⇑φ)^[2 * k] g₀ := by
    intro k g₀
    induction k with
    | zero => rfl
    | succ k ih =>
      change φ (φ (ψk k g₀)) = (⇑φ)^[2 * (k + 1)] g₀
      rw [ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  obtain ⟨Bf, hBf⟩ := f.2
  have hBf0 : 0 ≤ Bf := (norm_nonneg _).trans (hBf 0)
  obtain ⟨hinv0, hinvlt, hθ1⟩ := mahlerBaseTheta_bounds hp
  have hθ0 : 0 < mahlerBaseTheta p := hinv0.trans hinvlt
  have hfd_θ : 0 < discNorm fd (mahlerBaseTheta p) := discNorm_pos_of_ne_zero hfd hθ0 hθ1
  have hgd_θ : 0 < discNorm gd (mahlerBaseTheta p) := discNorm_pos_of_ne_zero hgd hθ0 hθ1
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := hinvlt.trans hθ1
  have ht : Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k * Bf) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv0.le hp_inv_lt1).mul_const Bf
  have htarget_pos : 0 < (mahlerBaseTheta p) ^ (a₁ + b₁) * discNorm fd (mahlerBaseTheta p) :=
    mul_pos (pow_pos hθ0 _) hfd_θ
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds htarget_pos))
  let rk := mahlerRadius p (2 * k)
  obtain ⟨hrk0, hθ_le_rk, hrk1⟩ := mahlerRadius_bounds hp (2 * k)
  have hnorm_eq := congrArg (fun q ↦ discNorm q rk) (hiter_eq k)
  rw [discNorm_mul _ _ hrk0 hrk1, discNorm_mul _ _ hrk0 hrk1,
    discNorm_mul _ _ hrk0 hrk1, discNorm_mul _ _ hrk0 hrk1, discNorm_mul _ _ hrk0 hrk1] at hnorm_eq
  rw [hψk_iter2 k fd, hψk_iter2 k gd,
    discNorm_iterate_mahlerSubstDisc hp hp_norm fd (2 * k),
    discNorm_iterate_mahlerSubstDisc hp hp_norm gd (2 * k)] at hnorm_eq
  have hU_ge : (mahlerBaseTheta p) ^ (a₁ + b₁) ≤
      discNorm (∏ j ∈ Finset.range k, ψk j U) rk := by
    have hψU : ∀ j : ℕ, ψk j U =
        (phiStepDisc (K := ℂ_[p]) p (2 * j + 1)) ^ a₁ *
          (phiStepDisc (K := ℂ_[p]) p (2 * j)) ^ b₁ := by
      intro j
      dsimp only [U]
      rw [map_mul, map_pow, map_pow, hψk_phi j 1, hψk_phi j 0]
      simp
    have hrew : (∏ j ∈ Finset.range k, ψk j U) =
        (∏ j ∈ Finset.range k, phiStepDisc (K := ℂ_[p]) p (2 * j + 1)) ^ a₁ *
          (∏ j ∈ Finset.range k, phiStepDisc (K := ℂ_[p]) p (2 * j)) ^ b₁ := by
      simp_rw [hψU, Finset.prod_mul_distrib, Finset.prod_pow]
    rw [hrew, discNorm_mul _ _ hrk0 hrk1, discNorm_pow _ _ hrk0 hrk1,
      discNorm_pow _ _ hrk0 hrk1, discNorm_prod _ _ hrk0 hrk1,
      discNorm_prod _ _ hrk0 hrk1, pow_add]
    have h1 : (mahlerBaseTheta p) ^ a₁ ≤
        (∏ j ∈ Finset.range k, discNorm (phiStepDisc (K := ℂ_[p]) p (2 * j + 1)) rk) ^ a₁ :=
      pow_le_pow_left₀ hθ0.le
        (prod_discNorm_phiStepDisc_odd_at_even_ge_theta (K := ℂ_[p]) hp hp_norm k) a₁
    have h0' : (mahlerBaseTheta p) ^ b₁ ≤
        (∏ j ∈ Finset.range k, discNorm (phiStepDisc (K := ℂ_[p]) p (2 * j)) rk) ^ b₁ :=
      pow_le_pow_left₀ hθ0.le
        (by simpa [rk] using prod_discNorm_phiStepDisc_parity_ge_theta (K := ℂ_[p]) hp hp_norm k 0)
        b₁
    exact mul_le_mul h1 h0' (pow_nonneg hθ0.le b₁)
      (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ discNorm_nonneg _ hrk0 hrk1) a₁)
  have hV_le1 : discNorm (∏ j ∈ Finset.range k, ψk j V) rk ≤ 1 := by
    have hterm_le1 : ∀ j : ℕ, discNorm (ψk j V) rk ≤ 1 := by
      intro j
      have hψV : ψk j V =
          (phiStepDisc (K := ℂ_[p]) p (2 * j + 1)) ^ a₂ *
            (phiStepDisc (K := ℂ_[p]) p (2 * j)) ^ b₂ := by
        dsimp only [V]
        rw [map_mul, map_pow, map_pow, hψk_phi j 1, hψk_phi j 0]
        simp
      rw [hψV, discNorm_mul _ _ hrk0 hrk1, discNorm_pow _ _ hrk0 hrk1, discNorm_pow _ _ hrk0 hrk1]
      have ha₂ : discNorm (phiStepDisc (K := ℂ_[p]) p (2 * j + 1)) rk ^ a₂ ≤ 1 :=
        pow_le_one₀ (discNorm_nonneg _ hrk0 hrk1) (discNorm_phiStepDisc_le_one p _ hrk0 hrk1)
      have hb₂ : discNorm (phiStepDisc (K := ℂ_[p]) p (2 * j)) rk ^ b₂ ≤ 1 :=
        pow_le_one₀ (discNorm_nonneg _ hrk0 hrk1) (discNorm_phiStepDisc_le_one p _ hrk0 hrk1)
      have hb₂0 : 0 ≤ discNorm (phiStepDisc (K := ℂ_[p]) p (2 * j)) rk ^ b₂ :=
        pow_nonneg (discNorm_nonneg _ hrk0 hrk1) _
      nlinarith
    have hprod_le : ∀ m : ℕ, discNorm (∏ j ∈ Finset.range m, ψk j V) rk ≤ 1 := by
      intro m
      induction m with
      | zero =>
        rw [Finset.range_zero, Finset.prod_empty, discNorm_one hrk0 hrk1]
      | succ m ihm =>
        rw [Finset.prod_range_succ, discNorm_mul _ _ hrk0 hrk1]
        have hm1 := hterm_le1 m
        have hm0 : 0 ≤ discNorm (ψk m V) rk := discNorm_nonneg _ hrk0 hrk1
        nlinarith
    exact hprod_le k
  have hfd_le_Bf : discNorm fd rk ≤ Bf :=
    (discNorm_le_iff fd hrk0 hrk1 hBf0).mpr fun n ↦
      calc ‖coeff n (fd : ℂ_[p]⟦X⟧)‖ * rk ^ n
          ≤ Bf * 1 := mul_le_mul (hBf n) (pow_le_one₀ hrk0.le hrk1.le) (pow_nonneg hrk0.le n) hBf0
        _ = Bf := mul_one Bf
  have hgd_mono : discNorm gd (mahlerBaseTheta p) ≤ discNorm gd rk :=
    discNorm_mono gd hθ0 hθ_le_rk hrk1
  have hgd_rk_pos : 0 < discNorm gd rk := hgd_θ.trans_le hgd_mono
  have hpdk_le : discNorm (discC (p : ℂ_[p]) ^ (d * k)) rk ≤ ((p : ℝ)⁻¹) ^ k := by
    rw [discNorm_pow _ _ hrk0 hrk1, discNorm_C _ hrk0 hrk1, hp_norm]
    have hk_le : k ≤ d * k := Nat.le_mul_of_pos_left k hd_pos
    exact pow_le_pow_of_le_one hinv0.le hp_inv_lt1.le hk_le
  have hlhs_ge :
      (mahlerBaseTheta p) ^ (a₁ + b₁) * discNorm fd (mahlerBaseTheta p) * discNorm gd rk ≤
        discNorm (∏ j ∈ Finset.range k, ψk j U) rk *
          discNorm fd (mahlerBaseTheta p) * discNorm gd rk :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hU_ge hfd_θ.le) hgd_rk_pos.le
  have hrhs_le :
      discNorm (discC (p : ℂ_[p]) ^ (d * k)) rk *
        discNorm (∏ j ∈ Finset.range k, ψk j V) rk *
        discNorm fd rk * discNorm gd (mahlerBaseTheta p) ≤
        (((p : ℝ)⁻¹) ^ k * Bf) * discNorm gd rk := by
    have h1 : discNorm (discC (p : ℂ_[p]) ^ (d * k)) rk *
        discNorm (∏ j ∈ Finset.range k, ψk j V) rk ≤ ((p : ℝ)⁻¹) ^ k :=
      calc _ ≤ ((p : ℝ)⁻¹) ^ k * 1 :=
            mul_le_mul hpdk_le hV_le1 (discNorm_nonneg _ hrk0 hrk1) (pow_nonneg hinv0.le _)
        _ = ((p : ℝ)⁻¹) ^ k := mul_one _
    have h2 : discNorm (discC (p : ℂ_[p]) ^ (d * k)) rk *
        discNorm (∏ j ∈ Finset.range k, ψk j V) rk * discNorm fd rk ≤
        ((p : ℝ)⁻¹) ^ k * Bf :=
      mul_le_mul h1 hfd_le_Bf (discNorm_nonneg _ hrk0 hrk1) (pow_nonneg hinv0.le _)
    exact mul_le_mul h2 hgd_mono hgd_θ.le (mul_nonneg (pow_nonneg hinv0.le _) hBf0)
  rw [hnorm_eq] at hlhs_ge
  have hcomb := le_of_mul_le_mul_right (hlhs_ge.trans hrhs_le) hgd_rk_pos
  exact (hk k le_rfl).not_ge hcomb

lemma not_bounded_mahler_mult_zero_sum {p : ℕ} [Fact p.Prime]
    (f g : BoundedPowerSeries ℂ_[p]) (hf : f ≠ 0) (hg : g ≠ 0)
    (m : ℕ) (hm_pos : 0 < m)
    (heq :
      (phiStepDisc p 1) ^ m *
        ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) *
        (boundedToOpenDiscAlgHom ℂ_[p] g) =
      (phiStepDisc p 0) ^ m *
        (boundedToOpenDiscAlgHom ℂ_[p] f) *
        ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g))) :
    False := by
  have hp : p.Prime := Fact.out
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := padicComplex_norm_p p
  obtain ⟨ι⟩ := exists_complex_to_padicComplex_ringHom p
  let fd := boundedToOpenDiscAlgHom ℂ_[p] f
  let gd := boundedToOpenDiscAlgHom ℂ_[p] g
  have hfd : fd ≠ 0 := fun h0 ↦
    hf (boundedToOpenDiscAlgHom_injective ℂ_[p] (h0.trans (map_zero _).symm))
  have hgd : gd ≠ 0 := fun h0 ↦
    hg (boundedToOpenDiscAlgHom_injective ℂ_[p] (h0.trans (map_zero _).symm))
  have hz0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
  let m₀ : ℤ := (rootOrd hfd hz0 : ℤ) - (rootOrd hgd hz0 : ℤ)
  have hψ_ord : ∀ (h : OpenUnitDiscSeries ℂ_[p]) (hh : h ≠ 0) (n : ℕ) {z : ℂ_[p]}
      (hz : z ∈ primRootSet p n ι),
      have hψh : (mahlerSubstDisc ℂ_[p] p)^[2] h ≠ 0 := fun h0 ↦
        hh (((mahlerSubstDisc_injective hp hp_norm).iterate 2) (h0.trans (by simp)))
      rootOrd hψh (mem_primRootSet_norm_lt_one ι hz) =
        rootOrd hh (norm_mahlerPoint_lt_one hp.pos
          (norm_mahlerPoint_lt_one hp.pos (mem_primRootSet_norm_lt_one ι hz))) ∧
      ((1 + ((1 + z) ^ p - 1)) ^ p - 1 = (1 + z) ^ (p ^ 2) - 1) := by
    intro h hh n z hz hψh
    let hzn := mem_primRootSet_norm_lt_one ι hz
    have hz1 : 1 + z ≠ 0 := mem_primRootSet_one_add_ne_zero ι hz
    have hw1_ne : 1 + ((1 + z) ^ p - 1) ≠ 0 := by
      rw [add_sub_cancel]; exact pow_ne_zero p hz1
    have hmh : mahlerSubstDisc ℂ_[p] p h ≠ 0 := fun h0 ↦
      hh (mahlerSubstDisc_injective hp hp_norm (h0.trans (map_zero _).symm))
    have h1 := rootOrd_mahlerSubstDisc hp hp_norm hmh hzn hz1
    have h2 := rootOrd_mahlerSubstDisc hp hp_norm hh (norm_mahlerPoint_lt_one hp.pos hzn) hw1_ne
    refine ⟨h1.trans h2, by rw [add_sub_cancel, ← pow_mul, sq]⟩
  have hnu_step : ∀ n : ℕ, ∀ z (hz : z ∈ primRootSet p n ι),
      ((rootOrd hfd (mem_primRootSet_norm_lt_one ι hz) : ℤ) -
        (rootOrd hgd (mem_primRootSet_norm_lt_one ι hz) : ℤ)) =
      if n % 2 = 0 then m₀ - (m : ℤ) else m₀ + (m : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hz
      let hzn := mem_primRootSet_norm_lt_one ι hz
      have hF1_ne : (phiStepDisc (K := ℂ_[p]) p 1) ^ m ≠ 0 :=
        pow_ne_zero m (phiStepDisc_ne_zero 1)
      have hF0_ne : (phiStepDisc (K := ℂ_[p]) p 0) ^ m ≠ 0 :=
        pow_ne_zero m (phiStepDisc_ne_zero 0)
      have hψf_ne : (mahlerSubstDisc ℂ_[p] p)^[2] fd ≠ 0 := fun h0 ↦
        hfd (((mahlerSubstDisc_injective hp hp_norm).iterate 2) (h0.trans (by simp)))
      have hψg_ne : (mahlerSubstDisc ℂ_[p] p)^[2] gd ≠ 0 := fun h0 ↦
        hgd (((mahlerSubstDisc_injective hp hp_norm).iterate 2) (h0.trans (by simp)))
      have hlhs_ne : (phiStepDisc (K := ℂ_[p]) p 1) ^ m *
          (mahlerSubstDisc ℂ_[p] p)^[2] fd ≠ 0 := mul_ne_zero hF1_ne hψf_ne
      have hrhs_ne : (phiStepDisc (K := ℂ_[p]) p 0) ^ m * fd ≠ 0 :=
        mul_ne_zero hF0_ne hfd
      have hord_eq :
          rootOrd (mul_ne_zero hlhs_ne hgd) hzn =
            rootOrd (mul_ne_zero hrhs_ne hψg_ne) hzn := by
        congr 1
      rw [rootOrd_mul hlhs_ne hgd hzn, rootOrd_mul hF1_ne hψf_ne hzn,
        rootOrd_pow (phiStepDisc_ne_zero 1) m hzn,
        rootOrd_mul hrhs_ne hψg_ne hzn, rootOrd_mul hF0_ne hfd hzn,
        rootOrd_pow (phiStepDisc_ne_zero 0) m hzn,
        rootOrd_phiStepDisc_primRootSet ι 1 n hz,
        rootOrd_phiStepDisc_primRootSet ι 0 n hz,
        (hψ_ord fd hfd n hz).1, (hψ_ord gd hgd n hz).1] at hord_eq
      let hw2 := norm_mahlerPoint_lt_one hp.pos (norm_mahlerPoint_lt_one hp.pos hzn)
      have hw2_pt : (1 + ((1 + z) ^ p - 1)) ^ p - 1 = (1 + z) ^ (p ^ 2) - 1 :=
        (hψ_ord fd hfd n hz).2
      have hprim := mem_primRootSet_isPrimitiveRoot ι hz
      rcases n with _ | _ | n'
      · have hp1 : (1 + z) ^ p = 1 := by simpa using hprim.pow_eq_one
        have hw2_zero : (1 + ((1 + z) ^ p - 1)) ^ p - 1 = 0 := by
          rw [hw2_pt, sq, pow_mul, hp1, one_pow, sub_self]
        have hf0 : rootOrd hfd hw2 = rootOrd hfd hz0 := by congr 1
        have hg0 : rootOrd hgd hw2 = rootOrd hgd hz0 := by congr 1
        rw [hf0, hg0] at hord_eq
        simp only [Nat.reduceEqDiff, ite_false, mul_zero, zero_add, ite_true, mul_one,
          Nat.zero_mod] at hord_eq ⊢
        dsimp [m₀]; omega
      · have hp2 : (1 + z) ^ (p ^ 2) = 1 := by simpa using hprim.pow_eq_one
        have hw2_zero : (1 + ((1 + z) ^ p - 1)) ^ p - 1 = 0 := by
          rw [hw2_pt, hp2, sub_self]
        have hf0 : rootOrd hfd hw2 = rootOrd hfd hz0 := by congr 1
        have hg0 : rootOrd hgd hw2 = rootOrd hgd hz0 := by congr 1
        rw [hf0, hg0] at hord_eq
        simp only [ite_true, mul_one, Nat.reduceEqDiff, ite_false, mul_zero, zero_add] at hord_eq ⊢
        dsimp [m₀]; omega
      · have hpow_eq : p ^ (n' + 1 + 1 + 1) = p ^ 2 * p ^ (n' + 1) := by
          rw [← pow_add]; congr 1; omega
        have hprim' : IsPrimitiveRoot ((1 + z) ^ (p ^ 2)) (p ^ (n' + 1)) :=
          hprim.pow (pow_pos hp.pos (n' + 1 + 1 + 1)) hpow_eq
        obtain ⟨v', hv'_unit, hv'_eq⟩ := PeriodLift.as_character ι hprim'
        let w2 : ℂ_[p] := (1 + ((1 + z) ^ p - 1)) ^ p - 1
        have hw2_mem : w2 ∈ primRootSet p n' ι := by
          unfold primRootSet
          refine Finset.mem_image.mpr ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'_unit⟩, ?_⟩
          dsimp [w2]
          rw [hw2_pt, hv'_eq]
        have hih := ih n' (by omega) w2 hw2_mem
        have hf_eq : rootOrd hfd hw2 = rootOrd hfd (mem_primRootSet_norm_lt_one ι hw2_mem) := rfl
        have hg_eq : rootOrd hgd hw2 = rootOrd hgd (mem_primRootSet_norm_lt_one ι hw2_mem) := rfl
        rw [hf_eq, hg_eq] at hord_eq
        have h1ne : (1 : ℕ) ≠ n' + 1 + 1 := by omega
        have h0ne : (0 : ℕ) ≠ n' + 1 + 1 := by omega
        simp only [ite_eq_right h1ne, ite_eq_right h0ne, mul_zero, zero_add] at hord_eq
        have hmod : (n' + 1 + 1) % 2 = n' % 2 := Nat.add_mod_right n' 2
        rw [hmod, ← hih]
        omega
  by_cases hm0 : m₀ - (m : ℤ) = 0
  · refine not_bounded_vanish_all_parity_primRoots ι f hf 1 fun k z hz ↦ ?_
    have hnu := hnu_step (2 * k + 1) z hz
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right hmod] at hnu
    have hord_pos : 0 < rootOrd hfd (mem_primRootSet_norm_lt_one ι hz) := by omega
    by_contra hne0
    have h0 := (rootOrd_eq_zero_iff hfd (mem_primRootSet_norm_lt_one ι hz)).mpr hne0
    omega
  · rcases lt_or_gt_of_ne hm0 with hlt | hgt
    · refine not_bounded_vanish_all_parity_primRoots ι g hg 0 fun k z hz ↦ ?_
      have hnu := hnu_step (2 * k + 0) z hz
      have hmod : (2 * k + 0) % 2 = 0 := by omega
      rw [ite_eq_left hmod] at hnu
      have hord_pos : 0 < rootOrd hgd (mem_primRootSet_norm_lt_one ι hz) := by omega
      by_contra hne0
      have h0 := (rootOrd_eq_zero_iff hgd (mem_primRootSet_norm_lt_one ι hz)).mpr hne0
      omega
    · refine not_bounded_vanish_all_parity_primRoots ι f hf 0 fun k z hz ↦ ?_
      have hnu := hnu_step (2 * k + 0) z hz
      have hmod : (2 * k + 0) % 2 = 0 := by omega
      rw [ite_eq_left hmod] at hnu
      have hord_pos : 0 < rootOrd hfd (mem_primRootSet_norm_lt_one ι hz) := by omega
      by_contra hne0
      have h0 := (rootOrd_eq_zero_iff hfd (mem_primRootSet_norm_lt_one ι hz)).mpr hne0
      omega

theorem not_bounded_mahler_mult_int {p : ℕ} [Fact p.Prime]
    (f g : BoundedPowerSeries ℂ_[p]) (hf : f ≠ 0) (hg : g ≠ 0)
    {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0)
    (heq :
      discC (p : ℂ_[p]) ^ (Int.toNat (-a) + Int.toNat (-b)) *
        (phiStepDisc p 1) ^ (Int.toNat a) * (phiStepDisc p 0) ^ (Int.toNat b) *
        ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) *
        (boundedToOpenDiscAlgHom ℂ_[p] g) =
      discC (p : ℂ_[p]) ^ (Int.toNat a + Int.toNat b) *
        (phiStepDisc p 1) ^ (Int.toNat (-a)) * (phiStepDisc p 0) ^ (Int.toNat (-b)) *
        (boundedToOpenDiscAlgHom ℂ_[p] f) *
        ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g))) :
    False := by
  have hp : p.Prime := Fact.out
  rcases lt_trichotomy (a + b) 0 with hneg | hzero | hpos
  · have hlt : Int.toNat a + Int.toNat b < Int.toNat (-a) + Int.toNat (-b) := by omega
    refine not_bounded_mahler_mult_pos_sum g f hg hf
      (Int.toNat (-a)) (Int.toNat a) (Int.toNat (-b)) (Int.toNat b) hlt ?_
    calc discC (p : ℂ_[p]) ^ (Int.toNat a + Int.toNat b) *
          (phiStepDisc p 1) ^ Int.toNat (-a) * (phiStepDisc p 0) ^ Int.toNat (-b) *
          ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g)) *
          boundedToOpenDiscAlgHom ℂ_[p] f
        = discC (p : ℂ_[p]) ^ (Int.toNat a + Int.toNat b) *
          (phiStepDisc p 1) ^ Int.toNat (-a) * (phiStepDisc p 0) ^ Int.toNat (-b) *
          boundedToOpenDiscAlgHom ℂ_[p] f *
          ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g)) := by ring
      _ = discC (p : ℂ_[p]) ^ (Int.toNat (-a) + Int.toNat (-b)) *
          (phiStepDisc p 1) ^ Int.toNat a * (phiStepDisc p 0) ^ Int.toNat b *
          ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) *
          boundedToOpenDiscAlgHom ℂ_[p] g := heq.symm
      _ = _ := by ring
  · have ha_ne : a ≠ 0 := by
      rcases hab with ha | hb
      · exact ha
      · omega
    have hpC_ne : discC (p : ℂ_[p]) ≠ 0 := by
      intro h0
      have hz0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
      have hc := congrArg (evalDiscHom hz0) h0
      rw [evalDiscHom_C, map_zero] at hc
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) hc
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have h1 : Int.toNat a = 0 := by omega
      have h2 : Int.toNat (-b) = 0 := by omega
      have h3 : Int.toNat b = Int.toNat (-a) := by omega
      have hm_pos : 0 < Int.toNat (-a) := by omega
      simp only [h1, h2, h3, zero_add, add_zero, pow_zero, mul_one] at heq
      have hcancel :
          (phiStepDisc p 1) ^ Int.toNat (-a) *
            ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g)) *
            boundedToOpenDiscAlgHom ℂ_[p] f =
          (phiStepDisc p 0) ^ Int.toNat (-a) *
            boundedToOpenDiscAlgHom ℂ_[p] g *
            ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) := by
        apply mul_left_cancel₀ (pow_ne_zero (Int.toNat (-a)) hpC_ne)
        linear_combination -heq
      exact not_bounded_mahler_mult_zero_sum g f hg hf (Int.toNat (-a)) hm_pos hcancel
    · have h1 : Int.toNat (-a) = 0 := by omega
      have h2 : Int.toNat b = 0 := by omega
      have h3 : Int.toNat (-b) = Int.toNat a := by omega
      have hm_pos : 0 < Int.toNat a := by omega
      simp only [h1, h2, h3, zero_add, add_zero, pow_zero, mul_one] at heq
      have hcancel :
          (phiStepDisc p 1) ^ Int.toNat a *
            ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) *
            boundedToOpenDiscAlgHom ℂ_[p] g =
          (phiStepDisc p 0) ^ Int.toNat a *
            boundedToOpenDiscAlgHom ℂ_[p] f *
            ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g)) := by
        apply mul_left_cancel₀ (pow_ne_zero (Int.toNat a) hpC_ne)
        linear_combination heq
      exact not_bounded_mahler_mult_zero_sum f g hf hg (Int.toNat a) hm_pos hcancel
  · have hlt : Int.toNat (-a) + Int.toNat (-b) < Int.toNat a + Int.toNat b := by omega
    exact not_bounded_mahler_mult_pos_sum f g hf hg
      (Int.toNat a) (Int.toNat (-a)) (Int.toNat b) (Int.toNat (-b)) hlt heq

end MultiplicativeMahlerObstruction

section PollackHalfLogAlgebraicIndependence

open TruthMines.SprungChromaticConjectures
open scoped Classical

def mahlerSubstMero (K : Type*) [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    MeromorphicDiscField K →+* MeromorphicDiscField K :=
  IsLocalization.lift (M := nonZeroDivisors (OpenUnitDiscSeries K))
    (g := (algebraMap (OpenUnitDiscSeries K) (MeromorphicDiscField K)).comp
      (mahlerSubstDisc K p).toRingHom)
    (fun y ↦ by
      have hy0 : (y : OpenUnitDiscSeries K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
      have hmy0 : mahlerSubstDisc K p (y : OpenUnitDiscSeries K) ≠ 0 := fun h0 ↦
        hy0 (mahlerSubstDisc_injective hp hp_norm (h0.trans (map_zero _).symm))
      have hmap0 : algebraMap (OpenUnitDiscSeries K) (MeromorphicDiscField K)
          (mahlerSubstDisc K p (y : OpenUnitDiscSeries K)) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hmy0
      exact IsUnit.mk0 _ hmap0)

@[simp]
lemma mahlerSubstMero_toMero {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (f : OpenUnitDiscSeries K) :
    mahlerSubstMero K p hp hp_norm (toMero f) = toMero (mahlerSubstDisc K p f) :=
  IsLocalization.lift_eq _ f

lemma mahlerSubstMero_boundedToMero {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (f : BoundedPowerSeries K) :
    mahlerSubstMero K p hp hp_norm (boundedToMeroAlgHom K f) =
      boundedToMeroAlgHom K (mahlerSubstBdd K p f) := by
  change mahlerSubstMero K p hp hp_norm (toMero (boundedToOpenDiscAlgHom K f)) =
    toMero (boundedToOpenDiscAlgHom K (mahlerSubstBdd K p f))
  rw [mahlerSubstMero_toMero, boundedToOpenDisc_mahlerSubstBdd]

lemma mahlerSubstBdd_ne_zero {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {g : BoundedPowerSeries K} (hg : g ≠ 0) :
    mahlerSubstBdd K p g ≠ 0 := by
  intro h0
  have hd : mahlerSubstDisc K p (boundedToOpenDiscAlgHom K g) = 0 := by
    rw [← boundedToOpenDisc_mahlerSubstBdd, h0, map_zero]
  have hg0 : boundedToOpenDiscAlgHom K g = 0 :=
    mahlerSubstDisc_injective hp hp_norm (hd.trans (map_zero _).symm)
  exact hg (boundedToOpenDiscAlgHom_injective K (hg0.trans (map_zero _).symm))

lemma mahlerSubstMero_mem_bounded {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {x : MeromorphicDiscField K} (hx : x ∈ BoundedMeromorphicField K) :
    mahlerSubstMero K p hp hp_norm x ∈ BoundedMeromorphicField K := by
  rw [mem_boundedMeromorphicField_iff] at hx ⊢
  obtain ⟨f, g, hg, rfl⟩ := hx
  refine ⟨mahlerSubstBdd K p f, mahlerSubstBdd K p g, mahlerSubstBdd_ne_zero hp hp_norm hg, ?_⟩
  rw [map_div₀, mahlerSubstMero_boundedToMero, mahlerSubstMero_boundedToMero]

def mahlerSubstBddField (K : Type*) [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    BoundedMeromorphicField K →+* BoundedMeromorphicField K where
  toFun x := ⟨mahlerSubstMero K p hp hp_norm x.1, mahlerSubstMero_mem_bounded hp hp_norm x.2⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := by ext; simp

lemma toMero_phiStepDisc_mem_bounded (p m : ℕ) [Fact p.Prime] :
    toMero (phiStepDisc (K := ℂ_[p]) p m) ∈ BoundedMeromorphicField ℂ_[p] := by
  have hX : toMero (discX ℂ_[p]) ∈ BoundedMeromorphicField ℂ_[p] :=
    toMero_discX_mem_bounded ℂ_[p]
  unfold phiStepDisc
  rw [map_sum]
  refine sum_mem fun h _ ↦ ?_
  rw [map_pow, map_add, map_one]
  exact pow_mem (add_mem (one_mem _) hX) _

lemma toMero_discC_p_mem_bounded (p : ℕ) [Fact p.Prime] :
    toMero (discC (p : ℂ_[p])) ∈ BoundedMeromorphicField ℂ_[p] := by
  rw [mem_boundedMeromorphicField_iff]
  refine ⟨algebraMap ℂ_[p] (BoundedPowerSeries ℂ_[p]) (p : ℂ_[p]), 1, one_ne_zero, ?_⟩
  rw [map_one, div_one]
  rfl

lemma pollackHalfLogs_ne_zero (p : ℕ) [Fact p.Prime] :
    pollackPlusHalfLog ℂ_[p] p (Fact.out : p.Prime) (padicComplex_norm_p p) ≠ 0 ∧
    pollackMinusHalfLog ℂ_[p] p (Fact.out : p.Prime) (padicComplex_norm_p p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp_norm := padicComplex_norm_p p
  have h00 := congrFun (congrFun (coeff_zero_normLogMatrix (K := ℂ_[p]) hp hp_norm (a := 0)
    (dvd_zero _)) 0) 0
  have h11 := congrFun (congrFun (coeff_zero_normLogMatrix (K := ℂ_[p]) hp hp_norm (a := 0)
    (dvd_zero _)) 1) 1
  dsimp [Matrix.map_apply] at h00 h11
  constructor
  · intro h0
    change normLogMatrix ℂ_[p] p 0 hp hp_norm (dvd_zero _) 0 0 = 0 at h0
    rw [h0] at h00
    simp at h00
  · intro h0
    change normLogMatrix ℂ_[p] p 0 hp hp_norm (dvd_zero _) 1 1 = 0 at h0
    rw [h0] at h11
    simp at h11

private lemma mahler_wronskian_ai_of_no_mult {F M : Type*} [Field F] [Field M] [Algebra F M]
    (ψM : M →+* M) (ψF : F →+* F)
    (hcomm : ∀ c : F, ψM (algebraMap F M c) = algebraMap F M (ψF c))
    {s₁ s₂ : M} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (μ₁ μ₂ : F)
    (hψ₁ : ψM s₁ = algebraMap F M μ₁ * s₁)
    (hψ₂ : ψM s₂ = algebraMap F M μ₂ * s₂)
    (hno_mult : ∀ (c : F), c ≠ 0 → ∀ (d₀ d₁ : Fin 2 →₀ ℕ), d₁ ≠ d₀ →
      ψF c * (μ₁ ^ (d₁ 0) * μ₂ ^ (d₁ 1)) ≠ (μ₁ ^ (d₀ 0) * μ₂ ^ (d₀ 1)) * c) :
    AlgebraicIndependent F ![s₁, s₂] := by
  rw [algebraicIndependent_iff]
  intro P hP_eval
  by_contra hP_ne
  suffices hdesc : ∀ n : ℕ, ∀ Q : MvPolynomial (Fin 2) F,
      Q.support.card = n → MvPolynomial.aeval ![s₁, s₂] Q = 0 → Q = 0 by
    exact hP_ne (hdesc P.support.card P rfl hP_eval)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hcard hQ_eval
    by_cases hQ0 : Q = 0
    · exact hQ0
    have hsupp_ne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ0
    obtain ⟨d₀, hd₀_mem⟩ := hsupp_ne
    have hcd₀_ne : AddMonoidAlgebra.coeff Q d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀_mem
    by_cases hcard1 : Q.support.card ≤ 1
    · have hsupp_eq : Q.support = {d₀} := by
        have h1 : Q.support.card = 1 := le_antisymm hcard1 (Finset.card_pos.mpr ⟨d₀, hd₀_mem⟩)
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        rw [hx] at hd₀_mem ⊢
        rw [Finset.mem_singleton.mp hd₀_mem]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', hsupp_eq, Finset.sum_singleton,
        Fin.prod_univ_two] at hQ_eval
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hQ_eval
      have hcM_ne : algebraMap F M (AddMonoidAlgebra.coeff Q d₀) ≠ 0 :=
        (map_ne_zero (algebraMap F M)).mpr hcd₀_ne
      exact (mul_ne_zero hcM_ne (mul_ne_zero (pow_ne_zero _ hs₁) (pow_ne_zero _ hs₂)) hQ_eval).elim
    · have hex_d₁ : ∃ d₁ ∈ Q.support, d₁ ≠ d₀ := by
        by_contra hall
        push Not at hall
        have hsub : Q.support ⊆ {d₀} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
        exact hcard1 ((Finset.card_le_card hsub).trans (by simp))
      obtain ⟨d₁, hd₁_mem, hd₁_ne⟩ := hex_d₁
      let Q' : MvPolynomial (Fin 2) F := MvPolynomial.C (AddMonoidAlgebra.coeff Q d₀)⁻¹ * Q
      have hQ'_eval : MvPolynomial.aeval ![s₁, s₂] Q' = 0 := by
        dsimp [Q']; rw [map_mul, hQ_eval, mul_zero]
      have hQ'_d₀ : AddMonoidAlgebra.coeff Q' d₀ = 1 := by
        dsimp [Q']; rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hcd₀_ne]
      have hQ'_d₁_ne : AddMonoidAlgebra.coeff Q' d₁ ≠ 0 := by
        dsimp [Q']; rw [MvPolynomial.coeff_C_mul]
        exact mul_ne_zero (inv_ne_zero hcd₀_ne) (MvPolynomial.mem_support_iff.mp hd₁_mem)
      have hQ'_supp : Q'.support ⊆ Q.support := by
        intro d hd
        rw [MvPolynomial.mem_support_iff] at hd ⊢
        dsimp [Q'] at hd
        rw [MvPolynomial.coeff_C_mul] at hd
        exact right_ne_zero_of_mul hd
      let Qψ : MvPolynomial (Fin 2) F :=
        ∑ d ∈ Q'.support,
          MvPolynomial.monomial d (ψF (AddMonoidAlgebra.coeff Q' d) * (μ₁ ^ d 0 * μ₂ ^ d 1))
      have hQψ_coeff : ∀ d,
          AddMonoidAlgebra.coeff Qψ d =
            ψF (AddMonoidAlgebra.coeff Q' d) * (μ₁ ^ d 0 * μ₂ ^ d 1) := by
        intro d
        dsimp [Qψ]
        rw [MvPolynomial.coeff_sum]
        by_cases hd : d ∈ Q'.support
        · rw [Finset.sum_eq_single d]
          · simp
          · intro b _ hbd; simp [MvPolynomial.coeff_monomial, hbd]
          · intro hnot; exact absurd hd hnot
        · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_mul]
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hbd : b ≠ d := fun h ↦ hd (h ▸ hb)
          simp [MvPolynomial.coeff_monomial, hbd]
      have hQψ_eval : MvPolynomial.aeval ![s₁, s₂] Qψ = 0 := by
        have happly := congrArg ψM hQ'_eval
        rw [map_zero, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum] at happly
        dsimp [Qψ]
        rw [map_sum]
        refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans happly
        rw [MvPolynomial.aeval_monomial,
          Finsupp.prod_fintype d (fun i k ↦ ![s₁, s₂] i ^ k) (fun i ↦ pow_zero (![s₁, s₂] i)),
          Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          map_mul, map_pow, hψ₁, hψ₂, mul_pow, hcomm]
        ring
      let Rpoly : MvPolynomial (Fin 2) F :=
        Qψ - MvPolynomial.C (μ₁ ^ d₀ 0 * μ₂ ^ d₀ 1) * Q'
      have hR_eval : MvPolynomial.aeval ![s₁, s₂] Rpoly = 0 := by
        dsimp [Rpoly]; rw [map_sub, hQψ_eval, map_mul, hQ'_eval, mul_zero, sub_self]
      have hR_supp : Rpoly.support ⊆ Q.support.erase d₀ := by
        intro d hd
        rw [MvPolynomial.mem_support_iff] at hd
        change AddMonoidAlgebra.coeff Qψ d -
          AddMonoidAlgebra.coeff (MvPolynomial.C (μ₁ ^ d₀ 0 * μ₂ ^ d₀ 1) * Q') d ≠ 0 at hd
        rw [hQψ_coeff d, MvPolynomial.coeff_C_mul d (μ₁ ^ d₀ 0 * μ₂ ^ d₀ 1) Q'] at hd
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hdd₀
          subst hdd₀
          rw [hQ'_d₀, map_one, one_mul, mul_one, sub_self] at hd
          exact hd rfl
        · by_contra hnot
          have h0 : AddMonoidAlgebra.coeff Q' d = 0 :=
            MvPolynomial.notMem_support_iff.mp fun hmem ↦ hnot (hQ'_supp hmem)
          rw [h0, map_zero, zero_mul, mul_zero, sub_self] at hd
          exact hd rfl
      have hR_card_lt : Rpoly.support.card < n := by
        rw [← hcard]
        calc Rpoly.support.card ≤ (Q.support.erase d₀).card := Finset.card_le_card hR_supp
          _ < Q.support.card := Finset.card_erase_lt_of_mem hd₀_mem
      have hR0 : Rpoly = 0 := ih Rpoly.support.card hR_card_lt Rpoly rfl hR_eval
      have hd₁_coeff0 := congrArg (fun P : MvPolynomial (Fin 2) F ↦ AddMonoidAlgebra.coeff P d₁) hR0
      change AddMonoidAlgebra.coeff Qψ d₁ -
        AddMonoidAlgebra.coeff (MvPolynomial.C (μ₁ ^ d₀ 0 * μ₂ ^ d₀ 1) * Q') d₁ = 0 at hd₁_coeff0
      rw [hQψ_coeff d₁, MvPolynomial.coeff_C_mul d₁ (μ₁ ^ d₀ 0 * μ₂ ^ d₀ 1) Q',
        sub_eq_zero] at hd₁_coeff0
      exact (hno_mult (AddMonoidAlgebra.coeff Q' d₁) hQ'_d₁_ne d₀ d₁ hd₁_ne hd₁_coeff0).elim

/-- **Algebraic Independence of Pollack's Half-Logarithms `(s₁, s₂)` over
`BoundedMeromorphicField ℂ_[p]`** (`0 sorry`). -/
theorem pollackHalfLogs_algebraicIndependent (p : ℕ) [Fact p.Prime] :
    let hp := (Fact.out : p.Prime)
    let hp_norm := padicComplex_norm_p p
    AlgebraicIndependent (BoundedMeromorphicField ℂ_[p])
      ![toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
        toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)] := by
  intro hp hp_norm
  obtain ⟨hs₁d_ne, hs₂d_ne⟩ := pollackHalfLogs_ne_zero p
  have hs₁_ne : toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hs₁d_ne
  have hs₂_ne : toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hs₂d_ne
  let φM := mahlerSubstMero ℂ_[p] p hp hp_norm
  let ψM := φM.comp φM
  let φB := mahlerSubstBddField ℂ_[p] p hp hp_norm
  let ψB := φB.comp φB
  have hF1_ne : toMero (phiStepDisc (K := ℂ_[p]) p 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (phiStepDisc_ne_zero 0)
  have hF2_ne : toMero (phiStepDisc (K := ℂ_[p]) p 1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (phiStepDisc_ne_zero 1)
  have hpM_ne : toMero (discC (p : ℂ_[p])) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ ?_
    have hz0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
    have hc := congrArg (evalDiscHom hz0) h0
    rw [evalDiscHom_C, map_zero] at hc
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hc
  let μ₁ : BoundedMeromorphicField ℂ_[p] :=
    ⟨toMero (discC (p : ℂ_[p])) / toMero (phiStepDisc (K := ℂ_[p]) p 1),
      div_mem (toMero_discC_p_mem_bounded p) (toMero_phiStepDisc_mem_bounded p 1)⟩
  let μ₂ : BoundedMeromorphicField ℂ_[p] :=
    ⟨toMero (discC (p : ℂ_[p])) / toMero (phiStepDisc (K := ℂ_[p]) p 0),
      div_mem (toMero_discC_p_mem_bounded p) (toMero_phiStepDisc_mem_bounded p 0)⟩
  have hψ_s₁ : ψM (toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm)) =
      algebraMap (BoundedMeromorphicField ℂ_[p]) (MeromorphicDiscField ℂ_[p]) μ₁ *
        toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm) := by
    have hstep1 := mahler_pollackPlusHalfLog (K := ℂ_[p]) hp hp_norm
    have hstep2 := congrArg (mahlerSubstDisc ℂ_[p] p) hstep1
    rw [map_mul, mahlerSubstDisc_phiStepDisc, map_mul, mahlerSubstDisc_C,
      mahler_pollackMinusHalfLog hp hp_norm] at hstep2
    have hm := congrArg (toMero (K := ℂ_[p])) hstep2
    rw [map_mul, map_mul] at hm
    change φM (φM (toMero _)) = (toMero (discC (p : ℂ_[p])) / toMero (phiStepDisc p 1)) * toMero _
    rw [mahlerSubstMero_toMero, mahlerSubstMero_toMero, div_mul_eq_mul_div, eq_div_iff hF2_ne]
    linear_combination hm
  have hψ_s₂ : ψM (toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)) =
      algebraMap (BoundedMeromorphicField ℂ_[p]) (MeromorphicDiscField ℂ_[p]) μ₂ *
        toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm) := by
    have h1 := mahler_pollackMinusHalfLog (K := ℂ_[p]) hp hp_norm
    have h2 := mahler_pollackPlusHalfLog (K := ℂ_[p]) hp hp_norm
    rw [← h1] at h2
    have hm := congrArg (toMero (K := ℂ_[p])) h2
    rw [map_mul, map_mul] at hm
    change φM (φM (toMero _)) = (toMero (discC (p : ℂ_[p])) / toMero (phiStepDisc p 0)) * toMero _
    rw [mahlerSubstMero_toMero, mahlerSubstMero_toMero, div_mul_eq_mul_div, eq_div_iff hF1_ne]
    linear_combination hm
  refine mahler_wronskian_ai_of_no_mult ψM ψB (fun _ ↦ rfl)
    hs₁_ne hs₂_ne μ₁ μ₂ hψ_s₁ hψ_s₂ fun c hc d₀ d₁ hd_ne hrel ↦ ?_
  have hc_mem : (c : MeromorphicDiscField ℂ_[p]) ∈ BoundedMeromorphicField ℂ_[p] := c.2
  rw [mem_boundedMeromorphicField_iff] at hc_mem
  obtain ⟨f, g, hg_ne, hfg⟩ := hc_mem
  have hf_ne : f ≠ 0 := fun hf0 ↦ hc (Subtype.ext (by rw [hfg, hf0, map_zero, zero_div]; rfl))
  let a : ℤ := (d₀ 0 : ℤ) - (d₁ 0 : ℤ)
  let b : ℤ := (d₀ 1 : ℤ) - (d₁ 1 : ℤ)
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0 : d₁ 0 = d₀ 0 := by dsimp only [a] at hboth; omega
    have h1 : d₁ 1 = d₀ 1 := by dsimp only [b] at hboth; omega
    apply hd_ne; ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  have hval := congrArg Subtype.val hrel
  change ψM (c : MeromorphicDiscField ℂ_[p]) * ((μ₁ : MeromorphicDiscField ℂ_[p]) ^ d₁ 0 *
      (μ₂ : MeromorphicDiscField ℂ_[p]) ^ d₁ 1) =
    ((μ₁ : MeromorphicDiscField ℂ_[p]) ^ d₀ 0 * (μ₂ : MeromorphicDiscField ℂ_[p]) ^ d₀ 1) *
      (c : MeromorphicDiscField ℂ_[p]) at hval
  have hψc : ψM (c : MeromorphicDiscField ℂ_[p]) =
      toMero ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) /
        toMero ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g)) := by
    rw [hfg, map_div₀]
    change φM (φM (toMero (boundedToOpenDiscAlgHom ℂ_[p] f))) /
        φM (φM (toMero (boundedToOpenDiscAlgHom ℂ_[p] g))) = _
    rw [mahlerSubstMero_toMero, mahlerSubstMero_toMero,
      mahlerSubstMero_toMero, mahlerSubstMero_toMero]
    rfl
  have hc_eq : (c : MeromorphicDiscField ℂ_[p]) =
      toMero (boundedToOpenDiscAlgHom ℂ_[p] f) / toMero (boundedToOpenDiscAlgHom ℂ_[p] g) := hfg
  rw [hψc, hc_eq] at hval
  have hgd_ne : boundedToOpenDiscAlgHom ℂ_[p] g ≠ 0 := fun h0 ↦
    hg_ne (boundedToOpenDiscAlgHom_injective ℂ_[p] (h0.trans (map_zero _).symm))
  have hψgd_ne : (mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g) ≠ 0 := fun h0 ↦
    hgd_ne (((mahlerSubstDisc_injective hp hp_norm).iterate 2) (h0.trans (by simp)))
  have hgM_ne : toMero (boundedToOpenDiscAlgHom ℂ_[p] g) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hgd_ne
  have hψgM_ne : toMero ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hψgd_ne
  have hμ₁_ne : (μ₁ : MeromorphicDiscField ℂ_[p]) ≠ 0 := div_ne_zero hpM_ne hF2_ne
  have hμ₂_ne : (μ₂ : MeromorphicDiscField ℂ_[p]) ≠ 0 := div_ne_zero hpM_ne hF1_ne
  have hpow_cross : ∀ (u : MeromorphicDiscField ℂ_[p]), u ≠ 0 → ∀ (n₀ n₁ : ℕ),
      u ^ n₀ * u ^ Int.toNat (-((n₀ : ℤ) - (n₁ : ℤ))) =
        u ^ Int.toNat ((n₀ : ℤ) - (n₁ : ℤ)) * u ^ n₁ := by
    intro u _ n₀ n₁
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have hval_clear :
      toMero ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) *
        toMero (boundedToOpenDiscAlgHom ℂ_[p] g) *
        ((μ₁ : MeromorphicDiscField ℂ_[p]) ^ d₁ 0 * (μ₂ : MeromorphicDiscField ℂ_[p]) ^ d₁ 1) =
      toMero (boundedToOpenDiscAlgHom ℂ_[p] f) *
        toMero ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g)) *
        ((μ₁ : MeromorphicDiscField ℂ_[p]) ^ d₀ 0 * (μ₂ : MeromorphicDiscField ℂ_[p]) ^ d₀ 1) := by
    field_simp [hψgM_ne, hgM_ne] at hval
    linear_combination hval
  have hratio :
      toMero ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) *
        toMero (boundedToOpenDiscAlgHom ℂ_[p] g) *
        ((μ₁ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat (-a) *
          (μ₂ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat (-b)) =
      toMero (boundedToOpenDiscAlgHom ℂ_[p] f) *
        toMero ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g)) *
        ((μ₁ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat a *
          (μ₂ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat b) := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (d₁ 0) hμ₁_ne) (pow_ne_zero (d₁ 1) hμ₂_ne))
    have hc1 : (μ₁ : MeromorphicDiscField ℂ_[p]) ^ d₀ 0 *
        (μ₁ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat (-a) =
        (μ₁ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat a *
          (μ₁ : MeromorphicDiscField ℂ_[p]) ^ d₁ 0 :=
      hpow_cross (μ₁ : MeromorphicDiscField ℂ_[p]) hμ₁_ne (d₀ 0) (d₁ 0)
    have hc2 : (μ₂ : MeromorphicDiscField ℂ_[p]) ^ d₀ 1 *
        (μ₂ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat (-b) =
        (μ₂ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat b *
          (μ₂ : MeromorphicDiscField ℂ_[p]) ^ d₁ 1 :=
      hpow_cross (μ₂ : MeromorphicDiscField ℂ_[p]) hμ₂_ne (d₀ 1) (d₁ 1)
    calc (toMero ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) *
            toMero (boundedToOpenDiscAlgHom ℂ_[p] g) *
            ((μ₁ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat (-a) *
              (μ₂ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat (-b))) *
          ((μ₁ : MeromorphicDiscField ℂ_[p]) ^ d₁ 0 *
            (μ₂ : MeromorphicDiscField ℂ_[p]) ^ d₁ 1)
        = (toMero ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) *
            toMero (boundedToOpenDiscAlgHom ℂ_[p] g) *
            ((μ₁ : MeromorphicDiscField ℂ_[p]) ^ d₁ 0 *
              (μ₂ : MeromorphicDiscField ℂ_[p]) ^ d₁ 1)) *
          ((μ₁ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat (-a) *
            (μ₂ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat (-b)) := by ring
      _ = (toMero (boundedToOpenDiscAlgHom ℂ_[p] f) *
            toMero ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g))) *
          (((μ₁ : MeromorphicDiscField ℂ_[p]) ^ d₀ 0 *
              (μ₁ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat (-a)) *
            ((μ₂ : MeromorphicDiscField ℂ_[p]) ^ d₀ 1 *
              (μ₂ : MeromorphicDiscField ℂ_[p]) ^ Int.toNat (-b))) := by
          rw [hval_clear]; ring
      _ = _ := by rw [hc1, hc2]; ring
  change _ * ((toMero (discC (p : ℂ_[p])) / toMero (phiStepDisc p 1)) ^ Int.toNat (-a) *
      (toMero (discC (p : ℂ_[p])) / toMero (phiStepDisc p 0)) ^ Int.toNat (-b)) =
    _ * ((toMero (discC (p : ℂ_[p])) / toMero (phiStepDisc p 1)) ^ Int.toNat a *
      (toMero (discC (p : ℂ_[p])) / toMero (phiStepDisc p 0)) ^ Int.toNat b) at hratio
  rw [div_pow, div_pow, div_pow, div_pow] at hratio
  field_simp [hF1_ne, hF2_ne] at hratio
  have hclearM :
      toMero (discC (p : ℂ_[p]) ^ (Int.toNat (-a) + Int.toNat (-b)) *
        (phiStepDisc p 1) ^ Int.toNat a * (phiStepDisc p 0) ^ Int.toNat b *
        ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] f)) *
        boundedToOpenDiscAlgHom ℂ_[p] g) =
      toMero (discC (p : ℂ_[p]) ^ (Int.toNat a + Int.toNat b) *
        (phiStepDisc p 1) ^ Int.toNat (-a) * (phiStepDisc p 0) ^ Int.toNat (-b) *
        boundedToOpenDiscAlgHom ℂ_[p] f *
        ((mahlerSubstDisc ℂ_[p] p)^[2] (boundedToOpenDiscAlgHom ℂ_[p] g))) := by
    simp only [map_mul, map_pow, pow_add]
    linear_combination hratio
  exact not_bounded_mahler_mult_int f g hf_ne hg_ne hab
    (IsFractionRing.injective (OpenUnitDiscSeries ℂ_[p]) _ hclearM)

/-- **Exact Transcendence Degree `2` of Pollack's Half-Logarithms `(s₁, s₂)` over
`BoundedMeromorphicField ℂ_[p]`** (`0 sorry`). -/
theorem relDegree_pollackHalfLogs_eq_two (p : ℕ) [Fact p.Prime] :
    let hp := (Fact.out : p.Prime)
    let hp_norm := padicComplex_norm_p p
    let B := BoundedMeromorphicField ℂ_[p]
    B.relDegree (B.adjoinSet
      {toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
        toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)}) = 2 := by
  intro hp hp_norm B
  have hrange :
      ({toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
          toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)} : Set (MeromorphicDiscField ℂ_[p])) =
        Set.range ![toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
          toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [hrange, IntermediateField.relDegree_adjoinSet_of_ai (pollackHalfLogs_algebraicIndependent p)]
  simp

/-- `log_p(1 + X)` is transcendental over `BoundedMeromorphicField ℂ_[p]`. -/
theorem transcendental_padicLogDisc_over_bounded (p : ℕ) [Fact p.Prime] :
    Transcendental (BoundedMeromorphicField ℂ_[p])
      (toMero (padicLogDisc ℂ_[p] (Fact.out : p.Prime) (padicComplex_norm_p p))) := by
  have hp : p.Prime := Fact.out
  have hp_norm := padicComplex_norm_p p
  let B := BoundedMeromorphicField ℂ_[p]
  let s₁ := toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm)
  let s₂ := toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)
  have hlog_eq : toMero (padicLogDisc ℂ_[p] hp hp_norm) = toMero (discX ℂ_[p]) * (s₁ * s₂) := by
    have h1 := discX_mul_det_normLogMatrix_eq_padicLogDisc (K := ℂ_[p]) hp hp_norm (a := 0)
      (dvd_zero _)
    rw [det_normLogMatrix_eq_mul_halfLogs hp hp_norm (dvd_zero _)] at h1
    simpa [s₁, s₂, map_mul] using congrArg (toMero (K := ℂ_[p])) h1.symm
  let XB : B := ⟨toMero (discX ℂ_[p]), toMero_discX_mem_bounded ℂ_[p]⟩
  have hX_ne : toMero (discX ℂ_[p]) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ ?_
    have hc := congrArg (fun q : OpenUnitDiscSeries ℂ_[p] ↦ coeff 1 (q : ℂ_[p]⟦X⟧)) h0
    change coeff 1 (X : ℂ_[p]⟦X⟧) = 0 at hc
    simp at hc
  have hXB_ne : XB ≠ 0 := fun h0 ↦ hX_ne (congrArg Subtype.val h0)
  intro halg
  obtain ⟨P, hP_ne, hP_eval⟩ := halg
  let Q : MvPolynomial (Fin 2) B :=
    P.aeval (MvPolynomial.C XB * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) B)
  have hQ_eval : MvPolynomial.aeval ![s₁, s₂] Q = 0 := by
    dsimp [Q]
    rw [← Polynomial.aeval_algHom_apply]
    have harg : (MvPolynomial.aeval ![s₁, s₂])
        (MvPolynomial.C XB * MvPolynomial.X 0 * MvPolynomial.X 1) =
        toMero (padicLogDisc ℂ_[p] hp hp_norm) := by
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, hlog_eq]
      change (XB : MeromorphicDiscField ℂ_[p]) * s₁ * s₂ = _
      dsimp [XB]
      ring
    rw [harg, hP_eval]
  have hQ0 : Q = 0 :=
    (algebraicIndependent_iff.mp (pollackHalfLogs_algebraicIndependent p)) Q hQ_eval
  let evPoly : MvPolynomial (Fin 2) B →ₐ[B] Polynomial B :=
    MvPolynomial.aeval ![Polynomial.C XB⁻¹, Polynomial.X]
  have hevQ : evPoly Q = P := by
    dsimp [Q]
    rw [← Polynomial.aeval_algHom_apply]
    have harg : evPoly (MvPolynomial.C XB * MvPolynomial.X 0 * MvPolynomial.X 1) = Polynomial.X := by
      dsimp [evPoly]
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      change Polynomial.C XB * Polynomial.C XB⁻¹ * Polynomial.X = Polynomial.X
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hXB_ne, Polynomial.C_1, one_mul]
    rw [harg, Polynomial.aeval_X_left_apply]
  rw [hQ0, map_zero] at hevQ
  exact hP_ne hevQ.symm

/-- **Exact Relative Transcendence Degree `1` of `(s₁, s₂)` over `ℬ_p(log_p(1 + X))`** (`0 sorry`). -/
theorem relDegree_pollackHalfLogs_over_padicLog_eq_one (p : ℕ) [Fact p.Prime] :
    let hp := (Fact.out : p.Prime)
    let hp_norm := padicComplex_norm_p p
    let B := BoundedMeromorphicField ℂ_[p]
    let Blog := B.adjoinSet {toMero (padicLogDisc ℂ_[p] hp hp_norm)}
    Blog.relDegree (Blog.adjoinSet
      {toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm),
        toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)}) = 1 := by
  intro hp hp_norm B Blog
  let s₁ := toMero (pollackPlusHalfLog ℂ_[p] p hp hp_norm)
  let s₂ := toMero (pollackMinusHalfLog ℂ_[p] p hp hp_norm)
  let L := B.adjoinSet {s₁, s₂}
  let logM := toMero (padicLogDisc ℂ_[p] hp hp_norm)
  have hlog_eq : logM = toMero (discX ℂ_[p]) * (s₁ * s₂) := by
    have h1 := discX_mul_det_normLogMatrix_eq_padicLogDisc (K := ℂ_[p]) hp hp_norm (a := 0)
      (dvd_zero _)
    rw [det_normLogMatrix_eq_mul_halfLogs hp hp_norm (dvd_zero _)] at h1
    simpa [logM, s₁, s₂, map_mul] using congrArg (toMero (K := ℂ_[p])) h1.symm
  have hBlog_le_L : Blog ≤ L := by
    rw [IntermediateField.adjoinSet_le_iff]
    refine ⟨IntermediateField.le_adjoinSet B _, Set.singleton_subset_iff.mpr ?_⟩
    change logM ∈ L
    rw [hlog_eq]
    have hXL : toMero (discX ℂ_[p]) ∈ L :=
      IntermediateField.le_adjoinSet B _ (toMero_discX_mem_bounded ℂ_[p])
    have hs₁L : s₁ ∈ L := IntermediateField.subset_adjoinSet B _ (by simp)
    have hs₂L : s₂ ∈ L := IntermediateField.subset_adjoinSet B _ (by simp)
    exact mul_mem hXL (mul_mem hs₁L hs₂L)
  have hBlog_adjoin_eq : Blog.adjoinSet {s₁, s₂} = L := by
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoinSet_le_iff]
      exact ⟨hBlog_le_L, IntermediateField.subset_adjoinSet B _⟩
    · rw [IntermediateField.adjoinSet_le_iff]
      exact ⟨(IntermediateField.le_adjoinSet B _).trans (IntermediateField.le_adjoinSet Blog _),
        IntermediateField.subset_adjoinSet Blog _⟩
  rw [hBlog_adjoin_eq]
  have hBlog_deg : B.relDegree Blog = 1 := by
    have hrange : ({logM} : Set (MeromorphicDiscField ℂ_[p])) =
        Set.range (fun _ : Unit ↦ logM) := by
      ext x; simp
    have hai : AlgebraicIndependent B (fun _ : Unit ↦ logM) :=
      (algebraicIndependent_singleton_iff ()).mpr (transcendental_padicLogDisc_over_bounded p)
    change B.relDegree (B.adjoinSet {logM}) = 1
    rw [hrange, IntermediateField.relDegree_adjoinSet_of_ai hai, Cardinal.mk_unit]
  have htower := IntermediateField.relDegree_tower (IntermediateField.le_adjoinSet B {logM})
    hBlog_le_L
  have hL_deg : B.relDegree L = 2 := relDegree_pollackHalfLogs_eq_two p
  change B.relDegree Blog + Blog.relDegree L = B.relDegree L at htower
  rw [hBlog_deg, hL_deg] at htower
  have hs₁_ne : s₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pollackHalfLogs_ne_zero p).1
  have hX_ne : toMero (discX ℂ_[p]) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ ?_
    have hc := congrArg (fun q : OpenUnitDiscSeries ℂ_[p] ↦ coeff 1 (q : ℂ_[p]⟦X⟧)) h0
    change coeff 1 (X : ℂ_[p]⟦X⟧) = 0 at hc
    simp at hc
  have hL_eq_s₁ : L = Blog.adjoinSet (Set.range (fun _ : Unit ↦ s₁)) := by
    rw [← hBlog_adjoin_eq]
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoinSet_le_iff]
      refine ⟨IntermediateField.le_adjoinSet Blog _, ?_⟩
      intro x hx
      rcases hx with rfl | hx2
      · exact IntermediateField.subset_adjoinSet Blog _ ⟨(), rfl⟩
      · have hx_s₂ : x = s₂ := Set.mem_singleton_iff.mp hx2
        subst hx_s₂
        have hs₂_expr : s₂ = (toMero (discX ℂ_[p]))⁻¹ * logM * s₁⁻¹ := by
          rw [hlog_eq]
          field_simp [hX_ne, hs₁_ne]
        rw [hs₂_expr]
        have hX_mem : toMero (discX ℂ_[p]) ∈ Blog.adjoinSet (Set.range fun _ : Unit ↦ s₁) :=
          (IntermediateField.le_adjoinSet Blog _)
            ((IntermediateField.le_adjoinSet B _) (toMero_discX_mem_bounded ℂ_[p]))
        have hlog_mem : logM ∈ Blog.adjoinSet (Set.range fun _ : Unit ↦ s₁) :=
          (IntermediateField.le_adjoinSet Blog _)
            (IntermediateField.subset_adjoinSet B _ (Set.mem_singleton _))
        have hs₁_mem : s₁ ∈ Blog.adjoinSet (Set.range fun _ : Unit ↦ s₁) :=
          IntermediateField.subset_adjoinSet Blog _ ⟨(), rfl⟩
        exact mul_mem (mul_mem (inv_mem hX_mem) hlog_mem) (inv_mem hs₁_mem)
    · rw [IntermediateField.adjoinSet_le_iff]
      refine ⟨IntermediateField.le_adjoinSet Blog _, ?_⟩
      rintro _ ⟨⟨⟩, rfl⟩
      exact IntermediateField.subset_adjoinSet Blog _ (by simp)
  have hle1 : Blog.relDegree L ≤ 1 := by
    rw [hL_eq_s₁]
    simpa [Cardinal.mk_unit] using IntermediateField.relDegree_adjoinSet_le Blog (fun _ : Unit ↦ s₁)
  have hfin : Blog.relDegree L < Cardinal.aleph0 :=
    lt_of_le_of_lt hle1 (by simp)
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hfin
  rw [hk] at htower ⊢
  have hnat : 1 + k = 2 := by
    exact_mod_cast htower
  have hk1 : k = 1 := by omega
  rw [hk1, Nat.cast_one]

end PollackHalfLogAlgebraicIndependence

end TruthMines.SupersingularPadicLTranscendence

end
