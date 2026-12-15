import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.NumberTheory.Bertrand
import TruthMines.LittlewoodConjecture.OstrowskiDeloneEquivalenceAndSumsetFactorization

/-!
# Iterated Cauchy–Davenport Ostrowski Suffix Circle Covering and Quantitative Inhomogeneous Twists

This module combines our Phase 17 uniform positive-measure Ostrowski suffix torus packing
(`ostrowski_suffix_positive_measure_box_occupation`) and Phase 18 `1`-digit buffered multi-block
Ostrowski direct-sum factorization (`ostrowskiSuffix_multiblock_sum_mem_and_injective`) with
Mathlib's prime-field Cauchy–Davenport theorem (`ZMod.cauchy_davenport`) and Bertrand's postulate
(`Nat.exists_prime_lt_and_le_two_mul`) to establish four unconditional structural theorems on the
1930 real Littlewood conjecture:

1. **Iterated `(R + 1)`-Fold Cauchy–Davenport Surjectivity on `ZMod p`
   (`finsetMultiSum`, `mem_finsetMultiSum_iff`, `zmod_iterated_cauchy_davenport`,
   `zmod_iterated_cauchy_davenport_surjective`)**:
   - Proves for every prime `p` and any `R + 1` nonempty subsets `B₀, …, B_R ⊆ ZMod p` that
     `min p ((∑_{i=0}^R (|B_i| - 1)) + 1) ≤ |B₀ + ⋯ + B_R|`, and hence whenever
     `p ≤ (∑_{i=0}^R (|B_i| - 1)) + 1`, the `(R + 1)`-fold Minkowski sumset equals all of
     `ZMod p`.

2. **Uniform `(3 η₀ / 8) p` Quantized `ZMod p` Residue Occupation per Ostrowski Suffix Block
   (`torusBin`, `torusRes`, `ostrowski_suffix_zmod_residue_card_lower_bound`)**:
   - Proves for **every** irrational `α ∈ ℝ \ ℚ` (requiring zero `Bad(ℝ)` hypothesis) and **every**
     `β ∈ ℝ` that under any putative asymptotic lower bound `q ‖q α‖ ‖q β‖ ≥ η₀ > 0` (`q ≥ N₀`),
     every Ostrowski suffix block `S(u, U)` at `u ≥ N₀ + 3` with `6 p · Q_u(α) ≤ Q_{U+1}(α)`
     occupies at least `(3 η₀ / 8) p` distinct residue classes `⌊p · fract(q β)⌋₊ ∈ ZMod p`
     (and at least `(3 η₀ / 8) p - 1` distinct residue classes on `S(u, U) \ {0}`).

3. **Universal Ostrowski Suffix Circle `ε`-Covering & Contrapositive Phase-Omission Criterion
   (`ostrowskiSuffix_multiblock_prime_circle_covering`,
   `ostrowskiSuffix_everywhere_dense_circle_of_not_littlewoodPair`,
   `littlewoodPair_of_ostrowskiSuffix_phase_omission`)**:
   - Proves unconditionally on `(ℝ \ ℚ) × ℝ` (with zero `Bad(ℝ)` hypothesis) that if
     `¬ LittlewoodPair α β`, then for **every** base valuation `u₀ ∈ ℕ`, **every** target phase
     `γ ∈ ℝ`, and **every** `ε > 0`, there exists `q ≥ Q_{u₀}(α)` with `u₀ ≤ v_α(q)`,
     `‖q α‖ < 1 / Q_{u₀}(α)`, and `‖q β - γ‖ < ε` (in stark contrast to single convergents
     `Q_m(α) β mod 1`, which are strictly repelled from every rational point by Phase 14).
   - Equivalently, omitting **any** open arc `(γ - ε, γ + ε) ⊆ ℝ / ℤ` along high-Ostrowski-valuation
     phases `{q β mod 1 : q ≥ 1, u₀ ≤ v_α(q)}` unconditionally implies `LittlewoodPair α β`.

4. **Bertrand-Postulate Explicit Polynomial-Scale Inhomogeneous Twist Bound on `Bad(ℝ)` & `(√2, √3)`
   (`bad_polynomial_inhomogeneous_ostrowski_covering`,
   `sqrt2_sqrt3_polynomial_inhomogeneous_ostrowski_covering`)**:
   - Combines Bertrand's postulate (`n < p ≤ 2 n`) with minimal continued-fraction scale selection
     to prove that for every `α ∈ Bad(ℝ)` (`gaussPQ (fract α) n ≤ M`) and `β ∈ ℝ` with
     `q ‖q α‖ ‖q β‖ ≥ η₀ > 0` (`q ≥ N₀`), setting `R = ⌊4 / η₀⌋₊`, **every** `u₀ ≥ N₀ + 3`,
     **every** `γ ∈ ℝ`, and **every** `ε ∈ (0, 1]` admit an integer `q ≥ Q_{u₀}(α)` simultaneously
     satisfying `u₀ ≤ v_α(q)`, `‖q α‖ < 1 / Q_{u₀}(α)`, `‖q β - γ‖ < ε`,
     `q < (108 (M + 1)² (R + 1) / ε)^{R + 1} · Q_{u₀}(α)`, and
     `q · ‖q α‖ · ‖q β - γ‖^{R + 1} < (108 (M + 1)² (R + 1))^{R + 1}`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.LittlewoodConjecture

/-! ## Section 1: Iterated `(R + 1)`-Fold Minkowski Sumset & Cauchy–Davenport Surjectivity on `ZMod p` -/

section IteratedCauchyDavenport

open scoped Pointwise

/-- Iterated `(R + 1)`-fold Minkowski sumset `B 0 + B 1 + ⋯ + B R` in an additive commutative monoid. -/
def finsetMultiSum {G : Type*} [DecidableEq G] [AddCommMonoid G]
    (B : ℕ → Finset G) : ℕ → Finset G
  | 0 => B 0
  | R + 1 => finsetMultiSum B R + B (R + 1)

/-- Elementwise characterization of `finsetMultiSum B R` as sums of `(R + 1)` block selectors. -/
theorem mem_finsetMultiSum_iff {G : Type*} [DecidableEq G] [AddCommMonoid G]
    (B : ℕ → Finset G) (R : ℕ) (z : G) :
    z ∈ finsetMultiSum B R ↔
      ∃ xSeq : ℕ → G, (∀ i < R + 1, xSeq i ∈ B i) ∧
        ∑ i ∈ Finset.range (R + 1), xSeq i = z := by
  induction R generalizing z with
  | zero =>
      dsimp [finsetMultiSum]
      constructor
      · intro hz
        exact ⟨fun _ => z, fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; exact hz, by simp⟩
      · rintro ⟨xSeq, hx, hsum⟩
        simp only [Finset.sum_singleton] at hsum
        rw [← hsum]
        exact hx 0 (by omega)
  | succ s ih =>
      dsimp [finsetMultiSum]
      rw [Finset.mem_add]
      constructor
      · rintro ⟨y, hy, b, hb, rfl⟩
        obtain ⟨xSeq₀, hx₀, hsum₀⟩ := (ih y).mp hy
        refine ⟨fun i => if i = s + 1 then b else xSeq₀ i, ?_, ?_⟩
        · intro i hi
          by_cases his : i = s + 1
          · subst his; simp [hb]
          · simp only [his, ↓reduceIte]; exact hx₀ i (by omega)
        · rw [Finset.sum_range_succ]
          have hlow : ∑ i ∈ Finset.range (s + 1),
              (if i = s + 1 then b else xSeq₀ i) = ∑ i ∈ Finset.range (s + 1), xSeq₀ i := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hne : i ≠ s + 1 := by
              have := Finset.mem_range.mp hi; omega
            simp [hne]
          rw [hlow, hsum₀]
          simp
      · rintro ⟨xSeq, hx, hsum⟩
        refine ⟨∑ i ∈ Finset.range (s + 1), xSeq i,
          (ih _).mpr ⟨xSeq, fun i hi => hx i (by omega), rfl⟩,
          xSeq (s + 1), hx (s + 1) (by omega), ?_⟩
        rw [← Finset.sum_range_succ, hsum]

/-- `finsetMultiSum B R` is nonempty whenever every summand `B i` (`i < R + 1`) is nonempty. -/
theorem finsetMultiSum_nonempty {G : Type*} [DecidableEq G] [AddCommMonoid G]
    {B : ℕ → Finset G} {R : ℕ} (hne : ∀ i < R + 1, (B i).Nonempty) :
    (finsetMultiSum B R).Nonempty := by
  induction R with
  | zero => exact hne 0 (by omega)
  | succ s ih =>
      dsimp [finsetMultiSum]
      exact (ih (fun i hi => hne i (by omega))).add (hne (s + 1) (by omega))

/-- **Iterated `(R + 1)`-Fold Cauchy–Davenport Theorem on `ZMod p`**:
for any prime `p` and nonempty subsets `B 0, …, B R ⊆ ZMod p`,
`min p ((∑_{i=0}^R (|B i| - 1)) + 1) ≤ |B 0 + ⋯ + B R|`. -/
theorem zmod_iterated_cauchy_davenport {p : ℕ} (hp : p.Prime)
    (B : ℕ → Finset (ZMod p)) (R : ℕ)
    (hne : ∀ i < R + 1, (B i).Nonempty) :
    min p ((∑ i ∈ Finset.range (R + 1), ((B i).card - 1)) + 1) ≤
      (finsetMultiSum B R).card := by
  induction R with
  | zero =>
      dsimp [finsetMultiSum]
      simp only [Finset.sum_singleton]
      have h1 : 1 ≤ (B 0).card := Finset.Nonempty.card_pos (hne 0 (by omega))
      rw [Nat.sub_add_cancel h1]
      exact Nat.min_le_right p (B 0).card
  | succ s ih =>
      dsimp [finsetMultiSum]
      have hSs_ne : (finsetMultiSum B s).Nonempty :=
        finsetMultiSum_nonempty (fun i hi => hne i (by omega))
      have hBs_ne : (B (s + 1)).Nonempty := hne (s + 1) (by omega)
      have h1 : 1 ≤ (B (s + 1)).card := Finset.Nonempty.card_pos hBs_ne
      have hih := ih (fun i hi => hne i (by omega))
      have hcd := ZMod.cauchy_davenport hp hSs_ne hBs_ne
      rw [Finset.sum_range_succ]
      omega

/-- **Iterated Cauchy–Davenport Surjectivity Criterion on `ZMod p`**:
whenever `p` is prime, every `B i` (`i < R + 1`) is nonempty, and
`p ≤ (∑_{i=0}^R (|B i| - 1)) + 1`, the `(R + 1)`-fold Minkowski sumset `finsetMultiSum B R`
has cardinality `p` and contains **every** residue `z : ZMod p`, yielding a representation
`z = ∑_{i=0}^R xSeq i` with `xSeq i ∈ B i`. -/
theorem zmod_iterated_cauchy_davenport_surjective {p : ℕ} (hp : p.Prime)
    (B : ℕ → Finset (ZMod p)) (R : ℕ)
    (hne : ∀ i < R + 1, (B i).Nonempty)
    (hsum : p ≤ (∑ i ∈ Finset.range (R + 1), ((B i).card - 1)) + 1) :
    (finsetMultiSum B R).card = p ∧
      ∀ z : ZMod p, ∃ xSeq : ℕ → ZMod p,
        (∀ i < R + 1, xSeq i ∈ B i) ∧ ∑ i ∈ Finset.range (R + 1), xSeq i = z := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcd := zmod_iterated_cauchy_davenport hp B R hne
  have hp_le : p ≤ (finsetMultiSum B R).card :=
    le_trans (le_min le_rfl hsum) hcd
  have hle_p : (finsetMultiSum B R).card ≤ p := by
    have h := Finset.card_le_univ (finsetMultiSum B R)
    rwa [ZMod.card p] at h
  have hcard : (finsetMultiSum B R).card = p := by omega
  have huniv : finsetMultiSum B R = Finset.univ :=
    Finset.eq_univ_of_card (finsetMultiSum B R) (by rw [ZMod.card p, hcard])
  refine ⟨hcard, fun z => ?_⟩
  apply (mem_finsetMultiSum_iff B R z).mp
  rw [huniv]
  exact Finset.mem_univ z

end IteratedCauchyDavenport

/-! ## Section 2: Quantized `ZMod p` Torus Bins & Uniform `(3 η₀ / 8) p` Suffix Residue Occupation -/

/-- Quantized `p`-bin index `⌊p · fract x⌋₊ ∈ {0, …, p - 1}` of a real phase `x : ℝ`. -/
noncomputable def phaseBin (p : ℕ) (x : ℝ) : ℕ :=
  Nat.floor ((p : ℝ) * Int.fract x)

/-- Quantized `p`-bin index `⌊p · fract(q β)⌋₊` of the `q`-th multiple of `β`. -/
noncomputable def torusBin (p : ℕ) (β : ℝ) (q : ℕ) : ℕ :=
  phaseBin p ((q : ℝ) * β)

/-- Residue class `(⌊p · fract(q β)⌋₊ : ZMod p)` of the `q`-th multiple of `β`. -/
noncomputable def torusRes (p : ℕ) (β : ℝ) (q : ℕ) : ZMod p :=
  (torusBin p β q : ZMod p)

/-- Range and `1 / p` circle-approximation properties of `phaseBin p x`. -/
theorem phaseBin_lt_and_approx {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    phaseBin p x < p ∧
      0 ≤ x - (⌊x⌋ : ℝ) - (phaseBin p x : ℝ) / (p : ℝ) ∧
      x - (⌊x⌋ : ℝ) - (phaseBin p x : ℝ) / (p : ℝ) < 1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hp
  have hnonneg : 0 ≤ (p : ℝ) * Int.fract x :=
    mul_nonneg (le_of_lt hp_pos) (Int.fract_nonneg x)
  have hlt_p : (p : ℝ) * Int.fract x < (p : ℝ) := by
    calc (p : ℝ) * Int.fract x < (p : ℝ) * 1 :=
          mul_lt_mul_of_pos_left (Int.fract_lt_one x) hp_pos
      _ = (p : ℝ) := mul_one _
  have hfl_le : (phaseBin p x : ℝ) ≤ (p : ℝ) * Int.fract x :=
    Nat.floor_le hnonneg
  have hfl_lt : (p : ℝ) * Int.fract x < (phaseBin p x : ℝ) + 1 :=
    Nat.lt_floor_add_one ((p : ℝ) * Int.fract x)
  have hbin_lt : phaseBin p x < p := by
    by_contra hge; push Not at hge
    have hp_le : (p : ℝ) ≤ (phaseBin p x : ℝ) := by exact_mod_cast hge
    linarith
  have hfr_eq : Int.fract x = x - (⌊x⌋ : ℝ) := by
    have h := Int.fract_add_floor x
    linarith
  have hlo : (phaseBin p x : ℝ) / (p : ℝ) ≤ Int.fract x := by
    rw [div_le_iff₀ hp_pos, mul_comm]
    exact hfl_le
  have hhi : Int.fract x < ((phaseBin p x : ℝ) + 1) / (p : ℝ) := by
    rw [lt_div_iff₀ hp_pos, mul_comm]
    exact hfl_lt
  have hsplit : ((phaseBin p x : ℝ) + 1) / (p : ℝ) =
      (phaseBin p x : ℝ) / (p : ℝ) + 1 / (p : ℝ) := add_div _ _ _
  refine ⟨hbin_lt, ?_, ?_⟩
  · rw [← hfr_eq]; linarith
  · rw [← hfr_eq]; linarith

private lemma card_image_torusRes_eq_card_image_torusBin {p : ℕ} (hp : 1 ≤ p)
    (β : ℝ) (T : Finset ℕ) :
    (Finset.image (torusRes p β) T).card = (Finset.image (torusBin p β) T).card := by
  have : NeZero p := ⟨by omega⟩
  have himg : Finset.image (torusRes p β) T =
      Finset.image (fun k : ℕ => (k : ZMod p)) (Finset.image (torusBin p β) T) := by
    rw [Finset.image_image]; rfl
  have hinj : Set.InjOn (fun k : ℕ => (k : ZMod p))
      (Finset.image (torusBin p β) T : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_image] at hk₁ hk₂
    rcases hk₁ with ⟨q₁, _, rfl⟩
    rcases hk₂ with ⟨q₂, _, rfl⟩
    have hlt₁ : torusBin p β q₁ < p := (phaseBin_lt_and_approx hp _).1
    have hlt₂ : torusBin p β q₂ < p := (phaseBin_lt_and_approx hp _).1
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
  rw [himg, Finset.card_image_of_injOn hinj]

private lemma fract_irrational_bounds_cd {α : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) :
    (∀ r : ℚ, (r : ℝ) ≠ Int.fract α) ∧ 0 < Int.fract α ∧ Int.fract α < 1 := by
  have hfirr : ∀ r : ℚ, (r : ℝ) ≠ Int.fract α := by
    intro r hr
    apply hirr (r + (⌊α⌋ : ℚ))
    push_cast; rw [hr]; exact Int.fract_add_floor α
  have hf_pos : 0 < Int.fract α :=
    lt_of_le_of_ne (Int.fract_nonneg α) (by simpa using hfirr 0)
  exact ⟨hfirr, hf_pos, Int.fract_lt_one α⟩

private lemma floor_div_ne_of_gt_abs_sub_cd {x₁ x₂ δ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hδ : 0 < δ) (hsep : δ < |x₁ - x₂|) :
    Nat.floor (x₁ / δ) ≠ Nat.floor (x₂ / δ) := by
  intro heq
  let k := Nat.floor (x₁ / δ)
  have h1_lo : (k : ℝ) ≤ x₁ / δ := Nat.floor_le (div_nonneg hx₁ (le_of_lt hδ))
  have h1_hi : x₁ / δ < (k : ℝ) + 1 := Nat.lt_floor_add_one (x₁ / δ)
  have h2_lo : (k : ℝ) ≤ x₂ / δ := by
    dsimp [k]; rw [heq]; exact Nat.floor_le (div_nonneg hx₂ (le_of_lt hδ))
  have h2_hi : x₂ / δ < (k : ℝ) + 1 := by
    dsimp [k]; rw [heq]; exact Nat.lt_floor_add_one (x₂ / δ)
  have habs_div : |x₁ / δ - x₂ / δ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have habs_eq : |x₁ - x₂| / δ < 1 := by
    have : x₁ / δ - x₂ / δ = (x₁ - x₂) / δ := by ring
    rw [this, abs_div, abs_of_pos hδ] at habs_div
    exact habs_div
  have : |x₁ - x₂| < δ := by rwa [div_lt_one hδ] at habs_eq
  linarith

private lemma torusBin_fiber_card_le {S : Finset ℕ} {β δ : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hδ : 0 < δ)
    (hinj_fine : Set.InjOn (fun q : ℕ => Nat.floor (Int.fract ((q : ℝ) * β) / δ)) (S : Set ℕ))
    (k : ℕ) :
    ((S.filter (fun q => torusBin p β q = k)).card : ℝ) ≤ 1 / ((p : ℝ) * δ) + 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hp
  have hpδ_pos : 0 < (p : ℝ) * δ := mul_pos hp_pos hδ
  let fine : ℕ → ℕ := fun q => Nat.floor (Int.fract ((q : ℝ) * β) / δ)
  let F := S.filter (fun q => torusBin p β q = k)
  let a : ℕ := Nat.floor ((k : ℝ) / ((p : ℝ) * δ))
  let c : ℕ := Nat.floor (((k : ℝ) + 1) / ((p : ℝ) * δ))
  have hac : a ≤ c :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) (le_of_lt hpδ_pos))
  have hsub : Finset.image (fun q => fine q - a) F ⊆ Finset.range (c - a + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨q, hqF, rfl⟩
    simp only [F, Finset.mem_filter] at hqF
    rcases hqF with ⟨_, hbin⟩
    have hnonneg : 0 ≤ (p : ℝ) * Int.fract ((q : ℝ) * β) :=
      mul_nonneg (le_of_lt hp_pos) (Int.fract_nonneg _)
    have hfl_le : (k : ℝ) ≤ (p : ℝ) * Int.fract ((q : ℝ) * β) := by
      rw [← hbin]; exact Nat.floor_le hnonneg
    have hfl_lt : (p : ℝ) * Int.fract ((q : ℝ) * β) < (k : ℝ) + 1 := by
      rw [← hbin]; exact Nat.lt_floor_add_one _
    have hdiv_eq : ((p : ℝ) * Int.fract ((q : ℝ) * β)) / ((p : ℝ) * δ) =
        Int.fract ((q : ℝ) * β) / δ :=
      mul_div_mul_left _ _ (ne_of_gt hp_pos)
    have hfine_le : fine q ≤ c := by
      apply Nat.floor_mono
      rw [← hdiv_eq]
      exact div_le_div_of_nonneg_right (le_of_lt hfl_lt) (le_of_lt hpδ_pos)
    exact Finset.mem_range.mpr (by omega)
  have hinj_shift : Set.InjOn (fun q => fine q - a) (F : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hq₁F : q₁ ∈ F := hq₁
    have hq₂F : q₂ ∈ F := hq₂
    simp only [F, Finset.mem_filter] at hq₁F hq₂F
    have hge : ∀ q : ℕ, torusBin p β q = k → a ≤ fine q := by
      intro q hbin
      have hnonneg : 0 ≤ (p : ℝ) * Int.fract ((q : ℝ) * β) :=
        mul_nonneg (le_of_lt hp_pos) (Int.fract_nonneg _)
      have hfl_le : (k : ℝ) ≤ (p : ℝ) * Int.fract ((q : ℝ) * β) := by
        rw [← hbin]; exact Nat.floor_le hnonneg
      have hdiv_eq : ((p : ℝ) * Int.fract ((q : ℝ) * β)) / ((p : ℝ) * δ) =
          Int.fract ((q : ℝ) * β) / δ :=
        mul_div_mul_left _ _ (ne_of_gt hp_pos)
      apply Nat.floor_mono
      rw [← hdiv_eq]
      exact div_le_div_of_nonneg_right hfl_le (le_of_lt hpδ_pos)
    have ha₁ := hge q₁ hq₁F.2
    have ha₂ := hge q₂ hq₂F.2
    dsimp only at heq
    have hfeq : fine q₁ = fine q₂ := by omega
    exact hinj_fine hq₁F.1 hq₂F.1 hfeq
  have hcard_nat : F.card ≤ c - a + 1 := by
    calc F.card = (Finset.image (fun q => fine q - a) F).card :=
          (Finset.card_image_of_injOn hinj_shift).symm
      _ ≤ (Finset.range (c - a + 1)).card := Finset.card_le_card hsub
      _ = c - a + 1 := Finset.card_range _
  have hc_le : (c : ℝ) ≤ ((k : ℝ) + 1) / ((p : ℝ) * δ) :=
    Nat.floor_le (div_nonneg (by positivity) (le_of_lt hpδ_pos))
  have ha_gt : (k : ℝ) / ((p : ℝ) * δ) < (a : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hcast : ((c - a + 1 : ℕ) : ℝ) = (c : ℝ) - (a : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hac, Nat.cast_one]
  have hcard_r : (F.card : ℝ) ≤ (c : ℝ) - (a : ℝ) + 1 := by
    rw [← hcast]; exact_mod_cast hcard_nat
  have hdiff : ((k : ℝ) + 1) / ((p : ℝ) * δ) - (k : ℝ) / ((p : ℝ) * δ) =
      1 / ((p : ℝ) * δ) := by ring
  linarith

private lemma zmod_residue_algebra_bound {η₀ P Qu QU Sc Bc : ℝ}
    (hη₀ : 0 < η₀) (hη2 : η₀ ≤ 2) (hP : 0 < P) (hQu : 0 < Qu) (hQU : 0 < QU)
    (hBc : 0 ≤ Bc)
    (hcard : QU ≤ Qu * Sc)
    (hscale : 6 * P * Qu ≤ QU)
    (hSc : Sc ≤ Bc * (1 / (P * (η₀ * Qu / (2 * QU))) + 2)) :
    3 * η₀ * P / 8 ≤ Bc := by
  have hinv : 1 / (P * (η₀ * Qu / (2 * QU))) = 2 * QU / (P * η₀ * Qu) := by
    field_simp [ne_of_gt hP, ne_of_gt hη₀, ne_of_gt hQu, ne_of_gt hQU]
  rw [hinv] at hSc
  have hfac : 2 * QU / (P * η₀ * Qu) + 2 ≤ 8 * QU / (3 * P * η₀ * Qu) := by
    rw [show 2 * QU / (P * η₀ * Qu) + 2 =
        (6 * QU + 6 * P * η₀ * Qu) / (3 * P * η₀ * Qu) by
      field_simp [ne_of_gt hP, ne_of_gt hη₀, ne_of_gt hQu]
      ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : P * η₀ * Qu ≤ 2 * P * Qu := by
      have := mul_le_mul_of_nonneg_left hη2 (le_of_lt hP)
      have := mul_le_mul_of_nonneg_right this (le_of_lt hQu)
      linarith
    linarith
  have hmain : QU ≤ Qu * (Bc * (8 * QU / (3 * P * η₀ * Qu))) := by
    calc QU ≤ Qu * Sc := hcard
      _ ≤ Qu * (Bc * (2 * QU / (P * η₀ * Qu) + 2)) :=
          mul_le_mul_of_nonneg_left hSc (le_of_lt hQu)
      _ ≤ Qu * (Bc * (8 * QU / (3 * P * η₀ * Qu))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac hBc) (le_of_lt hQu)
  have hrew : Qu * (Bc * (8 * QU / (3 * P * η₀ * Qu))) =
      (Bc * 8 / (3 * P * η₀)) * QU := by
    field_simp [ne_of_gt hP, ne_of_gt hη₀, ne_of_gt hQu]
  rw [hrew] at hmain
  have h1 : 1 ≤ Bc * 8 / (3 * P * η₀) := by
    have hmul : 1 * QU ≤ (Bc * 8 / (3 * P * η₀)) * QU := by
      rw [one_mul]; exact hmain
    exact le_of_mul_le_mul_right hmul hQU
  rw [le_div_iff₀ (by positivity)] at h1
  linarith

/-- **Uniform `(3 η₀ / 8) p` Quantized `ZMod p` Residue Occupation per Ostrowski Suffix Block**:
for **every** irrational `α ∈ ℝ \ ℚ` (zero `Bad(ℝ)` hypothesis) and **every** `β ∈ ℝ`, under any
asymptotic lower bound `∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q α‖ ‖q β‖` (`η₀ > 0`), for every integer
`p ≥ 1` and scales `N₀ + 3 ≤ u ≤ U` satisfying `6 p · Q_u(α) ≤ Q_{U+1}(α)`:
1. `3 η₀ p / 8 ≤ |(Finset.image (torusRes p β) S)|`, and
2. `3 η₀ p / 8 - 1 ≤ |(Finset.image (torusRes p β) (S.erase 0))|`,
where `S = ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U`. -/
theorem ostrowski_suffix_zmod_residue_card_lower_bound {α β η₀ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (hη₀ : 0 < η₀) {N₀ : ℕ}
    (hco : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    {p u U : ℕ} (hp : 1 ≤ p) (hu : N₀ + 3 ≤ u) (hU : u ≤ U)
    (hscale : 6 * p * gaussConvDen α u ≤ gaussConvDen α (U + 1)) :
    let S := ostrowskiSuffixFinset (gaussPQ (Int.fract α)) u U
    3 * η₀ * (p : ℝ) / 8 ≤ ((Finset.image (torusRes p β) S).card : ℝ) ∧
      3 * η₀ * (p : ℝ) / 8 - 1 ≤ ((Finset.image (torusRes p β) (S.erase 0)).card : ℝ) := by
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds_cd hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  have hη_le2 : η₀ ≤ 2 :=
    (ostrowski_suffix_positive_measure_box_occupation hirr hη₀ hco).1
  let S := ostrowskiSuffixFinset b u U
  let δ : ℝ := η₀ * (gaussConvDen α u : ℝ) / (2 * (gaussConvDen α (U + 1) : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hp
  have hQu_pos : (0 : ℝ) < (gaussConvDen α u : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb u).1
  have hQU_pos : (0 : ℝ) < (gaussConvDen α (U + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb (U + 1)).1
  have hδ_pos : 0 < δ := div_pos (mul_pos hη₀ hQu_pos) (mul_pos two_pos hQU_pos)
  have hinj_fine : Set.InjOn
      (fun q : ℕ => Nat.floor (Int.fract ((q : ℝ) * β) / δ)) (S : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    by_contra hne
    have hsep := ostrowski_suffix_delone_separation hirr hη₀ hco hu hU hq₁ hq₂ hne
    have hfract_ge :
        nearestIntDist (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) ≤
          |Int.fract ((q₁ : ℝ) * β) - Int.fract ((q₂ : ℝ) * β)| := by
      have hid : (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β) -
          (((⌊(q₁ : ℝ) * β⌋ - ⌊(q₂ : ℝ) * β⌋ : ℤ)) : ℝ) =
          Int.fract ((q₁ : ℝ) * β) - Int.fract ((q₂ : ℝ) * β) := by
        have hf1 := Int.fract_add_floor ((q₁ : ℝ) * β)
        have hf2 := Int.fract_add_floor ((q₂ : ℝ) * β)
        push_cast; linarith
      have hnd := nearestIntDist_le_abs_sub_int (((q₁ : ℤ) - (q₂ : ℤ) : ℝ) * β)
        (⌊(q₁ : ℝ) * β⌋ - ⌊(q₂ : ℝ) * β⌋)
      rwa [hid] at hnd
    exact floor_div_ne_of_gt_abs_sub_cd
      (Int.fract_nonneg _) (Int.fract_nonneg _) hδ_pos (lt_of_lt_of_le hsep hfract_ge) hfeq
  let Bnat := Finset.image (torusBin p β) S
  have hbiu : S = Bnat.biUnion (fun k => S.filter (fun q => torusBin p β q = k)) := by
    ext q
    simp only [Bnat, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hq
      exact ⟨torusBin p β q, ⟨q, hq, rfl⟩, hq, rfl⟩
    · rintro ⟨_, _, hq, _⟩
      exact hq
  have hdisj : Set.PairwiseDisjoint (Bnat : Set ℕ)
      (fun k => S.filter (fun q => torusBin p β q = k)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_filter] at hq₁ hq₂
    exact hne (hq₁.2.symm.trans hq₂.2)
  have hsum_card : S.card = ∑ k ∈ Bnat, (S.filter (fun q => torusBin p β q = k)).card := by
    conv_lhs => rw [hbiu]
    exact Finset.card_biUnion hdisj
  have hScard_le : (S.card : ℝ) ≤ (Bnat.card : ℝ) * (1 / ((p : ℝ) * δ) + 2) := by
    have hcast_sum : (S.card : ℝ) =
        ∑ k ∈ Bnat, ((S.filter (fun q => torusBin p β q = k)).card : ℝ) := by
      exact_mod_cast hsum_card
    rw [hcast_sum]
    calc ∑ k ∈ Bnat, ((S.filter (fun q => torusBin p β q = k)).card : ℝ)
        ≤ ∑ _k ∈ Bnat, (1 / ((p : ℝ) * δ) + 2) :=
          Finset.sum_le_sum (fun k _ => torusBin_fiber_card_le hp hδ_pos hinj_fine k)
      _ = (Bnat.card : ℝ) * (1 / ((p : ℝ) * δ) + 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hcard_lo, _⟩ := ostrowskiSuffixFinset_card_sandwich hb (by omega) hU
  have hcard_r : (gaussConvDen α (U + 1) : ℝ) ≤ (gaussConvDen α u : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hcard_lo
  have hscale_r : 6 * (p : ℝ) * (gaussConvDen α u : ℝ) ≤ (gaussConvDen α (U + 1) : ℝ) := by
    exact_mod_cast hscale
  have hBnat_lb : 3 * η₀ * (p : ℝ) / 8 ≤ (Bnat.card : ℝ) :=
    zmod_residue_algebra_bound hη₀ hη_le2 hp_pos hQu_pos hQU_pos (Nat.cast_nonneg _)
      hcard_r hscale_r hScard_le
  have hres_eq : (Finset.image (torusRes p β) S).card = Bnat.card :=
    card_image_torusRes_eq_card_image_torusBin hp β S
  dsimp only
  have hB_lb : 3 * η₀ * (p : ℝ) / 8 ≤ ((Finset.image (torusRes p β) S).card : ℝ) := by
    rwa [hres_eq]
  have herase_sub :
      Finset.image (torusRes p β) S ⊆
        insert (torusRes p β 0) (Finset.image (torusRes p β) (S.erase 0)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
    by_cases hq0 : q = 0
    · subst hq0; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hq0, hq⟩, rfl⟩)
  have hcard_ins :
      (Finset.image (torusRes p β) S).card ≤
        (Finset.image (torusRes p β) (S.erase 0)).card + 1 :=
    le_trans (Finset.card_le_card herase_sub) (Finset.card_insert_le _ _)
  have hcard_ins_r :
      ((Finset.image (torusRes p β) S).card : ℝ) ≤
        ((Finset.image (torusRes p β) (S.erase 0)).card : ℝ) + 1 := by
    exact_mod_cast hcard_ins
  exact ⟨hB_lb, by linarith⟩

/-! ## Section 3: Multi-Block Buffered Cauchy–Davenport Circle Covering & Universal Suffix Denseness -/

private lemma cfDen_ge_add_two_cd {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) :
    ∀ n : ℕ, n + 2 ≤ cfDen b (n + 2)
  | 0 => by
      dsimp [cfDen]
      have : 1 ≤ b 1 * b 0 := Nat.mul_pos (hb 1) (hb 0)
      omega
  | n + 1 => by
      have ih := cfDen_ge_add_two_cd hb n
      have hpos : 1 ≤ cfDen b (n + 1) := (cfDen_pos hb (n + 1)).1
      have hrec : cfDen b (n + 1 + 2) = b (n + 2) * cfDen b (n + 2) + cfDen b (n + 1) := rfl
      have hmul : n + 2 ≤ b (n + 2) * cfDen b (n + 2) :=
        le_trans ih (Nat.le_mul_of_pos_left _ (hb (n + 2)))
      rw [hrec]; omega

private lemma cfDen_le_succ_cd {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) (k : ℕ) :
    cfDen b k ≤ cfDen b (k + 1) := by
  rcases k with _ | m
  · dsimp [cfDen]; exact hb 0
  · have hrec : cfDen b (m + 1 + 1) = b (m + 1) * cfDen b (m + 1) + cfDen b m := rfl
    have hmul : cfDen b (m + 1) ≤ b (m + 1) * cfDen b (m + 1) :=
      Nat.le_mul_of_pos_left _ (hb (m + 1))
    rw [hrec]; omega

private lemma cfDen_mono_cd {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n) {m n : ℕ} (h : m ≤ n) :
    cfDen b m ≤ cfDen b n := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans ih (cfDen_le_succ_cd hb k)

private lemma ostrowskiSuffix_nonzero_val_and_ge_cfDen {b : ℕ → ℕ} (hb : ∀ n, 1 ≤ b n)
    {u U q : ℕ} (hq : q ∈ ostrowskiSuffixFinset b u U) (hq0 : q ≠ 0) :
    u ≤ ostrowskiValSeq b q ∧ cfDen b u ≤ q := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  obtain ⟨hv_pos, _, _⟩ := ostrowskiValSeq_spec hb hq1
  simp only [ostrowskiSuffixFinset, Finset.mem_filter] at hq
  have hu_le : u ≤ ostrowskiValSeq b q := by
    by_contra hlt; push Not at hlt
    have hz := hq.2 (ostrowskiValSeq b q) hlt
    omega
  obtain ⟨hvan, hsum, _, _, _⟩ := ostrowskiDigit_spec hb q
  let w := ostrowskiValSeq b q
  have hw_lt : w < q + 2 := by
    by_contra hge; push Not at hge
    have hz := hvan w (by omega)
    dsimp [w] at hz
    omega
  have hsingle : ostrowskiDigit b q w * cfDen b w ≤ q := by
    calc ostrowskiDigit b q w * cfDen b w
        ≤ ∑ m ∈ Finset.range (q + 2), ostrowskiDigit b q m * cfDen b m :=
          Finset.single_le_sum (f := fun m => ostrowskiDigit b q m * cfDen b m)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hw_lt)
      _ = q := hsum
  have hcf_w : cfDen b w ≤ ostrowskiDigit b q w * cfDen b w := by
    calc cfDen b w = 1 * cfDen b w := (Nat.one_mul _).symm
      _ ≤ ostrowskiDigit b q w * cfDen b w := Nat.mul_le_mul_right _ hv_pos
  exact ⟨hu_le, le_trans (cfDen_mono_cd hb hu_le) (le_trans hcf_w hsingle)⟩

private lemma cauchy_davenport_sum_threshold {η₀ : ℝ} (hη₀ : 0 < η₀)
    {R p : ℕ} (hR : R = Nat.floor (4 / η₀)) (hp8 : 8 * (R + 1) ≤ p)
    {B : ℕ → Finset (ZMod p)}
    (hcard : ∀ i < R + 1, 3 * η₀ * (p : ℝ) / 8 - 1 ≤ ((B i).card : ℝ)) :
    (∀ i < R + 1, (B i).Nonempty) ∧
      p ≤ (∑ i ∈ Finset.range (R + 1), ((B i).card - 1)) + 1 := by
  have hR_gt : 4 / η₀ < (R : ℝ) + 1 := by
    rw [hR]; exact Nat.lt_floor_add_one (4 / η₀)
  have hRη : 4 < ((R : ℝ) + 1) * η₀ := by
    rwa [div_lt_iff₀ hη₀] at hR_gt
  have hp_r : 8 * ((R : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast hp8
  have hp_ge_each : ∀ i < R + 1, 2 ≤ (B i).card := by
    intro i hi
    have hbi := hcard i hi
    have hmul : 3 * (((R : ℝ) + 1) * η₀) ≤ 3 * η₀ * (p : ℝ) / 8 := by
      have h1 := mul_le_mul_of_nonneg_left hp_r (show (0 : ℝ) ≤ 3 * η₀ / 8 by positivity)
      linarith
    have hgt11 : (11 : ℝ) < ((B i).card : ℝ) := by linarith
    have : 11 < (B i).card := by exact_mod_cast hgt11
    omega
  have hne : ∀ i < R + 1, (B i).Nonempty := by
    intro i hi
    exact Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hp_ge_each i hi))
  have hsum_r : ((p : ℝ)) < ((∑ i ∈ Finset.range (R + 1), ((B i).card - 1) : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sum]
    have hterm : ∀ i ∈ Finset.range (R + 1),
        3 * η₀ * (p : ℝ) / 8 - 2 ≤ (((B i).card - 1 : ℕ) : ℝ) := by
      intro i hi
      have hi_lt := Finset.mem_range.mp hi
      have h1 : 1 ≤ (B i).card := le_trans (by omega) (hp_ge_each i hi_lt)
      rw [Nat.cast_sub h1, Nat.cast_one]
      linarith [hcard i hi_lt]
    have hsum_ge :
        ((R : ℝ) + 1) * (3 * η₀ * (p : ℝ) / 8 - 2) ≤
          ∑ i ∈ Finset.range (R + 1), (((B i).card - 1 : ℕ) : ℝ) := by
      calc ((R : ℝ) + 1) * (3 * η₀ * (p : ℝ) / 8 - 2)
          = ∑ _i ∈ Finset.range (R + 1), (3 * η₀ * (p : ℝ) / 8 - 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ ≤ ∑ i ∈ Finset.range (R + 1), (((B i).card - 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum hterm
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp_r
    have hprod_gt : (3 / 2 : ℝ) * (p : ℝ) < ((R : ℝ) + 1) * (3 * η₀ * (p : ℝ) / 8) := by
      have h1 : 4 * (3 * (p : ℝ) / 8) < (((R : ℝ) + 1) * η₀) * (3 * (p : ℝ) / 8) :=
        mul_lt_mul_of_pos_right hRη (by positivity)
      linarith
    linarith
  have hlt_nat : p < (∑ i ∈ Finset.range (R + 1), ((B i).card - 1)) + 1 := by
    exact_mod_cast hsum_r
  exact ⟨hne, le_of_lt hlt_nat⟩

/-- **Master Multi-Block Buffered Cauchy–Davenport Circle Covering Theorem**:
for **every** irrational `α ∈ ℝ \ ℚ`, **every** `β ∈ ℝ`, and any asymptotic lower bound
`∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q α‖ ‖q β‖` (`η₀ > 0`), set `R = ⌊4 / η₀⌋₊`. For any prime
`p ≥ 8 (R + 1)` and any `1`-digit buffered scale tower `(uSeq, vSeq)` satisfying
`N₀ + 3 ≤ uSeq 0`, `uSeq i ≤ vSeq i`, `vSeq i + 2 ≤ uSeq (i + 1)`, and
`6 p · Q_{uSeq i}(α) ≤ Q_{vSeq i + 1}(α)` (`i < R + 1`), **every** target phase `γ ∈ ℝ` admits
an integer `q ∈ ostrowskiSuffixFinset (gaussPQ (Int.fract α)) (uSeq 0) (vSeq R)` such that:
1. `Q_{uSeq 0}(α) ≤ q`,
2. `uSeq 0 ≤ ostrowskiVal α q`,
3. `‖q α‖ < 1 / Q_{uSeq 0}(α)`, and
4. `‖q β - γ‖ < (R + 1) / p`. -/
theorem ostrowskiSuffix_multiblock_prime_circle_covering {α β η₀ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α) (hη₀ : 0 < η₀) {N₀ : ℕ}
    (hco : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    {p : ℕ} (hp_prime : p.Prime)
    (hp8 : 8 * (Nat.floor (4 / η₀) + 1) ≤ p)
    {uSeq vSeq : ℕ → ℕ}
    (hu0 : N₀ + 3 ≤ uSeq 0)
    (huv : ∀ i, uSeq i ≤ vSeq i)
    (hbuf : ∀ i, vSeq i + 2 ≤ uSeq (i + 1))
    (hscale : ∀ i < Nat.floor (4 / η₀) + 1,
      6 * p * gaussConvDen α (uSeq i) ≤ gaussConvDen α (vSeq i + 1))
    (γ : ℝ) :
    let R := Nat.floor (4 / η₀)
    ∃ q ∈ ostrowskiSuffixFinset (gaussPQ (Int.fract α)) (uSeq 0) (vSeq R),
      gaussConvDen α (uSeq 0) ≤ q ∧
        uSeq 0 ≤ ostrowskiVal α q ∧
        nearestIntDist ((q : ℝ) * α) < 1 / (gaussConvDen α (uSeq 0) : ℝ) ∧
        nearestIntDist ((q : ℝ) * β - γ) < ((R : ℝ) + 1) / (p : ℝ) := by
  classical
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds_cd hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  let R := Nat.floor (4 / η₀)
  have hp1 : 1 ≤ p := hp_prime.one_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hu_ge : ∀ i, N₀ + 3 ≤ uSeq i := by
    intro i
    induction i with
    | zero => exact hu0
    | succ s ih =>
        have h1 := huv s
        have h2 := hbuf s
        omega
  let S : ℕ → Finset ℕ := fun i => ostrowskiSuffixFinset b (uSeq i) (vSeq i)
  let B : ℕ → Finset (ZMod p) := fun i => Finset.image (torusRes p β) ((S i).erase 0)
  have hB_card : ∀ i < R + 1, 3 * η₀ * (p : ℝ) / 8 - 1 ≤ ((B i).card : ℝ) := by
    intro i hi
    exact (ostrowski_suffix_zmod_residue_card_lower_bound hirr hη₀ hco
      hp1 (hu_ge i) (huv i) (hscale i hi)).2
  obtain ⟨hB_ne, hB_sum⟩ := cauchy_davenport_sum_threshold hη₀ rfl hp8 hB_card
  obtain ⟨_, hsurj⟩ := zmod_iterated_cauchy_davenport_surjective hp_prime B R hB_ne hB_sum
  obtain ⟨xSeq, hx, hsum_zmod⟩ := hsurj (phaseBin p γ : ZMod p)
  have hex : ∀ i, i < R + 1 → ∃ q ∈ (S i).erase 0, torusRes p β q = xSeq i :=
    fun i hi => Finset.mem_image.mp (hx i hi)
  let qSeq : ℕ → ℕ := fun i => if hi : i < R + 1 then Classical.choose (hex i hi) else 0
  have hqSeq_spec : ∀ i, i < R + 1 → qSeq i ∈ (S i).erase 0 ∧ torusRes p β (qSeq i) = xSeq i := by
    intro i hi
    simp only [qSeq, hi, ↓reduceDIte]
    exact Classical.choose_spec (hex i hi)
  let q : ℕ := ∑ i ∈ Finset.range (R + 1), qSeq i
  have hq_mem : q ∈ ostrowskiSuffixFinset b (uSeq 0) (vSeq R) :=
    (ostrowskiSuffix_multiblock_sum_mem_and_injective hb (by omega) huv hbuf R).1
      qSeq (fun i hi => (Finset.mem_erase.mp (hqSeq_spec i hi).1).2)
  have hq0_mem : qSeq 0 ∈ (S 0).erase 0 := (hqSeq_spec 0 (by omega)).1
  have hq0_ge : gaussConvDen α (uSeq 0) ≤ qSeq 0 :=
    (ostrowskiSuffix_nonzero_val_and_ge_cfDen hb
      (Finset.mem_erase.mp hq0_mem).2 (Finset.mem_erase.mp hq0_mem).1).2
  have hq0_le_q : qSeq 0 ≤ q :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hq_ge_Qu0 : gaussConvDen α (uSeq 0) ≤ q := le_trans hq0_ge hq0_le_q
  have hQu0_ge1 : 1 ≤ gaussConvDen α (uSeq 0) := (cfDen_pos hb (uSeq 0)).1
  have hq_ne0 : q ≠ 0 := by omega
  have hu0_le_val : uSeq 0 ≤ ostrowskiVal α q :=
    (ostrowskiSuffix_nonzero_val_and_ge_cfDen hb hq_mem hq_ne0).1
  have hQu0_pos : (0 : ℝ) < (gaussConvDen α (uSeq 0) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one hQu0_ge1
  have hQ_mono : (gaussConvDen α (uSeq 0) : ℝ) ≤ (gaussConvDen α (ostrowskiVal α q) : ℝ) := by
    exact_mod_cast cfDen_mono_cd hb hu0_le_val
  have hα_lt : nearestIntDist ((q : ℝ) * α) < 1 / (gaussConvDen α (uSeq 0) : ℝ) :=
    lt_of_lt_of_le (ostrowski_nearestIntDist_sandwich hirr (by omega)).2
      (one_div_le_one_div_of_le hQu0_pos hQ_mono)
  have hres_sum : ∑ i ∈ Finset.range (R + 1), torusRes p β (qSeq i) = (phaseBin p γ : ZMod p) := by
    rw [← hsum_zmod]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    exact (hqSeq_spec i (Finset.mem_range.mp hi)).2
  let D : ℤ := (∑ i ∈ Finset.range (R + 1), (torusBin p β (qSeq i) : ℤ)) - (phaseBin p γ : ℤ)
  have hDz : (D : ZMod p) = 0 := by
    dsimp [D, torusRes] at hres_sum ⊢
    push_cast
    exact sub_eq_zero.mpr hres_sum
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hDz
  have hw_r :
      (∑ i ∈ Finset.range (R + 1), (torusBin p β (qSeq i) : ℝ)) / (p : ℝ) -
        (phaseBin p γ : ℝ) / (p : ℝ) = (w : ℝ) := by
    have hDr : (D : ℝ) = (p : ℝ) * (w : ℝ) := by exact_mod_cast hw
    have hD_def : (D : ℝ) =
        (∑ i ∈ Finset.range (R + 1), (torusBin p β (qSeq i) : ℝ)) - (phaseBin p γ : ℝ) := by
      dsimp [D]; push_cast; rfl
    rw [hD_def] at hDr
    rw [← sub_div, hDr, mul_div_cancel_left₀ _ (ne_of_gt hp_pos)]
  let e : ℕ → ℝ := fun i =>
    (qSeq i : ℝ) * β - (⌊(qSeq i : ℝ) * β⌋ : ℝ) - (torusBin p β (qSeq i) : ℝ) / (p : ℝ)
  have he_nonneg : 0 ≤ ∑ i ∈ Finset.range (R + 1), e i :=
    Finset.sum_nonneg (fun i _ => (phaseBin_lt_and_approx hp1 ((qSeq i : ℝ) * β)).2.1)
  have he_lt : ∑ i ∈ Finset.range (R + 1), e i < ((R : ℝ) + 1) / (p : ℝ) := by
    have hne_rg : (Finset.range (R + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    calc ∑ i ∈ Finset.range (R + 1), e i
        < ∑ _i ∈ Finset.range (R + 1), (1 / (p : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hne_rg
            (fun i _ => (phaseBin_lt_and_approx hp1 ((qSeq i : ℝ) * β)).2.2)
      _ = ((R : ℝ) + 1) / (p : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
  let eγ : ℝ := γ - (⌊γ⌋ : ℝ) - (phaseBin p γ : ℝ) / (p : ℝ)
  have heγ_lo : 0 ≤ eγ := (phaseBin_lt_and_approx hp1 γ).2.1
  have heγ_hi : eγ < 1 / (p : ℝ) := (phaseBin_lt_and_approx hp1 γ).2.2
  let Mz : ℤ := (∑ i ∈ Finset.range (R + 1), ⌊(qSeq i : ℝ) * β⌋) - ⌊γ⌋ + w
  have hid_err : ((q : ℝ) * β - γ) - (Mz : ℝ) = (∑ i ∈ Finset.range (R + 1), e i) - eγ := by
    have hq_sum : (q : ℝ) * β = ∑ i ∈ Finset.range (R + 1), (qSeq i : ℝ) * β := by
      dsimp [q]; rw [Nat.cast_sum, Finset.sum_mul]
    have he_expand :
        ∑ i ∈ Finset.range (R + 1), e i =
          (∑ i ∈ Finset.range (R + 1), (qSeq i : ℝ) * β) -
            (∑ i ∈ Finset.range (R + 1), (⌊(qSeq i : ℝ) * β⌋ : ℝ)) -
            (∑ i ∈ Finset.range (R + 1), (torusBin p β (qSeq i) : ℝ)) / (p : ℝ) := by
      dsimp only [e]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    have hMz_r : (Mz : ℝ) =
        (∑ i ∈ Finset.range (R + 1), (⌊(qSeq i : ℝ) * β⌋ : ℝ)) - (⌊γ⌋ : ℝ) + (w : ℝ) := by
      dsimp only [Mz]; push_cast; rfl
    rw [hq_sum, he_expand, hMz_r, ← hw_r]
    dsimp only [eγ]
    ring
  have h1_le_R1 : 1 / (p : ℝ) ≤ ((R : ℝ) + 1) / (p : ℝ) :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) R]) (le_of_lt hp_pos)
  have habs_lt : |((q : ℝ) * β - γ) - (Mz : ℝ)| < ((R : ℝ) + 1) / (p : ℝ) := by
    rw [hid_err, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hβ_lt : nearestIntDist ((q : ℝ) * β - γ) < ((R : ℝ) + 1) / (p : ℝ) :=
    lt_of_le_of_lt (nearestIntDist_le_abs_sub_int _ Mz) habs_lt
  exact ⟨q, hq_mem, hq_ge_Qu0, hu0_le_val, hα_lt, hβ_lt⟩

/-- **Universal Ostrowski Suffix Circle `ε`-Covering & Everywhere Denseness Theorem**:
for **every** irrational `α ∈ ℝ \ ℚ` and **every** `β ∈ ℝ` (requiring **zero `Bad(ℝ)` hypothesis**),
if `¬ LittlewoodPair α β`, then for **every** valuation threshold `u₀ ∈ ℕ`, **every** target phase
`γ ∈ ℝ`, and **every** `ε > 0`, there exists an integer `q ≥ Q_{u₀}(α)` (`q ≥ 1`) such that:
1. `u₀ ≤ ostrowskiVal α q` (all Ostrowski digits of `q` below `u₀` vanish),
2. `‖q α‖ < 1 / Q_{u₀}(α)`, and
3. `‖q β - γ‖ < ε`. -/
theorem ostrowskiSuffix_everywhere_dense_circle_of_not_littlewoodPair {α β : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    (hnot : ¬ LittlewoodPair α β) :
    ∀ (u₀ : ℕ) (γ : ℝ) {ε : ℝ}, 0 < ε →
      ∃ q : ℕ, gaussConvDen α u₀ ≤ q ∧
        u₀ ≤ ostrowskiVal α q ∧
        nearestIntDist ((q : ℝ) * α) < 1 / (gaussConvDen α u₀ : ℝ) ∧
        nearestIntDist ((q : ℝ) * β - γ) < ε := by
  unfold LittlewoodPair at hnot
  push Not at hnot
  rcases hnot with ⟨η₀, hη₀_pos, N₀, hco⟩
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds_cd hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  intro u₀ γ ε hε
  let R := Nat.floor (4 / η₀)
  let n₀ : ℕ := max (8 * (R + 1)) (Nat.floor (((R : ℝ) + 1) / ε) + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes n₀
  have hp8 : 8 * (R + 1) ≤ p := le_trans (le_max_left _ _) hp_ge
  have hp_gt_eps : ((R : ℝ) + 1) / ε < (p : ℝ) := by
    have h1 : ((R : ℝ) + 1) / ε < (Nat.floor (((R : ℝ) + 1) / ε) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : Nat.floor (((R : ℝ) + 1) / ε) + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
    have h2r : (Nat.floor (((R : ℝ) + 1) / ε) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h2
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hR_div_lt : ((R : ℝ) + 1) / (p : ℝ) < ε := by
    rw [div_lt_iff₀ hp_pos]
    have := (div_lt_iff₀ hε).mp hp_gt_eps
    linarith
  let u' : ℕ := max u₀ (N₀ + 3)
  let stepV : ℕ → ℕ := fun u => u + 6 * p * gaussConvDen α u + 1
  let uSeq : ℕ → ℕ := fun i => Nat.rec u' (fun _ prev => stepV prev + 2) i
  let vSeq : ℕ → ℕ := fun i => stepV (uSeq i)
  have hu0_ge : N₀ + 3 ≤ uSeq 0 := le_max_right u₀ (N₀ + 3)
  have huv : ∀ i, uSeq i ≤ vSeq i := fun i => by dsimp [vSeq, stepV]; omega
  have hbuf : ∀ i, vSeq i + 2 ≤ uSeq (i + 1) := fun _ => le_rfl
  have hscale : ∀ i < R + 1,
      6 * p * gaussConvDen α (uSeq i) ≤ gaussConvDen α (vSeq i + 1) := by
    intro i _
    have hge2 : vSeq i + 1 ≥ 2 := by dsimp [vSeq, stepV]; omega
    have hcf : (vSeq i + 1 - 2) + 2 ≤ cfDen b ((vSeq i + 1 - 2) + 2) :=
      cfDen_ge_add_two_cd hb (vSeq i + 1 - 2)
    rw [show vSeq i + 1 - 2 + 2 = vSeq i + 1 by omega] at hcf
    dsimp [gaussConvDen, b, vSeq, stepV] at hcf ⊢
    omega
  obtain ⟨q, _, hq_ge_u', hu'_le_val, hα_u', hβ_lt⟩ :=
    ostrowskiSuffix_multiblock_prime_circle_covering hirr hη₀_pos hco hp_prime hp8
      hu0_ge huv hbuf hscale γ
  have hu0_le_u' : u₀ ≤ u' := le_max_left u₀ (N₀ + 3)
  have hQu_mono : gaussConvDen α u₀ ≤ gaussConvDen α u' := cfDen_mono_cd hb hu0_le_u'
  have hQu0_pos : (0 : ℝ) < (gaussConvDen α u₀ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb u₀).1
  have hQu_mono_r : (gaussConvDen α u₀ : ℝ) ≤ (gaussConvDen α u' : ℝ) := by
    exact_mod_cast hQu_mono
  refine ⟨q, le_trans hQu_mono hq_ge_u', le_trans hu0_le_u' hu'_le_val,
    lt_of_lt_of_le hα_u' (one_div_le_one_div_of_le hQu0_pos hQu_mono_r),
    lt_trans hβ_lt hR_div_lt⟩

/-- **Contrapositive Ostrowski Suffix Phase-Omission Criterion for Littlewood's Conjecture**:
for **every** irrational `α ∈ ℝ \ ℚ` and **every** `β ∈ ℝ` (zero `Bad(ℝ)` hypothesis), if there
exist a valuation threshold `u₀ ∈ ℕ`, a target phase `γ ∈ ℝ`, and a radius `ε > 0` omitted by all
high-valuation multiples `{q β : q ≥ 1, u₀ ≤ ostrowskiVal α q}`, then `LittlewoodPair α β` holds
unconditionally. -/
theorem littlewoodPair_of_ostrowskiSuffix_phase_omission {α β : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    {u₀ : ℕ} {γ ε : ℝ} (hε : 0 < ε)
    (homit : ∀ q : ℕ, 1 ≤ q → u₀ ≤ ostrowskiVal α q → ε ≤ nearestIntDist ((q : ℝ) * β - γ)) :
    LittlewoodPair α β := by
  by_contra hnot
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds_cd hirr
  have hb : ∀ n, 1 ≤ gaussPQ (Int.fract α) n := gaussPQ_ge_one hfirr hf0 hf1
  obtain ⟨q, hq_ge, hu_le, _, hβ_lt⟩ :=
    ostrowskiSuffix_everywhere_dense_circle_of_not_littlewoodPair hirr hnot u₀ γ hε
  have hq1 : 1 ≤ q := le_trans (cfDen_pos hb u₀).1 hq_ge
  have hge := homit q hq1 hu_le
  linarith

/-! ## Section 4: Bertrand-Postulate Explicit Polynomial-Scale Inhomogeneous Twist Bound on `Bad(ℝ)` & `(√2, √3)` -/

private lemma cfDen_succ_le_mul_of_le {b : ℕ → ℕ} {M : ℕ}
    (hb : ∀ n, 1 ≤ b n) (hM : ∀ n, b n ≤ M) (k : ℕ) :
    cfDen b (k + 1) ≤ (M + 1) * cfDen b k := by
  rcases k with _ | j
  · dsimp [cfDen]
    have h0 := hM 0
    omega
  · have hrec : cfDen b (j + 1 + 1) = b (j + 1) * cfDen b (j + 1) + cfDen b j := rfl
    have hm : b (j + 1) * cfDen b (j + 1) ≤ M * cfDen b (j + 1) :=
      Nat.mul_le_mul_right _ (hM (j + 1))
    have hprev : cfDen b j ≤ cfDen b (j + 1) := cfDen_le_succ_cd hb j
    have hrew : (M + 1) * cfDen b (j + 1) = M * cfDen b (j + 1) + cfDen b (j + 1) := by ring
    rw [hrec]; omega

private lemma exists_minimal_upper_scale {b : ℕ → ℕ} {M p : ℕ}
    (hb : ∀ n, 1 ≤ b n) (hM : ∀ n, b n ≤ M) (hp : 1 ≤ p) (u : ℕ) :
    ∃ v : ℕ, u ≤ v ∧
      6 * p * cfDen b u ≤ cfDen b (v + 1) ∧
      cfDen b (v + 1) ≤ 6 * (M + 1) * p * cfDen b u := by
  classical
  have hex : ∃ d : ℕ, 6 * p * cfDen b u ≤ cfDen b (u + d + 1) := by
    refine ⟨6 * p * cfDen b u + 1, ?_⟩
    have hcf := cfDen_ge_add_two_cd hb (u + (6 * p * cfDen b u + 1) + 1 - 2)
    rw [show u + (6 * p * cfDen b u + 1) + 1 - 2 + 2 = u + (6 * p * cfDen b u + 1) + 1 by omega]
      at hcf
    omega
  let d₀ := Nat.find hex
  refine ⟨u + d₀, Nat.le_add_right u d₀, Nat.find_spec hex, ?_⟩
  rcases eq_zero_or_pos d₀ with hd0 | hd_pos
  · rw [hd0, Nat.add_zero]
    have hstep := cfDen_succ_le_mul_of_le hb hM u
    have h1 : 1 ≤ 6 * p := by omega
    calc cfDen b (u + 1) ≤ (M + 1) * cfDen b u := hstep
      _ = (M + 1) * 1 * cfDen b u := by ring
      _ ≤ (M + 1) * (6 * p) * cfDen b u :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      _ = 6 * (M + 1) * p * cfDen b u := by ring
  · have hprev_lt : cfDen b (u + (d₀ - 1) + 1) < 6 * p * cfDen b u := by
      have hnot := Nat.find_min hex (show d₀ - 1 < d₀ by omega)
      omega
    have hidx : u + d₀ + 1 = (u + (d₀ - 1) + 1) + 1 := by omega
    rw [hidx]
    calc cfDen b ((u + (d₀ - 1) + 1) + 1)
        ≤ (M + 1) * cfDen b (u + (d₀ - 1) + 1) := cfDen_succ_le_mul_of_le hb hM _
      _ ≤ (M + 1) * (6 * p * cfDen b u) := Nat.mul_le_mul_left _ (le_of_lt hprev_lt)
      _ = 6 * (M + 1) * p * cfDen b u := by ring

/-- **Bertrand-Postulate Explicit Polynomial-Scale Inhomogeneous Ostrowski Covering on `Bad(ℝ)`**:
for any `α ∈ ℝ \ ℚ` with bounded Gauss partial quotients `gaussPQ (Int.fract α) n ≤ M` (`M ≥ 1`),
any `β ∈ ℝ`, and any putative asymptotic lower bound `∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q α‖ ‖q β‖`
(`η₀ > 0`), set `R = ⌊4 / η₀⌋₊`. Then for **every** base scale `u₀ ≥ N₀ + 3`, **every** target
phase `γ ∈ ℝ`, and **every** accuracy `ε ∈ (0, 1]`, there exists an integer `q : ℕ` satisfying:
1. `Q_{u₀}(α) ≤ q` and `u₀ ≤ ostrowskiVal α q`,
2. `‖q α‖ < 1 / Q_{u₀}(α)`,
3. `‖q β - γ‖ < ε`,
4. `(q : ℝ) < (108 (M + 1)² (R + 1) / ε)^{R + 1} · Q_{u₀}(α)`, and
5. `(q : ℝ) · ‖q α‖ · ‖q β - γ‖^{R + 1} < (108 (M + 1)² (R + 1))^{R + 1}`. -/
theorem bad_polynomial_inhomogeneous_ostrowski_covering {α β η₀ : ℝ}
    (hirr : ∀ r : ℚ, (r : ℝ) ≠ α)
    {M : ℕ} (hM : ∀ n : ℕ, gaussPQ (Int.fract α) n ≤ M)
    (hη₀ : 0 < η₀) {N₀ : ℕ}
    (hco : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * nearestIntDist ((q : ℝ) * β))
    {u₀ : ℕ} (hu₀ : N₀ + 3 ≤ u₀)
    (γ : ℝ) {ε : ℝ} (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) :
    let R := Nat.floor (4 / η₀)
    ∃ q : ℕ, gaussConvDen α u₀ ≤ q ∧
      u₀ ≤ ostrowskiVal α q ∧
      nearestIntDist ((q : ℝ) * α) < 1 / (gaussConvDen α u₀ : ℝ) ∧
      nearestIntDist ((q : ℝ) * β - γ) < ε ∧
      (q : ℝ) < (108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) / ε) ^ (R + 1) *
        (gaussConvDen α u₀ : ℝ) ∧
      (q : ℝ) * nearestIntDist ((q : ℝ) * α) * (nearestIntDist ((q : ℝ) * β - γ)) ^ (R + 1) <
        (108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1)) ^ (R + 1) := by
  classical
  obtain ⟨hfirr, hf0, hf1⟩ := fract_irrational_bounds_cd hirr
  let b := gaussPQ (Int.fract α)
  have hb : ∀ n, 1 ≤ b n := gaussPQ_ge_one hfirr hf0 hf1
  let R := Nat.floor (4 / η₀)
  let n₀ : ℕ := max (8 * (R + 1)) (Nat.floor (((R : ℝ) + 1) / ε) + 1)
  have hn₀_ne : n₀ ≠ 0 := by
    have : 8 ≤ n₀ := le_trans (by omega) (le_max_left (8 * (R + 1)) _)
    omega
  obtain ⟨p, hp_prime, hn₀_lt, hp_le_2n₀⟩ := Nat.exists_prime_lt_and_le_two_mul n₀ hn₀_ne
  have hp1 : 1 ≤ p := hp_prime.one_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp8 : 8 * (R + 1) ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn₀_lt)
  have hR_div_lt : ((R : ℝ) + 1) / (p : ℝ) < ε := by
    have hfl_lt : ((R : ℝ) + 1) / ε < (Nat.floor (((R : ℝ) + 1) / ε) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hle_p : Nat.floor (((R : ℝ) + 1) / ε) + 1 < p :=
      lt_of_le_of_lt (le_max_right _ _) hn₀_lt
    have hle_pr : (Nat.floor (((R : ℝ) + 1) / ε) : ℝ) + 1 < (p : ℝ) := by exact_mod_cast hle_p
    have hlt_p : ((R : ℝ) + 1) / ε < (p : ℝ) := lt_trans hfl_lt hle_pr
    rw [div_lt_iff₀ hp_pos]
    have := (div_lt_iff₀ hε_pos).mp hlt_p
    linarith
  have hp_upper : (p : ℝ) ≤ 18 * ((R : ℝ) + 1) / ε := by
    have h1_le_inv : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr hε_le1
    have hR1_pos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have hR1_le_div : (R : ℝ) + 1 ≤ ((R : ℝ) + 1) / ε := by
      have := mul_le_mul_of_nonneg_left h1_le_inv (le_of_lt hR1_pos)
      simpa [div_eq_mul_inv] using this
    have hleft : ((8 * (R + 1) : ℕ) : ℝ) ≤ 9 * ((R : ℝ) + 1) / ε := by
      push_cast
      have : 8 * ((R : ℝ) + 1) ≤ 8 * (((R : ℝ) + 1) / ε) :=
        mul_le_mul_of_nonneg_left hR1_le_div (by positivity)
      have : 8 * (((R : ℝ) + 1) / ε) ≤ 9 * ((R : ℝ) + 1) / ε := by
        rw [show 9 * ((R : ℝ) + 1) / ε = 9 * (((R : ℝ) + 1) / ε) by ring]
        have hpos_div : 0 ≤ ((R : ℝ) + 1) / ε := div_nonneg (le_of_lt hR1_pos) (le_of_lt hε_pos)
        linarith
      linarith
    have hright : ((Nat.floor (((R : ℝ) + 1) / ε) + 1 : ℕ) : ℝ) ≤ 9 * ((R : ℝ) + 1) / ε := by
      push_cast
      have hfl : (Nat.floor (((R : ℝ) + 1) / ε) : ℝ) ≤ ((R : ℝ) + 1) / ε :=
        Nat.floor_le (div_nonneg (le_of_lt hR1_pos) (le_of_lt hε_pos))
      have h1_le_Rdiv : 1 ≤ ((R : ℝ) + 1) / ε := le_trans (by linarith) hR1_le_div
      rw [show 9 * ((R : ℝ) + 1) / ε = 9 * (((R : ℝ) + 1) / ε) by ring]
      linarith
    have hn₀_r : (n₀ : ℝ) ≤ 9 * ((R : ℝ) + 1) / ε := by
      dsimp [n₀]
      rw [Nat.cast_max]
      exact max_le hleft hright
    have hp_2n : (p : ℝ) ≤ 2 * (n₀ : ℝ) := by exact_mod_cast hp_le_2n₀
    calc (p : ℝ) ≤ 2 * (n₀ : ℝ) := hp_2n
      _ ≤ 2 * (9 * ((R : ℝ) + 1) / ε) := mul_le_mul_of_nonneg_left hn₀_r (by norm_num)
      _ = 18 * ((R : ℝ) + 1) / ε := by ring
  let chooseV : ℕ → ℕ := fun u => Classical.choose (exists_minimal_upper_scale hb hM hp1 u)
  have hchooseV_spec : ∀ u : ℕ, u ≤ chooseV u ∧
      6 * p * cfDen b u ≤ cfDen b (chooseV u + 1) ∧
      cfDen b (chooseV u + 1) ≤ 6 * (M + 1) * p * cfDen b u :=
    fun u => Classical.choose_spec (exists_minimal_upper_scale hb hM hp1 u)
  let uSeq : ℕ → ℕ := fun i => Nat.rec u₀ (fun _ prev => chooseV prev + 2) i
  let vSeq : ℕ → ℕ := fun i => chooseV (uSeq i)
  have huv : ∀ i, uSeq i ≤ vSeq i := fun i => (hchooseV_spec (uSeq i)).1
  have hbuf : ∀ i, vSeq i + 2 ≤ uSeq (i + 1) := fun _ => le_rfl
  have hscale : ∀ i < R + 1,
      6 * p * gaussConvDen α (uSeq i) ≤ gaussConvDen α (vSeq i + 1) :=
    fun i _ => (hchooseV_spec (uSeq i)).2.1
  have huSeq_bound : ∀ i : ℕ,
      cfDen b (uSeq i) ≤ (6 * (M + 1) ^ 2 * p) ^ i * cfDen b u₀ := by
    intro i
    induction i with
    | zero => simp [uSeq]
    | succ s ih =>
        have h1 : cfDen b (uSeq (s + 1)) ≤ (M + 1) * cfDen b (vSeq s + 1) :=
          cfDen_succ_le_mul_of_le hb hM (vSeq s + 1)
        have h2 : cfDen b (vSeq s + 1) ≤ 6 * (M + 1) * p * cfDen b (uSeq s) :=
          (hchooseV_spec (uSeq s)).2.2
        calc cfDen b (uSeq (s + 1))
            ≤ (M + 1) * (6 * (M + 1) * p * cfDen b (uSeq s)) :=
              le_trans h1 (Nat.mul_le_mul_left _ h2)
          _ = (6 * (M + 1) ^ 2 * p) * cfDen b (uSeq s) := by ring
          _ ≤ (6 * (M + 1) ^ 2 * p) * ((6 * (M + 1) ^ 2 * p) ^ s * cfDen b u₀) :=
              Nat.mul_le_mul_left _ ih
          _ = (6 * (M + 1) ^ 2 * p) ^ (s + 1) * cfDen b u₀ := by
              rw [pow_succ']; ring
  have hvR_bound :
      cfDen b (vSeq R + 1) ≤ (6 * (M + 1) ^ 2 * p) ^ (R + 1) * cfDen b u₀ := by
    have h1 : cfDen b (vSeq R + 1) ≤ 6 * (M + 1) * p * cfDen b (uSeq R) :=
      (hchooseV_spec (uSeq R)).2.2
    have h2 : 6 * (M + 1) * p ≤ 6 * (M + 1) ^ 2 * p := by
      have hm : M + 1 ≤ (M + 1) ^ 2 := by nlinarith
      nlinarith
    calc cfDen b (vSeq R + 1)
        ≤ (6 * (M + 1) * p) * cfDen b (uSeq R) := h1
      _ ≤ (6 * (M + 1) ^ 2 * p) * ((6 * (M + 1) ^ 2 * p) ^ R * cfDen b u₀) :=
          Nat.mul_le_mul h2 (huSeq_bound R)
      _ = (6 * (M + 1) ^ 2 * p) ^ (R + 1) * cfDen b u₀ := by
          rw [pow_succ']; ring
  obtain ⟨q, hq_mem, hq_ge, hu_val, hα_lt, hβ_lt_p⟩ :=
    ostrowskiSuffix_multiblock_prime_circle_covering hirr hη₀ hco hp_prime hp8
      hu₀ huv hbuf hscale γ
  have hβ_lt : nearestIntDist ((q : ℝ) * β - γ) < ε := lt_trans hβ_lt_p hR_div_lt
  have hq_lt_vR : q < cfDen b (vSeq R + 1) :=
    Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1
  have hq_lt_nat : q < (6 * (M + 1) ^ 2 * p) ^ (R + 1) * cfDen b u₀ :=
    lt_of_lt_of_le hq_lt_vR hvR_bound
  have hbase_le :
      ((6 * (M + 1) ^ 2 * p : ℕ) : ℝ) ≤ 108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) / ε := by
    push_cast
    calc 6 * ((M : ℝ) + 1) ^ 2 * (p : ℝ)
        ≤ 6 * ((M : ℝ) + 1) ^ 2 * (18 * ((R : ℝ) + 1) / ε) :=
          mul_le_mul_of_nonneg_left hp_upper (by positivity)
      _ = 108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) / ε := by ring
  have hpow_le :
      (((6 * (M + 1) ^ 2 * p) ^ (R + 1) : ℕ) : ℝ) ≤
        (108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) / ε) ^ (R + 1) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbase_le (R + 1)
  have hQu0_pos : (0 : ℝ) < (gaussConvDen α u₀ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos hb u₀).1
  have hq_lt_poly :
      (q : ℝ) < (108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) / ε) ^ (R + 1) *
        (gaussConvDen α u₀ : ℝ) := by
    have h1 : (q : ℝ) < (((6 * (M + 1) ^ 2 * p) ^ (R + 1) : ℕ) : ℝ) * (gaussConvDen α u₀ : ℝ) := by
      dsimp [gaussConvDen]; exact_mod_cast hq_lt_nat
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hpow_le (le_of_lt hQu0_pos))
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hQu0_pos (by exact_mod_cast hq_ge)
  have hqα_lt :
      (q : ℝ) * nearestIntDist ((q : ℝ) * α) <
        (108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) / ε) ^ (R + 1) := by
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α)
        < (q : ℝ) * (1 / (gaussConvDen α u₀ : ℝ)) :=
          mul_lt_mul_of_pos_left hα_lt hq_pos
      _ < ((108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) / ε) ^ (R + 1) *
            (gaussConvDen α u₀ : ℝ)) * (1 / (gaussConvDen α u₀ : ℝ)) :=
          mul_lt_mul_of_pos_right hq_lt_poly (div_pos one_pos hQu0_pos)
      _ = (108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) / ε) ^ (R + 1) := by
          rw [mul_assoc, mul_one_div_cancel (ne_of_gt hQu0_pos), mul_one]
  have hβ_pow_le : (nearestIntDist ((q : ℝ) * β - γ)) ^ (R + 1) ≤ ε ^ (R + 1) :=
    pow_le_pow_left₀ (nearestIntDist_nonneg _) (le_of_lt hβ_lt) (R + 1)
  have hprod_lt :
      (q : ℝ) * nearestIntDist ((q : ℝ) * α) * (nearestIntDist ((q : ℝ) * β - γ)) ^ (R + 1) <
        (108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1)) ^ (R + 1) := by
    have hqα_nonneg : 0 ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) :=
      mul_nonneg (le_of_lt hq_pos) (nearestIntDist_nonneg _)
    have hε_pow_pos : 0 < ε ^ (R + 1) := pow_pos hε_pos (R + 1)
    calc (q : ℝ) * nearestIntDist ((q : ℝ) * α) * (nearestIntDist ((q : ℝ) * β - γ)) ^ (R + 1)
        ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * α) * ε ^ (R + 1) :=
          mul_le_mul_of_nonneg_left hβ_pow_le hqα_nonneg
      _ < (108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1) / ε) ^ (R + 1) * ε ^ (R + 1) :=
          mul_lt_mul_of_pos_right hqα_lt hε_pow_pos
      _ = (108 * ((M : ℝ) + 1) ^ 2 * ((R : ℝ) + 1)) ^ (R + 1) := by
          rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hε_pow_pos)]
  exact ⟨q, hq_ge, hu_val, hα_lt, hβ_lt, hq_lt_poly, hprod_lt⟩

/-- **Specialization to `(√2, √3)` (`M = 2`, `108 (M + 1)² = 972`)**:
under any putative asymptotic lower bound `∀ q ≥ N₀, 1 ≤ q → η₀ ≤ q ‖q √2‖ ‖q √3‖` (`η₀ > 0`),
setting `R = ⌊4 / η₀⌋₊`, **every** base scale `u₀ ≥ N₀ + 3`, **every** target phase `γ ∈ ℝ`, and
**every** accuracy `ε ∈ (0, 1]` admit an integer `q ≥ Q_{u₀}(√2)` with `u₀ ≤ v_{√2}(q)`,
`‖q √2‖ < 1 / Q_{u₀}(√2)`, `‖q √3 - γ‖ < ε`,
`(q : ℝ) < (972 (R + 1) / ε)^{R + 1} · Q_{u₀}(√2)`, and
`(q : ℝ) · ‖q √2‖ · ‖q √3 - γ‖^{R + 1} < (972 (R + 1))^{R + 1}`. -/
theorem sqrt2_sqrt3_polynomial_inhomogeneous_ostrowski_covering {η₀ : ℝ}
    (hη₀ : 0 < η₀) {N₀ : ℕ}
    (hco : ∀ q : ℕ, N₀ ≤ q → 1 ≤ q →
      η₀ ≤ (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
        nearestIntDist ((q : ℝ) * Real.sqrt 3))
    {u₀ : ℕ} (hu₀ : N₀ + 3 ≤ u₀)
    (γ : ℝ) {ε : ℝ} (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) :
    let R := Nat.floor (4 / η₀)
    ∃ q : ℕ, gaussConvDen (Real.sqrt 2) u₀ ≤ q ∧
      u₀ ≤ ostrowskiVal (Real.sqrt 2) q ∧
      nearestIntDist ((q : ℝ) * Real.sqrt 2) < 1 / (gaussConvDen (Real.sqrt 2) u₀ : ℝ) ∧
      nearestIntDist ((q : ℝ) * Real.sqrt 3 - γ) < ε ∧
      (q : ℝ) < (972 * ((R : ℝ) + 1) / ε) ^ (R + 1) *
        (gaussConvDen (Real.sqrt 2) u₀ : ℝ) ∧
      (q : ℝ) * nearestIntDist ((q : ℝ) * Real.sqrt 2) *
          (nearestIntDist ((q : ℝ) * Real.sqrt 3 - γ)) ^ (R + 1) <
        (972 * ((R : ℝ) + 1)) ^ (R + 1) := by
  have hnot2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    all_goals simp [Nat.add_mul, Nat.mul_add] at hk
    omega
  have hbad2 : IsBadlyApproxReal (Real.sqrt 2) := by
    simpa using (isBadlyApproxReal_sqrt hnot2).2
  have hirr2 : ∀ r : ℚ, (r : ℝ) ≠ Real.sqrt 2 :=
    ((isBadlyApproxReal_iff_bounded_gaussPQ (Real.sqrt 2)).mp hbad2).1
  have hM2 : ∀ n : ℕ, gaussPQ (Int.fract (Real.sqrt 2)) n ≤ 2 := by
    intro n
    have h1 := gaussPQ_fract_sqrt_sq_add_one (a := 1) le_rfl n
    norm_num at h1
    omega
  obtain ⟨q, h1, h2, h3, h4, h5, h6⟩ :=
    bad_polynomial_inhomogeneous_ostrowski_covering hirr2 (M := 2) hM2
      hη₀ hco hu₀ γ hε_pos hε_le1
  have h972a : (108 : ℝ) * (((2 : ℕ) : ℝ) + 1) ^ 2 = 972 := by norm_num
  rw [h972a] at h5 h6
  exact ⟨q, h1, h2, h3, h4, h5, h6⟩

end TruthMines.LittlewoodConjecture
