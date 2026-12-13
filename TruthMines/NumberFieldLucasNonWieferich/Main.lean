import TruthMines.NumberFieldLucasNonWieferich.AdelicLucasMass
import TruthMines.NumberFieldNonWieferich.Main

/-!
# Quantitative Progression Lower Bounds and Infinitude Dichotomy for Number-Field Lucas Non-Wieferich Places

For **every** algebraic number field `K` (`[Field K] [NumberField K]`, with **no** Galois or
class-number-1 hypothesis) and **every** pair of integral parameters `(P, Q) ∈ (𝓞 K)²` (with **no**
coprimality hypothesis on `(P, Q)` and **no** archimedean root-dominance `|α|_σ > |β|_σ`
hypothesis), let `U_n(P, Q)` (`lucasU P Q n`) be the Lucas sequence of the first kind with
discriminant `Δ = P ^ 2 - 4 * Q` (`lucasDisc P Q`), and let `L / K` be any number field extension
containing integral roots `α, β : 𝓞 L` of `X ^ 2 - P * X + Q` (whose existence is proved
unconditionally in `exists_lucas_roots`).

This module proves:

1. **Main Quantitative Progression Lower Bound (`numberField_lucasNonWieferich_progression_lower_bound`)**:
   Assuming `NumberFieldAbcOn L`, for every `k ≥ 1` and every non-degenerate Lucas pair `(P, Q)`
   (`Q ≠ 0`, `lucasDisc P Q ≠ 0`, `¬ IsOfFinOrder ((α : L) / (β : L))`), there exists `C ≥ 0` such
   that for all `x > 0`,
   `log x / (2 * k * [L : ℚ] * absoluteLogHeight ((α : L) / (β : L))) - C ≤
     #(lucasNonWieferichPlacesUpTo P Q k x)`,
   counting finite places `𝔭` of `K` with `Nm_K(𝔭) ≤ x`, `Q ∉ 𝔭`, `Δ ∉ 𝔭`,
   `k ∣ rankOfApparition P Q 𝔭`, `U_{ω_U(𝔭)}(P, Q) ∉ 𝔭²`, and
   `(Nm_K(𝔭) ≡ 1 [MOD k] ∧ U_{Nm_K(𝔭) - 1}(P, Q) ∈ 𝔭 \ 𝔭²) ∨
    (k ∣ Nm_K(𝔭) + 1 ∧ U_{Nm_K(𝔭) + 1}(P, Q) ∈ 𝔭 \ 𝔭²)`.
2. **Masser-`abc` Formulation (`numberField_lucasNonWieferich_progression_lower_bound_of_masserAbc`)**:
   The same quantitative `≫ log x` progression lower bound under `MasserNumberFieldAbcOn L`.
3. **Exact `iff` Infinitude Dichotomies (`lucasNonWieferichPlaces_progression_infinite_iff` and
   `lucasNonWieferichPlaces_infinite_iff`)**:
   Assuming `NumberFieldAbcOn L`, for **every** pair `(P, Q) ∈ (𝓞 K)²` and **every** `k ≥ 1`, there
   are infinitely many Lucas non-Wieferich places of `K` (both in total and in the `k`-divisible-rank
   `Nm_K(𝔭) ≡ ±1 (mod k)` progression family) if and only if `Q ≠ 0`, `lucasDisc P Q ≠ 0`, and
   `(α : L) / (β : L)` is not a root of unity.

The theorems are stated for any extension `L / K` containing integral roots `α, β ∈ 𝓞 L` of
`X ^ 2 - P * X + Q`; the canonical choice minimizing `[L : ℚ]` is the splitting field `L = K(√Δ)`
of degree `[L : K] ≤ 2` (`exists_lucas_roots`).

Prior literature treated Lucas and Wall–Sun–Sun non-Wieferich primes only over `K = ℚ` — qualitative
infinitude of rational Fibonacci non-Wieferich primes under `abc` (`arXiv:1511.01210v1`), K. Anitha,
I. Mumtaj Fathima, and A. R. Vijayalakshmi (`arXiv:2101.04901v5`, 2022, `≫ log x` for
`p ≡ ±1 (mod k)` over `ℚ` assuming coprime `P, Q ∈ ℤ`, `|α| > |β|`, and `abc` on `ℚ(√Δ)`), and
S. Riasat (`arXiv:2611.20650v1`, Nov 2026, Corollary 1.2, `≫ log x` for rational Lucas non-Wieferich
primes with prescribed rank divisibility under rational `abc`; note that for rational parameters
such as the Fibonacci / Wall–Sun–Sun sequence `(P, Q) = (1, -1)`, lifting unramified rational primes
`p ≤ x^(1/[K:ℚ])` to finite places of `K` already yields `≫_{K, k} log x` under rational `abc`) —
while number-field results treated only the pure power sequence `α ^ n - 1` (Bhakta
`arXiv:2002.11941v1` for units; Graves–Weiss `arXiv:2503.19144v1` for Galois `K / ℚ`;
Fellini–Murty *J. Number Theory* 278 (2026) / `arXiv:2508.08472v2` without progressions; and
`TruthMines.NumberFieldNonWieferich` for `α ^ n - 1` in progressions). Specializing `K = ℚ` here
also recovers the rational progression bound without the coprimality or `|α| > |β|` hypotheses of
Anitha–Fathima–Vijayalakshmi, while the general case handles genuinely non-rational pairs
`(P, Q) ∈ (𝓞 K)²` over arbitrary number fields `K`.
-/

set_option autoImplicit false

namespace TruthMines.NumberFieldLucasNonWieferich

open NumberField
open TruthMines.NumberFieldNonWieferich
open TruthMines.Core.NumberTheory.Arith
open TruthMines.NumberFieldSubexponentialAbc
open scoped Classical BigOperators

section MainTheorems

/-- A finite place `𝔭 : FinPlace K` is a **`k`-progression Lucas non-Wieferich place** for `(P, Q)`
if `IsLucasNonWieferichPlace P Q 𝔭` (`Q ∉ 𝔭.asIdeal`, `lucasDisc P Q ∉ 𝔭.asIdeal`, and
`lucasU P Q (rankOfApparition P Q 𝔭) ∉ 𝔭.asIdeal ^ 2`), `k ∣ rankOfApparition P Q 𝔭`, and
either `Nm_K(𝔭) ≡ 1 [MOD k]` with `U_{Nm_K(𝔭) - 1}(P, Q) ∈ 𝔭 \ 𝔭²`, or
`k ∣ Nm_K(𝔭) + 1` with `U_{Nm_K(𝔭) + 1}(P, Q) ∈ 𝔭 \ 𝔭²`. -/
def IsProgressionLucasNonWieferichPlace {K : Type*} [Field K] [NumberField K]
    (P Q : 𝓞 K) (k : ℕ) (𝔭 : FinPlace K) : Prop :=
  IsLucasNonWieferichPlace P Q 𝔭 ∧
  k ∣ rankOfApparition P Q 𝔭 ∧
  ((Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧
      lucasU P Q (Ideal.absNorm 𝔭.asIdeal - 1) ∈ 𝔭.asIdeal ∧
      lucasU P Q (Ideal.absNorm 𝔭.asIdeal - 1) ∉ 𝔭.asIdeal ^ 2) ∨
    (k ∣ Ideal.absNorm 𝔭.asIdeal + 1 ∧
      lucasU P Q (Ideal.absNorm 𝔭.asIdeal + 1) ∈ 𝔭.asIdeal ∧
      lucasU P Q (Ideal.absNorm 𝔭.asIdeal + 1) ∉ 𝔭.asIdeal ^ 2))

/-- The set of `k`-progression Lucas non-Wieferich finite places `𝔭` of `K` with `Nm_K(𝔭) ≤ x`. -/
def lucasNonWieferichPlacesUpTo {K : Type*} [Field K] [NumberField K]
    (P Q : 𝓞 K) (k : ℕ) (x : ℝ) : Set (FinPlace K) :=
  {𝔭 : FinPlace K |
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x ∧
    IsProgressionLucasNonWieferichPlace P Q k 𝔭}

lemma lucasNonWieferichPlacesUpTo_finite {K : Type*} [Field K] [NumberField K]
    (P Q : 𝓞 K) (k : ℕ) (x : ℝ) :
    (lucasNonWieferichPlacesUpTo P Q k x).Finite := by
  set B : ℕ := Nat.floor (max x 0)
  have hfin_id : {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ B}.Finite :=
    Ideal.finite_setOfPred_absNorm_le B
  refine (hfin_id.preimage (fun (v₁ : FinPlace K) _ (v₂ : FinPlace K) _ h =>
    IsDedekindDomain.HeightOneSpectrum.ext h)).subset ?_
  intro (v : FinPlace K) hv
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hx : (Ideal.absNorm v.asIdeal : ℝ) ≤ max x 0 := hv.1.trans (le_max_left x 0)
  exact Nat.le_floor hx

/-- **Main Quantitative Progression Lower Bound for Number-Field Lucas Non-Wieferich Places**:
For **every** algebraic number field `K`, any extension `L / K` containing integral roots
`α, β : 𝓞 L` of `X ^ 2 - P * X + Q`, assuming `NumberFieldAbcOn L`, for every `k ≥ 1` and every
non-degenerate Lucas pair `(P, Q) ∈ (𝓞 K)²` (`Q ≠ 0`, `lucasDisc P Q ≠ 0`,
`¬ IsOfFinOrder ((α : L) / (β : L))`), there exists `C ≥ 0` such that for all `x > 0`,
`log x / (2 * k * [L : ℚ] * absoluteLogHeight ((α : L) / (β : L))) - C ≤
  Nat.card (lucasNonWieferichPlacesUpTo P Q k x)`. -/
theorem numberField_lucasNonWieferich_progression_lower_bound
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (habc : NumberFieldAbcOn L) {k : ℕ} (hk : 0 < k)
    {P Q : 𝓞 K} {α β : 𝓞 L}
    (hsum : α + β = algebraMap (𝓞 K) (𝓞 L) P)
    (hprod : α * β = algebraMap (𝓞 K) (𝓞 L) Q)
    (hQ0 : Q ≠ 0) (hΔ0 : lucasDisc P Q ≠ 0)
    (hord : ¬ IsOfFinOrder ((α : L) / (β : L))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x →
        Real.log x /
            (2 * (k : ℝ) * (Module.finrank ℚ L : ℝ) *
              absoluteLogHeight ((α : L) / (β : L))) - C ≤
          (Nat.card (lucasNonWieferichPlacesUpTo P Q k x) : ℝ) := by
  have hQL_ne : algebraMap (𝓞 K) (𝓞 L) Q ≠ 0 := fun h =>
    hQ0 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L) (by simpa using h))
  have hα0 : α ≠ 0 := fun h => hQL_ne (by rw [← hprod, h, zero_mul])
  have hβ0 : β ≠ 0 := fun h => hQL_ne (by rw [← hprod, h, mul_zero])
  set Δ_L : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) (lucasDisc P Q)
  have hΔL0 : Δ_L ≠ 0 := fun h =>
    hΔ0 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L) (by simpa [Δ_L] using h))
  have hαL : (α : L) ≠ 0 := fun h => hα0 (Subtype.ext h)
  have hβL : (β : L) ≠ 0 := fun h => hβ0 (Subtype.ext h)
  set rat : L := (α : L) / (β : L)
  have hrat0 : rat ≠ 0 := div_ne_zero hαL hβL
  set h0 : ℝ := Height.logHeight₁ rat
  have hh0_pos : 0 < h0 := logHeight₁_pos_of_ne_zero_of_not_isOfFinOrder hrat0 hord
  set d_r : ℝ := (Module.finrank ℚ L : ℝ)
  have hd_pos : 0 < d_r := finrank_rat_cast_pos L
  have hh_eq : d_r * absoluteLogHeight rat = h0 :=
    (logHeight₁_eq_finrank_mul_absoluteLogHeight rat).symm
  -- Excluded bad places `S` dividing `α`, `β`, or `Δ`
  let S : Finset (FinPlace L) := activePlaces α ∪ activePlaces β ∪ activePlaces Δ_L
  have hαS : activePlaces α ⊆ S := fun v hv => by simp [S, hv]
  have hβS : activePlaces β ⊆ S := fun v hv => by simp [S, hv]
  have hsigk_pos : (0 : ℝ) < (sigmaOne k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hk (self_le_sigmaOne hk))
  set ε : ℝ := Real.exp (-4) / (32 * (sigmaOne k : ℝ))
  have hε_pos : 0 < ε := div_pos (Real.exp_pos (-4)) (by positivity)
  obtain ⟨A, hA_pos, hsum_ge⟩ :=
    sum_unitary_cyclotomicHomog_ge habc hα0 hβ0 hord hαS hβS hε_pos
  have htauk_pos : (0 : ℝ) < (tauCount k : ℝ) := by
    unfold tauCount
    exact_mod_cast Finset.card_pos.mpr ⟨k, Nat.mem_divisors_self k hk.ne'⟩
  let r0_real : ℝ :=
    (8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0)) ^ 2 + 4 * A / (Real.exp (-4) * h0) + 1
  set r0 : ℕ := Nat.ceil r0_real
  have hr0_ge : r0_real ≤ (r0 : ℝ) := Nat.le_ceil r0_real
  let C : ℝ := (r0 : ℝ) + d_r * Real.log 2 / (2 * (k : ℝ) * h0) + 1
  have hC_nn : 0 ≤ C := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [C]
    positivity
  refine ⟨C, hC_nn, ?_⟩
  intro x hx
  by_cases hx_small : Real.log x ≤ d_r * Real.log 2
  · have hden_pos : 0 < 2 * (k : ℝ) * d_r * absoluteLogHeight rat := by
      rw [mul_assoc (2 * (k : ℝ)), hh_eq]
      positivity
    have hlhs : Real.log x / (2 * (k : ℝ) * d_r * absoluteLogHeight rat) - C ≤ 0 := by
      have h1 : Real.log x / (2 * (k : ℝ) * d_r * absoluteLogHeight rat) ≤
          (d_r * Real.log 2) / (2 * (k : ℝ) * d_r * absoluteLogHeight rat) :=
        div_le_div_of_nonneg_right hx_small hden_pos.le
      have h2 : (d_r * Real.log 2) / (2 * (k : ℝ) * d_r * absoluteLogHeight rat) =
          d_r * Real.log 2 / (2 * (k : ℝ) * h0) := by
        rw [mul_assoc (2 * (k : ℝ)), hh_eq]
      dsimp only [C]
      linarith [show (0 : ℝ) ≤ (r0 : ℝ) from by positivity]
    exact hlhs.trans (by positivity)
  · have hx_big : d_r * Real.log 2 < Real.log x := not_le.mp hx_small
    set R : ℕ := Nat.floor ((Real.log x - d_r * Real.log 2) / ((k : ℝ) * h0))
    have hR_gt : (Real.log x - d_r * Real.log 2) / ((k : ℝ) * h0) - 1 < (R : ℝ) :=
      Nat.sub_one_lt_floor _
    have hR_le : (R : ℝ) ≤ (Real.log x - d_r * Real.log 2) / ((k : ℝ) * h0) :=
      Nat.floor_le (by positivity)
    let G : Finset ℕ := (Finset.Icc 1 R).filter fun r =>
      Real.exp (-4) * (r : ℝ) < (Nat.totient r : ℝ) ∧
      (sigmaOne r : ℝ) < 8 * (r : ℝ) ∧
      r0 < r
    have hG_card : (R / 2 : ℕ) - r0 ≤ G.card := by
      let G₀ : Finset ℕ := (Finset.Icc 1 R).filter fun (r : ℕ) =>
        Real.exp (-4) * (r : ℝ) < (Nat.totient r : ℝ) ∧ (sigmaOne r : ℝ) < 8 * (r : ℝ)
      have hG0_le : R / 2 ≤ G₀.card := card_good_totient_sigmaOne_ge R
      have hsub : G₀ ⊆ G ∪ Finset.Icc 1 r0 := by
        intro r hr
        rw [Finset.mem_union]
        by_cases hgt : r0 < r
        · left
          have h1 := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1, h1.2.2, hgt⟩
        · right
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1, not_lt.mp hgt⟩
      have hcard_u2 : G₀.card ≤ G.card + r0 := by
        calc
          G₀.card ≤ (G ∪ Finset.Icc 1 r0).card := Finset.card_le_card hsub
          _ ≤ G.card + (Finset.Icc 1 r0).card := Finset.card_union_le _ _
          _ = G.card + r0 := by simp
      omega
    -- For each `r ∈ G`, extract a contracted Lucas non-Wieferich place `𝔭` of `K` with `rankOfApparition = k * r`
    have hplace_of_G :
        ∀ r ∈ G, ∃ 𝔭 : FinPlace K,
          𝔭 ∈ lucasNonWieferichPlacesUpTo P Q k x ∧
          rankOfApparition P Q 𝔭 = k * r := by
      intro r hr
      simp only [G, Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨hr1, hrR⟩, htot_gt, hsig_lt, hr_gt_r0⟩ := hr
      set m : ℕ := k * r
      have hm_pos : 0 < m := mul_pos hk hr1
      have htot_m : Real.exp (-4) * (r : ℝ) < (Nat.totient m : ℝ) :=
        htot_gt.trans_le (by exact_mod_cast totient_le_totient_mul_left hk hr1)
      have hsig_m : (sigmaOne m : ℝ) < 8 * (sigmaOne k : ℝ) * (r : ℝ) := by
        have h1 : (sigmaOne m : ℝ) ≤ (sigmaOne k : ℝ) * (sigmaOne r : ℝ) := by
          exact_mod_cast sigmaOne_mul_le hk hr1
        have h2 : (sigmaOne k : ℝ) * (sigmaOne r : ℝ) < (sigmaOne k : ℝ) * (8 * (r : ℝ)) :=
          mul_lt_mul_of_pos_left hsig_lt hsigk_pos
        linarith
      have h2eps_sig : 2 * ε * (sigmaOne m : ℝ) < (1 / 2) * Real.exp (-4) * (r : ℝ) := by
        have hmul := mul_lt_mul_of_pos_left hsig_m (mul_pos two_pos hε_pos)
        have hid : 2 * ε * (8 * (sigmaOne k : ℝ) * (r : ℝ)) = (1 / 2) * Real.exp (-4) * (r : ℝ) := by
          dsimp only [ε]
          field_simp [hsigk_pos.ne']
          ring
        linarith
      have hdiff_gt : (1 / 2) * Real.exp (-4) * (r : ℝ) * h0 <
          ((Nat.totient m : ℝ) - 2 * ε * (sigmaOne m : ℝ)) * h0 := by
        have h1 : (1 / 2) * Real.exp (-4) * (r : ℝ) <
            (Nat.totient m : ℝ) - 2 * ε * (sigmaOne m : ℝ) := by linarith
        exact mul_lt_mul_of_pos_right h1 hh0_pos
      have htau_m : (tauCount m : ℝ) ≤ 2 * (tauCount k : ℝ) * Real.sqrt (r : ℝ) := by
        have h1 : (tauCount m : ℝ) ≤ (tauCount k : ℝ) * (tauCount r : ℝ) := by
          exact_mod_cast tauCount_mul_le hk hr1
        have h2 := mul_le_mul_of_nonneg_left (tauCount_le_two_mul_sqrt hr1) htauk_pos.le
        linarith
      have hr_gt_real : r0_real < (r : ℝ) := hr0_ge.trans_lt (by exact_mod_cast hr_gt_r0)
      have hsqrt_bound :
          2 * A * (tauCount k : ℝ) * Real.sqrt (r : ℝ) < (1 / 4) * Real.exp (-4) * (r : ℝ) * h0 := by
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
        have hr_gt_sq : (8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0)) ^ 2 < (r : ℝ) := by
          dsimp only [r0_real] at hr_gt_real
          have : 0 < 4 * A / (Real.exp (-4) * h0) + 1 := by positivity
          linarith
        have hsqrt_gt : 8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0) < Real.sqrt (r : ℝ) := by
          rw [← Real.sqrt_sq (show 0 ≤ 8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0) by positivity)]
          exact Real.sqrt_lt_sqrt (by positivity) hr_gt_sq
        have hmul := mul_lt_mul_of_pos_left hsqrt_gt (show 0 < Real.exp (-4) * h0 * Real.sqrt (r : ℝ) by positivity)
        have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
        have hcancel :
            Real.exp (-4) * h0 * Real.sqrt (r : ℝ) * (8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0)) =
              8 * A * (tauCount k : ℝ) * Real.sqrt (r : ℝ) := by
          have hne : Real.exp (-4) * h0 ≠ 0 := (mul_pos (Real.exp_pos (-4)) hh0_pos).ne'
          field_simp [hne]
        rw [hcancel] at hmul
        have hrhs_eq :
            Real.exp (-4) * h0 * Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) =
              Real.exp (-4) * (r : ℝ) * h0 := by
          rw [mul_assoc (Real.exp (-4) * h0), hsq]
          ring
        rw [hrhs_eq] at hmul
        linarith
      have hA_bound : A < (1 / 4) * Real.exp (-4) * (r : ℝ) * h0 := by
        have hgt : 4 * A / (Real.exp (-4) * h0) < (r : ℝ) := by
          dsimp only [r0_real] at hr_gt_real
          have h1 : 0 ≤ (8 * A * (tauCount k : ℝ) / (Real.exp (-4) * h0)) ^ 2 := sq_nonneg _
          linarith
        have hmul := mul_lt_mul_of_pos_left hgt (mul_pos (Real.exp_pos (-4)) hh0_pos)
        have hne : Real.exp (-4) * h0 ≠ 0 := (mul_pos (Real.exp_pos (-4)) hh0_pos).ne'
        have hcancel : Real.exp (-4) * h0 * (4 * A / (Real.exp (-4) * h0)) = 4 * A := by
          field_simp [hne]
        rw [hcancel] at hmul
        linarith
      have hpos_sum : 0 < ∑ v ∈ unitaryPlaces (α ^ m - β ^ m) \ S, localLogVal v (cyclotomicHomog α β m) := by
        have hge := hsum_ge hm_pos
        have hAtau : A * ((tauCount m : ℝ) + 1) ≤ 2 * A * (tauCount k : ℝ) * Real.sqrt (r : ℝ) + A := by
          nlinarith [hA_pos]
        linarith
      have hsum_zero : (∑ v ∈ unitaryPlaces (α ^ m - β ^ m) \ S, (0 : ℝ)) <
          ∑ v ∈ unitaryPlaces (α ^ m - β ^ m) \ S, localLogVal v (cyclotomicHomog α β m) := by
        simpa using hpos_sum
      obtain ⟨𝔓, h𝔓_mem, h𝔓_pos⟩ := Finset.exists_lt_of_sum_lt hsum_zero
      have h𝔓_unit : 𝔓 ∈ unitaryPlaces (α ^ m - β ^ m) := (Finset.mem_sdiff.mp h𝔓_mem).1
      have h𝔓_notS : 𝔓 ∉ S := (Finset.mem_sdiff.mp h𝔓_mem).2
      have hΦ_ne : cyclotomicHomog α β m ≠ 0 :=
        cyclotomicHomog_ne_zero_of_ratio_not_isOfFinOrder hβ0 hord hm_pos
      have hΦ_mem : cyclotomicHomog α β m ∈ 𝔓.asIdeal :=
        (localLogVal_pos_iff 𝔓 hΦ_ne).mp h𝔓_pos
      have hγ_notsq : α ^ m - β ^ m ∉ 𝔓.asIdeal ^ 2 := (Finset.mem_filter.mp h𝔓_unit).2
      set 𝔭 : FinPlace K := finPlaceUnder (K := K) 𝔓
      have hQ_not : Q ∉ 𝔭.asIdeal := by
        intro hQin
        have hmul_in : α * β ∈ 𝔓.asIdeal := by
          rw [hprod]
          exact (mem_finPlaceUnder_iff 𝔓 Q).mp hQin
        rcases 𝔓.isPrime.mem_or_mem hmul_in with hα_in | hβ_in
        · exact h𝔓_notS (hαS (mem_activePlaces_iff.mpr ⟨hα0, hα_in⟩))
        · exact h𝔓_notS (hβS (mem_activePlaces_iff.mpr ⟨hβ0, hβ_in⟩))
      have hΔ_not : lucasDisc P Q ∉ 𝔭.asIdeal := by
        intro hΔin
        have hΔL_in : Δ_L ∈ 𝔓.asIdeal := (mem_finPlaceUnder_iff 𝔓 (lucasDisc P Q)).mp hΔin
        exact h𝔓_notS (by simp [S, mem_activePlaces_iff.mpr ⟨hΔL0, hΔL_in⟩])
      obtain ⟨hrank_eq, hnw, hcong⟩ :=
        unitary_lucas_place_order_and_nonWieferich hsum hprod hm_pos hQ_not hΔ_not hΦ_mem hγ_notsq
      -- Bound `Nm_K(𝔭) ≤ Nm_L(𝔓) ≤ x`
      have hlogN_le : Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ Real.log x := by
        have hnorm_le : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) := by
          exact_mod_cast absNorm_finPlaceUnder_le (K := K) 𝔓
        have hnorm_pos : (0 : ℝ) < (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
          exact_mod_cast finPlace_absNorm_pos 𝔭
        have h0_le : Real.log (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ Real.log (Ideal.absNorm 𝔓.asIdeal : ℝ) :=
          Real.log_le_log hnorm_pos hnorm_le
        have h1 : Real.log (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ logNormOutside S (α ^ m - β ^ m) :=
          log_absNorm_le_logNormOutside_of_mem_unitaryPlaces h𝔓_mem
        have hγ_ne : α ^ m - β ^ m ≠ 0 := by
          intro h0_γ
          have hpow_eq : α ^ m = β ^ m := sub_eq_zero.mp h0_γ
          apply hord
          refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, ?_⟩
          rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m hβL)]
          exact congrArg (algebraMap (𝓞 L) L) hpow_eq
        have hβm_ne : β ^ m ≠ 0 := pow_ne_zero m hβ0
        have hβmS : activePlaces (β ^ m) ⊆ S := by
          intro v hv
          rw [mem_activePlaces_iff] at hv
          exact hβS (mem_activePlaces_iff.mpr ⟨hβ0, v.isPrime.mem_of_pow_mem m hv.2⟩)
        have h2 := logNormOutside_le_logHeight₁_div hγ_ne hβm_ne hβmS
        have hdiv_eq : (((α ^ m - β ^ m : 𝓞 L) : L) / ((β ^ m : 𝓞 L) : L)) = rat ^ m - 1 := by
          dsimp only [rat]
          push_cast
          rw [div_pow]
          field_simp [hβL]
        rw [hdiv_eq] at h2
        have h3 := Height.logHeight₁_sub_le (rat ^ m) 1
        rw [Height.logHeight₁_pow, Height.logHeight₁_one, add_zero,
          NumberField.totalWeight_eq_finrank] at h3
        have hr_le_real : (r : ℝ) ≤ (Real.log x - d_r * Real.log 2) / ((k : ℝ) * h0) :=
          (show (r : ℝ) ≤ (R : ℝ) from by exact_mod_cast hrR).trans hR_le
        have hmk_pos : 0 < (k : ℝ) * h0 := mul_pos (by positivity) hh0_pos
        have hm_h0 : (m : ℝ) * h0 ≤ Real.log x - d_r * Real.log 2 := by
          have hm_cast : (m : ℝ) = (k : ℝ) * (r : ℝ) := by exact_mod_cast rfl
          rw [hm_cast, mul_assoc]
          have hmul := mul_le_mul_of_nonneg_left hr_le_real hmk_pos.le
          rw [mul_div_cancel₀ _ hmk_pos.ne'] at hmul
          linarith
        dsimp only [h0, rat, d_r] at h0_le h1 h2 h3 hm_h0 ⊢
        linarith
      have hN_le_x : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ x := by
        have hN_pos : (0 : ℝ) < (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
          exact_mod_cast finPlace_absNorm_pos 𝔭
        exact (Real.log_le_log_iff hN_pos hx).mp hlogN_le
      have hk_dvd_rank : k ∣ rankOfApparition P Q 𝔭 := by
        rw [hrank_eq]
        exact dvd_mul_right k r
      have hprog_cong :
          (Ideal.absNorm 𝔭.asIdeal ≡ 1 [MOD k] ∧
              lucasU P Q (Ideal.absNorm 𝔭.asIdeal - 1) ∈ 𝔭.asIdeal ∧
              lucasU P Q (Ideal.absNorm 𝔭.asIdeal - 1) ∉ 𝔭.asIdeal ^ 2) ∨
            (k ∣ Ideal.absNorm 𝔭.asIdeal + 1 ∧
              lucasU P Q (Ideal.absNorm 𝔭.asIdeal + 1) ∈ 𝔭.asIdeal ∧
              lucasU P Q (Ideal.absNorm 𝔭.asIdeal + 1) ∉ 𝔭.asIdeal ^ 2) := by
        rcases hcong with ⟨hdvd1, hm1, hn1⟩ | ⟨hdvd2, hm2, hn2⟩
        · left
          have hdvd_k : k ∣ Ideal.absNorm 𝔭.asIdeal - 1 := (dvd_mul_right k r).trans hdvd1
          have hN_ge1 : 1 ≤ Ideal.absNorm 𝔭.asIdeal := (one_lt_absNorm_of_finPlace 𝔭).le
          exact ⟨(Nat.modEq_iff_dvd' hN_ge1 |>.mpr hdvd_k).symm, hm1, hn1⟩
        · right
          exact ⟨(dvd_mul_right k r).trans hdvd2, hm2, hn2⟩
      exact ⟨𝔭, ⟨hN_le_x, hnw, hk_dvd_rank, hprog_cong⟩, hrank_eq⟩
    -- Inject `G` into `(lucasNonWieferichPlacesUpTo P Q k x).toFinset` via `rankOfApparition P Q`
    choose f_place hf_mem hf_rank using hplace_of_G
    have hf_inj : ∀ r₁ (hr₁ : r₁ ∈ G) r₂ (hr₂ : r₂ ∈ G),
        f_place r₁ hr₁ = f_place r₂ hr₂ → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hf_rank r₁ hr₁
      have h2 := hf_rank r₂ hr₂
      rw [heq, h2] at h1
      exact mul_left_cancel₀ hk.ne' h1.symm
    have hfin_nw := lucasNonWieferichPlacesUpTo_finite P Q k x
    have himg_sub : G.attach.image (fun r => f_place r.1 r.2) ⊆ hfin_nw.toFinset := by
      intro 𝔭 h𝔭
      rcases Finset.mem_image.mp h𝔭 with ⟨⟨r, hr⟩, _, rfl⟩
      exact hfin_nw.mem_toFinset.mpr (hf_mem r hr)
    have hG_le_card : G.card ≤ Nat.card (lucasNonWieferichPlacesUpTo P Q k x) := by
      have h1 : G.attach.card = (G.attach.image (fun r => f_place r.1 r.2)).card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro ⟨r₁, hr₁⟩ _ ⟨r₂, hr₂⟩ _ heq
        exact Subtype.ext (hf_inj r₁ hr₁ r₂ hr₂ heq)
      rw [Finset.card_attach] at h1
      have h2 : G.card ≤ hfin_nw.toFinset.card := h1 ▸ Finset.card_le_card himg_sub
      have h3 : hfin_nw.toFinset.card = Nat.card (lucasNonWieferichPlacesUpTo P Q k x) := by
        let : Fintype (lucasNonWieferichPlacesUpTo P Q k x) := hfin_nw.fintype
        rw [Set.Finite.card_toFinset]
        exact (Nat.card_eq_fintype_card).symm
      omega
    have hR2_ge : ((R : ℝ) - 1) / 2 ≤ ((R / 2 : ℕ) : ℝ) := by
      have hnat : R ≤ 2 * (R / 2) + 1 := by omega
      have hreal : (R : ℝ) ≤ 2 * ((R / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hsub_le : ((R / 2 : ℕ) : ℝ) - (r0 : ℝ) ≤
        (Nat.card (lucasNonWieferichPlacesUpTo P Q k x) : ℝ) := by
      have hnat : (R / 2 : ℕ) - r0 ≤ Nat.card (lucasNonWieferichPlacesUpTo P Q k x) :=
        hG_card.trans hG_le_card
      have hreal : ((R / 2 : ℕ) : ℝ) - (r0 : ℝ) ≤ (((R / 2 : ℕ) - r0 : ℕ) : ℝ) := by
        by_cases hle : r0 ≤ R / 2
        · rw [Nat.cast_sub hle]
        · have hz : (R / 2 : ℕ) - r0 = 0 := Nat.sub_eq_zero_of_le (not_le.mp hle).le
          rw [hz]
          have : ((R / 2 : ℕ) : ℝ) < (r0 : ℝ) := by exact_mod_cast not_le.mp hle
          simp only [Nat.cast_zero]
          linarith
      exact hreal.trans (by exact_mod_cast hnat)
    have hden_eq : 2 * (k : ℝ) * d_r * absoluteLogHeight rat = 2 * (k : ℝ) * h0 := by
      rw [mul_assoc (2 * (k : ℝ)), hh_eq]
    rw [hden_eq]
    have hlog_step :
        Real.log x / (2 * (k : ℝ) * h0) - C ≤ ((R : ℝ) - 1) / 2 - (r0 : ℝ) := by
      have h1 : (Real.log x - d_r * Real.log 2) / (2 * (k : ℝ) * h0) - 1 < ((R : ℝ) - 1) / 2 := by
        have hdiv := div_lt_div_of_pos_right hR_gt (by norm_num : (0 : ℝ) < 2)
        have heq1 :
            ((Real.log x - d_r * Real.log 2) / ((k : ℝ) * h0) - 1) / 2 =
              (Real.log x - d_r * Real.log 2) / (2 * (k : ℝ) * h0) - 1 / 2 := by
          ring
        linarith
      dsimp only [C]
      have heq2 :
          (Real.log x - d_r * Real.log 2) / (2 * (k : ℝ) * h0) =
            Real.log x / (2 * (k : ℝ) * h0) - d_r * Real.log 2 / (2 * (k : ℝ) * h0) := by
        ring
      linarith
    linarith

/-- **Masser-`abc` Version of the Number-Field Lucas Non-Wieferich Progression Lower Bound**:
Assuming `MasserNumberFieldAbcOn L`, the same `≫ log x` progression lower bound holds for every
number field `K`, every modulus `k ≥ 1`, and every non-degenerate Lucas pair `(P, Q) ∈ (𝓞 K)²`. -/
theorem numberField_lucasNonWieferich_progression_lower_bound_of_masserAbc
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (hmasser : MasserNumberFieldAbcOn L) {k : ℕ} (hk : 0 < k)
    {P Q : 𝓞 K} {α β : 𝓞 L}
    (hsum : α + β = algebraMap (𝓞 K) (𝓞 L) P)
    (hprod : α * β = algebraMap (𝓞 K) (𝓞 L) Q)
    (hQ0 : Q ≠ 0) (hΔ0 : lucasDisc P Q ≠ 0)
    (hord : ¬ IsOfFinOrder ((α : L) / (β : L))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 0 < x →
        Real.log x /
            (2 * (k : ℝ) * (Module.finrank ℚ L : ℝ) *
              absoluteLogHeight ((α : L) / (β : L))) - C ≤
          (Nat.card (lucasNonWieferichPlacesUpTo P Q k x) : ℝ) :=
  numberField_lucasNonWieferich_progression_lower_bound
    ((numberFieldAbcOn_iff_masserNumberFieldAbcOn L).mpr hmasser) hk hsum hprod hQ0 hΔ0 hord

/-- **Exact `iff` Characterization of Infinitely Many `k`-Progression Lucas Non-Wieferich Places**:
Assuming `NumberFieldAbcOn L`, for every number field `K`, every pair `(P, Q) ∈ (𝓞 K)²`, and every
`k ≥ 1`, `{𝔭 : FinPlace K | IsProgressionLucasNonWieferichPlace P Q k 𝔭}` is infinite if and only if
`Q ≠ 0`, `lucasDisc P Q ≠ 0`, and `(α : L) / (β : L)` is not a root of unity. -/
theorem lucasNonWieferichPlaces_progression_infinite_iff
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (habc : NumberFieldAbcOn L) {k : ℕ} (hk : 0 < k)
    {P Q : 𝓞 K} {α β : 𝓞 L}
    (hsum : α + β = algebraMap (𝓞 K) (𝓞 L) P)
    (hprod : α * β = algebraMap (𝓞 K) (𝓞 L) Q) :
    {𝔭 : FinPlace K | IsProgressionLucasNonWieferichPlace P Q k 𝔭}.Infinite ↔
      Q ≠ 0 ∧ lucasDisc P Q ≠ 0 ∧ ¬ IsOfFinOrder ((α : L) / (β : L)) := by
  constructor
  · intro hinf
    by_contra hnot
    have hdeg : Q = 0 ∨ lucasDisc P Q = 0 ∨ IsOfFinOrder ((α : L) / (β : L)) := by
      by_cases hQ : Q = 0
      · exact Or.inl hQ
      · by_cases hΔ : lucasDisc P Q = 0
        · exact Or.inr (Or.inl hΔ)
        · exact Or.inr (Or.inr (not_not.mp fun hn => hnot ⟨hQ, hΔ, hn⟩))
    have hfin_all := finite_lucasNonWieferichPlaces_of_degenerate hsum hprod hdeg
    have hsub :
        {𝔭 : FinPlace K | IsProgressionLucasNonWieferichPlace P Q k 𝔭} ⊆
        {𝔭 : FinPlace K | IsLucasNonWieferichPlace P Q 𝔭} := fun _ h => h.1
    exact hinf (hfin_all.subset hsub)
  · rintro ⟨hQ0, hΔ0, hord⟩
    intro hfin
    obtain ⟨C, _, hbound⟩ :=
      numberField_lucasNonWieferich_progression_lower_bound habc hk hsum hprod hQ0 hΔ0 hord
    set N : ℕ := Nat.card {𝔭 : FinPlace K | IsProgressionLucasNonWieferichPlace P Q k 𝔭}
    have hQL_ne : algebraMap (𝓞 K) (𝓞 L) Q ≠ 0 := fun h =>
      hQ0 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L) (by simpa using h))
    have hαL : (α : L) ≠ 0 := fun h =>
      hQL_ne (by rw [← hprod, show α = 0 from Subtype.ext h, zero_mul])
    have hβL : (β : L) ≠ 0 := fun h =>
      hQL_ne (by rw [← hprod, show β = 0 from Subtype.ext h, mul_zero])
    have hden_pos :
        0 < 2 * (k : ℝ) * (Module.finrank ℚ L : ℝ) * absoluteLogHeight ((α : L) / (β : L)) := by
      have hh1 := logHeight₁_pos_of_ne_zero_of_not_isOfFinOrder (div_ne_zero hαL hβL) hord
      rw [mul_assoc (2 * (k : ℝ)), ← logHeight₁_eq_finrank_mul_absoluteLogHeight]
      positivity
    set X : ℝ :=
      Real.exp (((N : ℝ) + C + 1) *
        (2 * (k : ℝ) * (Module.finrank ℚ L : ℝ) * absoluteLogHeight ((α : L) / (β : L))))
    have hX_pos : 0 < X := Real.exp_pos _
    have hb := hbound X hX_pos
    have hcard_le : Nat.card (lucasNonWieferichPlacesUpTo P Q k X) ≤ N := by
      have : Finite {𝔭 : FinPlace K | IsProgressionLucasNonWieferichPlace P Q k 𝔭} := hfin
      have hsub : lucasNonWieferichPlacesUpTo P Q k X ⊆
          {𝔭 : FinPlace K | IsProgressionLucasNonWieferichPlace P Q k 𝔭} := fun _ h => h.2
      exact Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    have hlogX :
        Real.log X /
            (2 * (k : ℝ) * (Module.finrank ℚ L : ℝ) * absoluteLogHeight ((α : L) / (β : L))) =
          (N : ℝ) + C + 1 := by
      dsimp only [X]
      rw [Real.log_exp, mul_div_cancel_right₀ _ hden_pos.ne']
    have hcard_leR : (Nat.card (lucasNonWieferichPlacesUpTo P Q k X) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hcard_le
    linarith

/-- **Exact `iff` Characterization of Infinitely Many Lucas Non-Wieferich Places**:
Assuming `NumberFieldAbcOn L`, `{𝔭 : FinPlace K | IsLucasNonWieferichPlace P Q 𝔭}` is infinite
if and only if `Q ≠ 0`, `lucasDisc P Q ≠ 0`, and `(α : L) / (β : L)` is not a root of unity. -/
theorem lucasNonWieferichPlaces_infinite_iff
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (habc : NumberFieldAbcOn L)
    {P Q : 𝓞 K} {α β : 𝓞 L}
    (hsum : α + β = algebraMap (𝓞 K) (𝓞 L) P)
    (hprod : α * β = algebraMap (𝓞 K) (𝓞 L) Q) :
    {𝔭 : FinPlace K | IsLucasNonWieferichPlace P Q 𝔭}.Infinite ↔
      Q ≠ 0 ∧ lucasDisc P Q ≠ 0 ∧ ¬ IsOfFinOrder ((α : L) / (β : L)) := by
  constructor
  · intro hinf
    by_contra hnot
    have hdeg : Q = 0 ∨ lucasDisc P Q = 0 ∨ IsOfFinOrder ((α : L) / (β : L)) := by
      by_cases hQ : Q = 0
      · exact Or.inl hQ
      · by_cases hΔ : lucasDisc P Q = 0
        · exact Or.inr (Or.inl hΔ)
        · exact Or.inr (Or.inr (not_not.mp fun hn => hnot ⟨hQ, hΔ, hn⟩))
    exact hinf (finite_lucasNonWieferichPlaces_of_degenerate hsum hprod hdeg)
  · intro hnd
    have hinf1 :=
      (lucasNonWieferichPlaces_progression_infinite_iff habc Nat.one_pos hsum hprod).mpr hnd
    exact hinf1.mono fun _ h => h.1

end MainTheorems

end TruthMines.NumberFieldLucasNonWieferich
