module

public import TruthMines.TwinPrimeParityBarrier.SubdivisionFreeFourthMomentExponent23

/-!
# Short-Prime Triprime Decoupling `q₁ × (q₂ * q₃)` and Maynard II (`arXiv:2006.07088`) Type-II Convolution Bridge

In `DecoupledTriprimeLinearSieve.lean`, ordered triprime products `m = q₁ * q₂ * q₃`
(`z ≤ q₁ ≤ q₂ ≤ q₃`, `q₁ * q₂ * q₃ ≤ N + 2`, `z = ⌊N^{27/100}⌋₊`) were decoupled as
`(q₁ * q₂) × q₃`, making the *largest* prime factor `q₃` the Siegel–Walfisz prime variable.
Because `q₃` can reach `(N + 2) / z² ≍ N^{46/100} > N^{2/5} = N^{0.40}`, that orientation hits two
analytic barriers for Type-II convolutions at switching level `θ_switch ≥ 54/100`:
- **Maynard II (`arXiv:2006.07088`, Proposition 5.1, p. 7)** requires triple well-factorability
  (`IsTriplyWellFactorable`) together with the short-variable ceiling `N_short ≤ x^{2/5}`; and
- **Bombieri–Friedlander–Iwaniec (1986, *Acta Math.* 156, Theorem 1)** — equivalently the
  double-well-factorable `Q₃ = 1` specialization of **Maynard II (`arXiv:2006.07088`,
  Proposition 8.2)** — requires `N_short * Q < x^{1 - 8ε}`, which fails at `ν = 46/100, θ = 54/100`
  (`0.46 + 0.54 = 1.00`, formalized below as `maynardII_doubleFactorable_obstruction_at_old_q3`).

This module resolves both issues unconditionally by switching the triprime decoupling to the
**smallest prime factor `q₁ × (q₂ * q₃)`**:

1. **Triple Well-Factorability Hierarchy, Modulus-2 (`δ₂`) Persistence, and Diverging-Scale
   `brunPairSieveWeight` Witness (`IsTriplyWellFactorable`, `IsOddTriplyWellFactorable`,
   `IsTriplyWellFactorable.toIsWellFactorable`, `isTriplyWellFactorable_mono`,
   `isTriplyWellFactorable_delta_two`, `isOddTriplyWellFactorable_brunPairSieveWeight`)**:
   - Formalizes Maynard II (`arXiv:2006.07088`, Definition 2) triple well-factorability and proves
     every triply well-factorable weight is doubly well-factorable.
   - Proves that the modulus-`2` point mass `δ₂` remains `IsTriplyWellFactorable Q` for every
     `Q ≥ 8`, confirming that odd support (`∀ d, Even d → lam d = 0`) remains mandatory under triple
     well-factorability.
   - Proves that `brunPairSieveWeight y` satisfies `IsOddTriplyWellFactorable Q` whenever `1 ≤ y`
     and `(y : ℝ) ^ 6 ≤ Q` (giving a diverging-scale nontrivial witness `y(N) = ⌊N^{(θ - ε)/6}⌋₊`).

2. **Exact Maynard II Proposition 8.2 / BFI Theorem 1 Convolution Exponent Polytope
   (`MaynardIIConvolutionExponents`, `maynardII_doubleFactorable_obstruction_at_old_q3`,
   `maynardII_doubleFactorable_holds_on_shortPrime_band`)**:
   - Proves that at `q₃ = 0` (double well-factorability `Q₃ = 1`, which odd-supported Iwaniec
     linear upper-bound sieve weights satisfy directly), `ν = 46/100` admits **no** valid split at
     `θ_switch ≥ 54/100`, whereas across the **entire** short-prime band `ν ∈ [27/100, 34/100]`
     (covering `[27/100, 1/3 + δ/2]`) and `θ_switch ∈ [54/100, 555/1000]`, the pure double split
     `(q₁, q₂, q₃) = (ν - 2ε, θ_switch - ν + 2ε, 0)` satisfies all four Maynard-II Proposition 8.2
     convolution inequalities simultaneously (and Maynard II Proposition 9.1 + Proposition 8.2
     extends linear-sieve weights further to `θ_switch < 7/12` on the same band `ν ≤ 1/3 + δ/2`).

3. **Short-Prime `q₁ × (q₂ * q₃)` Decoupling Eliminating All `> N^{2/5}` Boxes & Upgraded Master
   Reduction (`triprimeShortPrimeBoxes`, `triprimeShortPrimeBoxes_triQ₂_lt_rpow_two_fifths`,
   `eventually_triprimeShortPrimeBoxes_triQ₂_le_rpow_third_add`, `triprimeUpperSemiprimeCoeff`,
   `eventually_triprimeShortPrimeUncovered_card_lt`,
   `siftedTriprimeShifts_card_le_shortPrimeMain_add_discrepancy`,
   `twinPrimeConjecture_of_shortPrimeMaynardII_exp23_and_roughPartSlices`)**:
   - Every ordered triprime triple `(q₁, q₂, q₃)` satisfies `q₁ ^ 3 ≤ N + 2` unconditionally
     (`cube_le_of_mem_orderedTriprimeTriples`).
   - Enforcing `(triQ₂ N b) ^ 3 ≤ N + 2` on `triprimeShortPrimeBoxes D N` loses **zero** covered
     interior triples (since `triQ₂ N b ≤ q₂ ≤ q₃` and `triL₂ N b * triQ₂ N b ≤ N + 2` automatically
     imply `(triQ₂ N b) ^ 3 ≤ N + 2`), while guaranteeing on **100% of boxes**:
     - `((triQ₂ N b : ℝ)) < (N : ℝ) ^ (2 / 5 : ℝ)` for every `N ≥ 8` (Maynard II Prop. 5.1), and
     - `((triQ₂ N b : ℝ)) ≤ (N : ℝ) ^ (1 / 3 + δ / 2)` eventually for every `δ > 0`
       (Maynard II Prop. 9.1).
   - Discharges the uncovered diagonal (`q₁ ≤ q₂ < triQ₂ N b`) and upper-hyperbola boundary triples
     unconditionally at `O(N / (log N)^{16}) = o(W)`, and assembles the upgraded master reduction
     `twinPrimeConjecture_of_shortPrimeMaynardII_exp23_and_roughPartSlices`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Triple Well-Factorability (`IsTriplyWellFactorable`, `IsOddTriplyWellFactorable`) -/

/-- **Maynard II (`arXiv:2006.07088`, Definition 2) Triply Well-Factorable Weight of Level `Q`**:
A sequence `lam : ℕ → ℝ` supported on `1 ≤ d ≤ Q` is triply well-factorable of level `Q` if for
every triple factorization `Q = Q₁ * Q₂ * Q₃` (`1 ≤ Q₁, Q₂, Q₃`), `lam` factors on `d ≥ 1` as the
3-fold Dirichlet convolution `γ₁ * γ₂ * γ₃` of `1`-bounded sequences supported on `[1, Q₁]`,
`[1, Q₂]`, and `[1, Q₃]`. -/
def IsTriplyWellFactorable (Q : ℝ) (lam : ℕ → ℝ) : Prop :=
  (∀ d : ℕ, (d = 0 ∨ Q < (d : ℝ)) → lam d = 0) ∧
  ∀ Q₁ Q₂ Q₃ : ℝ, 1 ≤ Q₁ → 1 ≤ Q₂ → 1 ≤ Q₃ → Q = Q₁ * Q₂ * Q₃ →
    ∃ γ₁ γ₂ γ₃ : ℕ → ℝ,
      (∀ d₁ : ℕ, |γ₁ d₁| ≤ 1 ∧ ((d₁ = 0 ∨ Q₁ < (d₁ : ℝ)) → γ₁ d₁ = 0)) ∧
      (∀ d₂ : ℕ, |γ₂ d₂| ≤ 1 ∧ ((d₂ = 0 ∨ Q₂ < (d₂ : ℝ)) → γ₂ d₂ = 0)) ∧
      (∀ d₃ : ℕ, |γ₃ d₃| ≤ 1 ∧ ((d₃ = 0 ∨ Q₃ < (d₃ : ℝ)) → γ₃ d₃ = 0)) ∧
      ∀ d : ℕ, 1 ≤ d →
        lam d = ∑ p₁ ∈ d.divisorsAntidiagonal,
          γ₁ p₁.1 * ∑ p₂ ∈ p₁.2.divisorsAntidiagonal, γ₂ p₂.1 * γ₃ p₂.2

/-- **Odd-Supported Triply Well-Factorable Weight of Level `Q`**. -/
def IsOddTriplyWellFactorable (Q : ℝ) (lam : ℕ → ℝ) : Prop :=
  IsTriplyWellFactorable Q lam ∧ ∀ d : ℕ, Even d → lam d = 0

/-- Every triply well-factorable weight of level `Q` is doubly well-factorable of level `Q`
(by setting `Q₃ = 1`). -/
theorem IsTriplyWellFactorable.toIsWellFactorable
    {Q : ℝ} {lam : ℕ → ℝ} (h : IsTriplyWellFactorable Q lam) :
    IsWellFactorable Q lam := by
  refine ⟨h.1, fun Q₁ Q₂ hQ₁ hQ₂ hQ_eq => ?_⟩
  rcases h.2 Q₁ Q₂ 1 hQ₁ hQ₂ le_rfl (by linarith) with ⟨γ₁, γ₂, γ₃, hγ₁, hγ₂, hγ₃, hconv⟩
  refine ⟨γ₁, fun d₂ => γ₂ d₂ * γ₃ 1, hγ₁, ?_, ?_⟩
  · intro d₂
    refine ⟨?_, fun hd₂ => by dsimp only; rw [(hγ₂ d₂).2 hd₂, zero_mul]⟩
    calc |γ₂ d₂ * γ₃ 1| = |γ₂ d₂| * |γ₃ 1| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (hγ₂ d₂).1 (hγ₃ 1).1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro d hd1
    rw [hconv d hd1]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    congr 1
    have hmul : p₁.1 * p₁.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
    have hp₁2_pos : 1 ≤ p₁.2 := by
      rcases Nat.eq_zero_or_pos p₁.2 with h0 | hpos
      · rw [h0, mul_zero] at hmul; omega
      · exact hpos
    rw [Finset.sum_eq_single (p₁.2, 1)]
    · rintro ⟨a, b⟩ hab hne
      have hab_mul : a * b = p₁.2 := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have hb_ne1 : b ≠ 1 := by
        intro hb1; subst hb1; rw [mul_one] at hab_mul; subst hab_mul; exact hne rfl
      have hb_zero : γ₃ b = 0 := by
        rcases Nat.eq_zero_or_pos b with rfl | hb_pos
        · exact (hγ₃ 0).2 (Or.inl rfl)
        · have hb2 : 2 ≤ b := by omega
          exact (hγ₃ b).2 (Or.inr (by exact_mod_cast (by omega : 1 < b)))
      rw [hb_zero, mul_zero]
    · intro hnot
      exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one p₁.2, by omega⟩) hnot

theorem IsOddTriplyWellFactorable.toIsOddWellFactorable
    {Q : ℝ} {lam : ℕ → ℝ} (h : IsOddTriplyWellFactorable Q lam) :
    IsOddWellFactorable Q lam :=
  ⟨h.1.toIsWellFactorable, h.2⟩

/-- Level monotonicity of `IsTriplyWellFactorable`: if `1 ≤ Q ≤ Q'`, any weight triply
well-factorable of level `Q` is triply well-factorable of level `Q'`. -/
theorem isTriplyWellFactorable_mono
    {Q Q' : ℝ} {lam : ℕ → ℝ} (hQ : 1 ≤ Q) (hQQ' : Q ≤ Q')
    (h : IsTriplyWellFactorable Q lam) :
    IsTriplyWellFactorable Q' lam := by
  refine ⟨fun d hd => h.1 d (hd.imp id fun hgt => lt_of_le_of_lt hQQ' hgt), ?_⟩
  intro Q₁' Q₂' Q₃' hQ₁' hQ₂' hQ₃' hQ'_eq
  let Q₁ := min Q₁' Q
  have hQ₁_ge1 : 1 ≤ Q₁ := le_min hQ₁' hQ
  have hQ₁_pos : 0 < Q₁ := lt_of_lt_of_le zero_lt_one hQ₁_ge1
  have hQ₁_le_Q : Q₁ ≤ Q := min_le_right _ _
  have hQ₁_le' : Q₁ ≤ Q₁' := min_le_left _ _
  let Q₂ := min Q₂' (Q / Q₁)
  have hQ_div1 : 1 ≤ Q / Q₁ := (one_le_div hQ₁_pos).mpr hQ₁_le_Q
  have hQ₂_ge1 : 1 ≤ Q₂ := le_min hQ₂' hQ_div1
  have hQ₂_pos : 0 < Q₂ := lt_of_lt_of_le zero_lt_one hQ₂_ge1
  have hQ₂_le' : Q₂ ≤ Q₂' := min_le_left _ _
  have hQ₁₂_le_Q : Q₁ * Q₂ ≤ Q := by
    have hle : Q₂ ≤ Q / Q₁ := min_le_right _ _
    calc Q₁ * Q₂ ≤ Q₁ * (Q / Q₁) := mul_le_mul_of_nonneg_left hle hQ₁_pos.le
      _ = Q := mul_div_cancel₀ Q (ne_of_gt hQ₁_pos)
  let Q₃ := Q / (Q₁ * Q₂)
  have hQ₁₂_pos : 0 < Q₁ * Q₂ := mul_pos hQ₁_pos hQ₂_pos
  have hQ₃_ge1 : 1 ≤ Q₃ := (one_le_div hQ₁₂_pos).mpr hQ₁₂_le_Q
  have hQ_mul : Q = Q₁ * Q₂ * Q₃ := by
    dsimp [Q₃]; rw [mul_div_cancel₀ Q (ne_of_gt hQ₁₂_pos)]
  have hQ₃_le' : Q₃ ≤ Q₃' := by
    rcases min_cases Q₂' (Q / Q₁) with ⟨hQ₂_eq, _⟩ | ⟨hQ₂_eq, _⟩
    · have hQ₂_eq' : Q₂ = Q₂' := hQ₂_eq
      rcases min_cases Q₁' Q with ⟨hQ₁_eq, _⟩ | ⟨hQ₁_eq, _⟩
      · have hQ₁_eq' : Q₁ = Q₁' := hQ₁_eq
        have hprod' : Q₁' * Q₂' = Q₁ * Q₂ := by rw [hQ₁_eq', hQ₂_eq']
        dsimp [Q₃]
        rw [← hprod', div_le_iff₀ (mul_pos (lt_of_lt_of_le zero_lt_one hQ₁')
          (lt_of_lt_of_le zero_lt_one hQ₂'))]
        linarith only [hQQ', hQ'_eq]
      · have hQ₁_eq' : Q₁ = Q := hQ₁_eq
        have hdiv1 : Q / Q₁ = 1 := by
          rw [hQ₁_eq', div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one hQ))]
        have hQ₂_one : Q₂ = 1 :=
          le_antisymm ((min_le_right Q₂' (Q / Q₁)).trans_eq hdiv1) hQ₂_ge1
        have hQ₃_one : Q₃ = 1 := by
          change Q / (Q₁ * Q₂) = 1
          rw [hQ₁_eq', hQ₂_one, mul_one, div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one hQ))]
        linarith only [hQ₃_one, hQ₃']
    · have hQ₂_eq' : Q₂ = Q / Q₁ := hQ₂_eq
      have hQ₁₂_eq : Q₁ * Q₂ = Q := by
        rw [hQ₂_eq', mul_div_cancel₀ Q (ne_of_gt hQ₁_pos)]
      have hQ₃_one : Q₃ = 1 := by
        change Q / (Q₁ * Q₂) = 1
        rw [hQ₁₂_eq, div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one hQ))]
      linarith only [hQ₃_one, hQ₃']
  rcases h.2 Q₁ Q₂ Q₃ hQ₁_ge1 hQ₂_ge1 hQ₃_ge1 hQ_mul with ⟨γ₁, γ₂, γ₃, hγ₁, hγ₂, hγ₃, hconv⟩
  refine ⟨γ₁, γ₂, γ₃,
    fun d₁ => ⟨(hγ₁ d₁).1, fun hd => (hγ₁ d₁).2 (hd.imp id (lt_of_le_of_lt hQ₁_le'))⟩,
    fun d₂ => ⟨(hγ₂ d₂).1, fun hd => (hγ₂ d₂).2 (hd.imp id (lt_of_le_of_lt hQ₂_le'))⟩,
    fun d₃ => ⟨(hγ₃ d₃).1, fun hd => (hγ₃ d₃).2 (hd.imp id (lt_of_le_of_lt hQ₃_le'))⟩,
    hconv⟩

/-- **Modulus-2 (`δ₂`) Persistence Under Triple Well-Factorability**:
For every level `Q ≥ 8`, the modulus-`2` indicator `δ₂(d) = 1_{d = 2}` is **triply well-factorable**
of level `Q` (`Q = Q₁ * Q₂ * Q₃ ≥ 8` forces `max(Q₁, Q₂, Q₃) ≥ 2`), proving that odd support remains
mandatory even under Maynard II's `IsTriplyWellFactorable` hypothesis. -/
theorem isTriplyWellFactorable_delta_two {Q : ℝ} (hQ : 8 ≤ Q) :
    IsTriplyWellFactorable Q (fun d => if d = 2 then 1 else 0) := by
  let δ₁ : ℕ → ℝ := fun d => if d = 1 then 1 else 0
  let δ₂ : ℕ → ℝ := fun d => if d = 2 then 1 else 0
  have hδ₁_ok : ∀ X : ℝ, 1 ≤ X → ∀ d : ℕ, |δ₁ d| ≤ 1 ∧ ((d = 0 ∨ X < (d : ℝ)) → δ₁ d = 0) := by
    intro X hX d
    dsimp [δ₁]
    refine ⟨by split_ifs <;> norm_num, fun hd => ?_⟩
    rcases hd with rfl | hgt
    · simp
    · have hne1 : d ≠ 1 := by intro h1; subst h1; norm_num at hgt; linarith
      simp [hne1]
  have hδ₂_ok : ∀ X : ℝ, 2 ≤ X → ∀ d : ℕ, |δ₂ d| ≤ 1 ∧ ((d = 0 ∨ X < (d : ℝ)) → δ₂ d = 0) := by
    intro X hX d
    dsimp [δ₂]
    refine ⟨by split_ifs <;> norm_num, fun hd => ?_⟩
    rcases hd with rfl | hgt
    · simp
    · have hne2 : d ≠ 2 := by intro h2; subst h2; norm_num at hgt; linarith
      simp [hne2]
  have hconv_δ₁_right : ∀ (f : ℕ → ℝ) (m : ℕ), 1 ≤ m →
      (∑ p₂ ∈ m.divisorsAntidiagonal, f p₂.1 * δ₁ p₂.2) = f m := by
    intro f m hm
    rw [Finset.sum_eq_single (m, 1)]
    · dsimp [δ₁]; simp
    · rintro ⟨a, b⟩ hab hne
      have hmul : a * b = m := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have hb_ne1 : b ≠ 1 := by
        intro hb1; subst hb1; rw [mul_one] at hmul; subst hmul; exact hne rfl
      simp [δ₁, hb_ne1]
    · intro hnot
      exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one m, by omega⟩) hnot
  have hconv_δ₁_left : ∀ (f : ℕ → ℝ) (m : ℕ), 1 ≤ m →
      (∑ p₂ ∈ m.divisorsAntidiagonal, δ₁ p₂.1 * f p₂.2) = f m := by
    intro f m hm
    rw [Finset.sum_eq_single (1, m)]
    · dsimp [δ₁]; simp
    · rintro ⟨a, b⟩ hab hne
      have hmul : a * b = m := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have ha_ne1 : a ≠ 1 := by
        intro ha1; subst ha1; rw [one_mul] at hmul; subst hmul; exact hne rfl
      simp [δ₁, ha_ne1]
    · intro hnot
      exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul m, by omega⟩) hnot
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases hd with rfl | hgt
    · simp
    · have hne2 : d ≠ 2 := by intro h2; subst h2; norm_num at hgt; linarith
      simp [hne2]
  · intro Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ hQ_mul
    have hge2 : 2 ≤ Q₁ ∨ 2 ≤ Q₂ ∨ 2 ≤ Q₃ := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨h1, h2, h3⟩
      have h12 : Q₁ * Q₂ < 4 := by nlinarith
      have h123 : Q₁ * Q₂ * Q₃ < 8 := by nlinarith
      linarith
    rcases hge2 with h2₁ | h2₂ | h2₃
    · refine ⟨δ₂, δ₁, δ₁, hδ₂_ok Q₁ h2₁, hδ₁_ok Q₂ hQ₂, hδ₁_ok Q₃ hQ₃, fun d hd => ?_⟩
      have hrew : (∑ p₁ ∈ d.divisorsAntidiagonal,
          δ₂ p₁.1 * ∑ p₂ ∈ p₁.2.divisorsAntidiagonal, δ₁ p₂.1 * δ₁ p₂.2) =
          ∑ p₁ ∈ d.divisorsAntidiagonal, δ₂ p₁.1 * δ₁ p₁.2 := by
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        have hmul : p₁.1 * p₁.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
        have hp2_pos : 1 ≤ p₁.2 := by
          rcases Nat.eq_zero_or_pos p₁.2 with h0 | hp; · rw [h0, mul_zero] at hmul; omega
          · exact hp
        rw [hconv_δ₁_right δ₁ p₁.2 hp2_pos]
      rw [hrew, hconv_δ₁_right δ₂ d hd]
    · refine ⟨δ₁, δ₂, δ₁, hδ₁_ok Q₁ hQ₁, hδ₂_ok Q₂ h2₂, hδ₁_ok Q₃ hQ₃, fun d hd => ?_⟩
      have hrew : (∑ p₁ ∈ d.divisorsAntidiagonal,
          δ₁ p₁.1 * ∑ p₂ ∈ p₁.2.divisorsAntidiagonal, δ₂ p₂.1 * δ₁ p₂.2) =
          ∑ p₁ ∈ d.divisorsAntidiagonal, δ₁ p₁.1 * δ₂ p₁.2 := by
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        have hmul : p₁.1 * p₁.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
        have hp2_pos : 1 ≤ p₁.2 := by
          rcases Nat.eq_zero_or_pos p₁.2 with h0 | hp; · rw [h0, mul_zero] at hmul; omega
          · exact hp
        rw [hconv_δ₁_right δ₂ p₁.2 hp2_pos]
      rw [hrew, hconv_δ₁_left δ₂ d hd]
    · refine ⟨δ₁, δ₁, δ₂, hδ₁_ok Q₁ hQ₁, hδ₁_ok Q₂ hQ₂, hδ₂_ok Q₃ h2₃, fun d hd => ?_⟩
      have hrew : (∑ p₁ ∈ d.divisorsAntidiagonal,
          δ₁ p₁.1 * ∑ p₂ ∈ p₁.2.divisorsAntidiagonal, δ₁ p₂.1 * δ₂ p₂.2) =
          ∑ p₁ ∈ d.divisorsAntidiagonal, δ₁ p₁.1 * δ₂ p₁.2 := by
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        have hmul : p₁.1 * p₁.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
        have hp2_pos : 1 ≤ p₁.2 := by
          rcases Nat.eq_zero_or_pos p₁.2 with h0 | hp; · rw [h0, mul_zero] at hmul; omega
          · exact hp
        rw [hconv_δ₁_left δ₂ p₁.2 hp2_pos]
      rw [hrew, hconv_δ₁_left δ₂ d hd]

/-- **Nontrivial Odd-Supported Triply Well-Factorable Witness (`brunPairSieveWeight y` at `Q ≥ y^6`)**:
Whenever `1 ≤ y` and `(y : ℝ) ^ 6 ≤ Q`, `brunPairSieveWeight y` satisfies
`IsOddTriplyWellFactorable Q (brunPairSieveWeight y)`. -/
theorem isOddTriplyWellFactorable_brunPairSieveWeight
    {y : ℕ} {Q : ℝ} (hy : 1 ≤ y) (hQ : (y : ℝ) ^ 6 ≤ Q) :
    IsOddTriplyWellFactorable Q (brunPairSieveWeight y) := by
  have hy_r : (1 : ℝ) ≤ (y : ℝ) := Nat.one_le_cast.mpr hy
  have hy2_le_y6 : (y : ℝ) ^ 2 ≤ (y : ℝ) ^ 6 := pow_le_pow_right₀ hy_r (by decide)
  let δ₁ : ℕ → ℝ := fun d => if d = 1 then 1 else 0
  have hδ₁_ok : ∀ X : ℝ, 1 ≤ X → ∀ d : ℕ, |δ₁ d| ≤ 1 ∧ ((d = 0 ∨ X < (d : ℝ)) → δ₁ d = 0) := by
    intro X hX d
    dsimp [δ₁]
    refine ⟨by split_ifs <;> norm_num, fun hd => ?_⟩
    rcases hd with rfl | hgt
    · simp
    · have hne1 : d ≠ 1 := by intro h1; subst h1; norm_num at hgt; linarith
      simp [hne1]
  have hbrun_ok : ∀ X : ℝ, (y : ℝ) ^ 2 ≤ X → ∀ d : ℕ,
      |brunPairSieveWeight y d| ≤ 1 ∧ ((d = 0 ∨ X < (d : ℝ)) → brunPairSieveWeight y d = 0) := by
    intro X hX d
    refine ⟨abs_brunPairSieveWeight_le_one y d, fun hd => ?_⟩
    rcases hd with rfl | hgt
    · exact brunPairSieveWeight_eq_zero_of_invalid hy (Or.inl rfl)
    · refine brunPairSieveWeight_eq_zero_of_invalid hy (Or.inr ?_)
      have hlt_r : ((y ^ 2 : ℕ) : ℝ) < (d : ℝ) := by push_cast; linarith
      exact_mod_cast hlt_r
  have hconv_δ₁_right : ∀ (f : ℕ → ℝ) (m : ℕ), 1 ≤ m →
      (∑ p₂ ∈ m.divisorsAntidiagonal, f p₂.1 * δ₁ p₂.2) = f m := by
    intro f m hm
    rw [Finset.sum_eq_single (m, 1)]
    · dsimp [δ₁]; simp
    · rintro ⟨a, b⟩ hab hne
      have hmul : a * b = m := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have hb_ne1 : b ≠ 1 := by
        intro hb1; subst hb1; rw [mul_one] at hmul; subst hmul; exact hne rfl
      simp [δ₁, hb_ne1]
    · intro hnot
      exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one m, by omega⟩) hnot
  have hconv_δ₁_left : ∀ (f : ℕ → ℝ) (m : ℕ), 1 ≤ m →
      (∑ p₂ ∈ m.divisorsAntidiagonal, δ₁ p₂.1 * f p₂.2) = f m := by
    intro f m hm
    rw [Finset.sum_eq_single (1, m)]
    · dsimp [δ₁]; simp
    · rintro ⟨a, b⟩ hab hne
      have hmul : a * b = m := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have ha_ne1 : a ≠ 1 := by
        intro ha1; subst ha1; rw [one_mul] at hmul; subst hmul; exact hne rfl
      simp [δ₁, ha_ne1]
    · intro hnot
      exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul m, by omega⟩) hnot
  refine ⟨⟨?_, ?_⟩, fun _ hd => brunPairSieveWeight_eq_zero_of_even y hd⟩
  · intro d hd
    rcases hd with rfl | hgt
    · exact brunPairSieveWeight_eq_zero_of_invalid hy (Or.inl rfl)
    · refine brunPairSieveWeight_eq_zero_of_invalid hy (Or.inr ?_)
      have hlt_r : ((y ^ 2 : ℕ) : ℝ) < (d : ℝ) := by push_cast; linarith
      exact_mod_cast hlt_r
  · intro Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ hQ_mul
    have h_or : (y : ℝ) ^ 2 ≤ Q₁ ∨ (y : ℝ) ^ 2 ≤ Q₂ ∨ (y : ℝ) ^ 2 ≤ Q₃ := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨h1, h2, h3⟩
      have h12 : Q₁ * Q₂ < (y : ℝ) ^ 2 * (y : ℝ) ^ 2 :=
        mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      have h123 : (Q₁ * Q₂) * Q₃ < ((y : ℝ) ^ 2 * (y : ℝ) ^ 2) * (y : ℝ) ^ 2 :=
        mul_lt_mul'' h12 h3 (by positivity) (by positivity)
      have hy6_eq : ((y : ℝ) ^ 2 * (y : ℝ) ^ 2) * (y : ℝ) ^ 2 = (y : ℝ) ^ 6 := by ring
      linarith
    rcases h_or with hle₁ | hle₂ | hle₃
    · refine ⟨brunPairSieveWeight y, δ₁, δ₁, hbrun_ok Q₁ hle₁, hδ₁_ok Q₂ hQ₂, hδ₁_ok Q₃ hQ₃,
        fun d hd => ?_⟩
      have hrew : (∑ p₁ ∈ d.divisorsAntidiagonal,
          brunPairSieveWeight y p₁.1 * ∑ p₂ ∈ p₁.2.divisorsAntidiagonal, δ₁ p₂.1 * δ₁ p₂.2) =
          ∑ p₁ ∈ d.divisorsAntidiagonal, brunPairSieveWeight y p₁.1 * δ₁ p₁.2 := by
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        have hmul : p₁.1 * p₁.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
        have hp2_pos : 1 ≤ p₁.2 := by
          rcases Nat.eq_zero_or_pos p₁.2 with h0 | hp; · rw [h0, mul_zero] at hmul; omega
          · exact hp
        rw [hconv_δ₁_right δ₁ p₁.2 hp2_pos]
      rw [hrew, hconv_δ₁_right (brunPairSieveWeight y) d hd]
    · refine ⟨δ₁, brunPairSieveWeight y, δ₁, hδ₁_ok Q₁ hQ₁, hbrun_ok Q₂ hle₂, hδ₁_ok Q₃ hQ₃,
        fun d hd => ?_⟩
      have hrew : (∑ p₁ ∈ d.divisorsAntidiagonal,
          δ₁ p₁.1 * ∑ p₂ ∈ p₁.2.divisorsAntidiagonal, brunPairSieveWeight y p₂.1 * δ₁ p₂.2) =
          ∑ p₁ ∈ d.divisorsAntidiagonal, δ₁ p₁.1 * brunPairSieveWeight y p₁.2 := by
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        have hmul : p₁.1 * p₁.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
        have hp2_pos : 1 ≤ p₁.2 := by
          rcases Nat.eq_zero_or_pos p₁.2 with h0 | hp; · rw [h0, mul_zero] at hmul; omega
          · exact hp
        rw [hconv_δ₁_right (brunPairSieveWeight y) p₁.2 hp2_pos]
      rw [hrew, hconv_δ₁_left (brunPairSieveWeight y) d hd]
    · refine ⟨δ₁, δ₁, brunPairSieveWeight y, hδ₁_ok Q₁ hQ₁, hδ₁_ok Q₂ hQ₂, hbrun_ok Q₃ hle₃,
        fun d hd => ?_⟩
      have hrew : (∑ p₁ ∈ d.divisorsAntidiagonal,
          δ₁ p₁.1 * ∑ p₂ ∈ p₁.2.divisorsAntidiagonal, δ₁ p₂.1 * brunPairSieveWeight y p₂.2) =
          ∑ p₁ ∈ d.divisorsAntidiagonal, δ₁ p₁.1 * brunPairSieveWeight y p₁.2 := by
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        have hmul : p₁.1 * p₁.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
        have hp2_pos : 1 ≤ p₁.2 := by
          rcases Nat.eq_zero_or_pos p₁.2 with h0 | hp; · rw [h0, mul_zero] at hmul; omega
          · exact hp
        rw [hconv_δ₁_left (brunPairSieveWeight y) p₁.2 hp2_pos]
      rw [hrew, hconv_δ₁_left (brunPairSieveWeight y) d hd]

/-! ### Part 2: Exact Maynard II (`arXiv:2006.07088`, Proposition 8.2) & BFI (`1986`, Theorem 1) Exponent Polytope -/

/-- **Maynard II (`arXiv:2006.07088`, Proposition 8.2 `\label{prpstn:MainProp}`) Type-II Convolution
Exponent Polytope**:
Encodes the four logarithmic exponent conditions `Q₁ < N_short / x^ε`,
`N_short^2 Q₂ Q₃^2 < x^{1 - 8ε}`, `N_short^2 Q₁ Q₂^4 Q₃^3 < x^{2 - 15ε}`, and
`N_short Q₁ Q₂^5 Q₃^2 < x^{2 - 15ε}` for a Siegel–Walfisz short variable `n ≍ x^ν` convolved with
an arbitrary `1`-bounded sequence `m ≍ x^{1 - ν}` against factored moduli `Q_i = x^{q_i}`
(`q_i ≥ 0`). Setting `q₃ = 0` (`Q₃ = 1`) recovers the double-well-factorable regime of
Bombieri–Friedlander–Iwaniec (1986, *Acta Math.* 156, Theorem 1). -/
def MaynardIIConvolutionExponents (ε ν q₁ q₂ q₃ : ℝ) : Prop :=
  0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 ≤ q₃ ∧
  q₁ < ν - ε ∧
  2 * ν + q₂ + 2 * q₃ < 1 - 8 * ε ∧
  2 * ν + q₁ + 4 * q₂ + 3 * q₃ < 2 - 15 * ε ∧
  ν + q₁ + 5 * q₂ + 2 * q₃ < 2 - 15 * ε

/-- **Exact Obstruction at the Old `(q₁ * q₂) × q₃` Upper Endpoint `ν = 46 / 100`**:
Under double well-factorability (`q₃ = 0`, `Q₃ = 1`) at switching level `θ_switch ≥ 54 / 100`,
when the Siegel–Walfisz prime factor reaches `q₃ ≍ N^{46/100}` (`ν = 46 / 100`, which also
violates Maynard II Proposition 5.1's `ν ≤ 2 / 5` ceiling), **no** nonnegative split
`q₁ + q₂ = θ_switch` satisfies `MaynardIIConvolutionExponents ε (46 / 100) q₁ q₂ 0` for any `ε > 0`. -/
theorem maynardII_doubleFactorable_obstruction_at_old_q3
    {ε θ_switch q₁ q₂ : ℝ} (hε : 0 < ε) (hθ : 54 / 100 ≤ θ_switch)
    (hsum : q₁ + q₂ = θ_switch) :
    ¬ MaynardIIConvolutionExponents ε (46 / 100) q₁ q₂ 0 := by
  rintro ⟨_, _, _, h1, h2, _, _⟩
  linarith

/-- **Uniform Satisfaction Across the Entire Short-Prime Band `ν ∈ [27/100, 34/100]` Under Pure
Double Well-Factorability (`q₃ = 0`, BFI 1986 Theorem 1 / Maynard II Proposition 8.2 at `Q₃ = 1`)**:
Once triprimes are decoupled as `q₁ × (q₂ * q₃)` so the Siegel–Walfisz prime factor `q₁` lies in
`ν ∈ [27/100, 1/3 + o(1)] ⊂ [27/100, 34/100]`, the pure **double** well-factorable split
`(q₁, q₂, q₃) = (ν - 2 * ε, θ_switch - ν + 2 * ε, 0)` satisfies `q₁ + q₂ + q₃ = θ_switch` and
**all four** `MaynardIIConvolutionExponents` inequalities simultaneously for every
`θ_switch ∈ [54 / 100, 555 / 1000]` and `0 < ε ≤ 1 / 1000` (applicable directly to odd-supported
Iwaniec linear upper-bound sieve weights without requiring triple well-factorability). -/
theorem maynardII_doubleFactorable_holds_on_shortPrime_band
    {ε ν θ_switch : ℝ} (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (hν_lo : 27 / 100 ≤ ν) (hν_hi : ν ≤ 34 / 100)
    (hθ_lo : 54 / 100 ≤ θ_switch) (hθ_hi : θ_switch ≤ 555 / 1000) :
    (ν - 2 * ε) + (θ_switch - ν + 2 * ε) + 0 = θ_switch ∧
      MaynardIIConvolutionExponents ε ν (ν - 2 * ε) (θ_switch - ν + 2 * ε) 0 := by
  refine ⟨by ring, ?_⟩
  unfold MaynardIIConvolutionExponents
  refine ⟨by linarith, by linarith, le_rfl, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Part 3: Short-Prime `q₁ × (q₂ * q₃)` Decoupling Eliminating All `> N^{2/5}` Boxes -/

/-- **Unconditional Cube Ceiling on the Smallest Prime Factor `q₁` of Every Ordered Triprime**:
For every `(q₁, q₂, q₃) ∈ orderedTriprimeTriples z D N`, `z ≤ q₁` and `q₁ ^ 3 ≤ N + 2`. -/
theorem cube_le_of_mem_orderedTriprimeTriples
    {z D N : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ orderedTriprimeTriples z D N) :
    z ≤ t.1 ∧ t.1 ^ 3 ≤ N + 2 := by
  unfold orderedTriprimeTriples at ht
  rcases Finset.mem_biUnion.mp ht with ⟨⟨q₁, q₂⟩, hpq_base, hq₃_img⟩
  rcases Finset.mem_image.mp hq₃_img with ⟨q₃, hq₃_f, rfl⟩
  rcases Finset.mem_filter.mp hq₃_f with ⟨hq₃_Icc, _, _⟩
  rcases Finset.mem_Icc.mp hq₃_Icc with ⟨hq₂₃, hq₃_div⟩
  simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc] at hpq_base
  rcases hpq_base with ⟨⟨⟨hzq₁, _⟩, _⟩, hq₁_pr, hq₂_pr, hq₁₂, _⟩
  have hprod_le : q₁ * q₂ * q₃ ≤ N + 2 := by
    have hm := (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos)).mp hq₃_div
    rwa [mul_comm] at hm
  refine ⟨hzq₁, ?_⟩
  calc q₁ ^ 3 = q₁ * q₁ * q₁ := by ring
    _ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul (Nat.mul_le_mul_left q₁ hq₁₂) (hq₁₂.trans hq₂₃)
    _ ≤ N + 2 := hprod_le

open Classical in
/-- **Short-Prime Decoupled 2D Boxes `triprimeShortPrimeBoxes D N`**:
Pairs a short-prime interval `(max (z - 1) (triQ₁ N b), triQ₂ N b]` for `q₁` with an
upper-semiprime interval `(triL₁ N b, triL₂ N b]` for `m₂₃ = q₂ * q₃` inside `(D + 2, N + 2]`,
with the exact cube ceiling `(triQ₂ N b) ^ 3 ≤ N + 2` enforced on every box `b`. -/
noncomputable def triprimeShortPrimeBoxes (D N : ℕ) : Finset ℕ :=
  (triprimeDecoupledBoxes D N).filter fun b => (triQ₂ N b) ^ 3 ≤ N + 2

/-- Polynomial-in-`log N` box count `(triprimeShortPrimeBoxes D N).card ≤ O((log N)^{38})`. -/
theorem triprimeShortPrimeBoxes_card_le (D N : ℕ) :
    (triprimeShortPrimeBoxes D N).card ≤
      (Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2 :=
  (Finset.card_filter_le _ _).trans (triprimeDecoupledBoxes_card_le D N)

/-- Every `b ∈ triprimeShortPrimeBoxes D N` satisfies `(triQ₂ N b) ^ 3 ≤ N + 2`. -/
theorem triprimeShortPrimeBoxes_triQ₂_cube_le
    {D N b : ℕ} (hb : b ∈ triprimeShortPrimeBoxes D N) :
    (triQ₂ N b) ^ 3 ≤ N + 2 :=
  (Finset.mem_filter.mp hb).2

/-- **Unconditional Maynard II Proposition 5.1 Short-Variable Ceiling `triQ₂ N b < N^{2/5}`**:
For every `N ≥ 8` and **every** `b ∈ triprimeShortPrimeBoxes D N`, the short-prime upper endpoint
satisfies `((triQ₂ N b : ℝ)) < (N : ℝ) ^ (2 / 5 : ℝ)` — leaving **zero** boxes above `N^{0.4}`. -/
theorem triprimeShortPrimeBoxes_triQ₂_lt_rpow_two_fifths
    {D N b : ℕ} (hN8 : 8 ≤ N) (hb : b ∈ triprimeShortPrimeBoxes D N) :
    ((triQ₂ N b : ℝ)) < (N : ℝ) ^ (2 / 5 : ℝ) := by
  have hcube_nat : (triQ₂ N b) ^ 3 ≤ N + 2 := triprimeShortPrimeBoxes_triQ₂_cube_le hb
  have hcube : ((triQ₂ N b : ℝ)) ^ 3 ≤ (N : ℝ) + 2 := by exact_mod_cast hcube_nat
  have hN8_r : (8 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN8
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hpow15_le : ((triQ₂ N b : ℝ)) ^ 15 ≤ ((N : ℝ) + 2) ^ 5 := by
    calc ((triQ₂ N b : ℝ)) ^ 15 = (((triQ₂ N b : ℝ)) ^ 3) ^ 5 := by ring
      _ ≤ ((N : ℝ) + 2) ^ 5 := pow_le_pow_left₀ (by positivity) hcube 5
  have hN2_5_lt_N6 : ((N : ℝ) + 2) ^ 5 < (N : ℝ) ^ 6 := by
    have hx4 : 10 * (N : ℝ) ^ 4 ≤ 2 * (N : ℝ) ^ 5 := by
      have : (N : ℝ) ^ 5 = (N : ℝ) * (N : ℝ) ^ 4 := by ring
      have h4_nn : 0 ≤ (N : ℝ) ^ 4 := by positivity
      nlinarith
    have hx3 : 40 * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 5 := by
      have : (N : ℝ) ^ 5 = (N : ℝ) ^ 2 * (N : ℝ) ^ 3 := by ring
      have h2_ge : (64 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have h3_nn : 0 ≤ (N : ℝ) ^ 3 := by positivity
      nlinarith
    have hx2 : 80 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := by
      have : (N : ℝ) ^ 5 = (N : ℝ) ^ 3 * (N : ℝ) ^ 2 := by ring
      have h3_ge : (512 : ℝ) ≤ (N : ℝ) ^ 3 := by
        have h2_ge : (64 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        nlinarith
      have h2_nn : 0 ≤ (N : ℝ) ^ 2 := by positivity
      nlinarith
    have hx1 : 80 * (N : ℝ) + 32 < 2 * (N : ℝ) ^ 5 := by
      have h2_ge : (64 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have h4_ge : (4096 : ℝ) ≤ (N : ℝ) ^ 4 := by nlinarith
      have : (N : ℝ) ^ 5 = (N : ℝ) * (N : ℝ) ^ 4 := by ring
      nlinarith
    have hexp : ((N : ℝ) + 2) ^ 5 =
        (N : ℝ) ^ 5 + 10 * (N : ℝ) ^ 4 + 40 * (N : ℝ) ^ 3 +
          80 * (N : ℝ) ^ 2 + 80 * (N : ℝ) + 32 := by ring
    have h6_ge : 8 * (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 6 := by
      have : (N : ℝ) ^ 6 = (N : ℝ) * (N : ℝ) ^ 5 := by ring
      have h5_nn : 0 ≤ (N : ℝ) ^ 5 := by positivity
      nlinarith
    linarith
  have hrpow15 : ((N : ℝ) ^ (2 / 5 : ℝ)) ^ (15 : ℕ) = (N : ℝ) ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (2 / 5 : ℝ)) 15, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hlt15 : ((triQ₂ N b : ℝ)) ^ 15 < ((N : ℝ) ^ (2 / 5 : ℝ)) ^ 15 := by
    linarith only [hpow15_le, hN2_5_lt_N6, hrpow15]
  by_contra hnot
  push Not at hnot
  have hge15 : ((N : ℝ) ^ (2 / 5 : ℝ)) ^ 15 ≤ ((triQ₂ N b : ℝ)) ^ 15 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hnot 15
  linarith

/-- **Unconditional Maynard II Proposition 9.1 Linear-Sieve Ceiling `triQ₂ N b ≤ N^{1/3 + δ/2}`**:
For every `δ > 0`, eventually for **every** `b ∈ triprimeShortPrimeBoxes (D N) N`,
`((triQ₂ N b : ℝ)) ≤ (N : ℝ) ^ (1 / 3 + δ / 2)` (matching the exact `N_short ≤ x^{1/3 + δ/2}`
domain of Maynard II `arXiv:2006.07088`, Section 9, Proposition 9.1 for linear-sieve weights up to
`x^{7/12 - 50δ}`). -/
theorem eventually_triprimeShortPrimeBoxes_triQ₂_le_rpow_third_add
    {δ : ℝ} (hδ : 0 < δ) (D : ℕ → ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ triprimeShortPrimeBoxes (D N) N,
        ((triQ₂ N b : ℝ)) ≤ (N : ℝ) ^ ((1 : ℝ) / 3 + δ / 2) := by
  have hr : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ((3 / 2 : ℝ) * δ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (3 / 2 : ℝ) * δ)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 2, hr.eventually_ge_atTop 2] with N hN2 hr_ge2 b hb
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcube : ((triQ₂ N b : ℝ)) ^ 3 ≤ (N : ℝ) + 2 := by
    exact_mod_cast (triprimeShortPrimeBoxes_triQ₂_cube_le hb)
  have hN2_le : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2; linarith
  have hrpow3 : ((N : ℝ) ^ ((1 : ℝ) / 3 + δ / 2)) ^ (3 : ℕ) =
      (N : ℝ) * (N : ℝ) ^ ((3 / 2 : ℝ) * δ) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3 + δ / 2)) 3,
      ← Real.rpow_mul hN_pos.le]
    have hexp_eq : ((1 : ℝ) / 3 + δ / 2) * (3 : ℕ) = 1 + (3 / 2 : ℝ) * δ := by
      push_cast; ring
    rw [hexp_eq, Real.rpow_add hN_pos, Real.rpow_one]
  have hle3 : ((triQ₂ N b : ℝ)) ^ 3 ≤ ((N : ℝ) ^ ((1 : ℝ) / 3 + δ / 2)) ^ 3 := by
    calc ((triQ₂ N b : ℝ)) ^ 3 ≤ (N : ℝ) + 2 := hcube
      _ ≤ 2 * (N : ℝ) := hN2_le
      _ ≤ (N : ℝ) ^ ((3 / 2 : ℝ) * δ) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hr_ge2 hN_pos.le
      _ = ((N : ℝ) ^ ((1 : ℝ) / 3 + δ / 2)) ^ 3 := by rw [hrpow3, mul_comm]
  by_contra hnot
  push Not at hnot
  have hgt3 : ((N : ℝ) ^ ((1 : ℝ) / 3 + δ / 2)) ^ 3 < ((triQ₂ N b : ℝ)) ^ 3 :=
    pow_lt_pow_left₀ hnot (Real.rpow_nonneg hN_pos.le _) (by decide)
  linarith

/-- Contiguous lower endpoint `max (z - 1) (triQ₁ N b)` of the short-prime interval on box `b`,
so every integer `q₁ ∈ Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)` with `q₁ ≥ 1` satisfies both
`z ≤ q₁` and `q₁ ∈ Ioc (triQ₁ N b) (triQ₂ N b)`. -/
def triprimeShortPrimeLo (z N b : ℕ) : ℕ :=
  max (z - 1) (triQ₁ N b)

/-- Upper-semiprime indicator `β_b(m₂₃) ∈ {0, 1}` on short-prime box `b`: counts ordered prime
pairs `(q₂, q₃)` (`2 ≤ q₂, q₃ ≤ N + 2`) with **`triQ₂ N b ≤ q₂ ≤ q₃`** and `q₂ * q₃ = m₂₃`
(completely independent of `q₁`). -/
def triprimeUpperSemiprimeCoeff (N b m₂₃ : ℕ) : ℝ :=
  let P := (Finset.Icc 2 (N + 2)).filter Nat.Prime
  ((((P ×ˢ P).filter
    (fun pq => triQ₂ N b ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = m₂₃)).card : ℕ) : ℝ)

/-- Every `triprimeUpperSemiprimeCoeff N b m₂₃` lies in `[0, 1]` by `ordered_semiprime_unique`. -/
theorem triprimeUpperSemiprimeCoeff_bounds (N b m₂₃ : ℕ) :
    0 ≤ triprimeUpperSemiprimeCoeff N b m₂₃ ∧ triprimeUpperSemiprimeCoeff N b m₂₃ ≤ 1 := by
  unfold triprimeUpperSemiprimeCoeff
  dsimp only
  refine ⟨Nat.cast_nonneg _, ?_⟩
  suffices hcard :
      ((((Finset.Icc 2 (N + 2)).filter Nat.Prime ×ˢ
          (Finset.Icc 2 (N + 2)).filter Nat.Prime).filter
        (fun pq => triQ₂ N b ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = m₂₃)).card) ≤ 1 by
    exact_mod_cast hcard
  rw [Finset.card_le_one]
  rintro ⟨q₂, q₃⟩ hq ⟨p₂, p₃⟩ hp
  rcases Finset.mem_filter.mp hq with ⟨hq_prod, _, hq_le, hq_mul⟩
  rcases Finset.mem_product.mp hq_prod with ⟨hq₂, hq₃⟩
  rcases Finset.mem_filter.mp hp with ⟨hp_prod, _, hp_le, hp_mul⟩
  rcases Finset.mem_product.mp hp_prod with ⟨hp₂, hp₃⟩
  rcases ordered_semiprime_unique
    (Finset.mem_filter.mp hq₂).2 (Finset.mem_filter.mp hq₃).2 hq_le
    (Finset.mem_filter.mp hp₂).2 (Finset.mem_filter.mp hp₃).2 hp_le
    (hq_mul.trans hp_mul.symm) with ⟨rfl, rfl⟩
  rfl

/-- Triprime triples covered by short-prime decoupled box `b` (`z ≤ q₁ ≤ triQ₂ N b ≤ q₂ ≤ q₃`). -/
def triprimeShortPrimeBoxTriples (z N b : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let P := (Finset.Icc 2 (N + 2)).filter Nat.Prime
  let Q₁_b := (Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter Nat.Prime
  let M₂₃_b := (P ×ˢ P).filter
    (fun pq => pq.1 * pq.2 ∈ Finset.Ioc (triL₁ N b) (triL₂ N b) ∧
      triQ₂ N b ≤ pq.1 ∧ pq.1 ≤ pq.2)
  (Q₁_b ×ˢ M₂₃_b).image (fun p => (p.1, p.2.1, p.2.2))

open Classical in
/-- Uncovered boundary triples in `orderedTriprimeTriples z D N` outside all `triprimeShortPrimeBoxes`. -/
noncomputable def triprimeShortPrimeUncovered (z D N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  orderedTriprimeTriples z D N \
    (triprimeShortPrimeBoxes D N).biUnion (triprimeShortPrimeBoxTriples z N)

/-- **Exact Uncoupled Short-Prime Type-II Bilinear Identity on Every Box `b`**:
On each `b`, the coupled divisibility count `d ∣ q₁ * q₂ * q₃ - 2` over
`triprimeShortPrimeBoxTriples z N b` equals the pure uncoupled rectangle sum of the prime
progression count `q₁ ∈ Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)` against the `1`-bounded
semiprime weight `triprimeUpperSemiprimeCoeff N b m₂₃` on `m₂₃ ∈ Ioc (triL₁ N b) (triL₂ N b)`. -/
theorem triprimeShortPrimeBoxTriples_dvd_card_eq_decoupledBilinear
    (z N b d : ℕ) :
    (((triprimeShortPrimeBoxTriples z N b).filter
      (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) =
      ∑ m₂₃ ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
        triprimeUpperSemiprimeCoeff N b m₂₃ *
          ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
            (fun q₁ => Nat.Prime q₁ ∧ d ∣ (q₁ * m₂₃ - 2))).card : ℕ) : ℝ) := by
  let P := (Finset.Icc 2 (N + 2)).filter Nat.Prime
  let Q₁_b := (Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter Nat.Prime
  let M₂₃_b := (P ×ˢ P).filter
    (fun pq => pq.1 * pq.2 ∈ Finset.Ioc (triL₁ N b) (triL₂ N b) ∧
      triQ₂ N b ≤ pq.1 ∧ pq.1 ≤ pq.2)
  have hinj : Set.InjOn (fun p : ℕ × (ℕ × ℕ) => (p.1, p.2.1, p.2.2))
      ((Q₁_b ×ˢ M₂₃_b : Finset (ℕ × (ℕ × ℕ))) : Set (ℕ × (ℕ × ℕ))) := by
    rintro ⟨a₁, ⟨a₂, a₃⟩⟩ _ ⟨c₁, ⟨c₂, c₃⟩⟩ _ h
    dsimp at h
    rcases Prod.mk.injEq _ _ _ _ ▸ h with ⟨rfl, h23⟩
    rcases Prod.mk.injEq _ _ _ _ ▸ h23 with ⟨rfl, rfl⟩
    rfl
  have hcard_prod :
      ((triprimeShortPrimeBoxTriples z N b).filter
        (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))).card =
        ∑ pq ∈ M₂₃_b,
          ((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
            (fun q₁ => Nat.Prime q₁ ∧ d ∣ (q₁ * (pq.1 * pq.2) - 2))).card := by
    unfold triprimeShortPrimeBoxTriples
    change (((Q₁_b ×ˢ M₂₃_b).image (fun p => (p.1, p.2.1, p.2.2))).filter _).card = _
    rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun pq _ => ?_
    dsimp [Q₁_b]
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun q₁ _ => ?_)
    rw [mul_assoc]
  rw [hcard_prod, Nat.cast_sum]
  symm
  calc
    (∑ m₂₃ ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
      triprimeUpperSemiprimeCoeff N b m₂₃ *
        ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
          (fun q₁ => Nat.Prime q₁ ∧ d ∣ (q₁ * m₂₃ - 2))).card : ℕ) : ℝ))
        = ∑ m₂₃ ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
            ∑ pq ∈ M₂₃_b.filter (fun pq => pq.1 * pq.2 = m₂₃),
              ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
                (fun q₁ => Nat.Prime q₁ ∧ d ∣ (q₁ * (pq.1 * pq.2) - 2))).card : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun m₂₃ hm₂₃ => ?_
          have hfilt_eq :
              M₂₃_b.filter (fun pq => pq.1 * pq.2 = m₂₃) =
                (P ×ˢ P).filter
                  (fun pq => triQ₂ N b ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = m₂₃) := by
            ext pq
            simp only [M₂₃_b, Finset.mem_filter]
            constructor
            · rintro ⟨⟨hp_mem, _, hQle, h12⟩, hmul⟩; exact ⟨hp_mem, hQle, h12, hmul⟩
            · rintro ⟨hp_mem, hQle, h12, hmul⟩; exact ⟨⟨hp_mem, hmul ▸ hm₂₃, hQle, h12⟩, hmul⟩
          have hcongr_sum :
              (∑ pq ∈ M₂₃_b.filter (fun pq => pq.1 * pq.2 = m₂₃),
                ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
                  (fun q₁ => Nat.Prime q₁ ∧ d ∣ (q₁ * (pq.1 * pq.2) - 2))).card : ℕ) : ℝ)) =
              ∑ _pq ∈ M₂₃_b.filter (fun pq => pq.1 * pq.2 = m₂₃),
                ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
                  (fun q₁ => Nat.Prime q₁ ∧ d ∣ (q₁ * m₂₃ - 2))).card : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun pq hpq => ?_
            rw [(Finset.mem_filter.mp hpq).2]
          rw [hcongr_sum, Finset.sum_const, nsmul_eq_mul, hfilt_eq]
          rfl
    _ = ∑ pq ∈ M₂₃_b,
          ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
            (fun q₁ => Nat.Prime q₁ ∧ d ∣ (q₁ * (pq.1 * pq.2) - 2))).card : ℕ) : ℝ) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun pq hpq => ?_
          have hmem_L : pq.1 * pq.2 ∈ Finset.Ioc (triL₁ N b) (triL₂ N b) :=
            (Finset.mem_filter.mp hpq).2.1
          rw [Finset.sum_eq_single (pq.1 * pq.2)]
          · simp
          · intro m₂₃ _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd hmem_L hnot

/-- Expected `1 / φ(d)` arithmetic-progression main term on short-prime box `b` at modulus `d`. -/
noncomputable def triprimeShortPrimeMainTerm (z N b d : ℕ) : ℝ :=
  (1 / (Nat.totient d : ℝ)) *
    (∑ m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m d),
      triprimeUpperSemiprimeCoeff N b m₂₃) *
    ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
      (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ d)).card : ℕ) : ℝ)

/-- Exact uncoupled short-prime Type-II bilinear progression discrepancy on box `b`. -/
noncomputable def triprimeShortPrimeDiscrepancy (z N b d : ℕ) : ℝ :=
  (∑ m₂₃ ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
    triprimeUpperSemiprimeCoeff N b m₂₃ *
      ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
        (fun q₁ => Nat.Prime q₁ ∧ d ∣ (q₁ * m₂₃ - 2))).card : ℕ) : ℝ)) -
    triprimeShortPrimeMainTerm z N b d

/-- **Modulus-2 (`d = 2`) Discrepancy Obstruction on Short-Prime Boxes**:
Whenever `3 ≤ z`, every covered `q₁, q₂, q₃` is an odd prime (`≥ 3`), so `q₁ * m₂₃ - 2` is odd while
`φ(2) = 1`, yielding `triprimeShortPrimeDiscrepancy z N b 2 = -((triprimeShortPrimeBoxTriples z N b).card : ℝ)`. -/
theorem triprimeShortPrimeDiscrepancy_at_two
    {z N b : ℕ} (hz : 3 ≤ z) :
    triprimeShortPrimeDiscrepancy z N b 2 =
      -((triprimeShortPrimeBoxTriples z N b).card : ℝ) := by
  have hlo_ge2 : 2 ≤ triprimeShortPrimeLo z N b := by
    unfold triprimeShortPrimeLo
    exact le_trans (by omega : 2 ≤ z - 1) (le_max_left _ _)
  by_cases hQ₂_lt3 : triQ₂ N b < 3
  · have hIoc_emp : Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b) = ∅ :=
      Finset.Ioc_eq_empty (by omega)
    have hcard0 : (triprimeShortPrimeBoxTriples z N b).card = 0 := by
      unfold triprimeShortPrimeBoxTriples
      simp [hIoc_emp]
    unfold triprimeShortPrimeDiscrepancy triprimeShortPrimeMainTerm
    simp [hIoc_emp, hcard0]
  · have hQ₂_ge3 : 3 ≤ triQ₂ N b := by omega
    have hcard_eq :
        ((triprimeShortPrimeBoxTriples z N b).card : ℝ) =
          ∑ m₂₃ ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
            triprimeUpperSemiprimeCoeff N b m₂₃ *
              ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
                Nat.Prime).card : ℕ) : ℝ) := by
      have h1 := triprimeShortPrimeBoxTriples_dvd_card_eq_decoupledBilinear z N b 1
      simp only [one_dvd, and_true, Finset.filter_true] at h1
      exact h1
    have hmain_two :
        triprimeShortPrimeMainTerm z N b 2 =
          ((triprimeShortPrimeBoxTriples z N b).card : ℝ) := by
      unfold triprimeShortPrimeMainTerm
      have hphi2 : (Nat.totient 2 : ℝ) = 1 := by
        have : Nat.totient 2 = 1 := by decide
        exact_mod_cast this
      rw [hphi2, div_one, one_mul]
      have hq_filt :
          (Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
            (fun q₁ => Nat.Prime q₁ ∧ Nat.Coprime q₁ 2) =
          (Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter Nat.Prime := by
        refine Finset.filter_congr fun q₁ hq₁ => ?_
        have hq₁_gt2 : 2 < q₁ := lt_of_le_of_lt hlo_ge2 (Finset.mem_Ioc.mp hq₁).1
        refine ⟨fun h => h.1, fun hp => ⟨hp, ?_⟩⟩
        exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2 => by
          rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega)).symm
      rw [hq_filt]
      have hm_sum :
          (∑ m₂₃ ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun m => Nat.Coprime m 2),
            triprimeUpperSemiprimeCoeff N b m₂₃) =
          ∑ m₂₃ ∈ Finset.Ioc (triL₁ N b) (triL₂ N b), triprimeUpperSemiprimeCoeff N b m₂₃ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m₂₃ _ => ?_
        split_ifs with hcop
        · rfl
        · symm
          unfold triprimeUpperSemiprimeCoeff
          dsimp only
          let P := (Finset.Icc 2 (N + 2)).filter Nat.Prime
          suffices hemp :
              (P ×ˢ P).filter
                (fun pq => triQ₂ N b ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = m₂₃) = ∅ by
            change (((((P ×ˢ P).filter _).card : ℕ) : ℝ)) = 0
            rw [hemp]; simp
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro ⟨q₂, q₃⟩ hmem
          rcases Finset.mem_filter.mp hmem with ⟨hprod, hQ₂_le, hq₂₃, hmul⟩
          rcases Finset.mem_product.mp hprod with ⟨hq₂_P, hq₃_P⟩
          have hq₂_pr : Nat.Prime q₂ := (Finset.mem_filter.mp hq₂_P).2
          have hq₃_pr : Nat.Prime q₃ := (Finset.mem_filter.mp hq₃_P).2
          have hq₂_cop : Nat.Coprime q₂ 2 :=
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2 => by
              rcases hq₂_pr.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega)).symm
          have hq₃_cop : Nat.Coprime q₃ 2 :=
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2 => by
              rcases hq₃_pr.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega)).symm
          rw [← hmul] at hcop
          exact hcop (hq₂_cop.mul_left hq₃_cop)
      rw [hm_sum, hcard_eq, ← Finset.sum_mul]
    unfold triprimeShortPrimeDiscrepancy
    rw [hmain_two]
    have hzero :
        (∑ m₂₃ ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
          triprimeUpperSemiprimeCoeff N b m₂₃ *
            ((((Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
              (fun q₁ => Nat.Prime q₁ ∧ 2 ∣ (q₁ * m₂₃ - 2))).card : ℕ) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun m₂₃ _ => ?_
      by_cases hcoeff : triprimeUpperSemiprimeCoeff N b m₂₃ = 0
      · rw [hcoeff, zero_mul]
      · have hm_odd : Odd m₂₃ := by
          unfold triprimeUpperSemiprimeCoeff at hcoeff
          dsimp only at hcoeff
          let P := (Finset.Icc 2 (N + 2)).filter Nat.Prime
          have hpos : 0 < ((P ×ˢ P).filter
              (fun pq => triQ₂ N b ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = m₂₃)).card := by
            by_contra hc
            have h0 : ((P ×ˢ P).filter
                (fun pq => triQ₂ N b ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1 * pq.2 = m₂₃)).card = 0 := by omega
            exact hcoeff (by exact_mod_cast h0)
          rcases Finset.card_pos.mp hpos with ⟨⟨q₂, q₃⟩, hmem⟩
          rcases Finset.mem_filter.mp hmem with ⟨hprod, hQ₂_le, hq₂₃, hmul⟩
          rcases Finset.mem_product.mp hprod with ⟨hq₂_P, hq₃_P⟩
          have hq₂_odd : Odd q₂ := (Finset.mem_filter.mp hq₂_P).2.odd_of_ne_two (by omega)
          have hq₃_odd : Odd q₃ := (Finset.mem_filter.mp hq₃_P).2.odd_of_ne_two (by omega)
          rw [← hmul]
          exact hq₂_odd.mul hq₃_odd
        have hemp :
            (Finset.Ioc (triprimeShortPrimeLo z N b) (triQ₂ N b)).filter
              (fun q₁ => Nat.Prime q₁ ∧ 2 ∣ (q₁ * m₂₃ - 2)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q₁ hmem
          rcases Finset.mem_filter.mp hmem with ⟨hIoc, hp, h2dvd⟩
          have hq₁_gt2 : 2 < q₁ := lt_of_le_of_lt hlo_ge2 (Finset.mem_Ioc.mp hIoc).1
          have hq₁_odd : Odd q₁ := hp.odd_of_ne_two (by omega)
          have hprod_odd : Odd (q₁ * m₂₃) := hq₁_odd.mul hm_odd
          rcases hprod_odd with ⟨k, hk⟩
          have hge2 : 2 ≤ q₁ * m₂₃ := by
            rcases hm_odd with ⟨a, rfl⟩; nlinarith
          have hsub : q₁ * m₂₃ - 2 = 2 * (k - 1) + 1 := by omega
          rw [hsub] at h2dvd
          omega
        rw [hemp]; simp
    rw [hzero, zero_sub]

/-! ### Unconditional `o(W)` Discharge of `triprimeShortPrimeUncovered` & Switched Linear-Sieve Split -/

private lemma sp_linear_1800_le_26_two_pow :
    ∀ m : ℕ, 14 ≤ m → 1800 * m + 100 ≤ 26 * (2 ^ m - 2) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h2k : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hstep : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

private lemma eventually_sp_fineSubdivExp_le_triQCutoffExp :
    ∀ᶠ N : ℕ in Filter.atTop,
      fineSubdivExp N ≤ triQCutoffExp N ∧ triQCutoffExp N ≤ triLCutoffExp N := by
  have hlog_top : Filter.Tendsto (fun N : ℕ => Nat.log 2 N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 ^ b, fun n hn => Nat.le_log_of_pow_le (by norm_num) hn⟩
  filter_upwards [hlog_top.eventually_ge_atTop 20000] with N hL
  have h2 : triQCutoffExp N ≤ triLCutoffExp N := by
    unfold triQCutoffExp triLCutoffExp; omega
  refine ⟨?_, h2⟩
  unfold fineSubdivExp fineSubdivUnitExp triQCutoffExp
  let L := Nat.log 2 N
  let u := Nat.log 2 (L + 2)
  have hu_ge : 14 ≤ u :=
    Nat.le_log_of_pow_le (by norm_num) (by dsimp [L]; omega : 2 ^ 14 ≤ L + 2)
  have hpow := sp_linear_1800_le_26_two_pow u hu_ge
  have h2u_le : 2 ^ u ≤ L + 2 := Nat.pow_log_le_self 2 (by dsimp [L]; omega : L + 2 ≠ 0)
  dsimp [L, u] at hpow h2u_le
  omega

private def shortPrimeUpperHypSlice (N : ℕ) (pq : ℕ × ℕ) : Finset ℕ :=
  let M := fineSubdivStep N
  Finset.Ioc (((N + 2) * M ^ 2) / ((M + 1) ^ 2 * (pq.1 * pq.2)))
    ((N + 2) / (pq.1 * pq.2))

private def shortPrimeDiagTriples (z N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let M := fineSubdivStep N
  (Finset.Icc z (N + 2)).biUnion fun q₁ =>
    (Finset.Icc q₁ ((q₁ * (M + 1)) / M)).biUnion fun q₂ =>
      (Finset.Icc 1 ((N + 2) / (q₁ * q₁))).image fun q₃ => (q₁, q₂, q₃)

private lemma triprimeShortPrimeUncovered_subset_union
    {z N : ℕ} (hz_ge8 : 8 ≤ z)
    (hr_le_Q : fineSubdivExp N ≤ triQCutoffExp N)
    (hQ_le_L : triQCutoffExp N ≤ triLCutoffExp N)
    (h2Q_lt_z : 2 ^ triQCutoffExp N < z)
    (h2L_lt_zz : 2 ^ triLCutoffExp N < z * z) :
    triprimeShortPrimeUncovered z z N ⊆
      shortPrimeDiagTriples z N ∪
        (orderedTriprimeBasePairs z N).biUnion
          (fun pq => (shortPrimeUpperHypSlice N pq).image (fun q₃ => (pq.1, pq.2, q₃))) := by
  let M := fineSubdivStep N
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  intro t ht
  unfold triprimeShortPrimeUncovered at ht
  rcases Finset.mem_sdiff.mp ht with ⟨ht_ord, ht_not_cov⟩
  unfold orderedTriprimeTriples at ht_ord
  rcases Finset.mem_biUnion.mp ht_ord with ⟨⟨q₁, q₂⟩, hpq_base, hq₃_img⟩
  rcases Finset.mem_image.mp hq₃_img with ⟨q₃, hq₃_f, rfl⟩
  rcases Finset.mem_filter.mp hq₃_f with ⟨hq₃_Icc, hq₃_pr, _⟩
  rcases Finset.mem_Icc.mp hq₃_Icc with ⟨hq₂₃, hq₃_div⟩
  have hpq_f := hpq_base
  simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc] at hpq_f
  rcases hpq_f with ⟨⟨⟨hzq₁, hq₁N⟩, ⟨hzq₂, hq₂N⟩⟩, hq₁_pr, hq₂_pr, hq₁₂, _⟩
  have hprod_le : q₁ * q₂ * q₃ ≤ N + 2 := by
    have hm := (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos)).mp hq₃_div
    rwa [mul_comm] at hm
  have hm₂₃_le : q₂ * q₃ ≤ N + 2 := by
    have : 1 * (q₂ * q₃) ≤ q₁ * (q₂ * q₃) := Nat.mul_le_mul_right _ hq₁_pr.pos
    have hrew : q₁ * (q₂ * q₃) = q₁ * q₂ * q₃ := by ring
    omega
  have hq₃_le : q₃ ≤ N + 2 := by
    have : 1 * q₃ ≤ (q₁ * q₂) * q₃ :=
      Nat.mul_le_mul_right q₃ (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos)
    omega
  have hm₂₃_gt : 2 ^ triLCutoffExp N < q₂ * q₃ :=
    lt_of_lt_of_le h2L_lt_zz (Nat.mul_le_mul hzq₂ (hzq₂.trans hq₂₃))
  have hq₁_gt : 2 ^ triQCutoffExp N < q₁ :=
    lt_of_lt_of_le h2Q_lt_z hzq₁
  rcases mem_dyadSub_of_gt_two_pow (hr_le_Q.trans hQ_le_L) hm₂₃_gt hm₂₃_le with
    ⟨hℓ_l, hi_l, _, hIoc_l⟩
  rcases mem_dyadSub_of_gt_two_pow hr_le_Q hq₁_gt hq₁N with
    ⟨hℓ_q, hi_q, _, hIoc_q⟩
  set ℓ_l := Nat.log 2 (q₂ * q₃ - 1)
  set i_l := ((q₂ * q₃ - 1) - 2 ^ ℓ_l) / 2 ^ (ℓ_l - fineSubdivExp N)
  set ℓ_q := Nat.log 2 (q₁ - 1)
  set i_q := ((q₁ - 1) - 2 ^ ℓ_q) / 2 ^ (ℓ_q - fineSubdivExp N)
  let b := encodeBoxIdx ℓ_l i_l ℓ_q i_q
  have hL₁_eq : triL₁ N b = dyadSubLo (fineSubdivExp N) ℓ_l i_l := by unfold triL₁; simp [b]
  have hL₂_eq : triL₂ N b = dyadSubHi (fineSubdivExp N) ℓ_l i_l := by unfold triL₂; simp [b]
  have hQ₁_eq : triQ₁ N b = dyadSubLo (fineSubdivExp N) ℓ_q i_q := by unfold triQ₁; simp [b]
  have hQ₂_eq : triQ₂ N b = dyadSubHi (fineSubdivExp N) ℓ_q i_q := by unfold triQ₂; simp [b]
  have hr_l : fineSubdivExp N ≤ ℓ_l :=
    (hr_le_Q.trans hQ_le_L).trans (Finset.mem_Icc.mp hℓ_l).1
  have hr_q : fineSubdivExp N ≤ ℓ_q :=
    hr_le_Q.trans (Finset.mem_Icc.mp hℓ_q).1
  have hlow_ok : z + 2 < (triL₁ N b + 1) * (triQ₁ N b + 1) := by
    have h2L₁ : q₂ * q₃ ≤ 2 * triL₁ N b := by
      rw [hL₁_eq]
      have hhi : q₂ * q₃ ≤ dyadSubHi (fineSubdivExp N) ℓ_l i_l := (Finset.mem_Ioc.mp hIoc_l).2
      have h2p : dyadSubHi (fineSubdivExp N) ℓ_l i_l ≤ 2 ^ (ℓ_l + 1) :=
        dyadSubHi_le_two_pow_succ hr_l hi_l
      unfold dyadSubLo
      have : 2 ^ (ℓ_l + 1) = 2 * 2 ^ ℓ_l := by ring
      omega
    have hQ₁_ge1 : 1 ≤ triQ₁ N b := by rw [hQ₁_eq]; exact one_le_dyadSubLo _ _ _
    have hzz1 : 8 * z ≤ z * z := Nat.mul_le_mul_right z hz_ge8
    have hzz2 : z * z ≤ q₂ * q₃ := Nat.mul_le_mul hzq₂ (hzq₂.trans hq₂₃)
    have h4z : 4 * (z + 2) ≤ q₂ * q₃ := by omega
    have h2L₁' : 2 * (z + 2) ≤ triL₁ N b + 1 := by omega
    have hmul1 : (triL₁ N b + 1) * 1 ≤ (triL₁ N b + 1) * (triQ₁ N b + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  rw [Finset.mem_union]
  by_cases hQ₂_le_q₂ : triQ₂ N b ≤ q₂
  · right
    have hnot_hi : ¬ (triL₂ N b * triQ₂ N b ≤ N + 2) := by
      intro hhi_ok
      have hcube_ok : (triQ₂ N b) ^ 3 ≤ N + 2 := by
        have hsq_le : (triQ₂ N b) * (triQ₂ N b) ≤ triL₂ N b := by
          have hm_hi : q₂ * q₃ ≤ triL₂ N b := by
            rw [hL₂_eq]; exact (Finset.mem_Ioc.mp hIoc_l).2
          exact (Nat.mul_le_mul hQ₂_le_q₂ (hQ₂_le_q₂.trans hq₂₃)).trans hm_hi
        calc (triQ₂ N b) ^ 3 = ((triQ₂ N b) * (triQ₂ N b)) * triQ₂ N b := by ring
          _ ≤ triL₂ N b * triQ₂ N b := Nat.mul_le_mul_right _ hsq_le
          _ ≤ N + 2 := hhi_ok
      apply ht_not_cov
      refine Finset.mem_biUnion.mpr ⟨b, ?_, ?_⟩
      · unfold triprimeShortPrimeBoxes triprimeDecoupledBoxes
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hlow_ok, hhi_ok⟩, hcube_ok⟩
        refine Finset.mem_image.mpr ⟨((ℓ_l, i_l), (ℓ_q, i_q)), ?_, rfl⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hℓ_l, Finset.mem_range.mpr hi_l⟩,
            Finset.mem_product.mpr ⟨hℓ_q, Finset.mem_range.mpr hi_q⟩⟩
      · unfold triprimeShortPrimeBoxTriples
        refine Finset.mem_image.mpr ⟨(q₁, (q₂, q₃)), ?_, rfl⟩
        have hq₁_lo : triprimeShortPrimeLo z N b < q₁ := by
          unfold triprimeShortPrimeLo
          have h1 : triQ₁ N b < q₁ := by rw [hQ₁_eq]; exact (Finset.mem_Ioc.mp hIoc_q).1
          exact max_lt (by omega) h1
        have hq₁_hi : q₁ ≤ triQ₂ N b := by rw [hQ₂_eq]; exact (Finset.mem_Ioc.mp hIoc_q).2
        refine Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq₁_lo, hq₁_hi⟩, hq₁_pr⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq₂_pr.two_le, hq₂N⟩, hq₂_pr⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq₃_pr.two_le, hq₃_le⟩, hq₃_pr⟩⟩,
                by rwa [hL₁_eq, hL₂_eq], hQ₂_le_q₂, hq₂₃⟩⟩
    have hgt_N2 : N + 2 < triL₂ N b * triQ₂ N b := by omega
    have hL_rat : triL₂ N b * M ≤ triL₁ N b * (M + 1) := by
      rw [hL₁_eq, hL₂_eq]; exact dyadSubHi_mul_two_pow_le hr_l
    have hQ_rat : triQ₂ N b * M ≤ triQ₁ N b * (M + 1) := by
      rw [hQ₁_eq, hQ₂_eq]; exact dyadSubHi_mul_two_pow_le hr_q
    have hL₁_lt : triL₁ N b < q₂ * q₃ := by rw [hL₁_eq]; exact (Finset.mem_Ioc.mp hIoc_l).1
    have hQ₁_lt : triQ₁ N b < q₁ := by rw [hQ₁_eq]; exact (Finset.mem_Ioc.mp hIoc_q).1
    have hmul_M2 :
        (N + 2) * M ^ 2 < ((M + 1) ^ 2 * (q₁ * q₂)) * q₃ := by
      calc (N + 2) * M ^ 2
          < (triL₂ N b * triQ₂ N b) * M ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hgt_N2 (pow_pos hM_pos 2)
        _ = (triL₂ N b * M) * (triQ₂ N b * M) := by ring
        _ ≤ (triL₁ N b * (M + 1)) * (triQ₁ N b * (M + 1)) := Nat.mul_le_mul hL_rat hQ_rat
        _ = (triL₁ N b * triQ₁ N b) * (M + 1) ^ 2 := by ring
        _ ≤ ((q₂ * q₃) * q₁) * (M + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hL₁_lt.le hQ₁_lt.le)
        _ = ((M + 1) ^ 2 * (q₁ * q₂)) * q₃ := by ring
    refine Finset.mem_biUnion.mpr ⟨(q₁, q₂), hpq_base, Finset.mem_image.mpr ⟨q₃, ?_, rfl⟩⟩
    unfold shortPrimeUpperHypSlice
    exact Finset.mem_Ioc.mpr ⟨Nat.div_lt_of_lt_mul hmul_M2, hq₃_div⟩
  · left
    have hq₂_le_Q₂ : q₂ ≤ triQ₂ N b := by omega
    have hQ₁_lt_q₁ : triQ₁ N b < q₁ := by rw [hQ₁_eq]; exact (Finset.mem_Ioc.mp hIoc_q).1
    have hQ_rat : triQ₂ N b * M ≤ triQ₁ N b * (M + 1) := by
      rw [hQ₁_eq, hQ₂_eq]; exact dyadSubHi_mul_two_pow_le hr_q
    have hmul_le : q₂ * M ≤ q₁ * (M + 1) := by
      calc q₂ * M ≤ triQ₂ N b * M := Nat.mul_le_mul_right M hq₂_le_Q₂
        _ ≤ triQ₁ N b * (M + 1) := hQ_rat
        _ ≤ q₁ * (M + 1) := Nat.mul_le_mul_right (M + 1) hQ₁_lt_q₁.le
    have hq₃_div_q₁ : q₃ ≤ (N + 2) / (q₁ * q₁) :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁_pr.pos hq₁_pr.pos)).mpr
        ((Nat.mul_le_mul_left q₃ (Nat.mul_le_mul_left q₁ hq₁₂)).trans
          (by rw [mul_comm]; exact hprod_le))
    unfold shortPrimeDiagTriples
    refine Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_Icc.mpr ⟨hzq₁, hq₁N⟩, ?_⟩
    refine Finset.mem_biUnion.mpr
      ⟨q₂, Finset.mem_Icc.mpr ⟨hq₁₂, (Nat.le_div_iff_mul_le hM_pos).mpr hmul_le⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨q₃, Finset.mem_Icc.mpr ⟨hq₃_pr.pos, hq₃_div_q₁⟩, rfl⟩

private lemma shortPrimeDiagTriples_card_le
    {z N : ℕ} (hz : 1 ≤ z) (hN16 : 16 ≤ N) (hlog2 : 2 < Real.log (N : ℝ)) :
    ((shortPrimeDiagTriples z N).card : ℝ) ≤
      (4 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) +
        (4 * (N : ℝ) / (fineSubdivStep N : ℝ)) * Real.log (N : ℝ) := by
  let M := fineSubdivStep N
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN16_r : (16 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN16
  have hN2_le : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
  have hlogN2 : 1 + Real.log ((N + 2 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h2N : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
    have hl2 := Real.log_le_log (by positivity) h2N
    rw [Real.log_mul two_ne_zero (ne_of_gt hN_pos)] at hl2
    linarith [log_two_le_three_div_four]
  have hharm := (harmonicSum_Icc_le_one_add_log (by omega : 1 ≤ N + 2)).trans hlogN2
  have hcard_nat :
      (shortPrimeDiagTriples z N).card ≤
        ∑ q₁ ∈ Finset.Icc z (N + 2),
          (Finset.Icc q₁ ((q₁ * (M + 1)) / M)).card * ((N + 2) / (q₁ * q₁)) := by
    unfold shortPrimeDiagTriples
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q₁ _ => ?_)
    refine Finset.card_biUnion_le.trans ?_
    calc
      (∑ q₂ ∈ Finset.Icc q₁ ((q₁ * (M + 1)) / M),
        ((Finset.Icc 1 ((N + 2) / (q₁ * q₁))).image (fun q₃ => (q₁, q₂, q₃))).card)
          ≤ ∑ _q₂ ∈ Finset.Icc q₁ ((q₁ * (M + 1)) / M), ((N + 2) / (q₁ * q₁)) :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
      _ = (Finset.Icc q₁ ((q₁ * (M + 1)) / M)).card * ((N + 2) / (q₁ * q₁)) := by simp
  have hcard_r :
      ((shortPrimeDiagTriples z N).card : ℝ) ≤
        ∑ q₁ ∈ Finset.Icc z (N + 2),
          (((N : ℝ) + 2) / (z : ℝ) + ((N : ℝ) + 2) / (M : ℝ)) * (1 / (q₁ : ℝ)) := by
    refine (Nat.cast_le.mpr hcard_nat).trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun q₁ hq₁ => ?_
    have hzq₁ : z ≤ q₁ := (Finset.mem_Icc.mp hq₁).1
    have hzq₁_r : (z : ℝ) ≤ (q₁ : ℝ) := Nat.cast_le.mpr hzq₁
    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := lt_of_lt_of_le hz_pos hzq₁_r
    rw [Nat.cast_mul, Nat.card_Icc]
    have hdiv_eq : (q₁ * (M + 1)) / M + 1 - q₁ = q₁ / M + 1 := by
      have h1 : q₁ * (M + 1) = q₁ + q₁ * M := by ring
      rw [h1, Nat.add_mul_div_right _ _ hM_pos]
      have h2 : q₁ / M + q₁ + 1 = (q₁ / M + 1) + q₁ := by ring
      rw [h2, Nat.add_sub_cancel]
    have h1_le : (((q₁ * (M + 1)) / M + 1 - q₁ : ℕ) : ℝ) ≤ (q₁ : ℝ) / (M : ℝ) + 1 := by
      rw [hdiv_eq]; push_cast
      have hd := Nat.cast_div_le (m := q₁) (n := M) (α := ℝ)
      linarith only [hd]
    have h2_le : (((N + 2) / (q₁ * q₁) : ℕ) : ℝ) ≤
        ((N : ℝ) + 2) / ((q₁ : ℝ) * (q₁ : ℝ)) := by
      have hd := Nat.cast_div_le (m := N + 2) (n := q₁ * q₁) (α := ℝ)
      push_cast at hd; exact hd
    calc
      (((q₁ * (M + 1)) / M + 1 - q₁ : ℕ) : ℝ) * (((N + 2) / (q₁ * q₁) : ℕ) : ℝ)
          ≤ ((q₁ : ℝ) / (M : ℝ) + 1) * (((N : ℝ) + 2) / ((q₁ : ℝ) * (q₁ : ℝ))) :=
            mul_le_mul h1_le h2_le (Nat.cast_nonneg _) (by positivity)
      _ = (((N : ℝ) + 2) / (M : ℝ) + ((N : ℝ) + 2) / (q₁ : ℝ)) * (1 / (q₁ : ℝ)) := by
            field_simp [ne_of_gt hM_r_pos, ne_of_gt hq₁_pos]
      _ ≤ (((N : ℝ) + 2) / (M : ℝ) + ((N : ℝ) + 2) / (z : ℝ)) * (1 / (q₁ : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) hz_pos hzq₁_r
      _ = (((N : ℝ) + 2) / (z : ℝ) + ((N : ℝ) + 2) / (M : ℝ)) * (1 / (q₁ : ℝ)) := by ring
  have hsub_harm :
      (∑ q₁ ∈ Finset.Icc z (N + 2), (1 / (q₁ : ℝ))) ≤ 2 * Real.log (N : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hz)
      fun _ _ _ => by positivity).trans hharm
  calc
    ((shortPrimeDiagTriples z N).card : ℝ)
        ≤ (((N : ℝ) + 2) / (z : ℝ) + ((N : ℝ) + 2) / (M : ℝ)) *
            ∑ q₁ ∈ Finset.Icc z (N + 2), (1 / (q₁ : ℝ)) :=
          hcard_r.trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ ((2 * (N : ℝ)) / (z : ℝ) + (2 * (N : ℝ)) / (M : ℝ)) * (2 * Real.log (N : ℝ)) :=
          mul_le_mul
            (add_le_add (div_le_div_of_nonneg_right hN2_le hz_pos.le)
              (div_le_div_of_nonneg_right hN2_le hM_r_pos.le))
            hsub_harm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (4 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) +
          (4 * (N : ℝ) / (M : ℝ)) * Real.log (N : ℝ) := by ring

private lemma shortPrimeUpperHypSlice_card_le
    {z N : ℕ} {pq : ℕ × ℕ} (hpq : pq ∈ orderedTriprimeBasePairs z N) :
    ((shortPrimeUpperHypSlice N pq).card : ℝ) ≤
      1 + (3 * ((N : ℝ) + 2)) / ((fineSubdivStep N : ℝ) * ((pq.1 : ℝ) * (pq.2 : ℝ))) := by
  let M := fineSubdivStep N
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  rcases pq with ⟨q₁, q₂⟩
  simp only [orderedTriprimeBasePairs, Finset.mem_filter] at hpq
  rcases hpq with ⟨_, hq₁_pr, hq₂_pr, _, _⟩
  have hprod_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁_pr.pos hq₂_pr.pos
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hq₁q₂_pos : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hq₁_pr.pos) (Nat.cast_pos.mpr hq₂_pr.pos)
  unfold shortPrimeUpperHypSlice
  dsimp only
  rw [Nat.card_Ioc]
  let Num := (N + 2) * M ^ 2
  let Den := (M + 1) ^ 2 * (q₁ * q₂)
  have hDen_pos_nat : 0 < Den := Nat.mul_pos (pow_pos (Nat.succ_pos M) 2) hprod_pos
  have hDen_pos : (0 : ℝ) < (Den : ℝ) := Nat.cast_pos.mpr hDen_pos_nat
  let A_num := (N + 2) / (q₁ * q₂)
  let B_num := Num / Den
  have hA_hi : (A_num : ℝ) ≤ ((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    dsimp [A_num]; simpa using (Nat.cast_div_le (m := N + 2) (n := q₁ * q₂) (α := ℝ))
  have hB_lo :
      (((N : ℝ) + 2) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ))) - 1 ≤
        (B_num : ℝ) := by
    have hdiv_lt : Num < Den * (B_num + 1) := by
      dsimp [B_num]
      have hd := Nat.div_add_mod Num Den
      have hm := Nat.mod_lt Num hDen_pos_nat
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hcast_lt : (Num : ℝ) < (Den : ℝ) * ((B_num : ℝ) + 1) := by exact_mod_cast hdiv_lt
    have hdiv_r : (Num : ℝ) / (Den : ℝ) < (B_num : ℝ) + 1 :=
      (div_lt_iff₀ hDen_pos).mpr (by rwa [mul_comm])
    have hNum_r : (Num : ℝ) = ((N : ℝ) + 2) * (M : ℝ) ^ 2 := by dsimp [Num]; push_cast; ring
    have hDen_r : (Den : ℝ) = ((M : ℝ) + 1) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ)) := by
      dsimp [Den]; push_cast; ring
    rw [hNum_r, hDen_r] at hdiv_r
    linarith only [hdiv_r]
  have hsub_cast : ((A_num - B_num : ℕ) : ℝ) ≤ max 0 ((A_num : ℝ) - (B_num : ℝ)) := by
    by_cases hle : B_num ≤ A_num
    · rw [Nat.cast_sub hle]; exact le_max_right _ _
    · have hz0 : A_num - B_num = 0 := by omega
      rw [hz0]; simp
  have hdiff_r :
      (A_num : ℝ) - (B_num : ℝ) ≤
        1 + (3 * ((N : ℝ) + 2)) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ))) := by
    have hM1_pos : (0 : ℝ) < ((M : ℝ) + 1) ^ 2 := by positivity
    have h1 : (1 : ℝ) - (M : ℝ) ^ 2 / ((M : ℝ) + 1) ^ 2 =
        (2 * (M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2 := by
      field_simp [ne_of_gt hM1_pos]; ring
    have h2 : (2 * (M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2 ≤ 3 / (M : ℝ) := by
      rw [div_le_div_iff₀ hM1_pos hM_r_pos]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
      nlinarith only [hM1]
    have hfac :
        ((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ)) -
          (((N : ℝ) + 2) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ))) =
        (((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ))) *
          (1 - (M : ℝ) ^ 2 / ((M : ℝ) + 1) ^ 2) := by
      field_simp [ne_of_gt hq₁q₂_pos, ne_of_gt hM1_pos]
    have hrat :
        ((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ)) -
          (((N : ℝ) + 2) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ))) ≤
          (3 * ((N : ℝ) + 2)) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ))) := by
      rw [hfac, h1]
      calc (((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ))) *
            ((2 * (M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2)
          ≤ (((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ))) * (3 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (3 * ((N : ℝ) + 2)) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ))) := by
            field_simp [ne_of_gt hq₁q₂_pos, ne_of_gt hM_r_pos]
    linarith only [hA_hi, hB_lo, hrat]
  exact hsub_cast.trans (max_le (by positivity) hdiff_r)

private lemma sp_orderedTriprimeBasePairs_card_and_harm_bounds
    {z N : ℕ} (hz : 1 ≤ z) (hN16 : 16 ≤ N) (hlog2 : 2 < Real.log (N : ℝ)) :
    ((orderedTriprimeBasePairs z N).card : ℝ) ≤
      (4 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) ∧
    (∑ pq ∈ orderedTriprimeBasePairs z N, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ)))) ≤
      4 * (Real.log (N : ℝ)) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN2_le : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
  have hlogN2 : 1 + Real.log ((N + 2 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h2N : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
    have hl2 := Real.log_le_log (by positivity) h2N
    rw [Real.log_mul two_ne_zero (ne_of_gt hN_pos)] at hl2
    linarith [log_two_le_three_div_four]
  have hharm := (harmonicSum_Icc_le_one_add_log (by omega : 1 ≤ N + 2)).trans hlogN2
  constructor
  · have hsub_prod :
        orderedTriprimeBasePairs z N ⊆
          (Finset.Icc 1 (N + 2)).biUnion fun q₁ =>
            (Finset.Icc 1 ((N + 2) / (z * q₁))).image (fun q₂ => (q₁, q₂)) := by
      rintro ⟨q₁, q₂⟩ hpq
      simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hpq
      rcases hpq with ⟨⟨⟨_, hq₁N⟩, ⟨hzq₂, _⟩⟩, hq₁_pr, hq₂_pr, _, hq₁q₂q₂⟩
      refine Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_Icc.mpr ⟨hq₁_pr.pos, hq₁N⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨q₂, Finset.mem_Icc.mpr ⟨hq₂_pr.pos, ?_⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hz hq₁_pr.pos)]
      calc q₂ * (z * q₁) = q₁ * q₂ * z := by ring
        _ ≤ q₁ * q₂ * q₂ := Nat.mul_le_mul_left (q₁ * q₂) hzq₂
        _ ≤ N + 2 := hq₁q₂q₂
    have hcard_le1 :
        ((orderedTriprimeBasePairs z N).card : ℝ) ≤
          ∑ q₁ ∈ Finset.Icc 1 (N + 2), (((N + 2) / (z * q₁) : ℕ) : ℝ) := by
      have h1 := (Finset.card_le_card hsub_prod).trans Finset.card_biUnion_le
      have h2 : (∑ q₁ ∈ Finset.Icc 1 (N + 2),
          ((Finset.Icc 1 ((N + 2) / (z * q₁))).image (fun q₂ => (q₁, q₂))).card) ≤
          ∑ q₁ ∈ Finset.Icc 1 (N + 2), ((N + 2) / (z * q₁)) :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
      exact_mod_cast (h1.trans h2)
    have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
    calc
      ((orderedTriprimeBasePairs z N).card : ℝ)
          ≤ ∑ q₁ ∈ Finset.Icc 1 (N + 2),
              (((N : ℝ) + 2) / (z : ℝ)) * (1 / (q₁ : ℝ)) := by
            refine hcard_le1.trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
            have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) :=
              Nat.cast_pos.mpr (Finset.mem_Icc.mp hq₁).1
            have hd_le := Nat.cast_div_le (m := N + 2) (n := z * q₁) (α := ℝ)
            push_cast at hd_le
            calc (((N + 2) / (z * q₁) : ℕ) : ℝ)
                ≤ ((N : ℝ) + 2) / ((z : ℝ) * (q₁ : ℝ)) := hd_le
              _ = (((N : ℝ) + 2) / (z : ℝ)) * (1 / (q₁ : ℝ)) := by
                    field_simp [ne_of_gt hz_pos, ne_of_gt hq₁_pos]
      _ = (((N : ℝ) + 2) / (z : ℝ)) * ∑ q₁ ∈ Finset.Icc 1 (N + 2), (1 / (q₁ : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 * (N : ℝ)) / (z : ℝ)) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hN2_le hz_pos.le) hharm
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (4 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) := by ring
  · have hsub_sq :
        orderedTriprimeBasePairs z N ⊆ Finset.Icc 1 (N + 2) ×ˢ Finset.Icc 1 (N + 2) := by
      rintro ⟨q₁, q₂⟩ hpq
      simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hpq ⊢
      exact ⟨⟨hpq.2.1.pos, hpq.1.1.2⟩, ⟨hpq.2.2.1.pos, hpq.1.2.2⟩⟩
    calc
      (∑ pq ∈ orderedTriprimeBasePairs z N, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))))
          ≤ ∑ pq ∈ Finset.Icc 1 (N + 2) ×ˢ Finset.Icc 1 (N + 2),
              (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ)) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_sq fun _ _ _ => by positivity).trans_eq ?_
            exact Finset.sum_congr rfl fun _ _ => by rw [one_div_mul_one_div]
      _ = (∑ q₁ ∈ Finset.Icc 1 (N + 2), (1 / (q₁ : ℝ))) *
            (∑ q₂ ∈ Finset.Icc 1 (N + 2), (1 / (q₂ : ℝ))) := by
            rw [Finset.sum_product]
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
      _ ≤ (2 * Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul hharm hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 4 * (Real.log (N : ℝ)) ^ 2 := by ring

private lemma triprimeShortPrimeUncovered_card_le_explicit
    {z N : ℕ} {C₃ : ℝ} (hN16 : 16 ≤ N) (hz_ge8 : 8 ≤ z) (hlog2 : 2 < Real.log (N : ℝ))
    (hC₃ : (3 : ℝ) ^ 18 ≤ C₃)
    (hr_le_Q : fineSubdivExp N ≤ triQCutoffExp N)
    (hQ_le_L : triQCutoffExp N ≤ triLCutoffExp N)
    (h2Q_lt_z : 2 ^ triQCutoffExp N < z)
    (h2L_lt_zz : 2 ^ triLCutoffExp N < z * z) :
    ((triprimeShortPrimeUncovered z z N).card : ℝ) ≤
      (8 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) +
        (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) := by
  let M := fineSubdivStep N
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  have hunc_sub := triprimeShortPrimeUncovered_subset_union
    hz_ge8 hr_le_Q hQ_le_L h2Q_lt_z h2L_lt_zz
  rcases sp_orderedTriprimeBasePairs_card_and_harm_bounds (by omega : 1 ≤ z) hN16 hlog2 with
    ⟨hbase_card, hharm_sq⟩
  have hdiag_card := shortPrimeDiagTriples_card_le (by omega : 1 ≤ z) hN16 hlog2
  have h1 : (triprimeShortPrimeUncovered z z N).card ≤
      (shortPrimeDiagTriples z N).card +
        ∑ pq ∈ orderedTriprimeBasePairs z N, (shortPrimeUpperHypSlice N pq).card := by
    refine (Finset.card_le_card hunc_sub).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _
    exact Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have h1r : ((triprimeShortPrimeUncovered z z N).card : ℝ) ≤
      ((shortPrimeDiagTriples z N).card : ℝ) +
        ∑ pq ∈ orderedTriprimeBasePairs z N, ((shortPrimeUpperHypSlice N pq).card : ℝ) := by
    exact_mod_cast h1
  have h2 :
      (∑ pq ∈ orderedTriprimeBasePairs z N, ((shortPrimeUpperHypSlice N pq).card : ℝ)) ≤
        ((orderedTriprimeBasePairs z N).card : ℝ) +
          ((3 * ((N : ℝ) + 2)) / (M : ℝ)) *
            ∑ pq ∈ orderedTriprimeBasePairs z N, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) := by
    calc
      (∑ pq ∈ orderedTriprimeBasePairs z N, ((shortPrimeUpperHypSlice N pq).card : ℝ))
          ≤ ∑ pq ∈ orderedTriprimeBasePairs z N,
              (1 + ((3 * ((N : ℝ) + 2)) / (M : ℝ)) * (1 / ((pq.1 : ℝ) * (pq.2 : ℝ)))) := by
            refine Finset.sum_le_sum fun pq hpq => (shortPrimeUpperHypSlice_card_le hpq).trans_eq ?_
            have hq₁q₂_ne : (pq.1 : ℝ) * (pq.2 : ℝ) ≠ 0 := by
              simp only [orderedTriprimeBasePairs, Finset.mem_filter] at hpq
              exact mul_ne_zero (Nat.cast_ne_zero.mpr hpq.2.1.ne_zero)
                (Nat.cast_ne_zero.mpr hpq.2.2.1.ne_zero)
            have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            dsimp [M] at hM_ne ⊢
            field_simp [hM_ne, hq₁q₂_ne]
      _ = ((orderedTriprimeBasePairs z N).card : ℝ) +
            ((3 * ((N : ℝ) + 2)) / (M : ℝ)) *
              ∑ pq ∈ orderedTriprimeBasePairs z N, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  rcases fineSubdivStep_bounds (by omega : 2 ≤ N) with ⟨_, hM_lo⟩
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_two hlog2
  have hN16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hlog18_lo : (Real.log (N : ℝ)) ^ 18 ≤ C₃ * (M : ℝ) := by
    have hle1 : (Real.log (N : ℝ)) ^ 18 ≤ (1 + Real.log (N : ℝ)) ^ 18 :=
      pow_le_pow_left₀ hlog_pos.le (by linarith only [hlog_pos]) 18
    exact (hle1.trans hM_lo).trans (mul_le_mul_of_nonneg_right hC₃ hM_r_pos.le)
  have hlog_le_sq : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
    nlinarith only [hlog2]
  have hM_term_le :
      (4 * (N : ℝ) / (M : ℝ)) * Real.log (N : ℝ) +
        ((3 * ((N : ℝ) + 2)) / (M : ℝ)) * (4 * (Real.log (N : ℝ)) ^ 2) ≤
        (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) := by
    have hnum_le :
        (4 * (N : ℝ) / (M : ℝ)) * Real.log (N : ℝ) +
          ((3 * ((N : ℝ) + 2)) / (M : ℝ)) * (4 * (Real.log (N : ℝ)) ^ 2) ≤
        (64 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) / (M : ℝ) := by
      have h1 : (4 * (N : ℝ) / (M : ℝ)) * Real.log (N : ℝ) ≤
          (4 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) / (M : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)) hM_r_pos.le
      have h2 : ((3 * ((N : ℝ) + 2)) / (M : ℝ)) * (4 * (Real.log (N : ℝ)) ^ 2) ≤
          (60 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) / (M : ℝ) := by
        rw [div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hM_r_pos.le
        have h3N : 3 * ((N : ℝ) + 2) * 4 ≤ 60 * (N : ℝ) := by linarith only [hN16_r]
        have hsq_nn : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
        nlinarith only [h3N, hsq_nn]
      have h64 :
          (4 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) / (M : ℝ) +
            (60 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) / (M : ℝ) =
          (64 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) / (M : ℝ) := by ring
      linarith only [h1, h2, h64]
    refine hnum_le.trans ?_
    have hlog16_pos : (0 : ℝ) < (Real.log (N : ℝ)) ^ 16 := pow_pos hlog_pos 16
    have hrew_r :
        (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) =
          (64 * C₃ * (N : ℝ)) / (Real.log (N : ℝ)) ^ 16 := by ring
    rw [hrew_r, div_le_div_iff₀ hM_r_pos hlog16_pos]
    have hpow18 : (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 16 =
        (Real.log (N : ℝ)) ^ 18 := by rw [← pow_add]
    calc
      (64 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ 16
          = (64 * (N : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 16) := by ring
      _ ≤ (64 * (N : ℝ)) * (C₃ * (M : ℝ)) := by
            rw [hpow18]; exact mul_le_mul_of_nonneg_left hlog18_lo (by positivity)
      _ = 64 * C₃ * (N : ℝ) * (M : ℝ) := by ring
  have hsum_step :
      ((triprimeShortPrimeUncovered z z N).card : ℝ) ≤
        ((4 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) +
          (4 * (N : ℝ) / (M : ℝ)) * Real.log (N : ℝ)) +
        (((4 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ)) +
          ((3 * ((N : ℝ) + 2)) / (M : ℝ)) * (4 * (Real.log (N : ℝ)) ^ 2)) :=
    h1r.trans (add_le_add hdiag_card
      (h2.trans (add_le_add hbase_card
        (mul_le_mul_of_nonneg_left hharm_sq (by positivity)))))
  have h8z :
      (4 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) +
        (4 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) =
      (8 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) := by ring
  linarith only [hsum_step, hM_term_le, h8z]

/-- **Unconditional `o(W)` Boundary Discharge for `triprimeShortPrimeUncovered`**:
At `z = D = ⌊N^{27/100}⌋₊`, the uncovered short-prime boundary count
`(triprimeShortPrimeUncovered ⌊N^{27/100}⌋₊ ⌊N^{27/100}⌋₊ N).card` is `O(N / (log N)^{16}) = o(W)`,
eventually strictly below `ε₀ * twinSieveScale C₂ N` for every `C₂ > 0` and `ε₀ > 0`. -/
theorem eventually_triprimeShortPrimeUncovered_card_lt
    {C₂ ε₀ : ℝ} (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((triprimeShortPrimeUncovered ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) <
        ε₀ * twinSieveScale C₂ N := by
  let zfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  let C₃ : ℝ := (3 : ℝ) ^ 18
  have hr1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  have hr3 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (3 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 100)).comp tendsto_natCast_atTop_atTop
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16,
    eventually_sp_fineSubdivExp_le_triQCutoffExp,
    hr1.eventually_gt_atTop 4,
    hr3.eventually_gt_atTop ((32 * (13 : ℝ) ^ 3) / (C₂ * ε₀)),
    hr27.eventually_gt_atTop 16,
    hlog_top.eventually_gt_atTop (max 2 ((64 * C₃ + 1) / (C₂ * ε₀)))]
    with N hN16 ⟨hr_le_Q, hQ_le_L⟩ hr1_gt hr3_gt hr27_gt hlog_gt
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog2 : 2 < Real.log (N : ℝ) := (le_max_left _ _).trans_lt hlog_gt
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_two hlog2
  have h2Q_lt_z : 2 ^ triQCutoffExp N < zfn N := by
    have hpow_le : ((2 ^ triQCutoffExp N : ℕ) : ℝ) ≤ (N : ℝ) ^ (26 / 100 : ℝ) := by
      have h2L : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
      have hlog_2Q : Real.log ((2 ^ triQCutoffExp N : ℕ) : ℝ) ≤
          (26 / 100 : ℝ) * Real.log (N : ℝ) := by
        push_cast; rw [Real.log_pow]
        have hdiv : (triQCutoffExp N : ℝ) ≤ (26 / 100 : ℝ) * (Nat.log 2 N : ℝ) := by
          unfold triQCutoffExp
          have h1 : ((26 * Nat.log 2 N) / 100 : ℕ) * 100 ≤ 26 * Nat.log 2 N :=
            Nat.div_mul_le_self _ 100
          have h1r : (((26 * Nat.log 2 N) / 100 : ℕ) : ℝ) * 100 ≤ 26 * (Nat.log 2 N : ℝ) := by
            exact_mod_cast h1
          linarith only [h1r]
        have h2L_log : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
          have := Real.log_le_log (by positivity) h2L
          rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
        have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        nlinarith only [hdiv, h2L_log, hl2p]
      rw [← Real.exp_log (by positivity : (0 : ℝ) < ((2 ^ triQCutoffExp N : ℕ) : ℝ)),
        Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ))]
      exact Real.exp_le_exp.mpr hlog_2Q
    have hz_gt : (2 : ℝ) * (N : ℝ) ^ (26 / 100 : ℝ) < (zfn N : ℝ) := by
      have hfl : (N : ℝ) ^ (27 / 100 : ℝ) - 1 < (zfn N : ℝ) := Nat.sub_one_lt_floor _
      have hsplit : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (26 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have h26_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (26 / 100 : ℝ) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hN1) (by norm_num)
      nlinarith only [hfl, hsplit, h26_ge1, hr1_gt]
    have h26_nn : (0 : ℝ) ≤ (N : ℝ) ^ (26 / 100 : ℝ) := Real.rpow_nonneg hN_pos.le _
    exact_mod_cast (by linarith only [hpow_le, hz_gt, h26_nn] :
      ((2 ^ triQCutoffExp N : ℕ) : ℝ) < (zfn N : ℝ))
  have h2L_lt_zz : 2 ^ triLCutoffExp N < zfn N * zfn N := by
    have hpow_le : ((2 ^ triLCutoffExp N : ℕ) : ℝ) ≤ (N : ℝ) ^ (52 / 100 : ℝ) := by
      have h2L : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
      have hlog_2L : Real.log ((2 ^ triLCutoffExp N : ℕ) : ℝ) ≤
          (52 / 100 : ℝ) * Real.log (N : ℝ) := by
        push_cast; rw [Real.log_pow]
        have hdiv : (triLCutoffExp N : ℝ) ≤ (52 / 100 : ℝ) * (Nat.log 2 N : ℝ) := by
          unfold triLCutoffExp
          have h1 : ((52 * Nat.log 2 N) / 100 : ℕ) * 100 ≤ 52 * Nat.log 2 N :=
            Nat.div_mul_le_self _ 100
          have h1r : (((52 * Nat.log 2 N) / 100 : ℕ) : ℝ) * 100 ≤ 52 * (Nat.log 2 N : ℝ) := by
            exact_mod_cast h1
          linarith only [h1r]
        have h2L_log : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
          have := Real.log_le_log (by positivity) h2L
          rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
        have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        nlinarith only [hdiv, h2L_log, hl2p]
      rw [← Real.exp_log (by positivity : (0 : ℝ) < ((2 ^ triLCutoffExp N : ℕ) : ℝ)),
        Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ))]
      exact Real.exp_le_exp.mpr hlog_2L
    have hz_lo : (2 : ℝ) * (N : ℝ) ^ (26 / 100 : ℝ) < (zfn N : ℝ) := by
      have hfl : (N : ℝ) ^ (27 / 100 : ℝ) - 1 < (zfn N : ℝ) := Nat.sub_one_lt_floor _
      have hsplit : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (26 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have h26_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (26 / 100 : ℝ) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hN1) (by norm_num)
      nlinarith only [hfl, hsplit, h26_ge1, hr1_gt]
    have hzz_gt : (N : ℝ) ^ (52 / 100 : ℝ) < ((zfn N * zfn N : ℕ) : ℝ) := by
      push_cast
      have hsq52 : (N : ℝ) ^ (52 / 100 : ℝ) =
          (N : ℝ) ^ (26 / 100 : ℝ) * (N : ℝ) ^ (26 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have h26_pos : (0 : ℝ) < (N : ℝ) ^ (26 / 100 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      nlinarith only [hz_lo, hsq52, h26_pos]
    exact_mod_cast hpow_le.trans_lt hzz_gt
  have hz_ge8 : 8 ≤ zfn N := Nat.le_floor (by linarith only [hr27_gt])
  have htot_unc := triprimeShortPrimeUncovered_card_le_explicit
    hN16 hz_ge8 hlog2 (le_refl C₃) hr_le_Q hQ_le_L h2Q_lt_z h2L_lt_zz
  have hpart1_lt :
      (8 * (N : ℝ) / (zfn N : ℝ)) * Real.log (N : ℝ) <
        (ε₀ / 2) * twinSieveScale C₂ N := by
    unfold twinSieveScale
    have hlog_rpow8 : Real.log (N : ℝ) ≤ (100 / 8 : ℝ) * (N : ℝ) ^ (8 / 100 : ℝ) := by
      have hexp := Real.add_one_le_exp (Real.log ((N : ℝ) ^ (8 / 100 : ℝ)))
      rw [Real.exp_log (Real.rpow_pos_of_pos hN_pos _), Real.log_rpow hN_pos] at hexp
      linarith only [hexp]
    have hlog3_le : (Real.log (N : ℝ)) ^ 3 ≤ (13 : ℝ) ^ 3 * (N : ℝ) ^ (24 / 100 : ℝ) := by
      have h13 : Real.log (N : ℝ) ≤ 13 * (N : ℝ) ^ (8 / 100 : ℝ) := by
        have h8_nn : (0 : ℝ) ≤ (N : ℝ) ^ (8 / 100 : ℝ) := Real.rpow_nonneg hN_pos.le _
        linarith only [hlog_rpow8, h8_nn]
      calc (Real.log (N : ℝ)) ^ 3
          ≤ (13 * (N : ℝ) ^ (8 / 100 : ℝ)) ^ 3 := pow_le_pow_left₀ hlog_pos.le h13 3
        _ = (13 : ℝ) ^ 3 * ((N : ℝ) ^ (8 / 100 : ℝ)) ^ (3 : ℕ) := by ring
        _ = (13 : ℝ) ^ 3 * (N : ℝ) ^ (24 / 100 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (8 / 100 : ℝ)) 3, ← Real.rpow_mul hN_pos.le]
              norm_num
    have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (zfn N : ℝ) := by
      have hfl : (N : ℝ) ^ (27 / 100 : ℝ) - 1 < (zfn N : ℝ) := Nat.sub_one_lt_floor _
      linarith only [hfl, hr27_gt]
    have hz_pos : (0 : ℝ) < (zfn N : ℝ) := by positivity
    have hmul_z : 16 * (Real.log (N : ℝ)) ^ 3 < C₂ * ε₀ * (zfn N : ℝ) := by
      have hCε_N3 : 32 * (13 : ℝ) ^ 3 < C₂ * ε₀ * (N : ℝ) ^ (3 / 100 : ℝ) := by
        have h1 := (div_lt_iff₀ (by positivity : 0 < C₂ * ε₀)).mp hr3_gt
        linarith only [h1]
      have h27_split : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (3 / 100 : ℝ) * (N : ℝ) ^ (24 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      calc 16 * (Real.log (N : ℝ)) ^ 3
          ≤ 16 * ((13 : ℝ) ^ 3 * (N : ℝ) ^ (24 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog3_le (by norm_num)
        _ = (1 / 2 : ℝ) * (32 * (13 : ℝ) ^ 3) * (N : ℝ) ^ (24 / 100 : ℝ) := by ring
        _ < (1 / 2 : ℝ) * (C₂ * ε₀ * (N : ℝ) ^ (3 / 100 : ℝ)) * (N : ℝ) ^ (24 / 100 : ℝ) :=
            mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_left hCε_N3 (by norm_num))
              (Real.rpow_pos_of_pos hN_pos _)
        _ = C₂ * ε₀ * ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) := by rw [h27_split]; ring
        _ ≤ C₂ * ε₀ * (zfn N : ℝ) := mul_le_mul_of_nonneg_left hz_lo (by positivity)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hz_pos]
    have hlog2_pos : (0 : ℝ) < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
    have hrew_r :
        (ε₀ / 2) * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (zfn N : ℝ) =
          (C₂ * ε₀ * (zfn N : ℝ) * (N : ℝ)) / (Real.log (N : ℝ)) ^ 2 := by
      field_simp [ne_of_gt hlog2_pos]
    rw [hrew_r, lt_div_iff₀ hlog2_pos]
    have h8_lt : 8 * (Real.log (N : ℝ)) ^ 3 < C₂ * ε₀ * (zfn N : ℝ) := by
      have hl3_nn : 0 ≤ (Real.log (N : ℝ)) ^ 3 := pow_nonneg hlog_pos.le 3
      linarith only [hmul_z, hl3_nn]
    calc 8 * (N : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2
        = (8 * (Real.log (N : ℝ)) ^ 3) * (N : ℝ) := by ring
      _ < (C₂ * ε₀ * (zfn N : ℝ)) * (N : ℝ) := mul_lt_mul_of_pos_right h8_lt hN_pos
      _ = C₂ * ε₀ * (zfn N : ℝ) * (N : ℝ) := by ring
  have hpart2_lt :
      (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) <
        (ε₀ / 2) * twinSieveScale C₂ N := by
    unfold twinSieveScale
    have hK_lt : 64 * C₃ < C₂ * ε₀ * Real.log (N : ℝ) := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < C₂ * ε₀)).mp
        ((le_max_right _ _).trans_lt hlog_gt)
      linarith only [h1]
    have hlog13_ge1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 13 :=
      one_le_pow₀ (by linarith only [hlog2] : (1 : ℝ) ≤ Real.log (N : ℝ))
    have hlog_le14 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 14 := by
      calc Real.log (N : ℝ) = Real.log (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 13 :=
              mul_le_mul_of_nonneg_left hlog13_ge1 hlog_pos.le
        _ = (Real.log (N : ℝ)) ^ 14 := by ring
    have hK_lt14 : 64 * C₃ < C₂ * ε₀ * (Real.log (N : ℝ)) ^ 14 :=
      lt_of_lt_of_le hK_lt (mul_le_mul_of_nonneg_left hlog_le14 (by positivity))
    calc (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16)
        < (C₂ * ε₀ * (Real.log (N : ℝ)) ^ 14) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) :=
          mul_lt_mul_of_pos_right hK_lt14 (by positivity)
      _ = (ε₀ / 2) * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
          have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
          field_simp [hne]
  exact htot_unc.trans_lt ((add_lt_add hpart1_lt hpart2_lt).trans_eq (by ring))

/-- **Short-Prime Switched Linear-Sieve Upper Bound Separating Boundary, `1 / φ(d)` Main Term, and
Maynard II / BFI Short-Prime Type-II Remainder**:
For any upper-bound sieve weight `lamPlus : ℕ → ℝ` up to `D_switch` (`1 ≤ D_switch`),
`(siftedTriprimeShifts z D N).card` is bounded by `triprimeShortPrimeUncovered z D N` plus the
short-prime `1 / φ(d)` main term plus the pure uncoupled short-prime Type-II discrepancy across
`triprimeShortPrimeBoxes D N` (on every box of which `(triQ₂ N b) ^ 3 ≤ N + 2`, so `q₁ < N^{2/5}`). -/
theorem siftedTriprimeShifts_card_le_shortPrimeMain_add_discrepancy
    {z D N D_switch : ℕ} (_hDs : 1 ≤ D_switch) (lamPlus : ℕ → ℝ)
    (hnn : ∀ n : ℕ, 1 ≤ n →
      0 ≤ ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ n then lamPlus d else 0)
    (hprime : ∀ p : ℕ, Nat.Prime p → D < p →
      1 ≤ ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ p then lamPlus d else 0) :
    ((siftedTriprimeShifts z D N).card : ℝ) ≤
      ((triprimeShortPrimeUncovered z D N).card : ℝ) +
        (∑ d ∈ Finset.Icc 1 D_switch,
          lamPlus d *
            ∑ b ∈ triprimeShortPrimeBoxes D N, triprimeShortPrimeMainTerm z N b d) +
        (∑ d ∈ Finset.Icc 1 D_switch,
          lamPlus d *
            ∑ b ∈ triprimeShortPrimeBoxes D N, triprimeShortPrimeDiscrepancy z N b d) := by
  let M₃ := orderedTriprimeTriples z D N
  let P₃ := M₃.filter (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))
  let Cov := (triprimeShortPrimeBoxes D N).biUnion (triprimeShortPrimeBoxTriples z N)
  let W (m : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ m then lamPlus d else 0
  have hbij_card : (siftedTriprimeShifts z D N).card ≤ P₃.card := by
    have hinj_map : ∀ p ∈ siftedTriprimeShifts z D N,
        ∃ t ∈ P₃, t.1 * t.2.1 * t.2.2 - 2 = p := by
      intro p hp
      simp only [siftedTriprimeShifts, siftedTwinCandidates, Finset.mem_filter,
        Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨⟨hDp, hpN⟩, hp_prime, hrough⟩, hΩ3⟩
      rcases exists_ordered_triprime_of_bigOmega_eq_three hrough hΩ3 with
        ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hzq₁, hq₁₂, hq₂₃, hmul⟩
      refine ⟨(q₁, q₂, q₃), ?_, by dsimp; omega⟩
      simp only [P₃, M₃, orderedTriprimeTriples, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_Icc]
      refine ⟨⟨(q₁, q₂), ?_, q₃, ⟨⟨hq₂₃, ?_⟩, hq₃, by dsimp; omega⟩, rfl⟩, ?_⟩
      · simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hq₁_le : q₁ ≤ N + 2 := by
          have : 1 ≤ q₂ * q₃ := Nat.mul_pos hq₂.pos hq₃.pos
          have : q₁ * 1 ≤ q₁ * (q₂ * q₃) := Nat.mul_le_mul_left q₁ this
          rw [← mul_assoc, hmul] at this; omega
        have hq₂_le : q₂ ≤ N + 2 := by
          have : 1 ≤ q₁ * q₃ := Nat.mul_pos hq₁.pos hq₃.pos
          have : 1 * q₂ ≤ (q₁ * q₃) * q₂ := Nat.mul_le_mul_right q₂ this
          have hrew : (q₁ * q₃) * q₂ = q₁ * q₂ * q₃ := by ring
          rw [hrew, hmul] at this; omega
        have hsq : q₁ * q₂ * q₂ ≤ N + 2 := by
          have : q₁ * q₂ * q₂ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) hq₂₃
          omega
        exact ⟨⟨⟨hzq₁, hq₁_le⟩, ⟨le_trans hzq₁ hq₁₂, hq₂_le⟩⟩, hq₁, hq₂, hq₁₂, hsq⟩
      · exact (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁.pos hq₂.pos)).mpr
          (by rw [mul_comm, hmul]; omega)
      · have heq_p : q₁ * q₂ * q₃ - 2 = p := by omega
        rwa [heq_p]
    have hsurj_img : siftedTriprimeShifts z D N ⊆
        P₃.image (fun t => t.1 * t.2.1 * t.2.2 - 2) := by
      intro p hp
      rcases hinj_map p hp with ⟨t, ht, htp⟩
      exact Finset.mem_image.mpr ⟨t, ht, htp⟩
    exact (Finset.card_le_card hsurj_img).trans Finset.card_image_le
  have hP_split : P₃.card ≤ (triprimeShortPrimeUncovered z D N).card + (P₃ ∩ Cov).card := by
    have hsdiff_inter : P₃ = (P₃ \ Cov) ∪ (P₃ ∩ Cov) := (Finset.sdiff_union_inter P₃ Cov).symm
    have h1 : P₃.card ≤ (P₃ \ Cov).card + (P₃ ∩ Cov).card := by
      conv_lhs => rw [hsdiff_inter]
      exact Finset.card_union_le _ _
    have hsub : P₃ \ Cov ⊆ triprimeShortPrimeUncovered z D N :=
      Finset.sdiff_subset_sdiff (Finset.filter_subset _ M₃) (Finset.Subset.refl _)
    exact h1.trans (Nat.add_le_add_right (Finset.card_le_card hsub) _)
  have hbox_gt_D : ∀ b ∈ triprimeShortPrimeBoxes D N, ∀ t ∈ triprimeShortPrimeBoxTriples z N b,
      D + 2 < t.1 * t.2.1 * t.2.2 := by
    intro b hb t ht
    unfold triprimeShortPrimeBoxes triprimeDecoupledBoxes at hb
    have hlow : D + 2 < (triL₁ N b + 1) * (triQ₁ N b + 1) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
    unfold triprimeShortPrimeBoxTriples at ht
    rcases Finset.mem_image.mp ht with ⟨⟨q₁, ⟨q₂, q₃⟩⟩, hprod, rfl⟩
    rcases Finset.mem_product.mp hprod with ⟨hq₁, hpq⟩
    have hq_gt : triQ₁ N b < q₁ :=
      lt_of_le_of_lt (le_max_right _ _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1
    have hl_gt : triL₁ N b < q₂ * q₃ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpq).2.1).1
    dsimp
    calc D + 2 < (triL₁ N b + 1) * (triQ₁ N b + 1) := hlow
      _ ≤ (q₂ * q₃) * q₁ := Nat.mul_le_mul (by omega) (by omega)
      _ = q₁ * q₂ * q₃ := by ring
  have hcov_sieve :
      ((P₃ ∩ Cov).card : ℝ) ≤
        ∑ b ∈ triprimeShortPrimeBoxes D N,
          ∑ t ∈ triprimeShortPrimeBoxTriples z N b, W (t.1 * t.2.1 * t.2.2 - 2) := by
    have hsub_u : P₃ ∩ Cov ⊆
        (triprimeShortPrimeBoxes D N).biUnion
          (fun b => (triprimeShortPrimeBoxTriples z N b).filter
            (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))) := by
      intro t ht
      rcases Finset.mem_inter.mp ht with ⟨htP, htCov⟩
      have hpr : Nat.Prime (t.1 * t.2.1 * t.2.2 - 2) := (Finset.mem_filter.mp htP).2
      rcases Finset.mem_biUnion.mp htCov with ⟨b, hb, htb⟩
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨htb, hpr⟩⟩
    have hcard_u : ((P₃ ∩ Cov).card : ℝ) ≤
        ∑ b ∈ triprimeShortPrimeBoxes D N,
          (((triprimeShortPrimeBoxTriples z N b).filter
            (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
      have h1 := (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
      exact_mod_cast h1
    refine hcard_u.trans (Finset.sum_le_sum fun b hb => ?_)
    let Tb := triprimeShortPrimeBoxTriples z N b
    let Pb := Tb.filter (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))
    calc
      (Pb.card : ℝ) = ∑ _t ∈ Pb, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ Pb, W (t.1 * t.2.1 * t.2.2 - 2) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rcases Finset.mem_filter.mp ht with ⟨htT, hpr⟩
            have hgt := hbox_gt_D b hb t htT
            exact hprime _ hpr (by omega)
      _ ≤ ∑ t ∈ Tb, W (t.1 * t.2.1 * t.2.2 - 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Tb) fun t ht _ => ?_
            have hgt := hbox_gt_D b hb t ht
            exact hnn _ (by omega)
  have hW_eq :
      (∑ b ∈ triprimeShortPrimeBoxes D N,
        ∑ t ∈ triprimeShortPrimeBoxTriples z N b, W (t.1 * t.2.1 * t.2.2 - 2)) =
      (∑ d ∈ Finset.Icc 1 D_switch,
        lamPlus d * ∑ b ∈ triprimeShortPrimeBoxes D N, triprimeShortPrimeMainTerm z N b d) +
      (∑ d ∈ Finset.Icc 1 D_switch,
        lamPlus d * ∑ b ∈ triprimeShortPrimeBoxes D N, triprimeShortPrimeDiscrepancy z N b d) := by
    rw [← Finset.sum_add_distrib]
    have hadd_md : ∀ d ∈ Finset.Icc 1 D_switch,
        lamPlus d * (∑ b ∈ triprimeShortPrimeBoxes D N, triprimeShortPrimeMainTerm z N b d) +
          lamPlus d * (∑ b ∈ triprimeShortPrimeBoxes D N, triprimeShortPrimeDiscrepancy z N b d) =
        ∑ b ∈ triprimeShortPrimeBoxes D N,
          lamPlus d *
            (((triprimeShortPrimeBoxTriples z N b).filter
              (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
      intro d _
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      unfold triprimeShortPrimeDiscrepancy
      rw [add_sub_cancel, triprimeShortPrimeBoxTriples_dvd_card_eq_decoupledBilinear]
    rw [Finset.sum_congr rfl hadd_md, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp [W]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter]
    simp [mul_comm (lamPlus d)]
  have hcast_bij : ((siftedTriprimeShifts z D N).card : ℝ) ≤
      ((triprimeShortPrimeUncovered z D N).card : ℝ) + ((P₃ ∩ Cov).card : ℝ) := by
    exact_mod_cast (hbij_card.trans hP_split)
  linarith

/-- **Per-Box to Summed-Box Discrepancy Transfer on `triprimeShortPrimeBoxes`**:
If every box `b ∈ triprimeShortPrimeBoxes D N` (`(triQ₂ N b) ^ 3 ≤ N + 2`) satisfies a Type-II
progression discrepancy bound `≤ B`, then the summed discrepancy across all boxes is bounded by
`((Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2 : ℝ) * B` (`O((log N)^{38} * B)`). -/
theorem abs_sum_triprimeShortPrimeDiscrepancy_le_of_boxBound
    {z D N D_max : ℕ} {lam : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hbox : ∀ b ∈ triprimeShortPrimeBoxes D N,
      |∑ d ∈ Finset.Icc 1 D_max, lam d * triprimeShortPrimeDiscrepancy z N b d| ≤ B) :
    |∑ d ∈ Finset.Icc 1 D_max,
        lam d * ∑ b ∈ triprimeShortPrimeBoxes D N, triprimeShortPrimeDiscrepancy z N b d| ≤
      (((Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2 : ℕ) : ℝ) * B := by
  have hswap :
      (∑ d ∈ Finset.Icc 1 D_max,
        lam d * ∑ b ∈ triprimeShortPrimeBoxes D N, triprimeShortPrimeDiscrepancy z N b d) =
      ∑ b ∈ triprimeShortPrimeBoxes D N,
        ∑ d ∈ Finset.Icc 1 D_max, lam d * triprimeShortPrimeDiscrepancy z N b d := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  calc
    |∑ b ∈ triprimeShortPrimeBoxes D N,
        ∑ d ∈ Finset.Icc 1 D_max, lam d * triprimeShortPrimeDiscrepancy z N b d|
      ≤ ∑ b ∈ triprimeShortPrimeBoxes D N,
          |∑ d ∈ Finset.Icc 1 D_max, lam d * triprimeShortPrimeDiscrepancy z N b d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ triprimeShortPrimeBoxes D N, B := Finset.sum_le_sum hbox
    _ = ((triprimeShortPrimeBoxes D N).card : ℝ) * B := by simp
    _ ≤ (((Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2 : ℕ) : ℝ) * B :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (triprimeShortPrimeBoxes_card_le D N)) hB

/-! ### Part 4: Upgraded Master Reduction to `TwinPrimeConjecture` ($H_1 = 2$) with Short-Prime Maynard II Boxes, Exponent-`23` Fourth Moment & 4-Slice Regime II -/

open Classical in
/-- **Upgraded Unified Sub-BV Master Reduction to `TwinPrimeConjecture` ($H_1 = 2$)**:
Combines all structural upgrades at `(θ_E, θ_U, θ_V, β) = (10/100, 14/100, 14/100, 27/100)`:
1. **Short-Prime `q₁ × (q₂ * q₃)` Switched-Triprime Decoupling (`triprimeShortPrimeBoxes`)**:
   Every box `b` satisfies `(triQ₂ N b) ^ 3 ≤ N + 2`, so the Siegel–Walfisz prime factor `q₁` lies
   in `[z, (N + 2)^{1/3}] ⊂ [N^{27/100}, N^{2/5})` across **100% of boxes** (`zero` boxes above
   `N^{0.4}`), matching both Maynard II (`arXiv:2006.07088`, Proposition 8.2 at `Q₃ = 1` = BFI 1986
   Theorem 1 for `IsOddWellFactorable`) and Maynard II Proposition 9.1 + Proposition 8.2 (for
   linear-sieve weights up to `x^{7/12 - ε}`).
2. **Subdivision-Free Exponent-`23` Off-Diagonal Fourth Moment (`SubdivisionFreeFourthMomentExponent23`)**:
   Requires `η_quad(N) ≤ C_quad / (1 + log N)^{23}` (36 powers weaker than `59`) on the
   off-diagonal signed 4-point correlation `positiveShiftQuadOffDiag` (`y₁ ≠ y₂`).
3. **Exact Zero-Error 4-Slice `roughOmega ∈ {0, 1, 2, 3}` Regime-II Sum (`CollarRoughRangeDecomposition`)**:
   Keeps all `smoothPart z m ≥ 1` together inside `R₀ + R₁ + R₂ + R₃` (with `d * q < N^{37/100}`
   and without any unsound omission of `Ω = 3`).
4. **Complete Type-I Removal (`TypeIBombieriVinogradovDischarge`)** via level-`X^{1/3}` 1-point
   Bombieri–Vinogradov `hbv_liouville` for `liouvilleSign`. -/
theorem twinPrimeConjecture_of_shortPrimeMaynardII_exp23_and_roughPartSlices
    {C₂ C_BV C_quad θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCqu : 0 ≤ C_quad)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (η_quad : ℕ → ℝ)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main E_switch_rem : ℕ → ℝ)
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η_quad N)
    (hη_exp23 : ∀ᶠ N : ℕ in Filter.atTop,
      η_quad N ≤ C_quad / (1 + Real.log (N : ℝ)) ^ 23)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddWellFactorable (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeShortPrimeBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ lam : ℕ → ℝ, IsOddWellFactorable ((N : ℝ) ^ θ_switch) lam →
        |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
          lam d *
            ∑ b ∈ triprimeShortPrimeBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
          E_switch_rem N) ∧
      (∀ b ∈ subBVLongInnerFineBoxes N,
        ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
          positiveShiftQuadOffDiag
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
            η_quad N *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N + E_switch_rem N)) ≤
        (1 / 4000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  let η₄ : ℕ → ℝ := fun N => η_quad N + 2 / (1 + Real.log (N : ℝ)) ^ 59
  have hη₄_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₄ N := by
    filter_upwards [Filter.eventually_ge_atTop 1, hη_nn] with N hN1 h0
    have hlog_nn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
    dsimp [η₄]; positivity
  have hη₄_hi23 : ∀ᶠ N : ℕ in Filter.atTop,
      η₄ N ≤ (C_quad + 2) / (1 + Real.log (N : ℝ)) ^ 23 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hη_exp23] with N hN1 hhi
    have h1_le_L : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      have := Real.log_nonneg (Nat.one_le_cast.mpr hN1); linarith
    have hpow_le : (1 + Real.log (N : ℝ)) ^ 23 ≤ (1 + Real.log (N : ℝ)) ^ 59 :=
      pow_le_pow_right₀ h1_le_L (by decide)
    have hdiv_le : 2 / (1 + Real.log (N : ℝ)) ^ 59 ≤ 2 / (1 + Real.log (N : ℝ)) ^ 23 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) 23) hpow_le
    dsimp [η₄]
    rw [add_div]
    linarith only [hhi, hdiv_le]
  have hev_D2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ Dfn N := by
    have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hrpow.eventually_ge_atTop 2] with N hN
    exact Nat.le_floor hN
  have hev_pp := oddRoughNonPrimeVonMangoldtSum_eventually_lt_twinSieveScale
    (C₂ := C₂) (ε := (1 / 1000 : ℝ)) hC₂ (by norm_num) Dfn Dfn (hev_D2.mono fun _ h => by omega)
  have hev_typeI := vaughanTypeIOddSmoothSum_eventually_lt_of_levelThird_liouville_bv
    (C₂ := C₂) (C_BV := C_BV) (ε₀ := (1 / 1000 : ℝ))
    hC₂ hCBV (by norm_num) M_BV hM_nn hM_ap hbv_liouville
  have hev_tri_unc := eventually_triprimeShortPrimeUncovered_card_lt
    (C₂ := C₂) (ε₀ := (1 / 2000 : ℝ)) hC₂ (by norm_num)
  have hev_swap := eventually_subBV_residueAvg_of_longInnerPositiveShift
  have hev_rw := eventually_subBV_positiveShiftRandomWalkDiag_le_inv_log59
  have hev_m1 := eventually_crossingCollarMOnePrimeSum_lt
    (C₂ := C₂) (ε₀ := (1 / 8000 : ℝ)) hC₂ (by norm_num)
  have hev_np := eventually_abs_crossingCollarNonPrimeVonMangoldtSum_lt
    (C₂ := C₂) (ε₀ := (1 / 8000 : ℝ)) hC₂ (by norm_num)
  have hev_slices := eventually_subBV_shiftedPrimeSum_eq_roughPartSlices
  have hCd : (0 : ℝ) ≤ (2 : ℝ) ^ 19 := pow_nonneg zero_le_two 19
  have hCl : (0 : ℝ) ≤ 3 * (3 : ℝ) ^ 18 :=
    mul_nonneg zero_le_three (pow_nonneg zero_le_three 18)
  have hCunc : (0 : ℝ) ≤ 4 * (3 : ℝ) ^ 18 :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg zero_le_three 18)
  have hbox_mass_zero : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_subBVFineBoxes_mass,
      eventually_subBVFineBoxes_fine] with N hN1 hmassN hfineN
    have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
    calc
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))
          ≤ ∑ b ∈ subBVFineBoxes N, ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hfineN b hb with ⟨_, _, _, _, _, _, _, _, _, _, hdy, _⟩
            simp only [Nat.sub_zero]
            calc (concreteU₂ N b : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)
                ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
                    ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
                    ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hdy (Nat.cast_nonneg _)
              _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
                    (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                      ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by ring
      _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ((1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1) :=
          mul_le_mul_of_nonneg_left hmassN (mul_nonneg hCd (pow_nonneg h1log_nn _))
      _ = ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
          rw [pow_add]; ring
  have hbox_u_zero : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        concreteU₂ N b ≤ N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (concreteU₂ N b : ℝ) ∧
        (concreteU₂ N b : ℝ) ≤ (1 : ℝ) * ((concreteU₂ N b - 0 : ℕ) : ℝ) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨_, _, hUleN, hUlo, _, _, _, _, _, _, _, _⟩
      exact ⟨hUleN, hUlo, by simp⟩
  have hbox_fine_strip : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        1 ≤ concreteU₁ N b ∧ concreteU₁ N b ≤ concreteU₂ N b ∧ concreteU₂ N b ≤ N ∧
        1 ≤ concreteV₁ N b ∧ 2 ≤ concreteV₂ N b ∧ concreteV₁ N b ≤ concreteV₂ N b ∧
        concreteV₂ N b ≤ N ∧ 2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
        R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b ∧
        (concreteU₂ N b : ℝ) ≤
          (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ∧
        Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
            (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨h1, h2, h3, _, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hU₀_geom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ subBVCutoff N ∧ subBVCutoff N ≤ N ∧ 1 ≤ subBVCutoff N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (subBVCutoff N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_subBVCutoff_UV₀]
      with N hN2 ⟨h1, hUD, hV1, _, _, hlo⟩
    have hDN : Dfn N ≤ N := by
      dsimp [Dfn]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ N)
      exact Nat.floor_le_of_le
        ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact ⟨h1, hUD.trans hDN, hV1, hlo⟩
  have hev_diag := unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale
    hC₂ (mul_nonneg hCd zero_le_one) zero_le_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (0 : ℝ) < 1 / 1000)
    (1 + 2 * 9) subBVFineBoxes (fun _ _ => 0) concreteU₂ concreteV₁ concreteV₂
    hbox_mass_zero hbox_u_zero
  have hev_logDisc := vaughanTypeIILogDiscSum_eventually_lt_twinSieveScale
    hC₂ zero_le_one hCd hCl (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 1000)
    1 9 Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ eventually_subBVFineBoxes_mass hbox_fine_strip
  have hev_unc := vaughanTypeIIUncoveredSum_eventually_lt_twinSieveScale
    hC₂ hCunc (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (10 / 100 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 1000)
    Dfn Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ concreteW₁ concreteW₂
    hU₀_geom eventually_subBVFineBoxes_cover
  have hev_off := subdivisionFreeFourthMomentBudget_eventually_lt_of_exp23
    hC₂ (by linarith only [hCqu] : 0 ≤ C_quad + 2)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2000)
    η₄ hη₄_nn hη₄_hi23
  have hnet_pos : (13 / 1000 : ℝ) <
      pascadiBuchstabDensity (27 / 100) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) :=
    pascadiQuarterRoughNetBudget_unsplit54_gt_pos hθ
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 2 / 1000) (C₂ := C₂) (by norm_num) (by norm_num) hC₂ ?_
  refine (hfreq.and_eventually
    (Filter.Eventually.and (Filter.eventually_ge_atTop 1)
      (Filter.Eventually.and hev_D2
        (Filter.Eventually.and eventually_subBVCutoff_UV₀
          (Filter.Eventually.and eventually_subBVFineBoxes_tiling
            (Filter.Eventually.and hev_pp
              (Filter.Eventually.and hev_typeI
                (Filter.Eventually.and hev_tri_unc
                  (Filter.Eventually.and hev_swap
                    (Filter.Eventually.and hev_rw
                      (Filter.Eventually.and hev_m1
                        (Filter.Eventually.and hev_np
                          (Filter.Eventually.and hev_slices
                            (Filter.Eventually.and hev_diag
                              (Filter.Eventually.and hev_logDisc
                                (Filter.Eventually.and hev_unc
                                  (Filter.Eventually.and hev_off
                                    (Filter.Eventually.and hη₄_nn
                                      (Filter.Eventually.and eventually_subBVFineBoxes_mass
                                        eventually_subBVFineBoxes_fine))))))))))))))))))).mono ?_
  rintro N ⟨⟨hDs_lo, hDs_hi, hwf, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hquad, hbud⟩,
    hN1_ge, hD2_N, ⟨hU₀1, hU₀D, hV₀1, _, _, _⟩, ⟨hbox_sub, hbox_disj⟩,
    hpp_lt, htypeI_lt, htri_unc_lt, hswap_fn, hrw_fn, ⟨_, hm1_lt⟩, hnp_lt, hslice_eq,
    hdiag_lt, hlog_lt, hunc_lt, hoff_lt, hη0, hmassN, hfineN⟩
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1_ge
  have hDs1_r : (1 : ℝ) ≤ (D_switch N : ℝ) :=
    (Real.one_le_rpow hN1_r (by linarith only [hθ])).trans hDs_lo
  have hDs1 : 1 ≤ D_switch N := by exact_mod_cast hDs1_r
  have hDs_le_fl : D_switch N ≤ ⌊(N : ℝ) ^ θ_switch⌋₊ := Nat.le_floor hDs_hi
  have hwf_lift : IsOddWellFactorable ((N : ℝ) ^ θ_switch) (lamPlus N) :=
    ⟨isWellFactorable_mono hDs1_r hDs_hi hwf.1, hwf.2⟩
  have hrem_eq :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeShortPrimeBoxes (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) =
      (∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
        lamPlus N d *
          ∑ b ∈ triprimeShortPrimeBoxes (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hDs_le_fl) fun d hd hnot => ?_
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    have hgt_nat : D_switch N < d := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩)
    have hzero : lamPlus N d = 0 := hwf.1.1 d (Or.inr (Nat.cast_lt.mpr hgt_nat))
    rw [hzero, zero_mul]
  have hrem_hi :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeShortPrimeBoxes (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) ≤ E_switch_rem N := by
    rw [hrem_eq]
    exact (le_abs_self _).trans (hbfi (lamPlus N) hwf_lift)
  have hT_dec := siftedTriprimeShifts_card_le_shortPrimeMain_add_discrepancy
    (z := Dfn N) (D := Dfn N) (N := N) hDs1 (lamPlus N) hlam_nn hlam_pr
  have hT_hi :
      ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
        (1 / 2000 : ℝ) * twinSieveScale C₂ N +
          (2 / (θ_switch - ε)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale C₂ N +
          E_switch_main N + E_switch_rem N := by
    dsimp [Dfn] at htri_unc_lt hsw_main hrem_hi hT_dec ⊢
    linarith only [hT_dec, htri_unc_lt, hsw_main, hrem_hi]
  have hlong_pos : ∀ b ∈ subBVLongInnerFineBoxes N,
      ∀ e ∈ smoothShortOddModuli (Dfn N) (R_scale (10 / 100) N),
        positiveShiftBoxFourthMoment
          (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
          (η_quad N + 1 / (1 + Real.log (N : ℝ)) ^ 59) *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
    intro b hb e he
    have hb_all : b ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb).1
    have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
    rw [positiveShiftBoxFourthMoment_eq_diag_add_quadOffDiag _ _ _ _ hodd]
    have hd := hrw_fn b hb_all e he
    have hq := hquad b hb e he
    have hadd :
        (η_quad N + 1 / (1 + Real.log (N : ℝ)) ^ 59) *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 =
        (1 / (1 + Real.log (N : ℝ)) ^ 59) *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 +
        η_quad N *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by ring
    linarith only [hd, hq, hadd]
  have havg_all : ∀ b ∈ subBVFineBoxes N,
      ∀ e ∈ smoothShortOddModuli (Dfn N) (R_scale (10 / 100) N),
        (∑ a ∈ unitResiduesMod e,
          fourthMomentProgressionOffDiag
            (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
            (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
          η₄ N *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
    intro b hb e he
    have hsw := hswap_fn (η_quad N + 1 / (1 + Real.log (N : ℝ)) ^ 59) hlong_pos b hb e he
    have heq_η : (η_quad N + 1 / (1 + Real.log (N : ℝ)) ^ 59) + 1 / (1 + Real.log (N : ℝ)) ^ 59 =
        η₄ N := by dsimp [η₄]; ring
    rwa [heq_η] at hsw
  have hbox_cond : ∀ b ∈ subBVFineBoxes N,
      1 ≤ concreteU₂ N b ∧ 2 ≤ concreteV₂ N b ∧
        concreteV₁ N b ≤ concreteV₂ N b ∧
        R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b := by
    intro b hb
    rcases hfineN b hb with ⟨h1, h12, _, _, _, hV2, hV12, _, _, hEV, _, _⟩
    exact ⟨h1.trans h12, hV2, hV12, hEV⟩
  have htypeII_abs := abs_vaughanTypeIISmoothBoxFiberSum_le_subdivisionFree
    (subBVFineBoxes N) (z := Dfn N) (E₀ := R_scale (10 / 100) N)
    (U₀ := subBVCutoff N) (V₀ := subBVCutoff N) (D := Dfn N) (N := N)
    hN1_ge (one_le_R_scale (10 / 100) N) hη0
    (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)
    hbox_sub hbox_disj hbox_cond havg_all
  have hoff_sum_le :
      4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
        Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
        Real.sqrt (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
      4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
        (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 * Real.sqrt (1 + Real.log (N : ℝ)) := by
    have hsqrt_mass :
        Real.sqrt (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
          Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ)) := by
      have hm1 : (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
          (N : ℝ) * (1 + Real.log (N : ℝ)) := by
        simpa using hmassN
      exact (Real.sqrt_le_sqrt hm1).trans_eq (Real.sqrt_mul (Nat.cast_nonneg N) _)
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg N)
    calc
      4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
          Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
          Real.sqrt (∑ b ∈ subBVFineBoxes N,
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))
          ≤ 4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
              Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
              (Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt_mass (by positivity)
      _ = 4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
            (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 *
            Real.sqrt (1 + Real.log (N : ℝ)) := by ring
      _ = 4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
            (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 * Real.sqrt (1 + Real.log (N : ℝ)) := by
            rw [hsqN]
  have hexact := sum_siftedTwinCandidates_liouville_exact_vaughan_hyperbola
    (Dfn N) (R_scale (10 / 100) N) (subBVCutoff N) (subBVCutoff N) (Dfn N) N
    hD2_N hU₀1 hU₀D hV₀1 (subBVFineBoxes N)
    (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) hbox_sub hbox_disj
  have hcollar := oddRegimeIIVonMangoldtSum_eq_crossingCollarRegimeIISum
    (Dfn N) (Dfn N) N (one_le_R_scale (10 / 100) N)
  have hregII_split := crossingCollarRegimeIISum_eq_shiftedPrimes_add_mOne_add_nonPrime
    (Dfn N) N (one_le_R_scale (10 / 100) N) (by omega : 1 ≤ Dfn N)
  have hregII_hi :
      crossingCollarRegimeIISum (Dfn N) (R_scale (10 / 100) N) (Dfn N) N +
        E_disc N + 2 * (E_switch_main N + E_switch_rem N) ≤
      (1 / 2000 : ℝ) * twinSieveScale C₂ N := by
    rw [hregII_split]
    dsimp only at hslice_eq
    dsimp [Dfn] at hslice_eq hm1_lt hnp_lt hbud ⊢
    rw [hslice_eq]
    have hnp_hi := (le_abs_self _).trans hnp_lt.le
    linarith only [hbud, hm1_lt, hnp_hi]
  have htypeI_hi : vaughanTypeIOddSmoothSum (Dfn N) (R_scale (10 / 100) N)
      (subBVCutoff N) (subBVCutoff N) (Dfn N) N ≤ (1 / 1000 : ℝ) * twinSieveScale C₂ N :=
    (le_abs_self _).trans htypeI_lt.le
  have htypeII_box_hi :
      vaughanTypeIISmoothBoxFiberSum (Dfn N) (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N) (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) ≤
        (3 / 2000 : ℝ) * twinSieveScale C₂ N := by
    have h1 := (le_abs_self _).trans htypeII_abs
    linarith only [h1, hdiag_lt, hoff_sum_le, hoff_lt]
  have hlog_hi := (le_abs_self _).trans hlog_lt.le
  have hunc_hi := (le_abs_self _).trans hunc_lt.le
  have hpp_lo := (abs_lt.mp hpp_lt).1
  have hcast_sum :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) =
        ∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, (liouvilleSign (p + 2) : ℝ) := by
    push_cast; rfl
  have hliouv_upper :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) +
          E_disc N + 2 * (E_switch_main N + E_switch_rem N) ≤
        (6 / 1000 : ℝ) * twinSieveScale C₂ N := by
    rw [hcast_sum, hexact, hcollar]
    dsimp [Dfn] at htypeI_hi htypeII_box_hi hlog_hi hunc_hi hpp_lo hregII_hi ⊢
    linarith only [htypeI_hi, htypeII_box_hi, hlog_hi, hunc_hi, hpp_lo, hregII_hi]
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
      (1 / 1000 : ℝ) * twinSieveScale C₂ N +
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N +
        2 * (E_switch_main N + E_switch_rem N) := by
    have hrew :
        2 * ((2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    dsimp [Dfn] at hT_hi ⊢
    linarith only [hT_hi, hrew]
  have hnet_eps : (9 / 1000 : ℝ) ≤
      (pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
    linarith only [hnet_pos, hε_hi]
  have hmargin_W : (9 / 1000 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hnet_eps hW_nn
  dsimp [Dfn] at hcand_hi h2T hliouv_upper ⊢
  linarith only [hcand_hi, h2T, hliouv_upper, hmargin_W]

end TruthMines.TwinPrimeParityBarrier
