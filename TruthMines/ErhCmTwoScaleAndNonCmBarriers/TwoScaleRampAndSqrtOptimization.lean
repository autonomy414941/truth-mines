import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.NumberField.DedekindZeta
import TruthMines.ErhCmTwoScaleAndNonCmBarriers.CmDerivationAndLemniscateDivisibility

/-!
# Alpöge's Two-Scale Partner-Residue Ramp Identity, `√x` Theta-Lift Optimization, and Progression-`1` Coherence Uniqueness

Formalizes and proves unconditionally in pure-kernel Lean 4 the exact algebraic-analytic core of
Steps 2, 3, 9, 10, and 15 of the CM theta-lift mechanism (`rh-outline.tex` §§3, 4, 10, 11, 16)
associated with Statement 1 (`ExtendedRiemannHypothesis.lean`) of Alpöge's 7 December 2026 archive:

1. **Exact Statement of `ExtendedRiemannHypothesis.lean` (`AlpogeExtendedRiemannHypothesisStatement`)**:
   Registers the exact statement of Statement 1 for `NumberField.dedekindZeta F s` across all number
   fields `F`.
2. **Partner-Residue Progression Filter and Same-Radical Totient Factorization
   (`partner_residue_hit_count_dichotomy`, `totient_eq_phiA_card_mul_totient`)**:
   For every modulus `Q ≥ 1`, multiple `q` (`Q ∣ q`), subset
   `PhiB ⊆ {σ ∈ (ZMod q)ˣ : σ ≡ -1 (mod Q)}`, and unit `u ∈ (ZMod q)ˣ`, the number of
   `τ ∈ phiA` (`τ ≡ 1 (mod Q)`) whose partner `-u * τ` lands in `PhiB` equals `PhiB.card` when
   `u ≡ 1 (mod Q)` and `0` otherwise; when `q` and `Q` share the same prime factors (as in
   `q = Q * 3^c * 2^s` with `6 ∣ Q`), `Fintype.card (ZMod q)ˣ = (phiA hQq).card * Fintype.card (ZMod Q)ˣ`.
3. **Exact Two-Scale Ramp Identity (`alpoge_two_scale_ramp_identity`, `rh-outline.tex` Proposition 10.2)**:
   Proves with zero analytic approximation that for arbitrary weights `w : ℕ → ℝ` supported on
   integers coprime to `q` and arbitrary constants `c_d, c₁ ∈ ℝ`,
   `∑ τ ∈ phiA, (s_fin(a, τ) - s_main) = a * (PhiB.card * (R(x) - R(x₁)) + phiA.card * R₁(x₁))`.
4. **`√x` Theta-Lift Remainder Bound, AM-GM Exponent-`1/2` Ceiling, and Progression-`1` Coherence
   (`remainder_bound_from_main_inequality`, `theta_lift_am_gm_sqrt_barrier`,
   `progression_one_character_coherence_uniqueness`)**:
   Deduces `R(x) ≤ φ(Q) (log b)^6 / m + |R(x₁)| + (log b) |R₁(x₁)|` from `m * rem ≤ f a (log b)^5`,
   proves via AM-GM that no chain length `m(x) > 0` can beat `2 √(C₀ C₂) x^(-1/2)` under linear
   divisibility gain vs quadratic lift cost (while raising a single determinant to the `m`-th power
   yields zero improvement), and proves that `r ≡ 1 (mod Q)` is the unique residue class immune to
   intra-family Dirichlet-character zero cancellation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ErhCmTwoScaleAndNonCmBarriers

/-! ## Exact statement of Alpöge's `ExtendedRiemannHypothesis.lean` (Statement 1) -/

/-- Exact `Statement` of Alpöge's `ExtendedRiemannHypothesis.lean` (Statement 1 of the 41 files):
for every number field `F`, `(s - 1) * NumberField.dedekindZeta F s` extends to an entire function
`Z : ℂ → ℂ` whose zeros in `0 < s.re` lie on `s.re = 1 / 2`. -/
def AlpogeExtendedRiemannHypothesisStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

/-! ## Partner-residue progression filter on `(ZMod q)ˣ` -/

/-- The involution `-1` in `Rˣ` as an explicit unit. -/
def negOneUnit (R : Type*) [CommRing R] : Rˣ :=
  ⟨-1, -1, by ring, by ring⟩

/-- Canonical reduction homomorphism `(ZMod q)ˣ →* (ZMod Q)ˣ` when `Q ∣ q`. -/
def unitModHom {Q q : ℕ} (hQq : Q ∣ q) : (ZMod q)ˣ →* (ZMod Q)ˣ :=
  Units.map (ZMod.castHom hQq (ZMod Q)).toMonoidHom

theorem unitModHom_negOneUnit {Q q : ℕ} (hQq : Q ∣ q) :
    unitModHom hQq (negOneUnit (ZMod q)) = negOneUnit (ZMod Q) := by
  apply Units.ext
  change ZMod.castHom hQq (ZMod Q) (-1) = -1
  rw [map_neg, map_one]

theorem negOneUnit_sq (R : Type*) [CommRing R] :
    negOneUnit R * negOneUnit R = 1 := by
  apply Units.ext
  simp [negOneUnit]

/-- The special primary residue set `Φ_a = {τ ∈ (ZMod q)ˣ : τ ≡ 1 (mod Q)}`. -/
def phiA {Q q : ℕ} [NeZero q] (hQq : Q ∣ q) : Finset (ZMod q)ˣ :=
  Finset.univ.filter (fun τ => unitModHom hQq τ = 1)

/-- **Partner-Residue Hit-Count Dichotomy (`rh-outline.tex` §10, Proof of Proposition 10.2)**:
for any `Q ∣ q`, any subset `PhiB ⊆ {σ ∈ (ZMod q)ˣ : σ ≡ -1 (mod Q)}`, and any unit `u ∈ (ZMod q)ˣ`,
the number of `τ ∈ phiA hQq` whose partner `(-1) * u * τ` lies in `PhiB` equals `PhiB.card` if
`unitModHom hQq u = 1`, and `0` otherwise. -/
theorem partner_residue_hit_count_dichotomy {Q q : ℕ} [NeZero q] (hQq : Q ∣ q)
    {PhiB : Finset (ZMod q)ˣ} (hPhiB : ∀ σ ∈ PhiB, unitModHom hQq σ = negOneUnit (ZMod Q))
    (u : (ZMod q)ˣ) :
    ((phiA hQq).filter (fun τ => negOneUnit (ZMod q) * u * τ ∈ PhiB)).card =
      if unitModHom hQq u = 1 then PhiB.card else 0 := by
  set εq := negOneUnit (ZMod q)
  set εQ := negOneUnit (ZMod Q)
  split_ifs with hu1
  · symm
    refine Finset.card_bij (fun σ _ => (εq * u)⁻¹ * σ)
      (fun σ hσ => ?_) (fun σ₁ _ σ₂ _ h => ?_) (fun τ hτ => ?_)
    · rw [Finset.mem_filter]
      have hmul : εq * u * ((εq * u)⁻¹ * σ) = σ := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      refine ⟨?_, by rwa [hmul]⟩
      rw [phiA, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, map_inv, map_mul, unitModHom_negOneUnit hQq, hu1, mul_one, hPhiB σ hσ,
        inv_mul_cancel]
    · exact mul_left_cancel h
    · obtain ⟨_, hmemB⟩ := Finset.mem_filter.mp hτ
      refine ⟨εq * u * τ, hmemB, ?_⟩
      rw [← mul_assoc, inv_mul_cancel, one_mul]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ hτ hmemB
    have hτ1 : unitModHom hQq τ = 1 := (Finset.mem_filter.mp hτ).2
    have hσ : unitModHom hQq (εq * u * τ) = εQ := hPhiB _ hmemB
    rw [map_mul, map_mul, unitModHom_negOneUnit hQq, hτ1, mul_one] at hσ
    have hu_eq : unitModHom hQq u = 1 := by
      have hmul := congrArg (εQ * ·) hσ
      rw [← mul_assoc, negOneUnit_sq, one_mul] at hmul
      exact hmul
    exact hu1 hu_eq

/-- When `q` and `Q` have the same prime factors (`∀ p, Nat.Prime p → p ∣ q → p ∣ Q`), the
reduction homomorphism `(ZMod q)ˣ →* (ZMod Q)ˣ` is surjective and
`Fintype.card (ZMod q)ˣ = (phiA hQq).card * Fintype.card (ZMod Q)ˣ` (`f = A₀ φ(Q)`). -/
theorem totient_eq_phiA_card_mul_totient {Q q : ℕ} [NeZero Q] [NeZero q] (hQq : Q ∣ q)
    (hrad : ∀ p : ℕ, Nat.Prime p → p ∣ q → p ∣ Q) :
    Function.Surjective (unitModHom hQq) ∧
      Fintype.card (ZMod q)ˣ = (phiA hQq).card * Fintype.card (ZMod Q)ˣ ∧
      1 ≤ (phiA hQq).card := by
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hsurj : Function.Surjective (unitModHom hQq) := by
    intro v
    let a : ℕ := (v : ZMod Q).val
    have hcopQ : Nat.Coprime a Q := ZMod.val_coe_unit_coprime v
    have hcopq : Nat.Coprime a q := by
      refine Nat.coprime_of_dvd' fun p hp hpa hpq => ?_
      have hpQ : p ∣ Q := hrad p hp hpq
      exact hcopQ ▸ Nat.dvd_gcd hpa hpQ
    let u : (ZMod q)ˣ := ZMod.unitOfCoprime a hcopq
    refine ⟨u, ?_⟩
    apply Units.ext
    change ZMod.castHom hQq (ZMod Q) (u : ZMod q) = (v : ZMod Q)
    rw [ZMod.coe_unitOfCoprime, map_natCast, ZMod.natCast_zmod_val]
  refine ⟨hsurj, ?_, ?_⟩
  · have hpart :
        Fintype.card (ZMod q)ˣ =
          ∑ v : (ZMod Q)ˣ, (Finset.univ.filter (fun u : (ZMod q)ˣ => unitModHom hQq u = v)).card := by
      simpa using (Finset.card_eq_sum_card_image (unitModHom hQq) Finset.univ).trans
        (by
          have himg : Finset.univ.image (unitModHom hQq) = Finset.univ :=
            Finset.eq_univ_of_forall fun v => by
              obtain ⟨u, rfl⟩ := hsurj v
              exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
          rw [himg])
    rw [hpart]
    have hfiber :
        ∀ v : (ZMod Q)ˣ,
          (Finset.univ.filter (fun u : (ZMod q)ˣ => unitModHom hQq u = v)).card =
            (phiA hQq).card := by
      intro v
      obtain ⟨u₀, rfl⟩ := hsurj v
      symm
      refine Finset.card_bij (fun τ _ => u₀ * τ)
        (fun τ hτ => ?_) (fun _ _ _ _ h => mul_left_cancel h) (fun u hu => ?_)
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, (Finset.mem_filter.mp hτ).2, mul_one]
      · refine ⟨u₀⁻¹ * u, ?_, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
        rw [phiA, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, map_inv, (Finset.mem_filter.mp hu).2, inv_mul_cancel]
    simp [hfiber, mul_comm]
  · refine Finset.card_pos.mpr ⟨1, ?_⟩
    simp [phiA]

/-! ## Alpöge's exact two-scale ramp identity (`rh-outline.tex` §10, Lemma 10.1 & Proposition 10.2) -/

/-- Non-negative ramp `u_+ = max u 0`. -/
def posPart (u : ℝ) : ℝ :=
  max u 0

/-- Smoothed progression sum `S(w, Q, N, y) = ∑_{1 ≤ n ≤ N, n ≤ y, n % Q = 1} w(n) (1/n - 1/y)`. -/
noncomputable def smoothedProgressionSum (w : ℕ → ℝ) (Q N : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ y ∧ n % Q = 1),
    w n * (1 / (n : ℝ) - 1 / y)

/-- Smoothed full sum `S₁(w, N, y) = ∑_{1 ≤ n ≤ N, n ≤ y} w(n) (1/n - 1/y)`. -/
noncomputable def smoothedFullSum (w : ℕ → ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ y),
    w n * (1 / (n : ℝ) - 1 / y)

/-- Two-level partner-cutoff weight `κ(σ) = a / x` for `σ ∈ PhiB` and `a / x₁` otherwise. -/
noncomputable def kappaWeight {q : ℕ} (PhiB : Finset (ZMod q)ˣ) (a x x₁ : ℝ)
    (σ : (ZMod q)ˣ) : ℝ :=
  if σ ∈ PhiB then a / x else a / x₁

/-- Guaranteed divisibility ramp sum `s_fin(a, τ)` at coordinate `τ ∈ (ZMod q)ˣ`. -/
noncomputable def sFinRamp {q : ℕ} (w : ℕ → ℝ) (PhiB : Finset (ZMod q)ˣ) (N : ℕ)
    (a x x₁ : ℝ) (τ : (ZMod q)ˣ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    if h : Nat.Coprime n q then
      w n * posPart (a / (n : ℝ) -
        kappaWeight PhiB a x x₁ (negOneUnit (ZMod q) * ZMod.unitOfCoprime n h * τ))
    else 0

/-- Average size allowance `s_main = a * (log a - (1 / φ(q)) ∑_σ log κ(σ) + c₁)`. -/
noncomputable def sMainAllowance {q : ℕ} [NeZero q] (PhiB : Finset (ZMod q)ˣ)
    (a x x₁ c₁ : ℝ) : ℝ :=
  a * (Real.log a -
    (1 / (Fintype.card (ZMod q)ˣ : ℝ)) *
      (∑ σ : (ZMod q)ˣ, Real.log (kappaWeight PhiB a x x₁ σ)) + c₁)

/-- Remainder `R(y) = S(w, Q, N, y) - log y / φ(Q) - c_d`. -/
noncomputable def progressionRemainder (w : ℕ → ℝ) (Q N : ℕ) [NeZero Q] (c_d y : ℝ) : ℝ :=
  smoothedProgressionSum w Q N y - Real.log y / (Fintype.card (ZMod Q)ˣ : ℝ) - c_d

/-- Unconstrained remainder `R₁(y) = S₁(w, N, y) - log y - c₁`. -/
noncomputable def fullRemainder (w : ℕ → ℝ) (N : ℕ) (c₁ y : ℝ) : ℝ :=
  smoothedFullSum w N y - Real.log y - c₁

private lemma posPart_div_eq {a y : ℝ} {n : ℕ} (ha : 0 < a) (hy : 0 < y) (hn : 1 ≤ n) :
    posPart (a / (n : ℝ) - a / y) =
      if (n : ℝ) ≤ y then a * (1 / (n : ℝ) - 1 / y) else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold posPart
  split_ifs with hle
  · have hge : 0 ≤ a / (n : ℝ) - a / y := by
      have h1 : 1 / y ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hle
      have h2 : a * (1 / y) ≤ a * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h1 ha.le
      linarith [div_eq_mul_one_div a y, div_eq_mul_one_div a (n : ℝ)]
    rw [max_eq_left hge]
    ring
  · push Not at hle
    have hlt : a / (n : ℝ) - a / y ≤ 0 := by
      have h1 : 1 / (n : ℝ) ≤ 1 / y := one_div_le_one_div_of_le hy hle.le
      have h2 : a * (1 / (n : ℝ)) ≤ a * (1 / y) := mul_le_mul_of_nonneg_left h1 ha.le
      linarith [div_eq_mul_one_div a y, div_eq_mul_one_div a (n : ℝ)]
    exact max_eq_right hlt

private lemma unitModHom_unitOfCoprime_eq_one_iff {Q q n : ℕ} (hQ2 : 2 ≤ Q) (hQq : Q ∣ q)
    (hcop : Nat.Coprime n q) :
    unitModHom hQq (ZMod.unitOfCoprime n hcop) = 1 ↔ n % Q = 1 := by
  constructor
  · intro h1
    have hval := congrArg Units.val h1
    change ZMod.castHom hQq (ZMod Q) (ZMod.unitOfCoprime n hcop : ZMod q) = (1 : ZMod Q) at hval
    rw [ZMod.coe_unitOfCoprime, map_natCast] at hval
    have hmod := (ZMod.natCast_eq_natCast_iff n 1 Q).mp (by simpa using hval)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < Q)] at hmod
  · intro hmod
    apply Units.ext
    change ZMod.castHom hQq (ZMod Q) (ZMod.unitOfCoprime n hcop : ZMod q) = (1 : ZMod Q)
    rw [ZMod.coe_unitOfCoprime, map_natCast]
    have hmeq : n ≡ 1 [MOD Q] := by
      rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt (by omega : 1 < Q)]
    simpa using (ZMod.natCast_eq_natCast_iff n 1 Q).mpr hmeq

/-- **Alpöge's Exact Two-Scale Ramp Identity (`rh-outline.tex` Proposition 10.2)**:
for any `Q ≥ 2`, `Q ∣ q` with the same prime factors (`hrad`), subset
`PhiB ⊆ {σ ∈ (ZMod q)ˣ : σ ≡ -1 (mod Q)}`, scales `0 < a, x, x₁`, constants `c_d, c₁ ∈ ℝ`, and
weight `w : ℕ → ℝ` vanishing on integers not coprime to `q`,
`∑ τ ∈ phiA hQq, (sFinRamp w PhiB N a x x₁ τ - sMainAllowance PhiB a x x₁ c₁)`
equals `a * (PhiB.card * (R(x) - R(x₁)) + (phiA hQq).card * R₁(x₁))`. -/
theorem alpoge_two_scale_ramp_identity {Q q N : ℕ} [NeZero Q] [NeZero q]
    (hQ2 : 2 ≤ Q) (hQq : Q ∣ q)
    (hrad : ∀ p : ℕ, Nat.Prime p → p ∣ q → p ∣ Q)
    {PhiB : Finset (ZMod q)ˣ}
    (hPhiB : ∀ σ ∈ PhiB, unitModHom hQq σ = negOneUnit (ZMod Q))
    {w : ℕ → ℝ} (hw_cop : ∀ n ∈ Finset.Icc 1 N, ¬ Nat.Coprime n q → w n = 0)
    {a x x₁ : ℝ} (ha : 0 < a) (hx : 0 < x) (hx₁ : 0 < x₁) (c_d c₁ : ℝ) :
    (∑ τ ∈ phiA hQq,
        (sFinRamp w PhiB N a x x₁ τ - sMainAllowance PhiB a x x₁ c₁)) =
      a * ((PhiB.card : ℝ) *
            (progressionRemainder w Q N c_d x - progressionRemainder w Q N c_d x₁) +
          ((phiA hQq).card : ℝ) * fullRemainder w N c₁ x₁) := by
  obtain ⟨_, hcard_q, hA0_pos⟩ := totient_eq_phiA_card_mul_totient hQq hrad
  set A₀ : ℝ := ((phiA hQq).card : ℝ)
  set B₀ : ℝ := (PhiB.card : ℝ)
  set φQ : ℝ := (Fintype.card (ZMod Q)ˣ : ℝ)
  set f : ℝ := (Fintype.card (ZMod q)ˣ : ℝ)
  have hf_eq : f = A₀ * φQ := by
    dsimp [f, A₀, φQ]
    exact_mod_cast hcard_q
  have hA0_ne : A₀ ≠ 0 := by
    dsimp [A₀]; exact Nat.cast_ne_zero.mpr (by omega)
  have hφQ_pos : 0 < Fintype.card (ZMod Q)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
  have hφQ_ne : φQ ≠ 0 := by
    dsimp [φQ]; exact Nat.cast_ne_zero.mpr hφQ_pos.ne'
  have hf_ne : f ≠ 0 := by rw [hf_eq]; exact mul_ne_zero hA0_ne hφQ_ne
  -- Step 1: evaluate `∑ τ ∈ phiA hQq, sFinRamp w PhiB N a x x₁ τ` by swapping the finite sums:
  have hsfin_sum :
      (∑ τ ∈ phiA hQq, sFinRamp w PhiB N a x x₁ τ) =
        a * (A₀ * smoothedFullSum w N x₁ +
          B₀ * (smoothedProgressionSum w Q N x - smoothedProgressionSum w Q N x₁)) := by
    unfold sFinRamp
    rw [Finset.sum_comm]
    have hper_n :
        ∀ n ∈ Finset.Icc 1 N,
          (∑ τ ∈ phiA hQq,
            if h : Nat.Coprime n q then
              w n * posPart (a / (n : ℝ) -
                kappaWeight PhiB a x x₁ (negOneUnit (ZMod q) * ZMod.unitOfCoprime n h * τ))
            else 0) =
            A₀ * (if (n : ℝ) ≤ x₁ then w n * (a * (1 / (n : ℝ) - 1 / x₁)) else 0) +
              B₀ * ((if (n : ℝ) ≤ x ∧ n % Q = 1 then w n * (a * (1 / (n : ℝ) - 1 / x)) else 0) -
                (if (n : ℝ) ≤ x₁ ∧ n % Q = 1 then w n * (a * (1 / (n : ℝ) - 1 / x₁)) else 0)) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases hcop : Nat.Coprime n q
      · set u : (ZMod q)ˣ := ZMod.unitOfCoprime n hcop
        have hpull :
            (∑ τ ∈ phiA hQq,
              if h : Nat.Coprime n q then
                w n * posPart (a / (n : ℝ) -
                  kappaWeight PhiB a x x₁ (negOneUnit (ZMod q) * ZMod.unitOfCoprime n h * τ))
              else 0) =
              w n * ∑ τ ∈ phiA hQq,
                posPart (a / (n : ℝ) -
                  kappaWeight PhiB a x x₁ (negOneUnit (ZMod q) * u * τ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => ?_
          split_ifs
          rfl
        rw [hpull]
        set S_hit := (phiA hQq).filter (fun τ => negOneUnit (ZMod q) * u * τ ∈ PhiB)
        have hpart := (Finset.sum_filter_add_sum_filter_not (phiA hQq)
          (fun τ => negOneUnit (ZMod q) * u * τ ∈ PhiB)
          (fun τ => posPart (a / (n : ℝ) - kappaWeight PhiB a x x₁ (negOneUnit (ZMod q) * u * τ)))).symm
        rw [hpart]
        have hhit_sum :
            ∑ τ ∈ S_hit,
                posPart (a / (n : ℝ) - kappaWeight PhiB a x x₁ (negOneUnit (ZMod q) * u * τ)) =
              (S_hit.card : ℝ) * posPart (a / (n : ℝ) - a / x) := by
          calc ∑ τ ∈ S_hit,
                posPart (a / (n : ℝ) - kappaWeight PhiB a x x₁ (negOneUnit (ZMod q) * u * τ))
              = ∑ _ ∈ S_hit, posPart (a / (n : ℝ) - a / x) := by
                  refine Finset.sum_congr rfl fun τ hτ => ?_
                  have hm : negOneUnit (ZMod q) * u * τ ∈ PhiB := (Finset.mem_filter.mp hτ).2
                  simp [kappaWeight, hm]
            _ = (S_hit.card : ℝ) * posPart (a / (n : ℝ) - a / x) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        have hmiss_sum :
            ∑ τ ∈ (phiA hQq).filter (fun τ => ¬ negOneUnit (ZMod q) * u * τ ∈ PhiB),
                posPart (a / (n : ℝ) - kappaWeight PhiB a x x₁ (negOneUnit (ZMod q) * u * τ)) =
              (((phiA hQq).card - S_hit.card : ℕ) : ℝ) * posPart (a / (n : ℝ) - a / x₁) := by
          have hcard_compl :
              ((phiA hQq).filter (fun τ => ¬ negOneUnit (ZMod q) * u * τ ∈ PhiB)).card =
                (phiA hQq).card - S_hit.card := by
            have hadd := Finset.sum_filter_add_sum_filter_not (phiA hQq)
              (fun τ => negOneUnit (ZMod q) * u * τ ∈ PhiB) (fun _ => (1 : ℕ))
            simp only [Finset.sum_const, smul_eq_mul, mul_one] at hadd
            dsimp [S_hit] at *
            omega
          calc ∑ τ ∈ (phiA hQq).filter (fun τ => ¬ negOneUnit (ZMod q) * u * τ ∈ PhiB),
                posPart (a / (n : ℝ) - kappaWeight PhiB a x x₁ (negOneUnit (ZMod q) * u * τ))
              = ∑ _ ∈ (phiA hQq).filter (fun τ => ¬ negOneUnit (ZMod q) * u * τ ∈ PhiB),
                  posPart (a / (n : ℝ) - a / x₁) := by
                  refine Finset.sum_congr rfl fun τ hτ => ?_
                  have hm : ¬ negOneUnit (ZMod q) * u * τ ∈ PhiB := (Finset.mem_filter.mp hτ).2
                  simp [kappaWeight, hm]
            _ = (((phiA hQq).card - S_hit.card : ℕ) : ℝ) * posPart (a / (n : ℝ) - a / x₁) := by
                  rw [Finset.sum_const, hcard_compl, nsmul_eq_mul]
        have hS_le : S_hit.card ≤ (phiA hQq).card := Finset.card_filter_le _ _
        rw [hhit_sum, hmiss_sum, Nat.cast_sub hS_le]
        have hdich : S_hit.card = if n % Q = 1 then PhiB.card else 0 := by
          have h0 := partner_residue_hit_count_dichotomy hQq hPhiB u
          have hiff := unitModHom_unitOfCoprime_eq_one_iff hQ2 hQq hcop
          dsimp [S_hit, u] at h0 ⊢
          rw [h0]
          by_cases hm : n % Q = 1
          · have hu1 : unitModHom hQq (ZMod.unitOfCoprime n hcop) = 1 := hiff.mpr hm
            simp [hm, hu1]
          · have hu1 : unitModHom hQq (ZMod.unitOfCoprime n hcop) ≠ 1 := fun h => hm (hiff.mp h)
            simp [hm, hu1]
        rw [hdich, posPart_div_eq ha hx hn1, posPart_div_eq ha hx₁ hn1]
        by_cases hmod1 : n % Q = 1 <;> by_cases hlex : (n : ℝ) ≤ x <;> by_cases hlex1 : (n : ℝ) ≤ x₁ <;>
          simp only [hmod1, hlex, hlex1, and_self, and_false, false_and, ↓reduceIte] <;>
          dsimp only [A₀, B₀] <;> ring
      · have hw0 : w n = 0 := hw_cop n hn hcop
        have hlhs0 :
            (∑ τ ∈ phiA hQq,
              if h : Nat.Coprime n q then
                w n * posPart (a / (n : ℝ) -
                  kappaWeight PhiB a x x₁ (negOneUnit (ZMod q) * ZMod.unitOfCoprime n h * τ))
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun τ _ => ?_
          split_ifs
          rfl
        rw [hlhs0]
        by_cases hmod1 : n % Q = 1 <;> by_cases hlex : (n : ℝ) ≤ x <;> by_cases hlex1 : (n : ℝ) ≤ x₁ <;>
          simp only [hw0, zero_mul, hmod1, hlex, hlex1, and_self, and_false, false_and, ↓reduceIte] <;>
          ring
    rw [Finset.sum_congr rfl hper_n, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    have hfull :
        ∑ n ∈ Finset.Icc 1 N,
            (if (n : ℝ) ≤ x₁ then w n * (a * (1 / (n : ℝ) - 1 / x₁)) else 0) =
          a * smoothedFullSum w N x₁ := by
      unfold smoothedFullSum
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    have hprog : ∀ z : ℝ,
        ∑ n ∈ Finset.Icc 1 N,
            (if (n : ℝ) ≤ z ∧ n % Q = 1 then w n * (a * (1 / (n : ℝ) - 1 / z)) else 0) =
          a * smoothedProgressionSum w Q N z := by
      intro z
      unfold smoothedProgressionSum
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [hfull, hprog x, hprog x₁]
    ring
  -- Step 2: evaluate `A₀ * sMainAllowance PhiB a x x₁ c₁`:
  have hsmain_sum :
      A₀ * sMainAllowance PhiB a x x₁ c₁ =
        a * (A₀ * (Real.log x₁ + c₁) + B₀ * ((Real.log x - Real.log x₁) / φQ)) := by
    unfold sMainAllowance
    have hkappa_log :
        (∑ σ : (ZMod q)ˣ, Real.log (kappaWeight PhiB a x x₁ σ)) =
          f * (Real.log a - Real.log x₁) - B₀ * (Real.log x - Real.log x₁) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod q)ˣ)
        (fun σ => σ ∈ PhiB) (fun σ => Real.log (kappaWeight PhiB a x x₁ σ))).symm
      rw [hsplit]
      have hfilter_in : (Finset.univ.filter (fun σ : (ZMod q)ˣ => σ ∈ PhiB)) = PhiB := by
        ext σ; simp
      have hcard_out :
          (Finset.univ.filter (fun σ : (ZMod q)ˣ => ¬ σ ∈ PhiB)).card =
            Fintype.card (ZMod q)ˣ - PhiB.card := by
        have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod q)ˣ)
          (fun σ => σ ∈ PhiB) (fun _ => (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hadd
        rw [hfilter_in, Finset.card_univ] at hadd
        omega
      have hin_sum :
          ∑ σ ∈ PhiB, Real.log (kappaWeight PhiB a x x₁ σ) =
            B₀ * (Real.log a - Real.log x) := by
        calc ∑ σ ∈ PhiB, Real.log (kappaWeight PhiB a x x₁ σ)
            = ∑ _ ∈ PhiB, (Real.log a - Real.log x) := by
                refine Finset.sum_congr rfl fun σ hσ => ?_
                simp [kappaWeight, hσ, Real.log_div ha.ne' hx.ne']
          _ = B₀ * (Real.log a - Real.log x) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have hout_sum :
          ∑ σ ∈ Finset.univ.filter (fun σ : (ZMod q)ˣ => ¬ σ ∈ PhiB),
              Real.log (kappaWeight PhiB a x x₁ σ) =
            (f - B₀) * (Real.log a - Real.log x₁) := by
        calc ∑ σ ∈ Finset.univ.filter (fun σ : (ZMod q)ˣ => ¬ σ ∈ PhiB),
              Real.log (kappaWeight PhiB a x x₁ σ)
            = ∑ _ ∈ Finset.univ.filter (fun σ : (ZMod q)ˣ => ¬ σ ∈ PhiB),
                (Real.log a - Real.log x₁) := by
                refine Finset.sum_congr rfl fun σ hσ => ?_
                have hm : ¬ σ ∈ PhiB := (Finset.mem_filter.mp hσ).2
                simp [kappaWeight, hm, Real.log_div ha.ne' hx₁.ne']
          _ = (f - B₀) * (Real.log a - Real.log x₁) := by
                rw [Finset.sum_const, hcard_out, nsmul_eq_mul,
                  Nat.cast_sub (Finset.card_le_univ PhiB)]
      rw [hfilter_in, hin_sum, hout_sum]
      ring
    change A₀ * (a * (Real.log a - 1 / f * (∑ σ : (ZMod q)ˣ, Real.log (kappaWeight PhiB a x x₁ σ)) + c₁)) = _
    rw [hkappa_log, hf_eq]
    field_simp [hA0_ne, hφQ_ne]
    ring
  -- Step 3: combine Step 1 and Step 2:
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsfin_sum]
  change _ - A₀ * sMainAllowance PhiB a x x₁ c₁ = _
  rw [hsmain_sum]
  unfold progressionRemainder fullRemainder
  dsimp [φQ] at *
  ring

/-! ## `√x` theta-lift remainder deduction, AM-GM `x^(-1/2)` ceiling, and progression-`1` coherence -/

/-- **Remainder Bound from the Main Inequality (`rh-outline.tex` Lemma 11.1)**:
if `m * rem ≤ (A₀ * φQ) * a * L^5`, `rem = a * (B₀ * (Rx - Rx₁) + A₀ * R₁x₁)`, `0 ≤ A₀`, and
`A₀ ≤ B₀ * L` (`a, m, B₀ > 0`, `φQ, L ≥ 0`), then
`Rx ≤ φQ * L^6 / m + |Rx₁| + L * |R₁x₁|`. -/
theorem remainder_bound_from_main_inequality
    {a m A₀ B₀ φQ L Rx Rx₁ R₁x₁ rem : ℝ}
    (ha : 0 < a) (hm : 0 < m) (hA₀ : 0 ≤ A₀) (hB₀ : 0 < B₀) (hφQ : 0 ≤ φQ) (hL : 0 ≤ L)
    (hAB : A₀ ≤ B₀ * L)
    (hrem_eq : rem = a * (B₀ * (Rx - Rx₁) + A₀ * R₁x₁))
    (hmain : m * rem ≤ (A₀ * φQ) * a * L ^ 5) :
    Rx ≤ φQ * L ^ 6 / m + |Rx₁| + L * |R₁x₁| := by
  have hcancel_a : B₀ * (Rx - Rx₁) + A₀ * R₁x₁ ≤ A₀ * φQ * L ^ 5 / m := by
    have h1 : a * (m * (B₀ * (Rx - Rx₁) + A₀ * R₁x₁)) ≤ a * (A₀ * φQ * L ^ 5) := by
      rw [hrem_eq] at hmain
      linarith
    have h2 : m * (B₀ * (Rx - Rx₁) + A₀ * R₁x₁) ≤ A₀ * φQ * L ^ 5 :=
      le_of_mul_le_mul_left h1 ha
    exact (le_div_iff₀ hm).mpr (by linarith)
  have hterm1 : A₀ * φQ * L ^ 5 / m ≤ B₀ * (φQ * L ^ 6 / m) := by
    have hnum : A₀ * φQ * L ^ 5 ≤ B₀ * φQ * L ^ 6 := by
      have hpow5 : 0 ≤ φQ * L ^ 5 := mul_nonneg hφQ (pow_nonneg hL 5)
      calc A₀ * φQ * L ^ 5 = A₀ * (φQ * L ^ 5) := by ring
        _ ≤ (B₀ * L) * (φQ * L ^ 5) := mul_le_mul_of_nonneg_right hAB hpow5
        _ = B₀ * φQ * L ^ 6 := by ring
    calc A₀ * φQ * L ^ 5 / m ≤ B₀ * φQ * L ^ 6 / m := div_le_div_of_nonneg_right hnum hm.le
      _ = B₀ * (φQ * L ^ 6 / m) := by ring
  have hterm2 : -A₀ * R₁x₁ ≤ B₀ * (L * |R₁x₁|) := by
    have h1 : -R₁x₁ ≤ |R₁x₁| := neg_le_abs R₁x₁
    have h2 : A₀ * (-R₁x₁) ≤ A₀ * |R₁x₁| := mul_le_mul_of_nonneg_left h1 hA₀
    have h3 : A₀ * |R₁x₁| ≤ (B₀ * L) * |R₁x₁| :=
      mul_le_mul_of_nonneg_right hAB (abs_nonneg R₁x₁)
    linarith
  have hRx1 : Rx₁ ≤ |Rx₁| := le_abs_self Rx₁
  have hB_Rx : B₀ * Rx ≤ B₀ * (φQ * L ^ 6 / m + |Rx₁| + L * |R₁x₁|) := by
    have hB_rx1 : B₀ * Rx₁ ≤ B₀ * |Rx₁| := mul_le_mul_of_nonneg_left hRx1 hB₀.le
    linarith
  exact le_of_mul_le_mul_left hB_Rx hB₀

/-- **AM-GM `x^(-1/2)` Ceiling for Linear-Gain / Quadratic-Cost Theta-Lift Chains and
Single-Determinant Power Invariance (`rh-outline.tex` §11)**:
1. For any positive base cost `C₀ > 0`, quadratic lift-cost coefficient `C₂ > 0`, scale `x > 0`,
   and positive chain length `m > 0`,
   `2 * Real.sqrt (C₀ * C₂ / x) ≤ C₀ / m + C₂ * m / x`,
   with exact equality at `m = Real.sqrt (C₀ * x / C₂)`. Thus no choice of lift count `m(x) > 0`
   can surpass exponent `-1/2` from a linear-gain vs quadratic-cost budget.
2. Raising a single determinant (`m = 1`, error `E₁`) to the `m`-th power scales both divisibility
   and error by `m`, leaving the per-unit remainder bound `(m * E₁) / m = E₁` unchanged. -/
theorem theta_lift_am_gm_sqrt_barrier {C₀ C₂ x : ℝ} (hC₀ : 0 < C₀) (hC₂ : 0 < C₂) (hx : 0 < x) :
    (∀ {m : ℝ}, 0 < m → 2 * Real.sqrt (C₀ * C₂ / x) ≤ C₀ / m + C₂ * m / x) ∧
    (let m_opt := Real.sqrt (C₀ * x / C₂)
     0 < m_opt ∧ C₀ / m_opt + C₂ * m_opt / x = 2 * Real.sqrt (C₀ * C₂ / x)) ∧
    (∀ {m : ℝ} (E₁ : ℝ), m ≠ 0 → (m * E₁) / m = E₁) := by
  refine ⟨fun {m} hm => ?_, ?_, fun {m} E₁ hm => mul_div_cancel_left₀ E₁ hm⟩
  · set u := Real.sqrt (C₀ / m)
    set v := Real.sqrt (C₂ * m / x)
    have hu_sq : u ^ 2 = C₀ / m := Real.sq_sqrt (by positivity)
    have hv_sq : v ^ 2 = C₂ * m / x := Real.sq_sqrt (by positivity)
    have huv : u * v = Real.sqrt (C₀ * C₂ / x) := by
      dsimp [u, v]
      rw [← Real.sqrt_mul (by positivity)]
      refine congrArg Real.sqrt ?_
      field_simp [hm.ne', hx.ne']
    have hsq_nonneg : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
    nlinarith
  · dsimp only
    set m_opt := Real.sqrt (C₀ * x / C₂)
    have hm_pos : 0 < m_opt := Real.sqrt_pos.mpr (by positivity)
    refine ⟨hm_pos, ?_⟩
    have hm_sq : m_opt ^ 2 = C₀ * x / C₂ := Real.sq_sqrt (by positivity)
    have hmul_eq : m_opt * Real.sqrt (C₀ * C₂ / x) = C₀ := by
      dsimp [m_opt]
      rw [← Real.sqrt_mul (by positivity)]
      have hinside : (C₀ * x / C₂) * (C₀ * C₂ / x) = C₀ ^ 2 := by
        field_simp [hC₂.ne', hx.ne']
      rw [hinside, Real.sqrt_sq hC₀.le]
    have hterm_left : C₀ / m_opt = Real.sqrt (C₀ * C₂ / x) := by
      rw [div_eq_iff hm_pos.ne', mul_comm, hmul_eq]
    have hterm_right : C₂ * m_opt / x = Real.sqrt (C₀ * C₂ / x) := by
      apply mul_left_cancel₀ hm_pos.ne'
      calc m_opt * (C₂ * m_opt / x) = C₂ * m_opt ^ 2 / x := by ring
        _ = C₂ * (C₀ * x / C₂) / x := by rw [hm_sq]
        _ = C₀ := by field_simp [hC₂.ne', hx.ne']
        _ = m_opt * Real.sqrt (C₀ * C₂ / x) := hmul_eq.symm
    linarith

/-- **Progression-`1` Character Coherence vs Non-Identity Intra-Family Zero Cancellation
(`rh-outline.tex` §4, "No cancellation within a family")**:
1. For any finite character group `X` acting on a group `G` via `evalChar : X →* (G →* ℂˣ)`, at
   the identity class `r = 1` every character weight is `star (evalChar ψ 1) = 1`, so for any
   multiplicity profile `mult : X → ℕ` with `1 ≤ mult 1`, the weighted residue sum has real part
   `≥ 1` and can never vanish.
2. Conversely, at any element `r ∈ G` separated from `1` by at least one character `χ₀ ∈ X`
   (`evalChar χ₀ r ≠ 1`), the uniform multiplicity profile `mult ψ = 1` (`mult 1 = 1 ≥ 1`)
   produces exact intra-family cancellation `∑ ψ : X, star ((evalChar ψ r : ℂ)) = 0`.
3. Concretely, whenever `4 ∣ Q` (`1 ≤ Q`, e.g. `16 ∣ Q`), the partner residue class
   `negOneUnit (ZMod Q)` (`-1 mod Q`, hosting `PhiB`) is separated from `1` by `ZMod.χ₄`
   (`ZMod.χ₄ (-1 : ZMod Q).val = -1 ≠ 1`). -/
theorem progression_one_character_coherence_uniqueness :
    (∀ {X G : Type*} [CommGroup X] [Fintype X] [Group G]
      (evalChar : X →* (G →* ℂˣ)) (mult : X → ℕ),
      1 ≤ mult 1 →
      (1 : ℝ) ≤ (∑ ψ : X, star ((evalChar ψ 1 : ℂ)) * (mult ψ : ℂ)).re) ∧
    (∀ {X G : Type*} [CommGroup X] [Fintype X] [Group G]
      (evalChar : X →* (G →* ℂˣ)) (r : G) (χ₀ : X),
      evalChar χ₀ r ≠ 1 →
      (∑ ψ : X, star ((evalChar ψ r : ℂ)) * ((1 : ℕ) : ℂ)) = 0) ∧
    (∀ {Q : ℕ} [NeZero Q], 4 ∣ Q →
      ZMod.χ₄ ((negOneUnit (ZMod Q) : ZMod Q).val) = -1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X G _ _ _ evalChar mult hmult1
    have hsimp :
        (∑ ψ : X, star ((evalChar ψ 1 : ℂ)) * (mult ψ : ℂ)) =
          ((∑ ψ : X, mult ψ : ℕ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [map_one, Units.val_one, star_one, one_mul]
    rw [hsimp, Complex.natCast_re]
    have hle : mult 1 ≤ ∑ ψ : X, mult ψ :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (1 : X))
    exact_mod_cast le_trans hmult1 hle
  · intro X G _ _ _ evalChar r χ₀ hne1
    simp only [Nat.cast_one, mul_one]
    set S : ℂ := ∑ ψ : X, (evalChar ψ r : ℂ)
    have hshift : S = (evalChar χ₀ r : ℂ) * S := by
      dsimp [S]
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.mulLeft χ₀) (fun ψ : X => (evalChar ψ r : ℂ))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      change (evalChar (χ₀ * ψ) r : ℂ) = (evalChar χ₀ r : ℂ) * (evalChar ψ r : ℂ)
      rw [map_mul, MonoidHom.mul_apply, Units.val_mul]
    have hc_ne : (evalChar χ₀ r : ℂ) ≠ 1 := by
      intro h1
      exact hne1 (Units.ext (by simpa using h1))
    have hS0 : S = 0 := by
      have hsub : (1 - (evalChar χ₀ r : ℂ)) * S = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc_ne.symm)
    have hstar : (∑ ψ : X, star ((evalChar ψ r : ℂ))) = star S := by
      dsimp [S]
      exact (_root_.star_sum (s := Finset.univ) (f := fun ψ : X => (evalChar ψ r : ℂ))).symm
    rw [hstar, hS0, star_zero]
  · intro Q _ h4Q
    have hQ_pos : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
    rcases h4Q with ⟨k, rfl⟩
    have hk_pos : 1 ≤ k := by omega
    have hneg_val : ((negOneUnit (ZMod (4 * k)) : ZMod (4 * k))).val = 4 * k - 1 := by
      have hcast : (-1 : ZMod (4 * k)) = ((4 * k - 1 : ℕ) : ZMod (4 * k)) := by
        apply add_right_cancel (b := (1 : ZMod (4 * k)))
        rw [neg_add_cancel]
        have hsum : (4 * k - 1) + 1 = 4 * k := by omega
        calc (0 : ZMod (4 * k)) = ((4 * k : ℕ) : ZMod (4 * k)) := (ZMod.natCast_self (4 * k)).symm
          _ = (((4 * k - 1) + 1 : ℕ) : ZMod (4 * k)) := by rw [hsum]
          _ = ((4 * k - 1 : ℕ) : ZMod (4 * k)) + 1 := by push_cast; rfl
      change (-1 : ZMod (4 * k)).val = 4 * k - 1
      rw [hcast, ZMod.val_natCast_of_lt (by omega : 4 * k - 1 < 4 * k)]
    rw [hneg_val, ZMod.χ₄_nat_mod_four]
    have hmod4 : (4 * k - 1) % 4 = 3 := by
      have hw : 4 * k - 1 = 4 * (k - 1) + 3 := by omega
      rw [hw, Nat.mul_add_mod]
    rw [hmod4]
    decide

end TruthMines.ErhCmTwoScaleAndNonCmBarriers
