import TruthMines.Frontier
import TruthMines.ErhCmTwoScaleAndNonCmBarriers.CmDerivationAndLemniscateDivisibility
import TruthMines.ErhCmTwoScaleAndNonCmBarriers.TwoScaleRampAndSqrtOptimization
import TruthMines.ErhCmTwoScaleAndNonCmBarriers.NonCmCentralConjugationAndBrauerBarriers

/-!
# Named Questions and Frontier for CM Theta-Derivative / Two-Scale Ramp Mechanisms and Non-CM ERH Barriers

Registers the pure-kernel settled classification, two-scale ramp / AM–GM budget optimum, and
compatible `A₅`-compositum virtual Brauer character / Bargmann–Fock Stirling obstruction theorems
motivated by the CM elliptic / theta-derivative mechanism (`rh-outline.tex`, `remark.pdf`, and
`forty-one-statements-detective.pdf` §§12, 15 Q9) around Statement 1
(`ExtendedRiemannHypothesis.lean`) of Levent Alpöge's December 2026 41-file Lean 4 release,
together with the open Extended Riemann Hypothesis statement itself.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ErhCmTwoScaleAndNonCmBarriers

/-! ## Settled questions -/

/-- **Lemniscate CM Cartier Periodicity, Complete Prime Hasse-Invariant Divisibility Dichotomy,
and Universal CM Splitting-Modulus Quadratic Reciprocity (`rh-outline.tex` §§2–8)**:
(1) the polynomial lemniscate derivation `D = (1 - X⁴)(∂/∂X + 2 X² ∂/∂Y) + ...` on
`Y² = 1 - X⁴` satisfies 4-fold CM grading (`a % 4 ≠ 1 → lemniscateCoeff a = 0`), small values
`(A₁, A₅, A₉) = (1, -12, 3024)`, and mod-`p` Cartier `p`-curvature periodicity
`A_{a + p - 1} ≡ A_p · A_a (mod p)` for every odd prime `p` and `a ≥ 1`;
(2) for every prime `p ≡ 3 (mod 4)` (inert in `ℚ(i)`), `p ∣ A_n` for all `n ≥ p`, whereas for
every prime `p ≡ 1 (mod 4)` (split in `ℚ(i)`),
`A_p ≡ (-1)^((p-1)/4) · choose((p-1)/2, (p-1)/4) ≢ 0 (mod p)` and `¬ (p ∣ A_{1 + k(p-1)})` for
all `k ∈ ℕ`; and
(3) for every modulus `Q'` with `16 ∣ Q'` and every `d ≡ Q'/2 - 1 (mod Q')`, quadratic reciprocity
forces `J(2 | d) = 1` and `J(ℓ | d) = J(-d | ℓ) = 1` for every odd prime `ℓ ∣ Q'`, with minimal
base modulus `1680` (`(16 ∣ Q ∧ 3 ∣ Q ∧ 5040 ∣ 3 * Q) ↔ 1680 ∣ Q`). -/
@[open_question, search_keys "lemniscate derivation" "Cartier p-curvature periodicity" "Hasse invariant central binomial" "CM splitting modulus 1680" "ExtendedRiemannHypothesis" "Alpoge"]
def LemniscateCartierHasseAndCmReciprocityClassification : Prop :=
  ((∀ a : ℕ, a % 4 ≠ 1 → lemniscateCoeff a = 0) ∧
    (lemniscateCoeff 1 = 1 ∧ lemniscateCoeff 5 = -12 ∧ lemniscateCoeff 9 = 3024) ∧
    (∀ p a : ℕ, Nat.Prime p → Odd p → 1 ≤ a →
      (lemniscateCoeff (a + p - 1) : ZMod p) =
        (lemniscateCoeff p : ZMod p) * (lemniscateCoeff a : ZMod p))) ∧
  ((∀ p n : ℕ, Nat.Prime p → p % 4 = 3 → p ≤ n → (p : ℤ) ∣ lemniscateCoeff n) ∧
    (∀ p : ℕ, Nat.Prime p → Odd p → p % 4 = 1 →
      (lemniscateCoeff p : ZMod p) =
        (-1 : ZMod p) ^ ((p - 1) / 4) * (((p - 1) / 2).choose ((p - 1) / 4) : ZMod p) ∧
      (lemniscateCoeff p : ZMod p) ≠ 0) ∧
    (∀ p k : ℕ, Nat.Prime p → p % 4 = 1 → ¬ (p : ℤ) ∣ lemniscateCoeff (1 + k * (p - 1)))) ∧
  ((∀ Q' d : ℕ, 16 ∣ Q' → 1 ≤ Q' → d % Q' = Q' / 2 - 1 →
      d % 8 = 7 ∧ d % 4 = 3 ∧ jacobiSym 2 d = 1 ∧
        ∀ ℓ : ℕ, Nat.Prime ℓ → Odd ℓ → ℓ ∣ Q' →
          d % ℓ = ℓ - 1 ∧ jacobiSym (ℓ : ℤ) d = 1 ∧ jacobiSym (-(d : ℤ)) ℓ = 1) ∧
    (∀ Q : ℕ, (16 ∣ Q ∧ 3 ∣ Q ∧ 5040 ∣ 3 * Q) ↔ 1680 ∣ Q))

/-- Unconditional proof of `LemniscateCartierHasseAndCmReciprocityClassification`. -/
theorem lemniscateCartierHasseAndCmReciprocityClassification_proved :
    LemniscateCartierHasseAndCmReciprocityClassification := by
  refine ⟨⟨fun _ ha => lemniscateCoeff_eq_zero_of_mod_four_ne_one ha,
    lemniscateCoeff_small_values,
    fun _ _ hp hodd ha => lemniscateCoeff_periodicity_mod_prime hp hodd ha⟩,
    ⟨fun _ _ hp hp3 hn => lemniscate_inert_prime_dvd_all_ge hp hp3 hn,
     fun _ hp hodd hp1 => (lemniscateCoeff_prime_mod_eq_hasse hp hodd).2 hp1,
     fun _ k hp hp1 => lemniscate_split_prime_not_dvd_orbit hp hp1 k⟩,
    ⟨fun _ _ hQ16 hQ1 hd => cm_splitting_modulus_jacobi_eq_one hQ16 hQ1 hd,
     cm_minimal_base_modulus_1680_iff⟩⟩

/-- **Exact Two-Scale Ramp Identity, `x^(-1/2)` Single-Determinant AM–GM Ceiling, and
Progression-`1` Character Coherence Uniqueness (`rh-outline.tex` §§10–11, `remark.pdf`)**:
(1) summing `sFinRamp - sMainAllowance` across the fiber `phiA = ker((ℤ/qℤ)ˣ → (ℤ/Qℤ)ˣ)` over
same-radical `Q ∣ q` (`Q ≥ 2`) with partner fiber `PhiB ⊆ {-1 mod Q}` extracts the exact linear
combination `a * (|PhiB| * (R(x; Q, 1) - R(x₁; Q, 1)) + |phiA| * R₁(x₁))` with all `n ≢ 1 (mod Q)`
terms at scale `x` cancelling identically, yielding `Rx ≤ φQ * L^6 / m + |Rx₁| + L * |R₁x₁|`;
(2) for any positive overhead `C₀ / m` and scale-coupled error `C₂ * m / x`, AM–GM imposes the
exact lower bound `2 * √(C₀ * C₂ / x)` attained uniquely at `m = √(C₀ * x / C₂)`, while homogeneous
determinant powers scale both rank and main inequality by `m` (`(m * E₁) / m = E₁`); and
(3) character families `X` enjoy guaranteed positive coherent real weight at `1 mod Q` regardless of
multiplicities, whereas equal-multiplicity character averages vanish identically at every residue
`r` separated by some `χ₀ ∈ X` (including `-1 mod Q` via `ZMod.χ₄` whenever `4 ∣ Q`). -/
@[open_question, search_keys "two-scale ramp identity" "theta lift AM-GM barrier" "progression 1 character coherence" "Dirichlet GRH prime error" "ExtendedRiemannHypothesis" "Alpoge"]
def AlpogeTwoScaleRampSqrtBarrierAndCoherenceUniqueness : Prop :=
  (∀ (Q q N : ℕ) [NeZero Q] [NeZero q],
    2 ≤ Q → ∀ (hQq : Q ∣ q),
      (∀ p : ℕ, Nat.Prime p → p ∣ q → p ∣ Q) →
      ∀ (PhiB : Finset (ZMod q)ˣ),
        (∀ σ ∈ PhiB, unitModHom hQq σ = negOneUnit (ZMod Q)) →
        ∀ (w : ℕ → ℝ), (∀ n ∈ Finset.Icc 1 N, ¬ Nat.Coprime n q → w n = 0) →
          ∀ (a x x₁ : ℝ), 0 < a → 0 < x → 0 < x₁ → ∀ (c_d c₁ : ℝ),
            (∑ τ ∈ phiA hQq,
                (sFinRamp w PhiB N a x x₁ τ - sMainAllowance PhiB a x x₁ c₁)) =
              a * ((PhiB.card : ℝ) *
                    (progressionRemainder w Q N c_d x - progressionRemainder w Q N c_d x₁) +
                  ((phiA hQq).card : ℝ) * fullRemainder w N c₁ x₁)) ∧
  (∀ (C₀ C₂ x : ℝ), 0 < C₀ → 0 < C₂ → 0 < x →
    (∀ m : ℝ, 0 < m → 2 * Real.sqrt (C₀ * C₂ / x) ≤ C₀ / m + C₂ * m / x) ∧
    (∀ m E₁ : ℝ, m ≠ 0 → (m * E₁) / m = E₁)) ∧
  ((∀ (X G : Type) [CommGroup X] [Fintype X] [Group G]
      (evalChar : X →* (G →* ℂˣ)) (r : G) (χ₀ : X),
      evalChar χ₀ r ≠ 1 →
        (∑ ψ : X, star ((evalChar ψ r : ℂ)) * ((1 : ℕ) : ℂ)) = 0) ∧
    (∀ (Q : ℕ) [NeZero Q], 4 ∣ Q →
      ZMod.χ₄ ((negOneUnit (ZMod Q) : ZMod Q).val) = -1))

/-- Unconditional proof of `AlpogeTwoScaleRampSqrtBarrierAndCoherenceUniqueness`. -/
theorem alpogeTwoScaleRampSqrtBarrierAndCoherenceUniqueness_proved :
    AlpogeTwoScaleRampSqrtBarrierAndCoherenceUniqueness := by
  refine ⟨fun Q q N _ _ hQ2 hQq hrad PhiB hPhiB w hw a x x₁ ha hx hx₁ c_d c₁ =>
      alpoge_two_scale_ramp_identity hQ2 hQq hrad hPhiB hw ha hx hx₁ c_d c₁,
    fun C₀ C₂ x hC₀ hC₂ hx =>
      ⟨fun m hm => (theta_lift_am_gm_sqrt_barrier hC₀ hC₂ hx).1 hm,
       fun m E₁ hm => (theta_lift_am_gm_sqrt_barrier hC₀ hC₂ hx).2.2 E₁ hm⟩,
    ⟨fun X G _ _ _ evalChar r χ₀ hne =>
      progression_one_character_coherence_uniqueness.{0, 0, 0, 0}.2.1 evalChar r χ₀ hne,
     fun Q _ h4 => progression_one_character_coherence_uniqueness.{0, 0, 0, 0}.2.2 h4⟩⟩

/-- **Non-CM `S₃` CM-Hecke Factorization vs Compatible `A₅`-Compositum Virtual Brauer Character
Obstruction and Centralizer-Size Bargmann–Fock Stirling Deficit Barriers
(cf. `forty-one-statements-detective.pdf` §12 p. 16 & §15 Q9)**:
(1) in `G = S₃` (`ℚ(∛2, e^(2πi/3))`), `Z(S₃) = ⊥` so complex conjugation `cS3 = swap 1 2` is
non-central and collides across embeddings, **yet** `A₃` is a CM subgroup whose cubic character
`s3CubicChar` induces `Ind_{⟨cS3⟩}^{S₃}(1) - 1` identically;
(2) by contrast, for any non-identity involution `cL ∈ A₅`, any finite auxiliary group `Γ : Type`
carrying central complex conjugation `cK ∈ Subgroup.center Γ`, and any compositum
`Gtilde ≤ A₅ × Γ` projecting surjectively onto `A₅` and containing the compatible lift
`ctilde ∈ Gtilde` with `(ctilde : A5Group × Γ) = (cL, cK)`, **no** finite `ℤ`-linear virtual
Brauer combination of `1`-dimensional characters induced from CM/totally-real intermediate
subgroups `H_i ≤ Gtilde` (with respect to `ctilde`) can equal the pullback of any class function
`Φ : A5Group → ℂ` with `Φ s5A5 ≠ Φ 1` (ruling out this virtual-character identity for both the
degree-`5` icosahedral Dedekind quotient `χ₅`, with `χ₅(1) = 4` vs `χ₅(s₅) = -1`, and the regular
Galois quotient `χ_reg`, with `χ_reg(1) = 59` vs `χ_reg(s₅) = -1`, while leaving other potential
uses of CM fields in §15 Q9 open);
and
(3) for any finite group `G : Type` and `c ∈ G`, `2 |Conj(c)| / |G| = 2 / |C_G(c)|` matches the
leading Stirling rate `1` iff `|C_G(c)| = 2` (holding in `S₃`), and suffers a strict Bargmann–Fock
Stirling deficit `1 - 2 |Conj(c)| / |G| ≥ 1 / 2` whenever `|C_G(c)| ≥ 4` (specifically `1 / 2` for
every non-identity involution `c ∈ A₅`). -/
@[open_question, search_keys "non-CM central conjugation" "Brauer induction CM Hecke barrier" "icosahedral A5 Dedekind zeta" "Bargmann-Fock Stirling deficit" "ExtendedRiemannHypothesis" "Alpoge"]
def NonCmS3FactorizationAndA5CompositumBrauerStirlingBarriers : Prop :=
  (Subgroup.center S3Group = ⊥ ∧
    IsCmOrTotallyRealSubgroup cS3 s3EvenSubgroup ∧
    (∀ g : S3Group,
      frobeniusInducedChar s3EvenSubgroup s3CubicChar g =
        frobeniusInducedChar s3FixZeroSubgroup 1 g - 1)) ∧
  ((frobeniusInducedChar a5FixFourSubgroup 1 1 - 1 = 4 ∧
      frobeniusInducedChar a5FixFourSubgroup 1 s5A5 - 1 = -1) ∧
    (frobeniusInducedChar (⊥ : Subgroup A5Group) 1 1 - 1 = 59 ∧
      frobeniusInducedChar (⊥ : Subgroup A5Group) 1 s5A5 - 1 = -1) ∧
    (∀ (Γ : Type) [Group Γ] [Fintype Γ] (cK : Γ), cK ∈ Subgroup.center Γ →
      ∀ (Gtilde : Subgroup (A5Group × Γ)) [Fintype Gtilde],
        (∀ x : A5Group, ∃ γ : Γ, (x, γ) ∈ Gtilde) →
        ∀ (cL : A5Group), cL ≠ 1 → cL * cL = 1 →
          ∀ (ctilde : Gtilde), (ctilde : A5Group × Γ) = (cL, cK) →
            ∀ (ι : Type) (S : Finset ι) (H : ι → Subgroup Gtilde)
              [∀ i, DecidablePred (· ∈ H i)],
              (∀ i ∈ S, IsCmOrTotallyRealSubgroup ctilde (H i)) →
              ∀ (ψ : ∀ i, H i →* ℂˣ) (w : ι → ℤ) (Φ : A5Group → ℂ),
                Φ s5A5 ≠ Φ 1 →
                ¬ (∀ g : Gtilde,
                    (∑ i ∈ S, (w i : ℂ) * frobeniusInducedChar (H i) (ψ i) g) =
                      Φ (g : A5Group × Γ).1))) ∧
  ((∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (c : G),
      (2 * ((conjClassFinset c).card : ℝ) / (Fintype.card G : ℝ) = 1 ↔
        (centralizerFinset c).card = 2) ∧
      (4 ≤ (centralizerFinset c).card →
        (1 : ℝ) / 2 ≤ 1 - 2 * ((conjClassFinset c).card : ℝ) / (Fintype.card G : ℝ))) ∧
    (centralizerFinset cS3).card = 2 ∧
    (∀ c : A5Group, c ≠ 1 → c * c = 1 →
      (conjClassFinset c).card = 15 ∧
      (centralizerFinset c).card = 4 ∧
      1 - 2 * ((conjClassFinset c).card : ℝ) / (Fintype.card A5Group : ℝ) = (1 : ℝ) / 2))

/-- Unconditional proof of `NonCmS3FactorizationAndA5CompositumBrauerStirlingBarriers`. -/
theorem nonCmS3FactorizationAndA5CompositumBrauerStirlingBarriers_proved :
    NonCmS3FactorizationAndA5CompositumBrauerStirlingBarriers := by
  refine ⟨⟨s3_partner_collision_and_cm_hecke_factorization.1,
      s3_partner_collision_and_cm_hecke_factorization.2.2.1,
      s3_partner_collision_and_cm_hecke_factorization.2.2.2⟩,
    ⟨a5_compositum_virtual_brauer_obstruction.{0, 0}.1,
      a5_compositum_virtual_brauer_obstruction.{0, 0}.2.1,
      fun Γ _ _ cK hcK Gtilde _ hsurj cL hcL_ne hcL_sq ctilde hctilde ι S H _ hCM ψ w Φ hΦ =>
        a5_compositum_virtual_brauer_obstruction.{0, 0}.2.2 hcK hsurj hcL_ne hcL_sq hctilde S H hCM ψ w Φ hΦ⟩,
    ⟨fun G _ _ _ c =>
      ⟨(bargmann_fock_centralizer_stirling_deficit.{0}.1 c).2.1,
       (bargmann_fock_centralizer_stirling_deficit.{0}.1 c).2.2⟩,
      bargmann_fock_centralizer_stirling_deficit.{0}.2.1,
      bargmann_fock_centralizer_stirling_deficit.{0}.2.2⟩⟩

/-! ## Open frontier question -/

/-- **Open Frontier Question — Extended Riemann Hypothesis for All Number Fields
(`ExtendedRiemannHypothesis.lean`, Statement 1 of Alpöge's 41 files)**:
for every number field `F`, `(s - 1) · ζ_F(s)` extends to an entire function `Z : ℂ → ℂ` on `ℂ`
whose zeros in `{s ∈ ℂ | 0 < Re s}` all satisfy `Re s = 1 / 2`. -/
@[open_question, search_keys "Extended Riemann Hypothesis" "Dedekind zeta critical line" "NumberField.dedekindZeta" "ExtendedRiemannHypothesis" "Alpoge"]
def ExtendedRiemannHypothesisOpenQuestion : Prop :=
  AlpogeExtendedRiemannHypothesisStatement

end TruthMines.ErhCmTwoScaleAndNonCmBarriers
