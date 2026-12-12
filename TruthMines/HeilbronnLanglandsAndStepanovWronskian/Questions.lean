import TruthMines.Frontier
import TruthMines.ArtinGRHStepanovBarriers.ExtendedRiemannToArtinCriticalLine
import TruthMines.HeilbronnLanglandsAndStepanovWronskian.LemniscateHankelWronskianExchange
import TruthMines.HeilbronnLanglandsAndStepanovWronskian.BinaryIcosahedralHeilbronnLanglands
import TruthMines.HeilbronnLanglandsAndStepanovWronskian.UnconditionalArtinZeroMultiplicityAndSimplicity

/-!
# Named Questions and Frontier for `HeilbronnLanglandsAndStepanovWronskian`

Registers the three settled theorem suites advancing Route C of Levent Alpöge's `L`-function
campaign (`ExtendedRiemannHypothesis.lean`, `ArtinHolomorphy.lean`, `DedekindConjecture.lean`):

1. **`LemniscateShiftedHankelClosedFormsAndSplitPlaceGramCapture`**:
   Dual-lattice CM differential exchange on the lemniscate curve `Y² = 1 - X⁴`, exact closed-form
   Hankel determinants at `a = 1` (`∏_{k<n} (4k)!(4k+1)!`) and `a = 5`
   (`(-1)^n ∏_{k<n} (4k+2)!(4k+3)!`, deriving Rubinstein's unproved `(A.10)` `a = 5, n = 8` prime
   factorization in `rh-outline.pdf`, Appendix A, p. 48), arbitrary-shift exact factorial GCD
   `gcd_{r ≥ 0} det X_{1 + 4r, n} = ∏_{k<n} (4k)!(4k+1)!`, and hypothesis-free split-prime
   (`p % 4 = 1`) quadratic-exponent Hankel and Gaussian–Fischer Gram baseline capture.
2. **`FooteGinsbergMurtyBinaryIcosahedralHeilbronnLanglandsClassification`**:
   Resolution of Foote, Ginsberg, and Murty (*Bull. Amer. Math. Soc.* **52** (2015), §11, p. 493)
   on the non-solvable binary icosahedral group `SL(2, 𝔽₅)` (`|G| = 120`): genuine `SL2F5` group
   isomorphism, perfectness and non-solvability, `81` Schur orthogonality relations over `ℤ[φ]`,
   solvable subgroup `SL(2, 3) ≤ SL(2, 5)` with no index-`2` subgroup, Frobenius induction
   `Ind_{SL(2,3)}^{SL(2,5)}(ψ₂) = η_{2a} + η_{2b} + η_{6f}`, exact degree-`2` classification of
   `Mon(SL(2, 5))^∨` (`7` vectors) vs. `HL(SL(2, 5))^∨` (`4` vectors, isolating
   `θ_{HL} = η_{6f} - η_{4f}` with unfaithful non-subgroup virtual kernel of size `25`), and sharp
   unconditional holomorphy of even 2D icosahedral Artin `L`-functions up to `ord_{s₀} ζ_E ≤ 3`.
3. **`BinaryIcosahedralUnconditionalZeroMultiplicitySubfieldBlindnessAndSimplicity`**:
   Exact sharp unconditional zero-multiplicity multipliers `[1, 3, 3, 4, 5, 2, 2, 2, 2]` on
   `Mon(SL(2, 5))^∨` vs. `[1, 3, 3, 4, 5, 2, 2, 4, 2]` on `HL(SL(2, 5))^∨` (`8` of `9` irreps
   achieving full degree `d_i` without Artin's conjecture) with cofactor non-vanishing at
   saturation, quantifier-complete Dedekind subfield blindness for **all** non-trivial subgroups
   `H : Subgroup SL2F5` (`H ≠ ⊥`), and unconditional zero-simplicity reduction across all `9`
   irreducible `SL(2, 5)` Artin `L`-functions.

Also registers the genuinely open frontier problem
`EvenBinaryIcosahedralArtinHolomorphyAndSimplicityConjecture` beyond the sharp `ord_{s₀} ζ_L = 4`
Heilbronn–Langlands cone barrier.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.HeilbronnLanglandsAndStepanovWronskian

open NumberField IsDedekindDomain
open TruthMines.ErhCmTwoScaleAndNonCmBarriers
open scoped BigOperators

/-! ## Settled questions -/

/-- Exact dual-factorial closed forms for the lemniscate CM differential evaluation Hankel matrices
at `a = 1` and `a = 5` (including Rubinstein's `(A.10)` `a = 5, n = 8` prime factorization),
arbitrary-shift universal factorial GCD `gcd_{r ≥ 0} det X_{1 + 4r, n} = ∏_{k<n} (4k)!(4k+1)!`,
Gaussian–Fischer Gram determinant factorization `(det G) ∏_j (w_j)! = (det X)^2`, and
hypothesis-free split-prime (`p % 4 = 1`) quadratic-exponent Hankel and Gram baseline capture
contrasting single-derivative orbit non-divisibility `¬ p ∣ A_{1 + m(p - 1)}`. -/
@[open_question, search_keys "ExtendedRiemannHypothesis" "StepanovMethod" "LemniscateHankel" "WronskianExchange"]
def LemniscateShiftedHankelClosedFormsAndSplitPlaceGramCapture : Prop :=
  (∀ n : ℕ,
    (lemniscateHankelMatrix 1 n).det = (universalHankelFactorialProd n : ℤ) ∧
    (lemniscateHankelMatrix 5 n).det =
      (-1 : ℤ) ^ n *
        ∏ k ∈ Finset.range n, (((4 * k + 2).factorial * (4 * k + 3).factorial : ℕ) : ℤ)) ∧
  ((lemniscateHankelMatrix 5 8).det =
    (2 : ℤ) ^ 216 * 3 ^ 109 * 5 ^ 51 * 7 ^ 31 * 11 ^ 17 * 13 ^ 14 *
      17 ^ 8 * 19 ^ 7 * 23 ^ 5 * 29 ^ 2 * 31) ∧
  (∀ n : ℕ,
    0 < universalHankelFactorialProd n ∧
    (∀ r : ℕ, (universalHankelFactorialProd n : ℤ) ∣
      (lemniscateHankelMatrix (1 + 4 * r) n).det) ∧
    (∀ d : ℤ, (∀ r : ℕ, d ∣ (lemniscateHankelMatrix (1 + 4 * r) n).det) →
      d ∣ (universalHankelFactorialProd n : ℤ))) ∧
  (∀ (a n : ℕ) (w : Fin n → ℕ),
    (lemniscateFischerGram a n w).det * (∏ j : Fin n, ((w j).factorial : ℚ)) =
      ((lemniscateHankelMatrix a n).det : ℚ) ^ 2) ∧
  (∀ {p : ℕ}, p.Prime → p % 4 = 1 →
    (∀ m : ℕ, ¬ (p : ℤ) ∣ lemniscateCoeff (1 + m * (p - 1))) ∧
    (∀ (r n : ℕ), p / 4 < n →
      ((p : ℤ) ^ (2 * (n - p / 4) - 1)) ∣ (lemniscateHankelMatrix (1 + 4 * r) n).det ∧
      ∀ w : Fin n → ℕ,
        ∃ q : ℤ,
          (lemniscateFischerGram (1 + 4 * r) n w).det *
              (∏ j : Fin n, ((w j).factorial : ℚ)) =
            ((p : ℚ) ^ (2 * (2 * (n - p / 4) - 1))) * (q : ℚ)))

theorem lemniscateShiftedHankelClosedFormsAndSplitPlaceGramCapture_proved :
    LemniscateShiftedHankelClosedFormsAndSplitPlaceGramCapture := by
  refine ⟨fun n => ⟨lemniscateHankelMatrix_a1_det n, lemniscateHankelMatrix_a5_det n⟩,
    lemniscateHankelMatrix_a5_n8_factorization,
    lemniscateHankelMatrix_shift_gcd_exact,
    lemniscateFischerGram_det_mul_factorials,
    fun hp hmod => lemniscate_split_prime_hankel_gram_capture hp hmod⟩

/-- Resolution of Foote–Ginsberg–Murty (*Bull. Amer. Math. Soc.* **52** (2015), §11, p. 493) on
`SL(2, 𝔽₅)`: concrete perfect non-solvable group `SL2F5 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)`
of order `120` with all `81` Schur orthogonality relations over `ℤ[φ]`, solvable binary tetrahedral
subgroup `sl2f3Subgroup` (`|SL(2, 3)| = 24`) having no index-`2` subgroup and satisfying
`Ind_{SL(2,3)}^{SL(2,5)}(ψ₂) = η_{2a} + η_{2b} + η_{6f}`, exact degree-`2` classification collapsing
the `7` Foote–Wales monomial vectors to `4` Heilbronn–Langlands vectors with unique non-character
survivor `θ_{HL} = η_{6f} - η_{4f}` (unfaithful non-subgroup virtual kernel of cardinality `25`),
and sharp unconditional holomorphy of even 2D icosahedral Artin `L`-functions up to
`ord_{s₀} ζ_E ≤ 3` (sharp at `ord_{s₀} ζ_E = 4`). -/
@[open_question, search_keys "ArtinHolomorphy" "HeilbronnCharacters" "FooteGinsbergMurty" "LanglandsTunnell" "SL2F5"]
def FooteGinsbergMurtyBinaryIcosahedralHeilbronnLanglandsClassification : Prop :=
  Nonempty (SL2F5 ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) ∧
  (Fintype.card SL2F5 = 120 ∧ commutator SL2F5 = ⊤ ∧ ¬ Group.IsSolvable SL2F5) ∧
  (∀ i j : Fin 9,
    (∑ g : SL2F5, sl2f5Irrep i g * sl2f5Irrep j g) =
      if i = j then (120 : GoldenInt) else 0) ∧
  (Group.IsSolvable sl2f3Subgroup ∧
    (¬ ∃ K : Subgroup SL2F5, K ≤ sl2f3Subgroup ∧ Nat.card K = 12) ∧
    ∀ i : Fin 9,
      (∑ h ∈ sl2f3Finset, (sl2f3Psi2Val h : GoldenInt) * sl2f5Irrep i h) =
        (24 : GoldenInt) * (hlExtraGenerator i : GoldenInt)) ∧
  (∀ n : Fin 9 → ℤ,
    ((InMonDualCone n ∧ virtDeg n = 2) ↔
      (n = deg2Char2Triv ∨ n = deg2Char2a ∨ n = deg2Char2b ∨
       n = thetaFW1 ∨ n = thetaFW2 ∨ n = thetaFW3 ∨ n = thetaHL)) ∧
    ((InHLDualCone n ∧ virtDeg n = 2) ↔
      (n = deg2Char2Triv ∨ n = deg2Char2a ∨ n = deg2Char2b ∨ n = thetaHL))) ∧
  (thetaHLVal 1 = 2 ∧
    (SL2F5.elemsList.filter (fun g => decide (thetaHLVal g = thetaHLVal 1))).length = 25 ∧
    ¬ (25 ∣ Fintype.card SL2F5)) ∧
  ((∀ n : Fin 9 → ℤ, InHLDualCone n → virtDeg n ≤ 3 → 0 ≤ n 5 ∧ 0 ≤ n 6) ∧
    (InHLDualCone thetaDeg4Sharp2a ∧ virtDeg thetaDeg4Sharp2a = 4 ∧ thetaDeg4Sharp2a 5 = -1) ∧
    (InHLDualCone thetaDeg4Sharp2b ∧ virtDeg thetaDeg4Sharp2b = 4 ∧ thetaDeg4Sharp2b 6 = -1))

theorem footeGinsbergMurtyBinaryIcosahedralHeilbronnLanglandsClassification_proved :
    FooteGinsbergMurtyBinaryIcosahedralHeilbronnLanglandsClassification := by
  refine ⟨⟨SL2F5.mulEquivMatrixSL2⟩,
    ⟨SL2F5.card_eq_120, SL2F5.commutator_eq_top, SL2F5.not_isSolvable_SL2F5⟩,
    sl2f5Irrep_schur_orthogonality,
    ⟨isSolvable_sl2f3Subgroup, sl2f3_no_index2_subgroup, frobenius_ind_sl2f3_psi2⟩,
    fun n => ⟨foote_wales_mon_deg2_classification n, foote_ginsberg_murty_hl_deg2_classification n⟩,
    thetaHL_virtual_kernel_unfaithful_and_not_subgroup,
    ⟨fun _ h hz => hl_icosahedral_2d_holomorphy_of_zeta_ord_le_3 h hz,
      ⟨hl_icosahedral_2d_sharp_at_ord4.1.1, hl_icosahedral_2d_sharp_at_ord4.1.2.1,
        hl_icosahedral_2d_sharp_at_ord4.1.2.2.2⟩,
      ⟨hl_icosahedral_2d_sharp_at_ord4.2.1, hl_icosahedral_2d_sharp_at_ord4.2.2.1,
        hl_icosahedral_2d_sharp_at_ord4.2.2.2.2⟩⟩⟩

open Classical in
/-- Sharp unconditional zero-multiplicity multipliers `[1, 3, 3, 4, 5, 2, 2, 2, 2]` on
`Mon(SL(2, 5))^∨` vs. `[1, 3, 3, 4, 5, 2, 2, 4, 2]` on `HL(SL(2, 5))^∨` (achieving full degree `d_i`
on `8` of the `9` irreducible representations of `SL(2, 5)` without Artin's conjecture) with
cofactor non-vanishing at full-degree saturation, quantifier-complete Dedekind subfield blindness
across **every** non-trivial subgroup `H : Subgroup SL2F5` (`H ≠ ⊥`), and unconditional
zero-simplicity reduction of all `9` irreducible `SL(2, 5)` Artin `L`-functions to simple zeros of
primitive `GL(1)` Hecke + solvable `GL(2)` `L`-functions. -/
@[open_question, search_keys "ArtinHolomorphy" "ZeroSimplicity" "DedekindConjecture" "HeilbronnCharacters" "SL2F5"]
def BinaryIcosahedralUnconditionalZeroMultiplicitySubfieldBlindnessAndSimplicity : Prop :=
  (∀ i : Fin 9,
    (∀ n : Fin 9 → ℤ, InMonDualCone n → monSharpMult i * n i ≤ virtDeg n) ∧
    (∃ n : Fin 9 → ℤ, InMonDualCone n ∧ (monSharpMult i + 1) * n i > virtDeg n) ∧
    (∀ n : Fin 9 → ℤ, InHLDualCone n → hlSharpMult i * n i ≤ virtDeg n) ∧
    (∃ n : Fin 9 → ℤ, InHLDualCone n ∧ (hlSharpMult i + 1) * n i > virtDeg n) ∧
    (i ≠ 8 → ∀ n : Fin 9 → ℤ, InHLDualCone n → (sl2f5IrrepDeg i : ℤ) * n i ≤ virtDeg n)) ∧
  (∀ n : Fin 9 → ℤ, InHLDualCone n →
    (2 * n 5 = oddZetaOrd n → n 6 = 0 ∧ n 7 = 0 ∧ n 8 = 0) ∧
    (2 * n 6 = oddZetaOrd n → n 5 = 0 ∧ n 7 = 0 ∧ n 8 = 0) ∧
    (4 * n 7 = oddZetaOrd n → n 8 = 0 ∧ n 5 + n 6 = 0 ∧ -n 7 ≤ n 5 ∧ n 5 ≤ n 7)) ∧
  (∀ H : Subgroup SL2F5, H ≠ ⊥ →
    (∑ h : H, sl2f5Irrep 5 h.1 = 0) ∧ (∑ h : H, sl2f5Irrep 6 h.1 = 0)) ∧
  ((∀ n : Fin 9 → ℤ, InMonDualCone n →
      (∀ k : Fin 13, k.1 ≠ 2 → k.1 ≠ 5 → k.1 ≠ 12 → charPairing n (monHilbertGen k) ≤ 1) →
      ∀ i : Fin 9, n i ≤ 1) ∧
    ((∀ k : Fin 13, ∃ n : Fin 9 → ℤ, InHLDualCone n ∧ charPairing n (monHilbertGen k) < n 1) ∧
      (∃ n : Fin 9 → ℤ, InHLDualCone n ∧ charPairing n hlExtraGenerator < n 1)) ∧
    (∀ n : Fin 9 → ℤ, HasSimpleMultiplicityFreeHLGenerators n →
      (∀ i : Fin 9, (i.1 ≤ 4 ∨ i.1 = 8) → 0 ≤ n i ∧ n i ≤ 1) ∧
      (n 8 = 0 → (∀ i : Fin 9, 0 ≤ n i ∧ n i ≤ 1) ∧ n 5 + n 6 + n 7 + n 8 ≤ 1)))

open Classical in
theorem binaryIcosahedralUnconditionalZeroMultiplicitySubfieldBlindnessAndSimplicity_proved :
    BinaryIcosahedralUnconditionalZeroMultiplicitySubfieldBlindnessAndSimplicity := by
  refine ⟨fun i => ?_, fun n h => ?_, dedekind_subfield_blindness_all_nontrivial_subgroups,
    ⟨fun _ hm hs => unconditional_all_nine_zero_simplicity_of_gl1_simple hm hs,
      ⟨no_single_hl_generator_dominates_eta3a.2.2.2.1,
        no_single_hl_generator_dominates_eta3a.2.2.2.2⟩,
      fun _ h => ⟨(hl_simple_zero_complete_classification h).1,
        (hl_simple_zero_complete_classification h).2.2.1⟩⟩⟩
  · exact ⟨(mon_sharp_zero_multiplicity_theorem i).1,
      (mon_sharp_zero_multiplicity_theorem i).2,
      (hl_sharp_zero_multiplicity_theorem i).1,
      (hl_sharp_zero_multiplicity_theorem i).2,
      fun hi _ h => hl_eight_of_nine_full_degree_unconditional i hi h⟩
  · rcases faithful_saturation_cofactor_rigidity h with ⟨r1, r2, r3, -⟩
    exact ⟨r1, r2, r3⟩

/-! ## Open conjecture -/

/-- **Even Binary Icosahedral Artin Holomorphy, Critical-Line, and Nonreal Zero-Simplicity
Conjecture (`Gal(L / ℚ) ≅ SL(2, 𝔽₅)`, `L` totally real)**:
for every totally real Galois extension `L / ℚ` (`∀ φ : L →+* ℂ, ∀ x : L, (φ x).im = 0`) with
`Nonempty ((L ≃ₐ[ℚ] L) ≃* SL2F5)` and every irreducible `2`-dimensional complex representation
`ρ : Representation ℂ (L ≃ₐ[ℚ] L) V` (`Module.finrank ℂ V = 2`), every family of local Artin Euler
factors `P v` of `ρ` admits an entire completion `f : ℂ → ℂ` on all of `ℂ` (including at points
`s₀` where `ord_{s₀} ζ_L(s) ≥ 4`, beyond the unconditional Heilbronn–Langlands threshold
`ord_{s₀} ζ_L(s) ≤ 3`) whose zeros in `0 < s.re` lie on `s.re = 1 / 2` and whose nonreal zeros
(`s.im ≠ 0`) in `0 < s.re` have multiplicity at most `1` (`analyticOrderNatAt f s ≤ 1`). -/
@[open_question, search_keys "ArtinHolomorphy" "ExtendedRiemannHypothesis" "EvenIcosahedral" "ZeroSimplicity" "SL2F5"]
def EvenBinaryIcosahedralArtinHolomorphyAndSimplicityConjecture : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
    (∀ φ : L →+* ℂ, ∀ x : L, (φ x).im = 0) →
    Nonempty ((L ≃ₐ[ℚ] L) ≃* SL2F5) →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V),
      Module.finrank ℂ V = 2 →
      (∀ W : Submodule ℂ V, (∀ g : L ≃ₐ[ℚ] L, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
      ∀ P : HeightOneSpectrum (𝓞 ℚ) → ℂ → ℂ,
        (∀ v : HeightOneSpectrum (𝓞 ℚ),
          TruthMines.ArtinGRHStepanovBarriers.IsEulerFactor ρ v (P v)) →
        ∃ f : ℂ → ℂ,
          Differentiable ℂ f ∧
          (∀ s : ℂ, 1 < s.re →
            HasProd
              (fun v : HeightOneSpectrum (𝓞 ℚ) =>
                (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
              (f s)) ∧
          (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
          (∀ s : ℂ, 0 < s.re → s.im ≠ 0 → analyticOrderNatAt f s ≤ 1)

end TruthMines.HeilbronnLanglandsAndStepanovWronskian
