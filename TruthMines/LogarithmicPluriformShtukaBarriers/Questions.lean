/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.LogarithmicPluriformShtukaBarriers.ParshinDetDegreeAndLanger
import TruthMines.LogarithmicPluriformShtukaBarriers.LogarithmicPluriformLattice
import TruthMines.LogarithmicPluriformShtukaBarriers.ArchimedeanNarasimhanSimhaMass
import TruthMines.LogarithmicPluriformShtukaBarriers.ShtukaBarriersAndEquivalence

/-!
# Named Questions and Frontier for Logarithmic Pluriform, Formal-Disc, and Shtuka Height Barriers

This module registers the formally verified mechanisms, non-weakening $(1 + \varepsilon)$
equivalences, and structural barriers extracted from the curve, logarithmic-pluriform,
Narasimhan–Simha $L^{2/m}$ mass, formal-disc (`IsDisc` / `HeightLe`), and Parshin
determinant-degree interfaces in Levent Alpöge's December 2026 41-file Lean 4 statement
archive (`SharpMordellConjecture.lean`, `BogomolovMiyaokaYau.lean`, `AbcInequalityFields.lean`),
together with the remaining open Diophantine frontier questions on those interfaces.
-/

set_option autoImplicit false

namespace TruthMines.LogarithmicPluriformShtukaBarriers

open NumberField Height Module
open scoped ComplexOrder LaurentSeries Matrix Polynomial

/-! ## Settled questions -/

/-- **Parshin Special-Linear Wedge-Norm Gram Determinant Identity, Weight-One Archimedean
`GL_n(ℂ)` Covariance, and Langer Variational Orbifold BMY Identity (`BogomolovMiyaokaYau.lean`)**:
(1) at `m = 1`, the special-linear infimum `slWedgeNorm a G` over `SL_n(ℂ)` equals
`a^(n / 2) * sqrt (re (det G))` for every positive-definite Hermitian Gram matrix `G` (`n ≥ 1`);
(2) for every `m ≥ 1`, `generalWedgeNorm m` transforms with archimedean weight `1` (`‖det T‖^1`,
independent of `m`) under `GL_n(ℂ)` frame transformations; and
(3) Langer's variational orbifold Miyaoka–Yau functional on `[0, 1]` achieves exact infimum
`langerRho g s ≤ min (2g - 2) (3s)`. -/
@[open_question, search_keys "Bogomolov-Miyaoka-Yau" "Langer orbifold inequality" "Parshin determinant degree" "special-linear wedge norm" "Hadamard determinant inequality" "Alpoge"]
def ParshinWedgeNormAndLangerOrbifoldIdentity : Prop :=
  (∀ {n : ℕ}, 0 < n → ∀ {a : ℝ}, 0 ≤ a → ∀ {G : Matrix (Fin n) (Fin n) ℂ}, G.PosDef →
    slWedgeNorm a G = a ^ ((n : ℝ) / 2) * Real.sqrt (G.det).re) ∧
  (∀ {n m : ℕ}, 0 < n → 0 < m → ∀ (I : (Fin n → ℂ) → ℝ),
    (∀ c, 0 ≤ I c) →
    (∀ (z : ℂ) (c : Fin n → ℂ), I (z • c) = ‖z‖ ^ (2 / (m : ℝ)) * I c) →
    ∀ (T : Matrix (Fin n) (Fin n) ℂ), T.det ≠ 0 →
      generalWedgeNorm m (fun c => I (Tᵀ *ᵥ c)) = ‖T.det‖ * generalWedgeNorm m I) ∧
  (∀ {g : ℕ}, 1 ≤ g → ∀ {s : ℝ}, 0 < s →
    sInf (langerQuadratic g s '' Set.Icc (0 : ℝ) 1) = langerRho g s ∧
      langerRho g s ≤ min (2 * (g : ℝ) - 2) (3 * s))

/-- Unconditional formal proof of `ParshinWedgeNormAndLangerOrbifoldIdentity`. -/
theorem parshinWedgeNormAndLangerOrbifoldIdentity_proved :
    ParshinWedgeNormAndLangerOrbifoldIdentity :=
  ⟨fun {_} hn {_} ha {_} hG => slWedgeNorm_eq hn ha hG,
   fun {_ _} hn hm I hI_nn hI_hom T hT => generalWedgeNorm_comp_matrix hn hm I hI_nn hI_hom T hT,
   fun {_} hg {_} hs => ⟨sInf_langerQuadratic_eq_langerRho hg hs, langerRho_le_min hg hs⟩⟩

/-- **Unconditional Fixed-Coordinate Two-Sided Pluricanonical Height Sandwich on
`(P¹_F, {0, 1, ∞}, x)` (`t = X - x`, `IsLogarithmic` + Single-Coordinate `p1Mass`)**:
for every number field `F`, every `x ∈ F \ {0, 1}`, and every pluricanonical weight `m ≥ 3`,
the fixed-coordinate predicate `P1ThreePuncturesCanonicalLe x m` (in the affine parameter
`t = X - x`) holds at `(m : ℝ) * logHeight₁ x + [F : ℚ] * m * log 32` and implies
`((m : ℝ) - 3) * logHeight₁ x - [F : ℚ] * m * log (512 * m) ≤ h` for every valid bound `h`. -/
@[open_question, search_keys "logarithmic pluriform" "Narasimhan-Simha L^(2/m) norm" "Weil height sandwich" "projective line three punctures" "SharpMordellConjecture" "Alpoge"]
def ProjectiveLineLogarithmicPluriformHeightSandwich : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    ∀ m : ℕ, 3 ≤ m →
      P1ThreePuncturesCanonicalLe x m
        ((m : ℝ) * Height.logHeight₁ x + (Module.finrank ℚ F : ℝ) * (m : ℝ) * Real.log 32) ∧
      ∀ h : ℝ, P1ThreePuncturesCanonicalLe x m h →
        ((m : ℝ) - 3) * Height.logHeight₁ x -
          (Module.finrank ℚ F : ℝ) * (m : ℝ) * Real.log (512 * (m : ℝ)) ≤ h

/-- Unconditional formal proof of `ProjectiveLineLogarithmicPluriformHeightSandwich`. -/
theorem projectiveLineLogarithmicPluriformHeightSandwich_proved :
    ProjectiveLineLogarithmicPluriformHeightSandwich :=
  fun _ _ _ _ hx0 hx1 m hm =>
    ⟨p1ThreePunctures_upper_bound hx0 hx1 (by omega),
     fun _ hcan => p1ThreePunctures_lower_bound hx0 hx1 hm hcan⟩

/-- **Zero-Slope-Loss $(1 + \varepsilon)$ Equivalence Between Fixed-Coordinate
`AlpogeP1DivisorFormsAt` (`t = X - x` on `(P¹_F, {0, 1, ∞}, x)`) and the Number-Field $abc$
Conjecture (`AbcInequalityFields.lean`)**:
in every fixed degree `d ≥ 1`, the fixed-coordinate split three-pointed line predicate
`AlpogeP1DivisorFormsAt d` (using `P1ThreePuncturesCanonicalLe` in the fixed parameter `t = X - x`
with single affine coordinate integral `p1Mass`, rather than the released all-parameter
fiber-summed `CanonicalLe` of `SharpMordellConjecture.lean` lines 426–442) holds for all `ε > 0`
if and only if `AlpogeSharpAbcInequalityAt d` holds for all `ε > 0`. -/
@[open_question, search_keys "abc conjecture" "number field abc inequality" "DivisorFormsAt" "logarithmic pluriforms" "zero slope loss reduction" "Alpoge"]
def ProjectiveLineDivisorFormsAbcEquivalence : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ((∀ ε : ℝ, 0 < ε → ∃ B : ℝ, AlpogeP1DivisorFormsAt d ε B) ↔
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, AlpogeSharpAbcInequalityAt d ε C))

/-- Unconditional formal proof of `ProjectiveLineDivisorFormsAbcEquivalence`. -/
theorem projectiveLineDivisorFormsAbcEquivalence_proved :
    ProjectiveLineDivisorFormsAbcEquivalence :=
  fun _ hd => p1DivisorForms_allEps_iff_sharpAbc_allEps hd

/-- **Fixed-Coordinate Two-Puncture / Low-Weight Vacuity (`n = 2` and `m ≤ 2`) and Common-Line
`P1SingleLineCanonicalLe` Product-Formula Collapse Barriers (`SharpMordellConjecture.lean`)**:
(1) the fixed-coordinate two-puncture predicates `P1TwoPuncturesCanonicalLe x m h` (Laurent
monomials `c X^d`, `m ≥ 1`) and `P1TwoPuncturesLaurentCanonicalLe x m h` (general Laurent
polynomials `P(X) / X^k`, `m ≥ 1`, without claiming arbitrary-parameter `DivisorFormsAt 0 2`), as
well as `P1ThreePuncturesCanonicalLe x m h` (`1 ≤ m ≤ 2`), hold vacuously for every `h : ℝ`;
(2) at `m = 3`, every nonzero three-puncture presentation `P(z) / (z^{k₀} (z - 1)^{k₁})` in reduced
form (`P ≠ 0`, `k₀ = 0 ∨ P.eval 0 ≠ 0`, `k₁ = 0 ∨ P.eval 1 ≠ 0`) with finite archimedean `p1Mass`
satisfies `P.natDegree = 0 ∧ k₀ = 2 ∧ k₁ = 2` (a single archimedean line); and
(3) under the common-line hypothesis of `P1SingleLineCanonicalLe` — restricting all archimedean and
nonarchimedean places at weight `m ≥ 1` to share a single global rational $m$-form line `F · s₀` —
the height sum is bounded above by an `x`-independent constant `B₀` while
`logHeight₁ ((2 : F)^N) → +∞`. -/
@[open_question, search_keys "Narasimhan-Simha mass" "product formula collapse" "logarithmic pluriform barrier" "three punctures m = 3" "Alpoge"]
def LogarithmicPluriformSingleLineAndLowWeightBarriers : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
    ∀ m : ℕ, 0 < m → ∀ h : ℝ,
      P1TwoPuncturesCanonicalLe x m h ∧ P1TwoPuncturesLaurentCanonicalLe x m h) ∧
  (∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    ∀ m : ℕ, 0 < m → m ≤ 2 → ∀ h : ℝ, P1ThreePuncturesCanonicalLe x m h) ∧
  (∀ {k₀ k₁ : ℕ} {P : ℂ[X]}, P ≠ 0 →
    (k₀ = 0 ∨ P.eval 0 ≠ 0) → (k₁ = 0 ∨ P.eval 1 ≠ 0) →
    p1Mass 3 (fun z => P.eval z / (z ^ k₀ * (z - 1) ^ k₁)) < ⊤ →
    P.natDegree = 0 ∧ k₀ = 2 ∧ k₁ = 2) ∧
  (∀ (F : Type) [Field F] [NumberField F] {m : ℕ}, 0 < m →
    ∀ {s₀ : RatFunc F}, s₀ ≠ 0 →
    (∀ v : InfinitePlace F, 0 < p1Mass m (ratFuncComplexEval v.embedding s₀)) →
    (∀ v : InfinitePlace F, p1Mass m (ratFuncComplexEval v.embedding s₀) ≠ ⊤) →
    (∃ B₀ : ℝ, ∀ val_x : F, val_x ≠ 0 → P1SingleLineCanonicalLe s₀ val_x m B₀) ∧
      ∀ N : ℕ, (N : ℝ) * (Module.finrank ℚ F : ℝ) * Real.log 2 ≤
        Height.logHeight₁ ((2 : F) ^ N))

/-- Unconditional formal proof of `LogarithmicPluriformSingleLineAndLowWeightBarriers`. -/
theorem logarithmicPluriformSingleLineAndLowWeightBarriers_proved :
    LogarithmicPluriformSingleLineAndLowWeightBarriers :=
  ⟨fun _ _ _ _ hx0 _ hm h =>
     ⟨p1TwoPuncturesCanonicalLe_vacuous hx0 hm h,
      p1TwoPuncturesLaurentCanonicalLe_vacuous hx0 hm h⟩,
   fun _ _ _ _ hx0 hx1 _ hmp hml h => p1ThreePuncturesCanonicalLe_vacuous_of_m_le_two hx0 hx1 hmp hml h,
   fun {_ _ _} hP hP0 hP1 hfin => finite_p1Mass_m_eq_three_unique_exponents hP hP0 hP1 hfin,
   fun _ _ _ {_} hm {_} hs₀ hpos hfin =>
     ⟨p1SingleLineCanonicalLe_bounded_independent_of_x hm hs₀ hpos hfin,
      logHeight₁_two_pow_ge⟩⟩

/-- **Genus-Zero `IsDisc 0` and `HeightLe 0` Unbounded-Below Degeneracy (`SharpMordellConjecture.lean` lines 47–60)**:
for every number field `F`, every subalgebra `A : Subalgebra F F⸨X⸩`, and every `h : ℝ`
(arbitrarily negative), Alpöge's verbatim `AlpogeHeightLe 0 A h` holds unconditionally. -/
@[open_question, search_keys "formal disc height" "Weierstrass gap" "genus zero degeneracy" "SharpMordellConjecture" "IsDisc" "Alpoge"]
def GenusZeroFormalDiscHeightUnboundedDegeneracy : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (h : ℝ),
    AlpogeHeightLe 0 A h

/-- Unconditional formal proof of `GenusZeroFormalDiscHeightUnboundedDegeneracy`. -/
theorem genusZeroFormalDiscHeightUnboundedDegeneracy_proved :
    GenusZeroFormalDiscHeightUnboundedDegeneracy :=
  fun _ _ _ A h => alpogeHeightLe_zero_every_bound A h

/-- **Bost Cauchy-Jet Comparison Sign Reversal and Hasse–Schmidt Wronskian `μ`-Cancellation
Barriers (`SharpMordellConjecture.lean`)**:
(1) Cauchy / ultrametric jet bounds on local discs force `formalDiscLogHeight` to become
arbitrarily large (`> K` for every `K : ℝ`) on admissible constant-section witnesses where the
pluricanonical form sum vanishes (`H_forms = 0`), ruling out any Cauchy-jet deduction of
`H_disc ≤ α * H_forms + B`; and
(2) every balanced Hasse–Schmidt Wronskian matrix has determinant `= det J` independent of `μ`,
while any global parameter rescaling `μ ∈ F^\times` on a nonzero differential-jet Wronskian has
identically zero global logarithmic determinant height by the Product Formula. -/
@[open_question, search_keys "Bost formal disc" "Cauchy jet bound" "Hasse-Schmidt Wronskian" "sign reversal barrier" "absolute shtuka" "Alpoge"]
def CauchyJetSignReversalAndWronskianCancellationBarrier : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (K : ℝ),
    ∃ (μ : InfinitePlace F → F) (ν : FinitePlace F → F),
      (∀ v, μ v ≠ 0) ∧ (∀ w, ν w ≠ 0) ∧
      {w : FinitePlace F | w (ν w) ≠ 1}.Finite ∧
      (∀ v : InfinitePlace F, v (1 : F) ≤ (1 : ℝ) ^ m * (v (μ v))⁻¹ ^ m) ∧
      (∀ w : FinitePlace F, w (1 : F) ≤ (w (ν w))⁻¹ ^ m) ∧
      K < formalDiscLogHeight μ ν) ∧
  (∀ (E : Type) [Field E] (r : ℕ) (J : Matrix (Fin r) (Fin r) E) {μ : E},
    μ ≠ 0 → ∀ m : ℕ, (balancedWronskianMatrix J μ m).det = J.det) ∧
  (∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (J : Matrix (Fin r) (Fin r) F),
    J.det ≠ 0 → ∀ {μ : F}, μ ≠ 0 → ∀ m : ℕ,
      (∑ v : InfinitePlace F, (v.mult : ℝ) *
          Real.log (v (hasseSchmidtDiffJetMatrix J μ m).det)) +
        (∑ᶠ w : FinitePlace F,
          Real.log (w (hasseSchmidtDiffJetMatrix J μ m).det)) = 0)

/-- Unconditional formal proof of `CauchyJetSignReversalAndWronskianCancellationBarrier`. -/
theorem cauchyJetSignReversalAndWronskianCancellationBarrier_proved :
    CauchyJetSignReversalAndWronskianCancellationBarrier :=
  ⟨fun _ _ _ m K => bostCauchyJet_cannot_upper_bound_discHeight m K,
   fun _ _ _ J _ hμ m => det_balancedWronskianMatrix_eq J hμ m,
   fun _ _ _ _ J hdet _ hμ m => wronskian_productFormula_mu_cancellation J hdet hμ m⟩

/-- **Exact Finite-Place Coefficient Characterization of Logarithmic Pluriforms on
`(P¹_F, {0, 1, ∞})` (`SharpMordellConjecture.lean`, `IsLogarithmic`)**:
for every field `F`, every nonarchimedean absolute value `v` on `F`, every weight `m : ℕ`, allowed
pole orders `k₀ ≤ m`, `k₁ ≤ m`, and every polynomial `P : F[X]` with `P.natDegree + m ≤ k₀ + k₁`,
the pluriform `(P(X) / (X^{k₀} * (X - 1)^{k₁})) • (dX)^⊗m` satisfies `IsLogarithmicPluriform` at
`v` if and only if every coefficient of `P` satisfies `v (P.coeff i) ≤ 1`, replacing the universal
quantifier over all valuation rings of `RatFunc F` by a finite coefficient test. -/
@[open_question, search_keys "Alpoge logarithmic pluriform" "finite place coefficient test" "three-pointed projective line" "Gauss valuation ring" "IsLogarithmic"]
def ThreePuncturedLineFinitePlaceCoefficientEquivalence : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ), IsNonarchimedean v →
    ∀ {m k₀ k₁ : ℕ}, k₀ ≤ m → k₁ ≤ m →
    ∀ {P : F[X]}, P.natDegree + m ≤ k₀ + k₁ →
      (IsLogarithmicPluriform
        ((algebraMap F[X] (RatFunc F) P /
            (RatFunc.X ^ k₀ * (RatFunc.X - 1) ^ k₁)) •
          pluriformPower F m (KaehlerDifferential.D F (RatFunc F) RatFunc.X)) v ↔
        ∀ i : ℕ, v (P.coeff i) ≤ 1)

/-- Unconditional formal proof of `ThreePuncturedLineFinitePlaceCoefficientEquivalence`. -/
theorem threePuncturedLineFinitePlaceCoefficientEquivalence_proved :
    ThreePuncturedLineFinitePlaceCoefficientEquivalence :=
  fun _ _ v hna {_ _ _} hk₀ hk₁ {_} hdeg =>
    threePuncturesAllowedPoles_isLogarithmicPluriform_iff v hna hk₀ hk₁ hdeg

/-! ## Open frontier questions -/

/-- **Fixed-Coordinate Projective-Line Three-Puncture Logarithmic Pluriform Bound
(`AlpogeP1DivisorFormsAt` in `t = X - x` on `(P¹_F, {0, 1, ∞}, x)`, proved equivalent above to the
$(1 + \varepsilon)$ Number-Field $abc$ Conjecture)**:
for every degree `d ≥ 1` and every `ε > 0`, does there exist an additive constant `B : ℝ` such
that the fixed-coordinate predicate `AlpogeP1DivisorFormsAt d ε B` holds across all number fields
`F` of degree `d`, all `x ∈ F \ {0, 1}`, and all pluricanonical weights `m ≥ 1`? -/
@[open_question, search_keys "DivisorFormsAt" "SharpMordellConjecture" "number field abc conjecture" "logarithmic pluriforms" "Alpoge"]
def AlpogeProjectiveLineDivisorFormsConjecture : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, AlpogeP1DivisorFormsAt d ε B

/-- **Positive-Genus Formal-Disc Weierstrass-Gap Height Bound (`SharpMordellConjecture.lean`,
`PointHeightAt g r`, open for `g ≥ 1`)**:
while `AlpogeHeightLe 0 A h` degenerates to `-∞` at `g = 0`
(`genusZeroFormalDiscHeightUnboundedDegeneracy_proved`), does every pointed smooth curve ring
`A ⊂ F⸨X⸩` of genus `g ≥ 1` (`{k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)}.encard = g`) with good
reduction outside a finite set of places admit a finite upper bound on `sInf {h | AlpogeHeightLe g A h}`
linear in `(1 + ε)` times its logarithmic bad-prime and discriminant conductor? -/
@[open_question, search_keys "PointHeightAt" "SharpMordellConjecture" "effective Mordell conjecture" "formal disc height" "Weierstrass gap" "Alpoge"]
def AlpogePositiveGenusFormalDiscHeightConjecture : Prop :=
  ∀ (g d : ℕ), 1 ≤ g → 1 ≤ d → ∀ ε : ℝ, 0 < ε →
    ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A : Subalgebra F F⸨X⸩),
        (∀ f ∈ A, f.order ≤ 0) →
        {k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)}.encard = (g : ENat) →
        ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)),
          (∀ w : FinitePlace F, w.maximalIdeal ∉ S →
            ∃ ι : A →ₐ[F] F⸨X⸩, ∃ ν : F, AlpogeIsDisc g w.1 ι ν ∧ w ν = 1) →
          AlpogeHeightLe g A
            ((1 + ε) * ((∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) +
              Real.log |(NumberField.discr F : ℝ)|) + B)


end TruthMines.LogarithmicPluriformShtukaBarriers
