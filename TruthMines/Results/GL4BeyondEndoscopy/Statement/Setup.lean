-- SPDX-License-Identifier: MIT
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TruthMines.Core.MeasureTheory.GeneralWeilIntegration
public import TruthMines.Core.NumberTheory.Arith.Place.QBot
public import TruthMines.Core.NumberTheory.Arith.Thesis.Global
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealHaarDensity
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.SphericalIntegral
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WeilQuotient
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.CartanBasis
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.Satake
public import TruthMines.Results.HigherRankBeyondEndoscopy.Statement.IdealZeta
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.Basic

/-!
# Problem Vocabulary for $\mathrm{GL}_4(\mathbb{Q})$ Beyond Endoscopy Trace Isolation

Non-proxy definitions for the regular elliptic Arthur–Selberg trace distribution, determinant-shell
spherical Hecke operators, local and global centralizer measures, monogenic quartic Yun
$L$-functions, real three-torus orbital densities, and three-dimensional Poisson-summation
contour terms for $\mathrm{GL}_4(\mathbb{Q})$.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GL4BeyondEndoscopy

open Filter Matrix MeasureTheory MeasureTheory.Measure NumberField Polynomial Set
open scoped BigOperators Classical ENNReal Matrix Matrix.Norms.Operator Polynomial Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Results.HigherRankBeyondEndoscopy
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

noncomputable section

/-! ## 1. Finite-Place Determinant-Shell Hecke Operators and Representation Traces -/

/-- Canonical bijection between finite places of `ℚ` and rational primes. -/
def ratFinPlaceEquiv : FinPlace ℚ ≃ Nat.Primes :=
  Equiv.ofBijective (FinPlace.resPrime (K := ℚ))
    ⟨FinPlace.resPrime_injective (Module.finrank_self ℚ), FinPlace.resPrime_surjective⟩

/-- The finite place of `ℚ` attached to a rational prime `p`. -/
def ratPlaceOfPrime (p : ℕ) (hp : p.Prime) : FinPlace ℚ :=
  ratFinPlaceEquiv.symm ⟨p, hp⟩

/-- Finite set of all ascending nonnegative Cartan weights `0 ≤ ℓ₀ ≤ ℓ₁ ≤ ℓ₂ ≤ ℓ₃` of total
determinant valuation `ℓ₀ + ℓ₁ + ℓ₂ + ℓ₃ = k`, parametrizing the `GL_4(ℤ_v)` double cosets inside
the integral matrix shell `M_{v, k} = {g ∈ Mat_4(ℤ_v) ∩ GL_4(ℚ_v) : ord_v(det g) = k}`. -/
def detShellCartanWeights4 (k : ℕ) : Finset (AscendingWeight 4) :=
  ((Fintype.piFinset fun _ : Fin 4 => Finset.range (k + 1)).filter
    (fun w : Fin 4 → ℕ => Monotone w ∧ ∑ i : Fin 4, w i = k)).attach.map
    ⟨fun w => ⟨fun i => (w.1 i : ℤ),
        fun _ _ hij => Int.ofNat_le.mpr ((Finset.mem_filter.mp w.2).2.1 hij)⟩,
      fun w₁ w₂ h => by
        apply Subtype.ext
        funext i
        exact Int.ofNat.inj (congrFun (congrArg Subtype.val h) i)⟩

/-- Genuine unnormalized double-coset indicator operator `1_{M_{v, k}} ∈ LocalHecke 4 v` of the
determinant-`k` integral matrix shell in `FinitePlaceGL 4 v`. -/
def detShellIndicatorHecke4 (v : FinPlace ℚ) (k : ℕ) : LocalHecke 4 v :=
  ∑ ell ∈ detShellCartanWeights4 k, cartanOperator v ell

/-- Genuine Beyond Endoscopy normalized determinant-shell Hecke operator
`f_v^{(k)} = q_v^{-3k/2} 1_{M_{v, k}} ∈ LocalHecke 4 v` (Arthur 2018, §2; Deng–Espinosa
`arXiv:2603.21506v2`, Definition 1 adapted to `GL_4`). -/
def detShellHeckeOperator4 (v : FinPlace ℚ) (k : ℕ) : LocalHecke 4 v :=
  ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3 * k) : ℂ)) • detShellIndicatorHecke4 v k

/-- Global finite-place spherical Hecke family `f_v^{p, k} ∈ LocalHecke 4 v`: equal to
`detShellHeckeOperator4 v k` at `v = v_p` and the hyperspecial unit `1` at all `v ≠ v_p`. -/
def beLocalHecke4 (p : ℕ) (hp : p.Prime) (k : ℕ) (v : FinPlace ℚ) : LocalHecke 4 v :=
  if v = ratPlaceOfPrime p hp then detShellHeckeOperator4 v k else 1

/-- Complete homogeneous symmetric polynomial `h_k(X₀, X₁, X₂, X₃)` embedded into the genuine
rank-4 Satake invariant algebra `SymmetricLaurent 4`. -/
def hsymmLaurent4 (k : ℕ) : SymmetricLaurent 4 :=
  symmetricPolynomialToLaurent 4
    ⟨MvPolynomial.hsymm (σ := Fin 4) (R := ℂ) k,
      MvPolynomial.hsymm_isSymmetric (σ := Fin 4) (R := ℂ) k⟩

/-- Pointwise indicator on `FinitePlaceGL 4 v` of the integral determinant-`r` matrix shell
`M_{v, r} = {g ∈ GL_4(ℚ_v) : g ∈ Mat_4(ℤ_v) ∧ ord_v(det g) = r}`. -/
def detShellMatrixIndicator4 (v : FinPlace ℚ) (r : ℕ) (g : FinitePlaceGL 4 v) : ℂ :=
  if g ∈ GodementJacquet.integralMatrixTest v ∧
      v.ord (Matrix.GeneralLinearGroup.det g) = (r : ℤ) then 1 else 0

/-- Underlying local test function `f_v^{p, k} : FinitePlaceGL 4 v → ℂ` of the Beyond Endoscopy
test family at prime `p` and degree `k`. -/
def beLocalTestFunction4 (p : ℕ) (hp : p.Prime) (k : ℕ) (v : FinPlace ℚ)
    (g : FinitePlaceGL 4 v) : ℂ :=
  if v = ratPlaceOfPrime p hp then
    ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3 * k) : ℂ)) * detShellMatrixIndicator4 v k g
  else detShellMatrixIndicator4 v 0 g

/-- One-dimensional trivial representation `1_{GL_4(ℚ_v)}` of `FinitePlaceGL 4 v` on `ℂ`. -/
def trivialLocalRep4 (v : FinPlace ℚ) : Representation ℂ (FinitePlaceGL 4 v) ℂ := 1

/-- Genuine linear-operator trace `Tr(1_{GL_4, v}(t))` of `t : LocalHecke 4 v` acting on the
hyperspecial fixed space `sphericalInvariants v (trivialLocalRep4 v)`. -/
def localTrivialTrace4 (v : FinPlace ℚ) (t : LocalHecke 4 v) : ℂ :=
  LinearMap.trace ℂ (sphericalInvariants v (trivialLocalRep4 v))
    (localHeckeAction v (trivialLocalRep4 v) t)

/-- Genuine linear-operator trace `Tr(ξ_{GL_4, v}(t))` of `t : LocalHecke 4 v` acting on the
spherical line `UnramifiedSphericalSpace v (fun _ => 1)` of the normalized unramified zero-parameter
principal series `ξ_{GL_4, v} = Ind_{B(ℚ_v)}^{GL_4(ℚ_v)}(1)`. -/
def localPrincipalSeriesTrace4 (v : FinPlace ℚ) (t : LocalHecke 4 v) : ℂ :=
  LinearMap.trace ℂ (UnramifiedSphericalSpace v (fun _ : Fin 4 => (1 : ℂˣ)))
    (principalHeckeAction v (fun _ : Fin 4 => (1 : ℂˣ)) t)

/-! ## 2. Quartic Hitchin–Steinberg Base, Regular Elliptic Classes, $p$-adic Orbital Integrals, and Yun $L$-Series -/

/-- Exact 16-term discriminant polynomial `Pol_4(b, c) = disc(steinbergCharPoly 4 b c)` of the
monic quartic polynomial `X^4 - b₀ X^3 + b₁ X^2 - b₂ X + c` (invariant under `X ↦ -X`). -/
def quarticDiscPoly {R : Type*} [CommRing R] (b : Fin 3 → R) (c : R) : R :=
  256 * c ^ 3
    - 192 * b 0 * b 2 * c ^ 2
    - 128 * (b 1) ^ 2 * c ^ 2
    + 144 * (b 0) ^ 2 * b 1 * c ^ 2
    - 27 * (b 0) ^ 4 * c ^ 2
    + 144 * b 1 * (b 2) ^ 2 * c
    - 6 * (b 0) ^ 2 * (b 2) ^ 2 * c
    - 80 * b 0 * (b 1) ^ 2 * b 2 * c
    + 18 * (b 0) ^ 3 * b 1 * b 2 * c
    + 16 * (b 1) ^ 4 * c
    - 4 * (b 0) ^ 2 * (b 1) ^ 3 * c
    - 27 * (b 2) ^ 4
    + 18 * b 0 * b 1 * (b 2) ^ 3
    - 4 * (b 0) ^ 3 * (b 2) ^ 3
    - 4 * (b 1) ^ 3 * (b 2) ^ 2
    + (b 0) ^ 2 * (b 1) ^ 2 * (b 2) ^ 2

/-- A rational matrix `γ ∈ GL_4(ℚ)` is regular elliptic if and only if its characteristic
polynomial is irreducible over `ℚ` (Deng–Espinosa `arXiv:2603.21506v2`, Definition 2 & Remark 2). -/
def IsRegularEllipticGL4Q (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) : Prop :=
  Irreducible γ.val.charpoly

/-- Type of regular elliptic `GL_4(ℚ)`-conjugacy classes. -/
def RegularEllipticConjClass4 : Type :=
  {c : ConjClasses (Matrix.GeneralLinearGroup (Fin 4) ℚ) //
    ∃ γ : Matrix.GeneralLinearGroup (Fin 4) ℚ,
      ConjClasses.mk γ = c ∧ IsRegularEllipticGL4Q γ}

/-- Canonical embedding `GL_4(ℚ) →* FinitePlaceGL 4 v`. -/
def embedFinitePlaceGL4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) :
    FinitePlaceGL 4 v :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ (Place.fin v).Completion) γ

/-- Local centralizer subgroup `T_γ(ℚ_v) = Z_{GL_4(ℚ_v)}(γ)` inside `FinitePlaceGL 4 v`. -/
def localCentralizerGL4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) :
    Subgroup (FinitePlaceGL 4 v) :=
  Subgroup.centralizer ({embedFinitePlaceGL4 v γ} : Set (FinitePlaceGL 4 v))

/-- Integral unit locus `T_γ(ℤ_v) = {t ∈ T_γ(ℚ_v) : charpoly(t) ∈ ℤ_v[X] ∧ |det t|_v = 1}`
(matching `𝓞_{E_γ, v}ˣ` in Deng–Espinosa `arXiv:2603.21506v2`, §2.3). -/
def integralCentralizerUnits4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) :
    Set (localCentralizerGL4 v γ) :=
  {t | (∀ j : ℕ, ‖t.val.val.charpoly.coeff j‖ ≤ 1) ∧ ‖t.val.val.det‖ = 1}

/-- Haar measure on `localCentralizerGL4 v γ` normalized so `integralCentralizerUnits4 v γ` has
volume `1` (following the `Place.positiveOrOne` normalization convention of `Arith.Thesis.Local`). -/
def localCentralizerHaar4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) :
    Measure (localCentralizerGL4 v γ) :=
  letI : LocallyCompactSpace (FinitePlaceGL 4 v) :=
    (RankinSelberg.finitePlaceIntegralPositiveCompact 4 v).locallyCompactSpace_of_group
  have hClosed : IsClosed (localCentralizerGL4 v γ : Set (FinitePlaceGL 4 v)) := by
    change IsClosed {x : FinitePlaceGL 4 v |
      ∀ g ∈ ({embedFinitePlaceGL4 v γ} : Set (FinitePlaceGL 4 v)), g * x = x * g}
    simp only [Set.mem_singleton_iff, forall_eq]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  letI : LocallyCompactSpace (localCentralizerGL4 v γ) :=
    hClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI : BorelSpace (localCentralizerGL4 v γ) := Subtype.borelSpace _
  let μ : Measure (localCentralizerGL4 v γ) := Measure.haar
  ENNReal.ofReal (Place.positiveOrOne (μ.real (integralCentralizerUnits4 v γ))⁻¹) • μ

/-- Genuine Weil quotient measure on `FinitePlaceGL 4 v ⧸ localCentralizerGL4 v γ` induced by
hyperspecial-unit Haar `finitePlaceSphericalHaar 4 v` on `GL_4(ℚ_v)` and `localCentralizerHaar4 v γ`
on `T_γ(ℚ_v)`. -/
def localOrbitalQuotientMeasure4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) :
    Measure (FinitePlaceGL 4 v ⧸ localCentralizerGL4 v γ) :=
  letI : SecondCountableTopology (FinitePlaceGL 4 v) := generalLinearGroup_secondCountable 4
  CompactOpenWeil.quotientMeasure (localCentralizerGL4 v γ) (Hyperspecial 4 v)
    (RankinSelberg.finitePlaceSphericalHaar 4 v) (localCentralizerHaar4 v γ)

/-- Genuine non-archimedean local orbital integral
`O_{GL_4(ℚ_v)}(γ, f_v) = ∫_{T_γ(ℚ_v) \ GL_4(ℚ_v)} f_v(x⁻¹ γ x) dẋ_v`. -/
def padicOrbitalIntegral4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (f_v : FinitePlaceGL 4 v → ℂ) : ℂ :=
  ∫ q : FinitePlaceGL 4 v ⧸ localCentralizerGL4 v γ,
    InverseCoset.descend (localCentralizerGL4 v γ)
      (fun x : FinitePlaceGL 4 v => f_v (x⁻¹ * embedFinitePlaceGL4 v γ * x))
      (fun u g => by
        have hu : embedFinitePlaceGL4 v γ * u.val = u.val * embedFinitePlaceGL4 v γ :=
          Subgroup.mem_centralizer_iff.mp u.2 _ (Set.mem_singleton _)
        have hu_inv : u.val⁻¹ * embedFinitePlaceGL4 v γ = embedFinitePlaceGL4 v γ * u.val⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← _root_.mul_assoc, ← hu, mul_inv_cancel_right]
        have hconj : ((u.val * g)⁻¹ * embedFinitePlaceGL4 v γ * (u.val * g)) =
            (g⁻¹ * embedFinitePlaceGL4 v γ * g) := by
          calc (u.val * g)⁻¹ * embedFinitePlaceGL4 v γ * (u.val * g)
              = g⁻¹ * (u.val⁻¹ * embedFinitePlaceGL4 v γ) * (u.val * g) := by
                rw [_root_.mul_inv_rev, mul_assoc g⁻¹]
            _ = g⁻¹ * (embedFinitePlaceGL4 v γ * (u.val⁻¹ * u.val)) * g := by
                rw [hu_inv]; simp only [mul_assoc]
            _ = g⁻¹ * embedFinitePlaceGL4 v γ * g := by simp
        rw [hconj])
      q ∂localOrbitalQuotientMeasure4 v γ

/-- Global centralizer Tamagawa/regulator volume `vol(γ) = vol(dμ, E_γˣ \ 𝔸_{E_γ}^{×, 1})` of a
regular elliptic element `γ ∈ GL_4(ℚ)`, extracted directly from `Idele.classSlice` of the quartic
number field `E_γ = ℚ[X] ⧸ (charpoly γ)` across the unit logarithmic norm shell `[1, e]`
(Deng–Espinosa `arXiv:2603.21506v2`, §4.2, Proposition 13). -/
def centralizerTamagawaVolume4 (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hγ : IsRegularEllipticGL4Q γ) : ℝ :=
  let P : ℚ[X] := γ.val.charpoly
  letI : Fact (Irreducible P) := ⟨hγ⟩
  letI : CharZero (AdjoinRoot P) := ⟨fun m n h => by
    apply Nat.cast_injective (R := ℚ)
    apply RingHom.injective (algebraMap ℚ (AdjoinRoot P))
    simpa only [map_natCast] using h⟩
  letI : FiniteDimensional ℚ (AdjoinRoot P) := (AdjoinRoot.powerBasis hγ.ne_zero).finite
  letI : NumberField (AdjoinRoot P) := {}
  ((Idele.classSlice (AdjoinRoot P))
    {t : Idele (AdjoinRoot P) | Idele.moduleCharacter t ∈ Set.Icc (1 : ℝ) (Real.exp 1)}).toReal

/-- Count `N_4(a, c; m)` of ideals `I ◁ ℤ[X] ⧸ (steinbergCharPoly 4 a c)` of index `m ≥ 1`. -/
def quarticIdealCountZ (a : Fin 3 → ℤ) (c : ℤ) (m : ℕ) : ℕ :=
  Nat.card {I : Ideal (MonogenicOrder ℤ 4 a c) // Nat.card (MonogenicOrder ℤ 4 a c ⧸ I) = m}

/-- Reduced monogenic quartic Dirichlet coefficient `C_4(a, c; m) = ∑_{d ∣ m} μ(m / d) N_4(a, c; d)`
so that `∑_{m ≥ 1} C_4(a, c; m) m^{-s} = J_{R_{a, c}}(s) / ζ_ℚ(s)` on `Re(s) > 1`. -/
def quarticReducedCoeffZ (a : Fin 3 → ℤ) (c : ℤ) (m : ℕ) : ℤ :=
  ∑ d ∈ Nat.divisors m, (ArithmeticFunction.moebius (m / d) : ℤ) * (quarticIdealCountZ a c d : ℤ)

/-- Contributing regular elliptic integer parameter locus `V_4(c) ⊂ ℤ^3` where
`steinbergCharPoly 4 a c` is irreducible over `ℚ`. -/
def contributingQuarticLocus (c : ℤ) : Set (Fin 3 → ℤ) :=
  {a | Irreducible ((steinbergCharPoly 4 a c).map (Int.castRingHom ℚ))}

/-- Open real split quartic signature chamber `Ω_{4, 0}(c)` (`r₁ = 4, r₂ = 0`: four distinct real
roots of `steinbergCharPoly 4 b c`). -/
def IsSplitQuarticPoint (b : Fin 3 → ℝ) (c : ℝ) : Prop :=
  quarticDiscPoly b c ≠ 0 ∧
    ∀ z : ℂ, Polynomial.aeval z (steinbergCharPoly 4 b c) = 0 → z.im = 0

/-- Open real mixed quartic signature chamber `Ω_{2, 1}(c)` (`r₁ = 2, r₂ = 1`: `Pol_4(b, c) < 0`,
two distinct real roots and one non-real conjugate pair). -/
def IsMixedQuarticPoint (b : Fin 3 → ℝ) (c : ℝ) : Prop :=
  quarticDiscPoly b c < 0

/-- Open real elliptic quartic signature chamber `Ω_{0, 2}(c)` (`r₁ = 0, r₂ = 2`: two distinct
non-real conjugate pairs, empty when `c < 0`). -/
def IsEllipticQuarticPoint (b : Fin 3 → ℝ) (c : ℝ) : Prop :=
  quarticDiscPoly b c ≠ 0 ∧
    ∀ x : ℝ, (steinbergCharPoly 4 b c).eval x ≠ 0

/-- Number `r₂ ∈ {0, 1, 2}` of complex-conjugate non-real root pairs of `steinbergCharPoly 4 b c`
on the regular locus `quarticDiscPoly b c ≠ 0`. -/
def quarticRealSignatureR2 (b : Fin 3 → ℝ) (c : ℝ) : ℕ :=
  if IsSplitQuarticPoint b c then 0
  else if IsMixedQuarticPoint b c then 1
  else 2

/-- Archimedean Gamma factor `Γ_{Yun, r₂}(s) = Γ_{E, ∞}(s) / Γ_{ℚ, ∞}(s) = Γ_ℝ(s)^{3 - r₂} Γ_ℝ(s + 1)^{r₂}`
of Yun's reduced quartic `L`-function `L^{Yun}(s, R) = J_R(s) / ζ_ℚ(s)`. -/
def quarticYunGamma (r₂ : ℕ) (s : ℂ) : ℂ :=
  (Complex.Gammaℝ s) ^ (3 - r₂) * (Complex.Gammaℝ (s + 1)) ^ r₂

/-- Completed quartic Yun `L`-function `Λ^{Yun}(s, R_{a, c}) = |Pol_4(a, c)|^{s / 2} Γ_{Yun, r₂}(s) L(s)`. -/
def completedQuarticYunL (a : Fin 3 → ℤ) (c : ℤ) (L_fn : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((|quarticDiscPoly (fun i => (a i : ℝ)) (c : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
    quarticYunGamma (quarticRealSignatureR2 (fun i => (a i : ℝ)) (c : ℝ)) s * L_fn s

/-! ## 3. Archimedean Test Functions, Three Real Cartan Tori, Real Orbital Integrals, and Representation Traces -/

/-- Ambient real rank-4 general linear group `GL_4(ℝ)`. -/
abbrev RealGL4 : Type := Matrix.GeneralLinearGroup (Fin 4) ℝ

/-- Subgroup `ℝ_{>0}ˣ ≤ ℝˣ` of strictly positive real units. -/
def posRealUnits : Subgroup ℝˣ where
  carrier := {u : ℝˣ | (0 : ℝ) < (u : ℝ)}
  one_mem' := by change (0 : ℝ) < 1; exact zero_lt_one
  mul_mem' hx hy := by
    change (0 : ℝ) < _
    rw [Units.val_mul]
    exact mul_pos hx hy
  inv_mem' hx := by
    change (0 : ℝ) < _
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hx

/-- Scalar matrix homomorphism `ℝˣ →* GL_4(ℝ)`, `ρ ↦ ρ I_4`. -/
def scalarGL4Hom : ℝˣ →* RealGL4 :=
  Units.map (Matrix.scalar (Fin 4)).toMonoidHom

/-- Positive scalar center `Z_+ = {ρ I_4 : ρ > 0} ≤ GL_4(ℝ)`. -/
def posCenterSubgroup4 : Subgroup RealGL4 :=
  posRealUnits.map scalarGL4Hom

/-- Diagonal matrix homomorphism `(ℝˣ)^4 →* GL_4(ℝ)`. -/
def splitTorusHom4 : (Fin 4 → ℝˣ) →* RealGL4 where
  toFun d :=
    ⟨Matrix.diagonal (fun i => (d i : ℝ)),
     Matrix.diagonal (fun i => ((d i)⁻¹ : ℝ)),
     by
       rw [Matrix.diagonal_mul_diagonal]
       ext i j
       by_cases h : i = j
       · subst h; simp
       · simp [h],
     by
       rw [Matrix.diagonal_mul_diagonal]
       ext i j
       by_cases h : i = j
       · subst h; simp
       · simp [h]⟩
  map_one' := by
    apply Units.ext; ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  map_mul' a b := by
    apply Units.ext
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; rfl

/-- Split real diagonal Cartan torus `T_{4, 0} ≅ (ℝˣ)^4` inside `GL_4(ℝ)` (`|W(T_{4, 0})| = 24`). -/
def splitTorus4 : Subgroup RealGL4 :=
  splitTorusHom4.range

/-- Block-diagonal `4 × 4` real matrix `diag(u₀, u₁, [Re z, -Im z; Im z, Re z])`. -/
def mixedMat4 (u₀ u₁ : ℝ) (z : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![u₀, 0,  0,    0;
     0,  u₁, 0,    0;
     0,  0,  z.re, -z.im;
     0,  0,  z.im, z.re]

/-- Mixed Cartan torus homomorphism `ℝˣ × ℝˣ × ℂˣ →* GL_4(ℝ)`. -/
def mixedTorusHom4 : (ℝˣ × ℝˣ × ℂˣ) →* RealGL4 :=
  have hmul (u₀ u₁ v₀ v₁ : ℝ) (z w : ℂ) :
      mixedMat4 u₀ u₁ z * mixedMat4 v₀ v₁ w = mixedMat4 (u₀ * v₀) (u₁ * v₁) (z * w) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [mixedMat4, Complex.mul_re, Complex.mul_im] <;> ring
  have hone : mixedMat4 1 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mixedMat4]
  { toFun := fun p =>
      ⟨mixedMat4 (p.1 : ℝ) (p.2.1 : ℝ) (p.2.2 : ℂ),
       mixedMat4 ((p.1⁻¹ : ℝˣ) : ℝ) ((p.2.1⁻¹ : ℝˣ) : ℝ) ((p.2.2⁻¹ : ℂˣ) : ℂ),
       by rw [hmul]; simp [hone],
       by rw [hmul]; simp [hone]⟩
    map_one' := Units.ext hone
    map_mul' := fun p q => Units.ext (hmul _ _ _ _ _ _).symm }

/-- Mixed real Cartan torus `T_{2, 1} ≅ (ℝˣ)^2 × ℂˣ` inside `GL_4(ℝ)` (`|W(T_{2, 1})| = 4`). -/
def mixedTorus4 : Subgroup RealGL4 :=
  mixedTorusHom4.range

/-- Block-diagonal `4 × 4` real matrix `diag([Re z₁, -Im z₁; Im z₁, Re z₁], [Re z₂, -Im z₂; Im z₂, Re z₂])`. -/
def ellipticMat4 (z₁ z₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![z₁.re, -z₁.im, 0,     0;
     z₁.im, z₁.re,  0,     0;
     0,     0,      z₂.re, -z₂.im;
     0,     0,      z₂.im, z₂.re]

/-- Elliptic Cartan torus homomorphism `ℂˣ × ℂˣ →* GL_4(ℝ)`. -/
def ellipticTorusHom4 : (ℂˣ × ℂˣ) →* RealGL4 :=
  have hmul (z₁ z₂ w₁ w₂ : ℂ) :
      ellipticMat4 z₁ z₂ * ellipticMat4 w₁ w₂ = ellipticMat4 (z₁ * w₁) (z₂ * w₂) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [ellipticMat4, Complex.mul_re, Complex.mul_im] <;> ring
  have hone : ellipticMat4 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ellipticMat4]
  { toFun := fun p =>
      ⟨ellipticMat4 (p.1 : ℂ) (p.2 : ℂ),
       ellipticMat4 ((p.1⁻¹ : ℂˣ) : ℂ) ((p.2⁻¹ : ℂˣ) : ℂ),
       by rw [hmul]; simp [hone],
       by rw [hmul]; simp [hone]⟩
    map_one' := Units.ext hone
    map_mul' := fun p q => Units.ext (hmul _ _ _ _).symm }

/-- Elliptic real Cartan torus `T_{0, 2} ≅ (ℂˣ)^2` inside `GL_4(ℝ)` (`|W(T_{0, 2})| = 8`). -/
def ellipticTorus4 : Subgroup RealGL4 :=
  ellipticTorusHom4.range

/-- Genuine Weil quotient measure on `RealGL4 ⧸ H` for any closed commutative subgroup `H ≤ GL_4(ℝ)`
whose Haar measure is calibrated to assign positive volume `V > 0` to the reference shell `B ⊆ H`,
paired against the determinant-weighted ambient Haar measure `realGLWeighted 4`
(`dg_∞ = |det g|^{-4} ∏_{1 ≤ i, j ≤ 4} dg_{i j}`, Deng–Espinosa `arXiv:2603.21506v2`, §2.3). -/
def realQuotientMeasureAbelian4 (H : Subgroup RealGL4)
    (hH : IsClosed (H : Set RealGL4)) (hComm : ∀ x y : H, x * y = y * x)
    (B : Set H) (V : ℝ) : Measure (RealGL4 ⧸ H) :=
  letI : LocallyCompactSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 4 → Fin 4 → ℝ))
  letI : LocallyCompactSpace RealGL4 := (realGL_chart 4).locallyCompactSpace
  letI : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  letI : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI : BorelSpace H := Subtype.borelSpace _
  let μ0 : Measure H := Measure.haar
  let c : ℝ := Place.positiveOrOne (V * (μ0.real B)⁻¹)
  let η : Measure H := ENNReal.ofReal c • μ0
  have hc0 : ENNReal.ofReal c ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Place.positiveOrOne_pos _)).ne'
  letI : IsHaarMeasure η := Measure.IsHaarMeasure.smul μ0 hc0 ENNReal.ofReal_ne_top
  letI : IsMulRightInvariant η := ⟨fun g => by
    have hL : Measure.map (g * ·) η = η := map_mul_left_eq_self η g
    have hEq : (· * g : H → H) = (g * ·) := funext fun x => hComm x g
    rwa [hEq]⟩
  Weil.quotientMeasureLCSC H (realGLWeighted 4) η hH

/-- Quotient Haar measure on `Z_+ \ GL_4(ℝ)` calibrated by `vol({ρ I_4 : ρ^4 ∈ [1, e]}) = 1`. -/
def archCenterQuotientMeasure4 : Measure (RealGL4 ⧸ posCenterSubgroup4) :=
  have hcont (i j : Fin 4) : Continuous (fun g : RealGL4 => g.val i j) := by
    fun_prop
  have hClosed : IsClosed (posCenterSubgroup4 : Set RealGL4) := by
    have hEq : (posCenterSubgroup4 : Set RealGL4) =
        {g : RealGL4 | 0 ≤ g.val 0 0} ∩
          ⋂ i : Fin 4, ⋂ j : Fin 4,
            {g : RealGL4 | g.val i j = if i = j then g.val 0 0 else 0} := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : (0 : ℝ) < (u : ℝ) := hu
        have h00 : (scalarGL4Hom u).val 0 0 = (u : ℝ) := by simp [scalarGL4Hom]
        refine ⟨h00 ▸ le_of_lt hu', fun i j => ?_⟩
        rw [h00]
        by_cases h : i = j <;> simp [scalarGL4Hom, h]
      · rintro ⟨h0, hall⟩
        have hval : g.val = Matrix.scalar (Fin 4) (g.val 0 0) := by
          ext i j; rw [hall i j]; by_cases h : i = j <;> simp [h]
        have hne : g.val 0 0 ≠ 0 := fun hz => g.det_ne_zero (by rw [hval, hz]; simp)
        have hpos : (0 : ℝ) < g.val 0 0 := lt_of_le_of_ne h0 hne.symm
        have hmem : Units.mk0 (g.val 0 0) hne ∈ posRealUnits := hpos
        refine ⟨Units.mk0 (g.val 0 0) hne, hmem, ?_⟩
        apply Units.ext
        simpa [scalarGL4Hom] using hval.symm
    rw [hEq]
    refine (isClosed_le continuous_const (hcont 0 0)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcont i j) ?_)
    by_cases h : i = j
    · simp only [ite_eq_left h]; exact hcont 0 0
    · simp only [ite_eq_right h]; exact continuous_const
  have hComm : ∀ x y : posCenterSubgroup4, x * y = y * x := by
    rintro ⟨_, a, _, rfl⟩ ⟨_, b, _, rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, mul_comm]
  realQuotientMeasureAbelian4 posCenterSubgroup4 hClosed hComm
    {z | z.val.val.det ∈ Set.Icc (1 : ℝ) (Real.exp 1)} 1

/-- Quotient Haar measure on `T_{4, 0} \ GL_4(ℝ)` calibrated by
`vol({diag(a₀, a₁, a₂, a₃) : ∀ i, |a_i| ∈ [1, e]}) = 2^4 = 16`. -/
def splitTorusQuotientMeasure4 : Measure (RealGL4 ⧸ splitTorus4) :=
  have hcont (i j : Fin 4) : Continuous (fun g : RealGL4 => g.val i j) := by
    fun_prop
  have hClosed : IsClosed (splitTorus4 : Set RealGL4) := by
    have hEq : (splitTorus4 : Set RealGL4) =
        ⋂ i : Fin 4, ⋂ j : Fin 4,
          {g : RealGL4 | g.val i j = if i = j then g.val i i else 0} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨d, rfl⟩ i j
        by_cases h : i = j
        · subst h; simp
        · simp [h, splitTorusHom4]
      · intro hg
        have hdiag : g.val = Matrix.diagonal (fun i => g.val i i) := by
          ext i j
          rw [hg i j]
          by_cases h : i = j
          · subst h; simp
          · simp [h]
        have hdet : (∏ i : Fin 4, g.val i i) ≠ 0 := by
          have hd := g.det_ne_zero
          rwa [hdiag, Matrix.det_diagonal] at hd
        have hi (i : Fin 4) : g.val i i ≠ 0 :=
          fun hz => hdet (Finset.prod_eq_zero (Finset.mem_univ i) hz)
        exact ⟨fun i => Units.mk0 (g.val i i) (hi i), Units.ext hdiag.symm⟩
    rw [hEq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcont i j) ?_
    by_cases h : i = j
    · simp only [ite_eq_left h]; exact hcont i i
    · simp only [ite_eq_right h]; exact continuous_const
  have hComm : ∀ x y : splitTorus4, x * y = y * x := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, mul_comm]
  realQuotientMeasureAbelian4 splitTorus4 hClosed hComm
    {t | ∀ i : Fin 4, |t.val.val i i| ∈ Set.Icc (1 : ℝ) (Real.exp 1)} 16

/-- Quotient Haar measure on `T_{2, 1} \ GL_4(ℝ)` calibrated by
`vol({|a₀|, |a₁|, x^2 + y^2 ∈ [1, e]}) = 2 · 2 · (2π) = 8π`. -/
def mixedTorusQuotientMeasure4 : Measure (RealGL4 ⧸ mixedTorus4) :=
  have hcont (i j : Fin 4) : Continuous (fun g : RealGL4 => g.val i j) := by
    fun_prop
  have hClosed : IsClosed (mixedTorus4 : Set RealGL4) := by
    have hEq : (mixedTorus4 : Set RealGL4) =
        ⋂ i : Fin 4, ⋂ j : Fin 4,
          {g : RealGL4 |
            g.val i j = mixedMat4 (g.val 0 0) (g.val 1 1) ⟨g.val 2 2, g.val 3 2⟩ i j} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨u₀, u₁, z⟩, rfl⟩ i j
        fin_cases i <;> fin_cases j <;> rfl
      · intro hg
        have hmat : g.val = mixedMat4 (g.val 0 0) (g.val 1 1) ⟨g.val 2 2, g.val 3 2⟩ :=
          Matrix.ext hg
        have hinv : g⁻¹.val * g.val = 1 := g.inv_val
        have hu₀ : g.val 0 0 ≠ 0 := fun h => by
          have h0 := congrFun (congrFun hinv 0) 0
          rw [hmat, Matrix.mul_apply, Fin.sum_univ_four] at h0
          simp [mixedMat4, h] at h0
        have hu₁ : g.val 1 1 ≠ 0 := fun h => by
          have h1 := congrFun (congrFun hinv 1) 1
          rw [hmat, Matrix.mul_apply, Fin.sum_univ_four] at h1
          simp [mixedMat4, h] at h1
        have hz : (⟨g.val 2 2, g.val 3 2⟩ : ℂ) ≠ 0 := fun h => by
          have h2 := congrFun (congrFun hinv 2) 2
          rw [hmat, h, Matrix.mul_apply, Fin.sum_univ_four] at h2
          simp [mixedMat4] at h2
        exact ⟨(Units.mk0 _ hu₀, Units.mk0 _ hu₁, Units.mk0 _ hz), Units.ext hmat.symm⟩
    rw [hEq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcont i j) ?_
    fin_cases i <;> fin_cases j <;>
      dsimp [mixedMat4] <;>
      first | exact hcont _ _ | exact (hcont _ _).neg | exact continuous_const
  have hComm : ∀ x y : mixedTorus4, x * y = y * x := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, mul_comm]
  realQuotientMeasureAbelian4 mixedTorus4 hClosed hComm
    {t | |t.val.val 0 0| ∈ Set.Icc (1 : ℝ) (Real.exp 1) ∧
      |t.val.val 1 1| ∈ Set.Icc (1 : ℝ) (Real.exp 1) ∧
      (t.val.val 2 2 ^ 2 + t.val.val 3 2 ^ 2) ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
    (8 * Real.pi)

/-- Quotient Haar measure on `T_{0, 2} \ GL_4(ℝ)` calibrated by
`vol({x₁^2 + y₁^2, x₂^2 + y₂^2 ∈ [1, e]}) = (2π)^2 = 4π^2`. -/
def ellipticTorusQuotientMeasure4 : Measure (RealGL4 ⧸ ellipticTorus4) :=
  have hcont (i j : Fin 4) : Continuous (fun g : RealGL4 => g.val i j) := by
    fun_prop
  have hClosed : IsClosed (ellipticTorus4 : Set RealGL4) := by
    have hEq : (ellipticTorus4 : Set RealGL4) =
        ⋂ i : Fin 4, ⋂ j : Fin 4,
          {g : RealGL4 |
            g.val i j = ellipticMat4 ⟨g.val 0 0, g.val 1 0⟩ ⟨g.val 2 2, g.val 3 2⟩ i j} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨z₁, z₂⟩, rfl⟩ i j
        fin_cases i <;> fin_cases j <;> rfl
      · intro hg
        have hmat : g.val = ellipticMat4 ⟨g.val 0 0, g.val 1 0⟩ ⟨g.val 2 2, g.val 3 2⟩ :=
          Matrix.ext hg
        have hinv : g⁻¹.val * g.val = 1 := g.inv_val
        have hz₁ : (⟨g.val 0 0, g.val 1 0⟩ : ℂ) ≠ 0 := fun h => by
          have h0 := congrFun (congrFun hinv 0) 0
          rw [hmat, h, Matrix.mul_apply, Fin.sum_univ_four] at h0
          simp [ellipticMat4] at h0
        have hz₂ : (⟨g.val 2 2, g.val 3 2⟩ : ℂ) ≠ 0 := fun h => by
          have h2 := congrFun (congrFun hinv 2) 2
          rw [hmat, h, Matrix.mul_apply, Fin.sum_univ_four] at h2
          simp [ellipticMat4] at h2
        exact ⟨(Units.mk0 _ hz₁, Units.mk0 _ hz₂), Units.ext hmat.symm⟩
    rw [hEq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcont i j) ?_
    fin_cases i <;> fin_cases j <;>
      dsimp [ellipticMat4] <;>
      first | exact hcont _ _ | exact (hcont _ _).neg | exact continuous_const
  have hComm : ∀ x y : ellipticTorus4, x * y = y * x := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, mul_comm]
  realQuotientMeasureAbelian4 ellipticTorus4 hClosed hComm
    {t | (t.val.val 0 0 ^ 2 + t.val.val 1 0 ^ 2) ∈ Set.Icc (1 : ℝ) (Real.exp 1) ∧
      (t.val.val 2 2 ^ 2 + t.val.val 3 2 ^ 2) ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
    (4 * Real.pi ^ 2)

/-- Genuine archimedean test function `f_∞ ∈ C_c^∞(Z_+ \ GL_4(ℝ))` (Deng–Espinosa
`arXiv:2603.21506v2`, Definition 1), smooth on the open invertible matrix manifold
`{A ∈ Mat_4(ℝ) : det A ≠ 0}` and compactly supported modulo `Z_+`. -/
structure IsAdmissibleArchTest4 (f_inf : RealGL4 → ℂ) : Prop where
  center_inv : ∀ (z : posCenterSubgroup4) (g : RealGL4), f_inf (z.val * g) = f_inf g
  smooth_ext : ∃ F : Matrix (Fin 4) (Fin 4) ℝ → ℂ,
    ContDiffOn ℝ (⊤ : ℕ∞) F {A : Matrix (Fin 4) (Fin 4) ℝ | A.det ≠ 0} ∧
      ∀ g : RealGL4, f_inf g = F g.val
  compact_mod_center : HasCompactSupport
    (InverseCoset.descend posCenterSubgroup4 f_inf center_inv)

/-- Genuine archimedean trace `Tr(1_{GL_4, ∞}(f_∞)) = ∫_{Z_+ \ GL_4(ℝ)} f_∞(g) dg_∞` of the
trivial representation of `GL_4(ℝ)`. -/
def archTrivialTrace4 (f_inf : RealGL4 → ℂ) : ℂ :=
  if h : ∀ (z : posCenterSubgroup4) (g : RealGL4), f_inf (z.val * g) = f_inf g then
    ∫ q : RealGL4 ⧸ posCenterSubgroup4,
      InverseCoset.descend posCenterSubgroup4 f_inf h q ∂archCenterQuotientMeasure4
  else 0

/-- Upper unitriangular `4 × 4` real matrix parametrized by its 6 strict superdiagonal entries. -/
def upperUnitriangularMat4 (n : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, n 0, n 1, n 2;
     0, 1,   n 3, n 4;
     0, 0,   1,   n 5;
     0, 0,   0,   1]

/-- Upper unitriangular `4 × 4` element of `GL_4(ℝ)` (`det = 1`). -/
def upperUnitriangularGL4 (n : Fin 6 → ℝ) : RealGL4 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (upperUnitriangularMat4 n) (by
    have htri : (upperUnitriangularMat4 n).IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp at hij <;> try omega
      all_goals rfl
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
    norm_num [upperUnitriangularMat4])

/-- Diagonal representative `diag(u₀, u₁, u₂, ε (u₀ u₁ u₂)⁻¹) ∈ T_{4, 0}` of determinant `ε = ±1`
on `Z_+ \ T_{4, 0}` for `u : Fin 3 → ℝ` with `u₀ u₁ u₂ ≠ 0`. -/
def splitSliceDiag4 (ε : ℝ) (hε : |ε| = 1) (u : Fin 3 → ℝ)
    (hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0) : RealGL4 :=
  have hprod : u 0 * u 1 * u 2 ≠ 0 := mul_ne_zero (mul_ne_zero hu.1 hu.2.1) hu.2.2
  have hε0 : ε ≠ 0 := fun hz => by simp [hz] at hε
  splitTorusHom4
    ![Units.mk0 (u 0) hu.1,
      Units.mk0 (u 1) hu.2.1,
      Units.mk0 (u 2) hu.2.2,
      Units.mk0 (ε * (u 0 * u 1 * u 2)⁻¹) (mul_ne_zero hε0 (inv_ne_zero hprod))]

/-- Square root `δ_B(diag(a₀, a₁, a₂, a₃))^{1/2} = |a₀|^{3/2} |a₁|^{1/2} |a₂|^{-1/2} |a₃|^{-3/2}`
of the standard upper-triangular Borel modular character on `T_{4, 0}`. -/
def borelModulusSqrt4 (a₀ a₁ a₂ a₃ : ℝ) : ℝ :=
  Real.rpow |a₀| ((3 : ℝ) / 2) * Real.rpow |a₁| ((1 : ℝ) / 2) *
    Real.rpow |a₂| (-(1 : ℝ) / 2) * Real.rpow |a₃| (-(3 : ℝ) / 2)

/-- Genuine archimedean trace `Tr(ξ_{GL_4, ∞}(f_∞))` of the normalized parabolically induced
representation `ξ_{GL_4, ∞} = Ind_{B(ℝ)}^{GL_4(ℝ)}(1)` with respect to `realGLWeighted 4`
(where `(∏_{j=1}^4 Γ_ℝ(j))⁻¹ = 2 π^4` is the exact `RealHaarDensity` Haar scalar between Iwasawa
`realGLHaar 4` and `realGLWeighted 4`). -/
def archPrincipalSeriesTrace4 (f_inf : RealGL4 → ℂ) : ℂ :=
  (((2 * Real.pi ^ 4 : ℝ) : ℂ)) *
    ∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ).attach,
      ∫ k : orthInGL 4,
        (∫ u : Fin 3 → ℝ,
          if hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 then
            let hε : |ε.1| = 1 := by
              rcases Finset.mem_insert.mp ε.2 with h1 | h2
              · simp [h1]
              · simp [Finset.mem_singleton.mp h2]
            let a := splitSliceDiag4 ε.1 hε u hu
            let a₃ := ε.1 * (u 0 * u 1 * u 2)⁻¹
            (((borelModulusSqrt4 (u 0) (u 1) (u 2) a₃ / |u 0 * u 1 * u 2| : ℝ) : ℂ)) *
              ∫ n : Fin 6 → ℝ,
                f_inf (k.val⁻¹ * a * upperUnitriangularGL4 n * k.val)
          else 0) ∂realCompactHaar 4

/-- Global product trace `Tr(1_{GL_4}(f^{p, k})) = Tr(1_{GL_4, ∞}(f_∞)) · ∏'_v Tr(1_{GL_4, v}(f_v^{p, k}))`. -/
def globalTrivialTrace4 (p : ℕ) (hp : p.Prime) (k : ℕ) (f_inf : RealGL4 → ℂ) : ℂ :=
  archTrivialTrace4 f_inf *
    ∏' v : FinPlace ℚ, localTrivialTrace4 v (beLocalHecke4 p hp k v)

/-- Global product trace `Tr(ξ_{GL_4}(f^{p, k})) = Tr(ξ_{GL_4, ∞}(f_∞)) · ∏'_v Tr(ξ_{GL_4, v}(f_v^{p, k}))`. -/
def globalPrincipalSeriesTrace4 (p : ℕ) (hp : p.Prime) (k : ℕ) (f_inf : RealGL4 → ℂ) : ℂ :=
  archPrincipalSeriesTrace4 f_inf *
    ∏' v : FinPlace ℚ, localPrincipalSeriesTrace4 v (beLocalHecke4 p hp k v)

/-- Genuine real orbital integral `O_{GL_4(ℝ)}(t, f_∞) = ∫_{H \ GL_4(ℝ)} f_∞(x⁻¹ t x) dẋ` on a
commutative Cartan subgroup `H ≤ GL_4(ℝ)`. -/
def abelianTorusOrbital4 (H : Subgroup RealGL4) (hComm : ∀ x y : H, x * y = y * x)
    (μ : Measure (RealGL4 ⧸ H)) (f_inf : RealGL4 → ℂ) (t : H) : ℂ :=
  ∫ q : RealGL4 ⧸ H,
    InverseCoset.descend H (fun x : RealGL4 => f_inf (x⁻¹ * t.val * x))
      (fun u g => by
        have hu : t.val * u.val = u.val * t.val := congrArg Subtype.val (hComm t u)
        have hu_inv : u.val⁻¹ * t.val = t.val * u.val⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← _root_.mul_assoc, ← hu, mul_inv_cancel_right]
        have hconj : ((u.val * g)⁻¹ * t.val * (u.val * g)) = (g⁻¹ * t.val * g) := by
          calc (u.val * g)⁻¹ * t.val * (u.val * g)
              = g⁻¹ * (u.val⁻¹ * t.val) * (u.val * g) := by
                rw [_root_.mul_inv_rev, mul_assoc g⁻¹]
            _ = g⁻¹ * (t.val * (u.val⁻¹ * u.val)) * g := by
                rw [hu_inv]; simp only [mul_assoc]
            _ = g⁻¹ * t.val * g := by simp
        rw [hconj])
      q ∂μ

/-- Genuine real orbital integral `O_{GL_4(ℝ)}(t, f_∞)` on the split torus `T_{4, 0}`. -/
def splitTorusOrbital4 (f_inf : RealGL4 → ℂ) (t : splitTorus4) : ℂ :=
  abelianTorusOrbital4 splitTorus4
    (by rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; apply Subtype.ext
        simp only [Subgroup.coe_mul, ← map_mul, mul_comm])
    splitTorusQuotientMeasure4 f_inf t

/-- Genuine real orbital integral `O_{GL_4(ℝ)}(t, f_∞)` on the mixed torus `T_{2, 1}`. -/
def mixedTorusOrbital4 (f_inf : RealGL4 → ℂ) (t : mixedTorus4) : ℂ :=
  abelianTorusOrbital4 mixedTorus4
    (by rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; apply Subtype.ext
        simp only [Subgroup.coe_mul, ← map_mul, mul_comm])
    mixedTorusQuotientMeasure4 f_inf t

/-- Genuine real orbital integral `O_{GL_4(ℝ)}(t, f_∞)` on the elliptic torus `T_{0, 2}`. -/
def ellipticTorusOrbital4 (f_inf : RealGL4 → ℂ) (t : ellipticTorus4) : ℂ :=
  abelianTorusOrbital4 ellipticTorus4
    (by rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; apply Subtype.ext
        simp only [Subgroup.coe_mul, ← map_mul, mul_comm])
    ellipticTorusQuotientMeasure4 f_inf t

/-- Real orbital integral `O_{GL_4(ℝ)}(b, c; f_∞)` evaluated at a regular characteristic polynomial
`steinbergCharPoly 4 b c` (`quarticDiscPoly b c ≠ 0`, `c ≠ 0`) via a torus representative `t` in
`T_{4, 0}, T_{2, 1},` or `T_{0, 2}` having characteristic polynomial `steinbergCharPoly 4 b c`
(Weyl-invariance / representative independence is proved as an explicit clause of the main claim). -/
def realOrbitalAtCoeff4 (f_inf : RealGL4 → ℂ) (b : Fin 3 → ℝ) (c : ℝ) : ℂ :=
  if h0 : ∃ t : splitTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c ∧
      quarticDiscPoly b c ≠ 0 then
    splitTorusOrbital4 f_inf h0.choose
  else if h1 : ∃ t : mixedTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c ∧
      quarticDiscPoly b c ≠ 0 then
    mixedTorusOrbital4 f_inf h1.choose
  else if h2 : ∃ t : ellipticTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c ∧
      quarticDiscPoly b c ≠ 0 then
    ellipticTorusOrbital4 f_inf h2.choose
  else 0

/-- Normalized archimedean orbital density `θ_∞^ε(b) = |Pol_4(b, ε)|^{1/2} O_{GL_4(ℝ)}(b, ε; f_∞)`
on `D_4^ε = {b ∈ ℝ^3 : Pol_4(b, ε) ≠ 0}` (extended by `0` on `{Pol_4(b, ε) = 0}`, matching
Deng–Espinosa `arXiv:2603.21506v2`, Definition 6). -/
def archNormalizedOrbital4 (f_inf : RealGL4 → ℂ) (ε : ℝ) (b : Fin 3 → ℝ) : ℂ :=
  if quarticDiscPoly b ε ≠ 0 then
    ((Real.sqrt |quarticDiscPoly b ε| : ℝ) : ℂ) * realOrbitalAtCoeff4 f_inf b ε
  else 0

/-- Archimedean orbital integral `O_{GL_4(ℝ)}(γ, f_∞)` of a rational regular elliptic element
`γ ∈ GL_4(ℚ)`, evaluated via its characteristic polynomial `X^4 - a₀ X^3 + a₁ X^2 - a₂ X + det γ`. -/
def archOrbitalIntegral4 (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) (f_inf : RealGL4 → ℂ) : ℂ :=
  let P : ℚ[X] := γ.val.charpoly
  let b : Fin 3 → ℝ := ![-(P.coeff 3 : ℝ), (P.coeff 2 : ℝ), -(P.coeff 1 : ℝ)]
  realOrbitalAtCoeff4 f_inf b (P.coeff 0 : ℝ)

/-- Global factorized orbital integral `vol(γ) · O_{GL_4(ℝ)}(γ, f_∞) · ∏'_v O_{GL_4(ℚ_v)}(γ, f_v^{p, k})`
of a regular elliptic conjugacy class `c ∈ RegularEllipticConjClass4`. -/
def regularEllipticClassTerm4 (p : ℕ) (hp : p.Prime) (k : ℕ) (f_inf : RealGL4 → ℂ)
    (c : RegularEllipticConjClass4) : ℂ :=
  let γ := c.2.choose
  let hγ := c.2.choose_spec.2
  ((centralizerTamagawaVolume4 γ hγ : ℝ) : ℂ) *
    archOrbitalIntegral4 γ f_inf *
    ∏' v : FinPlace ℚ, padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v)

/-- The regular elliptic part `I_{ell}^{reg}(f^{p, k}) = ∑_{[γ]_{ell}^{reg}} vol(γ) O(γ, f^{p, k})`
of the Arthur–Selberg trace formula for `GL_4(ℚ)`. -/
def regularEllipticTrace4 (p : ℕ) (hp : p.Prime) (k : ℕ) (f_inf : RealGL4 → ℂ) : ℂ :=
  ∑' c : RegularEllipticConjClass4, regularEllipticClassTerm4 p hp k f_inf c

/-! ## 4. Canonical Gaussian Mellin Cutoff, Overorder-Free AFE Kernels, Completion, and Shifted Contours -/

/-- Canonical odd Gaussian Mellin transform `F̃(z) = e^{z^2} / z` (holomorphic on `ℂ \ {0}`, simple
pole of residue `1` at `z = 0`, `F̃(-z) = -F̃(z)`, super-exponential vertical decay `e^{-t^2}`). -/
def gaussianMellinTilde (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) / z

/-- Canonical primary AFE cutoff `F(x) = (1 / √π) ∫_{(1/2) log x}^∞ e^{-w^2} dw` (`x > 0`), whose
Mellin transform is `gaussianMellinTilde z = e^{z^2} / z`. -/
def gaussianCutoffF (x : ℝ) : ℝ :=
  if 0 < x then
    (Real.sqrt Real.pi)⁻¹ * ∫ w in Set.Ioi (Real.log x / 2), Real.exp (-(w ^ 2))
  else 0

/-- Dual archimedean AFE kernel `H_{4, r₂}(y) = (1 / 2π) ∫_{-∞}^∞ (Γ_{Yun, r₂}(1/4 + i t) / Γ_{Yun, r₂}(3/4 - i t)) y^{-(1/4 + i t)} F̃(1/4 + i t) dt`
for `y > 0` and signature `r₂ ∈ {0, 1, 2}` (rapidly decaying as `y → +∞`). -/
def dualArchKernel4 (r₂ : ℕ) (y : ℝ) : ℂ :=
  if 0 < y then
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ,
        (quarticYunGamma r₂ (((1 : ℝ) / 4 : ℂ) + Complex.I * (t : ℂ)) /
          quarticYunGamma r₂ (((3 : ℝ) / 4 : ℂ) - Complex.I * (t : ℂ))) *
        ((y : ℂ) ^ (-(((1 : ℝ) / 4 : ℂ) + Complex.I * (t : ℂ)))) *
        gaussianMellinTilde (((1 : ℝ) / 4 : ℂ) + Complex.I * (t : ℂ))
  else 0

/-- Rescaled Hitchin–Steinberg map `x ↦ (p^{-k/4} x₀, p^{-2k/4} x₁, p^{-3k/4} x₂)` sending
characteristic-polynomial coefficients at determinant `ε p^k` to determinant `ε = ±1`. -/
def rescaleQuarticCoeff4 (p k : ℕ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => Real.rpow (p : ℝ) (-(((i.val + 1 : ℕ) * k : ℕ) : ℝ) / 4) * x i

/-- Zero-extended AFE kernel `Θ_{m, α}^ε(x) = Φ_{m, α}^ε(x) + m Ψ_{m, α}^ε(x)` on `ℝ^3`
for `m ≥ 1`, prime `p`, degree `k`, sign `ε ∈ {±1}`, and balance parameter `α ∈ (0, 1)`, where
rapid decay of `gaussianCutoffF (m / D^α)` and `dualArchKernel4 r₂ (m / D^{1-α})` as `D → 0^+`
kill temperate derivative singularities of `θ_∞^ε` across the swallowtail surface `{D = 0}`. -/
def smoothedAFEKernel4 (f_inf : RealGL4 → ℂ) (p k m : ℕ) (ε : ℤ) (α : ℝ)
    (x : Fin 3 → ℝ) : ℂ :=
  let c_real : ℝ := (ε : ℝ) * ((p : ℝ) ^ k)
  let D : ℝ := |quarticDiscPoly x c_real|
  if D = 0 then 0
  else
    let b := rescaleQuarticCoeff4 p k x
    let r₂ := quarticRealSignatureR2 b (ε : ℝ)
    archNormalizedOrbital4 f_inf (ε : ℝ) b *
      (((gaussianCutoffF ((m : ℝ) / Real.rpow D α) : ℝ) : ℂ) +
        (((m : ℝ) / Real.sqrt D : ℝ) : ℂ) *
          dualArchKernel4 r₂ ((m : ℝ) / Real.rpow D (1 - α)))

/-- Reducible-lattice boundary completion term `Σ_α^{(4)}(f^{p, k})` summing the smoothed AFE
series over all non-elliptic integer tuples `a ∈ ℤ^3 \ V_4(ε p^k)` (noting singular points `D = 0`
contribute `0` termwise; Deng–Espinosa `arXiv:2603.21506v2`, §7.1 & Theorem 6). -/
def boundaryCompletionSum4 (f_inf : RealGL4 → ℂ) (p k : ℕ) (α : ℝ) : ℂ :=
  ∑ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
    ∑' m : ℕ,
      ∑' a : {a : Fin 3 → ℤ // a ∉ contributingQuarticLocus (ε * ((p : ℤ) ^ k))},
        ((quarticReducedCoeffZ a.1 (ε * ((p : ℤ) ^ k)) (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
          smoothedAFEKernel4 f_inf p k (m + 1) ε α (fun i => (a.1 i : ℝ))

/-- 3D Euclidean Fourier transform `Θ̂_{m, α}^ε(ξ) = ∫_{ℝ^3} Θ_{m, α}^ε(x) e^{-2π i (x · ξ)} dx`
at scaled frequency `ξ ∈ ℝ^3`. -/
def smoothedAFEFourier4 (f_inf : RealGL4 → ℂ) (p k m : ℕ) (ε : ℤ) (α : ℝ)
    (ξ : Fin 3 → ℝ) : ℂ :=
  ∫ x : Fin 3 → ℝ,
    smoothedAFEKernel4 f_inf p k m ε α x *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((∑ i : Fin 3, x i * ξ i : ℝ) : ℂ))

/-- Nonzero 3D Poisson dual-frequency contribution `Σ_α^{(4)}(ξ ≠ 0)` summed over `m ≥ 1` and
`0 ≠ ξ ∈ ℤ^3` with the mod-`m` Kloosterman-type exponential sum
`m^{-3} ∑_{a₀ ∈ (ℤ / m ℤ)^3} C_4(a₀, ε p^k; m) e^{2π i (a₀ · ξ) / m}`. -/
def nonzeroDualPoissonSum4 (f_inf : RealGL4 → ℂ) (p k : ℕ) (α : ℝ) : ℂ :=
  ∑ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
    ∑' m : ℕ,
      let M := m + 1
      (((M : ℂ) ^ 4)⁻¹) *
        ∑' ξ : {ξ : Fin 3 → ℤ // ξ ≠ 0},
          (∑ a₀ : Fin 3 → Fin M,
            (quarticReducedCoeffZ (fun i => (a₀ i : ℤ)) (ε * ((p : ℤ) ^ k)) M : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((∑ i : Fin 3, ((a₀ i : ℕ) : ℤ) * ξ.1 i : ℤ) : ℝ) : ℂ) / (M : ℂ))) *
          smoothedAFEFourier4 f_inf p k M ε α (fun i => (ξ.1 i : ℝ) / (M : ℝ))

/-- Zero-frequency meromorphic Dedekind/Riemann zeta ratio
`𝔻_4(w; p^k) = (∏_{j=2}^4 ζ(j w) / ζ((j - 1) w + 1)) · [k + 3 choose 3]_{p^{-w}}`. -/
def zeroFreqZetaSeries4 (p k : ℕ) (w : ℂ) : ℂ :=
  ((riemannZeta (2 * w) * riemannZeta (3 * w) * riemannZeta (4 * w)) /
    (riemannZeta (w + 1) * riemannZeta (2 * w + 1) * riemannZeta (3 * w + 1))) *
    qBinom k 3 ((p : ℂ) ^ (-w))

/-- Real discriminant Mellin moment `A_4^ε(w) = ∫_{ℝ^3} θ_∞^ε(b) |Pol_4(b, ε)|^w db` (holomorphic on
`Re(w) > -3/4`), decomposed by real signature `r₂ ∈ {0, 1, 2}` for the dual integral. -/
def archDiscMomentBySig4 (f_inf : RealGL4 → ℂ) (ε : ℝ) (r₂ : ℕ) (w : ℂ) : ℂ :=
  ∫ b : Fin 3 → ℝ,
    if quarticRealSignatureR2 b ε = r₂ ∧ quarticDiscPoly b ε ≠ 0 then
      archNormalizedOrbital4 f_inf ε b * (((|quarticDiscPoly b ε| : ℝ) : ℂ) ^ w)
    else 0

/-- Full real discriminant Mellin moment `A_4(w) = ∑_{ε = ±1} ∫_{ℝ^3} θ_∞^ε(b) |Pol_4(b, ε)|^w db`. -/
def archDiscMomentTotal4 (f_inf : RealGL4 → ℂ) (w : ℂ) : ℂ :=
  ∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
    ∫ b : Fin 3 → ℝ,
      if quarticDiscPoly b ε ≠ 0 then
        archNormalizedOrbital4 f_inf ε b * (((|quarticDiscPoly b ε| : ℝ) : ℂ) ^ w)
      else 0

/-- Primary zero-frequency Mellin-Barnes integrand `ℐ_{1, α}^{(4)}(z)` on `Re(z) = σ`. -/
def zeroModeIntegrand1 (f_inf : RealGL4 → ℂ) (p k : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  zeroFreqZetaSeries4 p k (1 + z) *
    ((p : ℂ) ^ ((((3 : ℝ) / 2 * (k : ℝ) : ℝ) : ℂ) + ((3 * (k : ℝ) * α : ℝ) : ℂ) * z)) *
    archDiscMomentTotal4 f_inf ((α : ℂ) * z) *
    gaussianMellinTilde z

/-- Dual zero-frequency Mellin-Barnes integrand `ℐ_{2, α}^{(4)}(u)` summed over `ε ∈ {±1}` and
`r₂ ∈ {0, 1, 2}`. -/
def zeroModeIntegrand2 (f_inf : RealGL4 → ℂ) (p k : ℕ) (α : ℝ) (u : ℂ) : ℂ :=
  let β : ℝ := 1 - α
  zeroFreqZetaSeries4 p k u *
    ((p : ℂ) ^ (((3 * (k : ℝ) * β : ℝ) : ℂ) * u)) *
    (∑ r₂ ∈ Finset.range 3,
      (quarticYunGamma r₂ u / quarticYunGamma r₂ (1 - u)) *
        (∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
          archDiscMomentBySig4 f_inf ε r₂ (-((1 : ℂ) / 2) + (β : ℂ) * u))) *
    gaussianMellinTilde u

/-- Shifted primary vertical contour integral `𝒬_{1, σ₁, α}^{(4)}(f^{p, k}) = (1 / 2π) ∫_{-∞}^∞ ℐ_{1, α}^{(4)}(σ₁ + i t) dt`
for `max(-1, -3 / (4 α)) < σ₁ < -3 / 4`. -/
def shiftedContourQ1 (f_inf : RealGL4 → ℂ) (p k : ℕ) (α σ₁ : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t : ℝ, zeroModeIntegrand1 f_inf p k α ((σ₁ : ℂ) + Complex.I * (t : ℂ))

/-- Oriented indented vertical contour integral `(2π i)⁻¹ ∫_{Γ_{η, ε_u, T₀}} fn(u) du` along
`Re(u) = η` (`|t| > T₀`) indented to the left around `0` via the three segments
`[η - i T₀ → -ε_u - i T₀]`, `[-ε_u - i T₀ → -ε_u + i T₀]`, and `[-ε_u + i T₀ → η + i T₀]`
(matching `Γ_{η, ε, T}` of Deng–Espinosa `arXiv:2603.21506v2`, §9.2). -/
def indentedVerticalContour (fn : ℂ → ℂ) (η ε_u T₀ : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t in {t : ℝ | T₀ < |t|}, fn ((η : ℂ) + Complex.I * (t : ℂ)))) +
    (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
      ((∫ x in (-ε_u)..η, fn ((x : ℂ) + Complex.I * (T₀ : ℂ))) -
       (∫ x in (-ε_u)..η, fn ((x : ℂ) - Complex.I * (T₀ : ℂ))))) +
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t in (-T₀)..T₀, fn ((-(ε_u : ℂ)) + Complex.I * (t : ℂ))))

/-- Shifted dual indented contour integral `𝒬_{2, η, ε_u, T₀, α}^{(4)}(f^{p, k})` along `Re(u) = η`
(`0 < η < 1/4`) indented to the left of `u = 0` along `[-ε_u, η] × [-T₀, T₀]`
(matching `Γ_{η, ε, T}` of Deng–Espinosa `arXiv:2603.21506v2`, §9.2). -/
def shiftedContourQ2 (f_inf : RealGL4 → ℂ) (p k : ℕ) (α η ε_u T₀ : ℝ) : ℂ :=
  indentedVerticalContour (zeroModeIntegrand2 f_inf p k α) η ε_u T₀

/-- Residue coefficient `κ_{m, k, p}^{(4)} = Res_{u = 1/m} 𝔻_4(u; p^k)` for `m ∈ {2, 3, 4}`. -/
def zeroFreqResidueKappa4 (p k m : ℕ) : ℂ :=
  ((1 : ℂ) / (m : ℂ)) *
    ((∏ j ∈ (Finset.Icc 2 4).erase m, riemannZeta ((j : ℂ) / (m : ℂ))) /
      (riemannZeta (1 + (1 : ℂ) / (m : ℂ)) *
       riemannZeta (1 + (2 : ℂ) / (m : ℂ)) *
       riemannZeta (1 + (3 : ℂ) / (m : ℂ)))) *
    qBinom k 3 ((p : ℂ) ^ (-(1 : ℂ) / (m : ℂ)))

/-- Primary intermediate pole residue `ℛ_{1, -(m-1)/m, α}^{(4)}(f^{p, k}) = Res_{z = -(m-1)/m} ℐ_{1, α}^{(4)}(z)`
for `m ∈ {2, 3, 4}`. -/
def primaryPoleResidue4 (f_inf : RealGL4 → ℂ) (p k m : ℕ) (α : ℝ) : ℂ :=
  let z_m : ℂ := -(((m - 1 : ℕ) : ℂ) / (m : ℂ))
  zeroFreqResidueKappa4 p k m *
    ((p : ℂ) ^ ((((3 : ℝ) / 2 * (k : ℝ) : ℝ) : ℂ) + ((3 * (k : ℝ) * α : ℝ) : ℂ) * z_m)) *
    archDiscMomentTotal4 f_inf ((α : ℂ) * z_m) *
    gaussianMellinTilde z_m

/-- Dual intermediate pole residue `𝒫_{m, α}^{(4)}(f^{p, k}) = Res_{u = 1/m} ℐ_{2, α}^{(4)}(u)`
for `m ∈ {2, 3, 4}`. -/
def dualPoleResidue4 (f_inf : RealGL4 → ℂ) (p k m : ℕ) (α : ℝ) : ℂ :=
  let β : ℝ := 1 - α
  let u_m : ℂ := (1 : ℂ) / (m : ℂ)
  zeroFreqResidueKappa4 p k m *
    ((p : ℂ) ^ (((3 * (k : ℝ) * β : ℝ) : ℂ) * u_m)) *
    (∑ r₂ ∈ Finset.range 3,
      (quarticYunGamma r₂ u_m / quarticYunGamma r₂ (1 - u_m)) *
        (∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
          archDiscMomentBySig4 f_inf ε r₂ (-((1 : ℂ) / 2) + (β : ℂ) * u_m))) *
    gaussianMellinTilde u_m

/-- Combined rank-4 intermediate zeta-pole contribution `𝒞_{m, α}^{(4)}(f^{p, k}) = ℛ_{1, -(m-1)/m, α}^{(4)}(f^{p, k}) + 𝒫_{m, α}^{(4)}(f^{p, k})`
for `m ∈ {2, 3, 4}` (canceling identically at `m = 2`, leaving `𝒞_{3, α}^{(4)}` and `𝒞_{4, α}^{(4)}`). -/
def combinedIntermediatePole4 (f_inf : RealGL4 → ℂ) (p k m : ℕ) (α : ℝ) : ℂ :=
  primaryPoleResidue4 f_inf p k m α + dualPoleResidue4 f_inf p k m α

end
end TruthMines.Results.GL4BeyondEndoscopy
