-- SPDX-License-Identifier: MIT
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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

/-!
# Problem Vocabulary for $\mathrm{GL}_3(\mathbb{Q})$ Beyond Endoscopy Nonzero-Frequency Cancellation

Non-proxy definitions for the regular elliptic Arthur–Selberg trace distribution, determinant-shell
spherical Hecke operators, local and global centralizer measures, monogenic cubic Yun $L$-functions
(reusing `HigherRankBeyondEndoscopy.globalReducedIdealCoeff ℚ 3` directly), real two-torus
($T_{3, 0}$ and $T_{1, 1}$) orbital densities on `RealGL3 = GL_3(ℝ)`, and two-dimensional
Poisson-summation dual/contour/completion terms for $\mathrm{GL}_3(\mathbb{Q})$ following
Taiwang Deng and Malors Espinosa (`arXiv:2603.21506v2`, Definitions 1–6 & §§7–9).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GL3BeyondEndoscopyCancellation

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

noncomputable section

/-! ## 1. Finite-Place Determinant-Shell Hecke Operators and Representation Traces -/

/-- Canonical bijection between finite places of `ℚ` and rational primes. -/
def ratFinPlaceEquiv : FinPlace ℚ ≃ Nat.Primes :=
  Equiv.ofBijective (FinPlace.resPrime (K := ℚ))
    ⟨FinPlace.resPrime_injective (Module.finrank_self ℚ), FinPlace.resPrime_surjective⟩

/-- The finite place of `ℚ` attached to a rational prime `p`. -/
def ratPlaceOfPrime (p : ℕ) (hp : p.Prime) : FinPlace ℚ :=
  ratFinPlaceEquiv.symm ⟨p, hp⟩

/-- Finite set of all ascending nonnegative Cartan weights `0 ≤ ℓ₀ ≤ ℓ₁ ≤ ℓ₂` of total
determinant valuation `ℓ₀ + ℓ₁ + ℓ₂ = k`, parametrizing the `GL_3(ℤ_v)` double cosets inside
the integral matrix shell `M_{v, k} = {g ∈ Mat_3(ℤ_v) ∩ GL_3(ℚ_v) : ord_v(det g) = k}`. -/
def detShellCartanWeights3 (k : ℕ) : Finset (AscendingWeight 3) :=
  ((Fintype.piFinset fun _ : Fin 3 => Finset.range (k + 1)).filter
    (fun w : Fin 3 → ℕ => Monotone w ∧ ∑ i : Fin 3, w i = k)).attach.map
    ⟨fun w => ⟨fun i => (w.1 i : ℤ),
        fun _ _ hij => Int.ofNat_le.mpr ((Finset.mem_filter.mp w.2).2.1 hij)⟩,
      fun w₁ w₂ h => by
        apply Subtype.ext
        funext i
        exact Int.ofNat.inj (congrFun (congrArg Subtype.val h) i)⟩

/-- Genuine unnormalized double-coset indicator operator `1_{M_{v, k}} ∈ LocalHecke 3 v` of the
determinant-`k` integral matrix shell in `FinitePlaceGL 3 v`. -/
def detShellIndicatorHecke3 (v : FinPlace ℚ) (k : ℕ) : LocalHecke 3 v :=
  ∑ ell ∈ detShellCartanWeights3 k, cartanOperator v ell

/-- Genuine Beyond Endoscopy normalized determinant-shell Hecke operator
`f_v^{(k)} = q_v^{-k} 1_{M_{v, k}} ∈ LocalHecke 3 v` (Deng–Espinosa `arXiv:2603.21506v2`,
Definition 1). -/
def detShellHeckeOperator3 (v : FinPlace ℚ) (k : ℕ) : LocalHecke 3 v :=
  ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (2 * k) : ℂ)) • detShellIndicatorHecke3 v k

/-- Global finite-place spherical Hecke family `f_v^{p, k} ∈ LocalHecke 3 v`: equal to
`detShellHeckeOperator3 v k` at `v = v_p` and the hyperspecial unit `1` at all `v ≠ v_p`. -/
def beLocalHecke3 (p : ℕ) (hp : p.Prime) (k : ℕ) (v : FinPlace ℚ) : LocalHecke 3 v :=
  if v = ratPlaceOfPrime p hp then detShellHeckeOperator3 v k else 1

/-- Complete homogeneous symmetric polynomial `h_k(X₀, X₁, X₂)` embedded into the genuine
rank-3 Satake invariant algebra `SymmetricLaurent 3`. -/
def hsymmLaurent3 (k : ℕ) : SymmetricLaurent 3 :=
  symmetricPolynomialToLaurent 3
    ⟨MvPolynomial.hsymm (σ := Fin 3) (R := ℂ) k,
      MvPolynomial.hsymm_isSymmetric (σ := Fin 3) (R := ℂ) k⟩

/-- Pointwise indicator on `FinitePlaceGL 3 v` of the integral determinant-`r` matrix shell
`M_{v, r} = {g ∈ GL_3(ℚ_v) : g ∈ Mat_3(ℤ_v) ∧ ord_v(det g) = r}`. -/
def detShellMatrixIndicator3 (v : FinPlace ℚ) (r : ℕ) (g : FinitePlaceGL 3 v) : ℂ :=
  if g ∈ GodementJacquet.integralMatrixTest v ∧
      v.ord (Matrix.GeneralLinearGroup.det g) = (r : ℤ) then 1 else 0

/-- Underlying local test function `f_v^{p, k} : FinitePlaceGL 3 v → ℂ` of the Beyond Endoscopy
test family at prime `p` and degree `k` (Deng–Espinosa `arXiv:2603.21506v2`, Definition 1). -/
def beLocalTestFunction3 (p : ℕ) (hp : p.Prime) (k : ℕ) (v : FinPlace ℚ)
    (g : FinitePlaceGL 3 v) : ℂ :=
  if v = ratPlaceOfPrime p hp then
    ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (2 * k) : ℂ)) * detShellMatrixIndicator3 v k g
  else detShellMatrixIndicator3 v 0 g

/-- One-dimensional trivial representation `1_{GL_3(ℚ_v)}` of `FinitePlaceGL 3 v` on `ℂ`. -/
def trivialLocalRep3 (v : FinPlace ℚ) : Representation ℂ (FinitePlaceGL 3 v) ℂ := 1

/-- Genuine linear-operator trace `Tr(1_{GL_3, v}(t))` of `t : LocalHecke 3 v` acting on the
hyperspecial fixed space `sphericalInvariants v (trivialLocalRep3 v)`. -/
def localTrivialTrace3 (v : FinPlace ℚ) (t : LocalHecke 3 v) : ℂ :=
  LinearMap.trace ℂ (sphericalInvariants v (trivialLocalRep3 v))
    (localHeckeAction v (trivialLocalRep3 v) t)

/-- Genuine linear-operator trace `Tr(ξ_{GL_3, v}(t))` of `t : LocalHecke 3 v` acting on the
spherical line `UnramifiedSphericalSpace v (fun _ => 1)` of the normalized unramified zero-parameter
principal series `ξ_{GL_3, v} = Ind_{B(ℚ_v)}^{GL_3(ℚ_v)}(1)`. -/
def localPrincipalSeriesTrace3 (v : FinPlace ℚ) (t : LocalHecke 3 v) : ℂ :=
  LinearMap.trace ℂ (UnramifiedSphericalSpace v (fun _ : Fin 3 => (1 : ℂˣ)))
    (principalHeckeAction v (fun _ : Fin 3 => (1 : ℂˣ)) t)

/-! ## 2. Cubic Hitchin–Steinberg Base, Regular Elliptic Classes, $p$-adic Orbital Integrals, and Yun $L$-Series -/

/-- Exact cubic discriminant polynomial `Pol_3(b, c) = disc(steinbergCharPoly 3 b c)` of the
monic cubic polynomial `X^3 - b₀ X^2 + b₁ X - c` (Deng–Espinosa `arXiv:2603.21506v2`, §3.2). -/
def cubicDiscPoly {R : Type*} [CommRing R] (b : Fin 2 → R) (c : R) : R :=
  (b 0) ^ 2 * (b 1) ^ 2 - 4 * (b 1) ^ 3 - 4 * (b 0) ^ 3 * c + 18 * b 0 * b 1 * c - 27 * c ^ 2

/-- A rational matrix `γ ∈ GL_3(ℚ)` is regular elliptic if and only if its characteristic
polynomial is irreducible over `ℚ` (Deng–Espinosa `arXiv:2603.21506v2`, Definition 2). -/
def IsRegularEllipticGL3Q (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ) : Prop :=
  Irreducible γ.val.charpoly

/-- Type of regular elliptic `GL_3(ℚ)`-conjugacy classes. -/
def RegularEllipticConjClass3 : Type :=
  {c : ConjClasses (Matrix.GeneralLinearGroup (Fin 3) ℚ) //
    ∃ γ : Matrix.GeneralLinearGroup (Fin 3) ℚ,
      ConjClasses.mk γ = c ∧ IsRegularEllipticGL3Q γ}

/-- Canonical embedding `GL_3(ℚ) →* FinitePlaceGL 3 v`. -/
def embedFinitePlaceGL3 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
    FinitePlaceGL 3 v :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ (Place.fin v).Completion) γ

/-- Local centralizer subgroup `T_γ(ℚ_v) = Z_{GL_3(ℚ_v)}(γ)` inside `FinitePlaceGL 3 v`. -/
def localCentralizerGL3 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
    Subgroup (FinitePlaceGL 3 v) :=
  Subgroup.centralizer ({embedFinitePlaceGL3 v γ} : Set (FinitePlaceGL 3 v))

/-- Integral unit locus `T_γ(ℤ_v) = {t ∈ T_γ(ℚ_v) : charpoly(t) ∈ ℤ_v[X] ∧ |det t|_v = 1}`
(matching `𝓞_{E_γ, v}ˣ` in Deng–Espinosa `arXiv:2603.21506v2`, §2.3). -/
def integralCentralizerUnits3 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
    Set (localCentralizerGL3 v γ) :=
  {t | (∀ j : ℕ, ‖t.val.val.charpoly.coeff j‖ ≤ 1) ∧ ‖t.val.val.det‖ = 1}

/-- Haar measure on `localCentralizerGL3 v γ` normalized so `integralCentralizerUnits3 v γ` has
volume `1`. -/
def localCentralizerHaar3 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
    Measure (localCentralizerGL3 v γ) :=
  letI : LocallyCompactSpace (FinitePlaceGL 3 v) :=
    (RankinSelberg.finitePlaceIntegralPositiveCompact 3 v).locallyCompactSpace_of_group
  have hClosed : IsClosed (localCentralizerGL3 v γ : Set (FinitePlaceGL 3 v)) := by
    change IsClosed {x : FinitePlaceGL 3 v |
      ∀ g ∈ ({embedFinitePlaceGL3 v γ} : Set (FinitePlaceGL 3 v)), g * x = x * g}
    simp only [Set.mem_singleton_iff, forall_eq]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  letI : LocallyCompactSpace (localCentralizerGL3 v γ) :=
    hClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI : BorelSpace (localCentralizerGL3 v γ) := Subtype.borelSpace _
  let μ : Measure (localCentralizerGL3 v γ) := Measure.haar
  ENNReal.ofReal (Place.positiveOrOne (μ.real (integralCentralizerUnits3 v γ))⁻¹) • μ

/-- Genuine Weil quotient measure on `FinitePlaceGL 3 v ⧸ localCentralizerGL3 v γ` induced by
hyperspecial-unit Haar `finitePlaceSphericalHaar 3 v` on `GL_3(ℚ_v)` and `localCentralizerHaar3 v γ`
on `T_γ(ℚ_v)`. -/
def localOrbitalQuotientMeasure3 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
    Measure (FinitePlaceGL 3 v ⧸ localCentralizerGL3 v γ) :=
  letI : SecondCountableTopology (FinitePlaceGL 3 v) := generalLinearGroup_secondCountable 3
  CompactOpenWeil.quotientMeasure (localCentralizerGL3 v γ) (Hyperspecial 3 v)
    (RankinSelberg.finitePlaceSphericalHaar 3 v) (localCentralizerHaar3 v γ)

/-- Genuine non-archimedean local orbital integral
`O_{GL_3(ℚ_v)}(γ, f_v) = ∫_{T_γ(ℚ_v) \ GL_3(ℚ_v)} f_v(x⁻¹ γ x) dẋ_v`. -/
def padicOrbitalIntegral3 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ)
    (f_v : FinitePlaceGL 3 v → ℂ) : ℂ :=
  ∫ q : FinitePlaceGL 3 v ⧸ localCentralizerGL3 v γ,
    InverseCoset.descend (localCentralizerGL3 v γ)
      (fun x : FinitePlaceGL 3 v => f_v (x⁻¹ * embedFinitePlaceGL3 v γ * x))
      (fun u g => by
        have hu : embedFinitePlaceGL3 v γ * u.val = u.val * embedFinitePlaceGL3 v γ :=
          Subgroup.mem_centralizer_iff.mp u.2 _ (Set.mem_singleton _)
        have hu_inv : u.val⁻¹ * embedFinitePlaceGL3 v γ = embedFinitePlaceGL3 v γ * u.val⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← _root_.mul_assoc, ← hu, mul_inv_cancel_right]
        have hconj : ((u.val * g)⁻¹ * embedFinitePlaceGL3 v γ * (u.val * g)) =
            (g⁻¹ * embedFinitePlaceGL3 v γ * g) := by
          calc (u.val * g)⁻¹ * embedFinitePlaceGL3 v γ * (u.val * g)
              = g⁻¹ * (u.val⁻¹ * embedFinitePlaceGL3 v γ) * (u.val * g) := by
                rw [_root_.mul_inv_rev, mul_assoc g⁻¹]
            _ = g⁻¹ * (embedFinitePlaceGL3 v γ * (u.val⁻¹ * u.val)) * g := by
                rw [hu_inv]; simp only [mul_assoc]
            _ = g⁻¹ * embedFinitePlaceGL3 v γ * g := by simp
        rw [hconj])
      q ∂localOrbitalQuotientMeasure3 v γ

/-- Global centralizer Tamagawa/regulator volume `vol(γ) = vol(dμ, E_γˣ \ 𝔸_{E_γ}^{×, 1})` of a
regular elliptic element `γ ∈ GL_3(ℚ)`, extracted from `Idele.classSlice` of the cubic number field
`E_γ = ℚ[X] ⧸ (charpoly γ)` across `[1, e]` (Deng–Espinosa `arXiv:2603.21506v2`, Proposition 13). -/
def centralizerTamagawaVolume3 (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ)
    (hγ : IsRegularEllipticGL3Q γ) : ℝ :=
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

/-- Reduced monogenic cubic Dirichlet coefficient `C_3(a, c; m)` (`m ≥ 1`), defined directly via
`HigherRankBeyondEndoscopy.globalReducedIdealCoeff ℚ 3` at the principal ideal `(m) ◁ 𝓞 ℚ`
so that `∑_{m ≥ 1} C_3(a, c; m) m^{-s} = J_{R_{a, c}}(s) / ζ_ℚ(s) = L(s, R_{a, c})` on `Re(s) > 1`
(Deng–Espinosa `arXiv:2608.22431v1`, Corollary 9.1). -/
def cubicReducedCoeff3 (a : Fin 2 → ℤ) (c : ℤ) (m : ℕ) : ℤ :=
  if m = 0 then 0
  else globalReducedIdealCoeff ℚ 3
    (fun i => ((a i : ℤ) : 𝓞 ℚ)) ((c : ℤ) : 𝓞 ℚ) (Ideal.span {((m : ℕ) : 𝓞 ℚ)})

/-- Contributing regular elliptic integer parameter locus `V_3(c) ⊂ ℤ^2` where
`steinbergCharPoly 3 a c = X^3 - a₀ X^2 + a₁ X - c` is irreducible over `ℚ`
(Deng–Espinosa `arXiv:2603.21506v2`, §4.1). -/
def contributingCubicLocus (c : ℤ) : Set (Fin 2 → ℤ) :=
  {a | Irreducible ((steinbergCharPoly 3 a c).map (Int.castRingHom ℚ))}

/-- Open real split cubic signature chamber `Ω_{3, 0}(c) = {b ∈ ℝ^2 : Pol_3(b, c) > 0}`
(`r₁ = 3, r₂ = 0`: three distinct real roots). -/
def IsSplitCubicPoint (b : Fin 2 → ℝ) (c : ℝ) : Prop :=
  0 < cubicDiscPoly b c

/-- Open real mixed cubic signature chamber `Ω_{1, 1}(c) = {b ∈ ℝ^2 : Pol_3(b, c) < 0}`
(`r₁ = 1, r₂ = 1`: one real root and one non-real conjugate pair). -/
def IsMixedCubicPoint (b : Fin 2 → ℝ) (c : ℝ) : Prop :=
  cubicDiscPoly b c < 0

/-- Number `r₂ ∈ {0, 1}` of complex-conjugate non-real root pairs of `steinbergCharPoly 3 b c`
on the regular locus `cubicDiscPoly b c ≠ 0`. -/
def cubicRealSignatureR2 (b : Fin 2 → ℝ) (c : ℝ) : ℕ :=
  if IsSplitCubicPoint b c then 0 else 1

/-- Archimedean Gamma factor `Γ_{Yun, r₂}(s) = Γ_{E, ∞}(s) / Γ_{ℚ, ∞}(s) = Γ_ℝ(s)^{2 - r₂} Γ_ℝ(s + 1)^{r₂}`
of Yun's reduced cubic `L`-function `L(s, R) = J_R(s) / ζ_ℚ(s)` (`r₂ ∈ {0, 1}`). -/
def cubicYunGamma (r₂ : ℕ) (s : ℂ) : ℂ :=
  (Complex.Gammaℝ s) ^ (2 - r₂) * (Complex.Gammaℝ (s + 1)) ^ r₂

/-- Completed cubic Yun `L`-function `Λ^{Yun}(s, R_{a, c}) = |Pol_3(a, c)|^{s / 2} Γ_{Yun, r₂}(s) L(s)`. -/
def completedCubicYunL (a : Fin 2 → ℤ) (c : ℤ) (L_fn : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((|cubicDiscPoly (fun i => (a i : ℝ)) (c : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
    cubicYunGamma (cubicRealSignatureR2 (fun i => (a i : ℝ)) (c : ℝ)) s * L_fn s

/-! ## 3. Archimedean Test Functions, Two Real Cartan Tori, Real Orbital Integrals, and Representation Traces -/

/-- Ambient real rank-3 general linear group `GL_3(ℝ)`. -/
abbrev RealGL3 : Type := Matrix.GeneralLinearGroup (Fin 3) ℝ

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

/-- Scalar matrix homomorphism `ℝˣ →* GL_3(ℝ)`, `ρ ↦ ρ I_3`. -/
def scalarGL3Hom : ℝˣ →* RealGL3 :=
  Units.map (Matrix.scalar (Fin 3)).toMonoidHom

/-- Positive scalar center `Z_+ = {ρ I_3 : ρ > 0} ≤ GL_3(ℝ)`. -/
def posCenterSubgroup3 : Subgroup RealGL3 :=
  posRealUnits.map scalarGL3Hom

/-- Diagonal matrix homomorphism `(ℝˣ)^3 →* GL_3(ℝ)`. -/
def splitTorusHom3 : (Fin 3 → ℝˣ) →* RealGL3 where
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

/-- Split real diagonal Cartan torus `T_{3, 0} ≅ (ℝˣ)^3` inside `GL_3(ℝ)` (`|W(T_{3, 0})| = 6`). -/
def splitTorus3 : Subgroup RealGL3 :=
  splitTorusHom3.range

/-- Block-diagonal `3 × 3` real matrix `diag(u₀, [Re z, -Im z; Im z, Re z])`. -/
def mixedMat3 (u₀ : ℝ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![u₀, 0,    0;
     0,  z.re, -z.im;
     0,  z.im, z.re]

/-- Mixed Cartan torus homomorphism `ℝˣ × ℂˣ →* GL_3(ℝ)`. -/
def mixedTorusHom3 : (ℝˣ × ℂˣ) →* RealGL3 :=
  have hmul (u₀ v₀ : ℝ) (z w : ℂ) :
      mixedMat3 u₀ z * mixedMat3 v₀ w = mixedMat3 (u₀ * v₀) (z * w) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [mixedMat3, Complex.mul_re, Complex.mul_im] <;> ring
  have hone : mixedMat3 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mixedMat3]
  { toFun := fun p =>
      ⟨mixedMat3 (p.1 : ℝ) (p.2 : ℂ),
       mixedMat3 ((p.1⁻¹ : ℝˣ) : ℝ) ((p.2⁻¹ : ℂˣ) : ℂ),
       by rw [hmul]; simp [hone],
       by rw [hmul]; simp [hone]⟩
    map_one' := Units.ext hone
    map_mul' := fun p q => Units.ext (hmul _ _ _ _).symm }

/-- Mixed real Cartan torus `T_{1, 1} ≅ ℝˣ × ℂˣ` inside `GL_3(ℝ)` (`|W(T_{1, 1})| = 1`). -/
def mixedTorus3 : Subgroup RealGL3 :=
  mixedTorusHom3.range

/-- Genuine Weil quotient measure on `RealGL3 ⧸ H` for any closed commutative subgroup `H ≤ GL_3(ℝ)`
whose Haar measure is calibrated to assign positive volume `V > 0` to the reference shell `B ⊆ H`,
paired against the determinant-weighted ambient Haar measure `realGLWeighted 3`
(`dg_∞ = |det g|^{-3} ∏_{1 ≤ i, j ≤ 3} dg_{i j}`, Deng–Espinosa `arXiv:2603.21506v2`, §2.3). -/
def realQuotientMeasureAbelian3 (H : Subgroup RealGL3)
    (hH : IsClosed (H : Set RealGL3)) (hComm : ∀ x y : H, x * y = y * x)
    (B : Set H) (V : ℝ) : Measure (RealGL3 ⧸ H) :=
  letI : LocallyCompactSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℝ))
  letI : LocallyCompactSpace RealGL3 := (realGL_chart 3).locallyCompactSpace
  letI : SecondCountableTopology RealGL3 := generalLinearGroup_secondCountable 3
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
  Weil.quotientMeasureLCSC H (realGLWeighted 3) η hH

/-- Quotient Haar measure on `Z_+ \ GL_3(ℝ)` calibrated by `vol({ρ I_3 : ρ^3 ∈ [1, e]}) = 1`
(`dρ_Z = 3 dρ / ρ`, Deng–Espinosa `arXiv:2603.21506v2`, §2.3). -/
def archCenterQuotientMeasure3 : Measure (RealGL3 ⧸ posCenterSubgroup3) :=
  have hcont (i j : Fin 3) : Continuous (fun g : RealGL3 => g.val i j) := by
    fun_prop
  have hClosed : IsClosed (posCenterSubgroup3 : Set RealGL3) := by
    have hEq : (posCenterSubgroup3 : Set RealGL3) =
        {g : RealGL3 | 0 ≤ g.val 0 0} ∩
          ⋂ i : Fin 3, ⋂ j : Fin 3,
            {g : RealGL3 | g.val i j = if i = j then g.val 0 0 else 0} := by
      ext g
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : (0 : ℝ) < (u : ℝ) := hu
        have h00 : (scalarGL3Hom u).val 0 0 = (u : ℝ) := by simp [scalarGL3Hom]
        refine ⟨h00 ▸ le_of_lt hu', fun i j => ?_⟩
        rw [h00]
        by_cases h : i = j <;> simp [scalarGL3Hom, h]
      · rintro ⟨h0, hall⟩
        have hval : g.val = Matrix.scalar (Fin 3) (g.val 0 0) := by
          ext i j; rw [hall i j]; by_cases h : i = j <;> simp [h]
        have hne : g.val 0 0 ≠ 0 := fun hz => g.det_ne_zero (by rw [hval, hz]; simp)
        have hpos : (0 : ℝ) < g.val 0 0 := lt_of_le_of_ne h0 hne.symm
        have hmem : Units.mk0 (g.val 0 0) hne ∈ posRealUnits := hpos
        refine ⟨Units.mk0 (g.val 0 0) hne, hmem, ?_⟩
        apply Units.ext
        simpa [scalarGL3Hom] using hval.symm
    rw [hEq]
    refine (isClosed_le continuous_const (hcont 0 0)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcont i j) ?_)
    by_cases h : i = j
    · simp only [ite_eq_left h]; exact hcont 0 0
    · simp only [ite_eq_right h]; exact continuous_const
  have hComm : ∀ x y : posCenterSubgroup3, x * y = y * x := by
    rintro ⟨_, a, _, rfl⟩ ⟨_, b, _, rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, mul_comm]
  realQuotientMeasureAbelian3 posCenterSubgroup3 hClosed hComm
    {z | z.val.val.det ∈ Set.Icc (1 : ℝ) (Real.exp 1)} 1

/-- Quotient Haar measure on `T_{3, 0} \ GL_3(ℝ)` calibrated by
`vol({diag(a₀, a₁, a₂) : ∀ i, |a_i| ∈ [1, e]}) = 2^3 = 8` (`d^× x = dx / |x|`,
Deng–Espinosa `arXiv:2603.21506v2`, §2.3). -/
def splitTorusQuotientMeasure3 : Measure (RealGL3 ⧸ splitTorus3) :=
  have hcont (i j : Fin 3) : Continuous (fun g : RealGL3 => g.val i j) := by
    fun_prop
  have hClosed : IsClosed (splitTorus3 : Set RealGL3) := by
    have hEq : (splitTorus3 : Set RealGL3) =
        ⋂ i : Fin 3, ⋂ j : Fin 3,
          {g : RealGL3 | g.val i j = if i = j then g.val i i else 0} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨d, rfl⟩ i j
        by_cases h : i = j
        · subst h; simp
        · simp [h, splitTorusHom3]
      · intro hg
        have hdiag : g.val = Matrix.diagonal (fun i => g.val i i) := by
          ext i j
          rw [hg i j]
          by_cases h : i = j
          · subst h; simp
          · simp [h]
        have hdet : (∏ i : Fin 3, g.val i i) ≠ 0 := by
          have hd := g.det_ne_zero
          rwa [hdiag, Matrix.det_diagonal] at hd
        have hi (i : Fin 3) : g.val i i ≠ 0 :=
          fun hz => hdet (Finset.prod_eq_zero (Finset.mem_univ i) hz)
        exact ⟨fun i => Units.mk0 (g.val i i) (hi i), Units.ext hdiag.symm⟩
    rw [hEq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcont i j) ?_
    by_cases h : i = j
    · simp only [ite_eq_left h]; exact hcont i i
    · simp only [ite_eq_right h]; exact continuous_const
  have hComm : ∀ x y : splitTorus3, x * y = y * x := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, mul_comm]
  realQuotientMeasureAbelian3 splitTorus3 hClosed hComm
    {t | ∀ i : Fin 3, |t.val.val i i| ∈ Set.Icc (1 : ℝ) (Real.exp 1)} 8

/-- Quotient Haar measure on `T_{1, 1} \ GL_3(ℝ)` calibrated by
`vol({|a₀|, x^2 + y^2 ∈ [1, e]}) = 2 · (2π) = 4π` (`d^× z = 2 dx dy / |z|^2`,
Deng–Espinosa `arXiv:2603.21506v2`, §2.3). -/
def mixedTorusQuotientMeasure3 : Measure (RealGL3 ⧸ mixedTorus3) :=
  have hcont (i j : Fin 3) : Continuous (fun g : RealGL3 => g.val i j) := by
    fun_prop
  have hClosed : IsClosed (mixedTorus3 : Set RealGL3) := by
    have hEq : (mixedTorus3 : Set RealGL3) =
        ⋂ i : Fin 3, ⋂ j : Fin 3,
          {g : RealGL3 |
            g.val i j = mixedMat3 (g.val 0 0) ⟨g.val 1 1, g.val 2 1⟩ i j} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨u₀, z⟩, rfl⟩ i j
        fin_cases i <;> fin_cases j <;> rfl
      · intro hg
        have hmat : g.val = mixedMat3 (g.val 0 0) ⟨g.val 1 1, g.val 2 1⟩ :=
          Matrix.ext hg
        have hinv : g⁻¹.val * g.val = 1 := g.inv_val
        have hu₀ : g.val 0 0 ≠ 0 := fun h => by
          have h0 := congrFun (congrFun hinv 0) 0
          rw [hmat, Matrix.mul_apply, Fin.sum_univ_three] at h0
          simp [mixedMat3, h] at h0
        have hz : (⟨g.val 1 1, g.val 2 1⟩ : ℂ) ≠ 0 := fun h => by
          have h1 := congrFun (congrFun hinv 1) 1
          rw [hmat, h, Matrix.mul_apply, Fin.sum_univ_three] at h1
          simp [mixedMat3] at h1
        exact ⟨(Units.mk0 _ hu₀, Units.mk0 _ hz), Units.ext hmat.symm⟩
    rw [hEq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hcont i j) ?_
    fin_cases i <;> fin_cases j <;>
      dsimp [mixedMat3] <;>
      first | exact hcont _ _ | exact (hcont _ _).neg | exact continuous_const
  have hComm : ∀ x y : mixedTorus3, x * y = y * x := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← map_mul, mul_comm]
  realQuotientMeasureAbelian3 mixedTorus3 hClosed hComm
    {t | |t.val.val 0 0| ∈ Set.Icc (1 : ℝ) (Real.exp 1) ∧
      (t.val.val 1 1 ^ 2 + t.val.val 2 1 ^ 2) ∈ Set.Icc (1 : ℝ) (Real.exp 1)}
    (4 * Real.pi)

/-- Open regular semisimple locus `GL_3(ℝ)^{rs} = {g ∈ GL_3(ℝ) : disc(charpoly g) ≠ 0}`, covering
both real Cartan signature chambers `Pol_3 > 0` (`T_{3, 0}`) and `Pol_3 < 0` (`T_{1, 1}`) across
both determinant signs. -/
def IsRegularSemisimpleGL3R (g : RealGL3) : Prop :=
  let P : ℝ[X] := g.val.charpoly
  cubicDiscPoly ![-(P.coeff 2), P.coeff 1] (-(P.coeff 0)) ≠ 0

/-- Genuine smooth (`ContDiffOn ℝ (⊤ : ℕ∞)`) archimedean test function
`f_∞ ∈ C_c^∞(Z_+ \ GL_3(ℝ)^{rs})` compactly supported modulo `Z_+` inside the open regular
semisimple manifold `GL_3(ℝ)^{rs}`. -/
structure IsRegularSemisimpleArchTest3 (f_inf : RealGL3 → ℂ) : Prop where
  center_inv : ∀ (z : posCenterSubgroup3) (g : RealGL3), f_inf (z.val * g) = f_inf g
  smooth_ext : ∃ F : Matrix (Fin 3) (Fin 3) ℝ → ℂ,
    ContDiffOn ℝ (⊤ : ℕ∞) F {A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} ∧
      ∀ g : RealGL3, f_inf g = F g.val
  compact_mod_center : HasCompactSupport
    (InverseCoset.descend posCenterSubgroup3 f_inf center_inv)
  reg_semisimple_tsupport : tsupport (InverseCoset.descend posCenterSubgroup3 f_inf center_inv) ⊆
    {q : RealGL3 ⧸ posCenterSubgroup3 |
      ∀ g : RealGL3, InverseCoset.inverseCoset posCenterSubgroup3 g = q → IsRegularSemisimpleGL3R g}

/-- Genuine archimedean trace `Tr(1_{GL_3, ∞}(f_∞)) = ∫_{Z_+ \ GL_3(ℝ)} f_∞(g) dg_∞` of the
trivial representation of `GL_3(ℝ)`. -/
def archTrivialTrace3 (f_inf : RealGL3 → ℂ) : ℂ :=
  if h : ∀ (z : posCenterSubgroup3) (g : RealGL3), f_inf (z.val * g) = f_inf g then
    ∫ q : RealGL3 ⧸ posCenterSubgroup3,
      InverseCoset.descend posCenterSubgroup3 f_inf h q ∂archCenterQuotientMeasure3
  else 0

/-- Upper unitriangular `3 × 3` real matrix parametrized by its 3 strict superdiagonal entries. -/
def upperUnitriangularMat3 (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, n 0, n 1;
     0, 1,   n 2;
     0, 0,   1]

/-- Upper unitriangular `3 × 3` element of `GL_3(ℝ)` (`det = 1`). -/
def upperUnitriangularGL3 (n : Fin 3 → ℝ) : RealGL3 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (upperUnitriangularMat3 n) (by
    have htri : (upperUnitriangularMat3 n).IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp at hij <;> try omega
      all_goals rfl
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_three]
    norm_num [upperUnitriangularMat3])

/-- Diagonal representative `diag(u₀, u₁, ε (u₀ u₁)⁻¹) ∈ T_{3, 0}` of determinant `ε = ±1`
on `Z_+ \ T_{3, 0}` for `u : Fin 2 → ℝ` with `u₀ u₁ ≠ 0`. -/
def splitSliceDiag3 (ε : ℝ) (hε : |ε| = 1) (u : Fin 2 → ℝ)
    (hu : u 0 ≠ 0 ∧ u 1 ≠ 0) : RealGL3 :=
  have hprod : u 0 * u 1 ≠ 0 := mul_ne_zero hu.1 hu.2
  have hε0 : ε ≠ 0 := fun hz => by simp [hz] at hε
  splitTorusHom3
    ![Units.mk0 (u 0) hu.1,
      Units.mk0 (u 1) hu.2,
      Units.mk0 (ε * (u 0 * u 1)⁻¹) (mul_ne_zero hε0 (inv_ne_zero hprod))]

/-- Square root `δ_B(diag(a₀, a₁, a₂))^{1/2} = |a₀| · |a₂|⁻¹` of the standard upper-triangular
Borel modular character on `T_{3, 0}`. -/
def borelModulusSqrt3 (a₀ _a₁ a₂ : ℝ) : ℝ :=
  |a₀| * |a₂|⁻¹

/-- Genuine archimedean trace `Tr(ξ_{GL_3, ∞}(f_∞))` of the normalized parabolically induced
representation `ξ_{GL_3, ∞} = Ind_{B(ℝ)}^{GL_3(ℝ)}(1)` with respect to `realGLWeighted 3`
(where `(∏_{j=1}^3 Γ_ℝ(j))⁻¹ = 2 π^2` is the exact `RealHaarDensity` Haar scalar between Iwasawa
`realGLHaar 3` and `realGLWeighted 3`). -/
def archPrincipalSeriesTrace3 (f_inf : RealGL3 → ℂ) : ℂ :=
  (((2 * Real.pi ^ 2 : ℝ) : ℂ)) *
    ∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ).attach,
      ∫ k : orthInGL 3,
        (∫ u : Fin 2 → ℝ,
          if hu : u 0 ≠ 0 ∧ u 1 ≠ 0 then
            let hε : |ε.1| = 1 := by
              rcases Finset.mem_insert.mp ε.2 with h1 | h2
              · simp [h1]
              · simp [Finset.mem_singleton.mp h2]
            let a := splitSliceDiag3 ε.1 hε u hu
            let a₂ := ε.1 * (u 0 * u 1)⁻¹
            (((borelModulusSqrt3 (u 0) (u 1) a₂ / |u 0 * u 1| : ℝ) : ℂ)) *
              ∫ n : Fin 3 → ℝ,
                f_inf (k.val⁻¹ * a * upperUnitriangularGL3 n * k.val)
          else 0) ∂realCompactHaar 3

/-- Global product trace `Tr(1_{GL_3}(f^{p, k})) = Tr(1_{GL_3, ∞}(f_∞)) · ∏'_v Tr(1_{GL_3, v}(f_v^{p, k}))`. -/
def globalTrivialTrace3 (p : ℕ) (hp : p.Prime) (k : ℕ) (f_inf : RealGL3 → ℂ) : ℂ :=
  archTrivialTrace3 f_inf *
    ∏' v : FinPlace ℚ, localTrivialTrace3 v (beLocalHecke3 p hp k v)

/-- Global product trace `Tr(ξ_{GL_3}(f^{p, k})) = Tr(ξ_{GL_3, ∞}(f_∞)) · ∏'_v Tr(ξ_{GL_3, v}(f_v^{p, k}))`. -/
def globalPrincipalSeriesTrace3 (p : ℕ) (hp : p.Prime) (k : ℕ) (f_inf : RealGL3 → ℂ) : ℂ :=
  archPrincipalSeriesTrace3 f_inf *
    ∏' v : FinPlace ℚ, localPrincipalSeriesTrace3 v (beLocalHecke3 p hp k v)

/-- Genuine real orbital integral `O_{GL_3(ℝ)}(t, f_∞) = ∫_{H \ GL_3(ℝ)} f_∞(x⁻¹ t x) dẋ` on a
commutative Cartan subgroup `H ≤ GL_3(ℝ)`. -/
def abelianTorusOrbital3 (H : Subgroup RealGL3) (hComm : ∀ x y : H, x * y = y * x)
    (μ : Measure (RealGL3 ⧸ H)) (f_inf : RealGL3 → ℂ) (t : H) : ℂ :=
  ∫ q : RealGL3 ⧸ H,
    InverseCoset.descend H (fun x : RealGL3 => f_inf (x⁻¹ * t.val * x))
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

/-- Genuine real orbital integral `O_{GL_3(ℝ)}(t, f_∞)` on the split torus `T_{3, 0}`. -/
def splitTorusOrbital3 (f_inf : RealGL3 → ℂ) (t : splitTorus3) : ℂ :=
  abelianTorusOrbital3 splitTorus3
    (by rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; apply Subtype.ext
        simp only [Subgroup.coe_mul, ← map_mul, mul_comm])
    splitTorusQuotientMeasure3 f_inf t

/-- Genuine real orbital integral `O_{GL_3(ℝ)}(t, f_∞)` on the mixed torus `T_{1, 1}`. -/
def mixedTorusOrbital3 (f_inf : RealGL3 → ℂ) (t : mixedTorus3) : ℂ :=
  abelianTorusOrbital3 mixedTorus3
    (by rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; apply Subtype.ext
        simp only [Subgroup.coe_mul, ← map_mul, mul_comm])
    mixedTorusQuotientMeasure3 f_inf t

/-- Real orbital integral `O_{GL_3(ℝ)}(b, c; f_∞)` evaluated at a regular characteristic polynomial
`steinbergCharPoly 3 b c` (`cubicDiscPoly b c ≠ 0`, `c ≠ 0`) via a torus representative `t` in
`T_{3, 0}` or `T_{1, 1}` having characteristic polynomial `steinbergCharPoly 3 b c`. -/
def realOrbitalAtCoeff3 (f_inf : RealGL3 → ℂ) (b : Fin 2 → ℝ) (c : ℝ) : ℂ :=
  if h0 : ∃ t : splitTorus3, t.val.val.charpoly = steinbergCharPoly 3 b c ∧
      cubicDiscPoly b c ≠ 0 then
    splitTorusOrbital3 f_inf h0.choose
  else if h1 : ∃ t : mixedTorus3, t.val.val.charpoly = steinbergCharPoly 3 b c ∧
      cubicDiscPoly b c ≠ 0 then
    mixedTorusOrbital3 f_inf h1.choose
  else 0

/-- Normalized archimedean orbital density `θ_∞^ε(b) = |Pol_3(b, ε)|^{1/2} O_{GL_3(ℝ)}(b, ε; f_∞)`
on `D_3^ε = {b ∈ ℝ^2 : Pol_3(b, ε) ≠ 0}` (extended by `0` on `{Pol_3(b, ε) = 0}`, matching
Deng–Espinosa `arXiv:2603.21506v2`, Definition 6). -/
def archNormalizedOrbital3 (f_inf : RealGL3 → ℂ) (ε : ℝ) (b : Fin 2 → ℝ) : ℂ :=
  if cubicDiscPoly b ε ≠ 0 then
    ((Real.sqrt |cubicDiscPoly b ε| : ℝ) : ℂ) * realOrbitalAtCoeff3 f_inf b ε
  else 0

/-- Archimedean orbital integral `O_{GL_3(ℝ)}(γ, f_∞)` of a rational regular elliptic element
`γ ∈ GL_3(ℚ)`, evaluated via its characteristic polynomial `X^3 - a₀ X^2 + a₁ X - det γ`. -/
def archOrbitalIntegral3 (γ : Matrix.GeneralLinearGroup (Fin 3) ℚ) (f_inf : RealGL3 → ℂ) : ℂ :=
  let P : ℚ[X] := γ.val.charpoly
  let b : Fin 2 → ℝ := ![-(P.coeff 2 : ℝ), (P.coeff 1 : ℝ)]
  realOrbitalAtCoeff3 f_inf b (-(P.coeff 0 : ℝ))

/-- Global factorized orbital integral `vol(γ) · O_{GL_3(ℝ)}(γ, f_∞) · ∏'_v O_{GL_3(ℚ_v)}(γ, f_v^{p, k})`
of a regular elliptic conjugacy class `c ∈ RegularEllipticConjClass3`. -/
def regularEllipticClassTerm3 (p : ℕ) (hp : p.Prime) (k : ℕ) (f_inf : RealGL3 → ℂ)
    (c : RegularEllipticConjClass3) : ℂ :=
  let γ := c.2.choose
  let hγ := c.2.choose_spec.2
  ((centralizerTamagawaVolume3 γ hγ : ℝ) : ℂ) *
    archOrbitalIntegral3 γ f_inf *
    ∏' v : FinPlace ℚ, padicOrbitalIntegral3 v γ (beLocalTestFunction3 p hp k v)

/-- The regular elliptic part `I_{ell}^{reg}(f^{p, k}) = ∑_{[γ]_{ell}^{reg}} vol(γ) O(γ, f^{p, k})`
of the Arthur–Selberg trace formula for `GL_3(ℚ)`. -/
def regularEllipticTrace3 (p : ℕ) (hp : p.Prime) (k : ℕ) (f_inf : RealGL3 → ℂ) : ℂ :=
  ∑' c : RegularEllipticConjClass3, regularEllipticClassTerm3 p hp k f_inf c

/-! ## 4. Canonical Gaussian Mellin Cutoff, 2D AFE Kernels, Completion, Dual Sum, and Shifted Contours -/

/-- Canonical odd Gaussian Mellin transform `F̃(z) = e^{z^2} / z` (holomorphic on `ℂ \ {0}`, simple
pole of residue `1` at `z = 0`, `F̃(-z) = -F̃(z)`, super-exponential vertical decay `e^{-t^2}`,
satisfying Assumption 1 of Deng–Espinosa `arXiv:2603.21506v2`, §5.2). -/
def gaussianMellinTilde3 (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) / z

/-- Canonical primary AFE cutoff `F(x) = (1 / √π) ∫_{(1/2) log x}^∞ e^{-w^2} dw` (`x > 0`), whose
Mellin transform is `gaussianMellinTilde3 z = e^{z^2} / z`. -/
def gaussianCutoffF3 (x : ℝ) : ℝ :=
  if 0 < x then
    (Real.sqrt Real.pi)⁻¹ * ∫ w in Set.Ioi (Real.log x / 2), Real.exp (-(w ^ 2))
  else 0

/-- Dual archimedean AFE kernel `H_{3, r₂}(y) = (1 / 2π) ∫_{-∞}^∞ (Γ_{Yun, r₂}(1/4 + i t) / Γ_{Yun, r₂}(3/4 - i t)) y^{-(1/4 + i t)} F̃(1/4 + i t) dt`
for `y > 0` and signature `r₂ ∈ {0, 1}`. -/
def dualArchKernel3 (r₂ : ℕ) (y : ℝ) : ℂ :=
  if 0 < y then
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ,
        (cubicYunGamma r₂ (((1 : ℝ) / 4 : ℂ) + Complex.I * (t : ℂ)) /
          cubicYunGamma r₂ (((3 : ℝ) / 4 : ℂ) - Complex.I * (t : ℂ))) *
        ((y : ℂ) ^ (-(((1 : ℝ) / 4 : ℂ) + Complex.I * (t : ℂ)))) *
        gaussianMellinTilde3 (((1 : ℝ) / 4 : ℂ) + Complex.I * (t : ℂ))
  else 0

/-- Rescaled Hitchin–Steinberg map `x ↦ (p^{-k/3} x₀, p^{-2k/3} x₁)` sending
characteristic-polynomial coefficients at determinant `ε p^k` to determinant `ε = ±1`. -/
def rescaleCubicCoeff3 (p k : ℕ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => Real.rpow (p : ℝ) (-(((i.val + 1 : ℕ) * k : ℕ) : ℝ) / 3) * x i

/-- Zero-extended AFE kernel `Θ_{m, α}^ε(x) = Φ_{m, α}^ε(x) + m Ψ_{m, α}^ε(x)` on `ℝ^2`
for `m ≥ 1`, prime `p`, degree `k`, sign `ε ∈ {±1}`, and balance parameter `α ∈ (0, 1)`
(Deng–Espinosa `arXiv:2603.21506v2`, Definition 15 & Proposition 22, formulated directly on the
monogenic coefficients `C_3(a, ε p^k; m)` via `L(s, R) = J_R(s) / ζ_ℚ(s)`). -/
def smoothedAFEKernel3 (f_inf : RealGL3 → ℂ) (p k m : ℕ) (ε : ℤ) (α : ℝ)
    (x : Fin 2 → ℝ) : ℂ :=
  let c_real : ℝ := (ε : ℝ) * ((p : ℝ) ^ k)
  let D : ℝ := |cubicDiscPoly x c_real|
  if D = 0 then 0
  else
    let b := rescaleCubicCoeff3 p k x
    let r₂ := cubicRealSignatureR2 b (ε : ℝ)
    archNormalizedOrbital3 f_inf (ε : ℝ) b *
      (((gaussianCutoffF3 ((m : ℝ) / Real.rpow D α) : ℝ) : ℂ) +
        (((m : ℝ) / Real.sqrt D : ℝ) : ℂ) *
          dualArchKernel3 r₂ ((m : ℝ) / Real.rpow D (1 - α)))

/-- Reducible-lattice boundary completion term `Σ_α^{(3)}(f^{p, k})` summing the smoothed AFE
series over all non-elliptic integer pairs `a ∈ ℤ^2 \ V_3(ε p^k)`
(Deng–Espinosa `arXiv:2603.21506v2`, §7.1 & Theorem 6). -/
def boundaryCompletionSum3 (f_inf : RealGL3 → ℂ) (p k : ℕ) (α : ℝ) : ℂ :=
  ∑ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
    ∑' m : ℕ,
      ∑' a : {a : Fin 2 → ℤ // a ∉ contributingCubicLocus (ε * ((p : ℤ) ^ k))},
        ((cubicReducedCoeff3 a.1 (ε * ((p : ℤ) ^ k)) (m + 1) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
          smoothedAFEKernel3 f_inf p k (m + 1) ε α (fun i => (a.1 i : ℝ))

/-- 2D Euclidean Fourier transform `Θ̂_{m, α}^ε(ξ) = ∫_{ℝ^2} Θ_{m, α}^ε(x) e^{-2π i (x · ξ)} dx`
at scaled frequency `ξ ∈ ℝ^2`. -/
def smoothedAFEFourier3 (f_inf : RealGL3 → ℂ) (p k m : ℕ) (ε : ℤ) (α : ℝ)
    (ξ : Fin 2 → ℝ) : ℂ :=
  ∫ x : Fin 2 → ℝ,
    smoothedAFEKernel3 f_inf p k m ε α x *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        ((∑ i : Fin 2, x i * ξ i : ℝ) : ℂ))

/-- Nonzero 2D Poisson dual-frequency contribution `Σ_α^{(3)}((ξ₀, ξ₁) ≠ (0, 0))` summed over
`M ≥ 1` and `0 ≠ ξ ∈ ℤ^2` with the mod-`M` cubic monogenic Kloosterman-type exponential sum
`M^{-2} ∑_{a₀ ∈ (ℤ / M ℤ)^2} C_3(a₀, ε p^k; M) e^{2π i (a₀ · ξ) / M}`
(Deng–Espinosa `arXiv:2603.21506v2`, §7.2 eq. (12) & Theorem 6). -/
def nonzeroDualPoissonSum3 (f_inf : RealGL3 → ℂ) (p k : ℕ) (α : ℝ) : ℂ :=
  ∑ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
    ∑' m : ℕ,
      let M := m + 1
      (((M : ℂ) ^ 3)⁻¹) *
        ∑' ξ : {ξ : Fin 2 → ℤ // ξ ≠ 0},
          (∑ a₀ : Fin 2 → Fin M,
            (cubicReducedCoeff3 (fun i => (a₀ i : ℤ)) (ε * ((p : ℤ) ^ k)) M : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((∑ i : Fin 2, ((a₀ i : ℕ) : ℤ) * ξ.1 i : ℤ) : ℝ) : ℂ) / (M : ℂ))) *
          smoothedAFEFourier3 f_inf p k M ε α (fun i => (ξ.1 i : ℝ) / (M : ℝ))

/-- Zero-frequency meromorphic Riemann zeta ratio
`𝔻_3(w; p^k) = (ζ(2 w) ζ(3 w) / (ζ(w + 1) ζ(2 w + 1))) · [k + 2 choose 2]_{p^{-w}}`
(Deng–Espinosa `arXiv:2603.21506v2`, Theorem 5; `HigherRankBeyondEndoscopy` at `n = 3`). -/
def zeroFreqZetaSeries3 (p k : ℕ) (w : ℂ) : ℂ :=
  ((riemannZeta (2 * w) * riemannZeta (3 * w)) /
    (riemannZeta (w + 1) * riemannZeta (2 * w + 1))) *
    qBinom k 2 ((p : ℂ) ^ (-w))

/-- Real discriminant Mellin moment `A_{3, r₂}^ε(w) = ∫_{ℝ^2} θ_∞^ε(b) |Pol_3(b, ε)|^w db`
decomposed by real signature `r₂ ∈ {0, 1}`. -/
def archDiscMomentBySig3 (f_inf : RealGL3 → ℂ) (ε : ℝ) (r₂ : ℕ) (w : ℂ) : ℂ :=
  ∫ b : Fin 2 → ℝ,
    if cubicRealSignatureR2 b ε = r₂ ∧ cubicDiscPoly b ε ≠ 0 then
      archNormalizedOrbital3 f_inf ε b * (((|cubicDiscPoly b ε| : ℝ) : ℂ) ^ w)
    else 0

/-- Full real discriminant Mellin moment `A_3(w) = ∑_{ε = ±1} ∫_{ℝ^2} θ_∞^ε(b) |Pol_3(b, ε)|^w db`. -/
def archDiscMomentTotal3 (f_inf : RealGL3 → ℂ) (w : ℂ) : ℂ :=
  ∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
    ∫ b : Fin 2 → ℝ,
      if cubicDiscPoly b ε ≠ 0 then
        archNormalizedOrbital3 f_inf ε b * (((|cubicDiscPoly b ε| : ℝ) : ℂ) ^ w)
      else 0

/-- Primary zero-frequency Mellin-Barnes integrand `ℐ_{1, α}^{(3)}(z)` on `Re(z) = σ₁`
(Deng–Espinosa `arXiv:2603.21506v2`, §9.1). -/
def zeroModeIntegrand1_3 (f_inf : RealGL3 → ℂ) (p k : ℕ) (α : ℝ) (z : ℂ) : ℂ :=
  zeroFreqZetaSeries3 p k (1 + z) *
    ((p : ℂ) ^ (((k : ℝ) : ℂ) + ((2 * (k : ℝ) * α : ℝ) : ℂ) * z)) *
    archDiscMomentTotal3 f_inf ((α : ℂ) * z) *
    gaussianMellinTilde3 z

/-- Dual zero-frequency Mellin-Barnes integrand `ℐ_{2, α}^{(3)}(u)` summed over `ε ∈ {±1}` and
`r₂ ∈ {0, 1}` (Deng–Espinosa `arXiv:2603.21506v2`, §9.2). -/
def zeroModeIntegrand2_3 (f_inf : RealGL3 → ℂ) (p k : ℕ) (α : ℝ) (u : ℂ) : ℂ :=
  let β : ℝ := 1 - α
  zeroFreqZetaSeries3 p k u *
    ((p : ℂ) ^ (((2 * (k : ℝ) * β : ℝ) : ℂ) * u)) *
    (∑ r₂ ∈ Finset.range 2,
      (cubicYunGamma r₂ u / cubicYunGamma r₂ (1 - u)) *
        (∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
          archDiscMomentBySig3 f_inf ε r₂ (-((1 : ℂ) / 2) + (β : ℂ) * u))) *
    gaussianMellinTilde3 u

/-- Shifted primary vertical contour integral `𝒬_{1, σ₁, α}^{(3)}(f^{p, k}) = (1 / 2π) ∫_{-∞}^∞ ℐ_{1, α}^{(3)}(σ₁ + i t) dt`
for `-1 < σ₁ < -2 / 3` (Deng–Espinosa `arXiv:2603.21506v2`, §9.1). -/
def shiftedContourQ1_3 (f_inf : RealGL3 → ℂ) (p k : ℕ) (α σ₁ : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t : ℝ, zeroModeIntegrand1_3 f_inf p k α ((σ₁ : ℂ) + Complex.I * (t : ℂ))

/-- Oriented indented vertical contour integral `(2π i)⁻¹ ∫_{Γ_{η, ε_u, T₀}} fn(u) du` along
`Re(u) = η` (`|t| > T₀`) indented to the left around `0` via `[-ε_u, η] × [-T₀, T₀]`
(matching `Γ_{η, ε, T}` of Deng–Espinosa `arXiv:2603.21506v2`, §9.2 eq. (28)). -/
def indentedVerticalContour3 (fn : ℂ → ℂ) (η ε_u T₀ : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t in {t : ℝ | T₀ < |t|}, fn ((η : ℂ) + Complex.I * (t : ℂ)))) +
    (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) *
      ((∫ x in (-ε_u)..η, fn ((x : ℂ) + Complex.I * (T₀ : ℂ))) -
       (∫ x in (-ε_u)..η, fn ((x : ℂ) - Complex.I * (T₀ : ℂ))))) +
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t in (-T₀)..T₀, fn ((-(ε_u : ℂ)) + Complex.I * (t : ℂ))))

/-- Shifted dual indented contour integral `𝒬_{2, η, ε_u, T₀, α}^{(3)}(f^{p, k})` along `Re(u) = η`
(`0 < η < 1 / 3`) indented to the left of `u = 0` along `[-ε_u, η] × [-T₀, T₀]`. -/
def shiftedContourQ2_3 (f_inf : RealGL3 → ℂ) (p k : ℕ) (α η ε_u T₀ : ℝ) : ℂ :=
  indentedVerticalContour3 (zeroModeIntegrand2_3 f_inf p k α) η ε_u T₀

/-- Residue coefficient `κ_{m, k, p}^{(3)} = Res_{u = 1/m} 𝔻_3(u; p^k)` for `m ∈ {2, 3}`. -/
def zeroFreqResidueKappa3 (p k m : ℕ) : ℂ :=
  ((1 : ℂ) / (m : ℂ)) *
    ((∏ j ∈ (Finset.Icc 2 3).erase m, riemannZeta ((j : ℂ) / (m : ℂ))) /
      (riemannZeta (1 + (1 : ℂ) / (m : ℂ)) *
       riemannZeta (1 + (2 : ℂ) / (m : ℂ)))) *
    qBinom k 2 ((p : ℂ) ^ (-(1 : ℂ) / (m : ℂ)))

/-- Primary intermediate pole residue `ℛ_{1, -(m-1)/m, α}^{(3)}(f^{p, k}) = Res_{z = -(m-1)/m} ℐ_{1, α}^{(3)}(z)`
for `m ∈ {2, 3}` (Deng–Espinosa `arXiv:2603.21506v2`, §9.1 eq. (21)). -/
def primaryPoleResidue3 (f_inf : RealGL3 → ℂ) (p k m : ℕ) (α : ℝ) : ℂ :=
  let z_m : ℂ := -(((m - 1 : ℕ) : ℂ) / (m : ℂ))
  zeroFreqResidueKappa3 p k m *
    ((p : ℂ) ^ (((k : ℝ) : ℂ) + ((2 * (k : ℝ) * α : ℝ) : ℂ) * z_m)) *
    archDiscMomentTotal3 f_inf ((α : ℂ) * z_m) *
    gaussianMellinTilde3 z_m

/-- Dual intermediate pole residue `𝒫_{m, α}^{(3)}(f^{p, k}) = Res_{u = 1/m} ℐ_{2, α}^{(3)}(u)`
for `m ∈ {2, 3}` (Deng–Espinosa `arXiv:2603.21506v2`, §9.2 eq. (27)). -/
def dualPoleResidue3 (f_inf : RealGL3 → ℂ) (p k m : ℕ) (α : ℝ) : ℂ :=
  let β : ℝ := 1 - α
  let u_m : ℂ := (1 : ℂ) / (m : ℂ)
  zeroFreqResidueKappa3 p k m *
    ((p : ℂ) ^ (((2 * (k : ℝ) * β : ℝ) : ℂ) * u_m)) *
    (∑ r₂ ∈ Finset.range 2,
      (cubicYunGamma r₂ u_m / cubicYunGamma r₂ (1 - u_m)) *
        (∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
          archDiscMomentBySig3 f_inf ε r₂ (-((1 : ℂ) / 2) + (β : ℂ) * u_m))) *
    gaussianMellinTilde3 u_m

/-- Combined rank-3 intermediate zeta-pole contribution `𝒞_{m, α}^{(3)}(f^{p, k}) = ℛ_{1, -(m-1)/m, α}^{(3)}(f^{p, k}) + 𝒫_{m, α}^{(3)}(f^{p, k})`
for `m ∈ {2, 3}` (canceling identically at `m = 2`, leaving `𝒞_{3, α}^{(3)}` of Deng–Espinosa
`arXiv:2603.21506v2`, §9.2 eq. (33)). -/
def combinedIntermediatePole3 (f_inf : RealGL3 → ℂ) (p k m : ℕ) (α : ℝ) : ℂ :=
  primaryPoleResidue3 f_inf p k m α + dualPoleResidue3 f_inf p k m α

end
end TruthMines.Results.GL3BeyondEndoscopyCancellation
