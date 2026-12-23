module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TruthMines.Core.NumberTheory.SingleFold.QuadraticHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.ComplexGaugeHaar
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.RealPointHaar

/-!
# Canonical Definitions for Weak and `p`-Part Strong BSD Over Number Fields and Cyclic Cubic Fields

Defines the canonical arithmetic and analytic invariants of the Weak and `p`-part Strong
Birch–Swinnerton-Dyer formulas for an elliptic curve `W : WeierstrassCurve K`
(`[W.IsElliptic]`) over an algebraic number field `K` (`[Field K] [NumberField K]`), grounded
directly in Mathlib's `WeierstrassCurve.LSeries`, `WeierstrassCurve.IsMinimal`,
`WeierstrassCurve.reduction`, `WeierstrassCurve.Affine.Point.naiveHeight`,
`ContinuousCohomology.tateShafarevich`, `NumberField.InfinitePlace`,
`IsDedekindDomain.HeightOneSpectrum`, and `NumberField.classNumber`, together with
`TruthMines.Core.NumberTheory.SingleFold.QuadraticLimit`:

* `IsNumberFieldGlobalMinimalModel` & `IsNumberFieldGlobalMinimalModelFor`: global `𝓞 K`-integral
  Weierstrass equation whose base change to `v.adicCompletion K` is minimal over
  `v.adicCompletionIntegers K` at every prime ideal `v : HeightOneSpectrum (𝓞 K)`.
* `IsNumberFieldMordellWeilBasisModTorsion` & `numberFieldTorsionCard`: `ℤ`-linearly independent
  `r`-tuple `P : Fin r → W.toAffine.Point` spanning `W(K)` modulo `W(K)_tors` and cardinality
  `#W(K)_tors`.
* `nonsingularReductionSet`, `nonsingularReductionSubgroup`, `numberFieldLocalTamagawa`, and
  `numberFieldGlobalTamagawa`: local nonsingular-reduction subgroup `W_0(K_v) ≤ W(K_v)` on the
  `v`-minimal model, local Tamagawa index `c_v(W/K) = [W(K_v) : W_0(K_v)]`, and global product
  `∏' v, c_v(W/K)`.
* `realWeierstrassPeriod`, `complexWeierstrassPeriod`, `infinitePlacePeriod`, and
  `globalMinimalArchimedeanPeriod`: multi-place archimedean BSD period
  `(∏_{w ∣ ∞} Ω_w(W_min)) / √|discr K|`, where `complexWeierstrassPeriod` integrates
  `|ω_E ∧ ω̄_E| = 2 covol(Λ_E)` at complex places (note that T. Dokchitser & V. Dokchitser,
  *Ann. of Math.* **172** (2010), Conjecture 2.1, and *Doc. Math.* **18** (2013), Definition 7.2,
  print an additional factor of `2` per complex place, `2 ∫_{E(ℂ)} |ω_E ∧ ω̄_E| =
  2 * complexWeierstrassPeriod E`, shifting the `2`-adic valuation by `1` per complex place;
  `r₂(K) = 0` for `ℚ` and all totally real fields `CyclicCubicField p`).
* `NumberFieldPlace`, `numberFieldCompletion`, `numberFieldEllipticTopRep`,
  `numberFieldTateShafarevich`, `numberFieldShaPrimary`, and `numberFieldShaPrimaryCard`:
  Mathlib's `ContinuousCohomology.tateShafarevich` across all infinite completions `w.Completion`
  and finite completions `v.adicCompletion K`, together with its `p`-primary torsion subgroup
  `Ш(W/K)[p^∞]`.
* `HasEntireNumberFieldHasseWeilL`, `NumberFieldWeakBsdFor`, and `NumberFieldStrongBsdAtPrimeFor`:
  entire analytic continuation `L_an : ℂ → ℂ` of Mathlib's native number-field Hasse–Weil
  `L`-series `W.LSeries` on `{3 / 2 < s.re}`, Weak BSD order-of-vanishing identity
  `analyticOrderAt L_an 1 = r`, and `p`-part Strong BSD (`padicValRat p` leading-coefficient
  equality with finite `Ш(W/K)[p^∞]`) over `K`.
* `CyclicCubicField p`, `IsInertPrimeInNumberField K ℓ`, `cubicTwoTorsionCurve`, `x024Curve`, and
  `x024Twist q`: the canonical degree-`3` Galois totally real subfield `K_p ⊂ ℚ(ζ_p)` of prime
  conductor `p ≡ 1 (mod 3)`, prime inertness in `𝓞 K`, the modular curve `X₀(24) = 24a1`
  (`y² = (x + 2)(x - 1)(x - 2)`), and its quadratic twist family `x024Twist q`
  (`y² = (x + 2q)(x - q)(x - 2q)`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine Matrix NumberField MeasureTheory
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.SingleFold

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 1: Global Minimal Models, Mordell–Weil Bases, and Torsion Over Number Fields -/

section GlobalMinimalAndMordellWeil

variable {K : Type} [Field K] [NumberField K]

/-- A Weierstrass curve `W_min : WeierstrassCurve K` over a number field `K` is a **global minimal
model** over `𝓞 K` if it is `𝓞 K`-integral and its base change to `v.adicCompletion K` is minimal
over `v.adicCompletionIntegers K` at every prime ideal `v : HeightOneSpectrum (𝓞 K)`. -/
def IsNumberFieldGlobalMinimalModel (W_min : WeierstrassCurve K) : Prop :=
  WeierstrassCurve.IsIntegral (𝓞 K) W_min ∧
    ∀ v : HeightOneSpectrum (𝓞 K),
      WeierstrassCurve.IsMinimal (v.adicCompletionIntegers K)
        (W_min.baseChange (v.adicCompletion K))

/-- `W_min` is a global minimal Weierstrass model for `W` over `K` if `W_min = C • W` for some
`K`-rational Weierstrass coordinate change `C : VariableChange K` and
`IsNumberFieldGlobalMinimalModel W_min`. -/
def IsNumberFieldGlobalMinimalModelFor (W W_min : WeierstrassCurve K) : Prop :=
  (∃ C : VariableChange K, C • W = W_min) ∧ IsNumberFieldGlobalMinimalModel W_min

/-- An `r`-tuple `P : Fin r → W.toAffine.Point` forms a **`ℤ`-basis of `W(K)` modulo torsion** if
`P` is `ℤ`-linearly independent and every `K`-rational point `Q ∈ W(K)` decomposes as a torsion
point plus a `ℤ`-linear combination of `P`. -/
def IsNumberFieldMordellWeilBasisModTorsion (W : WeierstrassCurve K) {r : ℕ}
    (P : Fin r → W.toAffine.Point) : Prop :=
  LinearIndependent ℤ P ∧
    ∀ Q : W.toAffine.Point, ∃ (T : W.toAffine.Point) (c : Fin r → ℤ),
      IsOfFinAddOrder T ∧ Q = T + ∑ i : Fin r, c i • P i

/-- Cardinality `#W(K)_tors` of the torsion subgroup of `W(K)`. -/
def numberFieldTorsionCard (W : WeierstrassCurve K) : ℕ :=
  Nat.card {Q : W.toAffine.Point // IsOfFinAddOrder Q}

end GlobalMinimalAndMordellWeil

/-! ## Section 2: Local Nonsingular Reduction Subgroup and Number-Field Tamagawa Numbers -/

section LocalAndGlobalTamagawa

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]

/-- The set of `L`-rational points on an `R`-minimal Weierstrass model `W_loc` whose projective
reduction modulo the maximal ideal of `R` lies in the smooth locus of `W_loc.reduction R`:
- the point at infinity `0`;
- formal-group points `Point.some x y h` with `x ∉ range (algebraMap R L)` (negative valuation,
  reducing projectively to `[0 : 1 : 0] = 0`); and
- `R`-integral affine points `(x₀, y₀) ∈ R²` whose residue class `(x̄₀, ȳ₀)` is nonsingular on
  `(W_loc.reduction R).toAffine`. -/
def nonsingularReductionSet (W_loc : WeierstrassCurve L) [WeierstrassCurve.IsMinimal R W_loc] :
    Set W_loc.toAffine.Point :=
  {P | match P with
    | 0 => True
    | Point.some x y _ =>
        (¬ ∃ x₀ : R, algebraMap R L x₀ = x) ∨
        ∃ (x₀ y₀ : R), algebraMap R L x₀ = x ∧ algebraMap R L y₀ = y ∧
          (W_loc.reduction R).toAffine.Nonsingular
            (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀)}

/-- The local nonsingular-reduction subgroup `W_{loc, 0}(L) ≤ W_loc(L)`. -/
def nonsingularReductionSubgroup (W_loc : WeierstrassCurve L) [WeierstrassCurve.IsMinimal R W_loc] :
    AddSubgroup W_loc.toAffine.Point :=
  AddSubgroup.closure (nonsingularReductionSet R W_loc)

end LocalAndGlobalTamagawa

section NumberFieldTamagawa

variable {K : Type} [Field K] [NumberField K]

/-- Local Tamagawa number `c_v(W/K) = [W(K_v) : W_0(K_v)]` of `W : WeierstrassCurve K` at a finite
place `v : HeightOneSpectrum (𝓞 K)`, computed on the `v.adicCompletionIntegers K`-minimal model
`(W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)`. -/
def numberFieldLocalTamagawa (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  letI W_v := (W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)
  (nonsingularReductionSubgroup (v.adicCompletionIntegers K) W_v).index

/-- Global Tamagawa product `∏'_{v : HeightOneSpectrum (𝓞 K)} c_v(W/K)` over all prime ideals of
`𝓞 K`. -/
def numberFieldGlobalTamagawa (W : WeierstrassCurve K) : ℕ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), numberFieldLocalTamagawa W v

end NumberFieldTamagawa

/-! ## Section 3: Number-Field Canonical Heights, Regulators, and Multi-Place Archimedean Periods -/

section HeightsRegulatorsAndPeriods

open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

/-- Canonical `K`-relative Néron–Tate height
`ĥ_{W/K}(P) = (1/2) · lim_{n → ∞} 4⁻ⁿ h_{K, naive}(2ⁿ P)` on `W.toAffine.Point` for an elliptic
curve `W : WeierstrassCurve K` over a number field `K` (Mathlib's `Point.naiveHeight` is the
`K`-relative logarithmic height `Height.logHeight₁ P.xRep`, differing from the degree-normalized
absolute height convention by `([K : ℚ] : ℝ)⁻¹`). -/
def numberFieldNeronTateHeight {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) : ℝ :=
  (1 / 2 : ℝ) * QuadraticLimit.limit Point.naiveHeight P

/-- Bilinear `K`-relative Néron–Tate height pairing
`⟨P, Q⟩_{W/K} = ĥ_{W/K}(P + Q) - ĥ_{W/K}(P) - ĥ_{W/K}(Q)` satisfying `⟨P, P⟩_{W/K} = 2 ĥ_{W/K}(P)`. -/
def numberFieldNeronTatePairing {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (P Q : W.toAffine.Point) : ℝ :=
  numberFieldNeronTateHeight W (P + Q) -
    numberFieldNeronTateHeight W P - numberFieldNeronTateHeight W Q

/-- The `r × r` number-field Néron–Tate height Gram matrix `(⟨Pᵢ, Pⱼ⟩_{W/K})` associated to an
`r`-tuple `P : Fin r → W.toAffine.Point`. -/
def numberFieldBsdHeightMatrix {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ numberFieldNeronTatePairing W (P i) (P j)

/-- The `K`-relative Birch–Swinnerton-Dyer regulator `det (⟨Pᵢ, Pⱼ⟩_{W/K})` of an `r`-tuple
`P : Fin r → W.toAffine.Point` (matching Dokchitser–Dokchitser, *Ann. of Math.* **172** (2010),
§2.1, Conjecture 2.1). -/
def numberFieldBsdRegulator {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] {r : ℕ}
    (P : Fin r → W.toAffine.Point) : ℝ :=
  (numberFieldBsdHeightMatrix W P).det

/-- Completed-square Weierstrass polynomial `4 x³ + b₂ x² + 2 b₄ x + b₆ = (2 y + a₁ x + a₃)²`
on a Weierstrass curve `W : WeierstrassCurve R`. -/
def weierstrassFourCubic {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

/-- Real Néron period `∫_{E(ℝ)} |ω_E|` of a real Weierstrass curve `E : WeierstrassCurve ℝ`
(including the connected-component factor `[E(ℝ) : E(ℝ)⁰] ∈ {1, 2}`). -/
def realWeierstrassPeriod (E : WeierstrassCurve ℝ) : ℝ :=
  ∫ x in {x : ℝ | 0 < weierstrassFourCubic E x}, 2 / Real.sqrt (weierstrassFourCubic E x)

/-- Complex-place 2-dimensional covolume period `Ω_ℂ(E) = ∫_{E(ℂ)} |ω_E ∧ ω̄_E| = 2 covol(Λ_E)`
for a complex Weierstrass curve `E : WeierstrassCurve ℂ`, expressed via the 2-to-1 `x`-coordinate
projection onto `ℂ` with `|dx ∧ dx̄| = 2 d(Re x) d(Im x)`. Note on normalization: T. Dokchitser &
V. Dokchitser (*Ann. of Math.* **172** (2010), Conjecture 2.1; *Doc. Math.* **18** (2013),
Definition 7.2) print an additional factor of `2` at each complex place (defining the local
complex-place period as `2 ∫_{E(ℂ)} |ω_E ∧ ω̄_E| = 2 * complexWeierstrassPeriod E`), giving a
`2 ^ r₂(K)` conversion factor (`+r₂(K)` in `2`-adic valuation) across the `r₂(K)` complex places
of `K` (`r₂(K) = 0` for totally real fields such as `ℚ` and `CyclicCubicField p`). -/
def complexWeierstrassPeriod (E : WeierstrassCurve ℂ) : ℝ :=
  ∫ z : ℂ, 4 / ‖weierstrassFourCubic E z‖

/-- The existing real period is the actual native invariant-differential mass. -/
theorem realWeierstrassPeriod_eq_realGaugeMeasure_univ_toReal
    (E : WeierstrassCurve ℝ) [E.IsElliptic] :
    realWeierstrassPeriod E = (realGaugeMeasure E Set.univ).toReal := by
  have hc (x : ℝ) : E.Ψ₂Sq.eval x = weierstrassFourCubic E x := by
    simp [WeierstrassCurve.Ψ₂Sq, weierstrassFourCubic]
  have hC : Continuous (weierstrassFourCubic E) := by
    simpa only [hc] using E.Ψ₂Sq.continuous
  rw [realGaugeMeasure_univ, ENNReal.toReal_mul]
  norm_num only [ENNReal.toReal_ofNat]
  simp_rw [hc, realWeierstrassPeriod, div_eq_mul_inv]
  rw [integral_const_mul]
  congr 1
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ inv_nonneg.mpr (Real.sqrt_nonneg (weierstrassFourCubic E x)))
    (hC.sqrt.measurable.inv.aestronglyMeasurable)

/-- The existing complex period is the actual native invariant-differential mass. -/
theorem complexWeierstrassPeriod_eq_complexGaugeMeasure_univ_toReal
    (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    complexWeierstrassPeriod E = (complexGaugeMeasure E Set.univ).toReal := by
  have hc (z : ℂ) : E.Ψ₂Sq.eval z = weierstrassFourCubic E z := by
    simp [WeierstrassCurve.Ψ₂Sq, weierstrassFourCubic]
  rw [complexGaugeMeasure_univ_toReal, complexWeierstrassPeriod]
  simp_rw [hc, div_eq_mul_inv]
  rw [integral_const_mul]

/-- Local archimedean BSD period `Ω_w(W)` of `W : WeierstrassCurve K` at an infinite place
`w : InfinitePlace K`: `realWeierstrassPeriod (W.map (w.embedding_of_isReal hw))` if `w` is real,
and `complexWeierstrassPeriod (W.map w.embedding)` if `w` is complex. -/
def infinitePlacePeriod {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (w : InfinitePlace K) : ℝ :=
  if hw : w.IsReal then
    realWeierstrassPeriod (W.map (w.embedding_of_isReal hw))
  else
    complexWeierstrassPeriod (W.map w.embedding)

/-- At every infinite place, the existing local BSD period equals the
absolute invariant-differential Haar mass on the actual point group. -/
theorem infinitePlacePeriod_eq_pointGaugeMass {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (w : InfinitePlace K) :
    infinitePlacePeriod W w =
      if hw : w.IsReal then
        (realGaugeMeasure (W.map (w.embedding_of_isReal hw)) Set.univ).toReal
      else (complexGaugeMeasure (W.map w.embedding) Set.univ).toReal := by
  by_cases hw : w.IsReal
  · simp [infinitePlacePeriod, hw, realWeierstrassPeriod_eq_realGaugeMeasure_univ_toReal]
  · simp [infinitePlacePeriod, hw, complexWeierstrassPeriod_eq_complexGaugeMeasure_univ_toReal]

/-- Global BSD archimedean period `(∏_{w : InfinitePlace K} Ω_w(W_min)) / √|discr K|` attached to a
global minimal Weierstrass model `W_min : WeierstrassCurve K` over `𝓞 K`. -/
def globalMinimalArchimedeanPeriod {K : Type} [Field K] [NumberField K]
    (W_min : WeierstrassCurve K) : ℝ :=
  (∏ w : InfinitePlace K, infinitePlacePeriod W_min w) /
    Real.sqrt |(NumberField.discr K : ℝ)|

end HeightsRegulatorsAndPeriods

/-! ## Section 4: Places, Completions, and Continuous Cohomology Tate–Shafarevich Group `Ш(W/K)` -/

section TateShafarevich

/-- All places of a number field `K`: `Sum.inl w` is an archimedean place `w : InfinitePlace K`,
and `Sum.inr v` is a nonarchimedean place `v : HeightOneSpectrum (𝓞 K)`. -/
abbrev NumberFieldPlace (K : Type) [Field K] [NumberField K] : Type :=
  InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K)

/-- Completion of `K` at `p : NumberFieldPlace K`: `w.Completion` (`≃+* ℝ` or `ℂ`) at an infinite
place `w`, and `v.adicCompletion K` at a finite place `v`. -/
def numberFieldCompletion (K : Type) [Field K] [NumberField K] :
    NumberFieldPlace K → Type
  | .inl w => w.Completion
  | .inr v => v.adicCompletion K

instance instFieldNumberFieldCompletion {K : Type} [Field K] [NumberField K]
    (p : NumberFieldPlace K) : Field (numberFieldCompletion K p) := by
  cases p with
  | inl w => dsimp [numberFieldCompletion]; infer_instance
  | inr v => dsimp [numberFieldCompletion]; infer_instance

instance instAlgebraNumberFieldCompletion {K : Type} [Field K] [NumberField K]
    (p : NumberFieldPlace K) : Algebra K (numberFieldCompletion K p) := by
  cases p with
  | inl w => dsimp [numberFieldCompletion]; infer_instance
  | inr v => dsimp [numberFieldCompletion]; infer_instance

/-- Discrete carrier type of `K̄`-points `(W.toAffine.baseChange (AlgebraicClosure K)).Point`,
equipped with the discrete topology so that `G_K = Field.absoluteGaloisGroup K` acts continuously
for the Krull topology. -/
def NumberFieldEllipticAlgPoints {K : Type} [Field K] (W : WeierstrassCurve K) : Type :=
  (W.toAffine.baseChange (AlgebraicClosure K)).Point

instance instAddCommGroupNumberFieldEllipticAlgPoints {K : Type} [Field K]
    (W : WeierstrassCurve K) : AddCommGroup (NumberFieldEllipticAlgPoints W) := by
  dsimp [NumberFieldEllipticAlgPoints]; infer_instance

instance instTopologicalSpaceNumberFieldEllipticAlgPoints {K : Type} [Field K]
    (W : WeierstrassCurve K) : TopologicalSpace (NumberFieldEllipticAlgPoints W) := ⊥

instance instDiscreteTopologyNumberFieldEllipticAlgPoints {K : Type} [Field K]
    (W : WeierstrassCurve K) : DiscreteTopology (NumberFieldEllipticAlgPoints W) := ⟨rfl⟩

instance instIsTopologicalAddGroupNumberFieldEllipticAlgPoints {K : Type} [Field K]
    (W : WeierstrassCurve K) : IsTopologicalAddGroup (NumberFieldEllipticAlgPoints W) := by
  have : DiscreteTopology (NumberFieldEllipticAlgPoints W × NumberFieldEllipticAlgPoints W) :=
    inferInstance
  exact
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }

/-- Action of `σ : Field.absoluteGaloisGroup K` as a continuous `ℤ`-linear endomorphism of the
discrete module `NumberFieldEllipticAlgPoints W`. -/
def numberFieldEllipticGaloisCLM {K : Type} [Field K] (W : WeierstrassCurve K)
    (σ : Field.absoluteGaloisGroup K) :
    NumberFieldEllipticAlgPoints W →L[ℤ] NumberFieldEllipticAlgPoints W where
  toLinearMap := (Point.map (W' := W.toAffine) σ.toAlgHom).toIntLinearMap
  cont := continuous_of_discreteTopology

/-- Continuous `ℤ`-representation of `Field.absoluteGaloisGroup K` on
`NumberFieldEllipticAlgPoints W`. -/
def numberFieldEllipticContRep {K : Type} [Field K] (W : WeierstrassCurve K) :
    ContRepresentation ℤ (Field.absoluteGaloisGroup K) (NumberFieldEllipticAlgPoints W) where
  toMonoidHom :=
    { toFun := numberFieldEllipticGaloisCLM W
      map_one' := by
        ext P
        change Point.map (AlgEquiv.refl : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K).toAlgHom P = P
        rcases P with _ | ⟨x, y, h⟩ <;> rfl
      map_mul' := fun σ τ ↦ by
        ext P
        change Point.map (σ * τ).toAlgHom P =
          Point.map σ.toAlgHom (Point.map τ.toAlgHom P)
        rcases P with _ | ⟨x, y, h⟩ <;> rfl }

/-- `TopRep ℤ (Field.absoluteGaloisGroup K)` object for `W(K̄)`. -/
abbrev numberFieldEllipticTopRep {K : Type} [Field K] (W : WeierstrassCurve K) :
    TopRep ℤ (Field.absoluteGaloisGroup K) :=
  letI : TopologicalSpace ℤ := ⊥
  letI : DiscreteTopology ℤ := ⟨rfl⟩
  TopRep.of (numberFieldEllipticContRep W)

/-- **Tate–Shafarevich Group `Ш(W/K)`** via Mathlib's `ContinuousCohomology.tateShafarevich` across
all infinite and finite completions `numberFieldCompletion K`. -/
def numberFieldTateShafarevich {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    AddSubgroup (letI : TopologicalSpace ℤ := ⊥
      continuousCohomology 1 (numberFieldEllipticTopRep W)) :=
  letI : TopologicalSpace ℤ := ⊥
  letI : DiscreteTopology ℤ := ⟨rfl⟩
  ContinuousCohomology.tateShafarevich (numberFieldCompletion K) (numberFieldEllipticTopRep W) 1

/-- The **`p`-primary Tate–Shafarevich subgroup `Ш(W/K)[p^∞]`** consisting of all classes in
`numberFieldTateShafarevich W` annihilated by some power `p ^ k` (`k : ℕ`). -/
def numberFieldShaPrimary {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (p : ℕ) :
    AddSubgroup (numberFieldTateShafarevich W) where
  carrier := {x | ∃ k : ℕ, (p ^ k) • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨kx, hkx⟩ ⟨ky, hky⟩
    refine ⟨kx + ky, ?_⟩
    rw [pow_add, mul_smul, smul_add, hky, add_zero, ← mul_smul, mul_comm, mul_smul, hkx,
      smul_zero]
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

/-- Cardinality `#Ш(W/K)[p^∞]` of the `p`-primary Tate–Shafarevich subgroup of `W / K`. -/
def numberFieldShaPrimaryCard {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (p : ℕ) : ℕ :=
  Nat.card (numberFieldShaPrimary W p)

end TateShafarevich

/-! ## Section 5: Number-Field Weak BSD and `p`-Part Strong BSD -/

section BsdPredicates

variable {K : Type} [Field K] [NumberField K]

/-- `L_an : ℂ → ℂ` is an entire analytic continuation of Mathlib's number-field Hasse–Weil
`L`-series `W.LSeries` (defined in `Mathlib.AlgebraicGeometry.EllipticCurve.LFunction` via local
minimal Euler factors across all `HeightOneSpectrum (𝓞 K)`) if `L_an` is analytic on all of `ℂ`
and agrees with `W.LSeries s` on the Hasse absolute-convergence half-plane `{3 / 2 < s.re}`. -/
def HasEntireNumberFieldHasseWeilL (W : WeierstrassCurve K) (L_an : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L_an Set.univ ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L_an s = W.LSeries s

/-- **The Weak Birch–Swinnerton-Dyer Conjecture for `W : WeierstrassCurve K`** (`[W.IsElliptic]`):
Asserts that `W(K)` has a finite `ℤ`-basis `P : Fin r → W.toAffine.Point` modulo torsion and finite
torsion subgroup, `W.LSeries` admits an entire analytic continuation `L_an : ℂ → ℂ`, and `L_an`
vanishes at `s = 1` to exact order `r` (`analyticOrderAt L_an 1 = (r : ENat)`). -/
def NumberFieldWeakBsdFor (W : WeierstrassCurve K) [W.IsElliptic] : Prop :=
  ∃ (r : ℕ) (P : Fin r → W.toAffine.Point) (L_an : ℂ → ℂ),
    IsNumberFieldMordellWeilBasisModTorsion W P ∧
    Finite {Q : W.toAffine.Point // IsOfFinAddOrder Q} ∧
    HasEntireNumberFieldHasseWeilL W L_an ∧
    analyticOrderAt L_an 1 = (r : ENat)

/-- **The `ℓ`-Part of the Strong Birch–Swinnerton-Dyer Formula for `W : WeierstrassCurve K`** at a
prime `ℓ` (`[Fact ℓ.Prime]`):
Asserts unconditionally for `W / K` that:
1. `W` admits a global minimal Weierstrass model `W_min` over `𝓞 K`, a finite Mordell–Weil basis
   `P : Fin r → W.toAffine.Point` modulo torsion, finite torsion `W(K)_tors`, finite Tamagawa
   support `{v | c_v(W/K) ≠ 1}`, finite `ℓ`-primary Tate–Shafarevich subgroup `Ш(W/K)[ℓ^∞]`, and an
   entire analytic continuation `L_an : ℂ → ℂ` of `W.LSeries`;
2. `L_an` vanishes at `s = 1` to exact order `r` (`analyticOrderAt L_an 1 = (r : ENat)`);
3. the normalized leading Taylor coefficient is a positive rational number `q_an ∈ ℚ` (`0 < q_an`):
   `lim_{s → 1} L_an(s) / (s - 1)^r = q_an · globalMinimalArchimedeanPeriod W_min · numberFieldBsdRegulator W P`;
4. the `ℓ`-adic valuation of `q_an` equals the exact `ℓ`-adic valuation of the arithmetic BSD
   quotient `(#Ш(W/K)[ℓ^∞] · ∏_v c_v(W/K)) / (#W(K)_tors)²`. -/
def NumberFieldStrongBsdAtPrimeFor (W : WeierstrassCurve K) [W.IsElliptic]
    (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ (W_min : WeierstrassCurve K) (_ : W_min.IsElliptic) (r : ℕ)
    (P : Fin r → W.toAffine.Point) (L_an : ℂ → ℂ) (q_an : ℚ),
    0 < q_an ∧
    IsNumberFieldGlobalMinimalModelFor W W_min ∧
    IsNumberFieldMordellWeilBasisModTorsion W P ∧
    Finite {Q : W.toAffine.Point // IsOfFinAddOrder Q} ∧
    Finite (numberFieldShaPrimary W ℓ) ∧
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦ numberFieldLocalTamagawa W v).Finite ∧
    HasEntireNumberFieldHasseWeilL W L_an ∧
    analyticOrderAt L_an 1 = (r : ENat) ∧
    Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ r) (𝓝[≠] (1 : ℂ))
      (𝓝 ((((q_an : ℝ) * globalMinimalArchimedeanPeriod W_min *
        numberFieldBsdRegulator W P) : ℝ) : ℂ)) ∧
    padicValRat ℓ q_an =
      padicValRat ℓ (((numberFieldShaPrimaryCard W ℓ : ℚ) *
        (numberFieldGlobalTamagawa W : ℚ)) / ((numberFieldTorsionCard W : ℚ) ^ 2))

end BsdPredicates

/-! ## Section 6: Canonical Cyclic Cubic Fields `K_p ⊂ ℚ(ζ_p)` and the `X₀(24)` Twist Family -/

section CyclicCubicAndX024Family

/-- The index-`3` subgroup of `Gal(ℚ(ζ_p) / ℚ)` generated by all third powers `σ ^ 3`
(for `p` prime with `p % 3 = 1`, `Gal(ℚ(ζ_p) / ℚ) ≃* (ZMod p)ˣ` is cyclic of order `p - 1`, so
this subgroup has index `3` and contains complex conjugation `(-1)^3 = -1`). -/
def cubicPowerGaloisSubgroup (p : ℕ) [NeZero p] :
    Subgroup (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) :=
  Subgroup.closure (Set.range fun σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ ↦ σ ^ 3)

/-- **Canonical Prime-Conductor Cyclic Cubic Field `K_p ⊂ ℚ(ζ_p)^+`**:
Defined canonically as the fixed subfield `IntermediateField.fixedField (cubicPowerGaloisSubgroup p)`
inside Mathlib's `CyclotomicField p ℚ`. For every prime `p` with `p % 3 = 1`, `CyclicCubicField p`
is a totally real Galois cubic number field (`[K_p : ℚ] = 3`, `discr K_p = p²`). -/
abbrev CyclicCubicField (p : ℕ) [NeZero p] : Type :=
  IntermediateField.fixedField (cubicPowerGaloisSubgroup p)

instance instNumberFieldCyclicCubicField (p : ℕ) [NeZero p] :
    NumberField (CyclicCubicField p) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

/-- A rational prime `ℓ` is **inert** in a number field `K` if the principal ideal `(ℓ) · 𝓞 K` is a
prime ideal of `𝓞 K`. -/
def IsInertPrimeInNumberField (K : Type*) [Field K] [NumberField K] (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ (Ideal.span {(ℓ : 𝓞 K)}).IsPrime

/-- Weierstrass curve `y² = (x - e₁)(x - e₂)(x - e₃)` over any commutative ring `R`, given in
standard Weierstrass coefficients `a₁ = a₃ = 0`, `a₂ = -(e₁ + e₂ + e₃)`,
`a₄ = e₁ e₂ + e₁ e₃ + e₂ e₃`, `a₆ = -e₁ e₂ e₃`. -/
def cubicTwoTorsionCurve {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -(e₁ + e₂ + e₃)
  a₃ := 0
  a₄ := e₁ * e₂ + e₁ * e₃ + e₂ * e₃
  a₆ := -(e₁ * e₂ * e₃)

/-- **Modular Curve `X₀(24)` (`Cremona 24a1`)**:
`y² = (x + 2)(x - 1)(x - 2) = x³ - x² - 4 x + 4`, a global minimal non-CM rational elliptic curve
of conductor `24`, discriminant `Δ = 2304 = 2^8 · 3^2`, `j = 35152 / 9 ∉ ℤ`, and
`#X₀(24)(ℚ)_tors = 8`. -/
def x024Curve : WeierstrassCurve ℚ :=
  cubicTwoTorsionCurve (-2 : ℚ) 1 2

/-- **Quadratic Twist Family `E_q = x024Twist q` of `X₀(24)`**:
`y² = (x + 2q)(x - q)(x - 2q) = x³ - q x² - 4 q² x + 4 q³` (`Δ = 2^8 · 3^2 · q^6`,
`j = 35152 / 9 ∉ ℤ`). -/
def x024Twist (q : ℕ) : WeierstrassCurve ℚ :=
  cubicTwoTorsionCurve (-2 * (q : ℚ)) (q : ℚ) (2 * (q : ℚ))

/-- Base-change ellipticity instance `(W.baseChange S).IsElliptic`. -/
instance instIsEllipticBaseChange {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve R) [W.IsElliptic] : (W.baseChange S).IsElliptic := by
  unfold WeierstrassCurve.baseChange
  infer_instance

theorem x024Curve_Δ : x024Curve.Δ = 2304 := by
  simp only [x024Curve, cubicTwoTorsionCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance instIsEllipticX024Curve : x024Curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, x024Curve_Δ]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem x024Twist_Δ (q : ℕ) : (x024Twist q).Δ = 2304 * (q : ℚ) ^ 6 := by
  simp only [x024Twist, cubicTwoTorsionCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

instance instIsEllipticX024Twist (q : ℕ) [NeZero q] : (x024Twist q).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, x024Twist_Δ]
  refine isUnit_iff_ne_zero.mpr ?_
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (Nat.cast_ne_zero.mpr (NeZero.ne q)))

theorem x024Twist_j (q : ℕ) [NeZero q] : (x024Twist q).j = (35152 : ℚ) / 9 := by
  have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hc4 : (x024Twist q).c₄ = 208 * (q : ℚ) ^ 2 := by
    simp only [x024Twist, cubicTwoTorsionCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
    ring
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hc4, x024Twist_Δ]
  field_simp [hq]
  norm_num

end CyclicCubicAndX024Family

end TruthMines.CyclicCubicTwoPartBsd

end
