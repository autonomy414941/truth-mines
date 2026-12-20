module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import TruthMines.UniversalBsdRegulatorAndPeriods.RealPeriodAndTwist

/-!
# Canonical Definitions for the Strong Birch–Swinnerton-Dyer Formula Over `ℚ`

Shared specification contract for `TruthMines.StrongBsdAndTamagawa`, grounding every invariant of
the Strong Birch–Swinnerton-Dyer leading-coefficient formula for an elliptic curve
`W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) directly in Mathlib's `WeierstrassCurve.LSeries`,
`WeierstrassCurve.IsMinimal`, `WeierstrassCurve.reduction`, and
`ContinuousCohomology.tateShafarevich`, together with `realPeriod` from
`TruthMines.UniversalBsdRegulatorAndPeriods` and the LMFDB/BSD-normalized height Gram determinant
`bsdRegulator` from `TruthMines.MultiplicativeBsdRegulator`:

* `IsGlobalMinimalModel` & `IsGlobalMinimalModelFor`: global `ℤ`-integral Weierstrass equation
  that is locally minimal over `ℤ_[p]` at every rational prime `p`.
* `IsMordellWeilBasisModTorsion`: `ℤ`-linearly independent `r`-tuple `P : Fin r → W.toAffine.Point`
  spanning `W(ℚ)` modulo `W(ℚ)_tors` (`bsdRegulator W P` equals the classical BSD / LMFDB regulator
  `Reg(W/ℚ)`, including `bsdRegulator W ![] = 1` at rank `r = 0`).
* `nonsingularReductionSet`, `nonsingularReductionSubgroup`, `localTamagawaNumber`, and
  `globalTamagawaProduct`: points of `W_min(ℚ_[p])` reducing to the smooth locus of the special
  fiber `(W_min.reduction ℤ_[p]) / 𝔽_p` (including formal-group points reducing to `𝒪`), local
  Tamagawa index `c_p(W/ℚ) = [W(ℚ_p) : W_0(ℚ_p)]`, and global product `∏' p, c_p(W/ℚ)`.
* `RatPlace`, `ratCompletion`, `ellipticTopRep`, `ellipticTateShafarevich`, and `shaCard`:
  continuous Galois cohomology Tate–Shafarevich group
  `Ш(W/ℚ) = ker(H¹_cont(G_ℚ, W(ℚ̄)) → ∏_v H¹_cont(G_{ℚ_v}, W(ℚ̄)))` across `v = ∞` (`ℝ`) and all
  finite primes `v = p` (`ℚ_[p]`) via `ContinuousCohomology.tateShafarevich`.
* `torsionCard`: cardinality `#W(ℚ)_tors` of rational torsion points.
* `HasEntireHasseWeilL` & `StrongBsdFor`: entire analytic continuation `L_an : ℂ → ℂ` of
  `W.LSeries` on `{s ∈ ℂ | 3 / 2 < s.re}`, order of vanishing `ord_{s=1} L_an(s) = r`, finiteness
  of `Ш(W/ℚ)`, and the exact leading-Taylor-coefficient equality
  `lim_{s → 1} L_an(s) / (s - 1)^r = (Ω_{W/ℚ} · Reg(W/ℚ) · #Ш(W/ℚ) · ∏_p c_p(W/ℚ)) / (#W(ℚ)_tors)²`.
-/

@[expose] public section

noncomputable section

open Filter Topology WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Global Minimal Weierstrass Models and Mordell–Weil Bases Modulo Torsion -/

/-- A rational Weierstrass curve `W_min : WeierstrassCurve ℚ` is a **global minimal model** over `ℤ`
if it is `ℤ`-integral and its base change to `ℚ_[p]` is `ℤ_[p]`-minimal at every rational prime `p`. -/
def IsGlobalMinimalModel (W_min : WeierstrassCurve ℚ) : Prop :=
  WeierstrassCurve.IsIntegral ℤ W_min ∧
    ∀ (p : ℕ) [Fact p.Prime], WeierstrassCurve.IsMinimal ℤ_[p] (W_min.baseChange ℚ_[p])

/-- `W_min` is a global minimal Weierstrass model for `W` over `ℚ` if `W_min = C • W` for some
rational Weierstrass change of variables `C : VariableChange ℚ` and `IsGlobalMinimalModel W_min`. -/
def IsGlobalMinimalModelFor (W W_min : WeierstrassCurve ℚ) : Prop :=
  (∃ C : VariableChange ℚ, C • W = W_min) ∧ IsGlobalMinimalModel W_min

/-- An `r`-tuple `P : Fin r → W.toAffine.Point` forms a **`ℤ`-basis of `W(ℚ)` modulo torsion** if
`P` is `ℤ`-linearly independent and every rational point `Q ∈ W(ℚ)` decomposes as a torsion point
plus a `ℤ`-linear combination of `P`. -/
def IsMordellWeilBasisModTorsion (W : WeierstrassCurve ℚ) {r : ℕ}
    (P : Fin r → W.toAffine.Point) : Prop :=
  LinearIndependent ℤ P ∧
    ∀ Q : W.toAffine.Point, ∃ (T : W.toAffine.Point) (c : Fin r → ℤ),
      IsOfFinAddOrder T ∧ Q = T + ∑ i : Fin r, c i • P i

/-- Cardinality `#W(ℚ)_tors` of the torsion subgroup of `W(ℚ)`. -/
def torsionCard (W : WeierstrassCurve ℚ) : ℕ :=
  Nat.card {Q : W.toAffine.Point // IsOfFinAddOrder Q}

/-! ## Section 2: Local Nonsingular Reduction Subgroup `E_0(ℚ_p)` and Tamagawa Numbers `c_p` -/

section LocalTamagawa

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The set of `K`-rational points on an `R`-minimal Weierstrass model `W_loc` whose projective
reduction modulo the maximal ideal of `R` lies in the smooth locus of `W_loc.reduction R`:
- the point at infinity `0`;
- formal-group points `Point.some x y h` with `x ∉ range (algebraMap R K)` (which have negative
  valuation and reduce projectively to `[0 : 1 : 0] = 0`); and
- `R`-integral affine points `(x₀, y₀) ∈ R²` whose residue class `(x̄₀, ȳ₀)` is nonsingular on
  `(W_loc.reduction R).toAffine`. -/
def nonsingularReductionSet (W_loc : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W_loc] :
    Set W_loc.toAffine.Point :=
  {P | match P with
    | 0 => True
    | Point.some x y _ =>
        (¬ ∃ x₀ : R, algebraMap R K x₀ = x) ∨
        ∃ (x₀ y₀ : R), algebraMap R K x₀ = x ∧ algebraMap R K y₀ = y ∧
          (W_loc.reduction R).toAffine.Nonsingular
            (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀)}

/-- The local nonsingular-reduction subgroup `W_{loc, 0}(K) ≤ W_loc(K)` (whose underlying set
coincides with `nonsingularReductionSet R W_loc` by chord-and-tangent reduction on the smooth locus). -/
def nonsingularReductionSubgroup (W_loc : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W_loc] :
    AddSubgroup W_loc.toAffine.Point :=
  AddSubgroup.closure (nonsingularReductionSet R W_loc)

end LocalTamagawa

/-- Local Tamagawa number `c_p(W/ℚ) = [W(ℚ_p) : W_0(ℚ_p)]` of `W : WeierstrassCurve ℚ` at a prime
`p`, computed on the `ℤ_[p]`-minimal model `(W.baseChange ℚ_[p]).minimal ℤ_[p]`. -/
def localTamagawaNumber (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] : ℕ :=
  letI W_p := (W.baseChange ℚ_[p]).minimal ℤ_[p]
  (nonsingularReductionSubgroup ℤ_[p] W_p).index

/-- Global Tamagawa product `∏_{p prime} c_p(W/ℚ)` over all rational primes `p : Nat.Primes`. -/
def globalTamagawaProduct (W : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes, @localTamagawaNumber W p.1 ⟨p.2⟩

/-! ## Section 3: Discrete Continuous `G_ℚ`-Module `W(ℚ̄)` and Tate–Shafarevich Group `Ш(W/ℚ)` -/

/-- All places of `ℚ`: `Sum.inl ()` is the archimedean place `∞`, and `Sum.inr p` is the `p`-adic
place attached to `p : Nat.Primes`. -/
abbrev RatPlace : Type := Unit ⊕ Nat.Primes

/-- Completion of `ℚ` at `v : RatPlace` (`ℝ` at `∞` and `ℚ_[p]` at a prime `p`). -/
def ratCompletion : RatPlace → Type
  | .inl _ => ℝ
  | .inr p => @Padic p.1 ⟨p.2⟩

instance instFieldRatCompletion (v : RatPlace) : Field (ratCompletion v) := by
  cases v with
  | inl _ => dsimp [ratCompletion]; infer_instance
  | inr p =>
    have : Fact p.1.Prime := ⟨p.2⟩
    dsimp [ratCompletion]
    infer_instance

instance instAlgebraRatCompletion (v : RatPlace) : Algebra ℚ (ratCompletion v) := by
  cases v with
  | inl _ => dsimp [ratCompletion]; infer_instance
  | inr p =>
    have : Fact p.1.Prime := ⟨p.2⟩
    dsimp [ratCompletion]
    infer_instance

/-- Discrete carrier type of `ℚ̄`-points `(W.toAffine.baseChange (AlgebraicClosure ℚ)).Point`,
equipped with the discrete topology so that `G_ℚ = Field.absoluteGaloisGroup ℚ` acts continuously
for the Krull topology. -/
def EllipticAlgPoints (W : WeierstrassCurve ℚ) : Type :=
  (W.toAffine.baseChange (AlgebraicClosure ℚ)).Point

instance instAddCommGroupEllipticAlgPoints (W : WeierstrassCurve ℚ) :
    AddCommGroup (EllipticAlgPoints W) := by
  dsimp [EllipticAlgPoints]; infer_instance

instance instTopologicalSpaceEllipticAlgPoints (W : WeierstrassCurve ℚ) :
    TopologicalSpace (EllipticAlgPoints W) := ⊥

instance instDiscreteTopologyEllipticAlgPoints (W : WeierstrassCurve ℚ) :
    DiscreteTopology (EllipticAlgPoints W) := ⟨rfl⟩

instance instIsTopologicalAddGroupEllipticAlgPoints (W : WeierstrassCurve ℚ) :
    IsTopologicalAddGroup (EllipticAlgPoints W) := by
  have : DiscreteTopology (EllipticAlgPoints W × EllipticAlgPoints W) := inferInstance
  exact
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }

/-- Action of `σ : Field.absoluteGaloisGroup ℚ` as a continuous `ℤ`-linear endomorphism of the
discrete module `EllipticAlgPoints W`. -/
def ellipticGaloisCLM (W : WeierstrassCurve ℚ) (σ : Field.absoluteGaloisGroup ℚ) :
    EllipticAlgPoints W →L[ℤ] EllipticAlgPoints W where
  toLinearMap := (Point.map (W' := W.toAffine) σ.toAlgHom).toIntLinearMap
  cont := continuous_of_discreteTopology

/-- Continuous `ℤ`-representation of `Field.absoluteGaloisGroup ℚ` on `EllipticAlgPoints W`. -/
def ellipticContRep (W : WeierstrassCurve ℚ) :
    ContRepresentation ℤ (Field.absoluteGaloisGroup ℚ) (EllipticAlgPoints W) where
  toMonoidHom :=
    { toFun := ellipticGaloisCLM W
      map_one' := by
        ext P
        change Point.map (AlgEquiv.refl : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ).toAlgHom P = P
        rcases P with _ | ⟨x, y, h⟩ <;> rfl
      map_mul' := fun σ τ ↦ by
        ext P
        change Point.map (σ * τ).toAlgHom P =
          Point.map σ.toAlgHom (Point.map τ.toAlgHom P)
        rcases P with _ | ⟨x, y, h⟩ <;> rfl }

/-- `TopRep ℤ (Field.absoluteGaloisGroup ℚ)` object for `W(ℚ̄)`. -/
abbrev ellipticTopRep (W : WeierstrassCurve ℚ) :
    TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
  letI : TopologicalSpace ℤ := ⊥
  letI : DiscreteTopology ℤ := ⟨rfl⟩
  TopRep.of (ellipticContRep W)

/-- **Tate–Shafarevich Group `Ш(W/ℚ)`** via Mathlib's `ContinuousCohomology.tateShafarevich` across
all places `v : RatPlace` (`ℝ` and `ℚ_[p]` for every prime `p`). -/
def ellipticTateShafarevich (W : WeierstrassCurve ℚ) :
    AddSubgroup (letI : TopologicalSpace ℤ := ⊥; continuousCohomology 1 (ellipticTopRep W)) :=
  letI : TopologicalSpace ℤ := ⊥
  letI : DiscreteTopology ℤ := ⟨rfl⟩
  ContinuousCohomology.tateShafarevich ratCompletion (ellipticTopRep W) 1

/-- Cardinality `#Ш(W/ℚ)` of the Tate–Shafarevich group of `W / ℚ`. -/
def shaCard (W : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (ellipticTateShafarevich W)

/-! ## Section 4: Analytic Continuation of `W.LSeries` and the Strong BSD Leading-Coefficient Formula -/

/-- `L_an : ℂ → ℂ` is an entire analytic continuation of the Hasse–Weil `L`-series `W.LSeries`
(defined in `Mathlib.AlgebraicGeometry.EllipticCurve.LFunction` via minimal local Euler factors at
all primes) if `L_an` is analytic on all of `ℂ` and agrees with `W.LSeries s` on the Hasse
absolute-convergence half-plane `{s ∈ ℂ | 3 / 2 < s.re}`. -/
def HasEntireHasseWeilL (W : WeierstrassCurve ℚ) (L_an : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L_an Set.univ ∧ ∀ s : ℂ, (3 : ℝ) / 2 < s.re → L_an s = W.LSeries s

/-- **The Strong Birch–Swinnerton-Dyer Formula for `W : WeierstrassCurve ℚ`** (`[W.IsElliptic]`):
Asserts unconditionally for `W / ℚ` that:
1. `W` admits a global minimal Weierstrass model `W_min` over `ℤ`, a finite Mordell–Weil basis
   `P : Fin r → W.toAffine.Point` modulo torsion, a finite torsion subgroup, a finite
   Tate–Shafarevich group `Ш(W/ℚ)`, finite local Tamagawa support `{p | c_p(W/ℚ) ≠ 1}`, and an
   entire analytic continuation `L_an : ℂ → ℂ` of `W.LSeries`;
2. `L_an` vanishes at `s = 1` to exact order `r` (`analyticOrderAt L_an 1 = (r : ENat)`); and
3. the leading Taylor coefficient `lim_{s → 1} L_an(s) / (s - 1)^r` equals the positive real BSD
   invariant
   `(realPeriod W_min * bsdRegulator W P * #Ш(W/ℚ) * ∏_p c_p(W/ℚ)) / (#W(ℚ)_tors)²`. -/
def StrongBsdFor (W : WeierstrassCurve ℚ) [W.IsElliptic] : Prop :=
  ∃ (W_min : WeierstrassCurve ℚ) (_ : W_min.IsElliptic) (r : ℕ)
    (P : Fin r → W.toAffine.Point) (L_an : ℂ → ℂ),
    IsGlobalMinimalModelFor W W_min ∧
    IsMordellWeilBasisModTorsion W P ∧
    Finite {Q : W.toAffine.Point // IsOfFinAddOrder Q} ∧
    Finite (ellipticTateShafarevich W) ∧
    (Function.mulSupport fun p : Nat.Primes ↦ @localTamagawaNumber W p.1 ⟨p.2⟩).Finite ∧
    HasEntireHasseWeilL W L_an ∧
    analyticOrderAt L_an 1 = (r : ENat) ∧
    Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ r) (𝓝[≠] (1 : ℂ))
      (𝓝 (((realPeriod W_min * bsdRegulator W P * (shaCard W : ℝ) *
        (globalTamagawaProduct W : ℝ)) / ((torsionCard W : ℝ) ^ 2) : ℝ) : ℂ))

end TruthMines.StrongBsdAndTamagawa

end
