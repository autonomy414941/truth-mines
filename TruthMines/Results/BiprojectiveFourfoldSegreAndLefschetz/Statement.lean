/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSegreMoments
public import TruthMines.Core.Geometry.EtaleMotives.TopChernExpectedZeros
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveHyperplaneChern
public import TruthMines.Core.Geometry.EtaleMotives.ChowCharacterDegree
public import TruthMines.Core.Geometry.EtaleMotives.RationalChowQuotient
public import TruthMines.Core.Geometry.EtaleMotives.AdicRingCohomology
public import TruthMines.Core.Geometry.EtaleMotives.AdicCohomologyFunctor
public import TruthMines.Core.Geometry.EtaleMotives.GeometricTateCohomology
public import TruthMines.Core.Geometry.EtaleMotives.ProEtaleLineBundleClass
public import TruthMines.Core.Geometry.EtaleMotives.FiniteTensorFrames
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Hartshorne–Serre Segre Positivity (`2β ≤ u v` and Unrestricted `min(u, v) ≤ 4`), Non-Circular Divisor Rigidity, and Unconditional Lefschetz `B_3(W)` on Smooth Codimension-2 Fourfolds in `ℙ³ × ℙ³`

Non-proxy statements directly on `TruthMines.Core.Geometry.EtaleMotives` schemes, integral and
rational Chow groups, and genuine pro-étale `ℚ_ℓ`-cohomology (`RationalEllAdicCohomology`) over
an algebraically closed field `k`:

1. `Claim.segreSix_nonneg_of_two_beta_le_uv`: Arbitrary-characteristic (`p ≥ 0`) automatic
   irreducibility (`IsIntegral W`) and Segre nonnegativity `0 ≤ s_6(E)` across `2β ≤ u v` for every
   rank-2 locally free sheaf `E` on `ℙ³_k ×_k ℙ³_k` with `0 < u, 0 < v` admitting a nonempty smooth
   4-dimensional zero locus `W = Z(s)` (requiring neither `[IsIntegral W]` nor factor-dominance
   assumptions: full `ℙ³_k` fibers are excluded in integral Chow, disjoint components are impossible,
   `α = 0` or `γ = 0` forces global splitting `E ≅ O_X(l, v) ⊕ O_X(u - l, 0)` with `s_6(E) > 0`,
   and for `α, γ > 0` the codimension-2 inequality `2 α γ ≤ β²` holds non-circularly from ordinary
   Khovanskii–Teissier `α γ ≤ β²` + surface mixed Hodge index / multiprojective Barth + pure-cubic
   `1`-cycle determinant `-α γ < 0` + primitive 2-cycle self-intersection).
2. `Claim.segreSix_zero_externalTwist_iff`: Arbitrary-characteristic (`p ≥ 0`) characterization of
   `s_6(E) = 0` inside `0 < u, 0 < v, 2β ≤ u v` as external twists `pr₁^* F ⊗ O_X(0, m)` or
   `pr₂^* F ⊗ O_X(m, 0)` (`m ≥ 1`) of globally generated rank-2 locally free sheaves `F` on `ℙ³_k`
   satisfying `2 c₂(F) = c₁(F)²` (e.g. twisted null-correlation `O_X(1, 0) ⊗ pr₂^*(F_nc(1))` with
   `(u, v, α, β, γ) = (2, 2, 2, 2, 1)`, global generation proved in all characteristics via
   Samuel-multiplicity blow-up on `ℙ_quot(F)`).
3. `Claim.segreSix_nonneg_of_minChernOne_le_four_charZero`: Characteristic-zero (`[CharZero k]`)
   unconditional Segre nonnegativity `0 ≤ s_6(E)` across the entire unbounded low-degree band
   `min(u, v) ≤ 4` without `2β ≤ u v` or Stein connectedness `d = 1` hypotheses, with strict
   positivity `0 < s_6(E)` whenever `u v < 2β`.
4. `Claim.oddCohomology_vanishes_of_semiample_posSegre`: Arbitrary-characteristic (`p ≥ 0`)
   odd-cohomology vanishing `H^3(W, ℚ_ℓ) = H^5(W, ℚ_ℓ) = 0` (`∀ ℓ ≠ char k`) whenever `O_B(A)` on
   `B = Bl_W(ℙ³_k ×_k ℙ³_k)` is semiample and `0 < s_6(E)`, concentrating all nontrivial
   odd-cohomology semiample instances onto the `s_6(E) = 0` boundary (realized by canonically
   polarized general-type coniveau-`0` fourfolds `W^{(d, e)}`, e.g. `(d, e) = (3, 4)` with `b_3 = 300`).
5. `Claim.lefschetzB3_unconditional_regimes`: Unconditional Grothendieck Lefschetz Standard
   Conjecture `B_3(W)` (a single `ℓ`-independent rational correspondence `Γ ∈ CH^3(W ×_k W)_ℚ`
   inverting `L_{W,3} = c₁^ét(O_W(1,1)) ∪ -` across all primes `ℓ ≠ char k`) whenever `O_B(A)` is
   semiample, or `(2β ≤ u v ∧ s_6(E) = 0)`, or `α = 0`, or `γ = 0` (all in arbitrary characteristic
   `p ≥ 0`), or `(CharZero k ∧ min(u, v) ≤ 3)` (without any semiampleness assumption).
-/

set_option autoImplicit false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open TopologicalSpace
open scoped BigOperators TensorProduct

namespace TruthMines.Results.BiprojectiveFourfoldSegreAndLefschetz

open TruthMines.Core.Geometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.ChowPush
open TruthMines.Core.Geometry.EtaleMotives.Projectivization
open TruthMines.Core.Geometry.EtaleMotives.Projectivization.Relative

/-! ## 1. Ambient Biprojective Sixfold `X = ℙ³_k ×_k ℙ³_k` and Factor Line Bundles -/

/-- Canonical `k`-structure morphism `Z₁ ×_k Z₂ ⟶ Spec k` on `pullback s₁ s₂`. -/
def prodStructureMorphism {k : Type} [Field k] {Z₁ Z₂ : Scheme.{0}}
    (s₁ : Z₁ ⟶ Spec (.of k)) (s₂ : Z₂ ⟶ Spec (.of k)) :
    pullback s₁ s₂ ⟶ Spec (.of k) :=
  pullback.fst s₁ s₂ ≫ s₁

instance prodStructureMorphism_isProper {k : Type} [Field k] {Z₁ Z₂ : Scheme.{0}}
    (s₁ : Z₁ ⟶ Spec (.of k)) (s₂ : Z₂ ⟶ Spec (.of k)) [IsProper s₁] [IsProper s₂] :
    IsProper (prodStructureMorphism s₁ s₂) := by
  unfold prodStructureMorphism
  infer_instance

instance prodStructureMorphism_isNoetherian {k : Type} [Field k] {Z₁ Z₂ : Scheme.{0}}
    (s₁ : Z₁ ⟶ Spec (.of k)) (s₂ : Z₂ ⟶ Spec (.of k)) [IsProper s₁] [IsProper s₂] :
    AlgebraicGeometry.IsNoetherian (pullback s₁ s₂) :=
  noetherianOverField (prodStructureMorphism s₁ s₂)

/-- Codimension-`i` rational Chow group `CH^i(Z ×_k Z)_ℚ` on the genuine scheme fiber square
`pullback s s`, indexed relative to `2 * d`. -/
abbrev RationalSquareCodimGroup {k : Type} [Field k] {Z : Scheme.{0}}
    (s : Z ⟶ Spec (.of k)) [IsProper s] (d : ℕ) (i : ℤ) : Type :=
  RationalChowGroup (.ofField (prodStructureMorphism s s)) (((2 * d : ℕ) : ℤ) - i)

/-- Degree transport along propositional degree equalities on `CoeffCohomology R Z`. -/
def coeffCohomTransport (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (Z : Scheme.{0}) {m n : ℕ} (h : m = n) :
    CoeffCohomology R Z m ≃ₗ[R] CoeffCohomology R Z n := by
  subst h
  exact LinearEquiv.refl R _

/-- Projective 3-space `ℙ³_k` as a genuine Mathlib `Scheme` in universe `0`. -/
abbrev P3 (k : Type) [Field k] : Scheme.{0} :=
  ProjectiveSpace.scheme (Fin 4) k

/-- Structure morphism `ℙ³_k ⟶ Spec k`. -/
def p3Proj (k : Type) [Field k] : P3 k ⟶ Spec (.of k) :=
  ProjectiveSpace.projection (Fin 4) k

instance p3Proj_isProper (k : Type) [Field k] : IsProper (p3Proj k) := by
  unfold p3Proj
  infer_instance

instance p3_isSeparated (k : Type) [Field k] : (P3 k).IsSeparated :=
  ⟨by rw [← terminal.comp_from (p3Proj k)]; infer_instance⟩

/-- The biprojective sixfold `X = ℙ³_k ×_k ℙ³_k`. -/
abbrev P3xP3 (k : Type) [Field k] : Scheme.{0} :=
  pullback (p3Proj k) (p3Proj k)

/-- First factor projection `pr₁ : ℙ³_k ×_k ℙ³_k ⟶ ℙ³_k`. -/
def pr₁ (k : Type) [Field k] : P3xP3 k ⟶ P3 k :=
  pullback.fst (p3Proj k) (p3Proj k)

/-- Second factor projection `pr₂ : ℙ³_k ×_k ℙ³_k ⟶ ℙ³_k`. -/
def pr₂ (k : Type) [Field k] : P3xP3 k ⟶ P3 k :=
  pullback.snd (p3Proj k) (p3Proj k)

/-- Structure morphism `s_X : ℙ³_k ×_k ℙ³_k ⟶ Spec k`. -/
def p3xP3Proj (k : Type) [Field k] : P3xP3 k ⟶ Spec (.of k) :=
  pr₁ k ≫ p3Proj k

instance pr₁_isProper (k : Type) [Field k] : IsProper (pr₁ k) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback (p3Proj k) (p3Proj k)).flip
    (inferInstance : IsProper (p3Proj k))

instance pr₂_isProper (k : Type) [Field k] : IsProper (pr₂ k) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback (p3Proj k) (p3Proj k))
    (inferInstance : IsProper (p3Proj k))

instance p3xP3Proj_isProper (k : Type) [Field k] : IsProper (p3xP3Proj k) := by
  unfold p3xP3Proj
  infer_instance

instance p3xP3_isNoetherian (k : Type) [Field k] : AlgebraicGeometry.IsNoetherian (P3xP3 k) :=
  noetherianOverField (p3xP3Proj k)

instance p3xP3_isSeparated (k : Type) [Field k] : (P3xP3 k).IsSeparated :=
  ⟨by rw [← terminal.comp_from (p3xP3Proj k)]; infer_instance⟩

/-- Positive tensor powers `L^{⊗ (n + 1)}` (`n : ℕ`, representing exponent `m = n + 1 ≥ 1`) of a
genuine scheme module `L : Z.Modules`. -/
def tensorPowPos {Z : Scheme.{0}} (L : Z.Modules) : ℕ → Z.Modules
  | 0 => L
  | n + 1 => sheafTensor Z.sheaf (tensorPowPos L n) L

/-- Rank-one local freeness of every positive tensor power `L^{⊗ (n + 1)}`. -/
theorem tensorPowPos_rankOne {Z : Scheme.{0}} (L : Z.Modules) (hL : IsRankOneSchemeModule L) :
    ∀ n : ℕ, IsRankOneSchemeModule (tensorPowPos L n)
  | 0 => hL
  | n + 1 => isRankOneSchemeModule_tensor (tensorPowPos_rankOne L hL n) hL

/-- Positive twisting line bundle `O_{ℙ³_k}(n + 1)` (`n : ℕ`) on `ℙ³_k`. -/
def p3PosTwist (k : Type) [Field k] (n : ℕ) : (P3 k).Modules :=
  tensorPowPos (ProjectiveSpace.twistOne (Fin 4) k) n

/-- Factor hyperplane line bundle `O_X(1, 0) = pr₁^* O_{ℙ³_k}(1)` on `ℙ³_k ×_k ℙ³_k`. -/
def lineH₁ (k : Type) [Field k] : (P3xP3 k).Modules :=
  (Scheme.Modules.pullback (pr₁ k)).obj (ProjectiveSpace.twistOne (Fin 4) k)

/-- Factor hyperplane line bundle `O_X(0, 1) = pr₂^* O_{ℙ³_k}(1)` on `ℙ³_k ×_k ℙ³_k`. -/
def lineH₂ (k : Type) [Field k] : (P3xP3 k).Modules :=
  (Scheme.Modules.pullback (pr₂ k)).obj (ProjectiveSpace.twistOne (Fin 4) k)

/-- Diagonal ample line bundle `O_X(1, 1) = O_X(1, 0) ⊗ O_X(0, 1)` on `ℙ³_k ×_k ℙ³_k`. -/
def lineH₁₂ (k : Type) [Field k] : (P3xP3 k).Modules :=
  sheafTensor (P3xP3 k).sheaf (lineH₁ k) (lineH₂ k)

/-- Rank-one witness for `O_X(1, 0)`. -/
theorem lineH₁_rankOne (k : Type) [Field k] : IsRankOneSchemeModule (lineH₁ k) :=
  isRankOneSchemeModule_pullback (pr₁ k) (ProjectiveSpace.twistOne_rankOne (Fin 4) k)

/-- Rank-one witness for `O_X(0, 1)`. -/
theorem lineH₂_rankOne (k : Type) [Field k] : IsRankOneSchemeModule (lineH₂ k) :=
  isRankOneSchemeModule_pullback (pr₂ k) (ProjectiveSpace.twistOne_rankOne (Fin 4) k)

/-- Rank-one witness for `O_X(1, 1)`. -/
theorem lineH₁₂_rankOne (k : Type) [Field k] : IsRankOneSchemeModule (lineH₁₂ k) :=
  isRankOneSchemeModule_tensor (lineH₁_rankOne k) (lineH₂_rankOne k)

/-! ## 2. Exact Integral Chern & Segre Invariants and External Twists -/

/-- First Chern integer `c₁(F) = deg_{ℙ³}(c₁(F) · H²)` of a rank-2 bundle `F` on `ℙ³_k`. -/
def p3ChernOne {k : Type} [Field k] (F : (P3 k).Modules) (hF : HasLocalFrames F 2) : ℤ :=
  let sP := p3Proj k
  let hH := (hasLocalFrames_one (ProjectiveSpace.twistOne (Fin 4) k)).mpr
    (ProjectiveSpace.twistOne_rankOne (Fin 4) k)
  let capH := chowChernFamily (ProjectiveSpace.twistOne (Fin 4) k) sP 1 hH 1
  chowDegree sP ((capH^[2] (chowChernFamily F sP 2 hF 1 (fieldFundamentalFamily sP))) 0)

/-- Second Chern integer `c₂(F) = deg_{ℙ³}(c₂(F) · H)` of a rank-2 bundle `F` on `ℙ³_k`. -/
def p3ChernTwo {k : Type} [Field k] (F : (P3 k).Modules) (hF : HasLocalFrames F 2) : ℤ :=
  let sP := p3Proj k
  let hH := (hasLocalFrames_one (ProjectiveSpace.twistOne (Fin 4) k)).mpr
    (ProjectiveSpace.twistOne_rankOne (Fin 4) k)
  let capH := chowChernFamily (ProjectiveSpace.twistOne (Fin 4) k) sP 1 hH 1
  chowDegree sP ((capH (chowChernFamily F sP 2 hF 2 (fieldFundamentalFamily sP))) 0)

/-- First bidegree Chern component `u` in `c₁(E) = u H₁ + v H₂`, computed intrinsically as
`deg_X(c₁(E) · H₁² · H₂³ ∩ [X])`. -/
def chernOneU {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) : ℤ :=
  let sX := p3xP3Proj k
  let capH₁ := chowChernFamily (lineH₁ k) sX 1 ((hasLocalFrames_one _).mpr (lineH₁_rankOne k)) 1
  let capH₂ := chowChernFamily (lineH₂ k) sX 1 ((hasLocalFrames_one _).mpr (lineH₂_rankOne k)) 1
  chowDegree sX ((capH₁^[2] (capH₂^[3] (chowChernFamily E sX 2 hE 1 (fieldFundamentalFamily sX)))) 0)

/-- Second bidegree Chern component `v` in `c₁(E) = u H₁ + v H₂`, computed intrinsically as
`deg_X(c₁(E) · H₁³ · H₂² ∩ [X])`. -/
def chernOneV {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) : ℤ :=
  let sX := p3xP3Proj k
  let capH₁ := chowChernFamily (lineH₁ k) sX 1 ((hasLocalFrames_one _).mpr (lineH₁_rankOne k)) 1
  let capH₂ := chowChernFamily (lineH₂ k) sX 1 ((hasLocalFrames_one _).mpr (lineH₂_rankOne k)) 1
  chowDegree sX ((capH₁^[3] (capH₂^[2] (chowChernFamily E sX 2 hE 1 (fieldFundamentalFamily sX)))) 0)

/-- Bidegree `(2, 0)` second Chern component `γ` in `c₂(E) = γ H₁² + β H₁ H₂ + α H₂²`, computed as
`deg_X(c₂(E) · H₁ · H₂³ ∩ [X])`. -/
def chernTwoGamma {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) : ℤ :=
  let sX := p3xP3Proj k
  let capH₁ := chowChernFamily (lineH₁ k) sX 1 ((hasLocalFrames_one _).mpr (lineH₁_rankOne k)) 1
  let capH₂ := chowChernFamily (lineH₂ k) sX 1 ((hasLocalFrames_one _).mpr (lineH₂_rankOne k)) 1
  chowDegree sX ((capH₁ (capH₂^[3] (chowChernFamily E sX 2 hE 2 (fieldFundamentalFamily sX)))) 0)

/-- Bidegree `(1, 1)` second Chern component `β` in `c₂(E) = γ H₁² + β H₁ H₂ + α H₂²`, computed as
`deg_X(c₂(E) · H₁² · H₂² ∩ [X])`. -/
def chernTwoBeta {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) : ℤ :=
  let sX := p3xP3Proj k
  let capH₁ := chowChernFamily (lineH₁ k) sX 1 ((hasLocalFrames_one _).mpr (lineH₁_rankOne k)) 1
  let capH₂ := chowChernFamily (lineH₂ k) sX 1 ((hasLocalFrames_one _).mpr (lineH₂_rankOne k)) 1
  chowDegree sX ((capH₁^[2] (capH₂^[2] (chowChernFamily E sX 2 hE 2 (fieldFundamentalFamily sX)))) 0)

/-- Bidegree `(0, 2)` second Chern component `α` in `c₂(E) = γ H₁² + β H₁ H₂ + α H₂²`, computed as
`deg_X(c₂(E) · H₁³ · H₂ ∩ [X])`. -/
def chernTwoAlpha {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) : ℤ :=
  let sX := p3xP3Proj k
  let capH₁ := chowChernFamily (lineH₁ k) sX 1 ((hasLocalFrames_one _).mpr (lineH₁_rankOne k)) 1
  let capH₂ := chowChernFamily (lineH₂ k) sX 1 ((hasLocalFrames_one _).mpr (lineH₂_rankOne k)) 1
  chowDegree sX ((capH₁^[3] (capH₂ (chowChernFamily E sX 2 hE 2 (fieldFundamentalFamily sX)))) 0)

/-- Top Segre integer `s_6(E) = deg_X(s_6(E) ∩ [X]) = deg_X((c₁⁶ - 5 c₁⁴ c₂ + 6 c₁² c₂² - c₂³) ∩ [X])`
(`= ∫_B A^6` on `B = Bl_W(X)`) computed directly from `EtaleMotives.totalSegre`. -/
def segreSixDegree {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) : ℤ :=
  let sX := p3xP3Proj k
  chowDegree sX ((PowerSeries.coeff 6 (totalSegre sX E 2 hE) (fieldFundamentalFamily sX)) 0)

/-- Global generation of a scheme module `M` on `Z : Scheme.{0}` by finitely many global sections:
existence of a sheaf epimorphism `O_Z^{⊕ n} ↠ M`. -/
def IsGloballyGeneratedModule {Z : Scheme.{0}} (M : Z.Modules) : Prop :=
  ∃ (n : ℕ) (q : SheafOfModules.free (R := Z.ringCatSheaf) (Fin n) ⟶ M), Epi q

/-- External twist `pr₁^* F ⊗ pr₂^* O_{ℙ³_k}(n + 1)` (`m = n + 1 ≥ 1`) along the first factor. -/
def externalTwistFirst {k : Type} [Field k] (F : (P3 k).Modules) (n : ℕ) : (P3xP3 k).Modules :=
  sheafTensor (P3xP3 k).sheaf ((Scheme.Modules.pullback (pr₁ k)).obj F)
    ((Scheme.Modules.pullback (pr₂ k)).obj (p3PosTwist k n))

/-- External twist `pr₂^* F ⊗ pr₁^* O_{ℙ³_k}(n + 1)` (`m = n + 1 ≥ 1`) along the second factor. -/
def externalTwistSecond {k : Type} [Field k] (F : (P3 k).Modules) (n : ℕ) : (P3xP3 k).Modules :=
  sheafTensor (P3xP3 k).sheaf ((Scheme.Modules.pullback (pr₂ k)).obj F)
    ((Scheme.Modules.pullback (pr₁ k)).obj (p3PosTwist k n))

/-! ## 3. Zero-Locus Fourfold `W = Z(s)`, Blow-Up `B = Bl_W(X) ↪ ℙ_quot(E)`, and Semiampleness -/

/-- The scheme-theoretic zero locus `W = Z(s) ⊂ ℙ³_k ×_k ℙ³_k` of `s ∈ Γ(E, ⊤)`. -/
def zeroSubscheme {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2)
    (s : Γ(E, ⊤)) : Scheme.{0} :=
  (VectorSection.zeroIdeal hE s).subscheme

/-- Canonical closed immersion `ι_W : W ↪ ℙ³_k ×_k ℙ³_k`. -/
def zeroImmersion {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2)
    (s : Γ(E, ⊤)) : zeroSubscheme E hE s ⟶ P3xP3 k :=
  (VectorSection.zeroIdeal hE s).subschemeι

/-- Structure morphism `s_W : W ⟶ Spec k`. -/
def zeroStructure {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2)
    (s : Γ(E, ⊤)) : zeroSubscheme E hE s ⟶ Spec (.of k) :=
  zeroImmersion E hE s ≫ p3xP3Proj k

instance zeroImmersion_isClosedImmersion {k : Type} [Field k] (E : (P3xP3 k).Modules)
    (hE : HasLocalFrames E 2) (s : Γ(E, ⊤)) : IsClosedImmersion (zeroImmersion E hE s) := by
  unfold zeroImmersion zeroSubscheme
  infer_instance

instance zeroStructure_isProper {k : Type} [Field k] (E : (P3xP3 k).Modules)
    (hE : HasLocalFrames E 2) (s : Γ(E, ⊤)) : IsProper (zeroStructure E hE s) := by
  unfold zeroStructure
  infer_instance

instance zeroSubscheme_isNoetherian {k : Type} [Field k] (E : (P3xP3 k).Modules)
    (hE : HasLocalFrames E 2) (s : Γ(E, ⊤)) :
    AlgebraicGeometry.IsNoetherian (zeroSubscheme E hE s) :=
  noetherianOverField (zeroStructure E hE s)

instance zeroSubscheme_isSeparated {k : Type} [Field k] (E : (P3xP3 k).Modules)
    (hE : HasLocalFrames E 2) (s : Γ(E, ⊤)) : (zeroSubscheme E hE s).IsSeparated :=
  ⟨by rw [← terminal.comp_from (zeroStructure E hE s)]; infer_instance⟩

/-- Restricted ample polarizing line bundle `O_W(1, 1) = ι_W^* O_X(1, 1)` on `W = Z(s)`. -/
def polarizingLineW {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2)
    (s : Γ(E, ⊤)) : (zeroSubscheme E hE s).Modules :=
  (Scheme.Modules.pullback (zeroImmersion E hE s)).obj (lineH₁₂ k)

/-- Rank-one witness for `O_W(1, 1)`. -/
theorem polarizingLineW_rankOne {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2)
    (s : Γ(E, ⊤)) : IsRankOneSchemeModule (polarizingLineW E hE s) :=
  isRankOneSchemeModule_pullback (zeroImmersion E hE s) (lineH₁₂_rankOne k)

/-- Polarizing self-intersection degree `deg_W(c₁(O_W(1, 1))⁴ ∩ [W])` on `W`. -/
def polarizingDegreeW {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2)
    (s : Γ(E, ⊤)) : ℤ :=
  let sW := zeroStructure E hE s
  let hL := (hasLocalFrames_one _).mpr (polarizingLineW_rankOne E hE s)
  let capL := chowChernFamily (polarizingLineW E hE s) sW 1 hL 1
  chowDegree sW ((capL^[4] (fieldFundamentalFamily sW)) 0)

instance projectivization_isProper {k : Type} [Field k] (E : (P3xP3 k).Modules)
    (hE : HasLocalFrames E 2) : IsProper (Relative.projection E 2 hE) :=
  ((isPolarizedBundle E 1 hE (p3xP3Proj k)).proper_flat _ _ _ _ _).1

instance projectivization_isNoetherian {k : Type} [Field k] (E : (P3xP3 k).Modules)
    (hE : HasLocalFrames E 2) : AlgebraicGeometry.IsNoetherian (projectivization E 2 hE) :=
  noetherianOverField (Relative.projection E 2 hE ≫ p3xP3Proj k)

/-- The tautological linear section on `ℙ_quot(E)` induced by `s ∈ Γ(E, ⊤)` via
`π_E^* E ↠ O_{ℙ_quot(E)}(1)`, cutting out `B = Bl_W(X) ↪ ℙ_quot(E)` whenever `s` is regular of
codimension `2`. -/
def blowupTautologicalSection {k : Type} [Field k] (E : (P3xP3 k).Modules)
    (hE : HasLocalFrames E 2) (s : Γ(E, ⊤)) : Γ(twist E 2 hE 1, ⊤) :=
  (tautologicalQuotient E 2 hE).app ⊤
    (pullModuleSection (Relative.projection E 2 hE) E ⊤ s)

/-- The blow-up sixfold `B = Bl_W(ℙ³_k ×_k ℙ³_k)` realized inside `ℙ_quot(E)` as the zero scheme
of `blowupTautologicalSection E hE s`. -/
def blowupSubscheme {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2)
    (s : Γ(E, ⊤)) : Scheme.{0} :=
  (VectorSection.zeroIdeal ((hasLocalFrames_one _).mpr (twist_isLine E 2 hE 1))
    (blowupTautologicalSection E hE s)).subscheme

/-- Closed immersion `ι_B : B ↪ ℙ_quot(E)`. -/
def blowupImmersion {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2)
    (s : Γ(E, ⊤)) : blowupSubscheme E hE s ⟶ projectivization E 2 hE :=
  (VectorSection.zeroIdeal ((hasLocalFrames_one _).mpr (twist_isLine E 2 hE 1))
    (blowupTautologicalSection E hE s)).subschemeι

instance blowupImmersion_isClosedImmersion {k : Type} [Field k] (E : (P3xP3 k).Modules)
    (hE : HasLocalFrames E 2) (s : Γ(E, ⊤)) : IsClosedImmersion (blowupImmersion E hE s) := by
  unfold blowupImmersion blowupSubscheme
  infer_instance

/-- Structure morphism `s_B : B ⟶ Spec k`. -/
def blowupStructure {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2)
    (s : Γ(E, ⊤)) : blowupSubscheme E hE s ⟶ Spec (.of k) :=
  blowupImmersion E hE s ≫ Relative.projection E 2 hE ≫ p3xP3Proj k

instance blowupStructure_isProper {k : Type} [Field k] (E : (P3xP3 k).Modules)
    (hE : HasLocalFrames E 2) (s : Γ(E, ⊤)) : IsProper (blowupStructure E hE s) := by
  unfold blowupStructure
  infer_instance

instance blowupSubscheme_isNoetherian {k : Type} [Field k] (E : (P3xP3 k).Modules)
    (hE : HasLocalFrames E 2) (s : Γ(E, ⊤)) :
    AlgebraicGeometry.IsNoetherian (blowupSubscheme E hE s) :=
  noetherianOverField (blowupStructure E hE s)

/-- The excess line bundle `O_B(A) = O_{ℙ_quot(E)}(1)|_B ≅ O_B(p^* L - F)` on `B = Bl_W(X)`. -/
def blowupExcessLine {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2)
    (s : Γ(E, ⊤)) : (blowupSubscheme E hE s).Modules :=
  (Scheme.Modules.pullback (blowupImmersion E hE s)).obj (twist E 2 hE 1)

/-- Rank-one witness for `O_B(A)`. -/
theorem blowupExcessLine_rankOne {k : Type} [Field k] (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2)
    (s : Γ(E, ⊤)) : IsRankOneSchemeModule (blowupExcessLine E hE s) :=
  isRankOneSchemeModule_pullback (blowupImmersion E hE s) (twist_isLine E 2 hE 1)

/-- Scheme-theoretic base locus `Bs|L| = ⋂_{t ∈ Γ(L, ⊤)} Supp(Z(t))` of a rank-one module `L` on a
Noetherian scheme `Z`. -/
def lineBaseLocus {Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Z]
    (L : Z.Modules) (hL : IsRankOneSchemeModule L) : Set Z :=
  ⋂ t : Γ(L, ⊤), (VectorSection.zeroIdeal ((hasLocalFrames_one L).mpr hL) t).support

/-- A line bundle `L` is semiample if some positive tensor power `L^{⊗ (m + 1)}` is basepoint-free
(`lineBaseLocus (L^{⊗ (m + 1)}) = ∅`). -/
def IsSemiampleLineBundle {Z : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Z]
    (L : Z.Modules) (hL : IsRankOneSchemeModule L) : Prop :=
  ∃ m : ℕ, lineBaseLocus (tensorPowPos L m) (tensorPowPos_rankOne L hL m) = ∅

/-! ## 4. Genuine Pro-Étale `ℚ_ℓ`-Cup Product, Chern Character, and Lefschetz `B_3(W)` -/

/-- Genuine cup product on `CoeffCohomology R Z` defined via the ringed-site `Ext` comparison
`adicRingCohomologyEquiv` and Yoneda composition `Ext.comp`. -/
def adicCupAdd (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (Z : Scheme.{0}) (p q : ℕ) :
    CoeffCohomology R Z p →+ CoeffCohomology R Z q →+ CoeffCohomology R Z (p + q) where
  toFun x :=
    { toFun := fun y ↦
        adicRingCohomologyEquiv R Z (p + q)
          (((adicRingCohomologyEquiv R Z p).symm x).comp
            ((adicRingCohomologyEquiv R Z q).symm y) rfl)
      map_zero' := by simp only [map_zero, Ext.comp_zero]
      map_add' := fun y₁ y₂ ↦ by simp only [map_add, Ext.comp_add] }
  map_zero' := by
    ext y
    simp only [map_zero, Ext.zero_comp]
    rfl
  map_add' x₁ x₂ := by
    ext y
    simp only [map_add, Ext.add_comp]
    rfl

/-- Iterated cup powers `c^n ∈ CoeffCohomology R Z (2 * n)` of a degree-2 cohomology class `c`. -/
def adicCupPow (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (Z : Scheme.{0}) (c : CoeffCohomology R Z 2) : (n : ℕ) → CoeffCohomology R Z (2 * n)
  | 0 => adicRingCohomologyEquiv R Z 0 (Ext.mk₀ (𝟙 (adicRingUnit R Z)))
  | n + 1 => adicCupAdd R Z (2 * n) 2 (adicCupPow R Z c n) c

/-- Invertibility of `(l : Γ(Z, ⊤))` on any `k`-scheme `sZ : Z ⟶ Spec k` when `l ≠ 0` in `k`. -/
theorem schemeNatIsUnit {k : Type} [Field k] {Z : Scheme.{0}} (sZ : Z ⟶ Spec (.of k))
    (l : ℕ) [NeZero (l : k)] : IsUnit (l : Γ(Z, ⊤)) := by
  let φ : k →+* Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ sZ.appTop).hom
  have hl : IsUnit (l : k) := NeZero.ne (l : k) |>.isUnit
  simpa only [map_natCast] using hl.map φ

/-- Genuine pro-étale first Chern class `c₁^ét(L) ∈ H^2(Z, ℚ_ℓ)` of a rank-one module `L` on a
`k`-scheme `sZ : Z ⟶ Spec k`, obtained from `rationalLineBundleChern` via `rationalGeometricTateIso`
for a compatible primitive `ℓ^n`-th root-of-unity system `ζ` in `k`. -/
def etaleFirstChern {k : Type} [Field k] [IsAlgClosed k] {Z : Scheme.{0}}
    (sZ : Z ⟶ Spec (.of k)) (L : Z.Modules) (hL : IsRankOneSchemeModule L)
    (l : ℕ) [Fact l.Prime] [NeZero (l : k)]
    (ζ : ∀ n : ℕ, rootsOfUnity (l ^ n) k)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n : kˣ) (l ^ n))
    (hc : ∀ m n : ℕ, ∀ h : m ≤ n,
      rootsPowerOfEq (l ^ n) (l ^ m) (l ^ (n - m)) (tatePrimePowerSplit l m n h) (ζ n) = ζ m) :
    RationalEllAdicCohomology Z l 2 :=
  Sheaf.H.map (rationalGeometricTateIso sZ l ζ hζ hc).inv 2
    (rationalLineBundleChern L hL l (Nat.Prime.pos Fact.out) (schemeNatIsUnit sZ l))

/-- Polarizing hyperplane class `c₁^ét(O_W(1, 1)) ∈ H^2(W, ℚ_ℓ)` on `W = Z(s)`. -/
def etalePolarizingClassW {k : Type} [Field k] [IsAlgClosed k]
    (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) (s : Γ(E, ⊤))
    (l : ℕ) [Fact l.Prime] [NeZero (l : k)]
    (ζ : ∀ n : ℕ, rootsOfUnity (l ^ n) k)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n : kˣ) (l ^ n))
    (hc : ∀ m n : ℕ, ∀ h : m ≤ n,
      rootsPowerOfEq (l ^ n) (l ^ m) (l ^ (n - m)) (tatePrimePowerSplit l m n h) (ζ n) = ζ m) :
    RationalEllAdicCohomology (zeroSubscheme E hE s) l 2 :=
  etaleFirstChern (zeroStructure E hE s) (polarizingLineW E hE s)
    (polarizingLineW_rankOne E hE s) l ζ hζ hc

/-- The degree-3 Hard Lefschetz operator `L_{W, 3} = c₁^ét(O_W(1, 1)) ∪ - : H^3(W, ℚ_ℓ) →+ H^5(W, ℚ_ℓ)`. -/
def lefschetzB3Map {k : Type} [Field k] [IsAlgClosed k]
    (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) (s : Γ(E, ⊤))
    (l : ℕ) [Fact l.Prime] [NeZero (l : k)]
    (ζ : ∀ n : ℕ, rootsOfUnity (l ^ n) k)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n : kˣ) (l ^ n))
    (hc : ∀ m n : ℕ, ∀ h : m ≤ n,
      rootsPowerOfEq (l ^ n) (l ^ m) (l ^ (n - m)) (tatePrimePowerSplit l m n h) (ζ n) = ζ m) :
    RationalEllAdicCohomology (zeroSubscheme E hE s) l 3 →+
      RationalEllAdicCohomology (zeroSubscheme E hE s) l 5 :=
  let c := etalePolarizingClassW E hE s l ζ hζ hc
  (coeffCohomTransport ℚ_[l] (zeroSubscheme E hE s) (by decide : 2 + 3 = 5)).toAddMonoidHom.comp
    (adicCupAdd ℚ_[l] (zeroSubscheme E hE s) 2 3 c)

/-- Uniquely characterized Grothendieck projective-bundle étale Chern classes
`(c₁, c₂, c₃) ∈ H^2(Z, ℚ_ℓ) × H^4(Z, ℚ_ℓ) × H^6(Z, ℚ_ℓ)` of a finite locally free sheaf `V` of
rank `r` on a separated `k`-scheme `sZ : Z ⟶ Spec k`, matching the exact signed relation of
`ChowChernMonicRelation.lean` (`∑_{j < r} (-1)^j ξ^{r-1-j} ∪ π^* c_{j+1} = ξ^r`) together with
projective-bundle basis linear independence. -/
def HasUniqueEtaleProjectiveBundleChern {k : Type} [Field k] [IsAlgClosed k]
    {Z : Scheme.{0}} [Z.IsSeparated] (sZ : Z ⟶ Spec (.of k))
    (V : Z.Modules) (r : ℕ) (hV : HasLocalFrames V r)
    (l : ℕ) [Fact l.Prime] [NeZero (l : k)]
    (ζ : ∀ n : ℕ, rootsOfUnity (l ^ n) k)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n : kˣ) (l ^ n))
    (hc : ∀ m n : ℕ, ∀ h : m ≤ n,
      rootsPowerOfEq (l ^ n) (l ^ m) (l ^ (n - m)) (tatePrimePowerSplit l m n h) (ζ n) = ζ m)
    (c1 : RationalEllAdicCohomology Z l 2)
    (c2 : RationalEllAdicCohomology Z l 4)
    (c3 : RationalEllAdicCohomology Z l 6) : Prop :=
  match r, hV with
  | 0, _ => c1 = 0 ∧ c2 = 0 ∧ c3 = 0
  | n + 1, hV' =>
      let PV := projectivization V (n + 1) hV'
      let πV := Relative.projection V (n + 1) hV'
      let ξ := etaleFirstChern (πV ≫ sZ) (twist V (n + 1) hV' 1)
        (twist_isLine V (n + 1) hV' 1) l ζ hζ hc
      let term (d : (j : Fin (n + 1)) → RationalEllAdicCohomology Z l (2 * (j.val + 1)))
          (j : Fin (n + 1)) : RationalEllAdicCohomology PV l (2 * (n + 1)) :=
        ((-1 : ℚ_[l]) ^ j.val) •
          coeffCohomTransport ℚ_[l] PV (by omega)
            (adicCupAdd ℚ_[l] PV (2 * (n - j.val)) (2 * (j.val + 1))
              (adicCupPow ℚ_[l] PV ξ (n - j.val))
              (cohomPullback ℚ_[l] πV (2 * (j.val + 1)) (d j)))
      ∃ c : (j : Fin (n + 1)) → RationalEllAdicCohomology Z l (2 * (j.val + 1)),
        (∑ j : Fin (n + 1), term c j) = adicCupPow ℚ_[l] PV ξ (n + 1) ∧
        (∀ d : (j : Fin (n + 1)) → RationalEllAdicCohomology Z l (2 * (j.val + 1)),
          (∑ j : Fin (n + 1), term d j) = 0 → ∀ j, d j = 0) ∧
        c1 = c ⟨0, Nat.zero_lt_succ n⟩ ∧
        (if h1 : 1 < n + 1 then c2 = c ⟨1, h1⟩ else c2 = 0) ∧
        (if h2 : 2 < n + 1 then c3 = c ⟨2, h2⟩ else c3 = 0)

/-- Degree-6 (`codimension-3`) étale Chern character component
`ch₃^ét(V) = (c₁³ - 3 c₁ ∪ c₂ + 3 c₃) / 6 ∈ H^6(Z, ℚ_ℓ)`, matching `chowCharacterAt ... 3`. -/
def etaleChernCharThree (Z : Scheme.{0}) (l : ℕ) [Fact l.Prime]
    (c1 : RationalEllAdicCohomology Z l 2)
    (c2 : RationalEllAdicCohomology Z l 4)
    (c3 : RationalEllAdicCohomology Z l 6) :
    RationalEllAdicCohomology Z l 6 :=
  let c1_cubed : RationalEllAdicCohomology Z l 6 :=
    coeffCohomTransport ℚ_[l] Z (by decide : 2 * 3 = 6) (adicCupPow ℚ_[l] Z c1 3)
  let c1_c2 : RationalEllAdicCohomology Z l 6 :=
    coeffCohomTransport ℚ_[l] Z (by decide : 2 + 4 = 6) (adicCupAdd ℚ_[l] Z 2 4 c1 c2)
  (6 : ℚ_[l])⁻¹ • (c1_cubed - (3 : ℚ_[l]) • c1_c2 + (3 : ℚ_[l]) • c3)

/-- **Unconditional Grothendieck Lefschetz Standard Conjecture `B_3(W)` on `W = Z(s)`**:
There exists an `ℓ`-independent rational algebraic correspondence
`Γ ∈ CH^3(W ×_k W)_ℚ` (`RationalSquareCodimGroup sW 4 3`), presented in `K^0(W ×_k W)_ℚ` as
`Γ = ∑_a q_a ch₃^CH(V_a)([W ×_k W]_ℚ)`, such that for **every** prime `ℓ ≠ char k` and compatible
primitive `ℓ^n`-th root-of-unity system `ζ` in `k`, the unique Grothendieck projective-bundle
étale Chern character `γ_ℓ = ∑_a q_a ch₃^ét(V_a) ∈ H^6(W ×_k W, ℚ_ℓ)` and the uniquely normalized
1-dimensional top degree traces `tr_W : H^8(W, ℚ_ℓ) →ₗ[ℚ_ℓ] ℚ_ℓ` and
`tr_{W×W} : H^{16}(W ×_k W, ℚ_ℓ) →ₗ[ℚ_ℓ] ℚ_ℓ` induce a two-sided `ℚ_ℓ`-linear inverse
`Φ_3 : H^5(W, ℚ_ℓ) →ₗ[ℚ_ℓ] H^3(W, ℚ_ℓ)` to `L_{W, 3} = c₁^ét(O_W(1, 1)) ∪ -`. -/
def SatisfiesEtaleLefschetzB3 {k : Type} [Field k] [IsAlgClosed k]
    (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) (s : Γ(E, ⊤)) : Prop :=
  let W := zeroSubscheme E hE s
  let sW := zeroStructure E hE s
  let WW := pullback sW sW
  let sWW := prodStructureMorphism sW sW
  letI : WW.IsSeparated := ⟨by rw [← terminal.comp_from sWW]; infer_instance⟩
  let p₁ : WW ⟶ W := pullback.fst sW sW
  let p₂ : WW ⟶ W := pullback.snd sW sW
  let fundWW : TensorProduct ℤ ℚ (fieldChow sWW 8) :=
    (1 : ℚ) ⊗ₜ[ℤ] (fieldFundamentalFamily sWW 8)
  0 < polarizingDegreeW E hE s ∧
  ∃ (Γ : RationalSquareCodimGroup sW 4 3)
    (bundles : List (ℚ × (V : WW.Modules) × (r : ℕ) × PLift (HasLocalFrames V r))),
    Γ = (bundles.map fun item ↦
      item.1 • chowCharacterAt sWW item.2.1 item.2.2.1 item.2.2.2.down 3 8 fundWW).sum ∧
    ∀ (l : ℕ) [Fact l.Prime] [NeZero (l : k)]
      (ζ : ∀ n : ℕ, rootsOfUnity (l ^ n) k)
      (hζ : ∀ n, IsPrimitiveRoot (ζ n : kˣ) (l ^ n))
      (hc : ∀ m n : ℕ, ∀ h : m ≤ n,
        rootsPowerOfEq (l ^ n) (l ^ m) (l ^ (n - m)) (tatePrimePowerSplit l m n h) (ζ n) = ζ m),
      let cW := etalePolarizingClassW E hE s l ζ hζ hc
      let topW : RationalEllAdicCohomology W l 8 :=
        coeffCohomTransport ℚ_[l] W (by decide : 2 * 4 = 8) (adicCupPow ℚ_[l] W cW 4)
      let topWW : RationalEllAdicCohomology WW l 16 :=
        coeffCohomTransport ℚ_[l] WW (by decide : 8 + 8 = 16)
          (adicCupAdd ℚ_[l] WW 8 8 (cohomPullback ℚ_[l] p₁ 8 topW)
            (cohomPullback ℚ_[l] p₂ 8 topW))
      ∃ (chernTriples : Fin bundles.length →
          RationalEllAdicCohomology WW l 2 ×
          RationalEllAdicCohomology WW l 4 ×
          RationalEllAdicCohomology WW l 6)
        (trW : RationalEllAdicCohomology W l 8 →ₗ[ℚ_[l]] ℚ_[l])
        (trWW : RationalEllAdicCohomology WW l 16 →ₗ[ℚ_[l]] ℚ_[l])
        (Φ₃ : RationalEllAdicCohomology W l 5 →ₗ[ℚ_[l]] RationalEllAdicCohomology W l 3),
        (∀ idx : Fin bundles.length,
          let item := bundles.get idx
          HasUniqueEtaleProjectiveBundleChern sWW item.2.1 item.2.2.1 item.2.2.2.down l ζ hζ hc
            (chernTriples idx).1 (chernTriples idx).2.1 (chernTriples idx).2.2) ∧
        (∀ z : RationalEllAdicCohomology W l 8, ∃ a : ℚ_[l], z = a • topW) ∧
        trW topW = (polarizingDegreeW E hE s : ℚ_[l]) ∧
        (∀ z : RationalEllAdicCohomology WW l 16, ∃ a : ℚ_[l], z = a • topWW) ∧
        trWW topWW = ((polarizingDegreeW E hE s : ℚ_[l]) ^ 2) ∧
        (∀ u : RationalEllAdicCohomology W l 3,
          (∀ β : RationalEllAdicCohomology W l 5,
            trW (coeffCohomTransport ℚ_[l] W (by decide : 3 + 5 = 8)
              (adicCupAdd ℚ_[l] W 3 5 u β)) = 0) → u = 0) ∧
        (let γ_l : RationalEllAdicCohomology WW l 6 :=
          ∑ idx : Fin bundles.length,
            ((bundles.get idx).1 : ℚ_[l]) •
              etaleChernCharThree WW l
                (chernTriples idx).1 (chernTriples idx).2.1 (chernTriples idx).2.2
        ∀ (y β : RationalEllAdicCohomology W l 5),
          trW (coeffCohomTransport ℚ_[l] W (by decide : 3 + 5 = 8)
            (adicCupAdd ℚ_[l] W 3 5 (Φ₃ y) β)) =
          trWW (coeffCohomTransport ℚ_[l] WW (by decide : (5 + 6) + 5 = 16)
            (adicCupAdd ℚ_[l] WW (5 + 6) 5
              (adicCupAdd ℚ_[l] WW 5 6 (cohomPullback ℚ_[l] p₁ 5 y) γ_l)
              (cohomPullback ℚ_[l] p₂ 5 β)))) ∧
        (∀ x : RationalEllAdicCohomology W l 3,
          Φ₃ (lefschetzB3Map E hE s l ζ hζ hc x) = x) ∧
        (∀ y : RationalEllAdicCohomology W l 5,
          lefschetzB3Map E hE s l ζ hζ hc (Φ₃ y) = y)

/-! ## 5. Main Non-Proxy Claims -/

/-- **Arbitrary-Characteristic Automatic Integrality and Hartshorne–Serre Segre Positivity for
`2β ≤ u v`**:
Over any algebraically closed field `k` of arbitrary characteristic `p ≥ 0`, every rank-2 locally
free sheaf `E` on `ℙ³_k ×_k ℙ³_k` with `0 < u, 0 < v` admitting a nonempty smooth 4-dimensional
zero locus `W = Z(s)` automatically has `W` integral (`IsIntegral W`, since full `ℙ³_k` fibers are
obstructed in integral Chow by `c₃(E|_F) = v³ ≠ 0` and disjoint 4-dimensional components would have
zero class product in `CH^4(ℙ³_k ×_k ℙ³_k)`), and whenever `2β ≤ u v` holds, `0 ≤ s_6(E)`. When
`α = 0` or `γ = 0`, `E` splits globally as `O_X(l, v) ⊕ O_X(u - l, 0)` (or symmetric) with
`0 < s_6(E)`; when `α > 0` and `γ > 0`, `W` dominates both `ℙ³_k` factors and `2 α γ ≤ β²` holds
non-circularly across all `p ≥ 0` from ordinary Khovanskii–Teissier `α γ ≤ β²` + surface mixed
Hodge index (`N^1(W)_ℝ = ℝ h₁ ⊕ ℝ h₂`), arbitrary-characteristic multiprojective Barth + pure-cubic
determinant `-α γ < 0` (`D¹(W)` and `D³(W)`), and primitive 2-cycle self-intersection. -/
def Claim.segreSix_nonneg_of_two_beta_le_uv : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) (s : Γ(E, ⊤))
    [Nonempty (zeroSubscheme E hE s)]
    [SmoothOfRelativeDimension 4 (zeroStructure E hE s)],
    0 < chernOneU E hE →
    0 < chernOneV E hE →
    2 * chernTwoBeta E hE ≤ chernOneU E hE * chernOneV E hE →
    IsIntegral (zeroSubscheme E hE s) ∧ 0 ≤ segreSixDegree E hE

/-- **Equality Classification `s_6(E) = 0` Inside `2β ≤ u v` (Arbitrary Characteristic `p ≥ 0`)**:
Over any algebraically closed field `k` of arbitrary characteristic `p ≥ 0`, for every rank-2
locally free sheaf `E` on `ℙ³_k ×_k ℙ³_k` with `0 < u, 0 < v`, `2β ≤ u v`, and a nonempty smooth
4-dimensional zero locus `W = Z(s)`, `s_6(E) = 0` holds if and only if (up to swapping the two
`ℙ³_k` factors) `(4α, 2β, 2γ) = (v², u v, u²)` and `E` is isomorphic to an external twist
`pr₁^* F ⊗ O_X(0, m)` (`m = n + 1 ≥ 1`) of a globally generated rank-2 locally free sheaf `F` on
`ℙ³_k` satisfying `2 c₂(F) = c₁(F)²` (e.g. `O_X(1, 0) ⊗ pr₂^*(F_nc(1))` with
`(u, v, α, β, γ) = (2, 2, 2, 2, 1)`, global generation of `F`, `E`, and `O_B(A)` holding in all
characteristics via Samuel-multiplicity blow-up on `ℙ_quot(F)`). -/
def Claim.segreSix_zero_externalTwist_iff : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) (s : Γ(E, ⊤))
    [Nonempty (zeroSubscheme E hE s)]
    [SmoothOfRelativeDimension 4 (zeroStructure E hE s)],
    0 < chernOneU E hE →
    0 < chernOneV E hE →
    2 * chernTwoBeta E hE ≤ chernOneU E hE * chernOneV E hE →
    (segreSixDegree E hE = 0 ↔
      ((4 * chernTwoAlpha E hE = (chernOneV E hE) ^ 2 ∧
        2 * chernTwoBeta E hE = chernOneU E hE * chernOneV E hE ∧
        2 * chernTwoGamma E hE = (chernOneU E hE) ^ 2 ∧
        ∃ (F : (P3 k).Modules) (hF : HasLocalFrames F 2) (n : ℕ),
          IsGloballyGeneratedModule F ∧
          2 * p3ChernTwo F hF = (p3ChernOne F hF) ^ 2 ∧
          Nonempty (E ≅ externalTwistFirst F n)) ∨
       (2 * chernTwoAlpha E hE = (chernOneV E hE) ^ 2 ∧
        2 * chernTwoBeta E hE = chernOneU E hE * chernOneV E hE ∧
        4 * chernTwoGamma E hE = (chernOneU E hE) ^ 2 ∧
        ∃ (F : (P3 k).Modules) (hF : HasLocalFrames F 2) (n : ℕ),
          IsGloballyGeneratedModule F ∧
          2 * p3ChernTwo F hF = (p3ChernOne F hF) ^ 2 ∧
          Nonempty (E ≅ externalTwistSecond F n))))

/-- **Unrestricted Low-Degree Segre Positivity Across `min(u, v) ≤ 4` (Characteristic Zero)**:
Over any algebraically closed field `k` of characteristic zero (`[CharZero k]`), for every rank-2
locally free sheaf `E` on `ℙ³_k ×_k ℙ³_k` with `0 < u, 0 < v` and `min(u, v) ≤ 4` admitting a
nonempty smooth 4-dimensional zero locus `W = Z(s)` (with no `2β ≤ u v`, semiampleness, or Stein
connectedness `d = 1` restriction), `0 ≤ s_6(E)` holds unconditionally, and `0 < s_6(E)` holds
strictly whenever `u v < 2β` (via Stein ramification `deg R_Γ = 2(d - 1)β / v`, Noether–Kollár
elliptic relative-duality `(e - 3)(β - 2u) = 0`, Mumford local `π₁` finiteness of `Sing(Y)`,
isolated-surface-fiber Cartier bound `d < e`, and strict positivity of `S_{e, d}(t)`). -/
def Claim.segreSix_nonneg_of_minChernOne_le_four_charZero : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) (s : Γ(E, ⊤))
    [Nonempty (zeroSubscheme E hE s)]
    [SmoothOfRelativeDimension 4 (zeroStructure E hE s)],
    0 < chernOneU E hE →
    0 < chernOneV E hE →
    min (chernOneU E hE) (chernOneV E hE) ≤ 4 →
    0 ≤ segreSixDegree E hE ∧
      (chernOneU E hE * chernOneV E hE < 2 * chernTwoBeta E hE → 0 < segreSixDegree E hE)

/-- **Semiample Positive-Segre Odd-Cohomology Vanishing (`s_6(E) > 0 ⟹ H^3(W) = H^5(W) = 0`)**:
Over any algebraically closed field `k` of arbitrary characteristic `p ≥ 0`, for every rank-2
locally free sheaf `E` on `ℙ³_k ×_k ℙ³_k` with `0 < u, 0 < v` and section `s ∈ Γ(E, ⊤)` cutting out
a nonempty smooth 4-dimensional zero locus `W = Z(s)`, if `O_B(A)` on `B = Bl_W(ℙ³_k ×_k ℙ³_k)` is
semiample and `0 < s_6(E)`, then `H^3(W, ℚ_ℓ) = H^5(W, ℚ_ℓ) = 0` for every prime `ℓ ≠ char k`
(via global splitting when `α = 0` or `γ = 0`, and via semismall contraction `dim(B ×_Y B) = 6`
plus Fulton excess annihilation `c₁^ét(O_B(A)) ∪ H^5(B, ℚ_ℓ) = 0` when `α, γ > 0`). Thus all
nontrivial odd-cohomology semiample instances reside on the `s_6(E) = 0` boundary. -/
def Claim.oddCohomology_vanishes_of_semiample_posSegre : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) (s : Γ(E, ⊤))
    [Nonempty (zeroSubscheme E hE s)]
    [SmoothOfRelativeDimension 4 (zeroStructure E hE s)],
    0 < chernOneU E hE →
    0 < chernOneV E hE →
    IsSemiampleLineBundle (blowupExcessLine E hE s) (blowupExcessLine_rankOne E hE s) →
    0 < segreSixDegree E hE →
    ∀ (l : ℕ) [Fact l.Prime] [NeZero (l : k)],
      (∀ x : RationalEllAdicCohomology (zeroSubscheme E hE s) l 3, x = 0) ∧
      (∀ y : RationalEllAdicCohomology (zeroSubscheme E hE s) l 5, y = 0)

/-- **Unconditional Grothendieck Lefschetz Standard Conjecture `B_3(W)` Across Semiample,
Boundary `s_6(E) = 0`, Outer-Split, and Semiampleness-Free Low-Degree `min(u, v) ≤ 3` Regimes**:
Over any algebraically closed field `k`, for every rank-2 locally free sheaf `E` on `ℙ³_k ×_k ℙ³_k`
with `0 < u, 0 < v` and section `s ∈ Γ(E, ⊤)` cutting out a nonempty smooth 4-dimensional zero
locus `W = Z(s)`, Grothendieck's Lefschetz Standard Conjecture `B_3(W)` holds unconditionally
across all primes `ℓ ≠ char k` via a single `ℓ`-independent rational correspondence
`Γ ∈ CH^3(W ×_k W)_ℚ` whenever any of the following holds:
- `O_B(A)` on `B = Bl_W(ℙ³_k ×_k ℙ³_k)` is semiample (`char k ≥ 0`),
- `2β ≤ u v` and `s_6(E) = 0` (`char k ≥ 0`, including general-type coniveau-`0` `W^{(d, e)}`),
- `α = 0` or `γ = 0` (`char k ≥ 0`, global splitting `E ≅ O_X(l, v) ⊕ O_X(u - l, 0)`), or
- `CharZero k` and `min(u, v) ≤ 3` (without any semiampleness or `2β ≤ u v` hypothesis, via
  isolated surface fibers and algebraic same-component fiber inversion on `IH^3(ℙ³_k, ℒ_i^0)`). -/
def Claim.lefschetzB3_unconditional_regimes : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (E : (P3xP3 k).Modules) (hE : HasLocalFrames E 2) (s : Γ(E, ⊤))
    [Nonempty (zeroSubscheme E hE s)]
    [SmoothOfRelativeDimension 4 (zeroStructure E hE s)],
    0 < chernOneU E hE →
    0 < chernOneV E hE →
    (IsSemiampleLineBundle (blowupExcessLine E hE s) (blowupExcessLine_rankOne E hE s) ∨
      (2 * chernTwoBeta E hE ≤ chernOneU E hE * chernOneV E hE ∧ segreSixDegree E hE = 0) ∨
      chernTwoAlpha E hE = 0 ∨
      chernTwoGamma E hE = 0 ∨
      (CharZero k ∧ min (chernOneU E hE) (chernOneV E hE) ≤ 3)) →
    SatisfiesEtaleLefschetzB3 E hE s

end TruthMines.Results.BiprojectiveFourfoldSegreAndLefschetz
