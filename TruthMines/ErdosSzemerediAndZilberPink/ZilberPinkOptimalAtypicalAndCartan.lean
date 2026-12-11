import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.Ackermann
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Zilber–Pink Optimal-to-Atypical Collapse, Effective-Bound Equivalence, and Cartan Semisimplicity

This module formalizes and analyzes `ZilberPinkConjecture.lean` and `ZilberPinkHeights.lean`
from Levent Alpöge's 2026 41-statement release:

1. **Verbatim Primary Definitions (`ZilberPinkConjecture.lean` & `ZilberPinkHeights.lean`)**:
   - `PureShimura` (`LieLattice`, `adjointMatrix`, `killingMatrix`, `periodPoints`,
     `hermitianDomain`, `complexDimension`, `IsFrame`, `IsAut`, `Arithmetic`, `IsForm`,
     `Closed`, `Subvariety`, `chains`, `krullDimension`, `domain`, `Special`, `defect`,
     `Optimal`, `Atypical`, `AtypFinite`, `WellDefined`, `ZilberPink`),
   - `OptimalSubvarieties` (`Closed`, `Subvariety`, `chains`, `krullDimension`, `defect`,
     `Optimal`, `Atypical`, `OptFinite`, `AtypFinite`, `hull`, `ZilberPinkHolds`,
     `exponentialCharacter`, `spanOver`),
   - `MixedShimura` (`gradedPart`, `Datum`, `Pure`, `periodPoints`, `hermitianDomain`,
     `complexDimension`, `IsFrame`, `IsAut`, `Arithmetic`, `IsForm`, `forms`,
     `OrbitEquivalent`, `domain`, `Special`, `ZilberPink`),
   - `PureShimuraBounds`, `MixedShimuraBounds`, `MixedShimuraBounds.Models`,
   - `ZilberPinkConjectureStatement` and `ZilberPinkHeightsStatement`.

2. **Habegger–Pila Optimal-to-Atypical Theorem (`optFinite_implies_atypFinite`)**:
   - Proves in full generality over `OptimalSubvarieties` that under
     `(∀ S, SpecialSet S → Subvariety X 𝓕 S)`, `IsGreatest (chains X 𝓕 X) N`, and
     `(∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S)`:
     - `subvariety_ssubset_krullDimension_lt`: strict subvariety inclusions strictly increase
       `krullDimension`,
     - `defect_eq_of_isLeast_special`: `defect W = dim S₀ - dim W` for the least special
       closure `S₀` of `W`,
     - `exists_optimal_superset_le_defect`: every subvariety `W ⊆ V` is contained in an
       optimal subvariety `W*` of `V` with `defect W* ≤ defect W`,
     - `optFinite_implies_atypFinite`: `OptFinite X 𝓕 SpecialSet → AtypFinite X 𝓕 SpecialSet`,
     - `zilberPinkHolds_iff_without_atypFinite`: `AtypFinite` is redundant in `ZilberPinkHolds`.

3. **Quantitative Exhaustion & Exact Non-Weakening Collapse of `ZilberPinkConjectureStatement`**:
   - Bridges `PureShimura` to `OptimalSubvarieties` via `pureFormsEncoding`,
   - Proves `exists_small_and_index_of_pure_arithmetic` and
     `exists_small_and_index_of_mixed_arithmetic` (via Noetherian finite generation of
     `D.u ≤ (Fin n → ℚ)`),
   - Establishes `zilberPinkConjectureStatement_iff_wellDefined_and_effectiveBounds`,
     collapsing all four qualitative finiteness conjuncts (pure/mixed `OptFinite` and
     `AtypFinite`) onto structural `WellDefined`ness plus `PureShimuraBounds.EffectiveBound`
     and `MixedShimuraBounds.EffectiveBound`.

4. **Cartan Involution, Killing Nondegeneracy, Abelian Obstruction, & `ZilberPinkHeights` Reduction**:
   - `adjoint_sq_involution_of_periodPoint`: for `J ∈ periodPoints L`,
     `(1 + (2 : ℝ) • adjointMatrix L ℝ J ^ 2) ^ 2 = 1`.
   - `killingMatrix_det_ne_zero_of_periodPoint` and `killingMatrix_rat_det_ne_zero_of_periodPoint`:
     existence of a pure Shimura period point forces Cartan nondegeneracy `det(killingMatrix) ≠ 0`,
     yielding `periodPoints_empty_of_abelian_lieLattice` (`n ≥ 1`, `L.c = 0`).
   - `anyModelBounds_and_seed_imply_modelHeights`: in `ZilberPinkHeights`, `AnyModelBounds`
     together with existence of a level-`s` seed `ProjectiveModel` implies `ModelHeights`.

## Primary References
* Levent Alpöge, `ZilberPinkConjecture.lean` and `ZilberPinkHeights.lean`, in
  `nielsr/alpoge-lean-statements` (2026-12-07):
  https://huggingface.co/datasets/nielsr/alpoge-lean-statements
* Compiled statements PDF:
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf
* Structural analysis note (§11):
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace TruthMines.ErdosSzemerediAndZilberPink

/-! ## Section 1: Verbatim Primary Definitions (`ZilberPinkConjecture.lean` & `ZilberPinkHeights.lean`) -/

namespace PureShimura

open Matrix Complex

structure LieLattice (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

variable {n : ℕ} (L : LieLattice n)

def adjointMatrix (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)

def killingMatrix (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

def periodPoints : Set (Fin n → ℝ) :=
  {J | adjointMatrix L ℝ J ^ 3 = - adjointMatrix L ℝ J ∧
    (-(killingMatrix L ℝ * (1 + (2 : ℝ) • adjointMatrix L ℝ J ^ 2))).PosDef}

variable (J₀ : Fin n → ℝ)

def hermitianDomain : Set (Fin n → ℝ) := connectedComponentIn (periodPoints L) J₀

def complexDimension : ℕ := (adjointMatrix L ℝ J₀).rank / 2

abbrev FrameMatrix := Fin n → Fin (complexDimension L J₀) → ℂ

def IsFrame (J : Fin n → ℝ) (B : FrameMatrix L J₀) : Prop :=
  J ∈ hermitianDomain L J₀ ∧
    (adjointMatrix L ℝ J).map ofReal * Matrix.of B = I • Matrix.of B ∧
    (Matrix.of B).rank = complexDimension L J₀

def arithmeticAction (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ :=
  (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J

def IsAut (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * adjointMatrix L ℤ x = adjointMatrix L ℤ (γ.1 *ᵥ x) * γ.1) ∧
    arithmeticAction γ '' hermitianDomain L J₀ = hermitianDomain L J₀

def Arithmetic (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut L J₀ γ) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (f : FrameMatrix L J₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, IsFrame L J₀ J B}
  wt : ∀ J B, IsFrame L J₀ J B →
    ∀ g : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ, g.det ≠ 0 →
      f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, IsFrame L J₀ J B →
    f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B
  bdd : ∃ C : ℝ, ∀ J B, IsFrame L J₀ J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det‖ ^ k ≤ C

def Closed (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm L J₀ Γ k f) ∧
    W = {J ∈ hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def Subvariety (W : Set (Fin n → ℝ)) : Prop :=
  Closed L J₀ Γ W ∧ W.Nonempty ∧
    ∀ A B, Closed L J₀ Γ A → Closed L J₀ Γ B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def chains (W : Set (Fin n → ℝ)) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ), StrictMono c ∧ ∀ i, Subvariety L J₀ Γ (c i) ∧ c i ⊆ W}

def krullDimension (W : Set (Fin n → ℝ)) : ℕ := sSup (chains L J₀ Γ W)

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ hermitianDomain L J₀ |
    J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def Special (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix L ℚ x *ᵥ y ∈ U) ∧
    (domain L J₀ U).Nonempty ∧
    S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}

def defect (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, Special L J₀ Γ S ∧ W ⊆ S ∧ krullDimension L J₀ Γ S = m} : ℕ) -
    (krullDimension L J₀ Γ W : ℤ)

def Optimal (V W : Set (Fin n → ℝ)) : Prop :=
  Subvariety L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', Subvariety L J₀ Γ W' → W ⊂ W' → W' ⊆ V → defect L J₀ Γ W < defect L J₀ Γ W'

def Atypical (S V W : Set (Fin n → ℝ)) : Prop :=
  ∃ T, Special L J₀ Γ T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ V ∩ T) W ∧
    krullDimension L J₀ Γ V + krullDimension L J₀ Γ T <
      krullDimension L J₀ Γ W + krullDimension L J₀ Γ S

def AtypFinite : Prop :=
  ∀ S V, Special L J₀ Γ S → Subvariety L J₀ Γ V → V ⊆ S →
    ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
      (∀ Q ∈ 𝒬, Atypical L J₀ Γ S V Q) ∧ ∀ W, Atypical L J₀ Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def WellDefined : Prop :=
  (∀ J ∈ hermitianDomain L J₀, Subvariety L J₀ Γ {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ J}) ∧
  (∀ S, Special L J₀ Γ S → Subvariety L J₀ Γ S) ∧
  IsGreatest (chains L J₀ Γ (hermitianDomain L J₀)) (complexDimension L J₀) ∧
  ∀ W, Subvariety L J₀ Γ W → ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S

def ZilberPink : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ periodPoints L → Arithmetic L J₀ Γ →
      WellDefined L J₀ Γ ∧
        (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) ∧
        AtypFinite L J₀ Γ

end PureShimura

namespace OptimalSubvarieties

open Matrix Complex

section

variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop)

def Closed (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}

def Subvariety (W : Set A) : Prop :=
  Closed X 𝓕 W ∧ W.Nonempty ∧
    ∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z

def chains (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}

def krullDimension (W : Set A) : ℕ := sSup (chains X 𝓕 W)

def defect (W : Set A) : ℤ :=
  (sInf {n | ∃ S, SpecialSet S ∧ W ⊆ S ∧ krullDimension X 𝓕 S = n} : ℕ) -
    (krullDimension X 𝓕 W : ℤ)

def Optimal (V W : Set A) : Prop :=
  Subvariety X 𝓕 W ∧ W ⊆ V ∧
    ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V →
      defect X 𝓕 SpecialSet W < defect X 𝓕 SpecialSet W'

def Atypical (S V W : Set A) : Prop :=
  ∃ T, SpecialSet T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    krullDimension X 𝓕 V + krullDimension X 𝓕 T <
      krullDimension X 𝓕 W + krullDimension X 𝓕 S

def OptFinite : Prop := ∀ V, Subvariety X 𝓕 V → {W | Optimal X 𝓕 SpecialSet V W}.Finite

def AtypFinite : Prop :=
  ∀ S V, SpecialSet S → Subvariety X 𝓕 V → V ⊆ S →
    ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
      (∀ Q ∈ 𝒬, Atypical X 𝓕 SpecialSet S V Q) ∧
      ∀ W, Atypical X 𝓕 SpecialSet S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def hull (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}

def ZilberPinkHolds (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, Subvariety X 𝓕 (hull R {p})) ∧ (∀ W, Closed X 𝓕 W → hull R W = W) ∧
    (∀ S, SpecialSet S → Subvariety X 𝓕 S) ∧ IsGreatest (chains X 𝓕 X) N ∧
    ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S) ∧
  OptFinite X 𝓕 SpecialSet ∧ AtypFinite X 𝓕 SpecialSet

end

def exponentialCharacter (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)

def spanOver (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

end OptimalSubvarieties

namespace MixedShimura

open Matrix Complex PureShimura

variable {n : ℕ}

def cast (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)

def gradedPart (L : LieLattice n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) :
    Set (Fin n → R) :=
  {x | adjointMatrix L R (cast R w) *ᵥ x = (k : R) • x}

structure Datum (n : ℕ) where
  L : LieLattice n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : adjointMatrix L ℚ w * (adjointMatrix L ℚ w - 1) * (adjointMatrix L ℚ w - 2) = 0
  cen : ∀ x ∈ gradedPart L w ℚ 0, x ⬝ᵥ killingMatrix L ℚ *ᵥ w = 0 →
    ∀ s ∈ gradedPart L w ℚ 2, adjointMatrix L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ gradedPart L w ℚ 2

variable (D : Datum n)

def Pure (J : Fin n → ℝ) : Prop :=
  J ∈ gradedPart D.L D.w ℝ 0 ∧
  (∀ x ∈ gradedPart D.L D.w ℝ 0,
    (adjointMatrix D.L ℝ J ^ 3) *ᵥ x = -(adjointMatrix D.L ℝ J *ᵥ x) ∧
    (x ≠ 0 → x ⬝ᵥ killingMatrix D.L ℝ *ᵥ cast ℝ D.w = 0 →
      x ⬝ᵥ (killingMatrix D.L ℝ * (1 + (2 : ℝ) • adjointMatrix D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ gradedPart D.L D.w ℝ 1,
    ((4 : ℝ) • adjointMatrix D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ adjointMatrix D.L ℝ v *ᵥ adjointMatrix D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ gradedPart D.L D.w ℝ 2, adjointMatrix D.L ℝ J *ᵥ s = 0

def periodPoints : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, Pure D J ∧ v ∈ gradedPart D.L D.w ℝ 1 ∧ s ∈ gradedPart D.L D.w ℂ 2 ∧
    μ = ((1 + adjointMatrix D.L ℂ s) *
      (1 + adjointMatrix D.L ℝ v + (2 : ℝ)⁻¹ • adjointMatrix D.L ℝ v ^ 2).map ofReal) *ᵥ
        fun i => -I * J i - D.w i / 2}

variable (μ₀ : Fin n → ℂ)

def hermitianDomain : Set (Fin n → ℂ) := connectedComponentIn (periodPoints D) μ₀

def complexDimension : ℕ := n - (adjointMatrix D.L ℂ μ₀ + 1).rank

abbrev FrameMatrix := Fin n → Fin (complexDimension D μ₀) → ℂ

def IsFrame (μ : Fin n → ℂ) (B : FrameMatrix D μ₀) : Prop :=
  μ ∈ hermitianDomain D μ₀ ∧
    (adjointMatrix D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧
    (Matrix.of B).rank = complexDimension D μ₀

def IsAut (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧
    (∀ x, a * adjointMatrix D.L ℝ x = adjointMatrix D.L ℝ (a *ᵥ x) * a) ∧
    (∀ s ∈ gradedPart D.L D.w ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' hermitianDomain D μ₀ = hermitianDomain D μ₀

def Arithmetic (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧
    ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
      ∀ γ : GL (Fin n) ℤ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (χ : Fin n → ℚ) (f : FrameMatrix D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IsFrame D μ₀ μ B}
  wt : ∀ μ B, IsFrame D μ₀ μ B →
    ∀ g : Matrix (Fin (complexDimension D μ₀)) (Fin (complexDimension D μ₀)) ℂ, g.det ≠ 0 →
      f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, IsFrame D μ₀ μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ gradedPart D.L D.w ℂ 2, ∀ μ B, IsFrame D μ₀ μ B →
    f ((1 + adjointMatrix D.L ℂ s)ᵀ * Matrix.of B) =
      OptimalSubvarieties.exponentialCharacter (cast ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, IsFrame D μ₀ μ B → ∃ C : ℝ, ∀ a, IsAut D μ₀ a → ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C

def forms : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def OrbitEquivalent (μ μ' : Fin n → ℂ) : Prop :=
  ∃ γ ∈ Γ, ∃ s ∈ OptimalSubvarieties.spanOver ℂ (D.u : Set (Fin n → ℚ)),
    μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) *ᵥ μ

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ hermitianDomain D μ₀ | μ ∈ OptimalSubvarieties.spanOver ℂ (U : Set (Fin n → ℚ))}

def Special (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ),
    (∀ x ∈ U, ∀ y ∈ U, adjointMatrix D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
      (domain D μ₀ U).Nonempty ∧ S = OptimalSubvarieties.hull (OrbitEquivalent D Γ) (domain D μ₀ U)

def ZilberPink : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
    μ₀ ∈ periodPoints D → Arithmetic D μ₀ Γ →
      OptimalSubvarieties.ZilberPinkHolds (hermitianDomain D μ₀) (forms D μ₀ Γ)
        (Special D μ₀ Γ) (OrbitEquivalent D Γ) (complexDimension D μ₀ - Module.finrank ℚ D.u)

end MixedShimura

namespace PureShimuraBounds

open PureShimura MvPolynomial

def iteratedTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iteratedTower k x

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def Index (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, IsAut L J₀ γ) ∧
    ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def Comp (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (FrameMatrix L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm L J₀ Γ k f) ∧
    V = {J ∈ hermitianDomain L J₀ | ∀ f ∈ T, ∀ B, IsFrame L J₀ J B → f B = 0}

def OptimalBound (C : ℕ → ℕ) : Prop :=
  ∀ V, Closed L J₀ Γ V → (∃ δ, CutOutInWeight L J₀ Γ δ V) ∧
    ∀ δ, CutOutInWeight L J₀ Γ δ V →
      {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ C δ ∧
        ∀ W, Optimal L J₀ Γ V W → ∃ Z, CutOutInWeight L J₀ Γ (C δ) Z ∧ Comp L J₀ Γ W Z

def EffectiveBound : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
    J₀ ∈ periodPoints L → Small L s → Index L J₀ Γ s →
      OptimalBound L J₀ Γ fun δ => ack 22 (δ + s + 1)

def congruenceSubgroup (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | IsAut L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop :=
  P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

def cone {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ) (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IsFrame L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def CutOutOverField {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ) (K : Set ℂ) (δ : ℝ)
    (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ),
    (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
      V = {J ∈ hermitianDomain L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone L J₀ θ {J}, eval x P = 0}

def FinitelyGeneratedOfDegree (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def ComplexityAtMost (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (adjointMatrix L ℚ x) y ∈ U) ∧
      S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}

def FewOptimal {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ) (K : Set ℂ) (ω ω' : ℝ)
    (V : Set (Fin n → ℝ)) : Prop :=
  {W | Optimal L J₀ Γ V W}.Finite ∧ ({W | Optimal L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal L J₀ Γ V W →
      (∃ Z, CutOutOverField L J₀ θ K ω Z ∧ Comp L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost L J₀ Γ ω' S

def ackermannBound (s : ℕ) : ℕ := ack 20 (s + 9)

def towerBound (n κ δ e : ℕ) : ℕ := iteratedTower (n ^ 2 + 99) (δ + e + κ)

def ForAllData (P : ∀ {n : ℕ} (_ : LieLattice n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (M s : ℕ),
    J₀ ∈ periodPoints L → Small L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

def CutOutOverIntegers {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ) (b : ℕ)
    (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ, (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, SizeAtMost b P) ∧
      S = {J ∈ hermitianDomain L J₀ | ∀ P ∈ 𝓔, ∀ x ∈ cone L J₀ θ {J},
        aeval (fun o => o.elim η x) P = 0}

structure ProjectiveModel {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)
    (Γ' : Subgroup (GL (Fin n) ℤ)) (R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm L J₀ Γ' k (θ i)) ∧
    ∀ j f, IsForm L J₀ Γ' (k * j) f →
      ∀ x ∈ cone L J₀ θ (hermitianDomain L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
        P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
          ∀ J B, IsFrame L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ cone L J₀ θ (hermitianDomain L J₀)
  sep : ∀ J ∈ hermitianDomain L J₀, ∀ J' ∈ hermitianDomain L J₀,
    cone L J₀ θ {J} = cone L J₀ θ {J'} → ∃ γ ∈ Γ', J' = arithmeticAction γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost R P) ∧
    cone L J₀ θ (hermitianDomain L J₀) =
      {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧
        ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def ModelBound {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ) (Γ' : Subgroup (GL (Fin n) ℤ))
    (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ V, Closed L J₀ Γ' V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ),
      FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ CutOutOverField L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e →
      FinitelyGeneratedOfDegree D K → ζ ∈ K → CutOutOverField L J₀ θ K δ V →
        FewOptimal L J₀ Γ' θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def OptimalHeights {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ) (Γ' : Subgroup (GL (Fin n) ℤ))
    (c : ℕ → ℕ) : Prop :=
  ∀ V, Closed L J₀ Γ' V → ∀ b, CutOutOverIntegers L J₀ θ b V →
    {W | Optimal L J₀ Γ' V W}.Finite ∧ {W | Optimal L J₀ Γ' V W}.ncard ≤ c b ∧
      ∀ W, Optimal L J₀ Γ' V W → CutOutOverIntegers L J₀ θ (c b) W ∧
        (krullDimension L J₀ Γ' W = 0 → ∀ x ∈ cone L J₀ θ W, ∀ i j,
          ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost (c b) P ∧
            aeval (fun _ => x i / x j) P = 0)

def ModelHeights : Prop :=
  ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s →
    ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
      ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ζ ∧
      ModelBound L J₀ θ Γ ζ (towerBound n (ackermannBound (ackermannBound s)))
        (ackermannBound (ackermannBound s)) ∧
      OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

def AnyModelBounds : Prop :=
  ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s →
    ∀ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ) ζ,
      ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) s ζ →
      ∃ ξ, ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ξ ∧
        ModelBound L J₀ θ Γ ξ (towerBound n (ackermannBound (ackermannBound s)))
          (ackermannBound (ackermannBound s)) ∧
        OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds

namespace MixedShimuraBounds

open Matrix PureShimura MixedShimura

variable {n : ℕ}

def HeightAtMost (s : ℕ) (x : Fin n → ℚ) : Prop := ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

variable (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ HeightAtMost s D.w ∧
    D.u ≤ Submodule.span ℚ {x ∈ D.u | HeightAtMost s x}

def Index (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧
    ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
      ∀ γ : GL (Fin n) ℤ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) →
        ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def formsLe (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → MixedShimura.FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, HeightAtMost δ χ ∧ MixedShimura.IsForm D μ₀ Γ k χ (f χ) ∧
      ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop :=
  OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (formsLe D μ₀ Γ δ) V

def OptimalWithin (V W : Set (Fin n → ℂ)) : Prop :=
  OptimalSubvarieties.Optimal (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ)
    (MixedShimura.Special D μ₀ Γ) V W

def Comp (W Z : Set (Fin n → ℂ)) : Prop :=
  Maximal (fun Y =>
    OptimalSubvarieties.Subvariety (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) Y ∧
      Y ⊆ Z) W

def OptimalBound (C : ℕ → ℕ) : Prop :=
  ∀ V, OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V →
    (∃ δ, CutOutInWeight D μ₀ Γ δ V) ∧
    ∀ δ, CutOutInWeight D μ₀ Γ δ V →
      {W | OptimalWithin D μ₀ Γ V W}.Finite ∧ {W | OptimalWithin D μ₀ Γ V W}.ncard ≤ C δ ∧
        ∀ W, OptimalWithin D μ₀ Γ V W → ∃ Z, CutOutInWeight D μ₀ Γ (C δ) Z ∧ Comp D μ₀ Γ W Z

def EffectiveBound : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
    μ₀ ∈ MixedShimura.periodPoints D → Small D s → Index D μ₀ Γ s →
      OptimalBound D μ₀ Γ fun δ => ack 26 (δ + s + 1)

namespace Models

open Matrix PureShimura MixedShimura MvPolynomial

def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop :=
  P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

def AlgebraicOfSize (R : ℕ) (η : ℂ) : Prop :=
  ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost R P ∧ aeval (fun _ => η) P = 0

variable {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ))
  {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def cone (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

structure Model (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ MixedShimura.hermitianDomain D μ₀, ∃ k ≤ R,
    ∃ (χ : κ → Fin n → ℚ) (f : κ → MixedShimura.FrameMatrix D μ₀ → ℂ),
      (∀ i, HeightAtMost R (χ i) ∧ MixedShimura.IsForm D μ₀ Λ k (χ i) (f i)) ∧
        ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  ne : 0 ∉ cone θ (MixedShimura.hermitianDomain D μ₀)
  sep : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, ∀ μ' ∈ MixedShimura.hermitianDomain D μ₀,
    cone θ {μ} = cone θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀)
      (MixedShimura.forms D μ₀ Λ) V →
    ∃ 𝒢 : Set (MvPolynomial κ ℂ),
      V = {μ ∈ MixedShimura.hermitianDomain D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone θ {μ}, eval x P = 0}
  eqn : ∃ ζ, AlgebraicOfSize R ζ ∧
    ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost R P) ∧
      cone θ (MixedShimura.hermitianDomain D μ₀) =
        {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧
          ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, AlgebraicOfSize b η ∧
    ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, SizeAtMost b P) ∧
      S = {μ ∈ MixedShimura.hermitianDomain D μ₀ |
        ∀ P ∈ 𝓔, ∀ x ∈ cone θ {μ}, aeval (fun o => o.elim η x) P = 0}

def Eqns (c : ℕ → ℕ) : Prop :=
  ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)),
    (∀ x ∈ U, ∀ y ∈ U, adjointMatrix D.L ℚ x *ᵥ y ∈ U) →
    U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost ω x} →
      CutOutOverIntegers D μ₀ θ (c ω)
        {μ | ∃ γ ∈ Λ, ∃ μ' ∈ MixedShimura.domain D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}

def HeightsAtMost (c : ℕ → ℕ) : Prop :=
  ∀ Γ, Λ ≤ Γ → MixedShimura.Arithmetic D μ₀ Γ → ∀ V b,
    OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V →
    CutOutOverIntegers D μ₀ θ b V →
      {W | OptimalWithin D μ₀ Γ V W}.Finite ∧
      {W | OptimalWithin D μ₀ Γ V W}.ncard ≤ c b ∧
      ∀ W, OptimalWithin D μ₀ Γ V W → CutOutOverIntegers D μ₀ θ (c b) W

def ackermannBound (s : ℕ) : ℕ := ack 26 (s + 1)

def Heights : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (N s : ℕ),
    μ₀ ∈ MixedShimura.periodPoints D → Small D s → 0 < N → N ≤ s →
      ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ),
        Index D μ₀ Λ (ackermannBound s) ∧
        (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
        Model D μ₀ Λ θ (ackermannBound s) ∧
        Eqns D μ₀ Λ θ (fun ω => ackermannBound (ω + s)) ∧
        HeightsAtMost D μ₀ Λ θ fun b => ackermannBound (b + s)

end Models

end MixedShimuraBounds

/-- Full `ZilberPinkConjecture.Statement`, verbatim from `ZilberPinkConjecture.lean`. -/
def ZilberPinkConjectureStatement : Prop :=
  PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧
    PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound

/-- Full `ZilberPinkHeights.Statement`, verbatim from `ZilberPinkHeights.lean`. -/
def ZilberPinkHeightsStatement : Prop :=
  PureShimuraBounds.ModelHeights ∧ PureShimuraBounds.AnyModelBounds ∧
    MixedShimuraBounds.Models.Heights

/-! ## Section 2: Abstract Habegger–Pila Optimal-to-Atypical Theorem (`OptimalSubvarieties`) -/

section HabeggerPilaOptimalToAtypical

open OptimalSubvarieties

lemma subvariety_subset_ambient {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (hW : Subvariety X 𝓕 W) : W ⊆ X := by
  rcases hW.1 with ⟨T, _, rfl⟩
  exact fun _ hp => hp.1

lemma zero_mem_chains_of_subvariety {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (hW : Subvariety X 𝓕 W) : 0 ∈ chains X 𝓕 W := by
  refine ⟨fun _ => W, ?_, fun _ => ⟨hW, Set.Subset.rfl⟩⟩
  intro i j hij
  omega

lemma chains_mono {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W₁ W₂ : Set A}
    (hsub : W₁ ⊆ W₂) : chains X 𝓕 W₁ ⊆ chains X 𝓕 W₂ := by
  rintro m ⟨c, hstrict, hc⟩
  exact ⟨c, hstrict, fun i => ⟨(hc i).1, Set.Subset.trans (hc i).2 hsub⟩⟩

lemma chains_le_of_isGreatest {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {N : ℕ}
    (hmax : IsGreatest (chains X 𝓕 X) N) {W : Set A} (hW : Subvariety X 𝓕 W) :
    ∀ m ∈ chains X 𝓕 W, m ≤ N := by
  intro m hm
  exact hmax.2 (chains_mono (subvariety_subset_ambient hW) hm)

lemma chains_bddAbove_of_isGreatest {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {N : ℕ}
    (hmax : IsGreatest (chains X 𝓕 X) N) {W : Set A} (hW : Subvariety X 𝓕 W) :
    BddAbove (chains X 𝓕 W) :=
  ⟨N, fun m hm => chains_le_of_isGreatest hmax hW m hm⟩

lemma krullDimension_mem_chains_and_le {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {N : ℕ}
    (hmax : IsGreatest (chains X 𝓕 X) N) {W : Set A} (hW : Subvariety X 𝓕 W) :
    krullDimension X 𝓕 W ∈ chains X 𝓕 W ∧ krullDimension X 𝓕 W ≤ N := by
  have hne : (chains X 𝓕 W).Nonempty := ⟨0, zero_mem_chains_of_subvariety hW⟩
  have hbdd := chains_bddAbove_of_isGreatest hmax hW
  exact ⟨Nat.sSup_mem hne hbdd, csSup_le hne (chains_le_of_isGreatest hmax hW)⟩

/-- Strict subvariety inclusions strictly increase `krullDimension`. -/
theorem subvariety_ssubset_krullDimension_lt {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {N : ℕ}
    (hmax : IsGreatest (chains X 𝓕 X) N) {W₁ W₂ : Set A}
    (hW₁ : Subvariety X 𝓕 W₁) (hW₂ : Subvariety X 𝓕 W₂) (hss : W₁ ⊂ W₂) :
    krullDimension X 𝓕 W₁ < krullDimension X 𝓕 W₂ := by
  set d₁ := krullDimension X 𝓕 W₁
  rcases (krullDimension_mem_chains_and_le hmax hW₁).1 with ⟨c, hstrict, hc⟩
  let c' : Fin (d₁ + 2) → Set A := fun k =>
    if hk : (k : ℕ) < d₁ + 1 then c ⟨(k : ℕ), hk⟩ else W₂
  have hc'_mem : d₁ + 1 ∈ chains X 𝓕 W₂ := by
    refine ⟨c', ?_, ?_⟩
    · intro i j hij
      have hij_nat : (i : ℕ) < (j : ℕ) := hij
      by_cases hj : (j : ℕ) < d₁ + 1
      · have hi : (i : ℕ) < d₁ + 1 := Nat.lt_trans hij_nat hj
        simp only [c', hi, hj, ↓reduceDIte]
        exact hstrict hij_nat
      · have hi : (i : ℕ) < d₁ + 1 := by omega
        simp only [c', hi, hj, ↓reduceDIte]
        exact Set.ssubset_of_subset_of_ssubset (hc ⟨(i : ℕ), hi⟩).2 hss
    · intro k
      by_cases hk : (k : ℕ) < d₁ + 1
      · simp only [c', hk, ↓reduceDIte]
        exact ⟨(hc ⟨(k : ℕ), hk⟩).1, Set.Subset.trans (hc ⟨(k : ℕ), hk⟩).2 hss.1⟩
      · simp only [c', hk, ↓reduceDIte]
        exact ⟨hW₂, Set.Subset.rfl⟩
  have hle : d₁ + 1 ≤ krullDimension X 𝓕 W₂ :=
    le_csSup (chains_bddAbove_of_isGreatest hmax hW₂) hc'_mem
  omega

lemma subvariety_krullDimension_mono {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {N : ℕ}
    (hmax : IsGreatest (chains X 𝓕 X) N) {W₁ W₂ : Set A}
    (hW₁ : Subvariety X 𝓕 W₁) (hW₂ : Subvariety X 𝓕 W₂) (hsub : W₁ ⊆ W₂) :
    krullDimension X 𝓕 W₁ ≤ krullDimension X 𝓕 W₂ := by
  by_cases heq : W₁ = W₂
  · rw [heq]
  · exact le_of_lt (subvariety_ssubset_krullDimension_lt hmax hW₁ hW₂
      (Set.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩))

lemma defect_le_of_special_superset {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}
    {SpecialSet : Set A → Prop} {W S : Set A}
    (hS : SpecialSet S) (hWS : W ⊆ S) :
    defect X 𝓕 SpecialSet W ≤ (krullDimension X 𝓕 S : ℤ) - (krullDimension X 𝓕 W : ℤ) := by
  unfold defect
  have hmem : krullDimension X 𝓕 S ∈
      {n : ℕ | ∃ S', SpecialSet S' ∧ W ⊆ S' ∧ krullDimension X 𝓕 S' = n} :=
    ⟨S, hS, hWS, rfl⟩
  have hle_nat : sInf {n : ℕ | ∃ S', SpecialSet S' ∧ W ⊆ S' ∧ krullDimension X 𝓕 S' = n} ≤
      krullDimension X 𝓕 S :=
    Nat.sInf_le hmem
  have hle_int :
      ((sInf {n : ℕ | ∃ S', SpecialSet S' ∧ W ⊆ S' ∧ krullDimension X 𝓕 S' = n} : ℕ) : ℤ) ≤
        (krullDimension X 𝓕 S : ℤ) := by
    exact_mod_cast hle_nat
  omega

/-- When `S₀` is the least special set containing `W`, `defect W = dim S₀ - dim W`. -/
theorem defect_eq_of_isLeast_special {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}
    {SpecialSet : Set A → Prop} {N : ℕ}
    (hSpecSub : ∀ S, SpecialSet S → Subvariety X 𝓕 S)
    (hmax : IsGreatest (chains X 𝓕 X) N)
    {W S₀ : Set A} (hLeast : IsLeast {S | SpecialSet S ∧ W ⊆ S} S₀) :
    defect X 𝓕 SpecialSet W = (krullDimension X 𝓕 S₀ : ℤ) - (krullDimension X 𝓕 W : ℤ) := by
  apply le_antisymm
  · exact defect_le_of_special_superset hLeast.1.1 hLeast.1.2
  · unfold defect
    have hne : {n : ℕ | ∃ S', SpecialSet S' ∧ W ⊆ S' ∧ krullDimension X 𝓕 S' = n}.Nonempty :=
      ⟨krullDimension X 𝓕 S₀, S₀, hLeast.1.1, hLeast.1.2, rfl⟩
    have hge_nat : krullDimension X 𝓕 S₀ ≤
        sInf {n : ℕ | ∃ S', SpecialSet S' ∧ W ⊆ S' ∧ krullDimension X 𝓕 S' = n} := by
      refine le_csInf hne ?_
      rintro n ⟨S', hS', hWS', rfl⟩
      have hS₀_sub : S₀ ⊆ S' := hLeast.2 ⟨hS', hWS'⟩
      exact subvariety_krullDimension_mono hmax (hSpecSub S₀ hLeast.1.1) (hSpecSub S' hS') hS₀_sub
    have hge_int :
        (krullDimension X 𝓕 S₀ : ℤ) ≤
          ((sInf {n : ℕ | ∃ S', SpecialSet S' ∧ W ⊆ S' ∧ krullDimension X 𝓕 S' = n} : ℕ) : ℤ) := by
      exact_mod_cast hge_nat
    omega

/-- Optimal envelope lemma: every subvariety `W ⊆ V` extends to an optimal subvariety `W*` of `V`
with `W ⊆ W*` and `defect W* ≤ defect W`. -/
theorem exists_optimal_superset_le_defect {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}
    {SpecialSet : Set A → Prop} {N : ℕ}
    (hmax : IsGreatest (chains X 𝓕 X) N)
    {V : Set A} :
    ∀ {W : Set A}, Subvariety X 𝓕 W → W ⊆ V →
      ∃ W_opt, Optimal X 𝓕 SpecialSet V W_opt ∧ W ⊆ W_opt ∧
        defect X 𝓕 SpecialSet W_opt ≤ defect X 𝓕 SpecialSet W := by
  suffices hrec : ∀ (gap : ℕ) {W : Set A}, Subvariety X 𝓕 W → W ⊆ V →
      N - krullDimension X 𝓕 W ≤ gap →
      ∃ W_opt, Optimal X 𝓕 SpecialSet V W_opt ∧ W ⊆ W_opt ∧
        defect X 𝓕 SpecialSet W_opt ≤ defect X 𝓕 SpecialSet W by
    intro W hW hWV
    exact hrec (N - krullDimension X 𝓕 W) hW hWV le_rfl
  intro gap
  induction gap with
  | zero =>
    intro W hW hWV hgap
    by_cases hopt : Optimal X 𝓕 SpecialSet V W
    · exact ⟨W, hopt, Set.Subset.rfl, le_rfl⟩
    · exfalso
      unfold Optimal at hopt
      push Not at hopt
      rcases hopt hW hWV with ⟨W', hW'_sub, hWW', _, _⟩
      have hlt := subvariety_ssubset_krullDimension_lt hmax hW hW'_sub hWW'
      have hleN := (krullDimension_mem_chains_and_le hmax hW'_sub).2
      omega
  | succ gap ih =>
    intro W hW hWV hgap
    by_cases hopt : Optimal X 𝓕 SpecialSet V W
    · exact ⟨W, hopt, Set.Subset.rfl, le_rfl⟩
    · unfold Optimal at hopt
      push Not at hopt
      rcases hopt hW hWV with ⟨W', hW'_sub, hWW', hW'V, hdef_le⟩
      have hlt := subvariety_ssubset_krullDimension_lt hmax hW hW'_sub hWW'
      have hleN := (krullDimension_mem_chains_and_le hmax hW'_sub).2
      have hgap' : N - krullDimension X 𝓕 W' ≤ gap := by omega
      rcases ih hW'_sub hW'V hgap' with ⟨W_opt, hW_opt, hW'W_opt, hdef_opt⟩
      exact ⟨W_opt, hW_opt, Set.Subset.trans hWW'.1 hW'W_opt, le_trans hdef_opt hdef_le⟩

/-- **Habegger–Pila Optimal-to-Atypical Reduction (`OptFinite → AtypFinite`)**:
if special sets are subvarieties, chain lengths on `X` have greatest element `N`, and every
subvariety admits a least special closure, then finiteness of optimal subvarieties implies
finiteness of maximal atypical subvarieties. -/
theorem optFinite_implies_atypFinite {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}
    {SpecialSet : Set A → Prop} {N : ℕ}
    (hSpecSub : ∀ S, SpecialSet S → Subvariety X 𝓕 S)
    (hmax : IsGreatest (chains X 𝓕 X) N)
    (hLeast : ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S)
    (hOpt : OptFinite X 𝓕 SpecialSet) :
    AtypFinite X 𝓕 SpecialSet := by
  intro S V hS hV hVS
  let 𝒬 : Set (Set A) := {Q | Optimal X 𝓕 SpecialSet V Q ∧ Atypical X 𝓕 SpecialSet S V Q}
  have h𝒬_fin : 𝒬.Finite := (hOpt V hV).subset (fun _ hQ => hQ.1)
  refine ⟨𝒬, h𝒬_fin, fun _ hQ => hQ.2, ?_⟩
  intro W hW_atyp
  rcases hW_atyp with ⟨T, hT, _, hW_max, hdim_lt⟩
  have hW_sub : Subvariety X 𝓕 W := hW_max.prop.1
  have hWV : W ⊆ V := fun x hx => (hW_max.prop.2 hx).1
  have hWT : W ⊆ T := fun x hx => (hW_max.prop.2 hx).2
  have hdef_W : defect X 𝓕 SpecialSet W <
      (krullDimension X 𝓕 S : ℤ) - (krullDimension X 𝓕 V : ℤ) := by
    have hle := defect_le_of_special_superset (X := X) (𝓕 := 𝓕) hT hWT
    omega
  rcases exists_optimal_superset_le_defect (SpecialSet := SpecialSet) hmax hW_sub hWV with
    ⟨W_opt, hW_opt, hWW_opt, hdef_le⟩
  rcases hLeast W_opt hW_opt.1 with ⟨S_opt, hS_opt_least⟩
  have hS_opt_spec : SpecialSet S_opt := hS_opt_least.1.1
  have hW_opt_S_opt : W_opt ⊆ S_opt := hS_opt_least.1.2
  have hS_opt_sub_S : S_opt ⊆ S :=
    hS_opt_least.2 ⟨hS, Set.Subset.trans hW_opt.2.1 hVS⟩
  have hdef_opt_eq := defect_eq_of_isLeast_special hSpecSub hmax hS_opt_least
  have hdef_opt_lt : (krullDimension X 𝓕 S_opt : ℤ) - (krullDimension X 𝓕 W_opt : ℤ) <
      (krullDimension X 𝓕 S : ℤ) - (krullDimension X 𝓕 V : ℤ) := by
    linarith
  have hdim_opt_lt : krullDimension X 𝓕 V + krullDimension X 𝓕 S_opt <
      krullDimension X 𝓕 W_opt + krullDimension X 𝓕 S := by
    omega
  have hmax_opt : Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ S_opt) W_opt := by
    refine ⟨⟨hW_opt.1, Set.subset_inter hW_opt.2.1 hW_opt_S_opt⟩, ?_⟩
    intro Y ⟨hY_sub, hY_inter⟩ hW_opt_Y
    by_contra hnot_le
    have hne : W_opt ≠ Y := fun heq => hnot_le (heq ▸ Set.Subset.rfl)
    have hss : W_opt ⊂ Y := Set.ssubset_iff_subset_ne.mpr ⟨hW_opt_Y, hne⟩
    have hYV : Y ⊆ V := fun x hx => (hY_inter hx).1
    have hYS_opt : Y ⊆ S_opt := fun x hx => (hY_inter hx).2
    have hdef_gt : defect X 𝓕 SpecialSet W_opt < defect X 𝓕 SpecialSet Y :=
      hW_opt.2.2 Y hY_sub hss hYV
    have hdef_Y_le := defect_le_of_special_superset (X := X) (𝓕 := 𝓕) hS_opt_spec hYS_opt
    have hdim_Y_gt := subvariety_ssubset_krullDimension_lt hmax hW_opt.1 hY_sub hss
    omega
  have hW_opt_atyp : Atypical X 𝓕 SpecialSet S V W_opt :=
    ⟨S_opt, hS_opt_spec, hS_opt_sub_S, hmax_opt, hdim_opt_lt⟩
  exact ⟨W_opt, ⟨hW_opt, hW_opt_atyp⟩, hWW_opt⟩

/-- Exact equivalence eliminating `AtypFinite` from `OptimalSubvarieties.ZilberPinkHolds`. -/
theorem zilberPinkHolds_iff_without_atypFinite {A : Type} (X : Set A) (𝓕 : Set (A → ℂ))
    (SpecialSet : Set A → Prop) (R : A → A → Prop) (N : ℕ) :
    ZilberPinkHolds X 𝓕 SpecialSet R N ↔
      ((∀ p ∈ X, Subvariety X 𝓕 (hull R {p})) ∧ (∀ W, Closed X 𝓕 W → hull R W = W) ∧
        (∀ S, SpecialSet S → Subvariety X 𝓕 S) ∧ IsGreatest (chains X 𝓕 X) N ∧
        ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S) ∧
      OptFinite X 𝓕 SpecialSet := by
  unfold ZilberPinkHolds
  constructor
  · rintro ⟨hwd, hopt, _⟩
    exact ⟨hwd, hopt⟩
  · rintro ⟨hwd, hopt⟩
    exact ⟨hwd, hopt, optFinite_implies_atypFinite hwd.2.2.1 hwd.2.2.2.1 hwd.2.2.2.2 hopt⟩

end HabeggerPilaOptimalToAtypical

/-! ## Section 3: Pure/Mixed Encoding Bridge & Exact Collapse of `ZilberPinkConjectureStatement` -/

/-- Functional encoding of `PureShimura` automorphic forms as point predicates on `Fin n → ℝ`,
matching `PureShimura.Closed` verbatim with `OptimalSubvarieties.Closed`. -/
def pureFormsEncoding {n : ℕ} (L : PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) : Set ((Fin n → ℝ) → ℂ) :=
  {F | ∃ (k : ℕ) (f : PureShimura.FrameMatrix L J₀ → ℂ),
    PureShimura.IsForm L J₀ Γ k f ∧
      ∀ J, F J = 0 ↔ ∀ B, PureShimura.IsFrame L J₀ J B → f B = 0}

lemma pureShimura_closed_eq_optimal_closed {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) :
    PureShimura.Closed L J₀ Γ =
      OptimalSubvarieties.Closed (PureShimura.hermitianDomain L J₀) (pureFormsEncoding L J₀ Γ) := by
  classical
  funext W
  apply propext
  constructor
  · rintro ⟨T, hT, rfl⟩
    let enc : (PureShimura.FrameMatrix L J₀ → ℂ) → (Fin n → ℝ) → ℂ := fun f J =>
      if ∀ B, PureShimura.IsFrame L J₀ J B → f B = 0 then (0 : ℂ) else 1
    refine ⟨enc '' T, ?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      rcases hT f hf with ⟨k, hk⟩
      refine ⟨k, f, hk, fun J => ?_⟩
      dsimp only [enc]
      by_cases h : ∀ B, PureShimura.IsFrame L J₀ J B → f B = 0 <;> simp [h]
    · ext J
      refine and_congr_right fun _ => ⟨fun h F hF => ?_, fun h f hf B hB => ?_⟩
      · rcases hF with ⟨f, hf, rfl⟩
        simp [enc]
        exact h f hf
      · have h0 : enc f J = 0 := h (enc f) ⟨f, hf, rfl⟩
        dsimp only [enc] at h0
        by_cases hall : ∀ B', PureShimura.IsFrame L J₀ J B' → f B' = 0
        · exact hall B hB
        · simp [hall] at h0
  · rintro ⟨T', hT', rfl⟩
    let T : Set (PureShimura.FrameMatrix L J₀ → ℂ) :=
      {f | ∃ F ∈ T', ∃ k, PureShimura.IsForm L J₀ Γ k f ∧
        ∀ J, F J = 0 ↔ ∀ B, PureShimura.IsFrame L J₀ J B → f B = 0}
    refine ⟨T, ?_, ?_⟩
    · rintro f ⟨_, _, k, hk, _⟩
      exact ⟨k, hk⟩
    · ext J
      refine and_congr_right fun _ => ⟨fun h f hf B hB => ?_, fun h F hF => ?_⟩
      · rcases hf with ⟨F, hF, _, _, hiff⟩
        exact (hiff J).mp (h F hF) B hB
      · rcases hT' hF with ⟨k, f, hk, hiff⟩
        exact (hiff J).mpr (h f ⟨F, hF, k, hk, hiff⟩)

private lemma pureShimura_subvariety_eq {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) :
    PureShimura.Subvariety L J₀ Γ =
      OptimalSubvarieties.Subvariety (PureShimura.hermitianDomain L J₀) (pureFormsEncoding L J₀ Γ) := by
  funext W
  unfold PureShimura.Subvariety OptimalSubvarieties.Subvariety
  rw [pureShimura_closed_eq_optimal_closed]

private lemma pureShimura_chains_eq {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) :
    PureShimura.chains L J₀ Γ =
      OptimalSubvarieties.chains (PureShimura.hermitianDomain L J₀) (pureFormsEncoding L J₀ Γ) := by
  funext W
  unfold PureShimura.chains OptimalSubvarieties.chains
  simp only [pureShimura_subvariety_eq]

private lemma pureShimura_krullDimension_eq {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) :
    PureShimura.krullDimension L J₀ Γ =
      OptimalSubvarieties.krullDimension (PureShimura.hermitianDomain L J₀) (pureFormsEncoding L J₀ Γ) := by
  funext W
  unfold PureShimura.krullDimension OptimalSubvarieties.krullDimension
  rw [pureShimura_chains_eq]

private lemma pureShimura_defect_eq {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) :
    PureShimura.defect L J₀ Γ =
      OptimalSubvarieties.defect (PureShimura.hermitianDomain L J₀) (pureFormsEncoding L J₀ Γ)
        (PureShimura.Special L J₀ Γ) := by
  funext W
  unfold PureShimura.defect OptimalSubvarieties.defect
  rw [pureShimura_krullDimension_eq]

private lemma pureShimura_optimal_eq {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) :
    PureShimura.Optimal L J₀ Γ =
      OptimalSubvarieties.Optimal (PureShimura.hermitianDomain L J₀) (pureFormsEncoding L J₀ Γ)
        (PureShimura.Special L J₀ Γ) := by
  funext V W
  unfold PureShimura.Optimal OptimalSubvarieties.Optimal
  rw [pureShimura_subvariety_eq, pureShimura_defect_eq]

private lemma pureShimura_atypical_eq {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) :
    PureShimura.Atypical L J₀ Γ =
      OptimalSubvarieties.Atypical (PureShimura.hermitianDomain L J₀) (pureFormsEncoding L J₀ Γ)
        (PureShimura.Special L J₀ Γ) := by
  funext S V W
  unfold PureShimura.Atypical OptimalSubvarieties.Atypical
  rw [pureShimura_subvariety_eq, pureShimura_krullDimension_eq]

/-- Habegger–Pila optimal-to-atypical reduction for `PureShimura`. -/
theorem pureShimura_optFinite_implies_atypFinite {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hwd : PureShimura.WellDefined L J₀ Γ)
    (hopt : ∀ V, PureShimura.Subvariety L J₀ Γ V → {W | PureShimura.Optimal L J₀ Γ V W}.Finite) :
    PureShimura.AtypFinite L J₀ Γ := by
  unfold PureShimura.AtypFinite
  simp only [pureShimura_subvariety_eq, pureShimura_atypical_eq]
  have hSpecSub : ∀ S, PureShimura.Special L J₀ Γ S →
      OptimalSubvarieties.Subvariety (PureShimura.hermitianDomain L J₀)
        (pureFormsEncoding L J₀ Γ) S := by
    simpa only [← pureShimura_subvariety_eq] using hwd.2.1
  have hmax : IsGreatest
      (OptimalSubvarieties.chains (PureShimura.hermitianDomain L J₀) (pureFormsEncoding L J₀ Γ)
        (PureShimura.hermitianDomain L J₀))
      (PureShimura.complexDimension L J₀) := by
    simpa only [← pureShimura_chains_eq] using hwd.2.2.1
  have hLeast : ∀ W, OptimalSubvarieties.Subvariety (PureShimura.hermitianDomain L J₀)
        (pureFormsEncoding L J₀ Γ) W →
      ∃ S, IsLeast {S | PureShimura.Special L J₀ Γ S ∧ W ⊆ S} S := by
    simpa only [← pureShimura_subvariety_eq] using hwd.2.2.2
  have hOpt' : OptimalSubvarieties.OptFinite (PureShimura.hermitianDomain L J₀)
      (pureFormsEncoding L J₀ Γ) (PureShimura.Special L J₀ Γ) := by
    unfold OptimalSubvarieties.OptFinite
    simpa only [← pureShimura_subvariety_eq, ← pureShimura_optimal_eq] using hopt
  exact optFinite_implies_atypFinite hSpecSub hmax hLeast hOpt'

/-- Every qualitative pure Shimura datum `(L, J₀, Γ)` with `PureShimura.Arithmetic L J₀ Γ`
satisfies the quantitative bounds `PureShimuraBounds.Small L s` and `PureShimuraBounds.Index L J₀ Γ s`
for an explicit `s : ℕ`. -/
theorem exists_small_and_index_of_pure_arithmetic {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (harith : PureShimura.Arithmetic L J₀ Γ) :
    ∃ s : ℕ, PureShimuraBounds.Small L s ∧ PureShimuraBounds.Index L J₀ Γ s := by
  rcases harith with ⟨hAut, T, hT_fin, hT_cov⟩
  let s_c : ℕ := Finset.univ.sup (fun p : Fin n × Fin n × Fin n => (L.c p.1 p.2.1 p.2.2).natAbs)
  let T_fin : Finset (GL (Fin n) ℤ) := hT_fin.toFinset
  let s : ℕ := max (max n s_c) T_fin.card
  refine ⟨s, ⟨?_, ?_⟩, ⟨hAut, T_fin, le_max_right _ _, ?_⟩⟩
  · exact le_trans (le_max_left n s_c) (le_max_left _ _)
  · intro i j k
    have hle_sc : (L.c i j k).natAbs ≤ s_c :=
      Finset.le_sup (f := fun p : Fin n × Fin n × Fin n => (L.c p.1 p.2.1 p.2.2).natAbs)
        (Finset.mem_univ (i, j, k))
    have hle_s : (L.c i j k).natAbs ≤ s :=
      le_trans hle_sc (le_trans (le_max_right n s_c) (le_max_left _ _))
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hle_s
  · intro γ hγ
    rcases hT_cov γ hγ with ⟨t, ht, hmem⟩
    exact ⟨t, hT_fin.mem_toFinset.mpr ht, hmem⟩

private lemma heightAtMost_mono {n s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) {x : Fin n → ℚ}
    (hx : MixedShimuraBounds.HeightAtMost s₁ x) :
    MixedShimuraBounds.HeightAtMost s₂ x :=
  fun i => ⟨le_trans (hx i).1 hle, le_trans (hx i).2 hle⟩

private def ratVecHeight {n : ℕ} (x : Fin n → ℚ) : ℕ :=
  Finset.univ.sup (fun i : Fin n => max (x i).num.natAbs (x i).den)

private lemma heightAtMost_ratVecHeight {n : ℕ} (x : Fin n → ℚ) :
    MixedShimuraBounds.HeightAtMost (ratVecHeight x) x := by
  intro i
  have hle : max (x i).num.natAbs (x i).den ≤ ratVecHeight x :=
    Finset.le_sup (f := fun j : Fin n => max (x j).num.natAbs (x j).den) (Finset.mem_univ i)
  exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

/-- Every qualitative mixed Shimura datum `(D, μ₀, Γ)` with `MixedShimura.Arithmetic D μ₀ Γ`
satisfies `MixedShimuraBounds.Small D s` and `MixedShimuraBounds.Index D μ₀ Γ s` for some `s : ℕ`. -/
theorem exists_small_and_index_of_mixed_arithmetic {n : ℕ} (D : MixedShimura.Datum n)
    (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (harith : MixedShimura.Arithmetic D μ₀ Γ) :
    ∃ s : ℕ, MixedShimuraBounds.Small D s ∧ MixedShimuraBounds.Index D μ₀ Γ s := by
  rcases harith with ⟨hAut, T, hT_fin, hT_cov⟩
  rcases IsNoetherian.noetherian D.u with ⟨B, hB⟩
  let s_c : ℕ := Finset.univ.sup (fun p : Fin n × Fin n × Fin n => (D.L.c p.1 p.2.1 p.2.2).natAbs)
  let s_w : ℕ := ratVecHeight D.w
  let s_u : ℕ := B.sup ratVecHeight
  let T_fin : Finset (GL (Fin n) ℤ) := hT_fin.toFinset
  let s : ℕ := max (max (max n s_c) (max s_w s_u)) T_fin.card
  have hn_le : n ≤ s :=
    le_trans (le_max_left n s_c) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hsc_le : s_c ≤ s :=
    le_trans (le_max_right n s_c) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hsw_le : s_w ≤ s :=
    le_trans (le_max_left s_w s_u) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hsu_le : s_u ≤ s :=
    le_trans (le_max_right s_w s_u) (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨s, ⟨hn_le, ?_, ?_, ?_⟩, ⟨hAut, T_fin, le_max_right _ _, ?_⟩⟩
  · intro i j k
    have hle_sc : (D.L.c i j k).natAbs ≤ s_c :=
      Finset.le_sup (f := fun p : Fin n × Fin n × Fin n => (D.L.c p.1 p.2.1 p.2.2).natAbs)
        (Finset.mem_univ (i, j, k))
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (le_trans hle_sc hsc_le)
  · exact heightAtMost_mono hsw_le (heightAtMost_ratVecHeight D.w)
  · conv_lhs => rw [← hB]
    refine Submodule.span_mono ?_
    intro b hb
    have hb_u : b ∈ D.u := by
      rw [← hB]
      exact Submodule.subset_span hb
    have hb_ht : ratVecHeight b ≤ s_u := Finset.le_sup (f := ratVecHeight) hb
    exact ⟨hb_u, heightAtMost_mono (le_trans hb_ht hsu_le) (heightAtMost_ratVecHeight b)⟩
  · intro γ hγ
    rcases hT_cov γ hγ with ⟨t, ht, hmem⟩
    exact ⟨t, hT_fin.mem_toFinset.mpr ht, hmem⟩

/-- Structural well-definedness part of `MixedShimura.ZilberPink` (without `OptFinite` or `AtypFinite`). -/
def MixedShimuraWellDefinedOnly : Prop :=
  ∀ (n : ℕ) (D : MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
    μ₀ ∈ MixedShimura.periodPoints D → MixedShimura.Arithmetic D μ₀ Γ →
      let X := MixedShimura.hermitianDomain D μ₀
      let 𝓕 := MixedShimura.forms D μ₀ Γ
      let SpecialSet := MixedShimura.Special D μ₀ Γ
      let R := MixedShimura.OrbitEquivalent D Γ
      let N := MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u
      (∀ p ∈ X, OptimalSubvarieties.Subvariety X 𝓕 (OptimalSubvarieties.hull R {p})) ∧
      (∀ W, OptimalSubvarieties.Closed X 𝓕 W → OptimalSubvarieties.hull R W = W) ∧
      (∀ S, SpecialSet S → OptimalSubvarieties.Subvariety X 𝓕 S) ∧
      IsGreatest (OptimalSubvarieties.chains X 𝓕 X) N ∧
      (∀ W, OptimalSubvarieties.Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S)

/-- Structural well-definedness part of `PureShimura.ZilberPink` (without `OptFinite` or `AtypFinite`). -/
def PureShimuraWellDefinedOnly : Prop :=
  ∀ (n : ℕ) (L : PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ PureShimura.periodPoints L → PureShimura.Arithmetic L J₀ Γ →
      PureShimura.WellDefined L J₀ Γ

/-- **Exact Non-Weakening Collapse of `ZilberPinkConjectureStatement`**:
`ZilberPinkConjectureStatement` (including all four qualitative pure and mixed `OptFinite` and
`AtypFinite` conjuncts) is strictly equivalent (`↔`) to structural `WellDefined`ness plus
`PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound`. -/
theorem zilberPinkConjectureStatement_iff_wellDefined_and_effectiveBounds :
    ZilberPinkConjectureStatement ↔
      PureShimuraWellDefinedOnly ∧ MixedShimuraWellDefinedOnly ∧
        PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound := by
  unfold ZilberPinkConjectureStatement PureShimura.ZilberPink MixedShimura.ZilberPink
    PureShimuraWellDefinedOnly MixedShimuraWellDefinedOnly
  constructor
  · rintro ⟨hpure, hmixed, heff_p, heff_m⟩
    refine ⟨fun n L J₀ Γ hJ ha => (hpure n L J₀ Γ hJ ha).1,
      fun n D μ₀ Γ hμ ha => (hmixed n D μ₀ Γ hμ ha).1, heff_p, heff_m⟩
  · rintro ⟨hwd_p, hwd_m, heff_p, heff_m⟩
    refine ⟨?_, ?_, heff_p, heff_m⟩
    · intro n L J₀ Γ hJ ha
      have hwd := hwd_p n L J₀ Γ hJ ha
      rcases exists_small_and_index_of_pure_arithmetic L J₀ Γ ha with ⟨s, hsm, hind⟩
      have hopt_bnd := heff_p n L J₀ Γ s hJ hsm hind
      have hopt : ∀ V, PureShimura.Subvariety L J₀ Γ V →
          {W | PureShimura.Optimal L J₀ Γ V W}.Finite := by
        intro V hV
        rcases hopt_bnd V hV.1 with ⟨⟨δ, hδ⟩, hall⟩
        exact (hall δ hδ).1
      exact ⟨hwd, hopt, pureShimura_optFinite_implies_atypFinite L J₀ Γ hwd hopt⟩
    · intro n D μ₀ Γ hμ ha
      have hwd := hwd_m n D μ₀ Γ hμ ha
      rcases exists_small_and_index_of_mixed_arithmetic D μ₀ Γ ha with ⟨s, hsm, hind⟩
      have hopt_bnd := heff_m n D μ₀ Γ s hμ hsm hind
      have hopt : OptimalSubvarieties.OptFinite (MixedShimura.hermitianDomain D μ₀)
          (MixedShimura.forms D μ₀ Γ) (MixedShimura.Special D μ₀ Γ) := by
        intro V hV
        rcases hopt_bnd V hV.1 with ⟨⟨δ, hδ⟩, hall⟩
        exact (hall δ hδ).1
      exact (zilberPinkHolds_iff_without_atypFinite _ _ _ _ _).mpr ⟨hwd, hopt⟩

/-! ## Section 4: Cartan Involution, Killing Semisimplicity, Abelian Obstruction, & `ZilberPinkHeights` -/

/-- Cartan involution identity on `PureShimura.periodPoints`: `(ad J)³ = -(ad J)` forces
`1 + 2 (ad J)²` to be a square-1 involution (`(1 + 2 (ad J)²)² = 1`). -/
theorem adjoint_sq_involution_of_periodPoint {n : ℕ} (L : PureShimura.LieLattice n)
    {J : Fin n → ℝ} (hJ : J ∈ PureShimura.periodPoints L) :
    (1 + (2 : ℝ) • PureShimura.adjointMatrix L ℝ J ^ 2) ^ 2 = 1 := by
  set A : Matrix (Fin n) (Fin n) ℝ := PureShimura.adjointMatrix L ℝ J
  have hA3 : A ^ 3 = -A := hJ.1
  have hA4 : A ^ 4 = -(A ^ 2) := by
    calc A ^ 4 = A ^ 3 * A := by rw [pow_succ]
      _ = (-A) * A := by rw [hA3]
      _ = -(A ^ 2) := by rw [neg_mul, sq]
  calc (1 + (2 : ℝ) • A ^ 2) ^ 2
      = (1 + (2 : ℝ) • A ^ 2) * (1 + (2 : ℝ) • A ^ 2) := sq _
    _ = 1 + (4 : ℝ) • A ^ 2 + (4 : ℝ) • A ^ 4 := by
        rw [mul_add, add_mul, add_mul, mul_one, mul_one, one_mul,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
        have h22 : (2 : ℝ) * 2 = 4 := by norm_num
        have hA22 : A ^ 2 * A ^ 2 = A ^ 4 := by
          rw [← pow_add]
        rw [h22, hA22, ← add_assoc, add_assoc 1 ((2 : ℝ) • A ^ 2) ((2 : ℝ) • A ^ 2), ← add_smul]
        norm_num
    _ = 1 := by
        rw [hA4, smul_neg, add_neg_cancel_right]

/-- Cartan semisimplicity criterion for pure Shimura varieties: if `PureShimura.periodPoints L`
is nonempty (`J ∈ periodPoints L`), then the real Killing form `killingMatrix L ℝ` is
nondegenerate (`det ≠ 0`). -/
theorem killingMatrix_det_ne_zero_of_periodPoint {n : ℕ} (L : PureShimura.LieLattice n)
    {J : Fin n → ℝ} (hJ : J ∈ PureShimura.periodPoints L) :
    (PureShimura.killingMatrix L ℝ).det ≠ 0 := by
  set A : Matrix (Fin n) (Fin n) ℝ := PureShimura.adjointMatrix L ℝ J
  set K : Matrix (Fin n) (Fin n) ℝ := PureShimura.killingMatrix L ℝ
  have hpos : (-(K * (1 + (2 : ℝ) • A ^ 2))).PosDef := hJ.2
  have hdet_pos : 0 < (-(K * (1 + (2 : ℝ) • A ^ 2))).det := hpos.det_pos
  have hdet_ne : (-(K * (1 + (2 : ℝ) • A ^ 2))).det ≠ 0 := ne_of_gt hdet_pos
  rw [← Matrix.neg_mul, Matrix.det_mul] at hdet_ne
  have hnegK_ne : (-K).det ≠ 0 := left_ne_zero_of_mul hdet_ne
  intro hK0
  rw [Matrix.det_neg, hK0, mul_zero] at hnegK_ne
  exact hnegK_ne rfl

/-- Rational Killing nondegeneracy: if `PureShimura.periodPoints L` is nonempty, then
`(killingMatrix L ℚ).det ≠ 0`. -/
theorem killingMatrix_rat_det_ne_zero_of_periodPoint {n : ℕ} (L : PureShimura.LieLattice n)
    {J : Fin n → ℝ} (hJ : J ∈ PureShimura.periodPoints L) :
    (PureShimura.killingMatrix L ℚ).det ≠ 0 := by
  have hreal := killingMatrix_det_ne_zero_of_periodPoint L hJ
  have hmap : RingHom.mapMatrix (Rat.castHom ℝ) (PureShimura.killingMatrix L ℚ) =
      PureShimura.killingMatrix L ℝ := by
    ext i j
    simp [PureShimura.killingMatrix]
  intro h0
  apply hreal
  rw [← hmap, ← RingHom.map_det, h0, map_zero]

/-- Abelian Lie-lattice obstruction to pure Shimura varieties: if `1 ≤ n` and `L.c = 0`, then
`PureShimura.periodPoints L = ∅` (forcing positive-dimensional tori/unipotent factors into
`MixedShimura`). -/
theorem periodPoints_empty_of_abelian_lieLattice {n : ℕ} (hn : 1 ≤ n)
    (L : PureShimura.LieLattice n) (hab : ∀ i, L.c i = 0) :
    PureShimura.periodPoints L = ∅ := by
  ext J
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hJ
  have hdet := killingMatrix_det_ne_zero_of_periodPoint L hJ
  have hK0 : PureShimura.killingMatrix L ℝ = 0 := by
    ext i j
    simp [PureShimura.killingMatrix, hab]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  rw [hK0, Matrix.det_zero] at hdet
  exact hdet rfl

/-- Seed-model reduction in `ZilberPinkHeights`: `AnyModelBounds` together with the existence of
a level-`s` seed `ProjectiveModel` implies `ModelHeights`. -/
theorem anyModelBounds_and_seed_imply_modelHeights
    (hany : PureShimuraBounds.AnyModelBounds)
    (hseed : PureShimuraBounds.ForAllData fun {_} L J₀ M s =>
      ∀ Γ, PureShimuraBounds.Index L J₀ Γ s →
        ∃ (r : ℕ) (θ : Fin r → PureShimura.FrameMatrix L J₀ → ℂ) (ζ : ℂ),
          PureShimuraBounds.ProjectiveModel L J₀ θ
            (Γ ⊓ PureShimuraBounds.congruenceSubgroup L J₀ M) s ζ) :
    PureShimuraBounds.ModelHeights := by
  dsimp only [PureShimuraBounds.ModelHeights, PureShimuraBounds.AnyModelBounds,
    PureShimuraBounds.ForAllData] at hany hseed ⊢
  intro n L J₀ M s hJ hsm hM0 hM3 hMs Γ hind
  rcases hseed n L J₀ M s hJ hsm hM0 hM3 hMs Γ hind with ⟨r, θ, ζ, hproj⟩
  rcases hany n L J₀ M s hJ hsm hM0 hM3 hMs Γ hind r θ ζ hproj with ⟨ξ, hξ_proj, hmb, hoh⟩
  exact ⟨r, θ, ξ, hξ_proj, hmb, hoh⟩

end TruthMines.ErdosSzemerediAndZilberPink
