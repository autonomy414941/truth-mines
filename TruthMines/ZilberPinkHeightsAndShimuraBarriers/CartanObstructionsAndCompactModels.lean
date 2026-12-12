import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.Ackermann
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Connected.Basic

/-!
# Zilber–Pink Heights and Pure Shimura Domains: Cartan Obstructions, Low-Dimension Empty-Domain Collapse, and Compact Projective Models

This module formalizes the Pure Shimura definitions of Levent Alpöge's open statements
`ZilberPinkHeights.lean` and `ZilberPinkConjecture.lean` verbatim and proves three unconditional
structural theorems:

1. **Cartan Killing-Kernel Obstruction & Complete Low-Dimensional Collapse (`n ≤ 2`)**:
   - Every nonzero kernel vector `killingMatrix L ℝ *ᵥ z = 0` forces `periodPoints L = ∅`
     (`periodPoints_empty_of_killingMatrix_ker`), so Cartan non-degeneracy of the Killing form is
     necessary for any period domain to exist.
   - Every 1-dimensional and 2-dimensional integral Lie lattice (`L : LieLattice 1` and
     `L : LieLattice 2`) has a nontrivial real Killing kernel, whence `periodPoints L = ∅`
     unconditionally (`periodPoints_fin_one_empty`, `periodPoints_fin_two_empty`). Consequently,
     every `n ≤ 2` slice of `PureShimuraBounds.ModelHeights`, `PureShimuraBounds.AnyModelBounds`,
     `PureShimura.ZilberPink`, and `PureShimuraBounds.EffectiveBound` holds unconditionally.

2. **Arbitrary-Dimension Compact Lie-Lattice Collapse**:
   - Whenever `(-killingMatrix L ℝ).PosDef` holds (the Cartan compactness criterion, realized in
     particular for `n = 0` and for the explicit non-abelian 3D cross-product lattice
     `so3LieLattice : LieLattice 3`), any `J ∈ periodPoints L` satisfies `adjointMatrix L ℝ J = 0`
     and `(adjointMatrix L ℝ J * adjointMatrix L ℝ J).trace = J ⬝ᵥ killingMatrix L ℝ *ᵥ J = 0`,
     collapsing `periodPoints L = {0}`, `hermitianDomain L J₀ = {0}`, and
     `complexDimension L J₀ = 0` (`periodPoints_eq_singleton_zero_of_neg_killing_posDef`).

3. **Explicit Projective Model & Unconditional Settlement on All Compact Lie Lattices**:
   - For every compact Lie lattice `L : LieLattice n` (`(-killingMatrix L ℝ).PosDef`), the explicit
     1-coordinate constant projective model (`r = 1`, `θ = 1`, `ζ = 0`) satisfies
     `ProjectiveModel`, `ModelBound`, and `OptimalHeights`, unconditionally settling the compact
     locus of `ZilberPinkHeights.PureShimuraBounds.ModelHeights`,
     `ZilberPinkConjecture.PureShimura.ZilberPink`, and
     `ZilberPinkConjecture.PureShimuraBounds.EffectiveBound` (non-vacuously on `so3LieLattice`
     across all `0 < M ≤ s` with `3 ∣ M`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace TruthMines.ZilberPinkHeightsAndShimuraBarriers

/-! ## Verbatim Pure Shimura Definitions (`ZilberPinkHeights.lean` & `ZilberPinkConjecture.lean`) -/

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
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ), StrictMono c ∧
    ∀ i, Subvariety L J₀ Γ (c i) ∧ c i ⊆ W}

def krullDimension (W : Set (Fin n → ℝ)) : ℕ := sSup (chains L J₀ Γ W)

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ hermitianDomain L J₀ |
    J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def Special (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix L ℚ x *ᵥ y ∈ U) ∧
    (domain L J₀ U).Nonempty ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}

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
  ∀ S V, Special L J₀ Γ S → Subvariety L J₀ Γ V → V ⊆ S → ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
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

/-! ## Verbatim Pure Shimura Bounds (`ZilberPinkHeights.lean` & `ZilberPinkConjecture.lean`) -/

namespace PureShimuraBounds

open PureShimura MvPolynomial

def iteratedTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iteratedTower k x

section BaseBounds

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def Index (s : ℕ) : Prop := (∀ γ ∈ Γ, IsAut L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, IsAut L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def Comp (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => Subvariety L J₀ Γ Y ∧ Y ⊆ Z) W

def congruenceSubgroup (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | IsAut L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop :=
  P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

def cone (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IsFrame L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def CutOutOverField (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ),
    (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ hermitianDomain L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone L J₀ θ {J}, eval x P = 0}

def FinitelyGeneratedOfDegree (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧
      K₀.restrictScalars ℚ = K

def ComplexityAtMost (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (adjointMatrix L ℚ x) y ∈ U) ∧
      S = {J | ∃ γ ∈ Γ, ∃ J' ∈ domain L J₀ U, J = arithmeticAction γ J'}

def FewOptimal (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | Optimal L J₀ Γ V W}.Finite ∧ ({W | Optimal L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal L J₀ Γ V W → (∃ Z, CutOutOverField L J₀ θ K ω Z ∧ Comp L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost L J₀ Γ ω' S

def ackermannBound (s : ℕ) : ℕ := ack 20 (s + 9)

def towerBound (n κ δ e : ℕ) : ℕ := iteratedTower (n ^ 2 + 99) (δ + e + κ)

def ForAllData (P : ∀ {n : ℕ} (_ : LieLattice n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (M s : ℕ),
    J₀ ∈ periodPoints L → Small L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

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

end BaseBounds

section IntegerCutOut

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ, (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, SizeAtMost b P) ∧
      S = {J ∈ hermitianDomain L J₀ | ∀ P ∈ 𝓔, ∀ x ∈ cone L J₀ θ {J},
        aeval (fun o => o.elim η x) P = 0}

end IntegerCutOut

section Models

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)
  (Γ : Subgroup (GL (Fin n) ℤ))

structure ProjectiveModel (R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm L J₀ Γ k (θ i)) ∧
    ∀ j f, IsForm L J₀ Γ (k * j) f → ∀ x ∈ cone L J₀ θ (hermitianDomain L J₀),
      ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
        P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
          ∀ J B, IsFrame L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ cone L J₀ θ (hermitianDomain L J₀)
  sep : ∀ J ∈ hermitianDomain L J₀, ∀ J' ∈ hermitianDomain L J₀,
    cone L J₀ θ {J} = cone L J₀ θ {J'} → ∃ γ ∈ Γ, J' = arithmeticAction γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost R P) ∧
    cone L J₀ θ (hermitianDomain L J₀) =
      {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧
        ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def ModelBound (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ V, Closed L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ),
      FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ CutOutOverField L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ),
      0 < e → FinitelyGeneratedOfDegree D K → ζ ∈ K → CutOutOverField L J₀ θ K δ V →
        FewOptimal L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def OptimalHeights (c : ℕ → ℕ) : Prop :=
  ∀ V, Closed L J₀ Γ V → ∀ b, CutOutOverIntegers L J₀ θ b V →
    {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ c b ∧
    ∀ W, Optimal L J₀ Γ V W → CutOutOverIntegers L J₀ θ (c b) W ∧
      (krullDimension L J₀ Γ W = 0 → ∀ x ∈ cone L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost (c b) P ∧
          aeval (fun _ => x i / x j) P = 0)

end Models

def ModelHeights : Prop :=
  ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s →
    ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
      ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ζ ∧
      ModelBound L J₀ θ Γ ζ
        (towerBound n (ackermannBound (ackermannBound s)))
        (ackermannBound (ackermannBound s)) ∧
      OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

def AnyModelBounds : Prop :=
  ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s →
    ∀ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ) ζ,
      ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) s ζ →
        ∃ ξ, ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ξ ∧
          ModelBound L J₀ θ Γ ξ
            (towerBound n (ackermannBound (ackermannBound s)))
            (ackermannBound (ackermannBound s)) ∧
          OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds

/-! ## Section 1: Lie-Algebraic Identities, Cartan Killing-Kernel Obstruction, and `n ≤ 2` Settlement -/

section CartanObstruction

open Matrix PureShimura

/-- The Killing matrix of any `LieLattice n` over any commutative ring `R` is symmetric. -/
theorem killingMatrix_transpose {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] :
    (killingMatrix L R)ᵀ = killingMatrix L R := by
  ext i j
  simp only [killingMatrix, transpose_apply, of_apply]
  rw [Matrix.trace_mul_comm]

@[simp]
theorem adjointMatrix_zero {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] :
    adjointMatrix L R 0 = 0 := by
  simp [adjointMatrix]

theorem adjointMatrix_add {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R]
    (x y : Fin n → R) :
    adjointMatrix L R (x + y) = adjointMatrix L R x + adjointMatrix L R y := by
  simp [adjointMatrix, add_smul, Finset.sum_add_distrib]

theorem adjointMatrix_neg {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R]
    (x : Fin n → R) :
    adjointMatrix L R (-x) = -adjointMatrix L R x := by
  simp [adjointMatrix, neg_smul, Finset.sum_neg_distrib]

theorem adjointMatrix_smul {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R]
    (r : R) (x : Fin n → R) :
    adjointMatrix L R (r • x) = r • adjointMatrix L R x := by
  simp [adjointMatrix, mul_smul, Finset.smul_sum]

/-- Bilinear trace identity: `trace(ad(x) * ad(y)) = x ⬝ᵥ (killingMatrix *ᵥ y)`. -/
theorem trace_adjointMatrix_mul {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R]
    (x y : Fin n → R) :
    (adjointMatrix L R x * adjointMatrix L R y).trace =
      x ⬝ᵥ (killingMatrix L R *ᵥ y) := by
  have hcast : ∀ i j : Fin n,
      (((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace) =
        (((L.c i * L.c j).trace : ℤ) : R) := by
    intro i j
    have hmap :
        (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) =
          (L.c i * L.c j).map (Int.castRingHom R) := by
      ext a b
      simp [Matrix.mul_apply]
    rw [hmap]
    simp [Matrix.trace]
  simp only [adjointMatrix, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, trace_sum, trace_smul, smul_eq_mul, dotProduct, mulVec, killingMatrix,
    of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcast i j]
  ring

theorem adjointMatrix_apply {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R]
    (x : Fin n → R) (a b : Fin n) :
    adjointMatrix L R x a b = ∑ i, x i * (L.c i a b : R) := by
  simp [adjointMatrix, Matrix.sum_apply]

/-- Skew-symmetry of the adjoint action: `ad(x) y + ad(y) x = 0`. -/
theorem adjointMatrix_mulVec_add_swap {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R]
    (x y : Fin n → R) :
    adjointMatrix L R x *ᵥ y + adjointMatrix L R y *ᵥ x = 0 := by
  ext k
  simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, adjointMatrix_apply]
  have h1 :
      (∑ j, (∑ i, x i * (L.c i k j : R)) * y j) =
        ∑ i, ∑ j, x i * y j * (L.c i k j : R) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 :
      (∑ j, (∑ i, y i * (L.c i k j : R)) * x j) =
        ∑ i, ∑ j, x i * y j * (L.c j k i : R) := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have halt : (L.c i k j : R) = -(L.c j k i : R) := by
    rw [L.alt i j k, Int.cast_neg]
  rw [halt]
  ring

/-- Jacobi commutator identity for `adjointMatrix`: `[ad(x), ad(y)] = ad(ad(x) y)`. -/
theorem adjointMatrix_commutator {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R]
    (x y : Fin n → R) :
    adjointMatrix L R x * adjointMatrix L R y -
      adjointMatrix L R y * adjointMatrix L R x =
      adjointMatrix L R (adjointMatrix L R x *ᵥ y) := by
  have hjac : ∀ i j : Fin n,
      (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
        ∑ k, (L.c i k j : R) • (L.c k).map (Int.cast : ℤ → R) := by
    intro i j
    ext a b
    have h0 := congr_arg (fun M : Matrix (Fin n) (Fin n) ℤ => M a b) (L.jac i j)
    have h1 :
        ((L.c i * L.c j - L.c j * L.c i) a b : R) =
          (((∑ k, L.c i k j • L.c k) a b : ℤ) : R) :=
      congr_arg (Int.cast : ℤ → R) h0
    have hl :
        ((L.c i * L.c j - L.c j * L.c i) a b : R) =
          ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
            (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) a b := by
      simp [Matrix.mul_apply]
    have hr :
        (((∑ k, L.c i k j • L.c k) a b : ℤ) : R) =
          (∑ k, (L.c i k j : R) • (L.c k).map (Int.cast : ℤ → R)) a b := by
      rw [Matrix.sum_apply, Matrix.sum_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.smul_apply]
    rw [← hl, h1, hr]
  have hprod :
      adjointMatrix L R x * adjointMatrix L R y =
        ∑ i, ∑ j, (x i * y j) •
          ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) := by
    simp only [adjointMatrix, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (y j) (x i)]
  have hprod' :
      adjointMatrix L R y * adjointMatrix L R x =
        ∑ i, ∑ j, (x i * y j) •
          ((L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    simp only [adjointMatrix, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.smul_sum, smul_smul]
  rw [hprod, hprod', ← Finset.sum_sub_distrib]
  have hsub :
      (∑ i, (∑ j, (x i * y j) •
          ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) -
        ∑ j, (x i * y j) •
          ((L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)))) =
      ∑ i, ∑ j, (x i * y j) •
        (∑ k, (L.c i k j : R) • (L.c k).map (Int.cast : ℤ → R)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_sub, hjac i j]
  rw [hsub]
  have hrhs :
      adjointMatrix L R (adjointMatrix L R x *ᵥ y) =
        ∑ k, (∑ j, (∑ i, x i * (L.c i k j : R)) * y j) • (L.c k).map (Int.cast : ℤ → R) := by
    change ∑ k, (adjointMatrix L R x *ᵥ y) k • (L.c k).map (Int.cast : ℤ → R) = _
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mulVec, dotProduct, adjointMatrix_apply]
  rw [hrhs]
  simp only [Finset.smul_sum, smul_smul]
  calc
    (∑ i, ∑ j, ∑ k, (x i * y j * (L.c i k j : R)) • (L.c k).map (Int.cast : ℤ → R))
        = ∑ i, ∑ k, ∑ j, (x i * y j * (L.c i k j : R)) • (L.c k).map (Int.cast : ℤ → R) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (x i * y j * (L.c i k j : R)) • (L.c k).map (Int.cast : ℤ → R) :=
          Finset.sum_comm
    _ = ∑ k, (∑ j, (∑ i, x i * (L.c i k j : R)) * y j) • (L.c k).map (Int.cast : ℤ → R) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm, Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => by congr 1; ring

/-- Cartan Killing-kernel obstruction: if `killingMatrix L ℝ` has a nonzero real kernel vector `z`,
then `periodPoints L = ∅`. In particular, non-semisimple Lie lattices admit no Pure Shimura period
points. -/
theorem periodPoints_empty_of_killingMatrix_ker {n : ℕ} (L : LieLattice n)
    (hker : ∃ z : Fin n → ℝ, z ≠ 0 ∧ killingMatrix L ℝ *ᵥ z = 0) :
    periodPoints L = ∅ := by
  rcases hker with ⟨z, hz, hKz⟩
  ext J
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hJ
  have hpos := hJ.2.dotProduct_mulVec_pos hz
  have hzero :
      star z ⬝ᵥ (-(killingMatrix L ℝ * (1 + (2 : ℝ) • adjointMatrix L ℝ J ^ 2)) *ᵥ z) = 0 := by
    have hvec :
        -(killingMatrix L ℝ * (1 + (2 : ℝ) • adjointMatrix L ℝ J ^ 2)) *ᵥ z =
          -(killingMatrix L ℝ *ᵥ ((1 + (2 : ℝ) • adjointMatrix L ℝ J ^ 2) *ᵥ z)) := by
      rw [neg_mulVec, mulVec_mulVec]
    rw [hvec, dotProduct_neg, star_trivial, dotProduct_mulVec,
      ← mulVec_transpose, killingMatrix_transpose, hKz, zero_dotProduct, neg_zero]
  linarith

/-- Every 1-dimensional integral Lie lattice is abelian (`L.c 0 = 0`) and has empty
`periodPoints`. -/
theorem periodPoints_fin_one_empty (L : LieLattice 1) :
    periodPoints L = ∅ := by
  apply periodPoints_empty_of_killingMatrix_ker
  refine ⟨fun _ => (1 : ℝ), ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · ext i
    fin_cases i
    have hc0 : L.c 0 0 0 = 0 := by
      have h := L.alt 0 0 0
      omega
    have hmat : L.c 0 = 0 := by
      ext a b
      fin_cases a
      fin_cases b
      exact hc0
    simp [killingMatrix, mulVec, dotProduct, hmat]

/-- Every 2-dimensional integral Lie lattice is solvable with singular Killing matrix
`!![b^2, -a*b; -a*b, a^2]`, hence unconditionally has `periodPoints L = ∅`. -/
theorem killingMatrix_fin_two_has_nontrivial_ker (L : LieLattice 2) :
    ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ killingMatrix L ℝ *ᵥ z = 0 := by
  have hc000 : L.c 0 0 0 = 0 := by have := L.alt 0 0 0; omega
  have hc010 : L.c 0 1 0 = 0 := by have := L.alt 0 0 1; omega
  have hc101 : L.c 1 0 1 = 0 := by have := L.alt 1 1 0; omega
  have hc111 : L.c 1 1 1 = 0 := by have := L.alt 1 1 1; omega
  have hc100 : L.c 1 0 0 = -L.c 0 0 1 := by have := L.alt 0 1 0; omega
  have hc110 : L.c 1 1 0 = -L.c 0 1 1 := by have := L.alt 0 1 1; omega
  set a : ℝ := (L.c 0 0 1 : ℝ)
  set b : ℝ := (L.c 0 1 1 : ℝ)
  have hK00 : killingMatrix L ℝ 0 0 = b ^ 2 := by
    simp [killingMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      hc000, hc010, b, sq]
  have hK01 : killingMatrix L ℝ 0 1 = -(a * b) := by
    simp [killingMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      hc000, hc010, hc101, hc111, hc100, hc110, a, b]
  have hK10 : killingMatrix L ℝ 1 0 = -(a * b) := by
    rw [← killingMatrix_transpose L ℝ]
    simpa using hK01
  have hK11 : killingMatrix L ℝ 1 1 = a ^ 2 := by
    simp [killingMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      hc101, hc111, hc100, hc110, a, sq]
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h
      have h0 := congr_fun h 0
      norm_num at h0
    · ext i
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_two, hK00, hK01, hK10, hK11, hab.1, hab.2]
  · refine ⟨![a, b], ?_, ?_⟩
    · intro h
      apply hab
      exact ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩
    · ext i
      fin_cases i <;>
        · simp [mulVec, dotProduct, Fin.sum_univ_two, hK00, hK01, hK10, hK11]
          ring

/-- Every 2-dimensional integral Lie lattice unconditionally has `periodPoints L = ∅`. -/
theorem periodPoints_fin_two_empty (L : LieLattice 2) :
    periodPoints L = ∅ :=
  periodPoints_empty_of_killingMatrix_ker L (killingMatrix_fin_two_has_nontrivial_ker L)

end CartanObstruction

/-! ## Section 2: Compact Lie-Lattice Collapse, Explicit `so(3, ℤ)` Witness, and Projective Model Settlement -/

section CompactModels

open Matrix Complex MvPolynomial PureShimura PureShimuraBounds

/-- Every 0-dimensional Lie lattice satisfies `(-killingMatrix L ℝ).PosDef`. -/
theorem neg_killingMatrix_fin_zero_posDef (L : LieLattice 0) :
    (-killingMatrix L ℝ).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j
    exact Fin.elim0 i
  · intro x hx
    exfalso
    apply hx
    ext i
    exact Fin.elim0 i

/-- Whenever `(-killingMatrix L ℝ).PosDef`, the origin `0` is a Pure Shimura period point. -/
theorem zero_mem_periodPoints_of_neg_killing_posDef {n : ℕ} (L : LieLattice n)
    (hK : (-killingMatrix L ℝ).PosDef) :
    (0 : Fin n → ℝ) ∈ periodPoints L := by
  refine ⟨?_, ?_⟩
  · simp [adjointMatrix_zero]
  · simpa [adjointMatrix_zero] using hK

/-- Arbitrary-dimension compact Lie-lattice collapse: whenever `(-killingMatrix L ℝ).PosDef`,
every `J ∈ periodPoints L` satisfies `adjointMatrix L ℝ J = 0` and `J = 0`, so
`periodPoints L = {0}`. -/
theorem periodPoints_eq_singleton_zero_of_neg_killing_posDef {n : ℕ} (L : LieLattice n)
    (hK : (-killingMatrix L ℝ).PosDef) :
    periodPoints L = {0} := by
  ext J
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hJ => ?_, fun hJ => hJ ▸ zero_mem_periodPoints_of_neg_killing_posDef L hK⟩
  set A : Matrix (Fin n) (Fin n) ℝ := adjointMatrix L ℝ J
  have hAzero : A = 0 := by
    have hAv : ∀ v : Fin n → ℝ, A *ᵥ v = 0 := by
      intro v
      by_contra hw
      set w : Fin n → ℝ := A *ᵥ v
      have hA2w : A ^ 2 *ᵥ w = -w := by
        calc
          A ^ 2 *ᵥ w = (A ^ 2 * A) *ᵥ v := by rw [mulVec_mulVec]
          _ = A ^ 3 *ᵥ v := by rw [← pow_succ]
          _ = (-A) *ᵥ v := by rw [hJ.1]
          _ = -w := by rw [neg_mulVec]
      have hBw : (1 + (2 : ℝ) • A ^ 2) *ᵥ w = -w := by
        rw [add_mulVec, one_mulVec, smul_mulVec, hA2w]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      have hMw :
          -(killingMatrix L ℝ * (1 + (2 : ℝ) • A ^ 2)) *ᵥ w =
            -((-killingMatrix L ℝ) *ᵥ w) := by
        calc
          -(killingMatrix L ℝ * (1 + (2 : ℝ) • A ^ 2)) *ᵥ w
              = -(killingMatrix L ℝ *ᵥ ((1 + (2 : ℝ) • A ^ 2) *ᵥ w)) := by
                rw [neg_mulVec, ← mulVec_mulVec]
          _ = -(killingMatrix L ℝ *ᵥ (-w)) := by rw [hBw]
          _ = -((-killingMatrix L ℝ) *ᵥ w) := by rw [mulVec_neg, neg_mulVec]
      have hpos1 :
          0 < star w ⬝ᵥ (-(killingMatrix L ℝ * (1 + (2 : ℝ) • A ^ 2)) *ᵥ w) :=
        hJ.2.dotProduct_mulVec_pos hw
      have hpos2 : 0 < star w ⬝ᵥ ((-killingMatrix L ℝ) *ᵥ w) :=
        hK.dotProduct_mulVec_pos hw
      rw [hMw, dotProduct_neg] at hpos1
      linarith
    ext i j
    have hij := congr_fun (hAv (Pi.single j 1)) i
    simpa [mulVec, dotProduct, Pi.single_apply] using hij
  by_contra hJne
  have htr : (A * A).trace = J ⬝ᵥ (killingMatrix L ℝ *ᵥ J) :=
    trace_adjointMatrix_mul L ℝ J J
  rw [hAzero, zero_mul, trace_zero] at htr
  have hKpos : 0 < star J ⬝ᵥ ((-killingMatrix L ℝ) *ᵥ J) :=
    hK.dotProduct_mulVec_pos hJne
  rw [neg_mulVec, dotProduct_neg, star_trivial] at hKpos
  linarith

theorem hermitianDomain_eq_singleton_zero_of_neg_killing_posDef {n : ℕ} (L : LieLattice n)
    (hK : (-killingMatrix L ℝ).PosDef) {J₀ : Fin n → ℝ} (hJ₀ : J₀ ∈ periodPoints L) :
    J₀ = 0 ∧ hermitianDomain L J₀ = {0} ∧ complexDimension L J₀ = 0 := by
  have hper := periodPoints_eq_singleton_zero_of_neg_killing_posDef L hK
  have h0 : J₀ = 0 := by simpa [hper] using hJ₀
  subst h0
  refine ⟨rfl, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · exact connectedComponentIn_subset (periodPoints L) 0 |>.trans (by rw [hper])
    · rw [Set.singleton_subset_iff]
      exact mem_connectedComponentIn (zero_mem_periodPoints_of_neg_killing_posDef L hK)
  · simp [complexDimension, adjointMatrix_zero, Matrix.rank_zero]

/-- Structure-constant matrices of the 3D cross-product Lie lattice `so(3, ℤ)`. -/
def so3StructureMatrices : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => !![0, 0, 0; 0, 0, -1; 0, 1, 0]
  | 1 => !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  | 2 => !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- Explicit non-abelian 3D compact integral Lie lattice `so(3, ℤ)`. -/
def so3LieLattice : LieLattice 3 where
  c := so3StructureMatrices
  alt := by decide
  jac := by
    intro i j
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [so3StructureMatrices, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sum_apply]

/-- The real Killing matrix of `so3LieLattice` is `diag(-2, -2, -2)`. -/
theorem killingMatrix_so3LieLattice :
    killingMatrix so3LieLattice ℝ = Matrix.diagonal (fun _ : Fin 3 => (-2 : ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [killingMatrix, so3LieLattice, so3StructureMatrices,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]

/-- `-killingMatrix so3LieLattice ℝ = diag(2, 2, 2)` is positive definite. -/
theorem neg_killingMatrix_so3LieLattice_posDef :
    (-killingMatrix so3LieLattice ℝ).PosDef := by
  have hdiag :
      -killingMatrix so3LieLattice ℝ = Matrix.diagonal (fun _ : Fin 3 => (2 : ℝ)) := by
    rw [killingMatrix_so3LieLattice]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]
  rw [hdiag]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]
  · intro x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have hval :
        star x ⬝ᵥ (Matrix.diagonal (fun _ : Fin 3 => (2 : ℝ)) *ᵥ x) =
          2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      simp [dotProduct, mulVec, Fin.sum_univ_three, Matrix.diagonal]
      ring
    rw [hval]
    rcases hne with h0 | h1 | h2
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `periodPoints so3LieLattice = {0}`. -/
theorem periodPoints_so3LieLattice :
    periodPoints so3LieLattice = {0} :=
  periodPoints_eq_singleton_zero_of_neg_killing_posDef
    so3LieLattice neg_killingMatrix_so3LieLattice_posDef

/-- `so3LieLattice` satisfies `Small so3LieLattice s` for all `3 ≤ s`. -/
theorem small_so3LieLattice {s : ℕ} (hs : 3 ≤ s) :
    Small so3LieLattice s := by
  refine ⟨hs, ?_⟩
  intro i j k
  have hle1 : |so3LieLattice.c i j k| ≤ 1 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      decide
  have h1s : (1 : ℤ) ≤ (s : ℤ) := by omega
  exact le_trans hle1 h1s

/-- Unique frame matrix on a 0-dimensional Pure Shimura domain. -/
def compactEmptyFrame {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ)
    (hd : complexDimension L J₀ = 0) : FrameMatrix L J₀ :=
  fun _ b => False.elim (Nat.not_lt_zero b.1 (hd ▸ b.2))

theorem frameMatrix_eq_of_complexDimension_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hd : complexDimension L J₀ = 0) (B B' : FrameMatrix L J₀) :
    B = B' := by
  funext a b
  exact False.elim (Nat.not_lt_zero b.1 (hd ▸ b.2))

theorem isFrame_iff_eq_zero_of_singleton_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hdom : hermitianDomain L J₀ = {0}) (hd : complexDimension L J₀ = 0)
    (J : Fin n → ℝ) (B : FrameMatrix L J₀) :
    IsFrame L J₀ J B ↔ J = 0 := by
  refine ⟨fun h => by simpa [hdom] using h.1, fun hJ => ?_⟩
  subst hJ
  refine ⟨by simp [hdom], ?_, ?_⟩
  · ext a b
    exact False.elim (Nat.not_lt_zero b.1 (hd ▸ b.2))
  · have hle : (Matrix.of B).rank ≤ complexDimension L J₀ := Matrix.rank_le_width (Matrix.of B)
    omega

theorem const_isForm_of_complexDimension_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hd : complexDimension L J₀ = 0) (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ) (c : ℂ) :
    IsForm L J₀ Γ k (fun _ => c) where
  holo := analyticOn_const
  wt := by
    intro _ _ _ g _
    have hg1 : g = 1 := by
      ext a b
      exact False.elim (Nat.not_lt_zero a.1 (hd ▸ a.2))
    rw [hg1, Matrix.det_one, one_pow, mul_one]
  inv := fun _ _ _ _ _ => rfl
  bdd := by
    refine ⟨‖c‖ ^ 2, fun _ B _ => ?_⟩
    have hM1 : (Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B = 1 := by
      ext a b
      exact False.elim (Nat.not_lt_zero a.1 (hd ▸ a.2))
    rw [hM1, Matrix.det_one, norm_one, one_pow, mul_one]

theorem closed_iff_of_singleton_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hdom : hermitianDomain L J₀ = {0}) (hd : complexDimension L J₀ = 0)
    (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    Closed L J₀ Γ W ↔ W = ∅ ∨ W = {0} := by
  refine ⟨fun ⟨T, _, hW⟩ => ?_, fun h => ?_⟩
  · have hsub : W ⊆ {0} := by
      rw [hW, hdom]
      exact fun _ hx => hx.1
    rcases Set.subset_singleton_iff_eq.mp hsub with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases h with rfl | rfl
    · refine ⟨{fun _ => (1 : ℂ)}, ?_, ?_⟩
      · intro f hf
        rw [Set.mem_singleton_iff.mp hf]
        exact ⟨0, const_isForm_of_complexDimension_zero hd Γ 0 1⟩
      · ext J
        simp only [Set.mem_empty_iff_false, Set.mem_ofPred, false_iff, not_and]
        intro hJ hforall
        have h0 : J = 0 := by simpa [hdom] using hJ
        subst h0
        have h10 := hforall (fun _ => (1 : ℂ)) (Set.mem_singleton _)
          (compactEmptyFrame L J₀ hd)
          ((isFrame_iff_eq_zero_of_singleton_zero hdom hd 0 (compactEmptyFrame L J₀ hd)).mpr rfl)
        exact one_ne_zero h10
    · refine ⟨∅, by simp, ?_⟩
      simp [hdom]

theorem subvariety_iff_of_singleton_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hdom : hermitianDomain L J₀ = {0}) (hd : complexDimension L J₀ = 0)
    (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    Subvariety L J₀ Γ W ↔ W = {0} := by
  refine ⟨fun ⟨hcl, hne, _⟩ => ?_, fun hW => ?_⟩
  · rcases (closed_iff_of_singleton_zero hdom hd Γ W).mp hcl with rfl | rfl
    · exact False.elim (Set.not_nonempty_empty hne)
    · rfl
  · subst hW
    refine ⟨(closed_iff_of_singleton_zero hdom hd Γ {0}).mpr (Or.inr rfl),
      Set.singleton_nonempty 0, fun A B _ _ hAB => ?_⟩
    have h0 : (0 : Fin n → ℝ) ∈ A ∪ B := hAB (Set.mem_singleton 0)
    rcases h0 with h0A | h0B
    · exact Or.inl (Set.singleton_subset_iff.mpr h0A)
    · exact Or.inr (Set.singleton_subset_iff.mpr h0B)

theorem special_iff_of_singleton_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hdom : hermitianDomain L J₀ = {0}) (Γ : Subgroup (GL (Fin n) ℤ))
    (S : Set (Fin n → ℝ)) :
    Special L J₀ Γ S ↔ S = {0} := by
  refine ⟨fun ⟨U, _, hne, hS⟩ => ?_, fun hS => ?_⟩
  · rcases hne with ⟨J₁, hJ₁⟩
    ext J
    simp only [hS, Set.mem_ofPred, Set.mem_singleton_iff]
    refine ⟨fun ⟨γ, _, J', hJ', hEq⟩ => ?_, fun hJ => ?_⟩
    · have hJ'0 : J' = 0 := by simpa [domain, hdom] using hJ'.1
      subst hJ'0
      simp [arithmeticAction] at hEq
      exact hEq
    · subst hJ
      have hJ₁0 : J₁ = 0 := by simpa [domain, hdom] using hJ₁.1
      refine ⟨1, Γ.one_mem, 0, hJ₁0 ▸ hJ₁, ?_⟩
      simp [arithmeticAction]
  · subst hS
    refine ⟨⊥, ?_, ?_, ?_⟩
    · intro x hx y _
      rw [(Submodule.mem_bot ℚ).mp hx, adjointMatrix_zero, zero_mulVec]
      exact Submodule.zero_mem ⊥
    · refine ⟨0, ?_⟩
      simp [domain, hdom]
    · ext J
      simp only [Set.mem_singleton_iff, Set.mem_ofPred]
      refine ⟨fun hJ => ?_, fun ⟨γ, _, J', hJ', hEq⟩ => ?_⟩
      · subst hJ
        refine ⟨1, Γ.one_mem, 0, by simp [domain, hdom], ?_⟩
        simp [arithmeticAction]
      · have hJ'0 : J' = 0 := by simpa [domain, hdom] using hJ'.1
        subst hJ'0
        simpa [arithmeticAction] using hEq

theorem chains_singleton_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hdom : hermitianDomain L J₀ = {0}) (hd : complexDimension L J₀ = 0)
    (Γ : Subgroup (GL (Fin n) ℤ)) :
    chains L J₀ Γ {0} = {0} := by
  ext m
  simp only [chains, Set.mem_ofPred, Set.mem_singleton_iff]
  refine ⟨fun ⟨c, hmono, hc⟩ => ?_, fun hm => ?_⟩
  · by_contra hm0
    have h01 : (0 : Fin (m + 1)) < ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hm0)⟩ := by
      simp [Fin.lt_def]
    have hlt := hmono h01
    have hc0 : c 0 = {0} :=
      (subvariety_iff_of_singleton_zero hdom hd Γ (c 0)).mp (hc 0).1
    have hc1 : c ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero hm0)⟩ = {0} :=
      (subvariety_iff_of_singleton_zero hdom hd Γ _).mp (hc _).1
    rw [hc0, hc1] at hlt
    exact lt_irrefl _ hlt
  · subst hm
    refine ⟨fun _ => {0}, ?_, fun _ => ?_⟩
    · intro i j hij
      fin_cases i
      fin_cases j
      exact False.elim (lt_irrefl _ hij)
    · exact ⟨(subvariety_iff_of_singleton_zero hdom hd Γ {0}).mpr rfl, Set.Subset.rfl⟩

theorem krullDimension_singleton_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hdom : hermitianDomain L J₀ = {0}) (hd : complexDimension L J₀ = 0)
    (Γ : Subgroup (GL (Fin n) ℤ)) :
    krullDimension L J₀ Γ {0} = 0 := by
  simp [krullDimension, chains_singleton_zero hdom hd Γ]

theorem optimal_iff_of_singleton_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hdom : hermitianDomain L J₀ = {0}) (hd : complexDimension L J₀ = 0)
    (Γ : Subgroup (GL (Fin n) ℤ)) (V W : Set (Fin n → ℝ)) :
    Optimal L J₀ Γ V W ↔ (0 : Fin n → ℝ) ∈ V ∧ W = {0} := by
  refine ⟨fun ⟨hsub, hWV, _⟩ => ?_, fun ⟨h0V, hW⟩ => ?_⟩
  · have hW0 : W = {0} := (subvariety_iff_of_singleton_zero hdom hd Γ W).mp hsub
    subst hW0
    exact ⟨hWV (Set.mem_singleton 0), rfl⟩
  · subst hW
    refine ⟨(subvariety_iff_of_singleton_zero hdom hd Γ {0}).mpr rfl,
      Set.singleton_subset_iff.mpr h0V, fun W' hsub' hss _ => ?_⟩
    have hW'0 : W' = {0} := (subvariety_iff_of_singleton_zero hdom hd Γ W').mp hsub'
    rw [hW'0] at hss
    exact False.elim (lt_irrefl _ hss)

/-- Complete unconditional proof of the `PureShimura.ZilberPink` conclusion on every compact
integral Lie lattice (`(-killingMatrix L ℝ).PosDef`). -/
theorem pureShimura_zilberPink_of_neg_killing_posDef {n : ℕ} (L : LieLattice n)
    (hK : (-killingMatrix L ℝ).PosDef) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ₀ : J₀ ∈ periodPoints L) :
    WellDefined L J₀ Γ ∧
      (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) ∧
      AtypFinite L J₀ Γ := by
  obtain ⟨rfl, hdom, hd⟩ := hermitianDomain_eq_singleton_zero_of_neg_killing_posDef L hK hJ₀
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro J hJ
    have hJ0 : J = 0 := by simpa [hdom] using hJ
    subst hJ0
    have horb : {J' : Fin n → ℝ | ∃ γ ∈ Γ, J' = arithmeticAction γ 0} = {0} := by
      ext J'
      simp only [Set.mem_ofPred, Set.mem_singleton_iff]
      refine ⟨fun ⟨γ, _, hEq⟩ => by simpa [arithmeticAction] using hEq,
        fun hEq => ⟨1, Γ.one_mem, by simpa [arithmeticAction] using hEq⟩⟩
    rw [horb]
    exact (subvariety_iff_of_singleton_zero hdom hd Γ {0}).mpr rfl
  · intro S hS
    rw [(special_iff_of_singleton_zero hdom Γ S).mp hS]
    exact (subvariety_iff_of_singleton_zero hdom hd Γ {0}).mpr rfl
  · rw [hdom, hd, chains_singleton_zero hdom hd Γ]
    exact ⟨Set.mem_singleton 0, fun _ hx => le_of_eq (Set.mem_singleton_iff.mp hx)⟩
  · intro W hW
    rw [(subvariety_iff_of_singleton_zero hdom hd Γ W).mp hW]
    refine ⟨{0}, ⟨(special_iff_of_singleton_zero hdom Γ {0}).mpr rfl, Set.Subset.rfl⟩, ?_⟩
    intro S ⟨hS, _⟩
    rw [(special_iff_of_singleton_zero hdom Γ S).mp hS]
  · intro V _
    refine Set.Finite.subset (Set.finite_singleton ({0} : Set (Fin n → ℝ))) ?_
    intro W hW
    exact Set.mem_singleton_iff.mpr
      ((optimal_iff_of_singleton_zero hdom hd Γ V W).mp hW).2
  · intro S V hS hV _
    refine ⟨∅, Set.finite_empty, by simp, fun W ⟨T, hT, _, hmax, hdim⟩ => ?_⟩
    have hS0 : S = {0} := (special_iff_of_singleton_zero hdom Γ S).mp hS
    have hT0 : T = {0} := (special_iff_of_singleton_zero hdom Γ T).mp hT
    have hV0 : V = {0} := (subvariety_iff_of_singleton_zero hdom hd Γ V).mp hV
    have hW0 : W = {0} := (subvariety_iff_of_singleton_zero hdom hd Γ W).mp hmax.1.1
    rw [hS0, hT0, hV0, hW0, krullDimension_singleton_zero hdom hd Γ] at hdim
    omega

/-- Complete unconditional proof of `PureShimuraBounds.OptimalBound` on every compact integral
Lie lattice (`(-killingMatrix L ℝ).PosDef`), for any positive bound `C`. -/
theorem pureShimura_optimalBound_of_neg_killing_posDef {n : ℕ} (L : LieLattice n)
    (hK : (-killingMatrix L ℝ).PosDef) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hJ₀ : J₀ ∈ periodPoints L) (C : ℕ → ℕ) (hC : ∀ δ, 1 ≤ C δ) :
    OptimalBound L J₀ Γ C := by
  obtain ⟨rfl, hdom, hd⟩ := hermitianDomain_eq_singleton_zero_of_neg_killing_posDef L hK hJ₀
  have hcut0 : ∀ V, Closed L 0 Γ V → ∀ m, CutOutInWeight L 0 Γ m V := by
    intro V hV m
    rcases (closed_iff_of_singleton_zero hdom hd Γ V).mp hV with rfl | rfl
    · refine ⟨{fun _ => (1 : ℂ)}, ?_, ?_⟩
      · intro f hf
        rw [Set.mem_singleton_iff.mp hf]
        exact ⟨0, Nat.zero_le m, const_isForm_of_complexDimension_zero hd Γ 0 1⟩
      · ext J
        simp only [Set.mem_empty_iff_false, Set.mem_ofPred, false_iff, not_and]
        intro hJ hforall
        have h0 : J = 0 := by simpa [hdom] using hJ
        subst h0
        have h10 := hforall (fun _ => (1 : ℂ)) (Set.mem_singleton _)
          (compactEmptyFrame L 0 hd)
          ((isFrame_iff_eq_zero_of_singleton_zero hdom hd 0 (compactEmptyFrame L 0 hd)).mpr rfl)
        exact one_ne_zero h10
    · exact ⟨∅, by simp, by simp [hdom]⟩
  intro V hV
  refine ⟨⟨0, hcut0 V hV 0⟩, fun δ _ => ?_⟩
  have hsub : {W | Optimal L 0 Γ V W} ⊆ {{0}} := by
    intro W hW
    exact Set.mem_singleton_iff.mpr
      ((optimal_iff_of_singleton_zero hdom hd Γ V W).mp hW).2
  refine ⟨Set.Finite.subset (Set.finite_singleton {0}) hsub, ?_, ?_⟩
  · calc
      {W | Optimal L 0 Γ V W}.ncard ≤ ({{0}} : Set (Set (Fin n → ℝ))).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton {0})
      _ = 1 := Set.ncard_singleton {0}
      _ ≤ C δ := hC δ
  · intro W hW
    have hW0 : W = {0} := ((optimal_iff_of_singleton_zero hdom hd Γ V W).mp hW).2
    subst hW0
    refine ⟨{0}, hcut0 {0} ((closed_iff_of_singleton_zero hdom hd Γ {0}).mpr (Or.inr rfl)) (C δ), ?_⟩
    refine ⟨⟨(subvariety_iff_of_singleton_zero hdom hd Γ {0}).mpr rfl, Set.Subset.rfl⟩, ?_⟩
    intro Y hY _
    rw [(subvariety_iff_of_singleton_zero hdom hd Γ Y).mp hY.1]

/-- Constant 1-coordinate projective model `θ : Fin 1 → FrameMatrix L J₀ → ℂ := 1` for compact
Pure Shimura domains. -/
def compactTheta {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) :
    Fin 1 → FrameMatrix L J₀ → ℂ :=
  fun _ _ => 1

theorem sizeAtMost_X {κ : Type} [DecidableEq κ] (i : κ) {R : ℕ} (hR : 1 ≤ R) :
    SizeAtMost R (MvPolynomial.X i : MvPolynomial κ ℤ) := by
  have hR' : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hR
  · intro m
    rw [MvPolynomial.coeff_X]
    split_ifs
    · simpa using hR'
    · simp

theorem sizeAtMost_X_sub_one {R : ℕ} (hR : 1 ≤ R) :
    SizeAtMost R (MvPolynomial.X () - 1 : MvPolynomial Unit ℤ) := by
  classical
  have hR' : (1 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
  refine ⟨?_, ?_⟩
  · calc
      (MvPolynomial.X () - 1 : MvPolynomial Unit ℤ).totalDegree
          ≤ max (MvPolynomial.X () : MvPolynomial Unit ℤ).totalDegree
              (1 : MvPolynomial Unit ℤ).totalDegree := MvPolynomial.totalDegree_sub _ _
      _ = 1 := by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one]; omega
      _ ≤ R := hR
  · intro m
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
    have hne : (0 : Unit →₀ ℕ) ≠ Finsupp.single () 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    split_ifs with h1 h2
    · exact False.elim (hne (h2.trans h1.symm))
    · simpa using hR'
    · simpa using hR'
    · simp

theorem finitelyGeneratedOfDegree_pos {D : ℕ} {K : IntermediateField ℚ ℂ}
    (h : FinitelyGeneratedOfDegree D K) :
    1 ≤ D := by
  rcases h with ⟨_, t, K₀, _, hfd, hle, _⟩
  have : FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ := hfd
  exact le_trans (Nat.succ_le_of_lt Module.finrank_pos) hle

theorem finitelyGeneratedOfDegree_one_bot :
    FinitelyGeneratedOfDegree 1 (⊥ : IntermediateField ℚ ℂ) := by
  refine ⟨0, Fin.elim0, ⊥, algebraicIndependent_empty_type,
    inferInstance, ?_, ?_⟩
  · rw [IntermediateField.finrank_bot]
  · simp

theorem one_le_ackermannBound (s : ℕ) :
    1 ≤ ackermannBound s :=
  Nat.succ_le_of_lt (ack_pos 20 (s + 9))

theorem one_le_iterated_ackermannBound : ∀ (k x : ℕ), 1 ≤ k → 1 ≤ ackermannBound^[k] x
  | 0, _, hk => by omega
  | 1, x, _ => one_le_ackermannBound x
  | k + 2, x, _ => by
      rw [Function.iterate_succ_apply']
      exact one_le_ackermannBound _

theorem one_le_towerBound (n κ δ e : ℕ) :
    1 ≤ towerBound n κ δ e := by
  unfold towerBound
  have h : n ^ 2 + 99 = (n ^ 2 + 98) + 1 := by omega
  rw [h, iteratedTower]
  exact Nat.one_le_two_pow

theorem cone_compactTheta_singleton_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hdom : hermitianDomain L J₀ = {0}) (hd : complexDimension L J₀ = 0) :
    cone L J₀ (compactTheta L J₀) {0} = {x : Fin 1 → ℂ | x 0 ≠ 0} := by
  ext x
  simp only [cone, Set.mem_singleton_iff, Set.mem_ofPred, compactTheta, mul_one]
  refine ⟨fun ⟨_, _, _, _, s, hs, hx⟩ => ?_, fun hx0 => ?_⟩
  · rw [hx]
    exact hs
  · refine ⟨0, rfl, compactEmptyFrame L J₀ hd,
      (isFrame_iff_eq_zero_of_singleton_zero hdom hd 0 (compactEmptyFrame L J₀ hd)).mpr rfl,
      x 0, hx0, ?_⟩
    ext i
    fin_cases i
    rfl

/-- Explicit `ProjectiveModel` verification for `(r = 1, θ = 1, ζ = 0)` on any singleton-zero
Pure Shimura domain. -/
theorem compactProjectiveModel_of_singleton_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hdom : hermitianDomain L J₀ = {0}) (hd : complexDimension L J₀ = 0)
    (Λ : Subgroup (GL (Fin n) ℤ)) {R : ℕ} (hR : 1 ≤ R) :
    ProjectiveModel L J₀ (compactTheta L J₀) Λ R (0 : ℂ) where
  card := hR
  form := by
    refine ⟨1, Nat.zero_lt_one, hR,
      fun _ => const_isForm_of_complexDimension_zero hd Λ 1 1, ?_⟩
    intro j f _ x _
    let B₀ : FrameMatrix L J₀ := compactEmptyFrame L J₀ hd
    refine ⟨0, MvPolynomial.C (f B₀) * (MvPolynomial.X 0) ^ j, 1, ?_, ?_, ?_, ?_⟩
    · simpa [zero_add] using MvPolynomial.isHomogeneous_C_mul_X_pow (f B₀) (0 : Fin 1) j
    · exact MvPolynomial.isHomogeneous_one (Fin 1) ℂ
    · simp
    · intro _ B _
      have hBB₀ : B = B₀ := frameMatrix_eq_of_complexDimension_zero hd B B₀
      subst hBB₀
      simp [compactTheta]
  ne := by
    rw [hdom, cone_compactTheta_singleton_zero hdom hd]
    simp
  sep := by
    intro J hJ J' hJ' _
    have hJ0 : J = 0 := by simpa [hdom] using hJ
    have hJ'0 : J' = 0 := by simpa [hdom] using hJ'
    subst hJ0; subst hJ'0
    exact ⟨1, Λ.one_mem, by simp [arithmeticAction]⟩
  alg := by
    refine ⟨MvPolynomial.X (), ?_, sizeAtMost_X () hR, by simp⟩
    intro hX
    have hc := congr_arg (MvPolynomial.aeval (fun _ : Unit => (1 : ℤ))) hX
    simp at hc
  eqn := by
    refine ⟨∅, {MvPolynomial.X (some (0 : Fin 1))}, ?_, ?_⟩
    · intro P hP
      simp only [Set.empty_union, Set.mem_singleton_iff] at hP
      subst hP
      exact sizeAtMost_X (some (0 : Fin 1)) hR
    · rw [hdom, cone_compactTheta_singleton_zero hdom hd]
      ext x
      simp

/-- Explicit `ModelBound` verification for `(r = 1, θ = 1, ζ = 0)` on any singleton-zero
Pure Shimura domain. -/
theorem compactModelBound_of_singleton_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hdom : hermitianDomain L J₀ = {0}) (hd : complexDimension L J₀ = 0)
    (Γ : Subgroup (GL (Fin n) ℤ)) (C : ℕ → ℕ → ℕ) (hC : ∀ δ e, 1 ≤ C δ e) (κ : ℕ) :
    ModelBound L J₀ (compactTheta L J₀) Γ (0 : ℂ) C κ := by
  have hcut_zero : ∀ (K : Set ℂ) (ω : ℝ),
      CutOutOverField L J₀ (compactTheta L J₀) K ω {0} := by
    intro K ω
    exact ⟨∅, by simp, by simp [hdom]⟩
  have hcut_empty : ∀ (K : IntermediateField ℚ ℂ) (ω : ℝ), 0 ≤ ω →
      CutOutOverField L J₀ (compactTheta L J₀) (K : Set ℂ) ω ∅ := by
    intro K ω hω
    refine ⟨{(1 : MvPolynomial (Fin 1) ℂ)}, ?_, ?_⟩
    · intro P hP
      rw [Set.mem_singleton_iff.mp hP]
      refine ⟨by simpa [MvPolynomial.totalDegree_one] using hω, fun m => ?_⟩
      rw [MvPolynomial.coeff_one]
      split_ifs
      · exact K.one_mem
      · exact K.zero_mem
    · ext J
      simp only [Set.mem_empty_iff_false, Set.mem_ofPred, false_iff, not_and]
      intro hJ hforall
      have hJ0 : J = 0 := by simpa [hdom] using hJ
      subst hJ0
      have hx : (fun _ : Fin 1 => (1 : ℂ)) ∈ cone L J₀ (compactTheta L J₀) {0} := by
        rw [cone_compactTheta_singleton_zero hdom hd]
        simp
      have h10 := hforall 1 (Set.mem_singleton _) (fun _ => 1) hx
      simp at h10
  intro V hV
  refine ⟨?_, ?_⟩
  · refine ⟨0, 1, ⊥, finitelyGeneratedOfDegree_one_bot, (⊥ : IntermediateField ℚ ℂ).zero_mem, ?_⟩
    rcases (closed_iff_of_singleton_zero hdom hd Γ V).mp hV with rfl | rfl
    · simpa using hcut_empty ⊥ 0 (le_refl 0)
    · exact hcut_zero _ _
  · intro δ D e K _ hD _ _
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast finitelyGeneratedOfDegree_pos hD
    have hC1 : (1 : ℝ) ≤ (C δ e : ℝ) := by exact_mod_cast hC δ e
    have hpow1 : (1 : ℝ) ≤ (D : ℝ) ^ (1 / (e : ℝ)) :=
      Real.one_le_rpow hD1 (by positivity)
    have hω1 : (1 : ℝ) ≤ (C δ e : ℝ) * (D : ℝ) ^ (1 / (e : ℝ)) := by nlinarith
    have hC11 : (1 : ℝ) ≤ (C δ 1 : ℝ) := by exact_mod_cast hC δ 1
    have hω'0 : (0 : ℝ) ≤ ((C δ 1 * D : ℝ) ^ κ) := by
      have hbase : (0 : ℝ) ≤ (C δ 1 : ℝ) * (D : ℝ) := by positivity
      exact pow_nonneg hbase κ
    have hsub : {W | Optimal L J₀ Γ V W} ⊆ {{0}} := by
      intro W hW
      exact Set.mem_singleton_iff.mpr
        ((optimal_iff_of_singleton_zero hdom hd Γ V W).mp hW).2
    refine ⟨Set.Finite.subset (Set.finite_singleton {0}) hsub, ?_, ?_⟩
    · have hncard : {W | Optimal L J₀ Γ V W}.ncard ≤ 1 := by
        calc
          {W | Optimal L J₀ Γ V W}.ncard ≤ ({{0}} : Set (Set (Fin n → ℝ))).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_singleton {0})
          _ = 1 := Set.ncard_singleton {0}
      have hncardR : ({W | Optimal L J₀ Γ V W}.ncard : ℝ) ≤ 1 := by exact_mod_cast hncard
      linarith
    · intro W hW
      have hW0 : W = {0} := ((optimal_iff_of_singleton_zero hdom hd Γ V W).mp hW).2
      subst hW0
      refine ⟨⟨{0}, hcut_zero _ _, ?_⟩, ⟨{0}, ?_, ?_⟩⟩
      · refine ⟨⟨(subvariety_iff_of_singleton_zero hdom hd Γ {0}).mpr rfl, Set.Subset.rfl⟩, ?_⟩
        intro Y hY _
        rw [(subvariety_iff_of_singleton_zero hdom hd Γ Y).mp hY.1]
      · refine ⟨⟨(special_iff_of_singleton_zero hdom Γ {0}).mpr rfl, Set.Subset.rfl⟩, ?_⟩
        intro S ⟨hS, _⟩
        rw [(special_iff_of_singleton_zero hdom Γ S).mp hS]
      · refine ⟨∅, by simp, ?_, ?_⟩
        · intro x hx y _
          have hx0 : x = 0 := by simpa using hx
          rw [hx0, adjointMatrix_zero, zero_mulVec]
          exact Submodule.zero_mem _
        · ext J
          simp only [Set.mem_singleton_iff, Set.mem_ofPred]
          refine ⟨fun hJ => ?_, fun ⟨γ, _, J', hJ', hEq⟩ => ?_⟩
          · subst hJ
            exact ⟨1, Γ.one_mem, 0, by simp [domain, hdom], by simp [arithmeticAction]⟩
          · have hJ'0 : J' = 0 := by simpa [domain, hdom] using hJ'.1
            subst hJ'0
            simpa [arithmeticAction] using hEq

/-- Explicit `OptimalHeights` verification for `(r = 1, θ = 1)` on any singleton-zero
Pure Shimura domain. -/
theorem compactOptimalHeights_of_singleton_zero {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    (hdom : hermitianDomain L J₀ = {0}) (hd : complexDimension L J₀ = 0)
    (Γ : Subgroup (GL (Fin n) ℤ)) (c : ℕ → ℕ) (hc : ∀ b, 1 ≤ c b) :
    OptimalHeights L J₀ (compactTheta L J₀) Γ c := by
  intro V _ b _
  have hsub : {W | Optimal L J₀ Γ V W} ⊆ {{0}} := by
    intro W hW
    exact Set.mem_singleton_iff.mpr
      ((optimal_iff_of_singleton_zero hdom hd Γ V W).mp hW).2
  refine ⟨Set.Finite.subset (Set.finite_singleton {0}) hsub, ?_, ?_⟩
  · calc
      {W | Optimal L J₀ Γ V W}.ncard ≤ ({{0}} : Set (Set (Fin n → ℝ))).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton {0})
      _ = 1 := Set.ncard_singleton {0}
      _ ≤ c b := hc b
  · intro W hW
    have hW0 : W = {0} := ((optimal_iff_of_singleton_zero hdom hd Γ V W).mp hW).2
    subst hW0
    refine ⟨?_, ?_⟩
    · refine ⟨0, ⟨MvPolynomial.X (), ?_, sizeAtMost_X () (hc b), by simp⟩,
        ∅, by simp, by simp [hdom]⟩
      intro hX
      have h1 := congr_arg (MvPolynomial.aeval (fun _ : Unit => (1 : ℤ))) hX
      simp at h1
    · intro _ x hx i j
      fin_cases i
      fin_cases j
      have hx0 : x 0 ≠ 0 := by
        rwa [cone_compactTheta_singleton_zero hdom hd] at hx
      refine ⟨MvPolynomial.X () - 1, ?_, sizeAtMost_X_sub_one (hc b), ?_⟩
      · intro hP
        have h1 := congr_arg (MvPolynomial.aeval (fun _ : Unit => (2 : ℤ))) hP
        norm_num at h1
      · simp [div_self hx0]

/-- Unconditional verification of the `PureShimuraBounds.ModelHeights` conclusion on every compact
integral Lie lattice (`(-killingMatrix L ℝ).PosDef`) in arbitrary dimension `n`. -/
theorem pureShimura_modelHeights_of_neg_killing_posDef {n : ℕ} (L : LieLattice n)
    (hK : (-killingMatrix L ℝ).PosDef) (J₀ : Fin n → ℝ) (M s : ℕ)
    (hJ₀ : J₀ ∈ periodPoints L) (Γ : Subgroup (GL (Fin n) ℤ)) :
    ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
      ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ζ ∧
      ModelBound L J₀ θ Γ ζ
        (towerBound n (ackermannBound (ackermannBound s)))
        (ackermannBound (ackermannBound s)) ∧
      OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s) := by
  obtain ⟨_, hdom, hd⟩ := hermitianDomain_eq_singleton_zero_of_neg_killing_posDef L hK hJ₀
  refine ⟨1, compactTheta L J₀, 0,
    compactProjectiveModel_of_singleton_zero hdom hd
      (Γ ⊓ congruenceSubgroup L J₀ M) (one_le_ackermannBound s),
    compactModelBound_of_singleton_zero hdom hd Γ
      (towerBound n (ackermannBound (ackermannBound s)))
      (fun δ e => one_le_towerBound n (ackermannBound (ackermannBound s)) δ e)
      (ackermannBound (ackermannBound s)),
    compactOptimalHeights_of_singleton_zero hdom hd Γ
      (fun b => ackermannBound^[12] (b + s))
      (fun b => one_le_iterated_ackermannBound 12 (b + s) (by omega))⟩

/-- Non-vacuous 3D non-abelian witness: `so3LieLattice` satisfies all `ForAllData` premises at
`J₀ = 0` for every `3 ≤ s` and `0 < M ≤ s` with `3 ∣ M`, and unconditionally satisfies the full
`ModelHeights` package. -/
theorem pureShimura_modelHeights_so3_nonvacuous (M s : ℕ) (hs : 3 ≤ s)
    (_ : 0 < M) (_ : 3 ∣ M) (_ : M ≤ s) (Γ : Subgroup (GL (Fin 3) ℤ)) :
    (0 : Fin 3 → ℝ) ∈ periodPoints so3LieLattice ∧
      Small so3LieLattice s ∧
      ∃ (r : ℕ) (θ : Fin r → FrameMatrix so3LieLattice 0 → ℂ), ∃ ζ,
        ProjectiveModel so3LieLattice 0 θ
          (Γ ⊓ congruenceSubgroup so3LieLattice 0 M) (ackermannBound s) ζ ∧
        ModelBound so3LieLattice 0 θ Γ ζ
          (towerBound 3 (ackermannBound (ackermannBound s)))
          (ackermannBound (ackermannBound s)) ∧
        OptimalHeights so3LieLattice 0 θ Γ fun b => ackermannBound^[12] (b + s) :=
  ⟨zero_mem_periodPoints_of_neg_killing_posDef
      so3LieLattice neg_killingMatrix_so3LieLattice_posDef,
    small_so3LieLattice hs,
    pureShimura_modelHeights_of_neg_killing_posDef
      so3LieLattice neg_killingMatrix_so3LieLattice_posDef 0 M s
      (zero_mem_periodPoints_of_neg_killing_posDef
        so3LieLattice neg_killingMatrix_so3LieLattice_posDef) Γ⟩

/-- Complete unconditional settlement of `ModelHeights`, `PureShimura.ZilberPink`, and
`PureShimuraBounds.EffectiveBound` across all dimensions `n ≤ 2` (`n = 0` via compact collapse,
`n = 1` and `n = 2` via the Cartan Killing-kernel obstruction). -/
theorem pureShimura_settled_le_dim_two :
    (∀ (n : ℕ), n ≤ 2 → ∀ (L : LieLattice n) (J₀ : Fin n → ℝ) (M s : ℕ),
      J₀ ∈ periodPoints L → Small L s → 0 < M → 3 ∣ M → M ≤ s →
        ∀ Γ, Index L J₀ Γ s →
          ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
            ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ζ ∧
            ModelBound L J₀ θ Γ ζ
              (towerBound n (ackermannBound (ackermannBound s)))
              (ackermannBound (ackermannBound s)) ∧
            OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)) ∧
    (∀ (n : ℕ), n ≤ 2 → ∀ (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
      J₀ ∈ periodPoints L → Arithmetic L J₀ Γ →
        WellDefined L J₀ Γ ∧
        (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) ∧
        AtypFinite L J₀ Γ) ∧
    (∀ (n : ℕ), n ≤ 2 →
      ∀ (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
        J₀ ∈ periodPoints L → Small L s → Index L J₀ Γ s →
          OptimalBound L J₀ Γ fun δ => ack 22 (δ + s + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn L J₀ M s hJ₀ _ _ _ _ Γ _
    rcases n with _ | _ | _ | n
    · exact pureShimura_modelHeights_of_neg_killing_posDef
        L (neg_killingMatrix_fin_zero_posDef L) J₀ M s hJ₀ Γ
    · rw [periodPoints_fin_one_empty L] at hJ₀
      exact False.elim hJ₀
    · rw [periodPoints_fin_two_empty L] at hJ₀
      exact False.elim hJ₀
    · omega
  · intro n hn L J₀ Γ hJ₀ _
    rcases n with _ | _ | _ | n
    · exact pureShimura_zilberPink_of_neg_killing_posDef
        L (neg_killingMatrix_fin_zero_posDef L) J₀ Γ hJ₀
    · rw [periodPoints_fin_one_empty L] at hJ₀
      exact False.elim hJ₀
    · rw [periodPoints_fin_two_empty L] at hJ₀
      exact False.elim hJ₀
    · omega
  · intro n hn L J₀ Γ s hJ₀ _ _
    rcases n with _ | _ | _ | n
    · refine pureShimura_optimalBound_of_neg_killing_posDef
        L (neg_killingMatrix_fin_zero_posDef L) J₀ Γ hJ₀
        (fun δ => ack 22 (δ + s + 1)) (fun δ => Nat.succ_le_of_lt (ack_pos 22 (δ + s + 1)))
    · rw [periodPoints_fin_one_empty L] at hJ₀
      exact False.elim hJ₀
    · rw [periodPoints_fin_two_empty L] at hJ₀
      exact False.elim hJ₀
    · omega

end CompactModels

end TruthMines.ZilberPinkHeightsAndShimuraBarriers
