module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRham
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.HodgeDecomposition
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultSymbols
public import TruthMines.Core.AlgebraicGeometry.Hodge.CovectorWedge

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultContraction

/-!
# Real Hodge classes and analytic positivity cones on complex tori

The standard analytic strong and semipositive cones, and the
real pure Hodge classes on arbitrary compact complex tori. The smooth
de Rham cup product is the existing native product.

See Debarre–Ein–Lazarsfeld–Voisin, arXiv:1003.3183, §1.2 and §4, and
Rempel, arXiv:1109.2483v2, §1–§3.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusDolbeaultSymbols

noncomputable section

/-! ### Iterated smooth de Rham cup product -/

/-- Iterated `k`-fold cup product `δ 0 ⌣ ⋯ ⌣ δ (k - 1)` of degree-`2` de Rham classes on
`ComplexTorus Λ`. -/
def torusIterCupProduct {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (k : ℕ) → (Fin k → TorusDeRhamCohomology Λ 2) → TorusDeRhamCohomology Λ (2 * k)
  | 0, _ => torusDeRhamEquiv Λ 0 (ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) (1 : ℂ))
  | k + 1, δ =>
      cast (congrArg (TorusDeRhamCohomology Λ) (by omega : 2 + 2 * k = 2 * (k + 1)))
        (torusDeRhamCup Λ 2 (2 * k) (δ 0) (torusIterCupProduct Λ k (δ ∘ Fin.succ)))

/-! ### Real `(k, k)` classes and analytical positivity cones on `ComplexTorus Λ` -/

/-- A class `α ∈ H^{2k}_{dR}(ComplexTorus Λ, ℂ)` is a real class of pure Hodge type `(k, k)`
(`α ∈ H^{k,k}(X) ∩ H^{2k}(X, ℝ)`). -/
def IsRealHodgeTypeClass {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (k : ℕ) (α : TorusDeRhamCohomology Λ (2 * k)) : Prop :=
  α ∈ torusPureClasses Λ k ∧ torusConjCohom Λ α = α

/-- Elementary positive `(1, 1)`-covector `(i / 2) φ ∧ φ̄` associated to a complex-linear form
`φ : W →L[ℂ] ℂ`, evaluating on `(v, I • v)` to `‖φ v‖² ≥ 0`. -/
def elementaryPositive11Covector {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] (φ : W →L[ℂ] ℂ) : W [⋀^Fin 2]→L[ℝ] ℂ :=
  let φR : W →L[ℝ] ℂ := φ.restrictScalars ℝ
  let φBarR : W →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp φR
  (Complex.I / 2 : ℂ) • leftWedge φR (leftWedge φBarR (TorusLefschetz.unitCov (E := W)))

/-- Decomposable strongly positive `(k, k)`-class `[(i / 2) ℓ₀ ∧ ℓ̄₀] ⌣ ⋯ ⌣ [(i / 2) ℓ_{k-1} ∧ ℓ̄_{k-1}]`
on `ComplexTorus Λ` ([Rempel `arXiv:1109.2483v2`, §1, p. 2](https://arxiv.org/abs/1109.2483)). -/
def decomposableStrongClass {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (ℓ : Fin k → (W →L[ℂ] ℂ)) : TorusDeRhamCohomology Λ (2 * k) :=
  torusIterCupProduct Λ k (fun j => torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (ℓ j)))

/-- The cone `Strong^k(X)` of strongly positive real `(k, k)`-classes on `X = ComplexTorus Λ`:
nonnegative real linear combinations of decomposable classes `decomposableStrongClass Λ k ℓ`
([Debarre–Ein–Lazarsfeld–Voisin, §1.2](https://arxiv.org/abs/1003.3183);
[Rempel `arXiv:1109.2483v2`, §1, p. 2](https://arxiv.org/abs/1109.2483)). -/
def StrongPositiveCone {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    Set (TorusDeRhamCohomology Λ (2 * k)) :=
  {α | ∃ (m : ℕ) (c : Fin m → ℝ) (ℓ : Fin m → Fin k → (W →L[ℂ] ℂ)),
    (∀ r, 0 ≤ c r) ∧ α = ∑ r : Fin m, (c r : ℂ) • decomposableStrongClass Λ k (ℓ r)}

/-- Degree-`(-2)` sesquilinear interior contraction `(-2 i) ι^{(0,1)}_x (ι^{(1,0)}_y a)`, sending
`(i / 2) φ ∧ φ̄` to `conj(φ x) * (φ y)`. -/
def pairContraction {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] {n : ℕ} (x y : W) (a : W [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    W [⋀^Fin n]→L[ℝ] ℂ :=
  (-2 * Complex.I : ℂ) • antiInterior x (holomorphicInterior y a)

/-- The sesquilinear exterior pairing `H_a(x₀ ∧ ⋯ ∧ x_{k-1}, y₀ ∧ ⋯ ∧ y_{k-1})` on
`Λ^k_ℂ W` associated to a `(k, k)`-covector `a` ([Rempel `arXiv:1109.2483v2`, §2.1, p. 5](https://arxiv.org/abs/1109.2483)),
conjugate-linear in each `x_j` and complex-linear in each `y_j`. For a real `(k,k)` covector
this is the Hermitian pairing. -/
def iterPairContraction {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] :
    (k : ℕ) → (Fin k → W) → (Fin k → W) → (W [⋀^Fin (2 * k)]→L[ℝ] ℂ) → ℂ
  | 0, _, _, a => a Fin.elim0
  | k + 1, x, y, a =>
      iterPairContraction k (x ∘ Fin.succ) (y ∘ Fin.succ)
        (pairContraction (x 0) (y 0)
          (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) (by omega : 2 * (k + 1) = 2 * k + 2)) a))

/-- The cone `Semi^k(X)` of semipositive real `(k, k)`-classes on `X = ComplexTorus Λ`:
real `(k, k)`-classes whose associated Hermitian form `H_α` on the full exterior power `Λ^k_ℂ W`
is positive semidefinite
([Debarre–Ein–Lazarsfeld–Voisin, §1.2](https://arxiv.org/abs/1003.3183);
[Rempel `arXiv:1109.2483v2`, §1 & §2.1](https://arxiv.org/abs/1109.2483)). -/
def SemiPositiveCone {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    Set (TorusDeRhamCohomology Λ (2 * k)) :=
  {α | IsRealHodgeTypeClass Λ k α ∧
    ∀ (m : ℕ) (c : Fin m → ℂ) (u : Fin m → Fin k → W),
      0 ≤ (∑ r : Fin m, ∑ s : Fin m,
        starRingEnd ℂ (c r) * c s *
          iterPairContraction k (u r) (u s) ((torusDeRhamEquiv Λ (2 * k)).symm α)).re}


end

end TruthMines.Core.AlgebraicGeometry.Hodge.PositiveCycleCones
