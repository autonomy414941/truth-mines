module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Statements for Spherical Soft-Packing Energy and Subspace Cross-Cut Bounds

Defines `innerProd`, `SphericalCode`, `softPackingEnergy`, `minSoftPackingEnergy`, and the five
headline claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SphericalSoftPacking

open Filter Finset

/-- Standard Euclidean inner product on `Fin n → ℝ`. -/
def innerProd {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- A labeled `M`-point spherical codebook on `S^{n-1} ⊂ ℝ^n`. -/
def SphericalCode (M n : ℕ) : Type :=
  { c : Fin M → (Fin n → ℝ) // ∀ i : Fin M, innerProd (c i) (c i) = 1 }

/-- Gaussian soft-packing energy at scale `t`. -/
noncomputable def softPackingEnergy {M n : ℕ} (t : ℝ) (c : SphericalCode M n) : ℝ :=
  ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, Real.exp (t * innerProd (c.1 i) (c.1 j))

/-- Minimum Gaussian soft-packing energy `V_t(M, n) = inf_{C ∈ (S^{n-1})^M} G_t(C)`. -/
noncomputable def minSoftPackingEnergy (M n : ℕ) (t : ℝ) : ℝ :=
  sInf (Set.range (softPackingEnergy (M := M) (n := n) t))

/-- **Unified Orthoplex-Bound Limit Theorem**. -/
def Claim.tendsto_minSoftPackingEnergy_orthoplex : Prop :=
  ∀ {n k : ℕ}, 2 ≤ k → k ≤ n →
    Tendsto (fun t => minSoftPackingEnergy (n + k) n t) atTop
      (nhds (4 * (k : ℝ) * ((k : ℝ) - 1)))

/-- **Zlatanov's Conjecture 1 (`arXiv:2608.25805v1`, Conjecture 1 / Eq. 92)**. -/
def ZlatanovConjecture1 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 3 ≤ k → k ≤ n - 1 →
    Tendsto (fun t => minSoftPackingEnergy (n + k) n t) atTop
      (nhds (4 * (k : ℝ) * ((k : ℝ) - 1)))

def Claim.zlatanovConjecture1_proved : Prop :=
  ZlatanovConjecture1

/-- **Full Orthoplex-Bound Limit (`2 ≤ k ≤ n`)**. -/
def OrthoplexSoftPackingLimit : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ n →
    Tendsto (fun t => minSoftPackingEnergy (n + k) n t) atTop
      (nhds (4 * (k : ℝ) * ((k : ℝ) - 1)))

def Claim.orthoplexSoftPackingLimit_proved : Prop :=
  OrthoplexSoftPackingLimit

/-- **Convex-Kernel Gram Energy Lower Bound**. -/
def ConvexKernelGramEnergyLowerBound : Prop :=
  ∀ (r s : ℕ), r + 1 ≤ s →
    ∀ (x : Fin s → (Fin r → ℝ)) (f : ℝ → ℝ),
      ConvexOn ℝ Set.univ f → Monotone f → (∀ u, 0 ≤ f u) →
        f 0 * ((s : ℝ) - (r : ℝ)) * ((s : ℝ) - (r : ℝ) - 1) ≤
          ∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, f (innerProd (x a) (x b))

def Claim.convexKernelGramEnergyLowerBound_proved : Prop :=
  ConvexKernelGramEnergyLowerBound

/-- **Pure Subspace Cross-Cut Log-Energy Lower Bound (without spherical geometry)**. -/
def SubspaceCrossCutLogEnergyLowerBound : Prop :=
  ∀ (s : ℕ) (U : Submodule ℝ (Fin s → ℝ)) (H : Fin s → Fin s → ℝ),
    2 ≤ Module.finrank ℝ U →
    (∀ a b, H a b = H b a) →
    (∀ α ∈ U, (∃ a, 0 < α a) → (∃ b, α b < 0) →
      0 ≤ ∑ a : Fin s, ∑ b : Fin s, max 0 (α a) * max 0 (-α b) * H a b) →
    (Module.finrank ℝ U : ℝ) * ((Module.finrank ℝ U : ℝ) - 1) ≤
      ∑ a : Fin s, ∑ b ∈ Finset.univ.erase a, Real.exp (H a b)

def Claim.subspaceCrossCutLogEnergyLowerBound_proved : Prop :=
  SubspaceCrossCutLogEnergyLowerBound

end TruthMines.Results.SphericalSoftPacking
