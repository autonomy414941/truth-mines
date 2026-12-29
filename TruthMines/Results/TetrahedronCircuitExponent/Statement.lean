module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

/-!
# Statement: Unit-Tetrahedron and Fourth-Order Division-Free Arithmetic Circuit Exponents

Defines formal tensor coefficient polynomials, Kronecker powers, division-free arithmetic circuit
size, asymptotic circuit size, the unit-weight tetrahedron graph tensor `GT_n(K₄)`, and states the
closed-form upper bounds on `Γ^C_K(K₄)` and `γ₄(K)` together with the open frontier questions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TetrahedronCircuitExponent

open TruthMines.Core.Complexity.DivisionFree
open scoped BigOperators Classical

/-- Set-multilinear formal coefficient polynomial of a tensor `T : (∀ i : S, A i) → K`
(Zhou `arXiv:2611.38525v3`, Definition 2.16). -/
noncomputable def coeffPoly {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) :
    MvPolynomial (Σ i : S, A i) K :=
  ∑ a : (∀ i, A i), MvPolynomial.C (T a) * ∏ i : S, MvPolynomial.X ⟨i, a i⟩

/-- `N`-fold Kronecker power `T^{⊗_K N}` of a tensor `T : (∀ i : S, A i) → K`. -/
def kroneckerPower {K S : Type*} [CommSemiring K] {A : S → Type*}
    (T : (∀ i, A i) → K) (N : ℕ) : (∀ i, Fin N → A i) → K :=
  fun a => ∏ l : Fin N, T (fun i => a i l)

/-- Minimum number of binary `{+, -, ×}` gates in a division-free arithmetic circuit computing the
formal polynomial `p : MvPolynomial V K`. -/
noncomputable def polyCircuitSize {K V : Type*} [CommRing K]
    (p : MvPolynomial V K) : ℕ :=
  sInf {s : ℕ | ∃ C : ArithmeticCircuit K V, C.size = s ∧ C.eval = p}

/-- Minimum division-free arithmetic circuit size `C_K(T)` computing `coeffPoly T`. -/
noncomputable def circuitSize {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) : ℕ :=
  polyCircuitSize (coeffPoly T)

/-- Normalized `N`-th root `(C_K(T^{⊗_K N}))^(1 / N)` of the division-free circuit size of the
`N`-th Kronecker power. -/
noncomputable def circuitRoot {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) (N : ℕ) : ℝ :=
  (circuitSize (kroneckerPower T N) : ℝ) ^ (1 / (N : ℝ))

/-- Asymptotic division-free arithmetic circuit size
`C̃_K(T) = limsup_{N → ∞} C_K(T^{⊗_K N})^(1 / N)` (Zhou `arXiv:2611.38525v3`, Definition 2.16). -/
noncomputable def asymptoticCircuitSize {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) : ℝ :=
  Filter.limsup (circuitRoot T) Filter.atTop

abbrev TetLeg (n : ℕ) (i : Fin 4) : Type := {j : Fin 4 // j ≠ i} → Fin n

/-- Unit-weight tetrahedron graph tensor `GT_n(K₄)` over `K` (Wang–Cao–Li–Gao `arXiv:2611.37796v1`,
Definition 2 & Proposition 38; Zhou `arXiv:2611.38525v3`, Definition 6.1 & eq. (39)). -/
def tetrahedronTensor (K : Type) [CommSemiring K] (n : ℕ) :
    (∀ i : Fin 4, TetLeg n i) → K :=
  fun a => if ∀ (i j : Fin 4) (h : j ≠ i), a i ⟨j, h⟩ = a j ⟨i, h.symm⟩ then 1 else 0

/-- Exact closed-form upper bound `3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2) ≈ 3.9559184846`
on the unit-tetrahedron division-free arithmetic circuit exponent. -/
noncomputable def tetrahedronExponentBound : ℝ :=
  3 / 2 - Real.sqrt 2 + 3 / 2 * Real.sqrt (1 + 4 * Real.sqrt 2)

/-- Base-`n` division-free arithmetic circuit exponent of `GT_n(K₄)` (`n ≥ 2`):
`log_n (asymptoticCircuitSize (tetrahedronTensor K n))`. -/
noncomputable def tetrahedronCircuitExponent (K : Type) [CommRing K] (n : ℕ) : ℝ :=
  Real.logb n (asymptoticCircuitSize (tetrahedronTensor K n))

/-- Exact closed-form upper bound
`3 / 4 - √2 / 2 + (3 / 4) * √(1 + 4 * √2) ≈ 1.9779592423`
on the universal worst-format fourth-order division-free arithmetic circuit exponent `γ₄(K)`. -/
noncomputable def fourthOrderExponentBound : ℝ :=
  3 / 4 - Real.sqrt 2 / 2 + 3 / 4 * Real.sqrt (1 + 4 * Real.sqrt 2)

/-- **Unit-Tetrahedron Division-Free Arithmetic Circuit Exponent Bound**:
Over every field `K` and uniformly for every integer `n ≥ 2`, the unit-weight tetrahedron graph
tensor `tetrahedronTensor K n` satisfies
`tetrahedronCircuitExponent K n ≤ 3 / 2 - √2 + (3 / 2) * √(1 + 4 * √2) ≈ 3.9559184846`. -/
def TetrahedronCircuitExponentBound : Prop :=
  ∀ (K : Type) [Field K] {n : ℕ}, 2 ≤ n →
    tetrahedronCircuitExponent K n ≤
      3 / 2 - Real.sqrt 2 + 3 / 2 * Real.sqrt (1 + 4 * Real.sqrt 2)

/-- **Universal Fourth-Order Division-Free Arithmetic Circuit Exponent Bound**:
Over every field `K`, for every 4-element leg set `S` (`Fintype.card S = 4`), finite leg alphabets
`A : S → Type` with `∀ i, Fintype.card (A i) ≤ n` (`n ≥ 2`), and every fourth-order tensor
`T : (∀ i : S, A i) → K`,
`Real.logb n (asymptoticCircuitSize T) ≤ 3 / 4 - √2 / 2 + (3 / 4) * √(1 + 4 * √2) ≈ 1.9779592423`. -/
def FourthOrderUniversalCircuitExponentBound : Prop :=
  ∀ (K : Type) [Field K] (S : Type) [Fintype S], Fintype.card S = 4 →
    ∀ (A : S → Type) [∀ i, Fintype (A i)] {n : ℕ}, 2 ≤ n →
      (∀ i : S, Fintype.card (A i) ≤ n) →
        ∀ (T : (∀ i : S, A i) → K),
          Real.logb n (asymptoticCircuitSize T) ≤
            3 / 4 - Real.sqrt 2 / 2 + 3 / 4 * Real.sqrt (1 + 4 * Real.sqrt 2)

/-- **Matching the `27 / 8` Lower Bound for the Unit-Tetrahedron Arithmetic Circuit Exponent**:
Wang, Cao, Li, and Gao (`arXiv:2611.37796v1`, Proposition 38; cf. Zhou `arXiv:2611.38525v3`,
eq. (39)) proved the unconditional lower bound `27 / 8 ≤ Γ^C_K(K₄)` over every field `K`.
Does the matching upper bound `tetrahedronCircuitExponent K n ≤ 27 / 8` hold for every integer
`n ≥ 2` over every field `K`? -/
def TetrahedronCircuitExponentTwentySevenEighths : Prop :=
  ∀ (K : Type) [Field K] {n : ℕ}, 2 ≤ n →
    tetrahedronCircuitExponent K n ≤ 27 / 8

/-- **Upper-Bound Question `γ₄(K) ≤ 3 / 2` for Fourth-Order Tensors**:
Does every fourth-order tensor of format `(≤ n, ≤ n, ≤ n, ≤ n)` over a field `K` (`n ≥ 2`) admit
base-`n` asymptotic division-free arithmetic circuit exponent at most `3 / 2`? (Any bound obtained
solely by reducing `T^{⊗ 4 M}` to `GT_{(n^2)^M}(K₄)` is limited to half of the `K₄` lower bound
`27 / 8`, namely `27 / 16 = 1.6875`, so reaching `3 / 2` would require bypassing the `K₄`
graph-tensor reduction.) -/
def FourthOrderCircuitExponentThreeHalves : Prop :=
  ∀ (K : Type) [Field K] (S : Type) [Fintype S], Fintype.card S = 4 →
    ∀ (A : S → Type) [∀ i, Fintype (A i)] {n : ℕ}, 2 ≤ n →
      (∀ i : S, Fintype.card (A i) ≤ n) →
        ∀ (T : (∀ i : S, A i) → K),
          Real.logb n (asymptoticCircuitSize T) ≤ 3 / 2

end TruthMines.TetrahedronCircuitExponent

namespace TruthMines.Results.TetrahedronCircuitExponent.Claim

open TruthMines.TetrahedronCircuitExponent

universe u_1 u_2

/-- Unit-tetrahedron asymptotic division-free circuit size bound. -/
def tetrahedron_asymptoticCircuitSize_le : Prop :=
  ∀ (K : Type) [Field K] {n : ℕ} (_hn : 1 ≤ n),
    asymptoticCircuitSize (tetrahedronTensor K n) ≤ (n : ℝ) ^ tetrahedronExponentBound

/-- Unit-tetrahedron division-free arithmetic circuit exponent bound. -/
def tetrahedronCircuitExponent_le : Prop :=
  ∀ (K : Type) [Field K] {n : ℕ} (_hn : 2 ≤ n),
    tetrahedronCircuitExponent K n ≤ tetrahedronExponentBound

/-- Universal fourth-order asymptotic division-free circuit size bound. -/
def fourthOrder_asymptoticCircuitSize_le : Prop :=
  ∀ (K : Type) [Field K]
    {S : Type u_1} [Fintype S] (_hS : Fintype.card S = 4)
    {A : S → Type u_2} [∀ i, Fintype (A i)] {n : ℕ} (_hn : 1 ≤ n)
    (_hA : ∀ i : S, Fintype.card (A i) ≤ n) (T : (∀ i : S, A i) → K),
    asymptoticCircuitSize T ≤ (n : ℝ) ^ fourthOrderExponentBound

/-- Universal fourth-order division-free arithmetic circuit exponent bound. -/
def fourthOrderCircuitExponent_le : Prop :=
  ∀ (K : Type) [Field K]
    {S : Type u_1} [Fintype S] (_hS : Fintype.card S = 4)
    {A : S → Type u_2} [∀ i, Fintype (A i)] {n : ℕ} (_hn : 2 ≤ n)
    (_hA : ∀ i : S, Fintype.card (A i) ≤ n) (T : (∀ i : S, A i) → K),
    Real.logb n (asymptoticCircuitSize T) ≤ fourthOrderExponentBound

/-- Named closed-form bound for the unit-tetrahedron arithmetic circuit exponent. -/
def tetrahedronCircuitExponentBound : Prop :=
  TetrahedronCircuitExponentBound

/-- Named closed-form bound for the universal fourth-order arithmetic circuit exponent. -/
def fourthOrderUniversalCircuitExponentBound : Prop :=
  FourthOrderUniversalCircuitExponentBound

end TruthMines.Results.TetrahedronCircuitExponent.Claim
