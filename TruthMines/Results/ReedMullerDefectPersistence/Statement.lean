/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Statements for Reed–Muller Two-Defect Persistence (`C_∧(Mul_{𝔽₈}) = 6`) and Arbitrary-Degree Monomial Bifurcation Additivity

Formal specifications for unrestricted-fan-out, unbounded-depth Boolean `{∧, ⊕, 1}`-DAG circuits
over `𝔽₂ = ZMod 2` (`XorAndCircuit`, `MCLe`, `QMCLe`, `multComplexity`, `multComplexitySingle`),
second-order Reed–Muller quadratic maps and alternating bilinear rank (`secondDiff`,
`IsQuadraticFn`, `IsQuadraticMap`, `altMatrix`), finite-field multiplication in binary extension
fields (`basisMulMap`), and gated arbitrary-degree monomial / polymonomial direct sums
(`gatedMonomialFn`, `polymonomialDirectSum`).

## External Prior Art and Mathematical Delta

* **Boyar and Find's Quadratic vs. Unrestricted Multiplicative Complexity Problem**:
  J. Boyar and M. G. Find (*Theoret. Comput. Sci.* **720** (2018), pp. 36–46; `arXiv:1407.6169`)
  posed the structural question of characterizing when unrestricted Boolean multiplicative
  complexity `C_∧(F)` equals depth-`1` quadratic (`ΣΠΣ`) multiplicative complexity `C_∧^{(1)}(F)`
  for quadratic vector-valued Boolean maps `F : 𝔽₂ⁿ → 𝔽₂ᵐ` (where internal `AND` gates in an
  unrestricted `{∧, ⊕, 1}`-DAG may multiply earlier nonlinear wires and exploit Boolean idempotence
  `xᵢ² = xᵢ` to contract degree-`3` and degree-`4` terms back down to degree `2`).
  - **Mirwald and Schnorr** (*Theoret. Comput. Sci.* **102** (1992), pp. 307–328) proved
    `C_∧(F) = C_∧^{(1)}(F)` for `m ∈ {1, 2}` outputs.
  - **Obuchi** (`SixVsSeven`, formalized in `TruthMines/MultiplicativeComplexity/Basic.lean`)
    refuted unrestricted equality in general on a `6`-input, `5`-output quadratic map `Qmap` with
    **`2` defects** (`C_∧^{(1)}(Qmap) = 7 = m + 2`) whose output span contains rank-`2` wedges,
    achieving `C_∧(Qmap) = 6 < 7` via cubic feedback contraction.
  - **Morse** (`arXiv:2608.30238`, Aug 2026) proved `C_∧(Mul₄) = C_∧^{(1)}(Mul₄) = 9` for `4`-term
    binary polynomial multiplication (`N = 8, m = 7`, a **`1`-defect** instance anchored on the `3`
    `𝔽₂`-rational places of `ℙ¹(𝔽₂)`), and **Alhodali and Morse** (`arXiv:2611.15992`, Nov 2026,
    Lemma 12) analyzed `1`-defect feedback normalization, leaving rational-point-free
    **multi-defect** bilinear maps — above all finite-field multiplication
    `Mul_{𝔽₈} : 𝔽₂³ × 𝔽₂³ → 𝔽₂³` (**zero** `𝔽₂`-rational places, `m = 3`, quadratic Winograd /
    Seroussi–Lempel complexity `C_∧^{(1)}(Mul_{𝔽₈}) = 6 = m + 3`, i.e. **`2` defects** beyond the
    `1`-defect floor `m + 1 = 4`) — open.
  - **`Claim.rankFourAndSixQuadraticDefectPersistence` and
    `Claim.finiteFieldMultiplicationDefectPersistence`** resolve both the general wedge-free
    `1`-defect regime (`min_{c ≠ 0} rk(ω_c) ≥ 4 ⟹ C_∧(F) ≥ m + 1` and
    `C_∧(F) ≤ m + 1 ↔ C_∧^{(1)}(F) ≤ m + 1`) and the universal rank-`6` `2`-defect regime
    (`m ≥ 2` and `min_{c ≠ 0} rk(ω_c) ≥ 6 ⟹ C_∧(F) ≥ m + 3` across **all** unrestricted-fan-out,
    unbounded-depth `{∧, ⊕, 1}`-DAGs, explaining why Obuchi's `6 < 7` `2`-defect contraction
    requires low-rank forms in the output span). Specializing to binary extension fields yields
    exact unrestricted equality **`C_∧(Mul_{𝔽₈}) = C_∧^{(1)}(Mul_{𝔽₈}) = 6`** in every `𝔽₂`-basis
    of any degree-`3` extension `E / 𝔽₂` (including `GaloisField 2 3`) and
    **`C_∧(Mul_E) ≥ m + 3`** across all degree-`m` extension fields `E / 𝔽₂` with `m ≥ 3`.
* **Higher-Degree Direct-Sum Additivity Across Unrestricted `{∧, ⊕, 1}`-DAGs**:
  **Boyar, Peralta, and Pochuev** (*Theoret. Comput. Sci.* **235** (2000), pp. 43–57) proved
  `C_∧(x₁ ∧ ⋯ ∧ x_d) = d - 1` for a single degree-`d` conjunction by degree induction, while
  symplectic `1`-gate-per-pair wire elimination handles disjoint quadratic inner products
  `g(u) ⊕ IP_{2k}(v)`. For disjoint higher-degree monomials `d ≥ 3` (such as the split cubic inner
  product `⊕_{r=1}^k x_r y_r z_r`), naive single-variable gate elimination annihilates an entire
  `(d - 1)`-gate monomial while removing only `1` `AND` gate.
  - **`Claim.gatedMonomialBifurcationAndPolymonomialAdditivity`** introduces topologically-first-gate
    `{0, 1}`-bifurcation over Boolean idempotence `x_j² = x_j` to prove the universal gated-monomial
    lower bound `C_∧(g(u) + a(u) · ∏_{j < d} x_j) ≥ C_∧(g) + (d - 1)` for every `d ≥ 2`, every `g`,
    and every nonzero cofactor `a ≠ 0`, establishing **exact** unrestricted direct-sum additivity
    `C_∧(g(u) + ∑_{i < k} ∏_{j < d_i} x_{i, j}) = C_∧(g) + ∑_{i < k} (d_i - 1)` across arbitrary
    families of disjoint arbitrary-degree monomials (`d_i ≥ 2`).

## Circuit Model Alignment

`XorAndCircuit I O` represents unrestricted-fan-out, unbounded-depth acyclic `{∧, ⊕, 1}` circuits
over `𝔽₂ = ZMod 2` in topological gate order: unbounded-fan-in `XOR` (`+`) and constant `1` are
free inside each `WireComb`, `numGates` counts fan-in-`2` `AND` (`*`) gates, and `IsQuadratic` holds
when no `AND` gate assigns a nonzero syntactic `XOR` coefficient to any earlier `AND` gate
(matching Mirwald–Schnorr `L₁`, Boyar–Find quadratic circuits, and `SixVsSeven.Circuit` in
`TruthMines/MultiplicativeComplexity/Basic.lean`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.ReedMullerDefectPersistence

open scoped BigOperators

/-- An affine-linear wire combination over `𝔽₂ = ZMod 2` reading the constant `1`, primary inputs
indexed by `I`, and the first `k` prior `AND` gates (`Fin k`). -/
structure WireComb (I : Type) (k : ℕ) where
  const : ZMod 2
  inCoeff : I → ZMod 2
  gateCoeff : Fin k → ZMod 2

/-- Value of a wire combination given primary input assignment `x : I → ZMod 2` and prior
`AND`-gate values `g : Fin k → ZMod 2`. -/
def WireComb.eval {I : Type} [Fintype I] {k : ℕ}
    (w : WireComb I k) (x : I → ZMod 2) (g : Fin k → ZMod 2) : ZMod 2 :=
  w.const + (∑ i : I, w.inCoeff i * x i) + (∑ j : Fin k, w.gateCoeff j * g j)

/-- An unrestricted-fan-out, unbounded-depth Boolean `{∧, ⊕, 1}`-DAG circuit over `𝔽₂ = ZMod 2`
with primary inputs indexed by `I`, outputs indexed by `O`, and `numGates` topologically ordered
fan-in-`2` `AND` gates. Unbounded-fan-in `XOR` (`+`) and constant `1` have zero cost. -/
structure XorAndCircuit (I O : Type) where
  numGates : ℕ
  leftIn : (r : Fin numGates) → WireComb I r.1
  rightIn : (r : Fin numGates) → WireComb I r.1
  outComb : O → WireComb I numGates

/-- Recursive evaluation of the `r`-th `AND` gate of `C` on primary input `x : I → ZMod 2`. -/
def XorAndCircuit.gateVal {I O : Type} [Fintype I]
    (C : XorAndCircuit I O) (x : I → ZMod 2) (r : Fin C.numGates) : ZMod 2 :=
  let prev : Fin r.1 → ZMod 2 := fun j =>
    C.gateVal x ⟨j.1, Nat.lt_trans j.2 r.2⟩
  (C.leftIn r).eval x prev * (C.rightIn r).eval x prev
termination_by r.1
decreasing_by exact j.2

/-- Value computed at output `o : O` of `C` on primary input `x : I → ZMod 2`. -/
def XorAndCircuit.eval {I O : Type} [Fintype I]
    (C : XorAndCircuit I O) (x : I → ZMod 2) (o : O) : ZMod 2 :=
  (C.outComb o).eval x (C.gateVal x)

/-- `C.Computes F` holds when `C` evaluates to `F` at every input `x` and output coordinate `o`. -/
def XorAndCircuit.Computes {I O : Type} [Fintype I]
    (C : XorAndCircuit I O) (F : (I → ZMod 2) → (O → ZMod 2)) : Prop :=
  ∀ x o, C.eval x o = F x o

/-- A `{∧, ⊕, 1}`-DAG circuit is *quadratic* (syntactic multiplicative depth at most `1`, or `ΣΠΣ`)
when no `AND` gate assigns a nonzero syntactic `XOR` coefficient to any earlier `AND` gate. -/
def XorAndCircuit.IsQuadratic {I O : Type} (C : XorAndCircuit I O) : Prop :=
  ∀ (r : Fin C.numGates) (j : Fin r.1),
    (C.leftIn r).gateCoeff j = 0 ∧ (C.rightIn r).gateCoeff j = 0

/-- `MCLe F s` holds when some unrestricted `{∧, ⊕, 1}`-DAG with at most `s` `AND` gates computes
`F` (`C_∧(F) ≤ s`). -/
def MCLe {I O : Type} [Fintype I]
    (F : (I → ZMod 2) → (O → ZMod 2)) (s : ℕ) : Prop :=
  ∃ C : XorAndCircuit I O, C.numGates ≤ s ∧ C.Computes F

/-- `QMCLe F s` holds when some quadratic (`ΣΠΣ`, multiplicative depth `≤ 1`) `{∧, ⊕, 1}`-DAG with
at most `s` `AND` gates computes `F` (`C_∧^{(1)}(F) ≤ s`). -/
def QMCLe {I O : Type} [Fintype I]
    (F : (I → ZMod 2) → (O → ZMod 2)) (s : ℕ) : Prop :=
  ∃ C : XorAndCircuit I O, C.IsQuadratic ∧ C.numGates ≤ s ∧ C.Computes F

/-- Unrestricted Boolean multiplicative complexity `C_∧(F) = inf {s : ℕ | MCLe F s}` of a map
`F : (I → ZMod 2) → (O → ZMod 2)`. -/
noncomputable def multComplexity {I O : Type} [Fintype I]
    (F : (I → ZMod 2) → (O → ZMod 2)) : ℕ :=
  sInf {s : ℕ | MCLe F s}

/-- Single-output unrestricted Boolean multiplicative complexity `C_∧(f)` of a Boolean function
`f : (I → ZMod 2) → ZMod 2`, obtained by specializing `multComplexity` to `O = Unit`. -/
noncomputable def multComplexitySingle {I : Type} [Fintype I]
    (f : (I → ZMod 2) → ZMod 2) : ℕ :=
  multComplexity (fun x (_ : Unit) => f x)

/-- Second discrete directional difference
`Δ_v Δ_u f(x) = f(x + u + v) + f(x + u) + f(x + v) + f(x)` of `f : (I → ZMod 2) → ZMod 2`. -/
def secondDiff {I : Type} (f : (I → ZMod 2) → ZMod 2)
    (x u v : I → ZMod 2) : ZMod 2 :=
  f (x + u + v) + f (x + u) + f (x + v) + f x

/-- A Boolean function `f : (I → ZMod 2) → ZMod 2` belongs to the second-order Reed–Muller space
`RM(2, I)` (algebraic normal form degree at most `2`) when its second discrete directional
difference is independent of the base point `x`. -/
def IsQuadraticFn {I : Type} (f : (I → ZMod 2) → ZMod 2) : Prop :=
  ∀ x u v : I → ZMod 2, secondDiff f x u v = secondDiff f 0 u v

/-- A vector-valued Boolean map `F : (I → ZMod 2) → (O → ZMod 2)` is quadratic when each output
coordinate `x ↦ F x o` belongs to `RM(2, I)`. -/
def IsQuadraticMap {I O : Type} (F : (I → ZMod 2) → (O → ZMod 2)) : Prop :=
  ∀ o : O, IsQuadraticFn (fun x => F x o)

/-- Coordinate matrix of the quadratic alternating bilinear form attached to `f` on `I`:
`altMatrix f i j = secondDiff f 0 (Pi.single i 1) (Pi.single j 1)`. -/
def altMatrix {I : Type} [DecidableEq I] (f : (I → ZMod 2) → ZMod 2) :
    Matrix I I (ZMod 2) :=
  fun i j => secondDiff f 0 (Pi.single i 1) (Pi.single j 1)

/-- Coordinate multiplication map `(x, y) ↦ b⁻¹(b(x) * b(y))` of an `𝔽₂`-algebra `E` with respect
to an `𝔽₂`-basis `b : Module.Basis (Fin m) (ZMod 2) E`. -/
noncomputable def basisMulMap {E : Type} [Semiring E] [Algebra (ZMod 2) E] {m : ℕ}
    (b : Module.Basis (Fin m) (ZMod 2) E)
    (xy : Fin m ⊕ Fin m → ZMod 2) : Fin m → ZMod 2 :=
  b.equivFun (b.equivFun.symm (xy ∘ Sum.inl) * b.equivFun.symm (xy ∘ Sum.inr))

/-- Gated degree-`d` monomial function `(u, x) ↦ g(u) + a(u) * ∏_{j < d} x_j` on disjoint input
blocks `U` and `Fin d`. -/
def gatedMonomialFn {U : Type} (g a : (U → ZMod 2) → ZMod 2) (d : ℕ)
    (ux : U ⊕ Fin d → ZMod 2) : ZMod 2 :=
  g (ux ∘ Sum.inl) + a (ux ∘ Sum.inl) * ∏ j : Fin d, ux (Sum.inr j)

/-- Polymonomial direct-sum function `(u, x) ↦ g(u) + ∑_{i < k} ∏_{j < d_i} x_{i, j}` on disjoint
input blocks `U` and `Σ i : Fin k, Fin (d i)`. -/
def polymonomialDirectSum {U : Type} (g : (U → ZMod 2) → ZMod 2)
    {k : ℕ} (d : Fin k → ℕ)
    (ux : U ⊕ (Σ i : Fin k, Fin (d i)) → ZMod 2) : ZMod 2 :=
  g (ux ∘ Sum.inl) + ∑ i : Fin k, ∏ j : Fin (d i), ux (Sum.inr ⟨i, j⟩)

/-! ## Claims -/

/-- **Universal Rank-`4` One-Defect and Rank-`6` Two-Defect Quadratic Persistence Across
Unrestricted `{∧, ⊕, 1}`-DAGs**:
1. (*Rank-`4` One-Defect Persistence*) For every finite input index `I`, every `m ≥ 1`, and every
   quadratic map `F : (I → ZMod 2) → (Fin m → ZMod 2)` whose nonzero output combinations all have
   alternating bilinear rank at least `4`, every unrestricted `{∧, ⊕, 1}`-DAG computing `F` has at
   least `m + 1` `AND` gates (`¬ MCLe F m`), and `MCLe F (m + 1) ↔ QMCLe F (m + 1)`.
2. (*Rank-`6` Two-Defect Persistence*) For every finite input index `I`, every `m ≥ 2`, and every
   quadratic map `F : (I → ZMod 2) → (Fin m → ZMod 2)` whose nonzero output combinations all have
   alternating bilinear rank at least `6`, every unrestricted `{∧, ⊕, 1}`-DAG computing `F` has at
   least `m + 3` `AND` gates (`¬ MCLe F (m + 2)`). -/
def Claim.rankFourAndSixQuadraticDefectPersistence : Prop :=
  (∀ (I : Type) [Fintype I] [DecidableEq I] {m : ℕ}, 1 ≤ m →
    ∀ (F : (I → ZMod 2) → (Fin m → ZMod 2)),
      IsQuadraticMap F →
      (∀ c : Fin m → ZMod 2, c ≠ 0 →
        4 ≤ (altMatrix (fun x => ∑ o : Fin m, c o * F x o)).rank) →
      ¬ MCLe F m ∧ (MCLe F (m + 1) ↔ QMCLe F (m + 1))) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I] {m : ℕ}, 2 ≤ m →
    ∀ (F : (I → ZMod 2) → (Fin m → ZMod 2)),
      IsQuadraticMap F →
      (∀ c : Fin m → ZMod 2, c ≠ 0 →
        6 ≤ (altMatrix (fun x => ∑ o : Fin m, c o * F x o)).rank) →
      ¬ MCLe F (m + 2))

/-- **Exact Unrestricted Multiplicative Complexity `C_∧(Mul_{𝔽₈}) = C_∧^{(1)}(Mul_{𝔽₈}) = 6` and
Universal Two-Defect Lower Bound `C_∧(Mul_E) ≥ m + 3` Across Binary Extension Fields**:
1. For every extension degree `m ≥ 3`, `GaloisField 2 m` admits an `𝔽₂`-basis indexed by `Fin m`,
   and for every field `E` over `𝔽₂` with `𝔽₂`-basis `b : Module.Basis (Fin m) (ZMod 2) E`, the
   coordinate multiplication map `basisMulMap b` is quadratic, every nonzero output combination has
   alternating bilinear rank `2 * m`, and every unrestricted `{∧, ⊕, 1}`-DAG computing
   `basisMulMap b` requires at least `m + 3` `AND` gates (`¬ MCLe (basisMulMap b) (m + 2)`).
2. For degree `m = 3` (`𝔽₈`, instantiated unconditionally by `GaloisField 2 3`), in every
   `𝔽₂`-basis `b : Module.Basis (Fin 3) (ZMod 2) E` of any `3`-dimensional field extension
   `E / 𝔽₂`, both the quadratic (`ΣΠΣ`) and unrestricted `{∧, ⊕, 1}`-DAG multiplicative
   complexities of `basisMulMap b` equal `6` (`QMCLe (basisMulMap b) 6`,
   `MCLe (basisMulMap b) 6`, `¬ MCLe (basisMulMap b) 5`, and
   `multComplexity (basisMulMap b) = 6`). -/
def Claim.finiteFieldMultiplicationDefectPersistence : Prop :=
  (∀ {m : ℕ}, 3 ≤ m →
    Nonempty (Module.Basis (Fin m) (ZMod 2) (GaloisField 2 m)) ∧
    ∀ (E : Type) [Field E] [Algebra (ZMod 2) E]
      (b : Module.Basis (Fin m) (ZMod 2) E),
      IsQuadraticMap (basisMulMap b) ∧
      (∀ c : Fin m → ZMod 2, c ≠ 0 →
        (altMatrix (fun xy => ∑ k : Fin m, c k * basisMulMap b xy k)).rank = 2 * m) ∧
      ¬ MCLe (basisMulMap b) (m + 2)) ∧
  (Nonempty (Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3)) ∧
    ∀ (E : Type) [Field E] [Algebra (ZMod 2) E]
      (b : Module.Basis (Fin 3) (ZMod 2) E),
      QMCLe (basisMulMap b) 6 ∧
      MCLe (basisMulMap b) 6 ∧
      ¬ MCLe (basisMulMap b) 5 ∧
      multComplexity (basisMulMap b) = 6)

/-- **Topologically-First-Gate `{0, 1}`-Bifurcation Arbitrary-Degree Gated-Monomial Lower Bound and
Exact Polymonomial Direct-Sum Additivity Across Unrestricted `{∧, ⊕, 1}`-DAGs**:
1. (*Universal Gated-Monomial Lower Bound*) For every finite input block `U`, every degree `d ≥ 2`,
   every `g : (U → ZMod 2) → ZMod 2`, and every nonzero cofactor `a : (U → ZMod 2) → ZMod 2`
   (`a ≠ 0`), every unrestricted `{∧, ⊕, 1}`-DAG `C` computing `gatedMonomialFn g a d` yields an
   unrestricted `{∧, ⊕, 1}`-DAG `C_g` computing `g` with `C_g.numGates + (d - 1) ≤ C.numGates`, so
   `multComplexitySingle g + (d - 1) ≤ multComplexitySingle (gatedMonomialFn g a d)`.
2. (*Exact Polymonomial Direct-Sum Additivity*) For every finite input block `U`, every
   `g : (U → ZMod 2) → ZMod 2`, every `k : ℕ`, and every degree profile `d : Fin k → ℕ` with
   `∀ i, 2 ≤ d i`, `multComplexitySingle g` is attained on `g` and
   `multComplexitySingle (polymonomialDirectSum g d) =
    multComplexitySingle g + ∑ i : Fin k, (d i - 1)` (attained by an explicit circuit). -/
def Claim.gatedMonomialBifurcationAndPolymonomialAdditivity : Prop :=
  (∀ (U : Type) [Fintype U] {d : ℕ}, 2 ≤ d →
    ∀ (g a : (U → ZMod 2) → ZMod 2), a ≠ 0 →
      (∀ C : XorAndCircuit (U ⊕ Fin d) Unit,
        C.Computes (fun ux _ => gatedMonomialFn g a d ux) →
        ∃ Cg : XorAndCircuit U Unit,
          Cg.Computes (fun u _ => g u) ∧ Cg.numGates + (d - 1) ≤ C.numGates) ∧
      multComplexitySingle g + (d - 1) ≤ multComplexitySingle (gatedMonomialFn g a d)) ∧
  (∀ (U : Type) [Fintype U] (g : (U → ZMod 2) → ZMod 2) {k : ℕ} (d : Fin k → ℕ),
    (∀ i : Fin k, 2 ≤ d i) →
    MCLe (fun u (_ : Unit) => g u) (multComplexitySingle g) ∧
    MCLe (fun ux (_ : Unit) => polymonomialDirectSum g d ux)
      (multComplexitySingle g + ∑ i : Fin k, (d i - 1)) ∧
    multComplexitySingle (polymonomialDirectSum g d) =
      multComplexitySingle g + ∑ i : Fin k, (d i - 1))

end TruthMines.Results.ReedMullerDefectPersistence
