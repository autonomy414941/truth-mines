/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Statements for Reed–Muller Rank-Six Two-Defect Persistence and Exact Unrestricted `𝔽₈` Multiplicative Complexity (`C_∧(Mul_{𝔽₈}) = 6`)

Formal specifications for unrestricted-fan-out, unbounded-depth Boolean `{∧, ⊕, 1}`-DAG circuits
over `𝔽₂ = ZMod 2` (`XorAndCircuit`, `MCLe`, `QMCLe`, `multComplexity`), second-order Reed–Muller
quadratic maps and alternating bilinear rank (`secondDiff`, `IsQuadraticFn`, `IsQuadraticMap`,
`altMatrix`), and coordinate multiplication in degree-`3` binary extension fields (`basisMulMap`).

## External Prior Art and Mathematical Delta

* **Boyar and Find's Quadratic vs. Unrestricted Multiplicative Complexity Problem**:
  J. Boyar and M. G. Find (*Theoret. Comput. Sci.* **720** (2018), pp. 36–46; `arXiv:1407.6169`,
  p. 8) note that it is unknown in general when unrestricted Boolean multiplicative complexity
  `C_∧(F)` equals depth-`1` quadratic (`ΣΠΣ`) multiplicative complexity `C_∧^{(1)}(F)` for
  quadratic `(n, m)`-maps `F : 𝔽₂ⁿ → 𝔽₂ᵐ` (where internal `AND` gates in an unrestricted
  `{∧, ⊕, 1}`-DAG may multiply earlier nonlinear wires and use Boolean idempotence `xᵢ² = xᵢ` to
  contract degree-`3` and degree-`4` terms back down to degree `2`).
  - **Mirwald and Schnorr** (*Theoret. Comput. Sci.* **102** (1992), pp. 307–328, Theorems
    3.4–3.6) proved `C_∧(f) = C_∧^{(1)}(f) = rk(ω_f) / 2` for a single quadratic Boolean form
    (`m = 1`; see Y. Obuchi's `mirwald-schnorr-pairs-theorems` note for a documented gap in the
    published two-output proof of Theorem 4.6). Combining the single-output rank bound with
    linear output cancellation of the last `m - 1` `AND` gates yields the elementary floor
    `C_∧(F) ≥ m - 1 + r` whenever every nonzero output combination `F_c` (`c ≠ 0`) has
    alternating rank `rk(ω_{F_c}) ≥ 2 r`.
  - **Obuchi** (`SixVsSeven`, formalized in `TruthMines/MultiplicativeComplexity/Basic.lean`)
    refuted `C_∧(F) = C_∧^{(1)}(F)` in general via a `6`-input, `5`-output quadratic map `Qmap`
    whose output span contains rank-`2` wedges (`C_∧(Qmap) = 6 = m + 1 < 7 = m + 2 = C_∧^{(1)}(Qmap)`).
    In `quadratic-maps-and-count-below-one-level` (Lemma R and Lemma F), Obuchi showed that when
    every nonzero output combination has alternating rank `≥ 4`, `C_∧(F) ≥ min(C_∧^{(1)}(F), m + 2)`
    (ruling out `(m + 1)`-gate shortcuts such as `Qmap`). Related `1`-defect studies include
    **Morse** (`arXiv:2608.30238`, Aug 2026, proving `C_∧(Mul₄) = 9` for `4`-term binary polynomial
    multiplication and posing `5`-term polynomial multiplication next) and **Alhodali and Morse**
    (`arXiv:2611.15992`, Nov 2026, Lemma 12).
  - **Exact Delta in the Minimum-Rank-`6` Two-Defect Regime (`Claim.rankSixQuadraticTwoDefectPersistence`)**:
    When `min_{c ≠ 0} rk(ω_{F_c}) ≥ 8` (`r ≥ 4`), the elementary cancellation bound `m - 1 + r`
    already gives `C_∧(F) ≥ m + 3`. By contrast, when **`min_{c ≠ 0} rk(ω_{F_c}) = 6` (`r = 3`)**
    and `C_∧^{(1)}(F) ≥ m + 3` (the minimum-rank-`6` two-defect regime), both the elementary
    single-output bound `m - 1 + 3 = m + 2` and Obuchi's Lemma R floor
    `min(C_∧^{(1)}(F), m + 2) = m + 2` stop at `m + 2` (and single-output canonical-pair results do
    not automatically force every optimal `3`-gate prefix for a rank-`6` form inside a multi-output
    circuit to be syntactically one-level). `Claim.rankSixQuadraticTwoDefectPersistence` rules out
    `(m + 2)`-gate unrestricted `{∧, ⊕, 1}`-DAGs altogether (`¬ MCLe F (m + 2)` for `m ≥ 2` and
    `min_{c ≠ 0} rk(ω_{F_c}) ≥ 6`), advancing the unrestricted floor from `m + 2` to `m + 3` in the
    minimum-rank-`6` regime.
  - **Exact Unrestricted Complexity of `𝔽₈` Multiplication
    (`Claim.degreeThreeBinaryFieldMultiplicationComplexitySix`)**:
    For multiplication in `𝔽₈ = 𝔽_{2³}` (`m = 3`), **Winograd** (1979/1980) and **Lempel,
    Seroussi, and Winograd** (*Theoret. Comput. Sci.* **22** (1983), pp. 285–296) established
    bilinear / quadratic complexity `C_∧^{(1)}(Mul_{𝔽₈}) = 6`, whereas every nonzero output
    combination has alternating rank **exactly `6`**, so the elementary bound `2 m - 1 = 5` and
    Lemma R `min(6, 5) = 5` give only `C_∧(Mul_{𝔽₈}) ≥ 5`. (Unauthored web register entries
    `MF-128` / `MF-147` on `slopdealer.com` state `C_∧(Mul_{𝔽₈}) = 6` without named authors or
    checkable proofs.) `Claim.degreeThreeBinaryFieldMultiplicationComplexitySix` provides a
    complete machine-checked proof that **`C_∧(Mul_E) = C_∧^{(1)}(Mul_E) = 6`** in every
    `𝔽₂`-basis `b` of any `3`-dimensional field extension `E / 𝔽₂` (instantiated unconditionally
    by `GaloisField 2 3`).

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

/-! ## Claims -/

/-- **Rank-`6` Two-Defect Quadratic Persistence Across Unrestricted `{∧, ⊕, 1}`-DAGs**:
For every finite input index `I`, every output dimension `m ≥ 2`, and every quadratic map
`F : (I → ZMod 2) → (Fin m → ZMod 2)` whose nonzero output combinations all have alternating
bilinear rank at least `6`, no unrestricted-fan-out, unbounded-depth `{∧, ⊕, 1}`-DAG with at most
`m + 2` `AND` gates computes `F` (`¬ MCLe F (m + 2)`). In the minimum-rank-`6` regime (`min_{c ≠ 0}
rk(ω_{F_c}) = 6` with `C_∧^{(1)}(F) ≥ m + 3`), this strictly exceeds both the elementary
single-output cancellation bound `m + 2` and Obuchi's Lemma R floor `min(C_∧^{(1)}(F), m + 2)`. -/
def Claim.rankSixQuadraticTwoDefectPersistence : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] {m : ℕ}, 2 ≤ m →
    ∀ (F : (I → ZMod 2) → (Fin m → ZMod 2)),
      IsQuadraticMap F →
      (∀ c : Fin m → ZMod 2, c ≠ 0 →
        6 ≤ (altMatrix (fun x => ∑ o : Fin m, c o * F x o)).rank) →
      ¬ MCLe F (m + 2)

/-- **Exact Unrestricted Multiplicative Complexity `C_∧(Mul_{𝔽₈}) = C_∧^{(1)}(Mul_{𝔽₈}) = 6` Across
Degree-`3` Binary Field Extensions**:
`GaloisField 2 3` (`𝔽₈`) admits an `𝔽₂`-basis indexed by `Fin 3`, and for every field `E` over
`𝔽₂` with `𝔽₂`-basis `b : Module.Basis (Fin 3) (ZMod 2) E`, the coordinate multiplication map
`basisMulMap b` is quadratic, every nonzero output combination has alternating bilinear rank
exactly `6`, and both the quadratic (`ΣΠΣ`) and unrestricted `{∧, ⊕, 1}`-DAG multiplicative
complexities of `basisMulMap b` equal `6` (`QMCLe (basisMulMap b) 6`, `MCLe (basisMulMap b) 6`,
`¬ MCLe (basisMulMap b) 5`, and `multComplexity (basisMulMap b) = 6`). -/
def Claim.degreeThreeBinaryFieldMultiplicationComplexitySix : Prop :=
  Nonempty (Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3)) ∧
  ∀ (E : Type) [Field E] [Algebra (ZMod 2) E]
    (b : Module.Basis (Fin 3) (ZMod 2) E),
    IsQuadraticMap (basisMulMap b) ∧
    (∀ c : Fin 3 → ZMod 2, c ≠ 0 →
      (altMatrix (fun xy => ∑ k : Fin 3, c k * basisMulMap b xy k)).rank = 6) ∧
    QMCLe (basisMulMap b) 6 ∧
    MCLe (basisMulMap b) 6 ∧
    ¬ MCLe (basisMulMap b) 5 ∧
    multComplexity (basisMulMap b) = 6

end TruthMines.Results.ReedMullerDefectPersistence
