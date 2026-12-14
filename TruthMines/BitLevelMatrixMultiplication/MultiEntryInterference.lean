import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import TruthMines.BitLevelMatrixMultiplication.BooleanAndFiniteFieldCircuits

/-!
# Multi-Entry Full-Cube Interference Lower Bounds for Boolean and Finite-Field Circuits

Wave 1 proved that **no** lower-bound method inspecting only `≤ 1`-hot matrix pairs
`(s • E_{a,b}, t • E_{c,d})` can ever exceed:
* `n ^ 2 + 2 * n` AND gates for unrestricted fan-in-2 XOR–AND circuits
  (`exists_depthThree_oneHot_sixVsSevenCircuit`), or
* `n ^ 2` middle AND gates for depth-3 `Σ_⊕ Π_∧^{[d]} Σ_⊕` circuits once `d ≥ ⌈log₂ n⌉ + 2`
  (`exists_xorAndXor_oneHot_n_sq`).

This module breaks strictly past both `≤ 1`-hot local-jet ceilings by exploiting **multi-entry
cross-term interference across the full matrix cube**, and connects all functional/Boolean circuit
rank bounds directly to `asymptoticRank (triMatMulTensor F P Q R)`:

1. **Unbounded-Fan-In Pointwise `(2^d - 1) / (3 · 2^{d-1} - 2) > 2 / 3` Affine Approximation &
   Arbitrary-Depth XOR–AND Agreement (`zmod2_prod_shifted_parity_matches`,
   `unboundedXorAnd_exists_affine_agreement`)**:
   Every fan-in-`d` (`d ≥ 1`) AND gate over `𝔽₂` agrees pointwise on **every** input vector
   `b ∈ 𝔽₂^d` with `2^d - 1` out of `3 · 2^{d-1} - 2` shifted-parity affine forms (proportion
   strictly `> 2 / 3` uniformly for all `d ≥ 1`). Consequently, for every arbitrary-depth,
   arbitrary-fan-in XOR–AND circuit `C : UnboundedFuncCircuit (ZMod 2) I O` with `C.size` AND
   gates, some pure `𝔽₂`-affine map agrees with any target `F` on at least `(2 / 3) ^ C.size` of
   the inputs where `C` agrees with `F`.

2. **Finite-Field Zero-Product Matrix Bound & Pure-`ℤ` Walsh–Hadamard Bilinear Agreement
   (`card_matMul_eq_zero_le`, `f2_matMul_affine_agreement_le`)**:
   Over every finite field `F` (`|F| = q`), at most `2 ^ (2 * n) * q ^ (n ^ 2 + n ^ 2 / 4)` matrix
   pairs `(Z, W) ∈ M_{n × n}(F)²` satisfy `Z · W = 0`. Over `𝔽₂`, Walsh–Hadamard orthogonality
   proves that **every** `𝔽₂`-affine map agrees with `n × n` matrix multiplication on at most
   `2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4)` full-cube inputs.

3. **Unbounded-Fan-In Full-Cube `(51 / 40) n² - O(n)` (`> (5 / 4) n²`) Interference Lower Bound
   (`unboundedXorAnd_fullCube_matMul_lower`, `sigmaPiSigma_fullCube_gt_n_sq`,
   `sigmaPiSigma_fullCube_gt_five_fourths_n_sq`, `sixVsSeven_fullCube_gt_oneHot_collapse`)**:
   Combining `(2 / 3)^M` gate replacement with `3^17 < 2^27` yields
   `17 * (n ^ 2 - n ^ 2 / 4 - 2 * n) ≤ 10 * M` (`40 * M ≥ 51 * n ^ 2 - 136 * n`) uniformly for
   **all** fan-in `d : ℕ` and arbitrary depth — proving `M > n ^ 2` for all `n ≥ 13` (separating
   full-cube multi-entry matrix multiplication from `≤ 1`-hot `M = n ^ 2` at **every** fan-in `d`),
   `M > n ^ 2 + 2 * n` for all `n ≥ 20`, and `M > (5 / 4) * n ^ 2` (`4 * M > 5 * n ^ 2`) for all
   `n ≥ 137`.

4. **General `𝔽_q` Functional Circuit Lower Bound & Exact `q ≥ 3` Agreement Barrier
   (`functionalMulCircuit_exists_affine_agreement_fq`, `fq_functionalMulCircuit_matMul_lower`,
   `fq_agreement_two_n_sq_barrier`)**:
   Over **every** finite field `F` (`q = |F| ≥ 2`), arbitrary-depth fan-in-2 functional
   multiplication circuits computing `n × n` `F`-matrix multiplication satisfy the unpeeled
   zero-product agreement inequality
   `(2 * q - 1) ^ (2 * C.size) * q ^ (n ^ 2 - n ^ 2 / 4) ≤ 2 ^ (2 * n) * q ^ (4 * C.size)`
   (unpeeled asymptotic rate `(3 / 8) / log_q(q² / (2 q - 1)) < 7 / 8`) and uniformly
   `3 * n ^ 2 - 8 * n ≤ 8 * C.size` (`C.size ≥ (3 / 8) n ^ 2 - n` independent of `q` and depth).
   Moreover, `(2 * q - 1) ^ 7 < q ^ 11` for all `q ≥ 3` certifies that **even with** a hypothetical
   `(1 / 4) n²` output-peeling prefix, the peeled single-gate tangent-agreement constant
   `1 / 4 + (3 / 4) / log_q(q² / (2 q - 1))` stays strictly below `2` for every `q ≥ 3` (see
   `UnrestrictedWorkspaceAndGateElimination.lean` for characteristic-free multi-gate elimination
   reaching `2 * n ^ 2 - n` over every field `K` without single-gate tangent agreement).

5. **Positive-Characteristic `asymptoticRank` Bridges (`positiveChar_nineFourths_rank_implies_circuit_bounds`)**:
   Connects `asymptoticRank (triMatMulTensor F P Q R)` directly to all functional and Boolean
   circuit models and records the unconditional `2 n ^ 2 - n` substitution consequences.
-/

set_option autoImplicit false

namespace TruthMines.BitLevelMatrixMultiplication

open scoped BigOperators Classical
open TruthMines.Core.NumberTheory.Transcendence
open TensorRate
open TruthMines.OddTensorRank
open TruthMines.TetrahedronCircuitExponent

/-! ## Section 1: Arbitrary-Depth Heterogeneous-Fan-In Functional Product Circuits -/

/-- A pure affine form `const + ∑ i, lin i * x i` on inputs `I` over `K`. -/
structure PureAffine (K I : Type) where
  const : K
  lin : I → K

namespace PureAffine

/-- Evaluate a pure affine form on `x : I → K`. -/
def eval {K I : Type} [CommRing K] [Fintype I] (A : PureAffine K I) (x : I → K) : K :=
  A.const + ∑ i : I, A.lin i * x i

/-- Evaluate an `O`-tuple of pure affine forms on `x : I → K`. -/
def evalVec {K I O : Type} [CommRing K] [Fintype I] (A : O → PureAffine K I)
    (x : I → K) (o : O) : K :=
  (A o).eval x

end PureAffine

/-- An affine combination over `K` of circuit inputs `I` and `g` intermediate gate values. -/
structure AffineForm (K I : Type) (g : ℕ) where
  const : K
  lin : I → K
  gat : Fin g → K

namespace AffineForm

/-- Evaluate an `AffineForm`, reading only earlier gates `j` with `j.val < bound`. -/
def evalBelow {K I : Type} [CommRing K] [Fintype I] {g : ℕ}
    (A : AffineForm K I g) (x : I → K) (bound : ℕ)
    (v : (j : Fin g) → j.val < bound → K) : K :=
  A.const + (∑ i : I, A.lin i * x i) +
    ∑ j : Fin g, if h : j.val < bound then A.gat j * v j h else 0

/-- Substitute a pure affine form `α₀` for gate `0` (`0 < g`), shifting gates `1 .. g - 1` down
to `0 .. g - 2`. -/
def substFirst {K I : Type} [CommRing K] {g : ℕ} (hpos : 0 < g)
    (A : AffineForm K I g) (α₀ : PureAffine K I) : AffineForm K I (g - 1) where
  const := A.const + A.gat ⟨0, hpos⟩ * α₀.const
  lin i := A.lin i + A.gat ⟨0, hpos⟩ * α₀.lin i
  gat j := A.gat ⟨j.val + 1, by omega⟩

lemma evalBelow_substFirst {K I : Type} [CommRing K] [Fintype I] {g : ℕ} (hpos : 0 < g)
    (A : AffineForm K I g) (α₀ : PureAffine K I) (x : I → K) (bound : ℕ)
    (v : (j : Fin g) → j.val < bound + 1 → K)
    (hv0 : v ⟨0, hpos⟩ (Nat.zero_lt_succ bound) = α₀.eval x) :
    (A.substFirst hpos α₀).evalBelow x bound
        (fun j hj => v ⟨j.val + 1, by omega⟩ (Nat.succ_lt_succ hj)) =
      A.evalBelow x (bound + 1) v := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0) with ⟨m, rfl⟩
  unfold evalBelow substFirst PureAffine.eval at *
  have hsum_gat :
      (∑ j : Fin (m + 1), if h : j.val < bound + 1 then A.gat j * v j h else 0) =
        A.gat ⟨0, hpos⟩ * v ⟨0, hpos⟩ (Nat.zero_lt_succ bound) +
          ∑ j : Fin m, if h : j.val < bound then
            A.gat ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
              v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ h)
          else 0 := by
    rw [Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < bound
    · have hj' : (j.succ).val < bound + 1 := Nat.succ_lt_succ hj
      simp only [hj, hj', ↓reduceDIte]
      rfl
    · have hj' : ¬ ((j.succ).val < bound + 1) := fun h => hj (Nat.lt_of_succ_lt_succ h)
      simp only [hj, hj', ↓reduceDIte]
  change (A.const + A.gat ⟨0, hpos⟩ * α₀.const) +
      (∑ i : I, (A.lin i + A.gat ⟨0, hpos⟩ * α₀.lin i) * x i) +
      (∑ j : Fin m, if h : j.val < bound then
        A.gat ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
          v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ h)
      else 0) = _
  rw [hsum_gat, hv0]
  have hlin_split :
      (∑ i : I, (A.lin i + A.gat ⟨0, hpos⟩ * α₀.lin i) * x i) =
        (∑ i : I, A.lin i * x i) + A.gat ⟨0, hpos⟩ * (∑ i : I, α₀.lin i * x i) := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [hlin_split]
  ring

lemma evalBelow_bound_eq {K I : Type} [CommRing K] [Fintype I] {g : ℕ}
    (A : AffineForm K I g) (x : I → K) {b₁ b₂ : ℕ} (hb : b₁ = b₂)
    (v : Fin g → K) :
    A.evalBelow x b₁ (fun j _ => v j) = A.evalBelow x b₂ (fun j _ => v j) := by
  subst hb; rfl

end AffineForm

/-- Arbitrary-depth, heterogeneous-fan-in functional product circuit over `K` with free
`K`-affine combinations at every wire and output:
- At `K = ZMod 2` with arbitrary `fanIn : Fin size → ℕ`, this is the general arbitrary-depth,
  unbounded-fan-in XOR–AND Boolean circuit model.
- With `∀ r, fanIn r = 2` over any field `K`, this is the arbitrary-depth fan-in-2 functional
  multiplication circuit model (isomorphic to `SixVsSeven.Circuit` at `K = ZMod 2`). -/
structure UnboundedFuncCircuit (K I O : Type) where
  size : ℕ
  fanIn : Fin size → ℕ
  wire : (r : Fin size) → Fin (fanIn r) → AffineForm K I size
  out : O → AffineForm K I size

namespace UnboundedFuncCircuit

section Eval

variable {K I O : Type} [CommRing K] [Fintype I]

/-- Value of product/AND gate `r : Fin C.size` on input `x : I → K`. -/
def gateVal (C : UnboundedFuncCircuit K I O) (x : I → K) (r : Fin C.size) : K :=
  ∏ w : Fin (C.fanIn r),
    (C.wire r w).evalBelow x r.val (fun j _ => C.gateVal x j)
termination_by r.val
decreasing_by assumption

/-- Value of output `o : O` on input `x : I → K`. -/
def outVal (C : UnboundedFuncCircuit K I O) (x : I → K) (o : O) : K :=
  (C.out o).evalBelow x C.size (fun j _ => C.gateVal x j)

/-- Pure affine form read by wire `w` of gate `0` (`0 < C.size`), since no gates precede gate `0`. -/
def firstGateWire (C : UnboundedFuncCircuit K I O) (hpos : 0 < C.size)
    (w : Fin (C.fanIn ⟨0, hpos⟩)) : PureAffine K I where
  const := (C.wire ⟨0, hpos⟩ w).const
  lin := (C.wire ⟨0, hpos⟩ w).lin

lemma gateVal_zero_eq {C : UnboundedFuncCircuit K I O} (hpos : 0 < C.size) (x : I → K) :
    C.gateVal x ⟨0, hpos⟩ =
      ∏ w : Fin (C.fanIn ⟨0, hpos⟩), (C.firstGateWire hpos w).eval x := by
  rw [gateVal]
  refine Finset.prod_congr rfl fun w _ => ?_
  unfold AffineForm.evalBelow firstGateWire PureAffine.eval
  simp

/-- Replace gate `0` of `C` (`0 < C.size`) by a pure affine form `α₀`, yielding a circuit of size
`C.size - 1`. -/
def replaceFirstGate (C : UnboundedFuncCircuit K I O) (hpos : 0 < C.size)
    (α₀ : PureAffine K I) : UnboundedFuncCircuit K I O where
  size := C.size - 1
  fanIn r := C.fanIn ⟨r.val + 1, by omega⟩
  wire r w := (C.wire ⟨r.val + 1, by omega⟩ w).substFirst hpos α₀
  out o := (C.out o).substFirst hpos α₀

omit [Fintype I] in
@[simp]
lemma size_replaceFirstGate (C : UnboundedFuncCircuit K I O) (hpos : 0 < C.size)
    (α₀ : PureAffine K I) :
    (C.replaceFirstGate hpos α₀).size = C.size - 1 := rfl

/-- Whenever `C.gateVal x ⟨0, hpos⟩ = α₀.eval x`, replacing gate `0` by `α₀` preserves all
downstream gate values and all circuit outputs at `x`. -/
theorem outVal_replaceFirstGate_eq_of_gateZero_eq
    (C : UnboundedFuncCircuit K I O) (hpos : 0 < C.size) (α₀ : PureAffine K I)
    (x : I → K) (hg0 : C.gateVal x ⟨0, hpos⟩ = α₀.eval x) :
    (C.replaceFirstGate hpos α₀).outVal x = C.outVal x := by
  let C' : UnboundedFuncCircuit K I O :=
    { size := C.size - 1
      fanIn := fun r => C.fanIn ⟨r.val + 1, by omega⟩
      wire := fun r w => (C.wire ⟨r.val + 1, by omega⟩ w).substFirst hpos α₀
      out := fun o => (C.out o).substFirst hpos α₀ }
  change C'.outVal x = C.outVal x
  have hgate : ∀ n : ℕ, ∀ r : Fin (C.size - 1), r.val < n →
      C'.gateVal x r = C.gateVal x ⟨r.val + 1, by omega⟩ := by
    intro n
    induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      intro r hr
      conv_lhs => rw [gateVal]
      conv_rhs => rw [gateVal]
      refine Finset.prod_congr rfl fun w _ => ?_
      have heq_v :
          (fun (j : Fin (C.size - 1)) (hj : j.val < r.val) => C'.gateVal x j) =
          (fun (j : Fin (C.size - 1)) (hj : j.val < r.val) =>
            C.gateVal x ⟨j.val + 1, by omega⟩) := by
        funext j hj
        exact ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hr))
      change ((C.wire ⟨r.val + 1, _⟩ w).substFirst hpos α₀).evalBelow x r.val
          (fun (j : Fin (C.size - 1)) (hj : j.val < r.val) => C'.gateVal x j) = _
      rw [heq_v]
      exact AffineForm.evalBelow_substFirst hpos (C.wire ⟨r.val + 1, _⟩ w) α₀ x r.val
        (fun j _ => C.gateVal x j) hg0
  funext o
  unfold outVal
  have hsz : C.size = (C.size - 1) + 1 := by omega
  have heq_v :
      (fun (j : Fin (C.size - 1)) (_hj : j.val < C.size - 1) => C'.gateVal x j) =
      (fun (j : Fin (C.size - 1)) (_hj : j.val < C.size - 1) =>
        C.gateVal x ⟨j.val + 1, by omega⟩) := by
    funext j hj
    exact hgate (C.size - 1) j hj
  change ((C.out o).substFirst hpos α₀).evalBelow x (C.size - 1)
      (fun (j : Fin (C.size - 1)) (hj : j.val < C.size - 1) => C'.gateVal x j) =
    (C.out o).evalBelow x C.size (fun j _ => C.gateVal x j)
  rw [heq_v, AffineForm.evalBelow_substFirst hpos (C.out o) α₀ x (C.size - 1)
    (fun j _ => C.gateVal x j) hg0]
  exact AffineForm.evalBelow_bound_eq (C.out o) x hsz.symm (fun j => C.gateVal x j)

/-- A `0`-gate `UnboundedFuncCircuit` evaluates directly to a pure affine vector map. -/
def toPureAffineOfZero (C : UnboundedFuncCircuit K I O) (o : O) : PureAffine K I where
  const := (C.out o).const
  lin := (C.out o).lin

lemma outVal_eq_toPureAffineOfZero (C : UnboundedFuncCircuit K I O) (h0 : C.size = 0)
    (x : I → K) :
    C.outVal x = PureAffine.evalVec C.toPureAffineOfZero x := by
  funext o
  unfold outVal AffineForm.evalBelow PureAffine.evalVec PureAffine.eval toPureAffineOfZero
  have hempty : (∑ j : Fin C.size, if h : j.val < C.size then
      (C.out o).gat j * C.gateVal x j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have := j.isLt
    omega
  rw [hempty, add_zero]

end Eval

end UnboundedFuncCircuit

/-- Isomorphic embedding of `SixVsSeven.Circuit I O` into `UnboundedFuncCircuit (ZMod 2) I O`
with identical gate count `size = C.size` and `fanIn r = 2`. -/
def SixVsSeven.Circuit.toUnboundedFunc {I O : Type}
    (C : SixVsSeven.Circuit I O) : UnboundedFuncCircuit (ZMod 2) I O where
  size := C.size
  fanIn _ := 2
  wire r w :=
    Fin.cases
      { const := (C.left r).const, lin := (C.left r).lin, gat := (C.left r).gat }
      (fun _ => { const := (C.right r).const, lin := (C.right r).lin, gat := (C.right r).gat })
      w
  out o := { const := (C.out o).const, lin := (C.out o).lin, gat := (C.out o).gat }

lemma SixVsSeven.Circuit.toUnboundedFunc_outVal {I O : Type} [Fintype I]
    (C : SixVsSeven.Circuit I O) (x : I → ZMod 2) :
    (SixVsSeven.Circuit.toUnboundedFunc C).outVal x = C.outVal x := by
  let C' : UnboundedFuncCircuit (ZMod 2) I O :=
    { size := C.size
      fanIn := fun _ => 2
      wire := fun r w =>
        Fin.cases
          { const := (C.left r).const, lin := (C.left r).lin, gat := (C.left r).gat }
          (fun _ => { const := (C.right r).const, lin := (C.right r).lin, gat := (C.right r).gat })
          w
      out := fun o => { const := (C.out o).const, lin := (C.out o).lin, gat := (C.out o).gat } }
  change C'.outVal x = C.outVal x
  have hgate : ∀ n : ℕ, ∀ r : Fin C.size, r.val < n →
      C'.gateVal x r = C.gateVal x r := by
    intro n
    induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      intro r hr
      conv_lhs => rw [UnboundedFuncCircuit.gateVal]
      conv_rhs => rw [SixVsSeven.Circuit.gateVal]
      change (∏ w : Fin 2, (C'.wire r w).evalBelow x r.val
          (fun j _ => C'.gateVal x j)) = _
      rw [Fin.prod_univ_two]
      have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
      rw [h1]
      congr 1
      · unfold AffineForm.evalBelow SixVsSeven.Affine.evalBelow
        change (C.left r).const + (∑ i : I, (C.left r).lin i * x i) +
            (∑ j : Fin C.size, if h : j.val < r.val then
              (C.left r).gat j * C'.gateVal x j else 0) = _
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < r.val
        · simp only [hj, ↓reduceDIte]
          rw [ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hr))]
        · simp only [hj, ↓reduceDIte]
      · unfold AffineForm.evalBelow SixVsSeven.Affine.evalBelow
        change (C.right r).const + (∑ i : I, (C.right r).lin i * x i) +
            (∑ j : Fin C.size, if h : j.val < r.val then
              (C.right r).gat j * C'.gateVal x j else 0) = _
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < r.val
        · simp only [hj, ↓reduceDIte]
          rw [ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hr))]
        · simp only [hj, ↓reduceDIte]
  funext o
  unfold UnboundedFuncCircuit.outVal SixVsSeven.Circuit.outVal
    AffineForm.evalBelow SixVsSeven.Affine.evalBelow
  change (C.out o).const + (∑ i : I, (C.out o).lin i * x i) +
      (∑ j : Fin C.size, if h : j.val < C.size then
        (C.out o).gat j * C'.gateVal x j else 0) = _
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val < C.size := j.isLt
  simp only [hj, ↓reduceDIte]
  rw [hgate C.size j hj]

/-- Isomorphic embedding of depth-3 `SigmaPiSigmaCircuit K d A B O` into
`UnboundedFuncCircuit K (A ⊕ B) O` with identical gate count `size = C.numGates` and
`fanIn r = d`. -/
def SigmaPiSigmaCircuit.toUnboundedFunc {K A B O : Type} [Zero K] {d : ℕ}
    (C : SigmaPiSigmaCircuit K d A B O) : UnboundedFuncCircuit K (A ⊕ B) O where
  size := C.numGates
  fanIn _ := d
  wire g w :=
    { const := C.const g w
      lin := Sum.elim (C.linX g w) (C.linY g w)
      gat := fun _ => 0 }
  out o :=
    { const := C.outConst o
      lin := Sum.elim (C.outLinX o) (C.outLinY o)
      gat := C.outWeight o }

lemma SigmaPiSigmaCircuit.toUnboundedFunc_outVal {K A B O : Type} [CommRing K]
    [Fintype A] [Fintype B] {d : ℕ}
    (C : SigmaPiSigmaCircuit K d A B O) (X : A → K) (Y : B → K) (o : O) :
    (C.toUnboundedFunc).outVal (Sum.elim X Y) o = C.eval X Y o := by
  let C' : UnboundedFuncCircuit K (A ⊕ B) O :=
    { size := C.numGates
      fanIn := fun _ => d
      wire := fun g w =>
        { const := C.const g w
          lin := Sum.elim (C.linX g w) (C.linY g w)
          gat := fun _ => 0 }
      out := fun o =>
        { const := C.outConst o
          lin := Sum.elim (C.outLinX o) (C.outLinY o)
          gat := C.outWeight o } }
  change C'.outVal (Sum.elim X Y) o = C.eval X Y o
  have hgate : ∀ g : Fin C.numGates,
      C'.gateVal (Sum.elim X Y) g = C.gateVal g X Y := by
    intro g
    conv_lhs => rw [UnboundedFuncCircuit.gateVal]
    unfold SigmaPiSigmaCircuit.gateVal SigmaPiSigmaCircuit.wireVal
      AffineForm.evalBelow
    change (∏ w : Fin d, (C.const g w +
        (∑ i : A ⊕ B, Sum.elim (C.linX g w) (C.linY g w) i * Sum.elim X Y i) +
        (∑ j : Fin C.numGates, if h : j.val < g.val then
          0 * C'.gateVal (Sum.elim X Y) j else 0))) = _
    refine Finset.prod_congr rfl fun w _ => ?_
    simp only [zero_mul, dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
  unfold UnboundedFuncCircuit.outVal SigmaPiSigmaCircuit.eval
    AffineForm.evalBelow
  change C.outConst o + (∑ i : A ⊕ B, Sum.elim (C.outLinX o) (C.outLinY o) i * Sum.elim X Y i) +
      (∑ g : Fin C.numGates, if h : g.val < C.numGates then
        C.outWeight o g * C'.gateVal (Sum.elim X Y) g else 0) = _
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
  congr 3
  refine Finset.sum_congr rfl fun g _ => ?_
  have hg : g.val < C.numGates := g.isLt
  simp only [hg, ↓reduceDIte]
  rw [hgate g]

/-! ## Section 2: Unbounded-Fan-In `(2^d - 1) / (3 · 2^{d-1} - 2) > 2 / 3` & `𝔽_q` Gate Replacement -/

private lemma zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_one_add_eq_zero_iff (x : ZMod 2) : 1 + x = 0 ↔ x = 1 := by
  constructor
  · intro h
    have h1 : 1 + (1 + x) = 1 + 0 := congrArg (1 + ·) h
    rwa [← add_assoc, zmod2_add_self, zero_add, add_zero] at h1
  · intro h
    rw [h]
    exact zmod2_add_self 1

/-- Index set of size `3 * 2 ^ (d - 1) - 2` (`d ≥ 1`) parameterizing the shifted-parity affine
approximation family for a fan-in-`d` AND gate over `𝔽₂`: `2 ^ (d - 1) - 1` copies of `0` together
with the `2 ^ d - 1` nonzero parity masks `u ∈ (Fin d → ZMod 2) \ {0}`. -/
abbrev ShiftedParityIdx (d : ℕ) : Type :=
  Fin (2 ^ (d - 1) - 1) ⊕ { u : Fin d → ZMod 2 // u ≠ 0 }

lemma card_nonzero_zmod2_vec (d : ℕ) :
    Fintype.card { u : Fin d → ZMod 2 // u ≠ 0 } = 2 ^ d - 1 := by
  let S : Finset (Fin d → ZMod 2) := (Finset.univ : Finset (Fin d → ZMod 2)).erase 0
  have heqv : { u : Fin d → ZMod 2 // u ≠ 0 } ≃ { u : Fin d → ZMod 2 // u ∈ S } :=
    { toFun := fun ⟨u, hu⟩ => ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩
      invFun := fun ⟨u, hu⟩ => ⟨u, (Finset.mem_erase.mp hu).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heqv, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d → ZMod 2))]
  simp [Fintype.card_pi, ZMod.card]

lemma card_shiftedParityIdx {d : ℕ} (hd : 1 ≤ d) :
    Fintype.card (ShiftedParityIdx d) = 3 * 2 ^ (d - 1) - 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, card_nonzero_zmod2_vec]
  have h1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
  omega

/-- Shifted-parity pure affine form approximating `∏ w : Fin d, (W w).eval x` over `𝔽₂`. -/
def shiftedParityAffine {I : Type} {d : ℕ}
    (W : Fin d → PureAffine (ZMod 2) I) :
    ShiftedParityIdx d → PureAffine (ZMod 2) I
  | .inl _ => { const := 0, lin := fun _ => 0 }
  | .inr ⟨u, _⟩ =>
    { const := 1 + ∑ r : Fin d, u r * (1 + (W r).const)
      lin := fun i => ∑ r : Fin d, u r * (W r).lin i }

lemma shiftedParityAffine_eval {I : Type} [Fintype I] {d : ℕ}
    (W : Fin d → PureAffine (ZMod 2) I) (idx : ShiftedParityIdx d) (x : I → ZMod 2) :
    (shiftedParityAffine W idx).eval x =
      match idx with
      | .inl _ => 0
      | .inr ⟨u, _⟩ => 1 + ∑ r : Fin d, u r * (1 + (W r).eval x) := by
  cases idx with
  | inl k =>
    unfold shiftedParityAffine PureAffine.eval
    simp
  | inr u =>
    rcases u with ⟨u, hu⟩
    unfold shiftedParityAffine PureAffine.eval
    have hlin :
        (∑ i : I, (∑ r : Fin d, u r * (W r).lin i) * x i) =
          ∑ r : Fin d, u r * ∑ i : I, (W r).lin i * x i := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hlin, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- **Pointwise `(2^d - 1)`-of-`(3 · 2^{d-1} - 2)` Shifted-Parity Match Theorem (`> 2 / 3` for all `d ≥ 1`)**:
For **every** `d ≥ 1` and **every** vector `b : Fin d → ZMod 2`, exactly `2 ^ d - 1` out of the
`3 * 2 ^ (d - 1) - 2` affine templates in `ShiftedParityIdx d` evaluate to `∏ r : Fin d, b r`. -/
theorem zmod2_prod_shifted_parity_matches {d : ℕ} (hd : 1 ≤ d) (b : Fin d → ZMod 2) :
    ((Finset.univ : Finset (ShiftedParityIdx d)).filter fun idx =>
      (match idx with
      | .inl _ => (0 : ZMod 2)
      | .inr ⟨u, _⟩ => 1 + ∑ r : Fin d, u r * (1 + b r)) = ∏ r : Fin d, b r).card =
      2 ^ d - 1 := by
  have h1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
  by_cases hall : ∀ r : Fin d, b r = 1
  · have hprod : (∏ r : Fin d, b r) = 1 := Finset.prod_eq_one fun r _ => hall r
    rw [hprod]
    have hfilt :
        ((Finset.univ : Finset (ShiftedParityIdx d)).filter fun idx =>
          (match idx with
          | .inl _ => (0 : ZMod 2)
          | .inr ⟨u, _⟩ => 1 + ∑ r : Fin d, u r * (1 + b r)) = 1) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      cases idx with
      | inl k =>
        simp
      | inr u =>
        rcases u with ⟨u, hu⟩
        have hzero : (∑ r : Fin d, u r * (1 + b r)) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [hall r, zmod2_add_self, mul_zero]
        simp [hzero]
    rw [hfilt, Finset.card_map, Finset.card_univ, card_nonzero_zmod2_vec]
  · push Not at hall
    rcases hall with ⟨r₀, hr₀_ne⟩
    have hr₀ : b r₀ = 0 := (zmod2_zero_or_one (b r₀)).resolve_right hr₀_ne
    have hprod : (∏ r : Fin d, b r) = 0 := Finset.prod_eq_zero (Finset.mem_univ r₀) hr₀
    rw [hprod]
    let y : Fin d → ZMod 2 := fun r => 1 + b r
    have hy0 : y r₀ = 1 := by dsimp [y]; rw [hr₀, add_zero]
    -- Count `{ u : Fin d → ZMod 2 | ∑ r, u r * y r = 1 } = 2 ^ (d - 1)` by flipping `u r₀`.
    let H₁ : Finset (Fin d → ZMod 2) := Finset.univ.filter fun u => (∑ r : Fin d, u r * y r) = 1
    let H₀ : Finset (Fin d → ZMod 2) := Finset.univ.filter fun u => (∑ r : Fin d, u r * y r) = 0
    have hdisj : Disjoint H₁ H₀ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu0
      have e1 := (Finset.mem_filter.mp hu1).2
      have e0 := (Finset.mem_filter.mp hu0).2
      exact one_ne_zero (e1.symm.trans e0)
    have hunion : H₁ ∪ H₀ = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, H₁, H₀]
      exact (zmod2_zero_or_one _).symm
    let τ : (Fin d → ZMod 2) → (Fin d → ZMod 2) := fun u => Function.update u r₀ (u r₀ + 1)
    have hτ_sum : ∀ u : Fin d → ZMod 2,
        (∑ r : Fin d, τ u r * y r) = (∑ r : Fin d, u r * y r) + 1 := by
      intro u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
      have herase :
          (∑ r ∈ (Finset.univ : Finset (Fin d)).erase r₀, τ u r * y r) =
            ∑ r ∈ (Finset.univ : Finset (Fin d)).erase r₀, u r * y r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        simp [τ, hne]
      rw [herase]
      simp only [τ, Function.update_self, hy0, mul_one]
      ring
    have hτ_inv : ∀ u : Fin d → ZMod 2, τ (τ u) = u := by
      intro u
      funext r
      by_cases hr : r = r₀
      · subst hr
        simp only [τ, Function.update_self, add_assoc, zmod2_add_self, add_zero]
      · simp [τ, hr]
    have hcard_eq : H₁.card = H₀.card := by
      refine Finset.card_bij (fun u _ => τ u) ?_ ?_ ?_
      · intro u hu
        have hu1 := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hτ_sum, hu1, zmod2_add_self]
      · intro u₁ _ u₂ _ heq
        have := congrArg τ heq
        rwa [hτ_inv, hτ_inv] at this
      · intro v hv
        have hv0 := (Finset.mem_filter.mp hv).2
        refine ⟨τ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hτ_inv v⟩
        rw [hτ_sum, hv0, zero_add]
    have hH1_card : H₁.card = 2 ^ (d - 1) := by
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_pi] at htot
      simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at htot
      omega
    -- Split the matching `ShiftedParityIdx d` into `Fin (2^(d-1) - 1)` and `H₁`.
    let S_left : Finset (ShiftedParityIdx d) :=
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let embR : { u : Fin d → ZMod 2 // u ≠ 0 } ↪ ShiftedParityIdx d :=
      ⟨Sum.inr, Sum.inr_injective⟩
    let S_right : Finset (ShiftedParityIdx d) :=
      (Finset.univ.filter fun u : { u : Fin d → ZMod 2 // u ≠ 0 } =>
        (∑ r : Fin d, u.1 r * y r) = 1).map embR
    have hfilt_eq :
        ((Finset.univ : Finset (ShiftedParityIdx d)).filter fun idx =>
          (match idx with
          | .inl _ => (0 : ZMod 2)
          | .inr ⟨u, _⟩ => 1 + ∑ r : Fin d, u r * (1 + b r)) = 0) =
        S_left ∪ S_right := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_left, S_right,
        Finset.mem_map, Function.Embedding.coeFn_mk, embR, y]
      cases idx with
      | inl k => simp
      | inr u =>
        rcases u with ⟨u, hu⟩
        simp [zmod2_one_add_eq_zero_iff]
    have hLR_disj : Disjoint S_left S_right := by
      rw [Finset.disjoint_left]
      intro idx hL hR
      rcases Finset.mem_map.mp hL with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hR with ⟨_, _, hcontra⟩
      simp [embR] at hcontra
    have hR_card : S_right.card = H₁.card := by
      rw [Finset.card_map]
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro v hv
        have hv1 := (Finset.mem_filter.mp hv).2
        have hv_ne : v ≠ 0 := by
          intro h0
          rw [h0] at hv1
          simp at hv1
        exact ⟨⟨v, hv_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩, rfl⟩
    rw [hfilt_eq, Finset.card_union_of_disjoint hLR_disj]
    have hL_card : S_left.card = 2 ^ (d - 1) - 1 := by
      simp [S_left]
    rw [hL_card, hR_card, hH1_card]
    omega

/-- Single-gate replacement over `𝔽₂`: for **any** fan-in `C.fanIn 0 : ℕ`, replacing gate `0`
by the best pure affine form preserves at least `2 / 3` of the inputs where `C` matches `F_target`. -/
lemma unboundedXorAnd_step_agreement {I O : Type} [Fintype I] [DecidableEq (O → ZMod 2)]
    (C : UnboundedFuncCircuit (ZMod 2) I O) (hpos : 0 < C.size)
    (F_target : (I → ZMod 2) → (O → ZMod 2)) :
    ∃ α₀ : PureAffine (ZMod 2) I,
      2 * ((Finset.univ : Finset (I → ZMod 2)).filter fun x => C.outVal x = F_target x).card ≤
        3 * ((Finset.univ : Finset (I → ZMod 2)).filter fun x =>
          (C.replaceFirstGate hpos α₀).outVal x = F_target x).card := by
  let S₀ := (Finset.univ : Finset (I → ZMod 2)).filter fun x => C.outVal x = F_target x
  set d := C.fanIn ⟨0, hpos⟩ with hd_def
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · -- Fan-in `0`: gate `0` is identically `1`.
    let α₁ : PureAffine (ZMod 2) I := { const := 1, lin := fun _ => 0 }
    refine ⟨α₁, ?_⟩
    have hsub : S₀ ⊆ (Finset.univ : Finset (I → ZMod 2)).filter fun x =>
        (C.replaceFirstGate hpos α₁).outVal x = F_target x := by
      intro x hx
      have hx_eq := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
      have hg0 : C.gateVal x ⟨0, hpos⟩ = α₁.eval x := by
        rw [UnboundedFuncCircuit.gateVal_zero_eq hpos x]
        have hempty : IsEmpty (Fin (C.fanIn ⟨0, hpos⟩)) := by
          rw [← hd_def, hd0]; infer_instance
        simp [α₁, PureAffine.eval]
      rw [UnboundedFuncCircuit.outVal_replaceFirstGate_eq_of_gateZero_eq C hpos α₁ x hg0, hx_eq]
    have hle := Finset.card_le_card hsub
    dsimp only [S₀] at hle
    omega
  · -- Fan-in `d ≥ 1`: average over `ShiftedParityIdx d` of size `3 * 2^(d - 1) - 2`.
    let W := C.firstGateWire hpos
    let countFor (idx : ShiftedParityIdx d) : ℕ :=
      ((Finset.univ : Finset (I → ZMod 2)).filter fun x =>
        (C.replaceFirstGate hpos (shiftedParityAffine W idx)).outVal x = F_target x).card
    have hdouble :
        (2 ^ d - 1) * S₀.card ≤ ∑ idx : ShiftedParityIdx d, countFor idx := by
      have hpoint : ∀ x ∈ S₀,
          2 ^ d - 1 ≤
            ((Finset.univ : Finset (ShiftedParityIdx d)).filter fun idx =>
              (C.replaceFirstGate hpos (shiftedParityAffine W idx)).outVal x = F_target x).card := by
        intro x hx
        have hx_eq := (Finset.mem_filter.mp hx).2
        rw [← zmod2_prod_shifted_parity_matches hd_pos (fun w => (W w).eval x)]
        refine Finset.card_le_card fun idx hidx => ?_
        have hmatch := (Finset.mem_filter.mp hidx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ?_⟩
        have hg0 : C.gateVal x ⟨0, hpos⟩ = (shiftedParityAffine W idx).eval x := by
          rw [UnboundedFuncCircuit.gateVal_zero_eq hpos x, shiftedParityAffine_eval]
          exact hmatch.symm
        rw [UnboundedFuncCircuit.outVal_replaceFirstGate_eq_of_gateZero_eq C hpos _ x hg0, hx_eq]
      calc
        (2 ^ d - 1) * S₀.card = ∑ _x ∈ S₀, (2 ^ d - 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ S₀,
            ((Finset.univ : Finset (ShiftedParityIdx d)).filter fun idx =>
              (C.replaceFirstGate hpos (shiftedParityAffine W idx)).outVal x = F_target x).card :=
          Finset.sum_le_sum hpoint
        _ ≤ ∑ x : (I → ZMod 2),
            ((Finset.univ : Finset (ShiftedParityIdx d)).filter fun idx =>
              (C.replaceFirstGate hpos (shiftedParityAffine W idx)).outVal x = F_target x).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ idx : ShiftedParityIdx d, countFor idx := by
          simp only [countFor, Finset.card_filter]
          exact Finset.sum_comm
    have hne : (Finset.univ : Finset (ShiftedParityIdx d)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      have h1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
      have hcard : 0 < Fintype.card (ShiftedParityIdx d) := by
        rw [card_shiftedParityIdx hd_pos]; omega
      exact Fintype.card_pos_iff.mp hcard
    obtain ⟨idx₀, _, hmax⟩ := Finset.exists_max_image Finset.univ countFor hne
    have hsum_le :
        (∑ idx : ShiftedParityIdx d, countFor idx) ≤
          (3 * 2 ^ (d - 1) - 2) * countFor idx₀ := by
      calc
        (∑ idx : ShiftedParityIdx d, countFor idx)
          ≤ ∑ _idx : ShiftedParityIdx d, countFor idx₀ :=
            Finset.sum_le_sum fun idx h => hmax idx h
        _ = Fintype.card (ShiftedParityIdx d) * countFor idx₀ := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = (3 * 2 ^ (d - 1) - 2) * countFor idx₀ := by
          rw [card_shiftedParityIdx hd_pos]
    have hcomb : (2 ^ d - 1) * S₀.card ≤ (3 * 2 ^ (d - 1) - 2) * countFor idx₀ :=
      hdouble.trans hsum_le
    refine ⟨shiftedParityAffine W idx₀, ?_⟩
    change 2 * S₀.card ≤ 3 * countFor idx₀
    have h1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_two_pow
    have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ, mul_comm]
    -- `2 * (3 * 2^(d - 1) - 2) < 3 * (2^d - 1)` for all `d ≥ 1`.
    have hratio : 2 * (3 * 2 ^ (d - 1) - 2) ≤ 3 * (2 ^ d - 1) := by omega
    have hpos_den : 0 < 2 ^ d - 1 := by omega
    have hmul3 : 2 * (2 ^ d - 1) * S₀.card ≤ 3 * (2 ^ d - 1) * countFor idx₀ := by
      calc
        2 * (2 ^ d - 1) * S₀.card = 2 * ((2 ^ d - 1) * S₀.card) := by ring
        _ ≤ 2 * ((3 * 2 ^ (d - 1) - 2) * countFor idx₀) := Nat.mul_le_mul_left 2 hcomb
        _ = (2 * (3 * 2 ^ (d - 1) - 2)) * countFor idx₀ := by ring
        _ ≤ (3 * (2 ^ d - 1)) * countFor idx₀ := Nat.mul_le_mul_right _ hratio
    have hcancel : (2 ^ d - 1) * (2 * S₀.card) ≤ (2 ^ d - 1) * (3 * countFor idx₀) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hcancel hpos_den

/-- **Arbitrary-Depth, Unbounded-Fan-In XOR–AND `(2 / 3)^M` Affine Agreement Theorem**:
For every `C : UnboundedFuncCircuit (ZMod 2) I O` (of arbitrary depth and arbitrary per-gate AND
fan-ins `C.fanIn : Fin C.size → ℕ`) and every target function `F_target`, there exists a pure
`𝔽₂`-affine map `A : O → PureAffine (ZMod 2) I` such that
`2 ^ C.size * #{x | C.outVal x = F_target x} ≤ 3 ^ C.size * #{x | PureAffine.evalVec A x = F_target x}`. -/
theorem unboundedXorAnd_exists_affine_agreement {I O : Type} [Fintype I]
    [DecidableEq (O → ZMod 2)]
    (C : UnboundedFuncCircuit (ZMod 2) I O)
    (F_target : (I → ZMod 2) → (O → ZMod 2)) :
    ∃ A : O → PureAffine (ZMod 2) I,
      2 ^ C.size *
          ((Finset.univ : Finset (I → ZMod 2)).filter fun x => C.outVal x = F_target x).card ≤
        3 ^ C.size *
          ((Finset.univ : Finset (I → ZMod 2)).filter fun x =>
            PureAffine.evalVec A x = F_target x).card := by
  have hgen : ∀ (M : ℕ) (C' : UnboundedFuncCircuit (ZMod 2) I O), C'.size = M →
      ∃ A : O → PureAffine (ZMod 2) I,
        2 ^ M *
            ((Finset.univ : Finset (I → ZMod 2)).filter fun x => C'.outVal x = F_target x).card ≤
          3 ^ M *
            ((Finset.univ : Finset (I → ZMod 2)).filter fun x =>
              PureAffine.evalVec A x = F_target x).card := by
    intro M
    induction M with
    | zero =>
      intro C' h0
      refine ⟨C'.toPureAffineOfZero, ?_⟩
      simp only [pow_zero, one_mul]
      apply le_of_eq
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [UnboundedFuncCircuit.outVal_eq_toPureAffineOfZero C' h0 x]
    | succ M ih =>
      intro C' hsz
      have hpos : 0 < C'.size := by omega
      obtain ⟨α₀, hstep⟩ := unboundedXorAnd_step_agreement C' hpos F_target
      obtain ⟨A, hih⟩ := ih (C'.replaceFirstGate hpos α₀) (by simp [hsz])
      refine ⟨A, ?_⟩
      calc
        2 ^ (M + 1) *
            ((Finset.univ : Finset (I → ZMod 2)).filter fun x => C'.outVal x = F_target x).card
          = 2 ^ M * (2 *
              ((Finset.univ : Finset (I → ZMod 2)).filter fun x =>
                C'.outVal x = F_target x).card) := by ring
        _ ≤ 2 ^ M * (3 *
              ((Finset.univ : Finset (I → ZMod 2)).filter fun x =>
                (C'.replaceFirstGate hpos α₀).outVal x = F_target x).card) :=
          Nat.mul_le_mul_left _ hstep
        _ = 3 * (2 ^ M *
              ((Finset.univ : Finset (I → ZMod 2)).filter fun x =>
                (C'.replaceFirstGate hpos α₀).outVal x = F_target x).card) := by ring
        _ ≤ 3 * (3 ^ M *
              ((Finset.univ : Finset (I → ZMod 2)).filter fun x =>
                PureAffine.evalVec A x = F_target x).card) :=
          Nat.mul_le_mul_left 3 hih
        _ = 3 ^ (M + 1) *
              ((Finset.univ : Finset (I → ZMod 2)).filter fun x =>
                PureAffine.evalVec A x = F_target x).card := by ring
  exact hgen C.size C rfl

/-! ### General Finite-Field `𝔽_q` Tangent Gate Replacement & Exact `q ≥ 3` Barrier -/

/-- Tangent pure affine form `α * W₁(x) + β * W₀(x) - α * β` matching `W₀(x) * W₁(x)` whenever
`W₀(x) = α` or `W₁(x) = β`. -/
def tangentPairAffine {F I : Type} [CommRing F]
    (W₀ W₁ : PureAffine F I) (αβ : F × F) : PureAffine F I where
  const := αβ.1 * W₁.const + αβ.2 * W₀.const - αβ.1 * αβ.2
  lin i := αβ.1 * W₁.lin i + αβ.2 * W₀.lin i

lemma tangentPairAffine_eval {F I : Type} [CommRing F] [Fintype I]
    (W₀ W₁ : PureAffine F I) (αβ : F × F) (x : I → F) :
    (tangentPairAffine W₀ W₁ αβ).eval x =
      αβ.1 * W₁.eval x + αβ.2 * W₀.eval x - αβ.1 * αβ.2 := by
  unfold tangentPairAffine PureAffine.eval
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

lemma card_tangent_matches_fq {F : Type} [Field F] [Fintype F] (u v : F) :
    ((Finset.univ : Finset (F × F)).filter fun αβ =>
      αβ.1 * v + αβ.2 * u - αβ.1 * αβ.2 = u * v).card =
      2 * Fintype.card F - 1 := by
  let S₁ : Finset (F × F) := ({u} : Finset F) ×ˢ (Finset.univ : Finset F)
  let S₂ : Finset (F × F) := (Finset.univ : Finset F) ×ˢ ({v} : Finset F)
  have hfilt :
      ((Finset.univ : Finset (F × F)).filter fun αβ =>
        αβ.1 * v + αβ.2 * u - αβ.1 * αβ.2 = u * v) = S₁ ∪ S₂ := by
    ext ⟨α, β⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂,
      Finset.mem_product, Finset.mem_singleton, and_true, true_and]
    constructor
    · intro h
      have hfac : (u - α) * (v - β) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1).symm
      · exact Or.inr (sub_eq_zero.mp h2).symm
    · rintro (rfl | rfl) <;> ring
  have hinter : S₁ ∩ S₂ = {(u, v)} := by
    ext ⟨α, β⟩
    simp [S₁, S₂, eq_comm]
  have hunion := Finset.card_union_add_card_inter S₁ S₂
  rw [hinter, Finset.card_singleton] at hunion
  have h1 : S₁.card = Fintype.card F := by simp [S₁]
  have h2 : S₂.card = Fintype.card F := by simp [S₂]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [hfilt]
  omega

/-- **General Finite-Field `𝔽_q` Functional Circuit `(2 q - 1)^M / q^{2 M}` Agreement Theorem**:
Over every finite field `F` (`q = Fintype.card F`), for every arbitrary-depth fan-in-2 functional
multiplication circuit `C : UnboundedFuncCircuit F I O` (`∀ r, C.fanIn r = 2`) and every target map
`F_target`, there exists a pure `F`-affine map `A : O → PureAffine F I` satisfying
`(2 * q - 1) ^ C.size * #{x | C.outVal x = F_target x} ≤ (q ^ 2) ^ C.size * #{x | PureAffine.evalVec A x = F_target x}`. -/
theorem functionalMulCircuit_exists_affine_agreement_fq {F I O : Type} [Field F] [Fintype F]
    [Fintype I] [DecidableEq (O → F)]
    (C : UnboundedFuncCircuit F I O) (hfan2 : ∀ r : Fin C.size, C.fanIn r = 2)
    (F_target : (I → F) → (O → F)) :
    ∃ A : O → PureAffine F I,
      (2 * Fintype.card F - 1) ^ C.size *
          ((Finset.univ : Finset (I → F)).filter fun x => C.outVal x = F_target x).card ≤
        (Fintype.card F ^ 2) ^ C.size *
          ((Finset.univ : Finset (I → F)).filter fun x =>
            PureAffine.evalVec A x = F_target x).card := by
  let q := Fintype.card F
  have hgen : ∀ (M : ℕ) (C' : UnboundedFuncCircuit F I O),
      C'.size = M → (∀ r : Fin C'.size, C'.fanIn r = 2) →
      ∃ A : O → PureAffine F I,
        (2 * q - 1) ^ M *
            ((Finset.univ : Finset (I → F)).filter fun x => C'.outVal x = F_target x).card ≤
          (q ^ 2) ^ M *
            ((Finset.univ : Finset (I → F)).filter fun x =>
              PureAffine.evalVec A x = F_target x).card := by
    intro M
    induction M with
    | zero =>
      intro C' h0 _
      refine ⟨C'.toPureAffineOfZero, ?_⟩
      simp only [pow_zero, one_mul]
      apply le_of_eq
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [UnboundedFuncCircuit.outVal_eq_toPureAffineOfZero C' h0 x]
    | succ M ih =>
      intro C' hsz hf2
      have hpos : 0 < C'.size := by omega
      have hf0 : C'.fanIn ⟨0, hpos⟩ = 2 := hf2 ⟨0, hpos⟩
      let W₀ : PureAffine F I := C'.firstGateWire hpos ⟨0, by omega⟩
      let W₁ : PureAffine F I := C'.firstGateWire hpos ⟨1, by omega⟩
      let S₀ := (Finset.univ : Finset (I → F)).filter fun x => C'.outVal x = F_target x
      let countFor (αβ : F × F) : ℕ :=
        ((Finset.univ : Finset (I → F)).filter fun x =>
          (C'.replaceFirstGate hpos (tangentPairAffine W₀ W₁ αβ)).outVal x = F_target x).card
      have hg0_prod : ∀ x : I → F, C'.gateVal x ⟨0, hpos⟩ = W₀.eval x * W₁.eval x := by
        intro x
        rw [UnboundedFuncCircuit.gateVal_zero_eq hpos x]
        let eqv : Fin 2 ≃ Fin (C'.fanIn ⟨0, hpos⟩) := finCongr hf0.symm
        rw [← eqv.prod_comp, Fin.prod_univ_two]
        rfl
      have hdouble : (2 * q - 1) * S₀.card ≤ ∑ αβ : F × F, countFor αβ := by
        have hpoint : ∀ x ∈ S₀,
            2 * q - 1 ≤
              ((Finset.univ : Finset (F × F)).filter fun αβ =>
                (C'.replaceFirstGate hpos (tangentPairAffine W₀ W₁ αβ)).outVal x =
                  F_target x).card := by
          intro x hx
          have hx_eq := (Finset.mem_filter.mp hx).2
          dsimp [q]
          rw [← card_tangent_matches_fq (W₀.eval x) (W₁.eval x)]
          refine Finset.card_le_card fun αβ hαβ => ?_
          have hmatch := (Finset.mem_filter.mp hαβ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ αβ, ?_⟩
          have hg0 : C'.gateVal x ⟨0, hpos⟩ = (tangentPairAffine W₀ W₁ αβ).eval x := by
            rw [hg0_prod, tangentPairAffine_eval, hmatch]
          rw [UnboundedFuncCircuit.outVal_replaceFirstGate_eq_of_gateZero_eq C' hpos _ x hg0,
            hx_eq]
        calc
          (2 * q - 1) * S₀.card = ∑ _x ∈ S₀, (2 * q - 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ S₀,
              ((Finset.univ : Finset (F × F)).filter fun αβ =>
                (C'.replaceFirstGate hpos (tangentPairAffine W₀ W₁ αβ)).outVal x =
                  F_target x).card :=
            Finset.sum_le_sum hpoint
          _ ≤ ∑ x : (I → F),
              ((Finset.univ : Finset (F × F)).filter fun αβ =>
                (C'.replaceFirstGate hpos (tangentPairAffine W₀ W₁ αβ)).outVal x =
                  F_target x).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = ∑ αβ : F × F, countFor αβ := by
            simp only [countFor, Finset.card_filter]
            exact Finset.sum_comm
      obtain ⟨αβ₀, _, hmax⟩ :=
        Finset.exists_max_image Finset.univ countFor Finset.univ_nonempty
      have hstep : (2 * q - 1) * S₀.card ≤ q ^ 2 * countFor αβ₀ := by
        refine hdouble.trans ?_
        calc
          (∑ αβ : F × F, countFor αβ) ≤ ∑ _αβ : F × F, countFor αβ₀ :=
            Finset.sum_le_sum fun αβ h => hmax αβ h
          _ = Fintype.card (F × F) * countFor αβ₀ := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ = q ^ 2 * countFor αβ₀ := by
            simp [Fintype.card_prod, q, sq]
      obtain ⟨A, hih⟩ := ih (C'.replaceFirstGate hpos (tangentPairAffine W₀ W₁ αβ₀))
        (by simp [hsz])
        (fun r => hf2 ⟨r.val + 1, by
          have := r.isLt
          dsimp [UnboundedFuncCircuit.replaceFirstGate] at this
          omega⟩)
      refine ⟨A, ?_⟩
      calc
        (2 * q - 1) ^ (M + 1) * S₀.card = (2 * q - 1) ^ M * ((2 * q - 1) * S₀.card) := by ring
        _ ≤ (2 * q - 1) ^ M * (q ^ 2 * countFor αβ₀) := Nat.mul_le_mul_left _ hstep
        _ = q ^ 2 * ((2 * q - 1) ^ M * countFor αβ₀) := by ring
        _ ≤ q ^ 2 * ((q ^ 2) ^ M *
              ((Finset.univ : Finset (I → F)).filter fun x =>
                PureAffine.evalVec A x = F_target x).card) :=
          Nat.mul_le_mul_left _ hih
        _ = (q ^ 2) ^ (M + 1) *
              ((Finset.univ : Finset (I → F)).filter fun x =>
                PureAffine.evalVec A x = F_target x).card := by ring
  exact hgen C.size C rfl hfan2

/-- **Exact `q ≥ 3` Arithmetic Obstruction for Peeled Single-Gate Tangent Agreement Crossing `2 n²`**:
While unpeeled `fq_functionalMulCircuit_matMul_lower` has asymptotic leading coefficient
`(3 / 8) / log_q(q² / (2 q - 1)) < 7 / 8`, **even with** a hypothetical `(1 / 4) n²` output-peeling
prefix the peeled single-gate tangent-agreement constant `1 / 4 + (3 / 4) / log_q(q² / (2 q - 1))`
exceeds `2` **if and only if** `(2 * q - 1) ^ 7 > q ^ 11` — which holds at `q = 2`
(`3 ^ 7 = 2187 > 2048 = 2 ^ 11`) and **fails strictly (`(2 * q - 1) ^ 7 < q ^ 11`) for every
integer `q ≥ 3`**. -/
theorem fq_agreement_two_n_sq_barrier :
    2 ^ 11 < (2 * 2 - 1) ^ 7 ∧ ∀ q : ℕ, 3 ≤ q → (2 * q - 1) ^ 7 < q ^ 11 := by
  refine ⟨by norm_num, ?_⟩
  intro q hq
  by_cases h3 : q = 3
  · subst h3; norm_num
  · have h4 : 4 ≤ q := by omega
    have hpow4 : 128 < q ^ 4 := by
      calc
        128 < 4 ^ 4 := by norm_num
        _ ≤ q ^ 4 := Nat.pow_le_pow_left h4 4
    have hq7 : 0 < q ^ 7 := Nat.pow_pos (by omega)
    calc
      (2 * q - 1) ^ 7 < (2 * q) ^ 7 :=
        Nat.pow_lt_pow_left (by omega) (by norm_num)
      _ = 128 * q ^ 7 := by ring
      _ < q ^ 4 * q ^ 7 := Nat.mul_lt_mul_of_pos_right hpow4 hq7
      _ = q ^ 11 := by ring

/-! ## Section 3: Finite-Field Zero-Product Matrix Count (`#{Z · W = 0} ≤ 2^{2n} · q^{5n²/4}`) -/

/-- Set of pairs `(Z, W) ∈ M_{n × n}(F)²` whose matrix product `Z · W` vanishes over `F`. -/
abbrev ZeroProd (F : Type) [Field F] (n : ℕ) : Type :=
  { p : (Fin n → Fin n → F) × (Fin n → Fin n → F) //
    ∀ i j : Fin n, (∑ k : Fin n, p.1 i k * p.2 k j) = 0 }

private def RowsSpannedBy {F : Type} [Field F] {n : ℕ}
    (W : Fin n → Fin n → F) (I₀ : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, ∃ c : Fin n → F, ∀ j : Fin n, W i j = ∑ r ∈ I₀, c r * W r j

private lemma rowsSpannedBy_univ {F : Type} [Field F] {n : ℕ} (W : Fin n → Fin n → F) :
    RowsSpannedBy W Finset.univ := by
  intro i
  refine ⟨fun r => if r = i then 1 else 0, fun j => ?_⟩
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro habs; exact (habs (Finset.mem_univ i)).elim

private noncomputable def minRowSpanRank {F : Type} [Field F] {n : ℕ} (W : Fin n → Fin n → F) : ℕ :=
  Nat.find (⟨n, Finset.univ, by simp, rowsSpannedBy_univ W⟩ :
    ∃ k : ℕ, ∃ I₀ : Finset (Fin n), I₀.card = k ∧ RowsSpannedBy W I₀)

private lemma minRowSpanRank_le {F : Type} [Field F] {n : ℕ} (W : Fin n → Fin n → F)
    {I₀ : Finset (Fin n)} (h : RowsSpannedBy W I₀) :
    minRowSpanRank W ≤ I₀.card :=
  Nat.find_min' _ ⟨I₀, rfl, h⟩

private noncomputable def chosenRowBasis {F : Type} [Field F] {n : ℕ}
    (W : Fin n → Fin n → F) : Finset (Fin n) :=
  (Nat.find_spec (⟨n, Finset.univ, by simp, rowsSpannedBy_univ W⟩ :
    ∃ k : ℕ, ∃ I₀ : Finset (Fin n), I₀.card = k ∧ RowsSpannedBy W I₀)).choose

private lemma chosenRowBasis_spec {F : Type} [Field F] {n : ℕ} (W : Fin n → Fin n → F) :
    (chosenRowBasis W).card = minRowSpanRank W ∧ RowsSpannedBy W (chosenRowBasis W) :=
  (Nat.find_spec (⟨n, Finset.univ, by simp, rowsSpannedBy_univ W⟩ :
    ∃ k : ℕ, ∃ I₀ : Finset (Fin n), I₀.card = k ∧ RowsSpannedBy W I₀)).choose_spec

private lemma sum_coe_finset {α β : Type} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (∑ x ∈ s, f x) = ∑ x : s, f x.1 :=
  (Finset.sum_coe_sort s f).symm

private lemma chosenRowBasis_indep {F : Type} [Field F] {n : ℕ} (W : Fin n → Fin n → F)
    (d : chosenRowBasis W → F)
    (hzero : ∀ j : Fin n, (∑ r : chosenRowBasis W, d r * W r.1 j) = 0) :
    d = 0 := by
  by_contra hne
  have hex : ∃ r₀ : chosenRowBasis W, d r₀ ≠ 0 := by
    by_contra! hall
    exact hne (funext hall)
  rcases hex with ⟨r₀, hr₀⟩
  let I₀ := chosenRowBasis W
  let I' := I₀.erase r₀.1
  have hcard' : I'.card < minRowSpanRank W := by
    have hc := (chosenRowBasis_spec W).1
    have hmem : r₀.1 ∈ I₀ := r₀.2
    have he := Finset.card_erase_of_mem hmem
    have hpos : 0 < I₀.card := Finset.card_pos.mpr ⟨r₀.1, hmem⟩
    dsimp [I', I₀] at *
    omega
  -- Express row `r₀.1` as a linear combination of `I'`.
  let dExt (r : Fin n) : F := if h : r ∈ I₀ then d ⟨r, h⟩ else 0
  have hd_sum : ∀ j : Fin n, d r₀ * W r₀.1 j + (∑ r ∈ I', dExt r * W r j) = 0 := by
    intro j
    have h1 := hzero j
    have hcoe : (∑ r : I₀, d r * W r.1 j) = ∑ r ∈ I₀, dExt r * W r j := by
      rw [sum_coe_finset I₀]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [dExt, r.2]
    rw [hcoe, ← Finset.add_sum_erase _ _ r₀.2] at h1
    simpa [dExt, r₀.2, I'] using h1
  have hr₀_expr : ∀ j : Fin n,
      W r₀.1 j = ∑ r ∈ I', (- (d r₀)⁻¹ * dExt r) * W r j := by
    intro j
    have h1 := eq_neg_of_add_eq_zero_left (hd_sum j)
    have h2 := congrArg ((d r₀)⁻¹ * ·) h1
    simp only [← mul_assoc, inv_mul_cancel₀ hr₀, one_mul] at h2
    rw [h2, mul_neg, ← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hspan' : RowsSpannedBy W I' := by
    intro i
    obtain ⟨c, hc⟩ := (chosenRowBasis_spec W).2 i
    refine ⟨fun r => c r + c r₀.1 * (- (d r₀)⁻¹ * dExt r), fun j => ?_⟩
    have hsplit : W i j = c r₀.1 * W r₀.1 j + ∑ r ∈ I', c r * W r j := by
      rw [hc j, ← Finset.add_sum_erase _ _ r₀.2]
    rw [hsplit, hr₀_expr j, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  exact Nat.not_lt.mpr (minRowSpanRank_le W hspan') hcard'

private def ColSurj {F : Type} [Field F] {n : ℕ}
    (W : Fin n → Fin n → F) (I₀ J : Finset (Fin n)) : Prop :=
  Function.Surjective (fun (d : I₀ → F) (j : J) => ∑ r : I₀, d r * W r.1 j.1)

private lemma exists_colSurj_eq_card {F : Type} [Field F] [Fintype F] {n : ℕ}
    (W : Fin n → Fin n → F) :
    ∃ J₀ : Finset (Fin n),
      J₀.card = (chosenRowBasis W).card ∧ ColSurj W (chosenRowBasis W) J₀ := by
  let I₀ := chosenRowBasis W
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hstep : ∀ m : ℕ, m ≤ I₀.card →
      ∃ J : Finset (Fin n), J.card = m ∧ ColSurj W I₀ J := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨∅, Finset.card_empty, fun t => ⟨0, ?_⟩⟩
      funext j
      exact Finset.notMem_empty j.1 j.2 |>.elim
    | succ m ih =>
      intro hm
      obtain ⟨J, hJ_card, hJ_surj⟩ := ih (Nat.le_of_succ_le hm)
      let π_J : (I₀ → F) → (J → F) := fun d j => ∑ r : I₀, d r * W r.1 j.1
      have hnot_inj : ¬ Function.Injective π_J := by
        intro hinj
        have hle := Fintype.card_le_of_injective π_J hinj
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hJ_card] at hle
        have hlt : m < I₀.card := hm
        exact Nat.not_lt.mpr ((Nat.pow_le_pow_iff_right hq).mp hle) hlt
      have hex_pair : ∃ d₁ d₂ : I₀ → F, d₁ ≠ d₂ ∧ π_J d₁ = π_J d₂ := by
        by_contra! hall
        exact hnot_inj fun d₁ d₂ heq => by_contra fun hne => hall d₁ d₂ hne heq
      rcases hex_pair with ⟨d₁, d₂, hne_d, heq_π⟩
      let c : I₀ → F := d₁ - d₂
      have hc_ne : c ≠ 0 := sub_ne_zero.mpr hne_d
      have hc_zero_J : ∀ j : J, (∑ r : I₀, c r * W r.1 j.1) = 0 := by
        intro j
        have hj := congrFun heq_π j
        dsimp [π_J, c] at hj ⊢
        simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
        exact hj
      have hex_j1 : ∃ j₁ : Fin n, (∑ r : I₀, c r * W r.1 j₁) ≠ 0 := by
        by_contra! hall
        exact hc_ne (chosenRowBasis_indep W c hall)
      rcases hex_j1 with ⟨j₁, hj₁_ne⟩
      have hj₁_notMem : j₁ ∉ J := fun hmem => hj₁_ne (hc_zero_J ⟨j₁, hmem⟩)
      refine ⟨insert j₁ J, Finset.card_insert_of_notMem hj₁_notMem ▸ congrArg (· + 1) hJ_card, ?_⟩
      intro t
      obtain ⟨u, hu⟩ := hJ_surj (fun j : J => t ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
      let α : F := ∑ r : I₀, c r * W r.1 j₁
      let s : F := (t ⟨j₁, Finset.mem_insert_self j₁ J⟩ - ∑ r : I₀, u r * W r.1 j₁) / α
      refine ⟨fun r => u r + s * c r, ?_⟩
      funext ⟨j, hj⟩
      have hlin :
          (∑ r : I₀, (u r + s * c r) * W r.1 j) =
            (∑ r : I₀, u r * W r.1 j) + s * (∑ r : I₀, c r * W r.1 j) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      dsimp only
      rw [hlin]
      rcases Finset.mem_insert.mp hj with rfl | hjJ
      · change (∑ r : I₀, u r * W r.1 j) + s * α = t ⟨j, hj⟩
        dsimp [s]
        rw [div_mul_cancel₀ _ hj₁_ne]
        ring
      · have h0 : (∑ r : I₀, c r * W r.1 j) = 0 := hc_zero_J ⟨j, hjJ⟩
        have hu_j : (∑ r : I₀, u r * W r.1 j) = t ⟨j, hj⟩ := congrFun hu ⟨j, hjJ⟩
        rw [h0, mul_zero, add_zero, hu_j]
  exact hstep I₀.card le_rfl

private noncomputable def chosenColBasis {F : Type} [Field F] [Fintype F] {n : ℕ}
    (W : Fin n → Fin n → F) : Finset (Fin n) :=
  (exists_colSurj_eq_card W).choose

private lemma chosenColBasis_spec {F : Type} [Field F] [Fintype F] {n : ℕ}
    (W : Fin n → Fin n → F) :
    (chosenColBasis W).card = (chosenRowBasis W).card ∧
      Function.Bijective (fun (d : chosenRowBasis W → F) (j : chosenColBasis W) =>
        ∑ r : chosenRowBasis W, d r * W r.1 j.1) := by
  obtain ⟨hcard, hsurj⟩ := (exists_colSurj_eq_card W).choose_spec
  refine ⟨hcard, (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, ?_⟩⟩
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, chosenColBasis, hcard]

private lemma fintype_card_eq_of_instances {α : Type} (i₁ i₂ : Fintype α) :
    @Fintype.card α i₁ = @Fintype.card α i₂ :=
  @Fintype.card_congr α α i₁ i₂ (Equiv.refl α)

/-- **Universal Finite-Field Zero-Product Matrix Bound**:
Over **every** finite field `F` (`[Field F] [Fintype F]`), for every `n : ℕ`,
`Fintype.card (ZeroProd F n) ≤ 2 ^ (2 * n) * (Fintype.card F) ^ (n ^ 2 + n ^ 2 / 4)`. -/
theorem card_matMul_eq_zero_le (F : Type) [Field F] [Fintype F] (n : ℕ) :
    Fintype.card (ZeroProd F n) ≤ 2 ^ (2 * n) * (Fintype.card F) ^ (n ^ 2 + n ^ 2 / 4) := by
  let q := Fintype.card F
  have hq_pos : 1 ≤ q := Fintype.card_pos
  let tag (p : ZeroProd F n) : Finset (Fin n) × Finset (Fin n) :=
    (chosenRowBasis p.1.2, chosenColBasis p.1.2)
  have hfiber : ∀ IJ : Finset (Fin n) × Finset (Fin n),
      ((Finset.univ : Finset (ZeroProd F n)).filter fun p => tag p = IJ).card ≤
        q ^ (n ^ 2 + n ^ 2 / 4) := by
    rintro ⟨I₀, J₀⟩
    let Fib := (Finset.univ : Finset (ZeroProd F n)).filter fun p => tag p = (I₀, J₀)
    by_cases hcard_eq : I₀.card = J₀.card
    · let Ic := (Finset.univ : Finset (Fin n)) \ I₀
      let Target := (I₀ × Fin n → F) × (Ic × J₀ → F) × (Fin n × Ic → F)
      let enc : { p : ZeroProd F n // p ∈ Fib } → Target := fun ⟨p, _⟩ =>
        (fun rj => p.1.2 rj.1.1 rj.2,
         fun ij => p.1.2 ij.1.1 ij.2.1,
         fun ai => p.1.1 ai.1 ai.2.1)
      have henc_inj : Function.Injective enc := by
        rintro ⟨⟨⟨Z₁, W₁⟩, hZW₁⟩, hp₁⟩ ⟨⟨⟨Z₂, W₂⟩, hZW₂⟩, hp₂⟩ heq
        have ht₁ := (Finset.mem_filter.mp hp₁).2
        have ht₂ := (Finset.mem_filter.mp hp₂).2
        rcases Prod.mk.inj ht₁ with ⟨hI₁, hJ₁⟩
        rcases Prod.mk.inj ht₂ with ⟨hI₂, hJ₂⟩
        dsimp only at hI₁ hJ₁ hI₂ hJ₂
        rcases Prod.mk.inj heq with ⟨heq1, hrest⟩
        rcases Prod.mk.inj hrest with ⟨heq2, heq3⟩
        -- 1. `W₁ = W₂` on pivot rows `I₀ × Fin n`.
        have hW_piv : ∀ r ∈ I₀, ∀ j : Fin n, W₁ r j = W₂ r j := fun r hr j =>
          congrFun heq1 (⟨r, hr⟩, j)
        -- 2. `W₁ = W₂` everywhere via injectivity of `π_{J₀}` on `I₀ → F`.
        have hW_all : W₁ = W₂ := by
          funext i j
          by_cases hi : i ∈ I₀
          · exact hW_piv i hi j
          · have hi_c : i ∈ Ic := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
            obtain ⟨c₁, hc₁⟩ := (chosenRowBasis_spec W₁).2 i
            obtain ⟨c₂, hc₂⟩ := (chosenRowBasis_spec W₂).2 i
            have hc₁' : ∀ col : Fin n, W₁ i col = ∑ r : I₀, c₁ r.1 * W₁ r.1 col := by
              intro col
              rw [hc₁ col, hI₁, sum_coe_finset I₀]
            have hc₂' : ∀ col : Fin n, W₂ i col = ∑ r : I₀, c₂ r.1 * W₁ r.1 col := by
              intro col
              rw [hc₂ col, hI₂, sum_coe_finset I₀]
              exact Finset.sum_congr rfl fun r _ => by rw [hW_piv r.1 r.2 col]
            have hbij₁ := (chosenColBasis_spec W₁).2.1
            have hcoeff_eq : (fun r : I₀ => c₁ r.1) = (fun r : I₀ => c₂ r.1) := by
              have hcast :
                  (fun r : chosenRowBasis W₁ => c₁ r.1) =
                    (fun r : chosenRowBasis W₁ => c₂ r.1) := by
                apply hbij₁
                funext jcol
                have hjJ : jcol.1 ∈ J₀ := hJ₁ ▸ jcol.2
                have hcol_eq : W₁ i jcol.1 = W₂ i jcol.1 := congrFun heq2 (⟨i, hi_c⟩, ⟨jcol.1, hjJ⟩)
                have hL : (∑ r : chosenRowBasis W₁, c₁ r.1 * W₁ r.1 jcol.1) = W₁ i jcol.1 := by
                  rw [hc₁ jcol.1, sum_coe_finset (chosenRowBasis W₁)]
                have hR : (∑ r : chosenRowBasis W₁, c₂ r.1 * W₁ r.1 jcol.1) = W₂ i jcol.1 := by
                  rw [hc₂ jcol.1, hI₂, ← hI₁, sum_coe_finset (chosenRowBasis W₁)]
                  exact Finset.sum_congr rfl fun r _ => by rw [hW_piv r.1 (hI₁ ▸ r.2) jcol.1]
                dsimp only
                rw [hL, hR, hcol_eq]
              funext r
              exact congrFun hcast ⟨r.1, hI₁.symm ▸ r.2⟩
            rw [hc₁' j, hc₂' j]
            exact Finset.sum_congr rfl fun r _ => by rw [congrFun hcoeff_eq r]
        subst hW_all
        -- 3. `Z₁ = Z₂` from `(Z₁ - Z₂) * W₁ = 0`, agreement outside `I₀`, and `chosenRowBasis_indep`.
        have hZ_all : Z₁ = Z₂ := by
          funext a i
          by_cases hi : i ∈ I₀
          · have hdiff_out : ∀ x ∉ I₀, Z₁ a x - Z₂ a x = 0 := fun x hx =>
              sub_eq_zero.mpr
                (congrFun heq3 (a, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩))
            have hrow_zero : ∀ j : Fin n,
                (∑ r : chosenRowBasis W₁, (Z₁ a r.1 - Z₂ a r.1) * W₁ r.1 j) = 0 := by
              intro j
              have hz1 := hZW₁ a j
              have hz2 := hZW₂ a j
              have hsub : (∑ x : Fin n, (Z₁ a x - Z₂ a x) * W₁ x j) = 0 := by
                simp_rw [sub_mul, Finset.sum_sub_distrib, hz1, hz2, sub_self]
              rw [← hsub]
              rw [← Finset.sum_sdiff (I₀.subset_univ)]
              have hout0 : (∑ x ∈ Finset.univ \ I₀, (Z₁ a x - Z₂ a x) * W₁ x j) = 0 := by
                refine Finset.sum_eq_zero fun x hx => ?_
                rw [hdiff_out x (Finset.mem_sdiff.mp hx).2, zero_mul]
              rw [hout0, zero_add, ← hI₁, sum_coe_finset (chosenRowBasis W₁)]
            have hind := chosenRowBasis_indep W₁ (fun r => Z₁ a r.1 - Z₂ a r.1) hrow_zero
            exact sub_eq_zero.mp (congrFun hind ⟨i, hI₁.symm ▸ hi⟩)
          · exact congrFun heq3 (a, ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        subst hZ_all
        rfl
      have hcard_fib : Fib.card ≤ Fintype.card Target := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective enc henc_inj
      refine hcard_fib.trans ?_
      let k := I₀.card
      have hk_le : k ≤ n := by
        simpa using Finset.card_le_univ I₀
      have hIc_card : Ic.card = n - k := by
        dsimp [Ic, k]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ, Fintype.card_fin]
      have hTarget_card : Fintype.card Target = q ^ (k * n + (n - k) * k + n * (n - k)) := by
        dsimp [Target, q]
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin,
          hIc_card, ← hcard_eq]
        change q ^ (k * n) * (q ^ ((n - k) * k) * q ^ (n * (n - k))) = _
        rw [← pow_add, ← pow_add, Nat.add_assoc]
      rw [hTarget_card]
      apply Nat.pow_le_pow_right hq_pos
      have hexp_eq : k * n + (n - k) * k + n * (n - k) = n ^ 2 + k * (n - k) := by
        have h1 : k * n + n * (n - k) = n ^ 2 := by
          rw [Nat.mul_comm k n, ← Nat.mul_add, Nat.add_sub_of_le hk_le, sq]
        have hcomm : (n - k) * k = k * (n - k) := Nat.mul_comm _ _
        omega
      have hquarter : k * (n - k) ≤ n ^ 2 / 4 := by
        have h4 : 4 * (k * (n - k)) ≤ n ^ 2 := by
          have hsub : k + (n - k) = n := Nat.add_sub_of_le hk_le
          nlinarith [sq_nonneg ((k : ℤ) - ((n - k : ℕ) : ℤ))]
        omega
      omega
    · have hempty : Fib = ∅ := by
        ext p
        simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro htag
        rcases Prod.mk.inj htag with ⟨hI, hJ⟩
        exact hcard_eq (hI ▸ hJ ▸ (chosenColBasis_spec p.1.2).1.symm)
      change Fib.card ≤ _
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  have hpart :
      Fintype.card (ZeroProd F n) =
        ∑ IJ : Finset (Fin n) × Finset (Fin n),
          ((Finset.univ : Finset (ZeroProd F n)).filter fun p => tag p = IJ).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun p _ => Finset.mem_univ (tag p)
  rw [hpart]
  calc
    (∑ IJ : Finset (Fin n) × Finset (Fin n),
        ((Finset.univ : Finset (ZeroProd F n)).filter fun p => tag p = IJ).card)
      ≤ ∑ _IJ : Finset (Fin n) × Finset (Fin n), q ^ (n ^ 2 + n ^ 2 / 4) :=
        Finset.sum_le_sum fun IJ _ => hfiber IJ
    _ = Fintype.card (Finset (Fin n) × Finset (Fin n)) * q ^ (n ^ 2 + n ^ 2 / 4) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 2 ^ (2 * n) * q ^ (n ^ 2 + n ^ 2 / 4) := by
      simp [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, two_mul, pow_add]

/-! ## Section 4: Pure-`ℤ` Walsh–Hadamard Agreement & Multi-Entry Full-Cube Interference Bounds -/

/-- Functional matrix multiplication target map `(Fin n × Fin n → K) ⊕ (Fin n × Fin n → K) → (Fin n × Fin n → K)`
written on `MatMulVar n n n → K`. -/
def matMulMap (K : Type) [CommRing K] (n : ℕ)
    (z : MatMulVar n n n → K) (ij : Fin n × Fin n) : K :=
  ∑ k : Fin n, z (.inl (ij.1, k)) * z (.inr (k, ij.2))

private def chi2 (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

private lemma chi2_add (u v : ZMod 2) : chi2 (u + v) = chi2 u * chi2 v := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma chi2_le_one (u : ZMod 2) : chi2 u ≤ 1 := by
  fin_cases u <;> decide

private lemma chi2_sum {α : Type} (s : Finset α) (f : α → ZMod 2) :
    chi2 (∑ x ∈ s, f x) = ∏ x ∈ s, chi2 (f x) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, chi2_add, ih, Finset.prod_insert ha]

private lemma chi2_orthogonality {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (V : Idx → ZMod 2) :
    (∑ Λ : Idx → ZMod 2, chi2 (∑ u : Idx, Λ u * V u)) =
      if V = 0 then (2 : ℤ) ^ Fintype.card Idx else 0 := by
  simp_rw [chi2_sum]
  rw [(Fintype.prod_sum (fun (u : Idx) (b : ZMod 2) => chi2 (b * V u))).symm]
  have hcoord : ∀ v : ZMod 2, (∑ b : ZMod 2, chi2 (b * v)) = if v = 0 then 2 else 0 := by
    intro v
    fin_cases v <;> decide
  simp_rw [hcoord]
  by_cases hV : V = 0
  · subst hV
    simp [Finset.prod_const]
  · simp only [hV, ↓reduceIte]
    have hex : ∃ u₀ : Idx, V u₀ ≠ 0 := by
      by_contra! hall
      exact hV (funext hall)
    rcases hex with ⟨u₀, hu₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hu₀])

/-- **Pure-`ℤ` Walsh–Hadamard `𝔽₂` Matrix-Multiplication Affine Agreement Theorem**:
Every pure `𝔽₂`-affine map `A : Fin n × Fin n → PureAffine (ZMod 2) (MatMulVar n n n)` agrees with
`n × n` `𝔽₂`-matrix multiplication `matMulMap (ZMod 2) n` on at most
`2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4)` inputs of the `2 ^ (2 * n ^ 2)`-point Boolean cube. -/
theorem f2_matMul_affine_agreement_le (n : ℕ)
    (A : Fin n × Fin n → PureAffine (ZMod 2) (MatMulVar n n n)) :
    ((Finset.univ : Finset (MatMulVar n n n → ZMod 2)).filter fun z =>
      PureAffine.evalVec A z = matMulMap (ZMod 2) n z).card ≤
      2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4) := by
  let S := (Finset.univ : Finset (MatMulVar n n n → ZMod 2)).filter fun z =>
    PureAffine.evalVec A z = matMulMap (ZMod 2) n z
  let eqvIn : ((Fin n × Fin n → ZMod 2) × (Fin n × Fin n → ZMod 2)) ≃
      (MatMulVar n n n → ZMod 2) :=
    { toFun := fun p => Sum.elim p.1 p.2
      invFun := fun z => (fun pq => z (.inl pq), fun qr => z (.inr qr))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun z => by funext v; cases v <;> rfl }
  -- Express `(2 : ℤ)^(n^2) * S.card` via Walsh–Hadamard characters over `Λ : Fin n × Fin n → ZMod 2`.
  have hWH :
      (2 : ℤ) ^ (n ^ 2) * (S.card : ℤ) =
        ∑ Λ : Fin n × Fin n → ZMod 2,
          ∑ Y : Fin n × Fin n → ZMod 2,
            ∑ X : Fin n × Fin n → ZMod 2,
              chi2 (∑ ij : Fin n × Fin n,
                Λ ij * (matMulMap (ZMod 2) n (Sum.elim X Y) ij +
                  (A ij).eval (Sum.elim X Y))) := by
    have hcard_idx : Fintype.card (Fin n × Fin n) = n ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_fin, sq]
    trans (∑ z : MatMulVar n n n → ZMod 2,
        if PureAffine.evalVec A z = matMulMap (ZMod 2) n z then (2 : ℤ) ^ (n ^ 2) else 0)
    · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      have hfilt_eq :
          ((Finset.univ : Finset (MatMulVar n n n → ZMod 2)).filter fun z =>
            PureAffine.evalVec A z = matMulMap (ZMod 2) n z).card = S.card := by
        congr 1
      rw [hfilt_eq]
      ring
    · trans (∑ z : MatMulVar n n n → ZMod 2,
          ∑ Λ : Fin n × Fin n → ZMod 2,
            chi2 (∑ ij : Fin n × Fin n,
              Λ ij * (matMulMap (ZMod 2) n z ij + (A ij).eval z)))
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [chi2_orthogonality, hcard_idx]
        have hiff : (fun ij => matMulMap (ZMod 2) n z ij + (A ij).eval z) = 0 ↔
            PureAffine.evalVec A z = matMulMap (ZMod 2) n z := by
          constructor
          · intro h0
            funext ij
            have hij : matMulMap (ZMod 2) n z ij + (A ij).eval z = 0 := congrFun h0 ij
            have hadd : (matMulMap (ZMod 2) n z ij + (A ij).eval z) + matMulMap (ZMod 2) n z ij =
                0 + matMulMap (ZMod 2) n z ij := congrArg (· + matMulMap (ZMod 2) n z ij) hij
            rwa [add_right_comm, zmod2_add_self, zero_add, zero_add] at hadd
          · intro heq
            funext ij
            have hij : (A ij).eval z = matMulMap (ZMod 2) n z ij := congrFun heq ij
            change matMulMap (ZMod 2) n z ij + (A ij).eval z = 0
            rw [hij, zmod2_add_self]
        by_cases hc : PureAffine.evalVec A z = matMulMap (ZMod 2) n z
        · simp [hc, hiff.mpr hc]
        · have hnc : ¬ ((fun ij => matMulMap (ZMod 2) n z ij + (A ij).eval z) = 0) :=
            fun h => hc (hiff.mp h)
          simp [hc, hnc]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Λ _ => ?_
        rw [← eqvIn.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        rfl
  -- Bound each `Λ`-term by `(2 : ℤ)^(n^2)` times the zero-product fiber of `Λ`.
  have hΛ_bound : ∀ Λ : Fin n × Fin n → ZMod 2,
      (∑ Y : Fin n × Fin n → ZMod 2,
        ∑ X : Fin n × Fin n → ZMod 2,
          chi2 (∑ ij : Fin n × Fin n,
            Λ ij * (matMulMap (ZMod 2) n (Sum.elim X Y) ij +
              (A ij).eval (Sum.elim X Y)))) ≤
      (2 : ℤ) ^ (n ^ 2) *
        (((Finset.univ : Finset (Fin n → Fin n → ZMod 2)).filter fun W =>
          ∀ i q : Fin n, (∑ j : Fin n, Λ (i, j) * W j q) = 0).card : ℤ) := by
    intro Λ
    let ψ (Y : Fin n × Fin n → ZMod 2) : ZMod 2 :=
      ∑ ij : Fin n × Fin n,
        Λ ij * ((A ij).const + ∑ qr : Fin n × Fin n, (A ij).lin (.inr qr) * Y qr)
    let D (Y : Fin n × Fin n → ZMod 2) (pq : Fin n × Fin n) : ZMod 2 :=
      (∑ j : Fin n, Λ (pq.1, j) * Y (pq.2, j)) +
        (∑ ij : Fin n × Fin n, Λ ij * (A ij).lin (.inl pq))
    have hphase : ∀ X Y : Fin n × Fin n → ZMod 2,
        (∑ ij : Fin n × Fin n,
          Λ ij * (matMulMap (ZMod 2) n (Sum.elim X Y) ij + (A ij).eval (Sum.elim X Y))) =
        ψ Y + ∑ pq : Fin n × Fin n, X pq * D Y pq := by
      intro X Y
      unfold matMulMap PureAffine.eval
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      have h1 :
          (∑ ij : Fin n × Fin n,
              Λ ij * ((∑ k : Fin n, X (ij.1, k) * Y (k, ij.2)) +
                ((A ij).const + ((∑ pq : Fin n × Fin n, (A ij).lin (.inl pq) * X pq) +
                  (∑ qr : Fin n × Fin n, (A ij).lin (.inr qr) * Y qr))))) =
            ψ Y +
              (∑ ij : Fin n × Fin n, ∑ k : Fin n, Λ ij * X (ij.1, k) * Y (k, ij.2)) +
              (∑ ij : Fin n × Fin n, ∑ pq : Fin n × Fin n,
                Λ ij * (A ij).lin (.inl pq) * X pq) := by
        dsimp [ψ]
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        ring
      rw [h1]
      have hbilin :
          (∑ ij : Fin n × Fin n, ∑ k : Fin n, Λ ij * X (ij.1, k) * Y (k, ij.2)) =
            ∑ pq : Fin n × Fin n, X pq * ∑ j : Fin n, Λ (pq.1, j) * Y (pq.2, j) := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      have hlinX :
          (∑ ij : Fin n × Fin n, ∑ pq : Fin n × Fin n,
              Λ ij * (A ij).lin (.inl pq) * X pq) =
            ∑ pq : Fin n × Fin n, X pq * ∑ ij : Fin n × Fin n, Λ ij * (A ij).lin (.inl pq) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij _ => by ring
      rw [hbilin, hlinX, add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun pq _ => ?_
      dsimp [D]
      ring
    have hcard_idx : Fintype.card (Fin n × Fin n) = n ^ 2 := by
      simp [Fintype.card_prod, Fintype.card_fin, sq]
    let SolY := (Finset.univ : Finset (Fin n × Fin n → ZMod 2)).filter fun Y => D Y = 0
    have hinner : ∀ Y : Fin n × Fin n → ZMod 2,
        (∑ X : Fin n × Fin n → ZMod 2,
          chi2 (∑ ij : Fin n × Fin n,
            Λ ij * (matMulMap (ZMod 2) n (Sum.elim X Y) ij +
              (A ij).eval (Sum.elim X Y)))) ≤
        if Y ∈ SolY then (2 : ℤ) ^ (n ^ 2) else 0 := by
      intro Y
      simp_rw [hphase _ Y, chi2_add]
      rw [← Finset.mul_sum, chi2_orthogonality (D Y), hcard_idx]
      by_cases hD : D Y = 0
      · have hmem : Y ∈ SolY := Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hD⟩
        simp only [hD, hmem, ↓reduceIte]
        have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (n ^ 2) := by positivity
        nlinarith [chi2_le_one (ψ Y)]
      · have hnot : Y ∉ SolY := fun hm => hD (Finset.mem_filter.mp hm).2
        simp [hD, hnot]
    have hsumY :
        (∑ Y : Fin n × Fin n → ZMod 2,
          ∑ X : Fin n × Fin n → ZMod 2,
            chi2 (∑ ij : Fin n × Fin n,
              Λ ij * (matMulMap (ZMod 2) n (Sum.elim X Y) ij +
                (A ij).eval (Sum.elim X Y)))) ≤
        (2 : ℤ) ^ (n ^ 2) * (SolY.card : ℤ) := by
      refine (Finset.sum_le_sum fun Y _ => hinner Y).trans_eq ?_
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      ring
    refine hsumY.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast (show SolY.card ≤
        ((Finset.univ : Finset (Fin n → Fin n → ZMod 2)).filter fun W =>
          ∀ i q : Fin n, (∑ j : Fin n, Λ (i, j) * W j q) = 0).card by
      by_cases hne : SolY.Nonempty
      · rcases hne with ⟨Y₀, hY₀⟩
        have hDY₀ : D Y₀ = 0 := (Finset.mem_filter.mp hY₀).2
        refine Finset.card_le_card_of_injOn
          (fun Y => fun j q => Y (q, j) + Y₀ (q, j)) ?_ ?_
        · intro Y hY
          have hDY : D Y = 0 := (Finset.mem_filter.mp hY).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i q => ?_⟩
          have h1 : D Y (i, q) + D Y₀ (i, q) = 0 := by
            have e1 : D Y (i, q) = 0 := congrFun hDY (i, q)
            have e2 : D Y₀ (i, q) = 0 := congrFun hDY₀ (i, q)
            rw [e1, e2, add_zero]
          dsimp [D] at h1
          have hcancel :
              ((∑ j : Fin n, Λ (i, j) * Y (q, j)) +
                (∑ ij : Fin n × Fin n, Λ ij * (A ij).lin (.inl (i, q)))) +
              ((∑ j : Fin n, Λ (i, j) * Y₀ (q, j)) +
                (∑ ij : Fin n × Fin n, Λ ij * (A ij).lin (.inl (i, q)))) =
              ∑ j : Fin n, Λ (i, j) * (Y (q, j) + Y₀ (q, j)) := by
            have hdup := zmod2_add_self (∑ ij : Fin n × Fin n, Λ ij * (A ij).lin (.inl (i, q)))
            have hcomb :
                (∑ j : Fin n, Λ (i, j) * Y (q, j)) + (∑ j : Fin n, Λ (i, j) * Y₀ (q, j)) =
                  ∑ j : Fin n, Λ (i, j) * (Y (q, j) + Y₀ (q, j)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => (mul_add _ _ _).symm
            calc
              ((∑ j : Fin n, Λ (i, j) * Y (q, j)) +
                  (∑ ij : Fin n × Fin n, Λ ij * (A ij).lin (.inl (i, q)))) +
                ((∑ j : Fin n, Λ (i, j) * Y₀ (q, j)) +
                  (∑ ij : Fin n × Fin n, Λ ij * (A ij).lin (.inl (i, q))))
                = ((∑ j : Fin n, Λ (i, j) * Y (q, j)) + (∑ j : Fin n, Λ (i, j) * Y₀ (q, j))) +
                    ((∑ ij : Fin n × Fin n, Λ ij * (A ij).lin (.inl (i, q))) +
                      (∑ ij : Fin n × Fin n, Λ ij * (A ij).lin (.inl (i, q)))) := by ring
              _ = ∑ j : Fin n, Λ (i, j) * (Y (q, j) + Y₀ (q, j)) := by
                rw [hcomb, hdup, add_zero]
          rwa [hcancel] at h1
        · intro Y₁ _ Y₂ _ heq
          funext ⟨q, j⟩
          have hjq : Y₁ (q, j) + Y₀ (q, j) = Y₂ (q, j) + Y₀ (q, j) :=
            congrFun (congrFun heq j) q
          have hadd : (Y₁ (q, j) + Y₀ (q, j)) + Y₀ (q, j) =
              (Y₂ (q, j) + Y₀ (q, j)) + Y₀ (q, j) := congrArg (· + Y₀ (q, j)) hjq
          rwa [add_assoc, zmod2_add_self, add_zero, add_assoc, zmod2_add_self, add_zero] at hadd
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _)
  -- Sum `hΛ_bound` over all `Λ` and recognize `Fintype.card (ZeroProd (ZMod 2) n)`.
  have htot_int :
      (2 : ℤ) ^ (n ^ 2) * (S.card : ℤ) ≤
        (2 : ℤ) ^ (n ^ 2) * (Fintype.card (ZeroProd (ZMod 2) n) : ℤ) := by
    rw [hWH]
    refine (Finset.sum_le_sum fun Λ _ => hΛ_bound Λ).trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    have hsum_zeroProd :
        (∑ Λ : Fin n × Fin n → ZMod 2,
          ((Finset.univ : Finset (Fin n → Fin n → ZMod 2)).filter fun W =>
            ∀ i q : Fin n, (∑ j : Fin n, Λ (i, j) * W j q) = 0).card) =
        Fintype.card (ZeroProd (ZMod 2) n) := by
      let eqvM : (Fin n × Fin n → ZMod 2) ≃ (Fin n → Fin n → ZMod 2) :=
        { toFun := fun Λ i j => Λ (i, j)
          invFun := fun Z ij => Z ij.1 ij.2
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← eqvM.symm.sum_comp]
      simp only [eqvM, Equiv.coe_fn_symm_mk]
      simp_rw [← Fintype.card_coe]
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr
        { toFun := fun ⟨Z, ⟨W, hW⟩⟩ => ⟨(Z, W), (Finset.mem_filter.mp hW).2⟩
          invFun := fun ⟨⟨Z, W⟩, hZW⟩ => ⟨Z, ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ W, hZW⟩⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    exact_mod_cast hsum_zeroProd
  have hpos_2n : (0 : ℤ) < (2 : ℤ) ^ (n ^ 2) := by positivity
  have hS_le : S.card ≤ Fintype.card (ZeroProd (ZMod 2) n) := by
    exact_mod_cast le_of_mul_le_mul_left htot_int hpos_2n
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hzp := card_matMul_eq_zero_le (ZMod 2) n
  rw [hcard2] at hzp
  exact hS_le.trans ((fintype_card_eq_of_instances _ _).le.trans hzp)

/-- **Unbounded-Fan-In, Arbitrary-Depth Full-Cube XOR–AND Matrix Multiplication Lower Bound
(`(51 / 40) n² - O(n)` / `> (5 / 4) n²`)**:
Every arbitrary-depth, arbitrary-fan-in XOR–AND circuit
`C : UnboundedFuncCircuit (ZMod 2) (MatMulVar n n n) (Fin n × Fin n)` computing `n × n`
`𝔽₂`-matrix multiplication on the full Boolean cube satisfies
`17 * (n ^ 2 - n ^ 2 / 4 - 2 * n) ≤ 10 * C.size` and `51 * n ^ 2 - 136 * n ≤ 40 * C.size`
(uniformly over **all** per-gate fan-in assignments `C.fanIn : Fin C.size → ℕ`). -/
theorem unboundedXorAnd_fullCube_matMul_lower {n : ℕ}
    (C : UnboundedFuncCircuit (ZMod 2) (MatMulVar n n n) (Fin n × Fin n))
    (hcomp : ∀ z : MatMulVar n n n → ZMod 2, C.outVal z = matMulMap (ZMod 2) n z) :
    17 * (n ^ 2 - n ^ 2 / 4 - 2 * n) ≤ 10 * C.size ∧
      51 * n ^ 2 - 136 * n ≤ 40 * C.size := by
  obtain ⟨A, hagr⟩ := unboundedXorAnd_exists_affine_agreement C (matMulMap (ZMod 2) n)
  have hA_le := f2_matMul_affine_agreement_le n A
  have hcomb :
      2 ^ C.size * 2 ^ (2 * n ^ 2) ≤
        3 ^ C.size * (2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4)) := by
    have hcard_full : Fintype.card (MatMulVar n n n → ZMod 2) = 2 ^ (2 * n ^ 2) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring_nf
    refine le_trans ?_ (hagr.trans (Nat.mul_le_mul_left _ ?_))
    · apply Nat.mul_le_mul_left
      rw [← hcard_full, ← Finset.card_univ]
      refine Finset.card_le_card fun z _ => ?_
      simp [hcomp z]
    · refine le_trans ?_ hA_le
      refine Finset.card_le_card fun z hz => ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
  have h1 : 17 * (n ^ 2 - n ^ 2 / 4 - 2 * n) ≤ 10 * C.size := by
    by_cases htriv : n ^ 2 - n ^ 2 / 4 - 2 * n = 0
    · rw [htriv]; simp
    · have hle_exp : 2 * n + (n ^ 2 + n ^ 2 / 4) ≤ 2 * n ^ 2 := by omega
      let Δ := n ^ 2 - n ^ 2 / 4 - 2 * n
      have hsplit_exp : 2 * n ^ 2 = Δ + (2 * n + (n ^ 2 + n ^ 2 / 4)) := by
        dsimp [Δ]; omega
      have hpow_cancel : 2 ^ (C.size + Δ) ≤ 3 ^ C.size := by
        have hpos_den : 0 < 2 ^ (2 * n + (n ^ 2 + n ^ 2 / 4)) := Nat.two_pow_pos _
        have hmul :
            2 ^ (C.size + Δ) * 2 ^ (2 * n + (n ^ 2 + n ^ 2 / 4)) ≤
              3 ^ C.size * 2 ^ (2 * n + (n ^ 2 + n ^ 2 / 4)) := by
          calc
            2 ^ (C.size + Δ) * 2 ^ (2 * n + (n ^ 2 + n ^ 2 / 4))
              = 2 ^ C.size * 2 ^ (Δ + (2 * n + (n ^ 2 + n ^ 2 / 4))) := by
                rw [pow_add 2 C.size Δ, mul_assoc, ← pow_add 2 Δ]
            _ = 2 ^ C.size * 2 ^ (2 * n ^ 2) := by rw [← hsplit_exp]
            _ ≤ 3 ^ C.size * (2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4)) := hcomb
            _ = 3 ^ C.size * 2 ^ (2 * n + (n ^ 2 + n ^ 2 / 4)) := by rw [← pow_add]
        exact Nat.le_of_mul_le_mul_right hmul hpos_den
      -- Raise to the `17`-th power and apply `3^17 = 129140163 ≤ 134217728 = 2^27`.
      have h3_17 : (3 : ℕ) ^ 17 ≤ 2 ^ 27 := by norm_num
      have hpow17 : 2 ^ (17 * (C.size + Δ)) ≤ 2 ^ (27 * C.size) := by
        calc
          2 ^ (17 * (C.size + Δ)) = (2 ^ (C.size + Δ)) ^ 17 := by
            rw [← pow_mul, mul_comm]
          _ ≤ (3 ^ C.size) ^ 17 := Nat.pow_le_pow_left hpow_cancel 17
          _ = (3 ^ 17) ^ C.size := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ (2 ^ 27) ^ C.size := Nat.pow_le_pow_left h3_17 C.size
          _ = 2 ^ (27 * C.size) := by rw [← pow_mul]
      have hexp17 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow17
      change 17 * Δ ≤ 10 * C.size
      omega
  refine ⟨h1, ?_⟩
  have hdiv4 : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
  omega

/-- **Unbounded-Fan-In Full-Cube Depth-3 `Σ_⊕ Π_∧^{[d]} Σ_⊕` Lower Bound (`(51 / 40) n² - O(n)`)**:
Uniformly for **every** middle AND fan-in `d : ℕ` (including `d = Θ(log n)`, `d = n`, or `d = n²`),
every depth-3 `SigmaPiSigmaCircuit (ZMod 2) d` computing `n × n` `𝔽₂`-matrix multiplication on the
full cube satisfies `17 * (n ^ 2 - n ^ 2 / 4 - 2 * n) ≤ 10 * C.numGates` and
`51 * n ^ 2 - 136 * n ≤ 40 * C.numGates`. -/
theorem sigmaPiSigma_fullCube_matMul_lower {n d : ℕ}
    (C : SigmaPiSigmaCircuit (ZMod 2) d (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n))
    (hcomp : ∀ (X Y : Fin n × Fin n → ZMod 2) (ij : Fin n × Fin n),
      C.eval X Y ij = ∑ k : Fin n, X (ij.1, k) * Y (k, ij.2)) :
    17 * (n ^ 2 - n ^ 2 / 4 - 2 * n) ≤ 10 * C.numGates ∧
      51 * n ^ 2 - 136 * n ≤ 40 * C.numGates := by
  have h := unboundedXorAnd_fullCube_matMul_lower C.toUnboundedFunc fun z => by
    funext ij
    let X : Fin n × Fin n → ZMod 2 := fun pq => z (.inl pq)
    let Y : Fin n × Fin n → ZMod 2 := fun qr => z (.inr qr)
    have hz : z = Sum.elim X Y := by funext v; cases v <;> rfl
    rw [hz, SigmaPiSigmaCircuit.toUnboundedFunc_outVal, hcomp]
    rfl
  simpa [SigmaPiSigmaCircuit.toUnboundedFunc] using h

/-- **Separation of Full-Cube vs. `≤ 1`-Hot Depth-3 `Σ_⊕ Π_∧^{[d]} Σ_⊕` Complexity (`M > n²`)**:
For every `n ≥ 13` and **every** fan-in `d : ℕ`, every depth-3 `Σ_⊕ Π_∧^{[d]} Σ_⊕` circuit `C`
computing `n × n` `𝔽₂`-matrix multiplication on the full cube satisfies `n ^ 2 < C.numGates`
(strictly separating full-cube multi-entry matrix multiplication from our Wave-1 `≤ 1`-hot circuit
`exists_xorAndXor_oneHot_n_sq`, which achieves `numGates = n ^ 2` at `d = ⌈log₂ n⌉ + 2`). -/
theorem sigmaPiSigma_fullCube_gt_n_sq {n d : ℕ} (hn : 13 ≤ n)
    (C : SigmaPiSigmaCircuit (ZMod 2) d (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n))
    (hcomp : ∀ (X Y : Fin n × Fin n → ZMod 2) (ij : Fin n × Fin n),
      C.eval X Y ij = ∑ k : Fin n, X (ij.1, k) * Y (k, ij.2)) :
    n ^ 2 < C.numGates := by
  have h := (sigmaPiSigma_fullCube_matMul_lower C hcomp).2
  have hgt : 40 * n ^ 2 < 51 * n ^ 2 - 136 * n := by
    have : 136 * n < 11 * n ^ 2 := by nlinarith
    omega
  omega

/-- **`> (5 / 4) n²` Unbounded-Fan-In Full-Cube Depth-3 `Σ_⊕ Π_∧^{[d]} Σ_⊕` Lower Bound**:
For every `n ≥ 137` and **every** fan-in `d : ℕ`, `5 * n ^ 2 < 4 * C.numGates`. -/
theorem sigmaPiSigma_fullCube_gt_five_fourths_n_sq {n d : ℕ} (hn : 137 ≤ n)
    (C : SigmaPiSigmaCircuit (ZMod 2) d (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n))
    (hcomp : ∀ (X Y : Fin n × Fin n → ZMod 2) (ij : Fin n × Fin n),
      C.eval X Y ij = ∑ k : Fin n, X (ij.1, k) * Y (k, ij.2)) :
    5 * n ^ 2 < 4 * C.numGates := by
  have h := (sigmaPiSigma_fullCube_matMul_lower C hcomp).2
  have hgt : 50 * n ^ 2 < 51 * n ^ 2 - 136 * n := by
    have : 136 * n < n ^ 2 := by nlinarith
    omega
  omega

/-- **Full-Cube Multi-Entry Lower Bound for `SixVsSeven.Circuit` Exceeding `n² + 2 n` (`n ≥ 20`)**:
Every unrestricted fan-in-2 XOR–AND circuit `C : SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n)`
computing `n × n` `𝔽₂`-matrix multiplication on the full cube satisfies
`51 * n ^ 2 - 136 * n ≤ 40 * C.size`, and in particular `n ^ 2 + 2 * n < C.size` for all `n ≥ 20`
(strictly exceeding our Wave-1 depth-3 `≤ 1`-hot ceiling `n ^ 2 + 2 * n`). -/
theorem sixVsSeven_fullCube_matMul_lower {n : ℕ}
    (C : SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n))
    (hcomp : ∀ (X Y : Fin n × Fin n → ZMod 2) (ij : Fin n × Fin n),
      C.outVal (Sum.elim X Y) ij = ∑ k : Fin n, X (ij.1, k) * Y (k, ij.2)) :
    51 * n ^ 2 - 136 * n ≤ 40 * C.size ∧ (20 ≤ n → n ^ 2 + 2 * n < C.size) := by
  have h := unboundedXorAnd_fullCube_matMul_lower (SixVsSeven.Circuit.toUnboundedFunc C) fun z => by
    rw [SixVsSeven.Circuit.toUnboundedFunc_outVal]
    funext ij
    let X : Fin n × Fin n → ZMod 2 := fun pq => z (.inl pq)
    let Y : Fin n × Fin n → ZMod 2 := fun qr => z (.inr qr)
    have hz : z = Sum.elim X Y := by funext v; cases v <;> rfl
    rw [hz, hcomp]
    rfl
  dsimp [SixVsSeven.Circuit.toUnboundedFunc] at h
  refine ⟨h.2, fun hn => ?_⟩
  have hgt : 40 * (n ^ 2 + 2 * n) < 51 * n ^ 2 - 136 * n := by
    have : 216 * n < 11 * n ^ 2 := by nlinarith
    omega
  omega

/-! ### General Finite-Field `𝔽_q` Cauchy–Schwarz Agreement & Uniform `(3 / 8) n²` Functional Bound -/

private lemma nat_sq_sum_le_card_mul_sum_sq {α : Type} [Fintype α] (f : α → ℕ) :
    (∑ x : α, f x) ^ 2 ≤ Fintype.card α * ∑ x : α, (f x) ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ x : α, ∑ y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ x : α, ∑ y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
        2 * ((Fintype.card α : ℤ) * (∑ x : α, (f x : ℤ) ^ 2) - (∑ x : α, (f x : ℤ)) ^ 2) := by
    have h1 : ∀ x : α,
        (∑ y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
          (Fintype.card α : ℤ) * (f x : ℤ) ^ 2 + (∑ y : α, (f y : ℤ) ^ 2) -
            2 * (f x : ℤ) * (∑ y : α, (f y : ℤ)) := by
      intro x
      have hterm : ∀ y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
          (f x : ℤ) ^ 2 + (f y : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) := fun _ => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 :
        (∑ x : α, 2 * (f x : ℤ) * ∑ y : α, (f y : ℤ)) =
          2 * (∑ x : α, (f x : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul, sq]
      have hpull : (∑ x : α, 2 * (f x : ℤ)) = 2 * ∑ x : α, (f x : ℤ) :=
        (Finset.mul_sum _ _ _).symm
      rw [hpull, mul_assoc]
    rw [h2]
    ring
  rw [hexp] at hnn
  have hle_int : (∑ x : α, (f x : ℤ)) ^ 2 ≤ (Fintype.card α : ℤ) * ∑ x : α, (f x : ℤ) ^ 2 := by
    linarith
  exact_mod_cast hle_int

/-- Over **every** finite field `F` (`q = Fintype.card F`), every `F`-affine map `A` agrees with
`n × n` `F`-matrix multiplication on a set `S` satisfying
`S.card ^ 2 ≤ 2 ^ (2 * n) * q ^ (3 * n ^ 2 + n ^ 2 / 4)`. -/
theorem fq_matMul_affine_agreement_sq_le (F : Type) [Field F] [Fintype F] (n : ℕ)
    (A : Fin n × Fin n → PureAffine F (MatMulVar n n n)) :
    ((Finset.univ : Finset (MatMulVar n n n → F)).filter fun z =>
      PureAffine.evalVec A z = matMulMap F n z).card ^ 2 ≤
      2 ^ (2 * n) * (Fintype.card F) ^ (3 * n ^ 2 + n ^ 2 / 4) := by
  let q := Fintype.card F
  let S := (Finset.univ : Finset (MatMulVar n n n → F)).filter fun z =>
    PureAffine.evalVec A z = matMulMap F n z
  let S_pair : Finset ((Fin n × Fin n → F) × (Fin n × Fin n → F)) :=
    Finset.univ.filter fun p =>
      PureAffine.evalVec A (Sum.elim p.1 p.2) = matMulMap F n (Sum.elim p.1 p.2)
  have hS_eq : S.card = S_pair.card := by
    refine Finset.card_bij (fun z _ => (fun pq => z (.inl pq), fun qr => z (.inr qr))) ?_ ?_ ?_
    · intro z hz
      have h := (Finset.mem_filter.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hz_id : Sum.elim (fun pq => z (.inl pq)) (fun qr => z (.inr qr)) = z := by
        funext v; cases v <;> rfl
      rw [hz_id, h]
    · intro z₁ _ z₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      funext v
      cases v with
      | inl pq => exact congrFun h1 pq
      | inr qr => exact congrFun h2 qr
    · intro ⟨X, Y⟩ hp
      have h := (Finset.mem_filter.mp hp).2
      exact ⟨Sum.elim X Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  rw [hS_eq]
  let sliceX (X : Fin n × Fin n → F) : Finset (Fin n × Fin n → F) :=
    Finset.univ.filter fun Y => (X, Y) ∈ S_pair
  have hsum_slice : S_pair.card = ∑ X : Fin n × Fin n → F, (sliceX X).card := by
    dsimp only [S_pair, sliceX]
    simp only [Finset.card_filter, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fintype.sum_prod_type]
  have hCS := nat_sq_sum_le_card_mul_sum_sq (fun X => (sliceX X).card)
  rw [← hsum_slice] at hCS
  have hcardX : Fintype.card (Fin n × Fin n → F) = q ^ (n ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, sq]
  rw [hcardX] at hCS
  -- Rewrite `∑ X, (sliceX X).card ^ 2 = ∑ Y₁, ∑ Y₂, (interY Y₁ Y₂).card`.
  let interY (Y₁ Y₂ : Fin n × Fin n → F) : Finset (Fin n × Fin n → F) :=
    Finset.univ.filter fun X => (X, Y₁) ∈ S_pair ∧ (X, Y₂) ∈ S_pair
  have hrect_sum :
      (∑ X : Fin n × Fin n → F, (sliceX X).card ^ 2) =
        ∑ Y₁ : Fin n × Fin n → F, ∑ Y₂ : Fin n × Fin n → F, (interY Y₁ Y₂).card := by
    have hsq : ∀ X : Fin n × Fin n → F,
        (sliceX X).card ^ 2 =
          ((Finset.univ : Finset ((Fin n × Fin n → F) × (Fin n × Fin n → F))).filter fun p =>
            (X, p.1) ∈ S_pair ∧ (X, p.2) ∈ S_pair).card := by
      intro X
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨Y₁, Y₂⟩
      simp [sliceX]
    simp_rw [hsq, Finset.card_filter]
    simp only [Fintype.sum_prod_type, interY, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Y₁ _ => Finset.sum_comm
  -- Every `2 × 2` rectangle `(X, Y₁), (X, Y₂), (X₀, Y₁), (X₀, Y₂) ∈ S_pair` forces `(X - X₀)(Y₁ - Y₂) = 0`.
  let zeroLeft (W : Fin n × Fin n → F) : Finset (Fin n → Fin n → F) :=
    Finset.univ.filter fun Z => ∀ i j : Fin n, (∑ k : Fin n, Z i k * W (k, j)) = 0
  have hinter_le : ∀ Y₁ Y₂ : Fin n × Fin n → F,
      (interY Y₁ Y₂).card ≤ (zeroLeft (Y₁ - Y₂)).card := by
    intro Y₁ Y₂
    by_cases hne : (interY Y₁ Y₂).Nonempty
    · rcases hne with ⟨X₀, hX₀⟩
      rcases (Finset.mem_filter.mp hX₀).2 with ⟨h01, h02⟩
      have e01 := (Finset.mem_filter.mp h01).2
      have e02 := (Finset.mem_filter.mp h02).2
      refine Finset.card_le_card_of_injOn (fun X => fun i k => X (i, k) - X₀ (i, k)) ?_ ?_
      · intro X hX
        rcases (Finset.mem_filter.mp hX).2 with ⟨h11, h12⟩
        have e11 := (Finset.mem_filter.mp h11).2
        have e12 := (Finset.mem_filter.mp h12).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩
        have m11 := congrFun e11 (i, j)
        have m12 := congrFun e12 (i, j)
        have m01 := congrFun e01 (i, j)
        have m02 := congrFun e02 (i, j)
        -- Alternating sum of `(A (i, j)).eval` around `(X, X₀) × (Y₁, Y₂)` vanishes identically.
        have haff_alt :
            (A (i, j)).eval (Sum.elim X Y₁) - (A (i, j)).eval (Sum.elim X Y₂) -
              ((A (i, j)).eval (Sum.elim X₀ Y₁) - (A (i, j)).eval (Sum.elim X₀ Y₂)) = 0 := by
          unfold PureAffine.eval
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
          ring
        dsimp [PureAffine.evalVec, matMulMap] at m11 m12 m01 m02
        have hmm_alt :
            (∑ k : Fin n, X (i, k) * Y₁ (k, j)) - (∑ k : Fin n, X (i, k) * Y₂ (k, j)) -
              ((∑ k : Fin n, X₀ (i, k) * Y₁ (k, j)) - (∑ k : Fin n, X₀ (i, k) * Y₂ (k, j))) =
              ∑ k : Fin n, (X (i, k) - X₀ (i, k)) * (Y₁ - Y₂) (k, j) := by
          simp only [Pi.sub_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [← hmm_alt, ← m11, ← m12, ← m01, ← m02]
        exact haff_alt
      · intro X₁ _ X₂ _ heq
        funext ⟨i, k⟩
        exact sub_left_inj.mp (congrFun (congrFun heq i) k)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  -- Sum over `Y₁, Y₂` by substituting `W = Y₁ - Y₂` (`q^(n^2)` fibers).
  have hsum_Y12 :
      (∑ Y₁ : Fin n × Fin n → F, ∑ Y₂ : Fin n × Fin n → F, (zeroLeft (Y₁ - Y₂)).card) =
        q ^ (n ^ 2) * Fintype.card (ZeroProd F n) := by
    have hshift : ∀ Y₂ : Fin n × Fin n → F,
        (∑ Y₁ : Fin n × Fin n → F, (zeroLeft (Y₁ - Y₂)).card) =
          ∑ W : Fin n × Fin n → F, (zeroLeft W).card := fun Y₂ => by
      let eqvS : (Fin n × Fin n → F) ≃ (Fin n × Fin n → F) :=
        Equiv.subRight Y₂
      exact eqvS.sum_comp (fun W => (zeroLeft W).card)
    rw [Finset.sum_comm]
    simp_rw [hshift]
    rw [Finset.sum_const, Finset.card_univ, hcardX, smul_eq_mul]
    congr 1
    let eqvM : (Fin n × Fin n → F) ≃ (Fin n → Fin n → F) :=
      { toFun := fun W k j => W (k, j)
        invFun := fun W kj => W kj.1 kj.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← eqvM.symm.sum_comp]
    simp only [eqvM, Equiv.coe_fn_symm_mk]
    simp_rw [← Fintype.card_coe]
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun ⟨W, ⟨Z, hZ⟩⟩ => ⟨(Z, W), (Finset.mem_filter.mp hZ).2⟩
        invFun := fun ⟨⟨Z, W⟩, hZW⟩ => ⟨W, ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hZW⟩⟩⟩
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  calc
    S_pair.card ^ 2
      ≤ q ^ (n ^ 2) * ∑ X : Fin n × Fin n → F, (sliceX X).card ^ 2 := hCS
    _ = q ^ (n ^ 2) *
          ∑ Y₁ : Fin n × Fin n → F, ∑ Y₂ : Fin n × Fin n → F, (interY Y₁ Y₂).card := by
        rw [hrect_sum]
    _ ≤ q ^ (n ^ 2) *
          ∑ Y₁ : Fin n × Fin n → F, ∑ Y₂ : Fin n × Fin n → F, (zeroLeft (Y₁ - Y₂)).card :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun Y₁ _ =>
          Finset.sum_le_sum fun Y₂ _ => hinter_le Y₁ Y₂)
    _ = q ^ (n ^ 2) * (q ^ (n ^ 2) * Fintype.card (ZeroProd F n)) := by rw [hsum_Y12]
    _ ≤ q ^ (n ^ 2) * (q ^ (n ^ 2) * (2 ^ (2 * n) * q ^ (n ^ 2 + n ^ 2 / 4))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          ((fintype_card_eq_of_instances _ _).le.trans
            (card_matMul_eq_zero_le F n)))
    _ = 2 ^ (2 * n) * q ^ (3 * n ^ 2 + n ^ 2 / 4) := by
        have : q ^ (n ^ 2) * (q ^ (n ^ 2) * (2 ^ (2 * n) * q ^ (n ^ 2 + n ^ 2 / 4))) =
            2 ^ (2 * n) * (q ^ (n ^ 2) * q ^ (n ^ 2) * q ^ (n ^ 2 + n ^ 2 / 4)) := by ring
        rw [this, ← pow_add, ← pow_add]
        have hexp : n ^ 2 + n ^ 2 + (n ^ 2 + n ^ 2 / 4) = 3 * n ^ 2 + n ^ 2 / 4 := by ring
        rw [hexp]

/-- **Field-Size-Uniform `(3 / 8) n² - n` Functional Multiplication Circuit Lower Bound over `𝔽_q`**:
Over **every** finite field `F` (`[Field F] [Fintype F]`, `q = Fintype.card F ≥ 2`, with unrestricted
depth and full Frobenius aliasing `x ^ q = x`), every fan-in-2 functional multiplication circuit
`C : UnboundedFuncCircuit F (MatMulVar n n n) (Fin n × Fin n)` (`∀ r, C.fanIn r = 2`) computing
`n × n` `F`-matrix multiplication on all matrix pairs satisfies:
1. `(2 * q - 1) ^ (2 * C.size) * q ^ (n ^ 2 - n ^ 2 / 4) ≤ 2 ^ (2 * n) * q ^ (4 * C.size)`, and
2. uniformly in `q`, `3 * n ^ 2 - 8 * n ≤ 8 * C.size` (`C.size ≥ (3 / 8) n ^ 2 - n`). -/
theorem fq_functionalMulCircuit_matMul_lower (F : Type) [Field F] [Fintype F] {n : ℕ}
    (C : UnboundedFuncCircuit F (MatMulVar n n n) (Fin n × Fin n))
    (hfan2 : ∀ r : Fin C.size, C.fanIn r = 2)
    (hcomp : ∀ z : MatMulVar n n n → F, C.outVal z = matMulMap F n z) :
    let q := Fintype.card F
    (2 * q - 1) ^ (2 * C.size) * q ^ (n ^ 2 - n ^ 2 / 4) ≤
        2 ^ (2 * n) * q ^ (4 * C.size) ∧
      3 * n ^ 2 - 8 * n ≤ 8 * C.size := by
  intro q
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨A, hagr⟩ := functionalMulCircuit_exists_affine_agreement_fq C hfan2 (matMulMap F n)
  have hagr' :
      (2 * q - 1) ^ C.size * q ^ (2 * n ^ 2) ≤
        (q ^ 2) ^ C.size *
          ((Finset.univ : Finset (MatMulVar n n n → F)).filter fun z =>
            PureAffine.evalVec A z = matMulMap F n z).card := by
    have hcard_full : Fintype.card (MatMulVar n n n → F) = q ^ (2 * n ^ 2) := by
      rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      change q ^ (n * n + n * n) = q ^ (2 * n ^ 2)
      ring_nf
    refine le_trans ?_ (hagr.trans (Nat.mul_le_mul_left _ ?_))
    · apply Nat.mul_le_mul_left
      rw [← hcard_full, ← Finset.card_univ]
      refine Finset.card_le_card fun z _ => ?_
      simp [hcomp z]
    · refine Finset.card_le_card fun z hz => ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩
  have hsq_agr :
      (2 * q - 1) ^ (2 * C.size) * q ^ (4 * n ^ 2) ≤
        q ^ (4 * C.size) * (2 ^ (2 * n) * q ^ (3 * n ^ 2 + n ^ 2 / 4)) := by
    have h1 := Nat.pow_le_pow_left hagr' 2
    have hL : ((2 * q - 1) ^ C.size * q ^ (2 * n ^ 2)) ^ 2 =
        (2 * q - 1) ^ (2 * C.size) * q ^ (4 * n ^ 2) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring_nf
    have hR : ((q ^ 2) ^ C.size *
        ((Finset.univ : Finset (MatMulVar n n n → F)).filter fun z =>
          PureAffine.evalVec A z = matMulMap F n z).card) ^ 2 =
        q ^ (4 * C.size) *
          ((Finset.univ : Finset (MatMulVar n n n → F)).filter fun z =>
            PureAffine.evalVec A z = matMulMap F n z).card ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL, hR] at h1
    exact h1.trans (Nat.mul_le_mul_left _ (fq_matMul_affine_agreement_sq_le F n A))
  have h1 : (2 * q - 1) ^ (2 * C.size) * q ^ (n ^ 2 - n ^ 2 / 4) ≤
      2 ^ (2 * n) * q ^ (4 * C.size) := by
    have hsplit : 4 * n ^ 2 = (n ^ 2 - n ^ 2 / 4) + (3 * n ^ 2 + n ^ 2 / 4) := by
      have : n ^ 2 / 4 ≤ n ^ 2 := Nat.div_le_self _ _
      omega
    have hpos_den : 0 < q ^ (3 * n ^ 2 + n ^ 2 / 4) := Nat.pow_pos (by omega)
    have hmul :
        ((2 * q - 1) ^ (2 * C.size) * q ^ (n ^ 2 - n ^ 2 / 4)) * q ^ (3 * n ^ 2 + n ^ 2 / 4) ≤
          (2 ^ (2 * n) * q ^ (4 * C.size)) * q ^ (3 * n ^ 2 + n ^ 2 / 4) := by
      calc
        ((2 * q - 1) ^ (2 * C.size) * q ^ (n ^ 2 - n ^ 2 / 4)) * q ^ (3 * n ^ 2 + n ^ 2 / 4)
          = (2 * q - 1) ^ (2 * C.size) * q ^ (4 * n ^ 2) := by
            rw [mul_assoc, ← pow_add, ← hsplit]
        _ ≤ q ^ (4 * C.size) * (2 ^ (2 * n) * q ^ (3 * n ^ 2 + n ^ 2 / 4)) := hsq_agr
        _ = (2 ^ (2 * n) * q ^ (4 * C.size)) * q ^ (3 * n ^ 2 + n ^ 2 / 4) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos_den
  refine ⟨h1, ?_⟩
  -- Since `q^2 ≤ q * (2 * q - 1)` and `2 ≤ q`, `q^(4 s) ≤ q^(2 s) * (2 q - 1)^(2 s)`.
  have hq_quad : q ^ 2 ≤ q * (2 * q - 1) := by
    have : q + q ^ 2 ≤ 2 * q ^ 2 := by nlinarith
    have hmul : q * (2 * q - 1) = 2 * q ^ 2 - q := by
      rw [Nat.mul_sub_left_distrib, mul_one]; ring_nf
    omega
  have hq4s : q ^ (4 * C.size) ≤ q ^ (2 * C.size) * (2 * q - 1) ^ (2 * C.size) := by
    calc
      q ^ (4 * C.size) = (q ^ 2) ^ (2 * C.size) := by
        rw [← pow_mul]; ring_nf
      _ ≤ (q * (2 * q - 1)) ^ (2 * C.size) := Nat.pow_le_pow_left hq_quad _
      _ = q ^ (2 * C.size) * (2 * q - 1) ^ (2 * C.size) := mul_pow _ _ _
  have h2q : 2 ^ (2 * n) ≤ q ^ (2 * n) := Nat.pow_le_pow_left hq2 _
  have hcancel : q ^ (n ^ 2 - n ^ 2 / 4) ≤ q ^ (2 * n + 2 * C.size) := by
    have hpos_2q1 : 0 < (2 * q - 1) ^ (2 * C.size) := Nat.pow_pos (by omega)
    have hmul :
        (2 * q - 1) ^ (2 * C.size) * q ^ (n ^ 2 - n ^ 2 / 4) ≤
          (2 * q - 1) ^ (2 * C.size) * q ^ (2 * n + 2 * C.size) := by
      calc
        (2 * q - 1) ^ (2 * C.size) * q ^ (n ^ 2 - n ^ 2 / 4)
          ≤ 2 ^ (2 * n) * q ^ (4 * C.size) := h1
        _ ≤ q ^ (2 * n) * (q ^ (2 * C.size) * (2 * q - 1) ^ (2 * C.size)) :=
          Nat.mul_le_mul h2q hq4s
        _ = (2 * q - 1) ^ (2 * C.size) * (q ^ (2 * n) * q ^ (2 * C.size)) := by ring
        _ = (2 * q - 1) ^ (2 * C.size) * q ^ (2 * n + 2 * C.size) := by rw [pow_add]
    exact Nat.le_of_mul_le_mul_left hmul hpos_2q1
  have hexp := (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hcancel
  have hdiv4 : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
  omega

/-! ## Section 5: Positive-Characteristic `asymptoticRank` Bridges & `n^{9/4}` Transfer -/

/-- Direct `asymptoticRank` bound for functional finite-field circuits below the Frobenius
threshold `2 ^ d ≤ Fintype.card F`, together with the unconditional `2 n² - n` substitution gate
bound at `P = Q = R = n`. -/
theorem functional_multiCircuit_asymptoticRank_and_sub_lower
    (F : Type) [Field F] [Fintype F] {P Q R d : ℕ}
    (C : MultiCircuit F (MatMulVar P Q R) (Fin P × Fin R))
    (hdepth : ∀ ik : Fin P × Fin R, wireMulDepth C.dag (C.outs ik) ≤ d)
    (hcard : 2 ^ d ≤ Fintype.card F)
    (haxis : ∀ (ab : Fin P × Fin Q) (cd : Fin Q × Fin R) (s t : F) (ik : Fin P × Fin R),
      MvPolynomial.eval (axisAssign ab cd s t) (C.eval ik) =
        MvPolynomial.eval (axisAssign ab cd s t) (formalMatMulPoly F P Q R ik)) :
    asymptoticRank (triMatMulTensor F P Q R) ≤ (2 * mulCountDag C.dag : ℝ) ∧
      (0 < P → 0 < Q → 0 < R →
        max ((P + R - 1) * Q) (max ((P + Q - 1) * R) ((Q + R - 1) * P)) ≤
          2 * mulCountDag C.dag) := by
  have hpr := functional_multiCircuit_powerRank_le_twice_mulGates_of_mulDepth_le
    F C hdepth hcard haxis
  refine ⟨(asymptoticRank_le_powerRank_one (triMatMulTensor F P Q R)).trans (by exact_mod_cast hpr),
    fun hP hQ hR => (triMatMulTensor_powerRank_one_ge_substitution F hP hQ hR).trans hpr⟩

/-- Direct `asymptoticRank` bound for depth-3 `Σ Π^{[d]} Σ` circuits agreeing with `⟨P, Q, R⟩` on
`≤ 1`-hot `{0, 1}` matrix pairs over any field `K`. -/
theorem sigmaPiSigma_oneHot_asymptoticRank_le (K : Type) [Field K] {P Q R d : ℕ}
    (C : SigmaPiSigmaCircuit K d (Fin P × Fin Q) (Fin Q × Fin R) (Fin P × Fin R))
    (h11 : ∀ (ab : Fin P × Fin Q) (cd : Fin Q × Fin R) (ik : Fin P × Fin R),
      C.eval (singleVec ab) (singleVec cd) ik =
        if ik.1 = ab.1 ∧ ab.2 = cd.1 ∧ cd.2 = ik.2 then 1 else 0)
    (h10 : ∀ (ab : Fin P × Fin Q) (ik : Fin P × Fin R), C.eval (singleVec ab) 0 ik = 0)
    (h01 : ∀ (cd : Fin Q × Fin R) (ik : Fin P × Fin R), C.eval 0 (singleVec cd) ik = 0)
    (h00 : ∀ ik : Fin P × Fin R, C.eval 0 0 ik = 0) :
    asymptoticRank (triMatMulTensor K P Q R) ≤ (((2 ^ d - 2) * C.numGates : ℕ) : ℝ) :=
  (asymptoticRank_le_powerRank_one (triMatMulTensor K P Q R)).trans
    (by exact_mod_cast sigmaPiSigma_oneHot_powerRank_le K C h11 h10 h01 h00)

/-- **Positive-Characteristic `n^{9/4}` Asymptotic-Rank-to-Circuit Transfer Theorem**:
Over any finite field `F` (such as `ZMod p` or `𝔽_q`), any lower bound
`(n : ℝ) ^ ((9 : ℝ) / 4) ≤ asymptoticRank (triMatMulTensor F n n n)` immediately transfers to:
1. `(n : ℝ) ^ ((9 : ℝ) / 4) ≤ 2 * (mulCountDag C.dag : ℝ)` for every functional `{+, -, ×}` circuit
   `C` of wire multiplicative depth `≤ d` with `2 ^ d ≤ Fintype.card F` agreeing on `≤ 1`-hot axes;
2. `(n : ℝ) ^ ((9 : ℝ) / 4) ≤ (2 ^ d - 2 : ℝ) * (C.numGates : ℝ)` for every depth-3 `Σ Π^{[d]} Σ`
   circuit `C` agreeing on `≤ 1`-hot binary matrix pairs (giving `Ω(n^{9/4} / 2^d) = n^{9/4 - o(1)}`
   when `d = o(log n)`); and
3. when `F = ZMod 2`, `(n : ℝ) ^ ((9 : ℝ) / 4) ≤ 2 * (C.size : ℝ)` for every quadratic XOR–AND
   circuit `C : SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n)`. -/
theorem positiveChar_nineFourths_rank_implies_circuit_bounds
    (F : Type) [Field F] [Fintype F] {n : ℕ}
    (hrank : (n : ℝ) ^ ((9 : ℝ) / 4) ≤ asymptoticRank (triMatMulTensor F n n n)) :
    (∀ {d : ℕ} (C : MultiCircuit F (MatMulVar n n n) (Fin n × Fin n)),
      (∀ ij : Fin n × Fin n, wireMulDepth C.dag (C.outs ij) ≤ d) →
      2 ^ d ≤ Fintype.card F →
      (∀ (ab cd : Fin n × Fin n) (s t : F) (ij : Fin n × Fin n),
        MvPolynomial.eval (axisAssign ab cd s t) (C.eval ij) =
          MvPolynomial.eval (axisAssign ab cd s t) (formalMatMulPoly F n n n ij)) →
      (n : ℝ) ^ ((9 : ℝ) / 4) ≤ 2 * (mulCountDag C.dag : ℝ)) ∧
    (∀ {d : ℕ} (C : SigmaPiSigmaCircuit F d (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)),
      (∀ (ab cd ij : Fin n × Fin n),
        C.eval (singleVec ab) (singleVec cd) ij =
          if ij.1 = ab.1 ∧ ab.2 = cd.1 ∧ cd.2 = ij.2 then 1 else 0) →
      (∀ (ab ij : Fin n × Fin n), C.eval (singleVec ab) 0 ij = 0) →
      (∀ (cd ij : Fin n × Fin n), C.eval 0 (singleVec cd) ij = 0) →
      (∀ ij : Fin n × Fin n, C.eval 0 0 ij = 0) →
      (n : ℝ) ^ ((9 : ℝ) / 4) ≤ ((2 ^ d - 2 : ℕ) : ℝ) * (C.numGates : ℝ)) := by
  refine ⟨fun {d} C hd hc ha => ?_, fun {d} C h11 h10 h01 h00 => ?_⟩
  · have h := (functional_multiCircuit_asymptoticRank_and_sub_lower F C hd hc ha).1
    exact hrank.trans (by simpa using h)
  · have h := sigmaPiSigma_oneHot_asymptoticRank_le F C h11 h10 h01 h00
    exact hrank.trans (by simpa [Nat.cast_mul] using h)

theorem f2_nineFourths_rank_implies_quadratic_sixVsSeven_bound {n : ℕ}
    (hrank : (n : ℝ) ^ ((9 : ℝ) / 4) ≤ asymptoticRank (triMatMulTensor (ZMod 2) n n n))
    (C : SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n))
    (hQ : C.IsQuadratic)
    (hcomp : ∀ (X Y : Fin n × Fin n → ZMod 2) (ij : Fin n × Fin n),
      C.outVal (Sum.elim X Y) ij = ∑ k : Fin n, X (ij.1, k) * Y (k, ij.2)) :
    (n : ℝ) ^ ((9 : ℝ) / 4) ≤ 2 * (C.size : ℝ) := by
  have h1 := asymptoticRank_le_powerRank_one (triMatMulTensor (ZMod 2) n n n)
  have h2 : (powerRank (triMatMulTensor (ZMod 2) n n n) 1 : ℝ) ≤ 2 * (C.size : ℝ) := by
    exact_mod_cast sixVsSeven_isQuadratic_powerRank_le C hQ hcomp
  exact hrank.trans (h1.trans h2)

/-- **Universal `n² ≤ C.size` Gate Lower Bound for Arbitrary-Field, Arbitrary-Fan-In Functional Circuits**:
Over **every** field `K` (finite or infinite, unrestricted characteristic, depth, and heterogeneous
fan-in `C.fanIn : Fin C.size → ℕ`), every `C : UnboundedFuncCircuit K (MatMulVar n n n) (Fin n × Fin n)`
computing `matMulMap K n` satisfies `n ^ 2 ≤ C.size` (improving on `(3 / 8) n² - n` across all
fields `𝔽_q` with `q ≥ 3`, where single-gate tangent agreement cannot reach `n²`). -/
theorem unboundedFuncCircuit_matMul_ge_n_sq (K : Type) [Field K] {n : ℕ}
    (C : UnboundedFuncCircuit K (MatMulVar n n n) (Fin n × Fin n))
    (hcomp : ∀ z : MatMulVar n n n → K, C.outVal z = matMulMap K n z) :
    n ^ 2 ≤ C.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let k₀ : Fin n := ⟨0, hn⟩
    let x11 (pq : Fin n × Fin n) : MatMulVar n n n → K :=
      Sum.elim (singleVec (pq.1, k₀)) (singleVec (k₀, pq.2))
    let x10 (pq : Fin n × Fin n) : MatMulVar n n n → K :=
      Sum.elim (singleVec (pq.1, k₀)) 0
    let x01 (pq : Fin n × Fin n) : MatMulVar n n n → K :=
      Sum.elim 0 (singleVec (k₀, pq.2))
    let x00 : MatMulVar n n n → K := 0
    let jet (pq : Fin n × Fin n) (f : (MatMulVar n n n → K) → K) : K :=
      f (x11 pq) - f (x10 pq) - f (x01 pq) + f x00
    have hcoord_cancel : ∀ (pq : Fin n × Fin n) (v : MatMulVar n n n),
        x11 pq v - x10 pq v - x01 pq v + x00 v = 0 := by
      intro pq v
      cases v <;> simp [x11, x10, x01, x00]
    have hjet_out : ∀ (ij pq : Fin n × Fin n),
        (∑ r : Fin C.size, (C.out ij).gat r * jet pq (fun z => C.gateVal z r)) =
          if ij = pq then 1 else 0 := by
      intro ij pq
      have hlhs : jet pq (fun z => C.outVal z ij) =
          ∑ r : Fin C.size, (C.out ij).gat r * jet pq (fun z => C.gateVal z r) := by
        dsimp only [jet, UnboundedFuncCircuit.outVal, AffineForm.evalBelow]
        have hlin :
            (∑ v : MatMulVar n n n, (C.out ij).lin v * x11 pq v) -
            (∑ v : MatMulVar n n n, (C.out ij).lin v * x10 pq v) -
            (∑ v : MatMulVar n n n, (C.out ij).lin v * x01 pq v) +
            (∑ v : MatMulVar n n n, (C.out ij).lin v * x00 v) = 0 := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun v _ => ?_
          have hc := hcoord_cancel pq v
          calc
            (C.out ij).lin v * x11 pq v - (C.out ij).lin v * x10 pq v -
                (C.out ij).lin v * x01 pq v + (C.out ij).lin v * x00 v
              = (C.out ij).lin v * (x11 pq v - x10 pq v - x01 pq v + x00 v) := by ring
            _ = 0 := by rw [hc, mul_zero]
        have hgat : ∀ z : MatMulVar n n n → K,
            (∑ r : Fin C.size, if _h : r.val < C.size then
              (C.out ij).gat r * C.gateVal z r else 0) =
            ∑ r : Fin C.size, (C.out ij).gat r * C.gateVal z r :=
          fun z => Finset.sum_congr rfl fun r _ => by simp [r.isLt]
        rw [hgat, hgat, hgat, hgat]
        have hsum_gat :
            (∑ r : Fin C.size, (C.out ij).gat r * C.gateVal (x11 pq) r) -
            (∑ r : Fin C.size, (C.out ij).gat r * C.gateVal (x10 pq) r) -
            (∑ r : Fin C.size, (C.out ij).gat r * C.gateVal (x01 pq) r) +
            (∑ r : Fin C.size, (C.out ij).gat r * C.gateVal x00 r) =
            ∑ r : Fin C.size, (C.out ij).gat r *
              (C.gateVal (x11 pq) r - C.gateVal (x10 pq) r -
                C.gateVal (x01 pq) r + C.gateVal x00 r) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
        calc
          ((C.out ij).const + (∑ v, (C.out ij).lin v * x11 pq v) +
              ∑ r, (C.out ij).gat r * C.gateVal (x11 pq) r) -
            ((C.out ij).const + (∑ v, (C.out ij).lin v * x10 pq v) +
              ∑ r, (C.out ij).gat r * C.gateVal (x10 pq) r) -
            ((C.out ij).const + (∑ v, (C.out ij).lin v * x01 pq v) +
              ∑ r, (C.out ij).gat r * C.gateVal (x01 pq) r) +
            ((C.out ij).const + (∑ v, (C.out ij).lin v * x00 v) +
              ∑ r, (C.out ij).gat r * C.gateVal x00 r)
            = ((∑ v, (C.out ij).lin v * x11 pq v) - (∑ v, (C.out ij).lin v * x10 pq v) -
                (∑ v, (C.out ij).lin v * x01 pq v) + (∑ v, (C.out ij).lin v * x00 v)) +
              ((∑ r, (C.out ij).gat r * C.gateVal (x11 pq) r) -
                (∑ r, (C.out ij).gat r * C.gateVal (x10 pq) r) -
                (∑ r, (C.out ij).gat r * C.gateVal (x01 pq) r) +
                (∑ r, (C.out ij).gat r * C.gateVal x00 r)) := by ring
          _ = 0 + ∑ r : Fin C.size, (C.out ij).gat r *
                (C.gateVal (x11 pq) r - C.gateVal (x10 pq) r -
                  C.gateVal (x01 pq) r + C.gateVal x00 r) := by rw [hlin, hsum_gat]
          _ = ∑ r : Fin C.size, (C.out ij).gat r * jet pq (fun z => C.gateVal z r) := zero_add _
      have hrhs : jet pq (fun z => C.outVal z ij) = if ij = pq then 1 else 0 := by
        dsimp only [jet]
        rw [congrFun (hcomp (x11 pq)) ij, congrFun (hcomp (x10 pq)) ij,
          congrFun (hcomp (x01 pq)) ij, congrFun (hcomp x00) ij]
        have h10 : matMulMap K n (x10 pq) ij = 0 := by simp [matMulMap, x10]
        have h01 : matMulMap K n (x01 pq) ij = 0 := by simp [matMulMap, x01]
        have h00 : matMulMap K n x00 ij = 0 := by simp [matMulMap, x00]
        rw [h10, h01, h00, sub_zero, sub_zero, add_zero]
        unfold matMulMap
        rw [Finset.sum_eq_single k₀]
        · dsimp [x11]
          by_cases heq : ij = pq
          · subst heq; simp [singleVec]
          · simp only [heq, ↓reduceIte]
            by_cases h1 : ij.1 = pq.1
            · have h2 : ij.2 ≠ pq.2 := fun h => heq (Prod.ext h1 h)
              simp [singleVec, h2]
            · simp [singleVec, h1]
        · intro u _ hu
          have hne : (ij.1, u) ≠ (pq.1, k₀) := fun h => hu (Prod.mk.inj h).2
          simp [x11, singleVec, hne]
        · intro habs; exact (habs (Finset.mem_univ k₀)).elim
      exact hlhs.symm.trans hrhs
    let Φ : (Fin n × Fin n → K) →ₗ[K] (Fin C.size → K) :=
      { toFun := fun w r => ∑ ij : Fin n × Fin n, w ij * (C.out ij).gat r
        map_add' := fun u v => by funext r; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u => by funext r; simp [Finset.mul_sum, mul_assoc] }
    have hΦ_inj : Function.Injective Φ := by
      intro u v huv
      funext pq
      have hinv : ∀ w : Fin n × Fin n → K,
          (∑ r : Fin C.size, Φ w r * jet pq (fun z => C.gateVal z r)) = w pq := by
        intro w
        dsimp [Φ]
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hjet_out]
        rw [Finset.sum_eq_single pq]
        · simp
        · intro ij _ hij; simp [hij]
        · intro habs; exact (habs (Finset.mem_univ pq)).elim
      rw [← hinv u, ← hinv v, huv]
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    rw [Module.finrank_pi (R := K), Module.finrank_pi (R := K), Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, ← sq] at hle
    exact hle

end TruthMines.BitLevelMatrixMultiplication
