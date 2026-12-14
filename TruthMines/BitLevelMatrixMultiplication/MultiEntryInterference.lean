import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import TruthMines.BitLevelMatrixMultiplication.BooleanAndFiniteFieldCircuits

/-!
# Functional Circuit AST, Finite-Field Zero-Product Matrix Count, and `𝔽₂` Walsh–Hadamard Affine Agreement

Provides the arbitrary-depth, heterogeneous-fan-in functional circuit representation
(`PureAffine`, `AffineForm`, `UnboundedFuncCircuit`, and embeddings from `SixVsSeven.Circuit` and
`SigmaPiSigmaCircuit`), single-gate `(2 q - 1) / q²` tangent-pair affine replacement
(`functionalMulCircuit_exists_affine_agreement_fq`), the finite-field zero-product matrix count
`card_matMul_eq_zero_le` (`#{(Z, W) ∈ M_n(F)² : Z W = 0} ≤ 2^{2n} |F|^{n² + ⌊n²/4⌋}`), and the
pure-`ℤ` Walsh–Hadamard `𝔽₂` matrix-multiplication affine-agreement bound
`f2_matMul_affine_agreement_le` used in `UnrestrictedWorkspaceAndGateElimination.lean`.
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


end TruthMines.BitLevelMatrixMultiplication
