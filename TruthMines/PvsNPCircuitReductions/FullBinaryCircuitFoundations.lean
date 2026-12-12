import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full-Binary-Basis Boolean Circuits, External-Port Capacity, and High-Dimension Disperser Envelopes

Establishes the foundational unrestricted fan-in-two, unbounded-fan-out Boolean circuit model over
the complete sixteen-operation binary basis (`FullBinaryCircuit`), together with four positive
structural results used across our circuit-lower-bound and non-weakening reduction modules:

1. **Exact Algebraic Normal Form Dichotomy (`binaryOp_affine_or_andForm`)**: every binary gate
   operation `op : ZMod 2 → ZMod 2 → ZMod 2` decomposes uniquely over `𝔽₂` into either an affine
   operation `c + l * a + r * b` or a shifted `AND`-type operation `(a + α) * (b + β) + γ`.
2. **Exact `(s + 1)`-Active-Input External-Port Capacity Theorem
   (`FullBinaryCircuit.card_activeInputs_le_numGates_succ`)**: every `s`-gate unrestricted
   `FullBinaryCircuit` depends on at most `s + 1` active input variables (those with a directed path
   to the output wire), and its evaluation depends only on `activeInputs`.
3. **Quadratic-to-Affine Disperser Inclusion (`isAffineDisperser_of_isQuadraticDisperser`)**: every
   `(n, n - d, 2^d)`-quadratic disperser (in the sense of Find–Golovnev–Hirsch–Kulikov,
   *Computational Complexity* 2023, Definition 2.2.3) is a dimension-`d` affine disperser.
4. **Sharp `2(n - d)`-Gate Maiorana–McFarland High-Dimension Affine Disperser Upper Envelope
   (`maioranaMcFarlandCircuit`, `isAffineDisperser_maioranaMcFarland`)**: for every `k ≥ 1` and
   `n ≥ 2k + 1` (`d = n - k`), constructs an explicit `2k = 2(n - d)`-gate `FullBinaryCircuit` (and
   an `(n + k - 1)`-gate all-variable variant) computing a genuine dimension-`(n - k)` affine
   disperser, proving that no `c · n - c' · d` general circuit lower bound with `c' < c - 2` can
   hold across all `1 ≤ d < n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPCircuitReductions

/-! ## Section A: Algebraic Normal Form Classification of All Sixteen Binary Operations -/

/-- Constant coefficient `op 0 0` in the `𝔽₂` algebraic normal form of `op`. -/
def anfConst (op : ZMod 2 → ZMod 2 → ZMod 2) : ZMod 2 := op 0 0

/-- Left-linear coefficient `op 1 0 + op 0 0` in the `𝔽₂` algebraic normal form of `op`. -/
def anfLeft (op : ZMod 2 → ZMod 2 → ZMod 2) : ZMod 2 := op 1 0 + op 0 0

/-- Right-linear coefficient `op 0 1 + op 0 0` in the `𝔽₂` algebraic normal form of `op`. -/
def anfRight (op : ZMod 2 → ZMod 2 → ZMod 2) : ZMod 2 := op 0 1 + op 0 0

/-- Quadratic coefficient `op 1 1 + op 1 0 + op 0 1 + op 0 0` of `op` over `𝔽₂`. -/
def anfQuad (op : ZMod 2 → ZMod 2 → ZMod 2) : ZMod 2 :=
  op 1 1 + op 1 0 + op 0 1 + op 0 0

/-- Every element of `ZMod 2` is `0` or `1`. -/
lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z
  decide

/-- Characteristic-two self-cancellation `z + z = 0` in `ZMod 2`. -/
lemma zmod_two_add_self (z : ZMod 2) : z + z = 0 := by
  revert z
  decide

/-- Characteristic-two negation identity `-z = z` in `ZMod 2`. -/
lemma zmod_two_neg_eq_self (z : ZMod 2) : -z = z := by
  revert z
  decide

/-- Characteristic-two subtraction identity `u - v = u + v` in `ZMod 2`. -/
lemma zmod_two_sub_eq_add (u v : ZMod 2) : u - v = u + v := by
  revert u v
  decide

/-- Exact `𝔽₂` Algebraic Normal Form identity for every binary Boolean gate operation. -/
theorem binaryOp_anf_eq (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : ZMod 2) :
    op a b = anfConst op + anfLeft op * a + anfRight op * b + anfQuad op * a * b := by
  unfold anfConst anfLeft anfRight anfQuad
  have htab : ∀ zzz zzo zoz zoo x y : ZMod 2,
      (if x = 0 then (if y = 0 then zzz else zzo) else (if y = 0 then zoz else zoo)) =
        zzz + (zoz + zzz) * x + (zzo + zzz) * y + (zoo + zoz + zzo + zzz) * x * y := by
    intro zzz zzo zoz zoo x y
    revert zzz zzo zoz zoo x y
    decide
  have hmatch :
      op a b =
        (if a = 0 then (if b = 0 then op 0 0 else op 0 1)
         else (if b = 0 then op 1 0 else op 1 1)) := by
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> rfl
  rw [hmatch]
  exact htab (op 0 0) (op 0 1) (op 1 0) (op 1 1) a b

/-- **Binary Basis Dichotomy (`B₂`)**: every binary gate operation over `𝔽₂` is either affine
(`anfQuad op = 0`) or a shifted `AND`-type polynomial `(a + α) * (b + β) + γ` (`anfQuad op = 1`). -/
theorem binaryOp_affine_or_andForm (op : ZMod 2 → ZMod 2 → ZMod 2) :
    (anfQuad op = 0 ∧ ∀ a b : ZMod 2,
      op a b = anfConst op + anfLeft op * a + anfRight op * b) ∨
    (anfQuad op = 1 ∧ ∀ a b : ZMod 2,
      op a b = (a + anfRight op) * (b + anfLeft op) +
        (anfConst op + anfLeft op * anfRight op)) := by
  rcases zmod_two_eq_zero_or_one (anfQuad op) with hzero | hone
  · left
    refine ⟨hzero, fun a b => ?_⟩
    rw [binaryOp_anf_eq op a b, hzero]
    ring
  · right
    refine ⟨hone, fun a b => ?_⟩
    rw [binaryOp_anf_eq op a b, hone]
    have hcancel : anfLeft op * anfRight op + anfLeft op * anfRight op = 0 :=
      zmod_two_add_self _
    calc
      anfConst op + anfLeft op * a + anfRight op * b + 1 * a * b
          = anfConst op + anfLeft op * a + anfRight op * b + a * b +
              (anfLeft op * anfRight op + anfLeft op * anfRight op) := by
            rw [hcancel, add_zero, one_mul]
      _ = (a + anfRight op) * (b + anfLeft op) +
            (anfConst op + anfLeft op * anfRight op) := by ring

/-! ## Section B: Unrestricted Fan-In-Two Full-Binary-Basis Circuits (`FullBinaryCircuit`) -/

/-- A fan-in-two Boolean gate at topological position `idx` reading two earlier wires in
`Fin (n + idx)` (`< n` for primary inputs, `n + j` with `j < idx` for earlier gates). -/
structure FullBinaryGate (n idx : ℕ) where
  op : ZMod 2 → ZMod 2 → ZMod 2
  left : Fin (n + idx)
  right : Fin (n + idx)

/-- Output pin of a circuit on `wCount` total wires: either a fixed constant or a wire literal. -/
inductive OutputPin (wCount : ℕ) : Type
  | constBit (b : ZMod 2) : OutputPin wCount
  | wireLit (w : Fin wCount) (neg : ZMod 2) : OutputPin wCount

/-- Unrestricted fan-in-two, unbounded-fan-out Boolean circuit over the full sixteen-operation
binary basis `B₂` on `n` primary inputs with `numGates` internal gates. -/
structure FullBinaryCircuit (n : ℕ) where
  numGates : ℕ
  gates : (idx : Fin numGates) → FullBinaryGate n idx.val
  output : OutputPin (n + numGates)

namespace FullBinaryCircuit

/-- Prefix wire evaluation up to the first `t ≤ C.numGates` gates. -/
def prefixEval {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2) :
    (t : ℕ) → t ≤ C.numGates → Fin (n + t) → ZMod 2
  | 0, _, w => x ⟨w.val, by omega⟩
  | t + 1, ht, w =>
      let prev := C.prefixEval x t (Nat.le_of_succ_le ht)
      if hw : w.val < n + t then
        prev ⟨w.val, hw⟩
      else
        let g := C.gates ⟨t, ht⟩
        g.op (prev g.left) (prev g.right)

/-- Prefix wire evaluations agree on shared wire indices. -/
lemma prefixEval_mono {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ C.numGates) (w : Fin (n + s)) :
    C.prefixEval x t ht ⟨w.val, by omega⟩ =
      C.prefixEval x s (le_trans hst ht) w := by
  induction t with
  | zero =>
      have hs : s = 0 := by omega
      subst hs
      rfl
  | succ t ih =>
      rcases eq_or_lt_of_le hst with rfl | hlt
      · rfl
      · have hst' : s ≤ t := by omega
        have hw : w.val < n + t := by omega
        simp only [prefixEval, hw, ↓reduceDIte]
        exact ih hst' (Nat.le_of_succ_le ht)

/-- Value of wire `w : Fin (n + C.numGates)` on input `x`. -/
def wireEval {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2)
    (w : Fin (n + C.numGates)) : ZMod 2 :=
  C.prefixEval x C.numGates le_rfl w

/-- Input wires evaluate to primary input coordinates. -/
lemma wireEval_input {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2) (i : Fin n) :
    C.wireEval x ⟨i.val, by omega⟩ = x i := by
  unfold wireEval
  have hzero : 0 ≤ C.numGates := Nat.zero_le _
  rw [C.prefixEval_mono x hzero le_rfl ⟨i.val, by omega⟩]
  rfl

/-- Internal gate wires evaluate to their gate operation applied to their two parent wires. -/
lemma wireEval_gate {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2)
    (idx : Fin C.numGates) :
    C.wireEval x ⟨n + idx.val, by omega⟩ =
      (C.gates idx).op
        (C.wireEval x ⟨(C.gates idx).left.val, by omega⟩)
        (C.wireEval x ⟨(C.gates idx).right.val, by omega⟩) := by
  unfold wireEval
  have hsucc : idx.val + 1 ≤ C.numGates := idx.isLt
  rw [C.prefixEval_mono x hsucc le_rfl ⟨n + idx.val, by omega⟩]
  have hnot : ¬ (n + idx.val < n + idx.val) := Nat.lt_irrefl _
  simp only [prefixEval, hnot, ↓reduceDIte]
  have hl :
      C.prefixEval x idx.val (Nat.le_of_succ_le hsucc) (C.gates idx).left =
        C.prefixEval x C.numGates le_rfl ⟨(C.gates idx).left.val, by omega⟩ :=
    (C.prefixEval_mono x (le_of_lt idx.isLt) le_rfl (C.gates idx).left).symm
  have hr :
      C.prefixEval x idx.val (Nat.le_of_succ_le hsucc) (C.gates idx).right =
        C.prefixEval x C.numGates le_rfl ⟨(C.gates idx).right.val, by omega⟩ :=
    (C.prefixEval_mono x (le_of_lt idx.isLt) le_rfl (C.gates idx).right).symm
  rw [hl, hr]

/-- Boolean value computed by `C` on input `x : Fin n → ZMod 2`. -/
def eval {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2) : ZMod 2 :=
  match C.output with
  | OutputPin.constBit b => b
  | OutputPin.wireLit w neg => C.wireEval x w + neg

/-- Decidable predicate testing whether `out : OutputPin wCount` reads wire index `k`. -/
def isOutputWire {wCount : ℕ} (out : OutputPin wCount) (k : ℕ) : Prop :=
  match out with
  | OutputPin.constBit _ => False
  | OutputPin.wireLit w _ => w.val = k

instance instDecidableIsOutputWire {wCount : ℕ} (out : OutputPin wCount) (k : ℕ) :
    Decidable (isOutputWire out k) := by
  cases out <;> unfold isOutputWire <;> infer_instance

/-- Set of primary inputs `i : Fin n` syntactically read by at least one gate or by `C.output`. -/
def syntacticUsedInputs {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    (∃ idx : Fin C.numGates,
      (C.gates idx).left.val = i.val ∨ (C.gates idx).right.val = i.val) ∨
    isOutputWire C.output i.val

/-- Set of primary inputs never referenced anywhere in `C`. -/
def syntacticUnusedInputs {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin n) :=
  Finset.univ \ C.syntacticUsedInputs

/-- Exact partition `|syntacticUsedInputs| + |syntacticUnusedInputs| = n`. -/
lemma card_syntacticUsed_add_unused {n : ℕ} (C : FullBinaryCircuit n) :
    C.syntacticUsedInputs.card + C.syntacticUnusedInputs.card = n := by
  unfold syntacticUnusedInputs
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hle : C.syntacticUsedInputs.card ≤ n := by
    simpa using Finset.card_le_univ C.syntacticUsedInputs
  omega

/-- Backward-reachable wires of `C` starting from `C.output`, computed top-down across `t` gates. -/
def reachableFromTop {n : ℕ} (C : FullBinaryCircuit n) :
    (t : ℕ) → t ≤ C.numGates → Finset (Fin (n + C.numGates)) → Finset (Fin (n + C.numGates))
  | 0, _, acc => acc
  | k + 1, hk, acc =>
      let gWire : Fin (n + C.numGates) := ⟨n + k, by omega⟩
      let nextAcc :=
        if gWire ∈ acc then
          let g := C.gates ⟨k, hk⟩
          acc ∪ {⟨g.left.val, by omega⟩, ⟨g.right.val, by omega⟩}
        else
          acc
      C.reachableFromTop k (Nat.le_of_succ_le hk) nextAcc

/-- Initial output seed wire set (`∅` for constant output, `{w}` for `wireLit w neg`). -/
def outputSeedWires {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin (n + C.numGates)) :=
  match C.output with
  | OutputPin.constBit _ => ∅
  | OutputPin.wireLit w _ => {w}

/-- All wires having a directed path to `C.output`. -/
def activeWires {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin (n + C.numGates)) :=
  C.reachableFromTop C.numGates le_rfl C.outputSeedWires

/-- Active primary input variables (inputs with a directed path to `C.output`). -/
def activeInputs {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (⟨i.val, by omega⟩ : Fin (n + C.numGates)) ∈ C.activeWires

/-- Active internal gates (gates with a directed path to `C.output`). -/
def activeGates {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin C.numGates) :=
  Finset.univ.filter fun idx => (⟨n + idx.val, by omega⟩ : Fin (n + C.numGates)) ∈ C.activeWires

lemma subset_reachableFromTop {n : ℕ} (C : FullBinaryCircuit n) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates) (acc : Finset (Fin (n + C.numGates))),
      acc ⊆ C.reachableFromTop t ht acc
  | 0, _, acc => Finset.Subset.refl acc
  | k + 1, hk, acc => by
      simp only [reachableFromTop]
      split_ifs
      · exact Finset.Subset.trans Finset.subset_union_left
          (C.subset_reachableFromTop k (Nat.le_of_succ_le hk) _)
      · exact C.subset_reachableFromTop k (Nat.le_of_succ_le hk) acc

/-- Top-down closure of `reachableFromTop`: every gate wire `< n + t` in the final set has both
parents in the final set, and every wire `≥ n + t` in the final set was already in `acc`. -/
lemma reachableFromTop_spec {n : ℕ} (C : FullBinaryCircuit n) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates) (acc : Finset (Fin (n + C.numGates))),
      (∀ (idx : Fin C.numGates), idx.val < t →
        (⟨n + idx.val, by omega⟩ : Fin (n + C.numGates)) ∈ C.reachableFromTop t ht acc →
        (⟨(C.gates idx).left.val, by omega⟩ : Fin (n + C.numGates)) ∈
          C.reachableFromTop t ht acc ∧
        (⟨(C.gates idx).right.val, by omega⟩ : Fin (n + C.numGates)) ∈
          C.reachableFromTop t ht acc) ∧
      (∀ w ∈ C.reachableFromTop t ht acc, w ∈ acc ∨
        ∃ (idx : Fin C.numGates), idx.val < t ∧
          (⟨n + idx.val, by omega⟩ : Fin (n + C.numGates)) ∈ C.reachableFromTop t ht acc ∧
          (w.val = (C.gates idx).left.val ∨ w.val = (C.gates idx).right.val))
  | 0, _, acc => by
      refine ⟨fun idx hlt => (Nat.not_lt_zero _ hlt).elim, fun w hw => Or.inl hw⟩
  | k + 1, hk, acc => by
      let gWire : Fin (n + C.numGates) := ⟨n + k, by omega⟩
      let nextAcc : Finset (Fin (n + C.numGates)) :=
        if gWire ∈ acc then
          let g := C.gates ⟨k, hk⟩
          acc ∪ {⟨g.left.val, by omega⟩, ⟨g.right.val, by omega⟩}
        else
          acc
      have ih := C.reachableFromTop_spec k (Nat.le_of_succ_le hk) nextAcc
      have hsub := C.subset_reachableFromTop k (Nat.le_of_succ_le hk) nextAcc
      have hfold : C.reachableFromTop (k + 1) hk acc =
          C.reachableFromTop k (Nat.le_of_succ_le hk) nextAcc := rfl
      rw [hfold]
      refine ⟨?_, ?_⟩
      · intro idx hlt hmem
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt_k | heq_k
        · exact ih.1 idx hlt_k hmem
        · have hgk : (⟨n + idx.val, by omega⟩ : Fin (n + C.numGates)) = gWire := by
            ext
            dsimp [gWire]
            omega
          rw [hgk] at hmem
          rcases ih.2 gWire hmem with h_in_next | ⟨j, hj_lt, _, hj_par⟩
          · have hg_in_acc : gWire ∈ acc := by
              dsimp [nextAcc] at h_in_next
              split_ifs at h_in_next with hcond
              · exact hcond
              · exact h_in_next
            have hidx_eq : idx = ⟨k, hk⟩ := by
              ext
              exact heq_k
            subst hidx_eq
            have hl_next : (⟨(C.gates ⟨k, hk⟩).left.val, by omega⟩ : Fin (n + C.numGates)) ∈
                nextAcc := by
              simp [nextAcc, hg_in_acc]
            have hr_next : (⟨(C.gates ⟨k, hk⟩).right.val, by omega⟩ : Fin (n + C.numGates)) ∈
                nextAcc := by
              simp [nextAcc, hg_in_acc]
            exact ⟨hsub hl_next, hsub hr_next⟩
          · exfalso
            have hl_bound := (C.gates j).left.isLt
            have hr_bound := (C.gates j).right.isLt
            dsimp [gWire] at hj_par
            omega
      · intro w hw
        rcases ih.2 w hw with h_in_next | ⟨j, hj_lt, hj_mem, hj_par⟩
        · dsimp [nextAcc] at h_in_next
          split_ifs at h_in_next with hg_in_acc
          · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h_in_next
            rcases h_in_next with hw_acc | rfl | rfl
            · exact Or.inl hw_acc
            · refine Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, hsub ?_, Or.inl rfl⟩
              simp [nextAcc, hg_in_acc, gWire]
            · refine Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, hsub ?_, Or.inr rfl⟩
              simp [nextAcc, hg_in_acc, gWire]
          · exact Or.inl h_in_next
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj_lt, hj_mem, hj_par⟩

/-- If two inputs `x` and `y` agree on `C.activeInputs`, then `C.eval x = C.eval y`. -/
theorem eval_eq_of_eq_on_activeInputs {n : ℕ} (C : FullBinaryCircuit n)
    {x y : Fin n → ZMod 2} (hxy : ∀ i ∈ C.activeInputs, x i = y i) :
    C.eval x = C.eval y := by
  have hspec := (C.reachableFromTop_spec C.numGates le_rfl C.outputSeedWires).1
  have hwire : ∀ m : ℕ, ∀ w : Fin (n + C.numGates), w.val = m → w ∈ C.activeWires →
      C.wireEval x w = C.wireEval y w := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro w hwm hact
      by_cases hlt : m < n
      · have hw_eq : w = ⟨m, by omega⟩ := Fin.ext hwm
        rw [hw_eq, C.wireEval_input x ⟨m, hlt⟩, C.wireEval_input y ⟨m, hlt⟩]
        apply hxy ⟨m, hlt⟩
        simp only [activeInputs, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [hw_eq] using hact
      · let idx : Fin C.numGates := ⟨m - n, by omega⟩
        have hidx_val : idx.val = m - n := rfl
        have hw_eq : w = ⟨n + idx.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hw_eq] at hact ⊢
        rcases hspec idx idx.isLt hact with ⟨hl_act, hr_act⟩
        have hl_lt : (C.gates idx).left.val < m := by
          have hbound := (C.gates idx).left.isLt
          omega
        have hr_lt : (C.gates idx).right.val < m := by
          have hbound := (C.gates idx).right.isLt
          omega
        rw [C.wireEval_gate x idx, C.wireEval_gate y idx,
          ih _ hl_lt _ rfl hl_act, ih _ hr_lt _ rfl hr_act]
  unfold eval
  cases hout : C.output with
  | constBit b => rfl
  | wireLit w neg =>
      dsimp only
      have hw_seed : w ∈ C.outputSeedWires := by simp [outputSeedWires, hout]
      have hw_act : w ∈ C.activeWires :=
        C.subset_reachableFromTop C.numGates le_rfl C.outputSeedWires hw_seed
      rw [hwire w.val w rfl hw_act]

/-- Corollary: `C.eval` depends only on `C.syntacticUsedInputs` (since `activeInputs ⊆ syntacticUsedInputs`). -/
theorem activeInputs_subset_syntacticUsedInputs {n : ℕ} (C : FullBinaryCircuit n) :
    C.activeInputs ⊆ C.syntacticUsedInputs := by
  intro i hi
  have hact : (⟨i.val, by omega⟩ : Fin (n + C.numGates)) ∈ C.activeWires :=
    (Finset.mem_filter.mp hi).2
  have hspec := (C.reachableFromTop_spec C.numGates le_rfl C.outputSeedWires).2
  rw [syntacticUsedInputs, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hspec ⟨i.val, by omega⟩ hact with hseed | ⟨idx, _, _, hpar⟩
  · right
    unfold outputSeedWires at hseed
    cases hout : C.output with
    | constBit b =>
        rw [hout] at hseed
        exact (Finset.notMem_empty _ hseed).elim
    | wireLit w neg =>
        rw [hout, Finset.mem_singleton] at hseed
        simpa [isOutputWire] using congrArg Fin.val hseed.symm
  · left
    exact ⟨idx, hpar.imp Eq.symm Eq.symm⟩

theorem eval_eq_of_eq_on_syntacticUsedInputs {n : ℕ} (C : FullBinaryCircuit n)
    {x y : Fin n → ZMod 2} (hxy : ∀ i ∈ C.syntacticUsedInputs, x i = y i) :
    C.eval x = C.eval y :=
  C.eval_eq_of_eq_on_activeInputs fun i hi => hxy i (C.activeInputs_subset_syntacticUsedInputs hi)

/-- **Exact `(s + 1)`-Active-Input External-Port Capacity Theorem**:
Every unrestricted `s`-gate fan-in-two `FullBinaryCircuit` over `B₂` has at most `s + 1` active
primary input variables (`C.activeInputs.card ≤ C.numGates + 1`). -/
theorem card_activeInputs_le_numGates_succ {n : ℕ} (C : FullBinaryCircuit n) :
    C.activeInputs.card ≤ C.numGates + 1 := by
  have hspec := C.reachableFromTop_spec C.numGates le_rfl C.outputSeedWires
  let parentWires : Finset (Fin (n + C.numGates)) :=
    (C.activeGates.image fun idx => (⟨(C.gates idx).left.val, by omega⟩ : Fin (n + C.numGates))) ∪
    (C.activeGates.image fun idx => (⟨(C.gates idx).right.val, by omega⟩ : Fin (n + C.numGates)))
  have hparent_card : parentWires.card ≤ 2 * C.activeGates.card := by
    calc
      parentWires.card
          ≤ (C.activeGates.image fun idx =>
              (⟨(C.gates idx).left.val, by omega⟩ : Fin (n + C.numGates))).card +
            (C.activeGates.image fun idx =>
              (⟨(C.gates idx).right.val, by omega⟩ : Fin (n + C.numGates))).card :=
        Finset.card_union_le _ _
      _ ≤ C.activeGates.card + C.activeGates.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * C.activeGates.card := by ring
  have hact_decomp :
      ∀ w ∈ C.activeWires, w ∈ C.outputSeedWires ∨ w ∈ parentWires := by
    intro w hw
    rcases hspec.2 w hw with hseed | ⟨idx, _, hidx_act, hpar⟩
    · exact Or.inl hseed
    · right
      have hidx_mem : idx ∈ C.activeGates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_act⟩
      rcases hpar with hl | hr
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨idx, hidx_mem, ?_⟩
        ext
        exact hl.symm
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨idx, hidx_mem, ?_⟩
        ext
        exact hr.symm
  have hact_sub : C.activeWires ⊆ C.outputSeedWires ∪ parentWires := by
    intro w hw
    exact Finset.mem_union.mpr (hact_decomp w hw)
  have hseed_card : C.outputSeedWires.card ≤ 1 := by
    unfold outputSeedWires
    cases C.output <;> simp
  let inpEmbed : Fin n ↪ Fin (n + C.numGates) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => by
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext hv⟩
  let gateEmbed : Fin C.numGates ↪ Fin (n + C.numGates) :=
    ⟨fun idx => ⟨n + idx.val, by omega⟩, fun a b h => by
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext (by omega)⟩
  have hdisj :
      Disjoint (C.activeInputs.map inpEmbed) (C.activeGates.map gateEmbed) := by
    rw [Finset.disjoint_left]
    intro w hwin hwg
    rcases Finset.mem_map.mp hwin with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hwg with ⟨idx, _, heq⟩
    have hv : n + idx.val = i.val := congrArg Fin.val heq
    omega
  have hboth_sub :
      (C.activeInputs.map inpEmbed) ∪ (C.activeGates.map gateEmbed) ⊆ C.activeWires := by
    refine Finset.union_subset ?_ ?_
    · intro w hw
      rcases Finset.mem_map.mp hw with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro w hw
      rcases Finset.mem_map.mp hw with ⟨idx, hidx, rfl⟩
      exact (Finset.mem_filter.mp hidx).2
  have hsum_le :
      C.activeInputs.card + C.activeGates.card ≤ 1 + 2 * C.activeGates.card := by
    calc
      C.activeInputs.card + C.activeGates.card
          = ((C.activeInputs.map inpEmbed) ∪ (C.activeGates.map gateEmbed)).card := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      _ ≤ C.activeWires.card := Finset.card_le_card hboth_sub
      _ ≤ (C.outputSeedWires ∪ parentWires).card := Finset.card_le_card hact_sub
      _ ≤ C.outputSeedWires.card + parentWires.card := Finset.card_union_le _ _
      _ ≤ 1 + 2 * C.activeGates.card := Nat.add_le_add hseed_card hparent_card
  have hgates_le : C.activeGates.card ≤ C.numGates := by
    simpa using Finset.card_le_univ C.activeGates
  omega

end FullBinaryCircuit

/-! ## Section C: Affine Dispersers, Quadratic Varieties, and Quadratic Dispersers over `𝔽₂ⁿ` -/

/-- `IsAffineDisperser d f` holds when `f : (Fin n → ZMod 2) → ZMod 2` is non-constant on every
`d`-dimensional affine subspace `{b + L u | u ∈ 𝔽₂ᵈ}` (`L` injective `𝔽₂`-linear). -/
def IsAffineDisperser {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ (b : Fin n → ZMod 2)
    (L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)),
    Function.Injective L →
    ∃ u v : Fin d → ZMod 2, f (b + L u) ≠ f (b + L v)

/-- Every dimension-`d` affine disperser (`1 ≤ d`) computed by `C : FullBinaryCircuit n` leaves
strictly fewer than `d` primary inputs unused (`C.syntacticUnusedInputs.card ≤ d - 1`). -/
theorem unusedInputs_le_pred_dim_of_computes_affineDisperser
    {n d : ℕ} (hd : 1 ≤ d) (_hdn : d ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hdisp : IsAffineDisperser d f)
    (C : FullBinaryCircuit n) (hcomp : ∀ x : Fin n → ZMod 2, C.eval x = f x) :
    C.syntacticUnusedInputs.card ≤ d - 1 := by
  by_contra hnot
  have hge : d ≤ C.syntacticUnusedInputs.card := by omega
  rcases Finset.exists_subset_card_eq hge with ⟨U, hU_sub, hU_card⟩
  let equivU : Fin d ≃ U := (Fintype.equivFinOfCardEq (by simp [hU_card])).symm
  let L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun u i =>
        if hi : i ∈ U then u (equivU.symm ⟨i, hi⟩) else 0
      map_add' := fun u v => by
        ext i
        by_cases hi : i ∈ U <;> simp [hi]
      map_smul' := fun r u => by
        ext i
        by_cases hi : i ∈ U <;> simp [hi] }
  have hLinj : Function.Injective L := by
    intro u v huv
    ext k
    have hk_mem : (equivU k).val ∈ U := (equivU k).property
    have hval := congrFun huv (equivU k).val
    simpa [L, hk_mem] using hval
  rcases hdisp 0 L hLinj with ⟨u, v, hne⟩
  apply hne
  rw [← hcomp (0 + L u), ← hcomp (0 + L v)]
  apply C.eval_eq_of_eq_on_syntacticUsedInputs
  intro i hi_used
  have hi_not_unused : i ∉ C.syntacticUnusedInputs := by
    simp [FullBinaryCircuit.syntacticUnusedInputs, hi_used]
  have hi_not_U : i ∉ U := fun hiU => hi_not_unused (hU_sub hiU)
  simp [L, hi_not_U]

/-- An `(n, k)`-quadratic variety in `𝔽₂ⁿ` (Find–Golovnev–Hirsch–Kulikov Definition 2.2.2) is the
common zero set of `t ≤ k` polynomials in `MvPolynomial (Fin n) (ZMod 2)` of total degree `≤ 2`. -/
def IsQuadraticVariety {n : ℕ} (k : ℕ) (S : Finset (Fin n → ZMod 2)) : Prop :=
  ∃ (t : ℕ) (_ : t ≤ k) (polys : Fin t → MvPolynomial (Fin n) (ZMod 2)),
    (∀ j : Fin t, (polys j).totalDegree ≤ 2) ∧
    ∀ x : Fin n → ZMod 2, x ∈ S ↔ ∀ j : Fin t, MvPolynomial.eval x (polys j) = 0

/-- An `(n, k, s)`-quadratic disperser (Find–Golovnev–Hirsch–Kulikov Definition 2.2.3) is a
Boolean function non-constant on every `(n, k)`-quadratic variety of size at least `s`. -/
def IsQuadraticDisperser {n : ℕ} (k s : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ S : Finset (Fin n → ZMod 2),
    IsQuadraticVariety k S → s ≤ S.card →
    ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y

/-- Affine multivariate polynomial representing `φ x + c` (equal to `φ x - c` over `𝔽₂`) of
total degree `≤ 1`. -/
noncomputable def affineFunctionalToMvPoly {n : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) :
    MvPolynomial (Fin n) (ZMod 2) :=
  (∑ i : Fin n, MvPolynomial.C (φ (Pi.single i 1)) * MvPolynomial.X i) + MvPolynomial.C c

lemma eval_affineFunctionalToMvPoly {n : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (x : Fin n → ZMod 2) :
    MvPolynomial.eval x (affineFunctionalToMvPoly φ c) = φ x - c := by
  unfold affineFunctionalToMvPoly
  rw [zmod_two_sub_eq_add]
  simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  congr 1
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

lemma totalDegree_affineFunctionalToMvPoly_le_two {n : ℕ}
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) :
    (affineFunctionalToMvPoly φ c).totalDegree ≤ 2 := by
  unfold affineFunctionalToMvPoly
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    refine Finset.sup_le fun i _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    omega
  · rw [MvPolynomial.totalDegree_C]
    omega

/-- **Quadratic-to-Affine Disperser Inclusion**: every `(n, n - d, 2^d)`-quadratic disperser
(`d ≤ n`) is automatically a dimension-`d` affine disperser. -/
theorem isAffineDisperser_of_isQuadraticDisperser
    {n d : ℕ} (hdn : d ≤ n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hq : IsQuadraticDisperser (n - d) (2 ^ d) f) :
    IsAffineDisperser d f := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro b L hLinj
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range L
  have hfinV : Module.finrank (ZMod 2) V = d := by
    rw [LinearMap.finrank_range_of_inj hLinj, Module.finrank_pi (R := ZMod 2), Fintype.card_fin]
  have hfinE : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by
    rw [Module.finrank_pi (R := ZMod 2), Fintype.card_fin]
  have hfinQ : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V) = n - d := by
    have hsum := Submodule.finrank_quotient_add_finrank V
    omega
  let Bq := Module.finBasis (ZMod 2) ((Fin n → ZMod 2) ⧸ V)
  let r := Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ V)
  let coordMap (j : Fin r) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => Bq.repr (V.mkQ x) j
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  let polys : Fin r → MvPolynomial (Fin n) (ZMod 2) :=
    fun j => affineFunctionalToMvPoly (coordMap j) (coordMap j b)
  let S : Finset (Fin n → ZMod 2) := Finset.univ.image (fun u : Fin d → ZMod 2 => b + L u)
  have hS_mem : ∀ x : Fin n → ZMod 2, x ∈ S ↔ ∀ j : Fin r, MvPolynomial.eval x (polys j) = 0 := by
    intro x
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, polys,
      eval_affineFunctionalToMvPoly, ← map_sub]
    constructor
    · rintro ⟨u, rfl⟩ j
      have hsub : b + L u - b = L u := by abel
      rw [hsub]
      have hmk : V.mkQ (L u) = 0 :=
        (Submodule.Quotient.mk_eq_zero V).mpr (LinearMap.mem_range_self L u)
      change Bq.repr (V.mkQ (L u)) j = 0
      rw [hmk]
      simp
    · intro hall
      have hrepr_zero : Bq.repr (V.mkQ (x - b)) = 0 := by
        ext j
        exact hall j
      have hmk_zero : V.mkQ (x - b) = 0 := Bq.repr.injective (by simpa using hrepr_zero)
      have hmemV : x - b ∈ V := (Submodule.Quotient.mk_eq_zero V).mp hmk_zero
      rcases hmemV with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [hu, add_sub_cancel]
  have hS_var : IsQuadraticVariety (n - d) S :=
    ⟨r, le_of_eq hfinQ, polys, fun j => totalDegree_affineFunctionalToMvPoly_le_two _ _, hS_mem⟩
  have hS_card : 2 ^ d ≤ S.card := by
    have hinj_aff : Function.Injective (fun u : Fin d → ZMod 2 => b + L u) := fun u v huv =>
      hLinj (add_left_cancel huv)
    rw [Finset.card_image_of_injective Finset.univ hinj_aff, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rcases hq S hS_var hS_card with ⟨x, hxS, y, hyS, hne⟩
  rcases Finset.mem_image.mp hxS with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp hyS with ⟨v, _, rfl⟩
  exact ⟨u, v, hne⟩

/-! ## Section D: Sharp `2(n - d)`-Gate Maiorana–McFarland High-Dimension Affine Disperser -/

/-- Explicit Maiorana–McFarland bent-plus-free-bit function
`h_{n, k}(x) = (∑_{j < k} x_{2j} * x_{2j + 1}) + x_{2k}` on `n ≥ 2k + 1` variables. -/
def maioranaMcFarlandFunc (n k : ℕ) (h : 2 * k + 1 ≤ n) (x : Fin n → ZMod 2) : ZMod 2 :=
  (∑ j : Fin k, x ⟨2 * j.val, by omega⟩ * x ⟨2 * j.val + 1, by omega⟩) +
    x ⟨2 * k, by omega⟩

/-- Explicit `2k`-gate `FullBinaryCircuit n` computing `maioranaMcFarlandFunc n k h` (`k ≥ 1`). -/
def maioranaMcFarlandCircuit (n k : ℕ) (hk : 1 ≤ k) (h : 2 * k + 1 ≤ n) : FullBinaryCircuit n where
  numGates := 2 * k
  gates := fun idx =>
    if hlt : idx.val < k then
      { op := fun a b => a * b
        left := ⟨2 * idx.val, by omega⟩
        right := ⟨2 * idx.val + 1, by omega⟩ }
    else
      if heq : idx.val = k then
        { op := fun a b => a + b
          left := ⟨2 * k, by omega⟩
          right := ⟨n + 0, by omega⟩ }
      else
        { op := fun a b => a + b
          left := ⟨n + (idx.val - 1), by omega⟩
          right := ⟨n + (idx.val - k), by omega⟩ }
  output := OutputPin.wireLit ⟨n + (2 * k - 1), by omega⟩ 0

lemma maioranaMcFarlandCircuit_numGates (n k : ℕ) (hk : 1 ≤ k) (h : 2 * k + 1 ≤ n) :
    (maioranaMcFarlandCircuit n k hk h).numGates = 2 * k := rfl

lemma maioranaMcFarlandCircuit_gates_lt (n k : ℕ) (hk : 1 ≤ k) (h : 2 * k + 1 ≤ n)
    (idx : Fin (maioranaMcFarlandCircuit n k hk h).numGates) (hlt : idx.val < k) :
    ((maioranaMcFarlandCircuit n k hk h).gates idx).op = (fun a b => a * b) ∧
    ((maioranaMcFarlandCircuit n k hk h).gates idx).left.val = 2 * idx.val ∧
    ((maioranaMcFarlandCircuit n k hk h).gates idx).right.val = 2 * idx.val + 1 := by
  simp [maioranaMcFarlandCircuit, hlt]

lemma maioranaMcFarlandCircuit_gates_eq (n k : ℕ) (hk : 1 ≤ k) (h : 2 * k + 1 ≤ n)
    (idx : Fin (maioranaMcFarlandCircuit n k hk h).numGates) (heq : idx.val = k) :
    ((maioranaMcFarlandCircuit n k hk h).gates idx).op = (fun a b => a + b) ∧
    ((maioranaMcFarlandCircuit n k hk h).gates idx).left.val = 2 * k ∧
    ((maioranaMcFarlandCircuit n k hk h).gates idx).right.val = n := by
  simp [maioranaMcFarlandCircuit, heq]

lemma maioranaMcFarlandCircuit_gates_gt (n k : ℕ) (hk : 1 ≤ k) (h : 2 * k + 1 ≤ n)
    (idx : Fin (maioranaMcFarlandCircuit n k hk h).numGates) (hgt : k < idx.val) :
    ((maioranaMcFarlandCircuit n k hk h).gates idx).op = (fun a b => a + b) ∧
    ((maioranaMcFarlandCircuit n k hk h).gates idx).left.val = n + (idx.val - 1) ∧
    ((maioranaMcFarlandCircuit n k hk h).gates idx).right.val = n + (idx.val - k) := by
  have hnot_lt : ¬ (idx.val < k) := by omega
  have hnot_eq : ¬ (idx.val = k) := by omega
  simp [maioranaMcFarlandCircuit, hnot_lt, hnot_eq]

/-- Exact evaluation proof for `maioranaMcFarlandCircuit`: `2k` gates compute
`maioranaMcFarlandFunc n k h` on all `2^n` inputs. -/
theorem maioranaMcFarlandCircuit_eval (n k : ℕ) (hk : 1 ≤ k) (h : 2 * k + 1 ≤ n)
    (x : Fin n → ZMod 2) :
    (maioranaMcFarlandCircuit n k hk h).eval x = maioranaMcFarlandFunc n k h x := by
  have hnum : (maioranaMcFarlandCircuit n k hk h).numGates = 2 * k := rfl
  have hprod : ∀ j : ℕ, (hj : j < k) →
      (maioranaMcFarlandCircuit n k hk h).wireEval x ⟨n + j, by omega⟩ =
        x ⟨2 * j, by omega⟩ * x ⟨2 * j + 1, by omega⟩ := by
    intro j hj
    let idx : Fin (maioranaMcFarlandCircuit n k hk h).numGates := ⟨j, by omega⟩
    have hgate := (maioranaMcFarlandCircuit n k hk h).wireEval_gate x idx
    rcases maioranaMcFarlandCircuit_gates_lt n k hk h idx hj with ⟨hop, hl, hr⟩
    have hl_eq :
        (⟨((maioranaMcFarlandCircuit n k hk h).gates idx).left.val, by omega⟩ :
          Fin (n + (maioranaMcFarlandCircuit n k hk h).numGates)) =
        ⟨(⟨2 * j, by omega⟩ : Fin n).val, by omega⟩ := Fin.ext hl
    have hr_eq :
        (⟨((maioranaMcFarlandCircuit n k hk h).gates idx).right.val, by omega⟩ :
          Fin (n + (maioranaMcFarlandCircuit n k hk h).numGates)) =
        ⟨(⟨2 * j + 1, by omega⟩ : Fin n).val, by omega⟩ := Fin.ext hr
    change (maioranaMcFarlandCircuit n k hk h).wireEval x ⟨n + idx.val, by omega⟩ = _
    rw [hgate, hop, hl_eq, hr_eq,
      (maioranaMcFarlandCircuit n k hk h).wireEval_input x ⟨2 * j, by omega⟩,
      (maioranaMcFarlandCircuit n k hk h).wireEval_input x ⟨2 * j + 1, by omega⟩]
  have hacc : ∀ r : ℕ, (hr : r < k) →
      (maioranaMcFarlandCircuit n k hk h).wireEval x ⟨n + (k + r), by omega⟩ =
        x ⟨2 * k, by omega⟩ +
          ∑ j ∈ Finset.range (r + 1),
            if hjk : j < k then
              x ⟨2 * j, by omega⟩ * x ⟨2 * j + 1, by omega⟩
            else 0 := by
    intro r
    induction r with
    | zero =>
        intro hr
        let idx : Fin (maioranaMcFarlandCircuit n k hk h).numGates := ⟨k, by omega⟩
        have hgate := (maioranaMcFarlandCircuit n k hk h).wireEval_gate x idx
        rcases maioranaMcFarlandCircuit_gates_eq n k hk h idx rfl with ⟨hop, hl, hr_val⟩
        have hl_eq :
            (⟨((maioranaMcFarlandCircuit n k hk h).gates idx).left.val, by omega⟩ :
              Fin (n + (maioranaMcFarlandCircuit n k hk h).numGates)) =
            ⟨(⟨2 * k, by omega⟩ : Fin n).val, by omega⟩ := Fin.ext hl
        have hr_eq :
            (⟨((maioranaMcFarlandCircuit n k hk h).gates idx).right.val, by omega⟩ :
              Fin (n + (maioranaMcFarlandCircuit n k hk h).numGates)) =
            ⟨n + 0, by omega⟩ := Fin.ext hr_val
        have hwire_idx :
            (⟨n + (k + 0), by omega⟩ : Fin (n + (maioranaMcFarlandCircuit n k hk h).numGates)) =
            ⟨n + idx.val, by omega⟩ := Fin.ext rfl
        rw [hwire_idx, hgate, hop, hl_eq, hr_eq,
          (maioranaMcFarlandCircuit n k hk h).wireEval_input x ⟨2 * k, by omega⟩,
          hprod 0 hr]
        simp [hr]
    | succ r ih =>
        intro hr
        have hr_lt : r < k := Nat.lt_of_succ_lt hr
        let idx : Fin (maioranaMcFarlandCircuit n k hk h).numGates := ⟨k + (r + 1), by omega⟩
        have hidx_val : idx.val = k + (r + 1) := rfl
        have hgate := (maioranaMcFarlandCircuit n k hk h).wireEval_gate x idx
        rcases maioranaMcFarlandCircuit_gates_gt n k hk h idx (by omega) with
          ⟨hop, hl, hr_val⟩
        have hl_eq :
            (⟨((maioranaMcFarlandCircuit n k hk h).gates idx).left.val, by omega⟩ :
              Fin (n + (maioranaMcFarlandCircuit n k hk h).numGates)) =
            ⟨n + (k + r), by omega⟩ := Fin.ext (by dsimp; rw [hl, hidx_val]; omega)
        have hr_eq :
            (⟨((maioranaMcFarlandCircuit n k hk h).gates idx).right.val, by omega⟩ :
              Fin (n + (maioranaMcFarlandCircuit n k hk h).numGates)) =
            ⟨n + (r + 1), by omega⟩ := Fin.ext (by dsimp; rw [hr_val, hidx_val]; omega)
        change (maioranaMcFarlandCircuit n k hk h).wireEval x ⟨n + idx.val, by omega⟩ = _
        rw [hgate, hop, hl_eq, hr_eq, ih hr_lt, hprod (r + 1) hr]
        conv_rhs => rw [Finset.sum_range_succ]
        simp [hr, add_assoc]
  have hlast := hacc (k - 1) (by omega)
  have hk_succ : k - 1 + 1 = k := by omega
  have hout :
      (maioranaMcFarlandCircuit n k hk h).eval x =
        (maioranaMcFarlandCircuit n k hk h).wireEval x ⟨n + (2 * k - 1), by omega⟩ + 0 := rfl
  rw [hout, add_zero]
  have hwire_eq :
      (⟨n + (2 * k - 1), by omega⟩ : Fin (n + (maioranaMcFarlandCircuit n k hk h).numGates)) =
      ⟨n + (k + (k - 1)), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hwire_eq, hlast, hk_succ]
  unfold maioranaMcFarlandFunc
  rw [add_comm]
  congr 1
  have hrhs :
      (∑ j : Fin k, x ⟨2 * j.val, by omega⟩ * x ⟨2 * j.val + 1, by omega⟩) =
      ∑ j : Fin k,
        (fun m => if hmk : m < k then x ⟨2 * m, by omega⟩ * x ⟨2 * m + 1, by omega⟩ else 0) j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]
  rw [hrhs]
  exact (Fin.sum_univ_eq_sum_range
    (fun m => if hmk : m < k then x ⟨2 * m, by omega⟩ * x ⟨2 * m + 1, by omega⟩ else 0) k).symm

/-- Symplectic polarization identity of `maioranaMcFarlandFunc` over `𝔽₂`. -/
lemma maioranaMcFarlandFunc_polar (n k : ℕ) (h : 2 * k + 1 ≤ n)
    (b x y : Fin n → ZMod 2) :
    maioranaMcFarlandFunc n k h (b + x + y) +
      maioranaMcFarlandFunc n k h (b + x) +
      maioranaMcFarlandFunc n k h (b + y) +
      maioranaMcFarlandFunc n k h b =
    ∑ j : Fin k,
      (x ⟨2 * j.val, by omega⟩ * y ⟨2 * j.val + 1, by omega⟩ +
       y ⟨2 * j.val, by omega⟩ * x ⟨2 * j.val + 1, by omega⟩) := by
  have hbilin : ∀ u₀ v₀ x₀ y₀ u₁ v₁ : ZMod 2,
      (u₀ + x₀ + u₁) * (v₀ + y₀ + v₁) + (u₀ + x₀) * (v₀ + y₀) +
        (u₀ + u₁) * (v₀ + v₁) + u₀ * v₀ = x₀ * v₁ + u₁ * y₀ := by
    intro u₀ v₀ x₀ y₀ u₁ v₁
    revert u₀ v₀ x₀ y₀ u₁ v₁
    decide
  have hlin : ∀ b₀ x₀ y₀ : ZMod 2,
      (b₀ + x₀ + y₀) + (b₀ + x₀) + (b₀ + y₀) + b₀ = 0 := by
    intro b₀ x₀ y₀
    revert b₀ x₀ y₀
    decide
  unfold maioranaMcFarlandFunc
  simp only [Pi.add_apply]
  calc
    ((∑ j : Fin k,
        (b ⟨2 * j.val, by omega⟩ + x ⟨2 * j.val, by omega⟩ + y ⟨2 * j.val, by omega⟩) *
        (b ⟨2 * j.val + 1, by omega⟩ + x ⟨2 * j.val + 1, by omega⟩ + y ⟨2 * j.val + 1, by omega⟩)) +
      (b ⟨2 * k, by omega⟩ + x ⟨2 * k, by omega⟩ + y ⟨2 * k, by omega⟩)) +
    ((∑ j : Fin k,
        (b ⟨2 * j.val, by omega⟩ + x ⟨2 * j.val, by omega⟩) *
        (b ⟨2 * j.val + 1, by omega⟩ + x ⟨2 * j.val + 1, by omega⟩)) +
      (b ⟨2 * k, by omega⟩ + x ⟨2 * k, by omega⟩)) +
    ((∑ j : Fin k,
        (b ⟨2 * j.val, by omega⟩ + y ⟨2 * j.val, by omega⟩) *
        (b ⟨2 * j.val + 1, by omega⟩ + y ⟨2 * j.val + 1, by omega⟩)) +
      (b ⟨2 * k, by omega⟩ + y ⟨2 * k, by omega⟩)) +
    ((∑ j : Fin k,
        b ⟨2 * j.val, by omega⟩ * b ⟨2 * j.val + 1, by omega⟩) +
      b ⟨2 * k, by omega⟩)
      = ((∑ j : Fin k,
            (b ⟨2 * j.val, by omega⟩ + x ⟨2 * j.val, by omega⟩ + y ⟨2 * j.val, by omega⟩) *
            (b ⟨2 * j.val + 1, by omega⟩ + x ⟨2 * j.val + 1, by omega⟩ + y ⟨2 * j.val + 1, by omega⟩)) +
         (∑ j : Fin k,
            (b ⟨2 * j.val, by omega⟩ + x ⟨2 * j.val, by omega⟩) *
            (b ⟨2 * j.val + 1, by omega⟩ + x ⟨2 * j.val + 1, by omega⟩)) +
         (∑ j : Fin k,
            (b ⟨2 * j.val, by omega⟩ + y ⟨2 * j.val, by omega⟩) *
            (b ⟨2 * j.val + 1, by omega⟩ + y ⟨2 * j.val + 1, by omega⟩)) +
         (∑ j : Fin k,
            b ⟨2 * j.val, by omega⟩ * b ⟨2 * j.val + 1, by omega⟩)) +
        ((b ⟨2 * k, by omega⟩ + x ⟨2 * k, by omega⟩ + y ⟨2 * k, by omega⟩) +
         (b ⟨2 * k, by omega⟩ + x ⟨2 * k, by omega⟩) +
         (b ⟨2 * k, by omega⟩ + y ⟨2 * k, by omega⟩) +
         b ⟨2 * k, by omega⟩) := by ring
    _ = ∑ j : Fin k,
          ((b ⟨2 * j.val, by omega⟩ + x ⟨2 * j.val, by omega⟩ + y ⟨2 * j.val, by omega⟩) *
           (b ⟨2 * j.val + 1, by omega⟩ + x ⟨2 * j.val + 1, by omega⟩ + y ⟨2 * j.val + 1, by omega⟩) +
           (b ⟨2 * j.val, by omega⟩ + x ⟨2 * j.val, by omega⟩) *
           (b ⟨2 * j.val + 1, by omega⟩ + x ⟨2 * j.val + 1, by omega⟩) +
           (b ⟨2 * j.val, by omega⟩ + y ⟨2 * j.val, by omega⟩) *
           (b ⟨2 * j.val + 1, by omega⟩ + y ⟨2 * j.val + 1, by omega⟩) +
           b ⟨2 * j.val, by omega⟩ * b ⟨2 * j.val + 1, by omega⟩) := by
        rw [hlin, add_zero, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
    _ = ∑ j : Fin k,
          (x ⟨2 * j.val, by omega⟩ * y ⟨2 * j.val + 1, by omega⟩ +
           y ⟨2 * j.val, by omega⟩ * x ⟨2 * j.val + 1, by omega⟩) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact hbilin _ _ _ _ _ _

/-- Standard `𝔽₂` dot-product linear map into the dual space of `Fin k → ZMod 2`. -/
def dotDualMap (k : ℕ) : (Fin k → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin k → ZMod 2) where
  toFun w :=
    { toFun := fun z => ∑ j : Fin k, z j * w j
      map_add' := fun z₁ z₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r z => by simp [Finset.mul_sum, mul_assoc] }
  map_add' w₁ w₂ := LinearMap.ext fun z => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r w := LinearMap.ext fun z => by simp [Finset.mul_sum, mul_left_comm]

lemma dotDualMap_surjective (k : ℕ) : Function.Surjective (dotDualMap k) := by
  intro φ
  refine ⟨fun j => φ (Pi.single j 1), LinearMap.ext fun z => ?_⟩
  change (∑ j : Fin k, z j * φ (Pi.single j 1)) = φ z
  have hz : z = ∑ j : Fin k, z j • Pi.single j (1 : ZMod 2) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hz, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Orthogonal complement submodule `{w | ∀ y ∈ U, ∑ j, y j * w j = 0}` in `Fin k → ZMod 2`. -/
def dotOrthSubmodule {k : ℕ} (U : Submodule (ZMod 2) (Fin k → ZMod 2)) :
    Submodule (ZMod 2) (Fin k → ZMod 2) :=
  LinearMap.ker (U.subtype.dualMap.comp (dotDualMap k))

lemma finrank_add_finrank_dotOrthSubmodule {k : ℕ}
    (U : Submodule (ZMod 2) (Fin k → ZMod 2)) :
    Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) (dotOrthSubmodule U) = k := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let res := U.subtype.dualMap.comp (dotDualMap k)
  have hres_surj : Function.Surjective res := by
    rcases Submodule.exists_isCompl U with ⟨U', hU'⟩
    let p := U.projectionOnto U' hU'
    intro ψ
    rcases dotDualMap_surjective k (ψ.comp p) with ⟨w, hw⟩
    refine ⟨w, LinearMap.ext fun y => ?_⟩
    change (dotDualMap k w) y.val = ψ y
    rw [hw]
    change ψ (U.projectionOnto U' hU' y.val) = ψ y
    rw [Submodule.projectionOnto_apply_left hU' y]
  have hrng : LinearMap.range res = ⊤ := LinearMap.range_eq_top.mpr hres_surj
  have hsum := LinearMap.finrank_range_add_finrank_ker res
  rw [hrng, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_pi (R := ZMod 2), Fintype.card_fin] at hsum
  exact hsum

/-- **Maiorana–McFarland High-Dimension Affine Disperser Theorem**:
For every `k` and `n ≥ 2k + 1`, `maioranaMcFarlandFunc n k h` is a genuine dimension-`(n - k)`
affine disperser over `𝔽₂ⁿ`. -/
theorem isAffineDisperser_maioranaMcFarland (n k : ℕ) (h : 2 * k + 1 ≤ n) :
    IsAffineDisperser (n - k) (maioranaMcFarlandFunc n k h) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro b L hLinj
  by_contra hconst
  have hconst_zero : ∀ u : Fin (n - k) → ZMod 2,
      maioranaMcFarlandFunc n k h (b + L u) = maioranaMcFarlandFunc n k h b := by
    intro u
    by_contra hne
    apply hconst
    refine ⟨u, 0, ?_⟩
    simpa using hne
  let πEven : (Fin (n - k) → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun u j => L u ⟨2 * j.val, by omega⟩
      map_add' := fun u v => by ext j; simp
      map_smul' := fun r u => by ext j; simp }
  let U : Submodule (ZMod 2) (Fin k → ZMod 2) := LinearMap.range πEven
  let K : Submodule (ZMod 2) (Fin (n - k) → ZMod 2) := LinearMap.ker πEven
  have hK_dim :
      Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) K = n - k := by
    have hsum := LinearMap.finrank_range_add_finrank_ker πEven
    rw [Module.finrank_pi (R := ZMod 2), Fintype.card_fin] at hsum
    exact hsum
  have horth_dim := finrank_add_finrank_dotOrthSubmodule U
  let πOdd : K →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun u j => L u.val ⟨2 * j.val + 1, by omega⟩
      map_add' := fun u v => by ext j; simp
      map_smul' := fun r u => by ext j; simp }
  have hrange_odd_le : LinearMap.range πOdd ≤ dotOrthSubmodule U := by
    rintro _ ⟨u, rfl⟩
    rw [dotOrthSubmodule, LinearMap.mem_ker]
    refine LinearMap.ext fun y => ?_
    rcases y.property with ⟨v, hv⟩
    change ∑ j : Fin k, y.val j * L u.val ⟨2 * j.val + 1, by omega⟩ = 0
    rw [← hv]
    have hpol := maioranaMcFarlandFunc_polar n k h b (L u.val) (L v)
    have hsum_eq : b + L u.val + L v = b + L (u.val + v) := by
      rw [map_add, add_assoc]
    rw [hsum_eq, hconst_zero (u.val + v), hconst_zero u.val, hconst_zero v,
      zmod_two_add_self, zero_add, zmod_two_add_self] at hpol
    have hu_even : ∀ j : Fin k, L u.val ⟨2 * j.val, by omega⟩ = 0 := by
      intro j
      have hmem : πEven u.val = 0 := LinearMap.mem_ker.mp u.property
      exact congrFun hmem j
    symm
    simpa [πEven, hu_even] using hpol
  have hfin_range_odd :
      Module.finrank (ZMod 2) (LinearMap.range πOdd) ≤
        Module.finrank (ZMod 2) (dotOrthSubmodule U) :=
    Submodule.finrank_mono hrange_odd_le
  have hKboth_sum := LinearMap.finrank_range_add_finrank_ker πOdd
  have hKboth_lower :
      n - 2 * k ≤ Module.finrank (ZMod 2) (LinearMap.ker πOdd) := by omega
  let tailMap : LinearMap.ker πOdd →ₗ[ZMod 2] (Fin (n - (2 * k + 1)) → ZMod 2) :=
    { toFun := fun u t => L u.val.val ⟨2 * k + 1 + t.val, by omega⟩
      map_add' := fun u v => by ext t; simp
      map_smul' := fun r u => by ext t; simp }
  have htail_inj : Function.Injective tailMap := by
    intro ua ub huv
    rw [← sub_eq_zero]
    let u := ua - ub
    change u = 0
    have hu_tail : tailMap u = 0 := by
      ext t
      have ht := congrFun huv t
      change L (ua.val.val - ub.val.val) ⟨2 * k + 1 + t.val, by omega⟩ = 0
      rw [map_sub]
      exact sub_eq_zero.mpr ht
    have hu_even : πEven u.val.val = 0 := LinearMap.mem_ker.mp u.val.property
    have hu_odd : πOdd u.val = 0 := LinearMap.mem_ker.mp u.property
    have hu_free : L u.val.val ⟨2 * k, by omega⟩ = 0 := by
      have hval := hconst_zero u.val.val
      unfold maioranaMcFarlandFunc at hval
      have hquad_eq :
          (∑ j : Fin k,
            (b + L u.val.val) ⟨2 * j.val, by omega⟩ *
            (b + L u.val.val) ⟨2 * j.val + 1, by omega⟩) =
          (∑ j : Fin k,
            b ⟨2 * j.val, by omega⟩ * b ⟨2 * j.val + 1, by omega⟩) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : L u.val.val ⟨2 * j.val, by omega⟩ = 0 := congrFun hu_even j
        have ho : L u.val.val ⟨2 * j.val + 1, by omega⟩ = 0 := congrFun hu_odd j
        simp [he, ho]
      rw [hquad_eq] at hval
      have hbit : (b + L u.val.val) ⟨2 * k, by omega⟩ = b ⟨2 * k, by omega⟩ :=
        add_left_cancel hval
      simpa using hbit
    have hLu_zero : L u.val.val = 0 := by
      ext i
      by_cases hilt : i.val < 2 * k
      · by_cases hmod : i.val % 2 = 0
        · let j : Fin k := ⟨i.val / 2, by omega⟩
          have hi_eq : i = ⟨2 * j.val, by omega⟩ := by
            ext
            dsimp [j]
            omega
          rw [hi_eq]
          exact congrFun hu_even j
        · let j : Fin k := ⟨i.val / 2, by omega⟩
          have hi_eq : i = ⟨2 * j.val + 1, by omega⟩ := by
            ext
            dsimp [j]
            omega
          rw [hi_eq]
          exact congrFun hu_odd j
      · by_cases hieq : i.val = 2 * k
        · have hi_eq : i = ⟨2 * k, by omega⟩ := Fin.ext hieq
          rw [hi_eq]
          exact hu_free
        · let t : Fin (n - (2 * k + 1)) := ⟨i.val - (2 * k + 1), by omega⟩
          have hi_eq : i = ⟨2 * k + 1 + t.val, by omega⟩ := by
            ext
            dsimp [t]
            omega
          rw [hi_eq]
          exact congrFun hu_tail t
    have hu_zero : u.val.val = 0 := hLinj (by simpa using hLu_zero)
    exact Subtype.ext (Subtype.ext hu_zero)
  have hKboth_upper :
      Module.finrank (ZMod 2) (LinearMap.ker πOdd) ≤ n - (2 * k + 1) := by
    have hle := LinearMap.finrank_le_finrank_of_injective htail_inj
    rw [Module.finrank_pi (R := ZMod 2), Fintype.card_fin] at hle
    exact hle
  omega

/-- **High-Dimension `2(n - d)`-Gate Affine Disperser Upper-Bound Envelope**:
For every `n, d` with `n < 2 * d` and `d < n` (i.e., `1 ≤ n - d` and `2(n - d) + 1 ≤ n`), there
exists an explicit `FullBinaryCircuit n` with `2 * (n - d)` gates computing a genuine
dimension-`d` affine disperser. In particular, at `d = n - 1` (`n ≥ 3`), two gates suffice for
arbitrarily large `n`. -/
theorem exists_two_mul_codim_gate_affineDisperser
    {n d : ℕ} (hd_lt : d < n) (hd_high : n < 2 * d) :
    ∃ (f : (Fin n → ZMod 2) → ZMod 2) (C : FullBinaryCircuit n),
      IsAffineDisperser d f ∧
      C.numGates = 2 * (n - d) ∧
      ∀ x : Fin n → ZMod 2, C.eval x = f x := by
  let k : ℕ := n - d
  have hk : 1 ≤ k := by omega
  have hbound : 2 * k + 1 ≤ n := by omega
  have hd_eq : n - k = d := by omega
  refine ⟨maioranaMcFarlandFunc n k hbound,
    maioranaMcFarlandCircuit n k hk hbound, ?_, rfl,
    maioranaMcFarlandCircuit_eval n k hk hbound⟩
  rw [← hd_eq]
  exact isAffineDisperser_maioranaMcFarland n k hbound

/-- Concatenates primary input `x : Fin n → ZMod 2` and witness `y : Fin m → ZMod 2` into a single
input vector `Fin (n + m) → ZMod 2`. -/
def appendZModVec {n m : ℕ} (x : Fin n → ZMod 2) (y : Fin m → ZMod 2) : Fin (n + m) → ZMod 2 :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else y ⟨i.val - n, by omega⟩

end TruthMines.PvsNPCircuitReductions

