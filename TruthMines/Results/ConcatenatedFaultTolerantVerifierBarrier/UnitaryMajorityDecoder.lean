module

public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ShorCSSCode

/-!
# Zero-Ancilla Pure `2`-Qubit Unitary `MAJ_3^{⊗ s}` Tree Decoder and Disjoint-Gate Padding

Constructs the zero-ancilla `3`-wire reversible ternary majority gadget
`MAJ_3(u₀, u₁, u₂) = u₀ ⊕ ((u₀ ⊕ u₁) ∧ (u₀ ⊕ u₂))` from `7` elementary `2`-qubit unitary gates
(`2` `CNOT`s plus Barenco's `5`-gate controlled-`√X` / `CNOT` Toffoli decomposition), together with
the universal disjoint-gate padding combinator `padDisjointGates` and the `s`-level `7s`-layer
concatenated `MAJ_3^{⊗ s}` tree circuit, proving:
1. `maj3Tree_const`: exact fixed-point decoding `maj3Tree s (fun _ => u) = u` for `u ∈ {0, 1}`;
2. `maj3Tree_eq_zero_of_lt_two_pow`: deterministic fault threshold `< 2^s` (any `3^s`-bit leaf word
   of Hamming weight `≤ 2^s - 1` evaluates `maj3Tree s` to `0`);
3. `isWirePartitionLayer_padDisjointGates` and `abnLayerUnitary_padDisjointGates`: every list of
   pairwise-disjoint `2`-qubit unitary gates on an even number of wires extends via `gateId2` pairs
   to a full `IsWirePartitionLayer` without altering `abnLayerUnitary`; and
4. `abnCircuitRangeApply_maj3Tree`: running `7s` layers of `MAJ_3^{⊗ s}` on any computational basis
   ket `abnBasisKet x` maps it to a pure computational basis ket `abnBasisKet y` whose root wire
   equals `maj3Tree s (fun a => x (leaf a))` and leaves all wires outside `{leaf a}` unchanged.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. Boolean `MAJ_3` and `s`-Level Ternary Majority Tree `maj3Tree` -/

/-- Boolean ternary majority `MAJ_3(b₀, b₁, b₂) = b₀ + (b₀ + b₁)(b₀ + b₂)` in `Fin 2`. -/
def maj3 (b₀ b₁ b₂ : Fin 2) : Fin 2 :=
  b₀ + (b₀ + b₁) * (b₀ + b₂)

@[simp] theorem maj3_const (u : Fin 2) : maj3 u u u = u := by
  fin_cases u <;> decide

theorem two_le_bitWt_of_maj3_eq_one {b₀ b₁ b₂ : Fin 2} (h : maj3 b₀ b₁ b₂ = 1) :
    2 ≤ bitWt b₀ + bitWt b₁ + bitWt b₂ := by
  fin_cases b₀ <;> fin_cases b₁ <;> fin_cases b₂ <;> revert h <;> decide

/-- `s`-level concatenated ternary majority `MAJ_3^{⊗ s}` on `3^s` leaves. -/
def maj3Tree : ∀ (s : ℕ), (Fin (3 ^ s) → Fin 2) → Fin 2
  | 0, f => f ⟨0, Nat.one_pos⟩
  | s + 1, f =>
      maj3Tree s fun q : Fin (3 ^ s) =>
        have h0 : 3 * q.1 < 3 ^ (s + 1) := by rw [Nat.pow_succ]; omega
        have h1 : 3 * q.1 + 1 < 3 ^ (s + 1) := by rw [Nat.pow_succ]; omega
        have h2 : 3 * q.1 + 2 < 3 ^ (s + 1) := by rw [Nat.pow_succ]; omega
        maj3 (f ⟨3 * q.1, h0⟩) (f ⟨3 * q.1 + 1, h1⟩) (f ⟨3 * q.1 + 2, h2⟩)

@[simp] theorem maj3Tree_const (s : ℕ) (u : Fin 2) :
    maj3Tree s (fun _ => u) = u := by
  induction s with
  | zero => rfl
  | succ s ih =>
      unfold maj3Tree
      simp_rw [maj3_const]
      exact ih

theorem hammingWeight_eq_sum_bitWt {m : ℕ} (f : Qubits (Fin m)) :
    hammingWeight f = ∑ i : Fin m, bitWt (f i) := by
  unfold hammingWeight
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases fin2_eq_zero_or_one (f i) with h0 | h1
  · rw [h0]; simp [bitWt]
  · rw [h1]; simp [bitWt]

/-- Equivalence `Fin (3 ^ s) × Fin 3 ≃ Fin (3 ^ (s + 1))` mapping `(q, r) ↦ 3 * q + r`. -/
def finThreeSuccEquiv (s : ℕ) : (Fin (3 ^ s) × Fin 3) ≃ Fin (3 ^ (s + 1)) where
  toFun p := ⟨3 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; rw [Nat.pow_succ]; omega⟩
  invFun i :=
    (⟨i.1 / 3, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact i.2)⟩,
     ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    rcases p with ⟨⟨q, hq⟩, ⟨r, hr⟩⟩
    ext <;> dsimp <;> omega
  right_inv i := by
    ext; dsimp; omega

/-- Flipping `maj3Tree s` from `0` to `1` requires at least `2^s` leaf `1`s. -/
theorem two_pow_le_hammingWeight_of_maj3Tree_eq_one :
    ∀ (s : ℕ) (f : Qubits (Fin (3 ^ s))), maj3Tree s f = 1 → 2 ^ s ≤ hammingWeight f
  | 0, f, h => by
      rw [hammingWeight_eq_sum_bitWt]
      change 1 ≤ ∑ i : Fin 1, bitWt (f i)
      rw [Fin.sum_univ_one]
      have h0 : f ⟨0, Nat.one_pos⟩ = 1 := h
      have h0' : f 0 = 1 := h0
      simp [h0', bitWt]
  | s + 1, f, h => by
      let g : Qubits (Fin (3 ^ s)) := fun q =>
        maj3 (f ⟨3 * q.1, by rw [Nat.pow_succ]; omega⟩)
             (f ⟨3 * q.1 + 1, by rw [Nat.pow_succ]; omega⟩)
             (f ⟨3 * q.1 + 2, by rw [Nat.pow_succ]; omega⟩)
      have ih : 2 ^ s ≤ hammingWeight g :=
        two_pow_le_hammingWeight_of_maj3Tree_eq_one s g h
      have hwt_f : hammingWeight f =
          ∑ q : Fin (3 ^ s),
            (bitWt (f ⟨3 * q.1, by rw [Nat.pow_succ]; omega⟩) +
             bitWt (f ⟨3 * q.1 + 1, by rw [Nat.pow_succ]; omega⟩) +
             bitWt (f ⟨3 * q.1 + 2, by rw [Nat.pow_succ]; omega⟩)) := by
        rw [hammingWeight_eq_sum_bitWt, ← Equiv.sum_comp (finThreeSuccEquiv s),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Fin.sum_univ_three]
        dsimp [finThreeSuccEquiv]
      have hterm : ∀ q : Fin (3 ^ s),
          2 * bitWt (g q) ≤
            bitWt (f ⟨3 * q.1, by rw [Nat.pow_succ]; omega⟩) +
            bitWt (f ⟨3 * q.1 + 1, by rw [Nat.pow_succ]; omega⟩) +
            bitWt (f ⟨3 * q.1 + 2, by rw [Nat.pow_succ]; omega⟩) := by
        intro q
        rcases fin2_eq_zero_or_one (g q) with h0 | h1
        · simp [h0, bitWt]
        · have h2 := two_le_bitWt_of_maj3_eq_one h1
          simpa [h1, bitWt] using h2
      calc
        2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 * hammingWeight g := Nat.mul_le_mul_left 2 ih
        _ = ∑ q : Fin (3 ^ s), 2 * bitWt (g q) := by
              rw [hammingWeight_eq_sum_bitWt, Finset.mul_sum]
        _ ≤ hammingWeight f := by
              rw [hwt_f]
              exact Finset.sum_le_sum fun q _ => hterm q

theorem maj3Tree_eq_zero_of_lt_two_pow {s : ℕ} {f : Qubits (Fin (3 ^ s))}
    (h : hammingWeight f < 2 ^ s) :
    maj3Tree s f = 0 := by
  rcases fin2_eq_zero_or_one (maj3Tree s f) with h0 | h1
  · exact h0
  · exfalso
    exact Nat.not_le_of_lt h (two_pow_le_hammingWeight_of_maj3Tree_eq_one s f h1)

/-! ## 2. Controlled Single-Qubit Unitaries and Barenco `√X` Toffoli Algebra -/

/-- Single-qubit Pauli `X` matrix. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ :=
  SinglePauli.X.mat

/-- Single-qubit `√X = ((1 + i)/2) I + ((1 - i)/2) X` unitary matrix. -/
def sqrtXMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => if a = b then (1 + Complex.I) / 2 else (1 - Complex.I) / 2

/-- Single-qubit `(√X)^† = ((1 - i)/2) I + ((1 + i)/2) X` unitary matrix. -/
def sqrtXDagMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => if a = b then (1 - Complex.I) / 2 else (1 + Complex.I) / 2

/-- Controlled-`W` two-qubit gate matrix (control on first qubit `p.1`, target on second `p.2`). -/
def gateCtrl1 (W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      if p.1 = 0 then (if p.2 = q.2 then 1 else 0) else W p.2 q.2
    else 0

theorem gateCtrl1_pauliX_eq_gateCNOT : gateCtrl1 pauliXMat = gateCNOT := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [gateCtrl1, gateCNOT, pauliXMat, SinglePauli.mat]

theorem gateCtrl1_mem_unitaryGroup {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    gateCtrl1 W ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hW ⊢
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  have h11 : (W * star W) a₂ b₂ = (1 : Matrix (Fin 2) (Fin 2) ℂ) a₂ b₂ := by rw [hW]
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h11
  fin_cases a₁ <;> fin_cases b₁
  · fin_cases a₂ <;> fin_cases b₂ <;> simp [gateCtrl1, Matrix.star_apply]
  · simp [gateCtrl1, Matrix.star_apply]
  · simp [gateCtrl1, Matrix.star_apply]
  · simpa [gateCtrl1, Matrix.star_apply, Matrix.one_apply] using h11

theorem pauliXMat_mem_unitaryGroup : pauliXMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [pauliXMat, SinglePauli.mat, Matrix.star_apply]

theorem star_sqrtXMat : star sqrtXMat = sqrtXDagMat := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sqrtXMat, sqrtXDagMat, Matrix.star_apply] <;> ring

theorem sqrtXMat_mul_dag : sqrtXMat * sqrtXDagMat = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [sqrtXMat, sqrtXDagMat] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem sqrtXDagMat_mul_sqrtXMat : sqrtXDagMat * sqrtXMat = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [sqrtXMat, sqrtXDagMat] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem sqrtXMat_sq : sqrtXMat * sqrtXMat = pauliXMat := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;>
    simp [sqrtXMat, pauliXMat, SinglePauli.mat] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem sqrtXMat_mem_unitaryGroup : sqrtXMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_sqrtXMat]
  exact sqrtXMat_mul_dag

theorem sqrtXDagMat_mem_unitaryGroup : sqrtXDagMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hst : star sqrtXDagMat = sqrtXMat := by rw [← star_sqrtXMat, star_star]
  rw [hst]
  exact sqrtXDagMat_mul_sqrtXMat

/-- Conditional `1`-qubit operator `if b = 0 then 1 else W`. -/
def condMat (W : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b = 0 then 1 else W

/-- Exact Barenco `5`-step target operator identity:
`(√X)^{b₁} · ((√X)^†)^{b₁ + b₂} · (√X)^{b₂} = X^{b₁ * b₂}` for all `b₁, b₂ : Fin 2`. -/
theorem barenco_target_mul (b₁ b₂ : Fin 2) :
    condMat sqrtXMat b₁ * (condMat sqrtXDagMat (b₁ + b₂) * condMat sqrtXMat b₂) =
      condMat pauliXMat (b₁ * b₂) := by
  fin_cases b₁ <;> fin_cases b₂
  · simp [condMat]
  · simp [condMat, sqrtXDagMat_mul_sqrtXMat]
  · simp [condMat, sqrtXMat_mul_dag]
  · have h11 : (1 : Fin 2) + 1 = 0 := rfl
    have hm11 : (1 : Fin 2) * 1 = 1 := rfl
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [condMat, h11, hm11, h10, sqrtXMat_sq]

/-! ## 3. Universal Disjoint-Gate Padding (`padDisjointGates`) -/

/-- List of all wires covered by a gate list `L`. -/
def coveredWires {m : ℕ} (L : List (ABNTwoQubitGate m)) : List (Fin m) :=
  L.flatMap fun g => [g.j₁, g.j₂]

theorem length_coveredWires {m : ℕ} (L : List (ABNTwoQubitGate m)) :
    (coveredWires L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons g rest ih =>
      simp only [coveredWires, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

theorem mem_coveredWires_iff {m : ℕ} (L : List (ABNTwoQubitGate m)) (w : Fin m) :
    w ∈ coveredWires L ↔ ∃ g ∈ L, w = g.j₁ ∨ w = g.j₂ := by
  simp [coveredWires]

theorem filter_gate_length_of_nodup {m : ℕ} :
    ∀ (L : List (ABNTwoQubitGate m)), (coveredWires L).Nodup → ∀ w : Fin m,
      (L.filter fun g => w = g.j₁ ∨ w = g.j₂).length =
        if w ∈ coveredWires L then 1 else 0
  | [], _, w => by simp [coveredWires]
  | g :: rest, hnd, w => by
      simp only [coveredWires, List.flatMap_cons, List.cons_append, List.nil_append,
        List.nodup_cons] at hnd
      rcases hnd with ⟨hw1, hw2, hnd_rest⟩
      have hw1_not : g.j₁ ∉ coveredWires rest := fun h => hw1 (List.mem_cons_of_mem _ h)
      have ih := filter_gate_length_of_nodup rest hnd_rest w
      rw [List.filter_cons]
      by_cases hgw : w = g.j₁ ∨ w = g.j₂
      · have hnot_rest : w ∉ coveredWires rest := by
          rcases hgw with rfl | rfl
          · exact hw1_not
          · exact hw2
        have hmem : w ∈ coveredWires (g :: rest) := by
          unfold coveredWires
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
          rcases hgw with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        have hdec : decide (w = g.j₁ ∨ w = g.j₂) = true := decide_eq_true hgw
        rw [hdec]
        simp only [↓reduceIte, List.length_cons]
        rw [ih]
        simp [hnot_rest, hmem]
      · have hmem_eq : (w ∈ coveredWires (g :: rest)) ↔ (w ∈ coveredWires rest) := by
          unfold coveredWires
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
          tauto
        have hdec : decide (w = g.j₁ ∨ w = g.j₂) = false := decide_eq_false hgw
        rw [hdec]
        simp only [Bool.false_eq_true, ↓reduceIte, ih, hmem_eq]

/-- Pair consecutive elements of a `Nodup` wire list with `gateId2`. -/
def pairIdleGates {m : ℕ} : ∀ (L : List (Fin m)), L.Nodup → List (ABNTwoQubitGate m)
  | [], _ => []
  | [_], _ => []
  | w₁ :: w₂ :: rest, hnd =>
      have h12 : w₁ ≠ w₂ := by
        rw [List.nodup_cons] at hnd
        exact fun h => hnd.1 (by simp [h])
      have hrest : rest.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
      { j₁ := w₁, j₂ := w₂, hne := h12, U := gateId2 } :: pairIdleGates rest hrest

theorem pairIdleGates_U_eq_one {m : ℕ} :
    ∀ (L : List (Fin m)) (hnd : L.Nodup) (g : ABNTwoQubitGate m),
      g ∈ pairIdleGates L hnd → g.U = 1
  | [], _, _, hg => by simp [pairIdleGates] at hg
  | [_], _, _, hg => by simp [pairIdleGates] at hg
  | w₁ :: w₂ :: rest, hnd, g, hg => by
      simp only [pairIdleGates, List.mem_cons] at hg
      rcases hg with rfl | hmem
      · rfl
      · exact pairIdleGates_U_eq_one rest _ g hmem

theorem coveredWires_pairIdleGates {m : ℕ} :
    ∀ (L : List (Fin m)) (hnd : L.Nodup), Even L.length →
      coveredWires (pairIdleGates L hnd) = L
  | [], _, _ => rfl
  | [_], _, hev => by
      rcases hev with ⟨t, ht⟩
      simp at ht
      omega
  | w₁ :: w₂ :: rest, hnd, hev => by
      have hev_rest : Even rest.length := by
        rcases hev with ⟨t, ht⟩
        refine ⟨t - 1, ?_⟩
        simp only [List.length_cons] at ht
        omega
      simp only [pairIdleGates, coveredWires, List.flatMap_cons, List.cons_append,
        List.nil_append]
      congr 2
      exact coveredWires_pairIdleGates rest _ hev_rest

theorem abnLayerUnitary_pairIdleGates {m : ℕ} :
    ∀ (L : List (Fin m)) (hnd : L.Nodup), abnLayerUnitary (pairIdleGates L hnd) = 1
  | [], _ => rfl
  | [_], _ => rfl
  | w₁ :: w₂ :: rest, hnd => by
      have h12 : w₁ ≠ w₂ := by
        rw [List.nodup_cons] at hnd
        exact fun h => hnd.1 (by simp [h])
      have hrest : rest.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
      unfold pairIdleGates abnLayerUnitary
      rw [List.map_cons, List.prod_cons]
      have hg1 : abnGateUnitary
          ({ j₁ := w₁, j₂ := w₂, hne := h12, U := gateId2 } : ABNTwoQubitGate m) = 1 :=
        abnGateUnitary_eq_one_of_U_eq_one rfl
      rw [hg1, one_mul]
      exact abnLayerUnitary_pairIdleGates rest hrest

theorem list_filter_length_add_not {α : Type*} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length + (L.filter fun x => !p x).length = L.length
  | [] => rfl
  | a :: tl => by
      simp only [List.filter_cons]
      cases hp : p a <;> simp <;> have ih := list_filter_length_add_not p tl <;> omega

/-- Uncovered wires `(List.finRange m).filter (· ∉ coveredWires active)`. -/
def uncoveredWires (m : ℕ) (active : List (ABNTwoQubitGate m)) : List (Fin m) :=
  (List.finRange m).filter fun w => w ∉ coveredWires active

theorem nodup_uncoveredWires (m : ℕ) (active : List (ABNTwoQubitGate m)) :
    (uncoveredWires m active).Nodup :=
  (List.nodup_finRange m).filter _

theorem even_length_uncoveredWires {m : ℕ} (hm : Even m)
    {active : List (ABNTwoQubitGate m)} (hnd : (coveredWires active).Nodup) :
    Even (uncoveredWires m active).length := by
  let p : Fin m → Bool := fun w => decide (w ∉ coveredWires active)
  have hpart :
      ((List.finRange m).filter p).length +
        ((List.finRange m).filter (fun w => !p w)).length =
      (List.finRange m).length :=
    list_filter_length_add_not p (List.finRange m)
  have hcov_len :
      ((List.finRange m).filter (fun w => !p w)).length = (coveredWires active).length := by
    have hperm : ((List.finRange m).filter (fun w => !p w)).Perm (coveredWires active) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) hnd]
      intro w
      simp [p, List.mem_finRange]
    exact hperm.length_eq
  rw [List.length_finRange, hcov_len, length_coveredWires] at hpart
  have hu : uncoveredWires m active = (List.finRange m).filter p := rfl
  rw [hu]
  rcases hm with ⟨t, rfl⟩
  refine ⟨t - active.length, ?_⟩
  omega

/-- Extend any pairwise-disjoint list of `2`-qubit gates on an even number of wires `m` to a full
wire-partitioning layer via `gateId2` pairs. -/
def padDisjointGates (m : ℕ) (active : List (ABNTwoQubitGate m)) :
    List (ABNTwoQubitGate m) :=
  active ++ pairIdleGates (uncoveredWires m active) (nodup_uncoveredWires m active)

theorem abnLayerUnitary_padDisjointGates (m : ℕ) (active : List (ABNTwoQubitGate m)) :
    abnLayerUnitary (padDisjointGates m active) = abnLayerUnitary active := by
  unfold padDisjointGates abnLayerUnitary
  rw [List.map_append, List.prod_append]
  have hid : ((pairIdleGates (uncoveredWires m active)
      (nodup_uncoveredWires m active)).map abnGateUnitary).prod = 1 :=
    abnLayerUnitary_pairIdleGates _ _
  rw [hid, mul_one]

theorem padDisjointGates_nil_U_eq_one (m : ℕ) :
    ∀ g ∈ padDisjointGates m [], g.U = 1 := by
  intro g hg
  simp only [padDisjointGates, List.nil_append] at hg
  exact pairIdleGates_U_eq_one _ _ g hg

theorem isWirePartitionLayer_padDisjointGates {m : ℕ} (hm : Even m)
    {active : List (ABNTwoQubitGate m)}
    (hU : ∀ g ∈ active, g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (hnd : (coveredWires active).Nodup) :
    IsWirePartitionLayer (padDisjointGates m active) := by
  have hev : Even (uncoveredWires m active).length := even_length_uncoveredWires hm hnd
  have hcov_idle :
      coveredWires (pairIdleGates (uncoveredWires m active) (nodup_uncoveredWires m active)) =
        uncoveredWires m active :=
    coveredWires_pairIdleGates _ _ hev
  have hnd_all : (coveredWires (padDisjointGates m active)).Nodup := by
    have hsplit : coveredWires (padDisjointGates m active) =
        coveredWires active ++
          coveredWires (pairIdleGates (uncoveredWires m active) (nodup_uncoveredWires m active)) := by
      unfold padDisjointGates coveredWires
      exact List.flatMap_append
    rw [hsplit, hcov_idle, List.nodup_append]
    refine ⟨hnd, nodup_uncoveredWires m active, ?_⟩
    intro w1 hw1 w2 hw2 heq
    subst heq
    unfold uncoveredWires at hw2
    rw [List.mem_filter] at hw2
    exact of_decide_eq_true hw2.2 hw1
  constructor
  · intro g hg
    simp only [padDisjointGates, List.mem_append] at hg
    rcases hg with ha | hi
    · exact hU g ha
    · have h1 : g.U = 1 := pairIdleGates_U_eq_one _ _ g hi
      rw [h1]
      exact gateId2_mem_unitaryGroup
  · intro w
    rw [filter_gate_length_of_nodup (padDisjointGates m active) hnd_all w]
    have hmem : w ∈ coveredWires (padDisjointGates m active) := by
      have hsplit : coveredWires (padDisjointGates m active) =
          coveredWires active ++
            coveredWires (pairIdleGates (uncoveredWires m active)
              (nodup_uncoveredWires m active)) := by
        unfold padDisjointGates coveredWires
        exact List.flatMap_append
      rw [hsplit, hcov_idle, List.mem_append]
      by_cases hw : w ∈ coveredWires active
      · exact Or.inl hw
      · right
        simp [uncoveredWires, List.mem_finRange, hw]
    simp [hmem]

/-! ## 4. Product-Ket Calculus and `7`-Step `3`-Wire `MAJ_3` Layer Action -/

/-- Single-qubit computational basis ket `|b⟩ : Fin 2 → ℂ`. -/
def qubitKet (b : Fin 2) : Fin 2 → ℂ :=
  fun a => if a = b then 1 else 0

/-- `m`-qubit tensor-product state `(⨂_{w : Fin m} |v_w⟩)(x) = ∏_{w : Fin m} v_w(x_w)`. -/
def prodQubitVec {m : ℕ} (v : Fin m → (Fin 2 → ℂ)) : ABNOut m → ℂ :=
  fun x => ∏ w : Fin m, v w (x w)

theorem prodQubitVec_qubitKet {m : ℕ} (y : ABNOut m) :
    prodQubitVec (fun w => qubitKet (y w)) = abnBasisKet y := by
  funext x
  unfold prodQubitVec qubitKet abnBasisKet
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ w₀ : Fin m, x w₀ ≠ y w₀ := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨w₀, hw₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ w₀) (by simp [hw₀])

@[simp] theorem condMat_pauliXMat_mulVec_qubitKet (c b : Fin 2) :
    condMat pauliXMat c *ᵥ qubitKet b = qubitKet (c + b) := by
  funext a
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases c <;> fin_cases b <;> fin_cases a <;>
    simp [condMat, pauliXMat, SinglePauli.mat, qubitKet, Matrix.one_apply]

/-- Exact action of a controlled-`W` two-qubit gate on a product state `prodQubitVec v` whose
control wire `j₁` is in computational basis state `qubitKet b₁`. -/
theorem abnGateUnitary_gateCtrl1_mulVec_prodQubitVec {m : ℕ}
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) (W : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin m → (Fin 2 → ℂ)) (b₁ : Fin 2) (hb₁ : v j₁ = qubitKet b₁) :
    abnGateUnitary ({ j₁ := j₁, j₂ := j₂, hne := hne, U := gateCtrl1 W }) *ᵥ prodQubitVec v =
      prodQubitVec (Function.update v j₂ (condMat W b₁ *ᵥ v j₂)) := by
  funext x
  rw [Matrix.mulVec, dotProduct]
  let pairSet : Finset (ABNOut m) :=
    Finset.univ.image (fun ab : Fin 2 × Fin 2 => setOnPair j₁ j₂ x ab)
  have hsub :
      (∑ y : ABNOut m,
        abnGateUnitary ({ j₁ := j₁, j₂ := j₂, hne := hne, U := gateCtrl1 W }) x y *
          prodQubitVec v y) =
      ∑ y ∈ pairSet,
        abnGateUnitary ({ j₁ := j₁, j₂ := j₂, hne := hne, U := gateCtrl1 W }) x y *
          prodQubitVec v y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ pairSet) fun y _ hy => ?_
    have hnot : ¬ (∀ w : Fin m, w ≠ j₁ → w ≠ j₂ → x w = y w) := by
      intro hall
      apply hy
      simp only [pairSet, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨(y j₁, y j₂), ?_⟩
      funext w
      unfold setOnPair
      by_cases h1 : w = j₁
      · subst h1; simp
      · by_cases h2 : w = j₂
        · subst h2; simp [h1]
        · simp [h1, h2, hall w h1 h2]
    unfold abnGateUnitary
    simp [hnot]
  have hinj : Function.Injective (fun ab : Fin 2 × Fin 2 => setOnPair j₁ j₂ x ab) := by
    intro ⟨a₁, a₂⟩ ⟨c₁, c₂⟩ heq
    have h1 : setOnPair j₁ j₂ x (a₁, a₂) j₁ = setOnPair j₁ j₂ x (c₁, c₂) j₁ :=
      congrFun heq j₁
    have h2 : setOnPair j₁ j₂ x (a₁, a₂) j₂ = setOnPair j₁ j₂ x (c₁, c₂) j₂ :=
      congrFun heq j₂
    simp only [setOnPair, ↓reduceIte, hne.symm] at h1 h2
    exact Prod.ext h1 h2
  rw [hsub, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  let restSet : Finset (Fin m) := (Finset.univ.erase j₁).erase j₂
  have hprod_split : ∀ u : Fin m → (Fin 2 → ℂ), ∀ z : ABNOut m,
      (∏ w : Fin m, u w (z w)) =
        u j₁ (z j₁) * (u j₂ (z j₂) * ∏ w ∈ restSet, u w (z w)) := by
    intro u z
    have h1 := (Finset.mul_prod_erase Finset.univ (fun w => u w (z w))
      (Finset.mem_univ j₁)).symm
    have hj2_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ j₂⟩
    have h2 := (Finset.mul_prod_erase (Finset.univ.erase j₁) (fun w => u w (z w)) hj2_mem).symm
    rw [h1, h2]
  have hterm : ∀ ab : Fin 2 × Fin 2,
      abnGateUnitary ({ j₁ := j₁, j₂ := j₂, hne := hne, U := gateCtrl1 W }) x
          (setOnPair j₁ j₂ x ab) *
        prodQubitVec v (setOnPair j₁ j₂ x ab) =
      (gateCtrl1 W (x j₁, x j₂) ab * (qubitKet b₁ ab.1 * v j₂ ab.2)) *
        (∏ w ∈ restSet, v w (x w)) := by
    intro ⟨c₁, c₂⟩
    have hout : ∀ w : Fin m, w ≠ j₁ → w ≠ j₂ → x w = setOnPair j₁ j₂ x (c₁, c₂) w := by
      intro w h1 h2; simp [setOnPair, h1, h2]
    have hj1 : setOnPair j₁ j₂ x (c₁, c₂) j₁ = c₁ := by simp [setOnPair]
    have hj2 : setOnPair j₁ j₂ x (c₁, c₂) j₂ = c₂ := by simp [setOnPair, hne.symm]
    have hrest : (∏ w ∈ restSet, v w (setOnPair j₁ j₂ x (c₁, c₂) w)) =
        ∏ w ∈ restSet, v w (x w) := by
      refine Finset.prod_congr rfl fun w hw => ?_
      have hw2 : w ≠ j₂ := (Finset.mem_erase.1 hw).1
      have hw1 : w ≠ j₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).1
      rw [← hout w hw1 hw2]
    have hgate_entry :
        abnGateUnitary ({ j₁ := j₁, j₂ := j₂, hne := hne, U := gateCtrl1 W }) x
          (setOnPair j₁ j₂ x (c₁, c₂)) = gateCtrl1 W (x j₁, x j₂) (c₁, c₂) := by
      unfold abnGateUnitary
      rw [Matrix.of_apply]
      split_ifs with h
      · rw [hj1, hj2]
      · exact (h hout).elim
    rw [hgate_entry]
    unfold prodQubitVec
    rw [hprod_split v (setOnPair j₁ j₂ x (c₁, c₂)), hj1, hj2, hb₁, hrest]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  unfold prodQubitVec
  rw [hprod_split (Function.update v j₂ (condMat W b₁ *ᵥ v j₂)) x]
  have hupd_j1 : Function.update v j₂ (condMat W b₁ *ᵥ v j₂) j₁ (x j₁) = qubitKet b₁ (x j₁) := by
    rw [Function.update_of_ne hne, hb₁]
  have hupd_j2 : Function.update v j₂ (condMat W b₁ *ᵥ v j₂) j₂ (x j₂) =
      (condMat W b₁ *ᵥ v j₂) (x j₂) := by
    rw [Function.update_self]
  have hupd_rest :
      (∏ w ∈ restSet, Function.update v j₂ (condMat W b₁ *ᵥ v j₂) w (x w)) =
        ∏ w ∈ restSet, v w (x w) := by
    refine Finset.prod_congr rfl fun w hw => ?_
    have hw2 : w ≠ j₂ := (Finset.mem_erase.1 hw).1
    rw [Function.update_of_ne hw2]
  rw [hupd_j1, hupd_j2, hupd_rest, ← mul_assoc]
  congr 1
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one b₁ with rfl | rfl <;>
    rcases fin2_eq_zero_or_one (x j₁) with hxj1 | hxj1 <;>
    rcases fin2_eq_zero_or_one (x j₂) with hxj2 | hxj2 <;>
    simp [gateCtrl1, condMat, qubitKet, hxj1, hxj2, Matrix.one_apply]

/-- Well-formedness of a list of disjoint `3`-wire triples `(w₀, w₁, w₂)`. -/
def DisjointWireTriples {m : ℕ} (T : List (Fin m × Fin m × Fin m)) : Prop :=
  (T.flatMap fun t => [t.1, t.2.1, t.2.2]).Nodup

theorem triple_distinct_of_mem {m : ℕ} {T : List (Fin m × Fin m × Fin m)}
    (hT : DisjointWireTriples T) {t : Fin m × Fin m × Fin m} (ht : t ∈ T) :
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  induction T with
  | nil => simp at ht
  | cons hd tl ih =>
      unfold DisjointWireTriples at hT
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hT
      rcases hT with ⟨h0, h1, h2, htl⟩
      rcases List.mem_cons.1 ht with rfl | hmem
      · refine ⟨?_, ?_, ?_⟩
        · exact fun h => h0 (by simp [h])
        · exact fun h => h0 (by simp [h])
        · exact fun h => h1 (by simp [h])
      · exact ih htl hmem

theorem disjointWireTriples_disjoint_of_ne {m : ℕ} :
    ∀ {T : List (Fin m × Fin m × Fin m)}, DisjointWireTriples T →
      ∀ {t u : Fin m × Fin m × Fin m}, t ∈ T → u ∈ T → t ≠ u →
        t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.1 ≠ u.2.2 ∧
        t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 ∧ t.2.1 ≠ u.2.2 ∧
        t.2.2 ≠ u.1 ∧ t.2.2 ≠ u.2.1 ∧ t.2.2 ≠ u.2.2
  | [], _, _, _, ht, _, _ => by simp at ht
  | hd :: tl, hT, t, u, ht, hu, hne => by
      have hT_tl : DisjointWireTriples tl := by
        unfold DisjointWireTriples at hT ⊢
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hT
        exact hT.2.2.2
      have hnot : ∀ {q : Fin m × Fin m × Fin m}, q ∈ tl →
          hd.1 ≠ q.1 ∧ hd.1 ≠ q.2.1 ∧ hd.1 ≠ q.2.2 ∧
          hd.2.1 ≠ q.1 ∧ hd.2.1 ≠ q.2.1 ∧ hd.2.1 ≠ q.2.2 ∧
          hd.2.2 ≠ q.1 ∧ hd.2.2 ≠ q.2.1 ∧ hd.2.2 ≠ q.2.2 := by
        intro q hq
        unfold DisjointWireTriples at hT
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hT
        have hm0 : q.1 ∈ tl.flatMap (fun r => [r.1, r.2.1, r.2.2]) :=
          List.mem_flatMap.2 ⟨q, hq, by simp⟩
        have hm1 : q.2.1 ∈ tl.flatMap (fun r => [r.1, r.2.1, r.2.2]) :=
          List.mem_flatMap.2 ⟨q, hq, by simp⟩
        have hm2 : q.2.2 ∈ tl.flatMap (fun r => [r.1, r.2.1, r.2.2]) :=
          List.mem_flatMap.2 ⟨q, hq, by simp⟩
        exact ⟨fun h => hT.1 (by simp [h, hm0]),
               fun h => hT.1 (by simp [h, hm1]),
               fun h => hT.1 (by simp [h, hm2]),
               fun h => hT.2.1 (by simp [h, hm0]),
               fun h => hT.2.1 (by simp [h, hm1]),
               fun h => hT.2.1 (by simp [h, hm2]),
               fun h => hT.2.2.1 (by simpa [h] using hm0),
               fun h => hT.2.2.1 (by simpa [h] using hm1),
               fun h => hT.2.2.1 (by simpa [h] using hm2)⟩
      rcases List.mem_cons.1 ht with rfl | ht_tl <;>
        rcases List.mem_cons.1 hu with rfl | hu_tl
      · exact (hne rfl).elim
      · exact hnot hu_tl
      · rcases hnot ht_tl with ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3⟩
        exact ⟨a1.symm, b1.symm, c1.symm, a2.symm, b2.symm, c2.symm, a3.symm, b3.symm, c3.symm⟩
      · exact disjointWireTriples_disjoint_of_ne hT_tl ht_tl hu_tl hne

/-- Construct a list of controlled-`W` gates from a list of distinct `(ctrl, targ)` pairs. -/
def mkCtrlGateList {m : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (pairs : List (Fin m × Fin m)),
      (∀ p ∈ pairs, p.1 ≠ p.2) → List (ABNTwoQubitGate m)
  | [], _ => []
  | p :: rest, hp =>
      { j₁ := p.1
        j₂ := p.2
        hne := hp p List.mem_cons_self
        U := gateCtrl1 W } ::
        mkCtrlGateList W rest (fun q hq => hp q (List.mem_cons_of_mem _ hq))

theorem coveredWires_mkCtrlGateList {m : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (pairs : List (Fin m × Fin m)) (hp : ∀ p ∈ pairs, p.1 ≠ p.2),
      coveredWires (mkCtrlGateList W pairs hp) = pairs.flatMap fun p => [p.1, p.2]
  | [], _ => rfl
  | p :: rest, hp => by
      simp only [mkCtrlGateList, coveredWires, List.flatMap_cons, List.cons_append,
        List.nil_append]
      congr 2
      exact coveredWires_mkCtrlGateList W rest _

theorem mkCtrlGateList_unitary {m : ℕ} {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (pairs : List (Fin m × Fin m)) (hp : ∀ p ∈ pairs, p.1 ≠ p.2) :
    ∀ g ∈ mkCtrlGateList W pairs hp, g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  induction pairs with
  | nil => intro g hg; simp [mkCtrlGateList] at hg
  | cons p rest ih =>
      intro g hg
      simp only [mkCtrlGateList, List.mem_cons] at hg
      rcases hg with rfl | hmem
      · exact gateCtrl1_mem_unitaryGroup hW
      · exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) g hmem

/-- Sequential update of `v : Fin m → (Fin 2 → ℂ)` by a disjoint list of controlled-`W` gates
reading control bits from `bCtrl : Fin m → Fin 2`. -/
def applyCtrlUpdates {m : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) (bCtrl : Fin m → Fin 2) :
    List (Fin m × Fin m) → (Fin m → (Fin 2 → ℂ)) → (Fin m → (Fin 2 → ℂ))
  | [], v => v
  | p :: rest, v =>
      let v' := applyCtrlUpdates W bCtrl rest v
      Function.update v' p.2 (condMat W (bCtrl p.1) *ᵥ v' p.2)

theorem applyCtrlUpdates_of_not_targ {m : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ)
    (bCtrl : Fin m → Fin 2) :
    ∀ (pairs : List (Fin m × Fin m)) (v : Fin m → (Fin 2 → ℂ)) (w : Fin m),
      (∀ p ∈ pairs, w ≠ p.2) → applyCtrlUpdates W bCtrl pairs v w = v w
  | [], v, w, _ => rfl
  | p :: rest, v, w, hnot => by
      unfold applyCtrlUpdates
      dsimp only
      rw [Function.update_of_ne (hnot p List.mem_cons_self)]
      exact applyCtrlUpdates_of_not_targ W bCtrl rest v w
        (fun q hq => hnot q (List.mem_cons_of_mem _ hq))

theorem applyCtrlUpdates_targ_of_nodup {m : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ)
    (bCtrl : Fin m → Fin 2) :
    ∀ (pairs : List (Fin m × Fin m)) (v : Fin m → (Fin 2 → ℂ)),
      (pairs.map Prod.snd).Nodup →
      ∀ p ∈ pairs, applyCtrlUpdates W bCtrl pairs v p.2 = condMat W (bCtrl p.1) *ᵥ v p.2
  | [], _, _, _, hp => by simp at hp
  | hd :: tl, v, hnd, p, hp => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases hnd with ⟨hnot_tl, hnd_tl⟩
      rcases List.mem_cons.1 hp with rfl | hmem
      · unfold applyCtrlUpdates
        dsimp only
        rw [Function.update_self]
        rw [applyCtrlUpdates_of_not_targ W bCtrl tl v p.2]
        intro q hq heq
        exact hnot_tl ⟨q, hq, heq.symm⟩
      · unfold applyCtrlUpdates
        dsimp only
        have hne : p.2 ≠ hd.2 := by
          intro heq
          exact hnot_tl ⟨p, hmem, heq⟩
        rw [Function.update_of_ne hne]
        exact applyCtrlUpdates_targ_of_nodup W bCtrl tl v hnd_tl p hmem

theorem abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec {m : ℕ}
    (W : Matrix (Fin 2) (Fin 2) ℂ) (bCtrl : Fin m → Fin 2) :
    ∀ (pairs : List (Fin m × Fin m)) (hp : ∀ p ∈ pairs, p.1 ≠ p.2)
      (_hnd : (pairs.flatMap fun p => [p.1, p.2]).Nodup)
      (v : Fin m → (Fin 2 → ℂ)),
      (∀ p ∈ pairs, v p.1 = qubitKet (bCtrl p.1)) →
      abnLayerUnitary (mkCtrlGateList W pairs hp) *ᵥ prodQubitVec v =
        prodQubitVec (applyCtrlUpdates W bCtrl pairs v)
  | [], _, _, v, _ => by
      unfold mkCtrlGateList abnLayerUnitary applyCtrlUpdates
      simp
  | p :: rest, hp, hnd, v, hv => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      rcases hnd with ⟨hp1_not, hp2_not, hnd_rest⟩
      unfold mkCtrlGateList abnLayerUnitary
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      have ih := abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec W bCtrl rest
        (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hnd_rest v
        (fun q hq => hv q (List.mem_cons_of_mem _ hq))
      change abnGateUnitary _ *ᵥ (abnLayerUnitary (mkCtrlGateList W rest _) *ᵥ prodQubitVec v) = _
      rw [ih]
      have hp1_unchanged :
          applyCtrlUpdates W bCtrl rest v p.1 = qubitKet (bCtrl p.1) := by
        rw [applyCtrlUpdates_of_not_targ W bCtrl rest v p.1]
        · exact hv p List.mem_cons_self
        · intro q hq heq
          apply hp1_not
          apply List.mem_cons_of_mem
          exact List.mem_flatMap.2 ⟨q, hq, by simp [heq]⟩
      rw [abnGateUnitary_gateCtrl1_mulVec_prodQubitVec (hp p List.mem_cons_self) W
        (applyCtrlUpdates W bCtrl rest v) (bCtrl p.1) hp1_unchanged]
      rfl

/-! ## 5. The `7`-Layer Disjoint-Triples `MAJ_3` Circuit and `s`-Level `MAJ_3^{⊗ s}` Tree -/

/-- Pair extraction for each of the `7` Barenco `MAJ_3` steps across triples `(w₀, w₁, w₂)`. -/
def maj3StepPairs {m : ℕ} (step : Fin 7) (T : List (Fin m × Fin m × Fin m)) :
    List (Fin m × Fin m) :=
  match step.1 with
  | 0 => T.map fun t => (t.1, t.2.1)
  | 1 => T.map fun t => (t.1, t.2.2)
  | 2 => T.map fun t => (t.2.2, t.1)
  | 3 => T.map fun t => (t.2.1, t.2.2)
  | 4 => T.map fun t => (t.2.2, t.1)
  | 5 => T.map fun t => (t.2.1, t.2.2)
  | _ => T.map fun t => (t.2.1, t.1)

/-- Single-qubit target gate `W` for each of the `7` Barenco `MAJ_3` steps. -/
def maj3StepTargetMat (step : Fin 7) : Matrix (Fin 2) (Fin 2) ℂ :=
  match step.1 with
  | 0 => pauliXMat
  | 1 => pauliXMat
  | 2 => sqrtXMat
  | 3 => pauliXMat
  | 4 => sqrtXDagMat
  | 5 => pauliXMat
  | _ => sqrtXMat

theorem maj3StepTargetMat_mem_unitaryGroup (step : Fin 7) :
    maj3StepTargetMat step ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  fin_cases step <;> unfold maj3StepTargetMat <;> dsimp
  · exact pauliXMat_mem_unitaryGroup
  · exact pauliXMat_mem_unitaryGroup
  · exact sqrtXMat_mem_unitaryGroup
  · exact pauliXMat_mem_unitaryGroup
  · exact sqrtXDagMat_mem_unitaryGroup
  · exact pauliXMat_mem_unitaryGroup
  · exact sqrtXMat_mem_unitaryGroup

theorem nodup_subpair_of_disjointWireTriples {m : ℕ}
    (sel : (Fin m × Fin m × Fin m) → (Fin m × Fin m))
    (hsel : ∀ t : Fin m × Fin m × Fin m,
      t.1 ≠ t.2.1 → t.1 ≠ t.2.2 → t.2.1 ≠ t.2.2 →
      (sel t).1 ≠ (sel t).2 ∧
      (sel t).1 ∈ ([t.1, t.2.1, t.2.2] : List (Fin m)) ∧
      (sel t).2 ∈ ([t.1, t.2.1, t.2.2] : List (Fin m))) :
    ∀ {T : List (Fin m × Fin m × Fin m)}, DisjointWireTriples T →
      (∀ p ∈ T.map sel, p.1 ≠ p.2) ∧
      ((T.map sel).flatMap fun p => [p.1, p.2]).Nodup ∧
      ((T.map sel).map Prod.snd).Nodup
  | [], _ => by simp
  | t :: tl, hT => by
      have hdist := triple_distinct_of_mem hT List.mem_cons_self
      have hT_tl : DisjointWireTriples tl := by
        unfold DisjointWireTriples at hT ⊢
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hT
        exact hT.2.2.2
      have ih := nodup_subpair_of_disjointWireTriples sel hsel hT_tl
      have ht_sel := hsel t hdist.1 hdist.2.1 hdist.2.2
      have hdisj_tl : ∀ w ∈ ([t.1, t.2.1, t.2.2] : List (Fin m)),
          w ∉ tl.flatMap (fun u => [u.1, u.2.1, u.2.2]) := by
        unfold DisjointWireTriples at hT
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hT
        intro w hw hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact hT.1 (by simp [hmem])
        · exact hT.2.1 (by simp [hmem])
        · exact hT.2.2.1 hmem
      have hmem_sub : ∀ {u : Fin m × Fin m × Fin m}, u ∈ tl →
          (sel u).1 ∈ tl.flatMap (fun q => [q.1, q.2.1, q.2.2]) ∧
          (sel u).2 ∈ tl.flatMap (fun q => [q.1, q.2.1, q.2.2]) := by
        intro u hu
        have hdu := triple_distinct_of_mem hT_tl hu
        have hsu := hsel u hdu.1 hdu.2.1 hdu.2.2
        exact ⟨List.mem_flatMap.2 ⟨u, hu, hsu.2.1⟩, List.mem_flatMap.2 ⟨u, hu, hsu.2.2⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [List.map_cons, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact ht_sel.1
        · exact ih.1 p hmem
      · simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
          List.nodup_cons]
        refine ⟨?_, ?_, ih.2.1⟩
        · intro h
          simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at h
          rcases h with h12 | ⟨p, ⟨u, hu, rfl⟩, hp⟩
          · exact ht_sel.1 h12
          · simp only [List.not_mem_nil, or_false] at hp
            rcases hp with h | h
            · exact hdisj_tl _ ht_sel.2.1 (h.symm ▸ (hmem_sub hu).1)
            · exact hdisj_tl _ ht_sel.2.1 (h.symm ▸ (hmem_sub hu).2)
        · intro h
          simp only [List.mem_flatMap, List.mem_map] at h
          rcases h with ⟨p, ⟨u, hu, rfl⟩, hp⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with h | h
          · exact hdisj_tl _ ht_sel.2.2 (h.symm ▸ (hmem_sub hu).1)
          · exact hdisj_tl _ ht_sel.2.2 (h.symm ▸ (hmem_sub hu).2)
      · rw [List.map_cons, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih.2.2⟩
        intro h
        rw [List.mem_map] at h
        rcases h with ⟨p, hp, heq⟩
        rw [List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        exact hdisj_tl _ ht_sel.2.2 (heq ▸ (hmem_sub hu).2)

theorem maj3StepPairs_props {m : ℕ} (step : Fin 7) {T : List (Fin m × Fin m × Fin m)}
    (hT : DisjointWireTriples T) :
    (∀ p ∈ maj3StepPairs step T, p.1 ≠ p.2) ∧
    ((maj3StepPairs step T).flatMap fun p => [p.1, p.2]).Nodup ∧
    ((maj3StepPairs step T).map Prod.snd).Nodup := by
  fin_cases step <;> unfold maj3StepPairs <;> dsimp <;>
    apply nodup_subpair_of_disjointWireTriples _ _ hT <;>
    intro t h01 h02 h12 <;>
    simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]

/-- Full wire-partitioning `m`-qubit gate layer for step `step : Fin 7` of `MAJ_3` across `T`. -/
def maj3StepLayer (m : ℕ) (step : Fin 7) (T : List (Fin m × Fin m × Fin m))
    (hT : DisjointWireTriples T) : List (ABNTwoQubitGate m) :=
  padDisjointGates m
    (mkCtrlGateList (maj3StepTargetMat step) (maj3StepPairs step T)
      (maj3StepPairs_props step hT).1)

theorem isWirePartitionLayer_maj3StepLayer {m : ℕ} (hm : Even m) (step : Fin 7)
    (T : List (Fin m × Fin m × Fin m)) (hT : DisjointWireTriples T) :
    IsWirePartitionLayer (maj3StepLayer m step T hT) := by
  unfold maj3StepLayer
  apply isWirePartitionLayer_padDisjointGates hm
  · exact mkCtrlGateList_unitary (maj3StepTargetMat_mem_unitaryGroup step) _ _
  · rw [coveredWires_mkCtrlGateList]
    exact (maj3StepPairs_props step hT).2.1

/-- Output computational basis assignment after applying `7`-step `MAJ_3` across disjoint triples
`T` to `x : ABNOut m`:
for each `(w₀, w₁, w₂) ∈ T`, `w₀ ↦ maj3 (x w₀) (x w₁) (x w₂)`, `w₁ ↦ x w₀ + x w₁`,
`w₂ ↦ x w₀ + x w₂`, and all other wires remain `x w`. -/
def applyMaj3Triples {m : ℕ} :
    List (Fin m × Fin m × Fin m) → ABNOut m → ABNOut m
  | [], x => x
  | (w₀, w₁, w₂) :: rest, x =>
      let y := applyMaj3Triples rest x
      Function.update
        (Function.update
          (Function.update y w₁ (x w₀ + x w₁))
          w₂ (x w₀ + x w₂))
        w₀ (maj3 (x w₀) (x w₁) (x w₂))

theorem applyMaj3Triples_outside {m : ℕ} :
    ∀ (T : List (Fin m × Fin m × Fin m)) (x : ABNOut m) (w : Fin m),
      (∀ t ∈ T, w ≠ t.1 ∧ w ≠ t.2.1 ∧ w ≠ t.2.2) →
      applyMaj3Triples T x w = x w
  | [], x, w, _ => rfl
  | (w₀, w₁, w₂) :: rest, x, w, hnot => by
      have hw := hnot (w₀, w₁, w₂) List.mem_cons_self
      unfold applyMaj3Triples
      dsimp only
      simp only [Function.update_of_ne hw.1, Function.update_of_ne hw.2.1,
        Function.update_of_ne hw.2.2]
      exact applyMaj3Triples_outside rest x w
        (fun t ht => hnot t (List.mem_cons_of_mem _ ht))

theorem applyMaj3Triples_mem {m : ℕ} :
    ∀ (T : List (Fin m × Fin m × Fin m)), DisjointWireTriples T →
      ∀ (x : ABNOut m) (t : Fin m × Fin m × Fin m), t ∈ T →
        applyMaj3Triples T x t.1 = maj3 (x t.1) (x t.2.1) (x t.2.2) ∧
        applyMaj3Triples T x t.2.1 = x t.1 + x t.2.1 ∧
        applyMaj3Triples T x t.2.2 = x t.1 + x t.2.2
  | [], _, _, _, ht => by simp at ht
  | (w₀, w₁, w₂) :: rest, hT, x, t, ht => by
      have hdist := triple_distinct_of_mem hT List.mem_cons_self
      dsimp only at hdist
      have hT_rest : DisjointWireTriples rest := by
        unfold DisjointWireTriples at hT ⊢
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hT
        exact hT.2.2.2
      rcases List.mem_cons.1 ht with rfl | hmem
      · unfold applyMaj3Triples
        dsimp only
        simp [hdist.2.2, hdist.1.symm, hdist.2.1.symm]
      · have hdisj :
            t.1 ≠ w₀ ∧ t.1 ≠ w₁ ∧ t.1 ≠ w₂ ∧
            t.2.1 ≠ w₀ ∧ t.2.1 ≠ w₁ ∧ t.2.1 ≠ w₂ ∧
            t.2.2 ≠ w₀ ∧ t.2.2 ≠ w₁ ∧ t.2.2 ≠ w₂ := by
          rcases disjointWireTriples_disjoint_of_ne hT (List.mem_cons_of_mem _ hmem)
            List.mem_cons_self (fun h => by
              have hnot_rest : (w₀, w₁, w₂) ∉ rest := by
                intro hr
                unfold DisjointWireTriples at hT
                simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                  List.nodup_cons] at hT
                exact hT.2.2.1 (List.mem_flatMap.2 ⟨(w₀, w₁, w₂), hr, by simp⟩)
              exact hnot_rest (h ▸ hmem)) with
            ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3⟩
          exact ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3⟩
        have ih := applyMaj3Triples_mem rest hT_rest x t hmem
        unfold applyMaj3Triples
        dsimp only
        rcases hdisj with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
        simp only [Function.update_of_ne h00, Function.update_of_ne h01, Function.update_of_ne h02,
          Function.update_of_ne h10, Function.update_of_ne h11, Function.update_of_ne h12,
          Function.update_of_ne h20, Function.update_of_ne h21, Function.update_of_ne h22]
        exact ih

theorem maj3StepPairs_0 {m : ℕ} (T : List (Fin m × Fin m × Fin m)) :
    maj3StepPairs 0 T = T.map (fun t => (t.1, t.2.1)) := rfl
theorem maj3StepPairs_1 {m : ℕ} (T : List (Fin m × Fin m × Fin m)) :
    maj3StepPairs 1 T = T.map (fun t => (t.1, t.2.2)) := rfl
theorem maj3StepPairs_2 {m : ℕ} (T : List (Fin m × Fin m × Fin m)) :
    maj3StepPairs 2 T = T.map (fun t => (t.2.2, t.1)) := rfl
theorem maj3StepPairs_3 {m : ℕ} (T : List (Fin m × Fin m × Fin m)) :
    maj3StepPairs 3 T = T.map (fun t => (t.2.1, t.2.2)) := rfl
theorem maj3StepPairs_4 {m : ℕ} (T : List (Fin m × Fin m × Fin m)) :
    maj3StepPairs 4 T = T.map (fun t => (t.2.2, t.1)) := rfl
theorem maj3StepPairs_5 {m : ℕ} (T : List (Fin m × Fin m × Fin m)) :
    maj3StepPairs 5 T = T.map (fun t => (t.2.1, t.2.2)) := rfl
theorem maj3StepPairs_6 {m : ℕ} (T : List (Fin m × Fin m × Fin m)) :
    maj3StepPairs 6 T = T.map (fun t => (t.2.1, t.1)) := rfl

/-- Classical control-bit map at Step 4 (`w₂ ↦ (x w₀ + x w₁) + (x w₀ + x w₂)`). -/
def step4CtrlBits {m : ℕ} :
    List (Fin m × Fin m × Fin m) → ABNOut m → ABNOut m
  | [], _ => 0
  | (w₀, w₁, w₂) :: tl, x =>
      Function.update (step4CtrlBits tl x) w₂ ((x w₀ + x w₁) + (x w₀ + x w₂))

theorem step4CtrlBits_mem {m : ℕ} :
    ∀ (T : List (Fin m × Fin m × Fin m)), DisjointWireTriples T →
      ∀ (x : ABNOut m) (t : Fin m × Fin m × Fin m), t ∈ T →
        step4CtrlBits T x t.2.2 = (x t.1 + x t.2.1) + (x t.1 + x t.2.2)
  | [], _, _, _, ht => by simp at ht
  | (w₀, w₁, w₂) :: tl, hT, x, t, ht => by
      have hT_tl : DisjointWireTriples tl := by
        unfold DisjointWireTriples at hT ⊢
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hT
        exact hT.2.2.2
      rcases List.mem_cons.1 ht with rfl | hmem
      · unfold step4CtrlBits
        simp
      · have hne : t.2.2 ≠ w₂ := by
          unfold DisjointWireTriples at hT
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hT
          intro h
          apply hT.2.2.1
          rw [← h]
          exact List.mem_flatMap.2 ⟨t, hmem, by simp⟩
        unfold step4CtrlBits
        rw [Function.update_of_ne hne]
        exact step4CtrlBits_mem tl hT_tl x t hmem

/-- Sequential composition of the `7` Barenco `MAJ_3` layers maps `abnBasisKet x` to
`abnBasisKet (applyMaj3Triples T x)`. -/
theorem seven_step_maj3_mulVec_abnBasisKet {m : ℕ}
    (T : List (Fin m × Fin m × Fin m)) (hT : DisjointWireTriples T) (x : ABNOut m) :
    let U := fun step : Fin 7 => abnLayerUnitary (maj3StepLayer m step T hT)
    U 6 *ᵥ (U 5 *ᵥ (U 4 *ᵥ (U 3 *ᵥ (U 2 *ᵥ (U 1 *ᵥ (U 0 *ᵥ abnBasisKet x)))))) =
      abnBasisKet (applyMaj3Triples T x) := by
  intro U
  have hU_eq : ∀ step : Fin 7,
      U step = abnLayerUnitary
        (mkCtrlGateList (maj3StepTargetMat step) (maj3StepPairs step T)
          (maj3StepPairs_props step hT).1) := by
    intro step
    exact abnLayerUnitary_padDisjointGates m _
  have hnot_mem_T : ∀ (w : Fin m),
      (∀ t ∈ T, w ≠ t.1 ∧ w ≠ t.2.1 ∧ w ≠ t.2.2) ∨
      (∃ t ∈ T, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) := by
    intro w
    by_cases hex : ∃ t ∈ T, w = t.1 ∨ w = t.2.1 ∨ w = t.2.2
    · exact Or.inr hex
    · left
      intro t ht
      push Not at hex
      exact hex t ht
  have hdisj_other : ∀ {t u : Fin m × Fin m × Fin m}, t ∈ T → u ∈ T → t ≠ u →
      t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.1 ≠ u.2.2 ∧
      t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1 ∧ t.2.1 ≠ u.2.2 ∧
      t.2.2 ≠ u.1 ∧ t.2.2 ≠ u.2.1 ∧ t.2.2 ≠ u.2.2 :=
    fun ht hu hne => disjointWireTriples_disjoint_of_ne hT ht hu hne
  rw [← prodQubitVec_qubitKet x, ← prodQubitVec_qubitKet (applyMaj3Triples T x)]
  -- Step 0: CNOT(w₀ → w₁)
  let v₀ : Fin m → (Fin 2 → ℂ) := fun w => qubitKet (x w)
  let v₁ := applyCtrlUpdates pauliXMat x (maj3StepPairs 0 T) v₀
  have h0 : U 0 *ᵥ prodQubitVec v₀ = prodQubitVec v₁ := by
    rw [hU_eq 0]
    exact abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec pauliXMat x
      (maj3StepPairs 0 T) _ (maj3StepPairs_props 0 hT).2.1 v₀ (fun _ _ => rfl)
  have hv₁_val :
      (∀ t ∈ T, v₁ t.1 = qubitKet (x t.1) ∧
                v₁ t.2.1 = qubitKet (x t.1 + x t.2.1) ∧
                v₁ t.2.2 = qubitKet (x t.2.2)) ∧
      (∀ w, (∀ t ∈ T, w ≠ t.1 ∧ w ≠ t.2.1 ∧ w ≠ t.2.2) → v₁ w = qubitKet (x w)) := by
    constructor
    · intro t ht
      have hdist := triple_distinct_of_mem hT ht
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [v₁]
        rw [applyCtrlUpdates_of_not_targ pauliXMat x (maj3StepPairs 0 T) v₀ t.1]
        intro p hp; rw [maj3StepPairs_0, List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        by_cases htu : t = u
        · subst htu; exact hdist.1
        · exact (hdisj_other ht hu htu).2.1
      · have hm : (t.1, t.2.1) ∈ maj3StepPairs 0 T := by
          rw [maj3StepPairs_0]; exact List.mem_map_of_mem ht
        dsimp only [v₁]
        exact (applyCtrlUpdates_targ_of_nodup pauliXMat x (maj3StepPairs 0 T) v₀
          (maj3StepPairs_props 0 hT).2.2 (t.1, t.2.1) hm).trans
          (condMat_pauliXMat_mulVec_qubitKet (x t.1) (x t.2.1))
      · dsimp only [v₁]
        rw [applyCtrlUpdates_of_not_targ pauliXMat x (maj3StepPairs 0 T) v₀ t.2.2]
        intro p hp; rw [maj3StepPairs_0, List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        by_cases htu : t = u
        · subst htu; exact hdist.2.2.symm
        · exact (hdisj_other ht hu htu).2.2.2.2.2.2.2.1
    · intro w hw
      dsimp only [v₁]
      rw [applyCtrlUpdates_of_not_targ pauliXMat x (maj3StepPairs 0 T) v₀ w]
      intro p hp; rw [maj3StepPairs_0, List.mem_map] at hp
      rcases hp with ⟨u, hu, rfl⟩
      exact (hw u hu).2.1
  -- Step 1: CNOT(w₀ → w₂)
  let v₂ := applyCtrlUpdates pauliXMat x (maj3StepPairs 1 T) v₁
  have h1 : U 1 *ᵥ prodQubitVec v₁ = prodQubitVec v₂ := by
    rw [hU_eq 1]
    refine abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec pauliXMat x
      (maj3StepPairs 1 T) _ (maj3StepPairs_props 1 hT).2.1 v₁ ?_
    intro p hp; rw [maj3StepPairs_1, List.mem_map] at hp
    rcases hp with ⟨t, ht, rfl⟩
    exact (hv₁_val.1 t ht).1
  have hv₂_val :
      (∀ t ∈ T, v₂ t.1 = qubitKet (x t.1) ∧
                v₂ t.2.1 = qubitKet (x t.1 + x t.2.1) ∧
                v₂ t.2.2 = qubitKet (x t.1 + x t.2.2)) ∧
      (∀ w, (∀ t ∈ T, w ≠ t.1 ∧ w ≠ t.2.1 ∧ w ≠ t.2.2) → v₂ w = qubitKet (x w)) := by
    constructor
    · intro t ht
      have hdist := triple_distinct_of_mem hT ht
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [v₂]
        rw [applyCtrlUpdates_of_not_targ pauliXMat x (maj3StepPairs 1 T) v₁ t.1]
        · exact (hv₁_val.1 t ht).1
        · intro p hp; rw [maj3StepPairs_1, List.mem_map] at hp
          rcases hp with ⟨u, hu, rfl⟩
          by_cases htu : t = u
          · subst htu; exact hdist.2.1
          · exact (hdisj_other ht hu htu).2.2.1
      · dsimp only [v₂]
        rw [applyCtrlUpdates_of_not_targ pauliXMat x (maj3StepPairs 1 T) v₁ t.2.1]
        · exact (hv₁_val.1 t ht).2.1
        · intro p hp; rw [maj3StepPairs_1, List.mem_map] at hp
          rcases hp with ⟨u, hu, rfl⟩
          by_cases htu : t = u
          · subst htu; exact hdist.2.2
          · exact (hdisj_other ht hu htu).2.2.2.2.2.1
      · have hm : (t.1, t.2.2) ∈ maj3StepPairs 1 T := by
          rw [maj3StepPairs_1]; exact List.mem_map_of_mem ht
        dsimp only [v₂]
        have hup := applyCtrlUpdates_targ_of_nodup pauliXMat x (maj3StepPairs 1 T) v₁
          (maj3StepPairs_props 1 hT).2.2 (t.1, t.2.2) hm
        dsimp only at hup
        rw [hup, (hv₁_val.1 t ht).2.2]
        exact condMat_pauliXMat_mulVec_qubitKet (x t.1) (x t.2.2)
    · intro w hw
      dsimp only [v₂]
      rw [applyCtrlUpdates_of_not_targ pauliXMat x (maj3StepPairs 1 T) v₁ w]
      · exact hv₁_val.2 w hw
      · intro p hp; rw [maj3StepPairs_1, List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        exact (hw u hu).2.2
  -- Define classical bit snapshot `y₁₂ := applyMaj3Triples T x` on w₁, w₂
  let y₁₂ : ABNOut m := applyMaj3Triples T x
  -- Step 2: C-√X(w₂ → w₀)
  let v₃ := applyCtrlUpdates sqrtXMat y₁₂ (maj3StepPairs 2 T) v₂
  have h2 : U 2 *ᵥ prodQubitVec v₂ = prodQubitVec v₃ := by
    rw [hU_eq 2]
    refine abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec sqrtXMat y₁₂
      (maj3StepPairs 2 T) _ (maj3StepPairs_props 2 hT).2.1 v₂ ?_
    intro p hp; rw [maj3StepPairs_2, List.mem_map] at hp
    rcases hp with ⟨t, ht, rfl⟩
    dsimp only [y₁₂]
    rw [(hv₂_val.1 t ht).2.2, (applyMaj3Triples_mem T hT x t ht).2.2]
  have hv₃_val :
      (∀ t ∈ T, v₃ t.1 = condMat sqrtXMat (x t.1 + x t.2.2) *ᵥ qubitKet (x t.1) ∧
                v₃ t.2.1 = qubitKet (x t.1 + x t.2.1) ∧
                v₃ t.2.2 = qubitKet (x t.1 + x t.2.2)) ∧
      (∀ w, (∀ t ∈ T, w ≠ t.1 ∧ w ≠ t.2.1 ∧ w ≠ t.2.2) → v₃ w = qubitKet (x w)) := by
    constructor
    · intro t ht
      have hdist := triple_distinct_of_mem hT ht
      refine ⟨?_, ?_, ?_⟩
      · have hm : (t.2.2, t.1) ∈ maj3StepPairs 2 T := by
          rw [maj3StepPairs_2]; exact List.mem_map_of_mem ht
        dsimp only [v₃]
        have hup := applyCtrlUpdates_targ_of_nodup sqrtXMat y₁₂ (maj3StepPairs 2 T) v₂
          (maj3StepPairs_props 2 hT).2.2 (t.2.2, t.1) hm
        dsimp only [y₁₂] at hup ⊢
        rw [hup, (hv₂_val.1 t ht).1, (applyMaj3Triples_mem T hT x t ht).2.2]
      · dsimp only [v₃]
        rw [applyCtrlUpdates_of_not_targ sqrtXMat y₁₂ (maj3StepPairs 2 T) v₂ t.2.1]
        · exact (hv₂_val.1 t ht).2.1
        · intro p hp; rw [maj3StepPairs_2, List.mem_map] at hp
          rcases hp with ⟨u, hu, rfl⟩
          by_cases htu : t = u
          · subst htu; exact hdist.1.symm
          · exact (hdisj_other ht hu htu).2.2.2.1
      · dsimp only [v₃]
        rw [applyCtrlUpdates_of_not_targ sqrtXMat y₁₂ (maj3StepPairs 2 T) v₂ t.2.2]
        · exact (hv₂_val.1 t ht).2.2
        · intro p hp; rw [maj3StepPairs_2, List.mem_map] at hp
          rcases hp with ⟨u, hu, rfl⟩
          by_cases htu : t = u
          · subst htu; exact hdist.2.1.symm
          · exact (hdisj_other ht hu htu).2.2.2.2.2.2.1
    · intro w hw
      dsimp only [v₃]
      rw [applyCtrlUpdates_of_not_targ sqrtXMat y₁₂ (maj3StepPairs 2 T) v₂ w]
      · exact hv₂_val.2 w hw
      · intro p hp; rw [maj3StepPairs_2, List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        exact (hw u hu).1
  -- Step 3: CNOT(w₁ → w₂)
  let v₄ := applyCtrlUpdates pauliXMat y₁₂ (maj3StepPairs 3 T) v₃
  have h3 : U 3 *ᵥ prodQubitVec v₃ = prodQubitVec v₄ := by
    rw [hU_eq 3]
    refine abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec pauliXMat y₁₂
      (maj3StepPairs 3 T) _ (maj3StepPairs_props 3 hT).2.1 v₃ ?_
    intro p hp; rw [maj3StepPairs_3, List.mem_map] at hp
    rcases hp with ⟨t, ht, rfl⟩
    dsimp only [y₁₂]
    rw [(hv₃_val.1 t ht).2.1, (applyMaj3Triples_mem T hT x t ht).2.1]
  have hv₄_val :
      (∀ t ∈ T, v₄ t.1 = condMat sqrtXMat (x t.1 + x t.2.2) *ᵥ qubitKet (x t.1) ∧
                v₄ t.2.1 = qubitKet (x t.1 + x t.2.1) ∧
                v₄ t.2.2 = qubitKet ((x t.1 + x t.2.1) + (x t.1 + x t.2.2))) ∧
      (∀ w, (∀ t ∈ T, w ≠ t.1 ∧ w ≠ t.2.1 ∧ w ≠ t.2.2) → v₄ w = qubitKet (x w)) := by
    constructor
    · intro t ht
      have hdist := triple_distinct_of_mem hT ht
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [v₄]
        rw [applyCtrlUpdates_of_not_targ pauliXMat y₁₂ (maj3StepPairs 3 T) v₃ t.1]
        · exact (hv₃_val.1 t ht).1
        · intro p hp; rw [maj3StepPairs_3, List.mem_map] at hp
          rcases hp with ⟨u, hu, rfl⟩
          by_cases htu : t = u
          · subst htu; exact hdist.2.1
          · exact (hdisj_other ht hu htu).2.2.1
      · dsimp only [v₄]
        rw [applyCtrlUpdates_of_not_targ pauliXMat y₁₂ (maj3StepPairs 3 T) v₃ t.2.1]
        · exact (hv₃_val.1 t ht).2.1
        · intro p hp; rw [maj3StepPairs_3, List.mem_map] at hp
          rcases hp with ⟨u, hu, rfl⟩
          by_cases htu : t = u
          · subst htu; exact hdist.2.2
          · exact (hdisj_other ht hu htu).2.2.2.2.2.1
      · have hm : (t.2.1, t.2.2) ∈ maj3StepPairs 3 T := by
          rw [maj3StepPairs_3]; exact List.mem_map_of_mem ht
        dsimp only [v₄]
        have hup := applyCtrlUpdates_targ_of_nodup pauliXMat y₁₂ (maj3StepPairs 3 T) v₃
          (maj3StepPairs_props 3 hT).2.2 (t.2.1, t.2.2) hm
        dsimp only [y₁₂] at hup ⊢
        rw [hup, (hv₃_val.1 t ht).2.2, (applyMaj3Triples_mem T hT x t ht).2.1,
          condMat_pauliXMat_mulVec_qubitKet]
    · intro w hw
      dsimp only [v₄]
      rw [applyCtrlUpdates_of_not_targ pauliXMat y₁₂ (maj3StepPairs 3 T) v₃ w]
      · exact hv₃_val.2 w hw
      · intro p hp; rw [maj3StepPairs_3, List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        exact (hw u hu).2.2
  -- Step 4: C-(√X)^†(w₂ → w₀)
  let bStep4 : ABNOut m := step4CtrlBits T x
  have hbStep4_eq : ∀ t ∈ T, bStep4 t.2.2 = (x t.1 + x t.2.1) + (x t.1 + x t.2.2) :=
    fun t ht => step4CtrlBits_mem T hT x t ht
  let v₅ := applyCtrlUpdates sqrtXDagMat bStep4 (maj3StepPairs 4 T) v₄
  have h4 : U 4 *ᵥ prodQubitVec v₄ = prodQubitVec v₅ := by
    rw [hU_eq 4]
    refine abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec sqrtXDagMat bStep4
      (maj3StepPairs 4 T) _ (maj3StepPairs_props 4 hT).2.1 v₄ ?_
    intro p hp; rw [maj3StepPairs_4, List.mem_map] at hp
    rcases hp with ⟨t, ht, rfl⟩
    dsimp only
    rw [(hv₄_val.1 t ht).2.2, hbStep4_eq t ht]
  have hv₅_val :
      (∀ t ∈ T,
        v₅ t.1 = condMat sqrtXDagMat ((x t.1 + x t.2.1) + (x t.1 + x t.2.2)) *ᵥ
          (condMat sqrtXMat (x t.1 + x t.2.2) *ᵥ qubitKet (x t.1)) ∧
        v₅ t.2.1 = qubitKet (x t.1 + x t.2.1) ∧
        v₅ t.2.2 = qubitKet ((x t.1 + x t.2.1) + (x t.1 + x t.2.2))) ∧
      (∀ w, (∀ t ∈ T, w ≠ t.1 ∧ w ≠ t.2.1 ∧ w ≠ t.2.2) → v₅ w = qubitKet (x w)) := by
    constructor
    · intro t ht
      have hdist := triple_distinct_of_mem hT ht
      refine ⟨?_, ?_, ?_⟩
      · have hm : (t.2.2, t.1) ∈ maj3StepPairs 4 T := by
          rw [maj3StepPairs_4]; exact List.mem_map_of_mem ht
        dsimp only [v₅]
        have hup := applyCtrlUpdates_targ_of_nodup sqrtXDagMat bStep4 (maj3StepPairs 4 T) v₄
          (maj3StepPairs_props 4 hT).2.2 (t.2.2, t.1) hm
        dsimp only at hup
        rw [hup, (hv₄_val.1 t ht).1, hbStep4_eq t ht]
      · dsimp only [v₅]
        rw [applyCtrlUpdates_of_not_targ sqrtXDagMat bStep4 (maj3StepPairs 4 T) v₄ t.2.1]
        · exact (hv₄_val.1 t ht).2.1
        · intro p hp; rw [maj3StepPairs_4, List.mem_map] at hp
          rcases hp with ⟨u, hu, rfl⟩
          by_cases htu : t = u
          · subst htu; exact hdist.1.symm
          · exact (hdisj_other ht hu htu).2.2.2.1
      · dsimp only [v₅]
        rw [applyCtrlUpdates_of_not_targ sqrtXDagMat bStep4 (maj3StepPairs 4 T) v₄ t.2.2]
        · exact (hv₄_val.1 t ht).2.2
        · intro p hp; rw [maj3StepPairs_4, List.mem_map] at hp
          rcases hp with ⟨u, hu, rfl⟩
          by_cases htu : t = u
          · subst htu; exact hdist.2.1.symm
          · exact (hdisj_other ht hu htu).2.2.2.2.2.2.1
    · intro w hw
      dsimp only [v₅]
      rw [applyCtrlUpdates_of_not_targ sqrtXDagMat bStep4 (maj3StepPairs 4 T) v₄ w]
      · exact hv₄_val.2 w hw
      · intro p hp; rw [maj3StepPairs_4, List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        exact (hw u hu).1
  -- Step 5: CNOT(w₁ → w₂)
  let v₆ := applyCtrlUpdates pauliXMat y₁₂ (maj3StepPairs 5 T) v₅
  have h5 : U 5 *ᵥ prodQubitVec v₅ = prodQubitVec v₆ := by
    rw [hU_eq 5]
    refine abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec pauliXMat y₁₂
      (maj3StepPairs 5 T) _ (maj3StepPairs_props 5 hT).2.1 v₅ ?_
    intro p hp; rw [maj3StepPairs_5, List.mem_map] at hp
    rcases hp with ⟨t, ht, rfl⟩
    dsimp only [y₁₂]
    rw [(hv₅_val.1 t ht).2.1, (applyMaj3Triples_mem T hT x t ht).2.1]
  have hcancel_fin2 : ∀ a b : Fin 2, a + (a + b) = b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hv₆_val :
      (∀ t ∈ T,
        v₆ t.1 = condMat sqrtXDagMat ((x t.1 + x t.2.1) + (x t.1 + x t.2.2)) *ᵥ
          (condMat sqrtXMat (x t.1 + x t.2.2) *ᵥ qubitKet (x t.1)) ∧
        v₆ t.2.1 = qubitKet (x t.1 + x t.2.1) ∧
        v₆ t.2.2 = qubitKet (x t.1 + x t.2.2)) ∧
      (∀ w, (∀ t ∈ T, w ≠ t.1 ∧ w ≠ t.2.1 ∧ w ≠ t.2.2) → v₆ w = qubitKet (x w)) := by
    constructor
    · intro t ht
      have hdist := triple_distinct_of_mem hT ht
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [v₆]
        rw [applyCtrlUpdates_of_not_targ pauliXMat y₁₂ (maj3StepPairs 5 T) v₅ t.1]
        · exact (hv₅_val.1 t ht).1
        · intro p hp; rw [maj3StepPairs_5, List.mem_map] at hp
          rcases hp with ⟨u, hu, rfl⟩
          by_cases htu : t = u
          · subst htu; exact hdist.2.1
          · exact (hdisj_other ht hu htu).2.2.1
      · dsimp only [v₆]
        rw [applyCtrlUpdates_of_not_targ pauliXMat y₁₂ (maj3StepPairs 5 T) v₅ t.2.1]
        · exact (hv₅_val.1 t ht).2.1
        · intro p hp; rw [maj3StepPairs_5, List.mem_map] at hp
          rcases hp with ⟨u, hu, rfl⟩
          by_cases htu : t = u
          · subst htu; exact hdist.2.2
          · exact (hdisj_other ht hu htu).2.2.2.2.2.1
      · have hm : (t.2.1, t.2.2) ∈ maj3StepPairs 5 T := by
          rw [maj3StepPairs_5]; exact List.mem_map_of_mem ht
        dsimp only [v₆]
        have hup := applyCtrlUpdates_targ_of_nodup pauliXMat y₁₂ (maj3StepPairs 5 T) v₅
          (maj3StepPairs_props 5 hT).2.2 (t.2.1, t.2.2) hm
        dsimp only [y₁₂] at hup ⊢
        rw [hup, (hv₅_val.1 t ht).2.2, (applyMaj3Triples_mem T hT x t ht).2.1,
          condMat_pauliXMat_mulVec_qubitKet, hcancel_fin2]
    · intro w hw
      dsimp only [v₆]
      rw [applyCtrlUpdates_of_not_targ pauliXMat y₁₂ (maj3StepPairs 5 T) v₅ w]
      · exact hv₅_val.2 w hw
      · intro p hp; rw [maj3StepPairs_5, List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        exact (hw u hu).2.2
  -- Step 6: C-√X(w₁ → w₀)
  let v₇ := applyCtrlUpdates sqrtXMat y₁₂ (maj3StepPairs 6 T) v₆
  have h6 : U 6 *ᵥ prodQubitVec v₆ = prodQubitVec v₇ := by
    rw [hU_eq 6]
    refine abnLayerUnitary_mkCtrlGateList_mulVec_prodQubitVec sqrtXMat y₁₂
      (maj3StepPairs 6 T) _ (maj3StepPairs_props 6 hT).2.1 v₆ ?_
    intro p hp; rw [maj3StepPairs_6, List.mem_map] at hp
    rcases hp with ⟨t, ht, rfl⟩
    dsimp only [y₁₂]
    rw [(hv₆_val.1 t ht).2.1, (applyMaj3Triples_mem T hT x t ht).2.1]
  rw [h0, h1, h2, h3, h4, h5, h6]
  congr 1
  funext w
  rcases hnot_mem_T w with hout | ⟨t, ht, hmem_t⟩
  · dsimp only [v₇]
    rw [applyCtrlUpdates_of_not_targ sqrtXMat y₁₂ (maj3StepPairs 6 T) v₆ w]
    · rw [hv₆_val.2 w hout, applyMaj3Triples_outside T x w hout]
    · intro p hp; rw [maj3StepPairs_6, List.mem_map] at hp
      rcases hp with ⟨u, hu, rfl⟩
      exact (hout u hu).1
  · have hdist := triple_distinct_of_mem hT ht
    have hmem_res := applyMaj3Triples_mem T hT x t ht
    rcases hmem_t with rfl | rfl | rfl
    · have hm : (t.2.1, t.1) ∈ maj3StepPairs 6 T := by
        rw [maj3StepPairs_6]; exact List.mem_map_of_mem ht
      dsimp only [v₇]
      have hup := applyCtrlUpdates_targ_of_nodup sqrtXMat y₁₂ (maj3StepPairs 6 T) v₆
        (maj3StepPairs_props 6 hT).2.2 (t.2.1, t.1) hm
      dsimp only [y₁₂] at hup ⊢
      rw [hup, (hv₆_val.1 t ht).1, hmem_res.2.1, hmem_res.1]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, barenco_target_mul,
        condMat_pauliXMat_mulVec_qubitKet]
      congr 1
      unfold maj3
      exact add_comm _ _
    · dsimp only [v₇]
      rw [applyCtrlUpdates_of_not_targ sqrtXMat y₁₂ (maj3StepPairs 6 T) v₆ t.2.1]
      · rw [(hv₆_val.1 t ht).2.1, hmem_res.2.1]
      · intro p hp; rw [maj3StepPairs_6, List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        by_cases htu : t = u
        · subst htu; exact hdist.1.symm
        · exact (hdisj_other ht hu htu).2.2.2.1
    · dsimp only [v₇]
      rw [applyCtrlUpdates_of_not_targ sqrtXMat y₁₂ (maj3StepPairs 6 T) v₆ t.2.2]
      · rw [(hv₆_val.1 t ht).2.2, hmem_res.2.2]
      · intro p hp; rw [maj3StepPairs_6, List.mem_map] at hp
        rcases hp with ⟨u, hu, rfl⟩
        by_cases htu : t = u
        · subst htu; exact hdist.2.1.symm
        · exact (hdisj_other ht hu htu).2.2.2.2.2.2.1

/-! ## 6. Concatenated `s`-Level `MAJ_3^{⊗ s}` Tree Schedule over Arbitrary Injective Leaf Wires -/

/-- Disjoint wire triples at level `lv < s` of an `s`-level `MAJ_3^{⊗ s}` tree over `3^s`
injectively embedded leaf wires `leaf : Fin (3^s) → Fin m`:
each group `q : Fin (3^(s - 1 - lv))` combines stride `3^lv` leaders
`(leaf (3^(lv+1) * q), leaf (3^(lv+1) * q + 3^lv), leaf (3^(lv+1) * q + 2 * 3^lv))`. -/
def maj3TreeLevelTriples {m : ℕ} (s : ℕ) (leaf : Fin (3 ^ s) → Fin m) (lv : ℕ) :
    List (Fin m × Fin m × Fin m) :=
  if hlv : lv < s then
    (List.finRange (3 ^ (s - 1 - lv))).map fun (q : Fin (3 ^ (s - 1 - lv))) =>
      have hpow : 3 ^ (s - 1 - lv) * 3 ^ (lv + 1) = 3 ^ s := by
        rw [← Nat.pow_add]
        congr 1
        omega
      have hstep : 3 ^ (lv + 1) = 3 * 3 ^ lv := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 3 ^ lv := Nat.pos_of_ne_zero (pow_ne_zero lv (by decide))
      have hbound : 3 ^ (lv + 1) * q.1 + 2 * 3 ^ lv < 3 ^ s := by
        have hq := q.2
        have h1 : q.1 + 1 ≤ 3 ^ (s - 1 - lv) := hq
        have h2 : (q.1 + 1) * 3 ^ (lv + 1) ≤ 3 ^ s := by
          rw [← hpow]
          exact Nat.mul_le_mul_right _ h1
        nlinarith
      (leaf ⟨3 ^ (lv + 1) * q.1, by omega⟩,
       leaf ⟨3 ^ (lv + 1) * q.1 + 3 ^ lv, by omega⟩,
       leaf ⟨3 ^ (lv + 1) * q.1 + 2 * 3 ^ lv, hbound⟩)
  else []

theorem disjointWireTriples_maj3TreeLevelTriples {m : ℕ} (s : ℕ)
    {leaf : Fin (3 ^ s) → Fin m} (hinj : Function.Injective leaf) (lv : ℕ) :
    DisjointWireTriples (maj3TreeLevelTriples s leaf lv) := by
  unfold maj3TreeLevelTriples DisjointWireTriples
  by_cases hlv : lv < s
  · simp only [hlv, ↓reduceDIte]
    have hpos : 0 < 3 ^ lv := Nat.pos_of_ne_zero (pow_ne_zero lv (by decide))
    have hstep : 3 ^ (lv + 1) = 3 * 3 ^ lv := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [List.nodup_flatMap]
    constructor
    · intro t ht
      simp only [List.mem_map, List.mem_finRange, true_and] at ht
      rcases ht with ⟨q, rfl⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h; have h1 := Fin.ext_iff.1 (hinj h); dsimp only at h1; omega
      · intro h; have h1 := Fin.ext_iff.1 (hinj h); dsimp only at h1; omega
      · intro h; have h1 := Fin.ext_iff.1 (hinj h); dsimp only at h1; omega
    · rw [List.pairwise_map]
      refine (List.nodup_finRange (3 ^ (s - 1 - lv))).imp fun {q₁ q₂} hne => ?_
      have hq_ne : q₁.1 ≠ q₂.1 := fun h => hne (Fin.ext h)
      intro w hw1 hw2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h <;>
        · have heq := Fin.ext_iff.1 (hinj h)
          dsimp only at heq
          rw [hstep] at heq
          rcases Nat.lt_or_gt_of_ne hq_ne with hlt | hgt <;> nlinarith
  · simp [hlv]

/-- Gate layer `r < 7 * s` (`lv = r / 7`, `step = r % 7`) of the `s`-level `MAJ_3^{⊗ s}` tree. -/
def maj3TreeLayer (m s : ℕ) (leaf : Fin (3 ^ s) → Fin m)
    (hinj : Function.Injective leaf) (r : ℕ) : List (ABNTwoQubitGate m) :=
  maj3StepLayer m ⟨r % 7, Nat.mod_lt _ (by decide)⟩
    (maj3TreeLevelTriples s leaf (r / 7))
    (disjointWireTriples_maj3TreeLevelTriples s hinj (r / 7))

theorem isWirePartitionLayer_maj3TreeLayer {m : ℕ} (hm : Even m) (s : ℕ)
    {leaf : Fin (3 ^ s) → Fin m} (hinj : Function.Injective leaf) (r : ℕ) :
    IsWirePartitionLayer (maj3TreeLayer m s leaf hinj r) :=
  isWirePartitionLayer_maj3StepLayer hm _ _ _

/-- Inductive multi-level state evolution across the first `numLv ≤ s` levels of `MAJ_3^{⊗ s}`:
each `3^{numLv}`-aligned leader `leaf (3^{numLv} * q)` holds `maj3Tree numLv` of its `3^{numLv}`
descendant leaves, and all wires outside `Set.range leaf` remain unchanged. -/
theorem maj3Tree_levels_apply {m s : ℕ} {leaf : Fin (3 ^ s) → Fin m}
    (hinj : Function.Injective leaf)
    {D : ℕ} {layers : Fin D → List (ABNTwoQubitGate m)} {t₀ : ℕ}
    (hSched : ∀ r : ℕ, r < 7 * s →
      ∃ hr : t₀ + r < D, layers ⟨t₀ + r, hr⟩ = maj3TreeLayer m s leaf hinj r) :
    ∀ (numLv : ℕ) (hle : numLv ≤ s) (x : ABNOut m),
      ∃ y : ABNOut m,
        abnCircuitRangeApply layers t₀ (7 * numLv) (abnBasisKet x) = abnBasisKet y ∧
        (∀ w : Fin m, (∀ a : Fin (3 ^ s), w ≠ leaf a) → y w = x w) ∧
        (∀ q : Fin (3 ^ (s - numLv)),
          have hq_lt : 3 ^ numLv * q.1 < 3 ^ s := by
            have hpow : 3 ^ numLv * 3 ^ (s - numLv) = 3 ^ s := by
              rw [← Nat.pow_add]; congr 1; omega
            have hpos : 0 < 3 ^ numLv := Nat.pos_of_ne_zero (pow_ne_zero numLv (by decide))
            have h1 : q.1 + 1 ≤ 3 ^ (s - numLv) := q.2
            have h2 : 3 ^ numLv * (q.1 + 1) ≤ 3 ^ s := by
              rw [← hpow]; exact Nat.mul_le_mul_left _ h1
            nlinarith
          y (leaf ⟨3 ^ numLv * q.1, hq_lt⟩) =
            maj3Tree numLv (fun i : Fin (3 ^ numLv) =>
              have hi_lt : 3 ^ numLv * q.1 + i.1 < 3 ^ s := by
                have hpow : 3 ^ numLv * 3 ^ (s - numLv) = 3 ^ s := by
                  rw [← Nat.pow_add]; congr 1; omega
                have h1 : q.1 + 1 ≤ 3 ^ (s - numLv) := q.2
                have h2 : 3 ^ numLv * (q.1 + 1) ≤ 3 ^ s := by
                  rw [← hpow]; exact Nat.mul_le_mul_left _ h1
                have hi := i.2
                nlinarith
              x (leaf ⟨3 ^ numLv * q.1 + i.1, hi_lt⟩)))
  | 0, _, x => by
      refine ⟨x, rfl, fun _ _ => rfl, ?_⟩
      intro q
      dsimp [maj3Tree]
  | lv + 1, hle, x => by
      rcases maj3Tree_levels_apply hinj hSched lv (Nat.le_of_succ_le hle) x with
        ⟨y, hy_eq, hy_out, hy_val⟩
      have h7 : ∀ (step : ℕ) (hstep : step < 7),
          ∃ hr : t₀ + (7 * lv + step) < D,
            layers ⟨t₀ + (7 * lv + step), hr⟩ =
              maj3StepLayer m ⟨step, hstep⟩
                (maj3TreeLevelTriples s leaf lv)
                (disjointWireTriples_maj3TreeLevelTriples s hinj lv) := by
        intro step hstep
        rcases hSched (7 * lv + step) (by omega) with ⟨hr, hlay⟩
        refine ⟨hr, ?_⟩
        rw [hlay]
        unfold maj3TreeLayer
        have hdiv : (7 * lv + step) / 7 = lv := by omega
        have hmod : (7 * lv + step) % 7 = step := by omega
        congr 1
        · exact Fin.ext hmod
        · rw [hdiv]
      have hstep_apply : ∀ (k : ℕ) (hk : k ≤ 7),
          abnCircuitRangeApply layers t₀ (7 * lv + k) (abnBasisKet x) =
            abnCircuitRangeApply layers (t₀ + 7 * lv) k (abnBasisKet y) := by
        intro k hk
        induction k with
        | zero => exact hy_eq
        | succ k ih =>
            have hadd1 : 7 * lv + (k + 1) = (7 * lv + k) + 1 := by omega
            rw [hadd1]
            unfold abnCircuitRangeApply
            dsimp only
            rw [ih (Nat.le_of_succ_le hk)]
            have hadd2 : t₀ + (7 * lv + k) = (t₀ + 7 * lv) + k := by omega
            by_cases hlt : t₀ + (7 * lv + k) < D
            · have hlt' : (t₀ + 7 * lv) + k < D := hadd2 ▸ hlt
              simp only [hlt, hlt', ↓reduceDIte]
              have hfin : (⟨t₀ + (7 * lv + k), hlt⟩ : Fin D) = ⟨(t₀ + 7 * lv) + k, hlt'⟩ :=
                Fin.ext hadd2
              rw [hfin]
            · have hlt' : ¬ ((t₀ + 7 * lv) + k < D) := hadd2 ▸ hlt
              simp only [hlt, hlt', ↓reduceDIte]
      have hstep_one : ∀ (r : ℕ) (hr : (t₀ + 7 * lv) + r < D) (ξ : ABNOut m → ℂ),
          abnCircuitRangeApply layers (t₀ + 7 * lv) (r + 1) ξ =
            abnLayerUnitary (layers ⟨(t₀ + 7 * lv) + r, hr⟩) *ᵥ
              abnCircuitRangeApply layers (t₀ + 7 * lv) r ξ := by
        intro r hr ξ
        rw [abnCircuitRangeApply.eq_2]
        simp [hr]
      have h7_eq : 7 * (lv + 1) = 7 * lv + 7 := by ring
      rw [h7_eq]
      let T := maj3TreeLevelTriples s leaf lv
      let hT := disjointWireTriples_maj3TreeLevelTriples s hinj lv
      let y' := applyMaj3Triples T y
      refine ⟨y', ?_, ?_, ?_⟩
      · rw [hstep_apply 7 (le_refl 7)]
        rcases h7 0 (by decide) with ⟨hr0, hl0⟩
        rcases h7 1 (by decide) with ⟨hr1, hl1⟩
        rcases h7 2 (by decide) with ⟨hr2, hl2⟩
        rcases h7 3 (by decide) with ⟨hr3, hl3⟩
        rcases h7 4 (by decide) with ⟨hr4, hl4⟩
        rcases h7 5 (by decide) with ⟨hr5, hl5⟩
        rcases h7 6 (by decide) with ⟨hr6, hl6⟩
        have hr0' : (t₀ + 7 * lv) + 0 < D := by omega
        have hr1' : (t₀ + 7 * lv) + 1 < D := by omega
        have hr2' : (t₀ + 7 * lv) + 2 < D := by omega
        have hr3' : (t₀ + 7 * lv) + 3 < D := by omega
        have hr4' : (t₀ + 7 * lv) + 4 < D := by omega
        have hr5' : (t₀ + 7 * lv) + 5 < D := by omega
        have hr6' : (t₀ + 7 * lv) + 6 < D := by omega
        rw [hstep_one 6 hr6', hstep_one 5 hr5', hstep_one 4 hr4', hstep_one 3 hr3',
          hstep_one 2 hr2', hstep_one 1 hr1', hstep_one 0 hr0']
        change abnLayerUnitary _ *ᵥ (abnLayerUnitary _ *ᵥ (abnLayerUnitary _ *ᵥ
          (abnLayerUnitary _ *ᵥ (abnLayerUnitary _ *ᵥ (abnLayerUnitary _ *ᵥ
            (abnLayerUnitary _ *ᵥ abnBasisKet y)))))) = _
        have e0 : (⟨(t₀ + 7 * lv) + 0, hr0'⟩ : Fin D) = ⟨t₀ + (7 * lv + 0), hr0⟩ :=
          Fin.ext (Nat.add_assoc t₀ (7 * lv) 0)
        have e1 : (⟨(t₀ + 7 * lv) + 1, hr1'⟩ : Fin D) = ⟨t₀ + (7 * lv + 1), hr1⟩ :=
          Fin.ext (Nat.add_assoc t₀ (7 * lv) 1)
        have e2 : (⟨(t₀ + 7 * lv) + 2, hr2'⟩ : Fin D) = ⟨t₀ + (7 * lv + 2), hr2⟩ :=
          Fin.ext (Nat.add_assoc t₀ (7 * lv) 2)
        have e3 : (⟨(t₀ + 7 * lv) + 3, hr3'⟩ : Fin D) = ⟨t₀ + (7 * lv + 3), hr3⟩ :=
          Fin.ext (Nat.add_assoc t₀ (7 * lv) 3)
        have e4 : (⟨(t₀ + 7 * lv) + 4, hr4'⟩ : Fin D) = ⟨t₀ + (7 * lv + 4), hr4⟩ :=
          Fin.ext (Nat.add_assoc t₀ (7 * lv) 4)
        have e5 : (⟨(t₀ + 7 * lv) + 5, hr5'⟩ : Fin D) = ⟨t₀ + (7 * lv + 5), hr5⟩ :=
          Fin.ext (Nat.add_assoc t₀ (7 * lv) 5)
        have e6 : (⟨(t₀ + 7 * lv) + 6, hr6'⟩ : Fin D) = ⟨t₀ + (7 * lv + 6), hr6⟩ :=
          Fin.ext (Nat.add_assoc t₀ (7 * lv) 6)
        rw [e0, e1, e2, e3, e4, e5, e6, hl0, hl1, hl2, hl3, hl4, hl5, hl6]
        exact seven_step_maj3_mulVec_abnBasisKet T hT y
      · intro w hw
        have hnotT : ∀ t ∈ T, w ≠ t.1 ∧ w ≠ t.2.1 ∧ w ≠ t.2.2 := by
          intro t ht
          dsimp only [T] at ht
          unfold maj3TreeLevelTriples at ht
          simp only [Nat.lt_of_succ_le hle, ↓reduceDIte, List.mem_map, List.mem_finRange,
            true_and] at ht
          rcases ht with ⟨q, rfl⟩
          exact ⟨hw _, hw _, hw _⟩
        dsimp only [y']
        rw [applyMaj3Triples_outside T y w hnotT, hy_out w hw]
      · intro q
        have hlv_lt : lv < s := Nat.lt_of_succ_le hle
        have hsub_eq : s - 1 - lv = s - (lv + 1) := by omega
        let q' : Fin (3 ^ (s - 1 - lv)) := ⟨q.1, by rw [hsub_eq]; exact q.2⟩
        have hpow : 3 ^ (s - 1 - lv) * 3 ^ (lv + 1) = 3 ^ s := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpos : 0 < 3 ^ lv := Nat.pos_of_ne_zero (pow_ne_zero lv (by decide))
        have hstep : 3 ^ (lv + 1) = 3 * 3 ^ lv := by rw [Nat.pow_succ, Nat.mul_comm]
        have hbound : 3 ^ (lv + 1) * q.1 + 2 * 3 ^ lv < 3 ^ s := by
          have h1 : q'.1 + 1 ≤ 3 ^ (s - 1 - lv) := q'.2
          have h2 : (q'.1 + 1) * 3 ^ (lv + 1) ≤ 3 ^ s := by
            rw [← hpow]; exact Nat.mul_le_mul_right _ h1
          dsimp [q'] at h2
          nlinarith
        let t : Fin m × Fin m × Fin m :=
          (leaf ⟨3 ^ (lv + 1) * q.1, by nlinarith⟩,
           leaf ⟨3 ^ (lv + 1) * q.1 + 3 ^ lv, by nlinarith⟩,
           leaf ⟨3 ^ (lv + 1) * q.1 + 2 * 3 ^ lv, hbound⟩)
        have ht_mem : t ∈ T := by
          dsimp only [T]
          unfold maj3TreeLevelTriples
          simp only [hlv_lt, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
          exact ⟨q', rfl⟩
        have hmaj_t := (applyMaj3Triples_mem T hT y t ht_mem).1
        change applyMaj3Triples T y t.1 = _
        rw [hmaj_t]
        have hsub_lv : 3 * q.1 + 2 < 3 ^ (s - lv) := by
          have h1 : 3 ^ (s - lv) = 3 * 3 ^ (s - (lv + 1)) := by
            have : s - lv = (s - (lv + 1)) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm]
          have hq := q.2
          omega
        let q0 : Fin (3 ^ (s - lv)) := ⟨3 * q.1, by omega⟩
        let q1 : Fin (3 ^ (s - lv)) := ⟨3 * q.1 + 1, by omega⟩
        let q2 : Fin (3 ^ (s - lv)) := ⟨3 * q.1 + 2, hsub_lv⟩
        have ht0 : t.1 = leaf ⟨3 ^ lv * q0.1, by dsimp [q0]; nlinarith⟩ := by
          dsimp [t, q0]; congr 1; exact Fin.ext (by dsimp; nlinarith)
        have ht1 : t.2.1 = leaf ⟨3 ^ lv * q1.1, by dsimp [q1]; nlinarith⟩ := by
          dsimp [t, q1]; congr 1; exact Fin.ext (by dsimp; nlinarith)
        have ht2 : t.2.2 = leaf ⟨3 ^ lv * q2.1, by dsimp [q2]; nlinarith⟩ := by
          dsimp [t, q2]; congr 1; exact Fin.ext (by dsimp; nlinarith)
        rw [ht0, ht1, ht2, hy_val q0, hy_val q1, hy_val q2]
        clear hmaj_t ht0 ht1 ht2
        have hmaj_congr : ∀ {a a' b b' c c' : Fin 2},
            a = a' → b = b' → c = c' → maj3 a b c = maj3 a' b' c' := by
          intro a a' b b' c c' h1 h2 h3; rw [h1, h2, h3]
        have hcomm_tree : ∀ (n : ℕ) (g : Fin (3 ^ (n + 1)) → Fin 2),
            maj3 (maj3Tree n (fun i =>
                   g ⟨i.1, by have hi := i.2; have hp := Nat.pow_succ 3 n; omega⟩))
                 (maj3Tree n (fun i =>
                   g ⟨3 ^ n + i.1, by have hi := i.2; have hp := Nat.pow_succ 3 n; omega⟩))
                 (maj3Tree n (fun i =>
                   g ⟨2 * 3 ^ n + i.1, by have hi := i.2; have hp := Nat.pow_succ 3 n; omega⟩)) =
              maj3Tree (n + 1) g := by
          intro n
          induction n with
          | zero =>
              intro g
              rfl
          | succ n ih =>
              intro g
              dsimp only [maj3Tree]
              let G : Fin (3 ^ (n + 1)) → Fin 2 := fun Q =>
                maj3 (g ⟨3 * Q.1, by have hQ := Q.2; have hp := Nat.pow_succ 3 (n + 1); omega⟩)
                     (g ⟨3 * Q.1 + 1, by have hQ := Q.2; have hp := Nat.pow_succ 3 (n + 1); omega⟩)
                     (g ⟨3 * Q.1 + 2, by have hQ := Q.2; have hp := Nat.pow_succ 3 (n + 1); omega⟩)
              change _ = maj3Tree (n + 1) G
              rw [← ih G]
              have hp1 : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
              refine hmaj_congr ?_ ?_ ?_
              · apply congrArg (maj3Tree n); funext u; dsimp [G]
              · apply congrArg (maj3Tree n); funext u; dsimp [G]
                have eA : g ⟨3 ^ (n + 1) + 3 * u.1, by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ =
                  g ⟨3 * (3 ^ n + u.1), by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ :=
                  congrArg g (Fin.ext (by dsimp; omega))
                have eB : g ⟨3 ^ (n + 1) + (3 * u.1 + 1), by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ =
                  g ⟨3 * (3 ^ n + u.1) + 1, by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ :=
                  congrArg g (Fin.ext (by dsimp; omega))
                have eC : g ⟨3 ^ (n + 1) + (3 * u.1 + 2), by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ =
                  g ⟨3 * (3 ^ n + u.1) + 2, by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ :=
                  congrArg g (Fin.ext (by dsimp; omega))
                exact hmaj_congr eA eB eC
              · apply congrArg (maj3Tree n); funext u; dsimp [G]
                have eA : g ⟨2 * 3 ^ (n + 1) + 3 * u.1, by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ =
                  g ⟨3 * (2 * 3 ^ n + u.1), by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ :=
                  congrArg g (Fin.ext (by dsimp; omega))
                have eB : g ⟨2 * 3 ^ (n + 1) + (3 * u.1 + 1), by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ =
                  g ⟨3 * (2 * 3 ^ n + u.1) + 1, by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ :=
                  congrArg g (Fin.ext (by dsimp; omega))
                have eC : g ⟨2 * 3 ^ (n + 1) + (3 * u.1 + 2), by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ =
                  g ⟨3 * (2 * 3 ^ n + u.1) + 2, by
                    have hu := u.2; have hp2 := Nat.pow_succ 3 (n + 1); omega⟩ :=
                  congrArg g (Fin.ext (by dsimp; omega))
                exact hmaj_congr eA eB eC
        rw [← hcomm_tree lv]
        refine hmaj_congr ?_ ?_ ?_
        · apply congrArg (maj3Tree lv); funext i; apply congrArg x; apply congrArg leaf
          exact Fin.ext (by dsimp [q0]; rw [hstep]; ring)
        · apply congrArg (maj3Tree lv); funext i; apply congrArg x; apply congrArg leaf
          exact Fin.ext (by dsimp [q1]; rw [hstep]; ring)
        · apply congrArg (maj3Tree lv); funext i; apply congrArg x; apply congrArg leaf
          exact Fin.ext (by dsimp [q2]; rw [hstep]; ring)

/-- Full `7s`-layer `MAJ_3^{⊗ s}` tree execution writes `maj3Tree s (fun a => x (leaf a))` onto
`leaf ⟨0, _⟩` and leaves all wires outside `{leaf a}` untouched. -/
theorem abnCircuitRangeApply_maj3Tree {m s : ℕ} {leaf : Fin (3 ^ s) → Fin m}
    (hinj : Function.Injective leaf)
    {D : ℕ} {layers : Fin D → List (ABNTwoQubitGate m)} {t₀ : ℕ}
    (hSched : ∀ r : ℕ, r < 7 * s →
      ∃ hr : t₀ + r < D, layers ⟨t₀ + r, hr⟩ = maj3TreeLayer m s leaf hinj r)
    (x : ABNOut m) :
    ∃ y : ABNOut m,
      abnCircuitRangeApply layers t₀ (7 * s) (abnBasisKet x) = abnBasisKet y ∧
      (∀ w : Fin m, (∀ a : Fin (3 ^ s), w ≠ leaf a) → y w = x w) ∧
      y (leaf (shorRowZero s)) = maj3Tree s (fun a => x (leaf a)) := by
  rcases maj3Tree_levels_apply hinj hSched s (le_refl s) x with ⟨y, hy_eq, hy_out, hy_val⟩
  refine ⟨y, hy_eq, hy_out, ?_⟩
  have h0 := hy_val ⟨0, by simp⟩
  dsimp only at h0
  have hl0 : (⟨3 ^ s * 0, (shorRowZero s).2⟩ : Fin (3 ^ s)) = shorRowZero s :=
    Fin.ext (by simp [shorRowZero])
  rw [← hl0, h0]
  congr 1
  funext a
  congr 1
  exact Fin.ext (by simp)

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
