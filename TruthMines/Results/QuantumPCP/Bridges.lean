/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TruthMines.Core.Complexity.CookLevin.TM2Closure
public import TruthMines.Results.QuantumPCP.Statement

/-!
# Quantum PCP Sanity Witnesses, Reduction Bridges, and Structural Obstructions

Connects candidate affirmative and refutation propositions directly to
`TruthMines.Results.QuantumPCP.Claim.QuantumPCPConjecture` in
`TruthMines.Results.QuantumPCP.Statement` (without any legacy package imports):

1. **Non-Vacuity, Serialization Injectivity, and `Kitaev.lift` Compatibility**:
   `localTermData_toMatrix_eq_kitaev_lift`, `encodeQMAVerifier_injective`,
   `encodeBQPSampler_injective`, `localHamiltonianPromise_yes_no_nonempty`, `inP_to_inQMA`, and
   `inQMA_nontrivial`.
2. **Reduction-Model Hierarchy (`Karp → Quantum`) and `P = QMA` Collapse Guard**:
   `PromisePolyTimeReducible`, `QMAHardKarp`, `QuantumPCPConjecture_Karp`,
   `PromisePolyTimeReducible.toQuantum`,
   `quantumPCPConjecture_of_karp : QuantumPCPConjecture_Karp → Claim.QuantumPCPConjecture`,
   and `promiseP_eq_inQMA_implies_quantumPCP_karp`.
3. **Classical-Witness (`Promise-NP` and `Promise-QCMA`) Containment Collapse Bridges**:
   `PromiseInNP`, `promiseInNP_language_iff_inNP`, `PromiseInNP.of_reducible`,
   `AllConstantGapLHInNP`, `constantGapLH_in_NP_collapses_QMA_karp`,
   `constantGapLH_in_NP_collapses_QMA_languages`, `PromiseInQCMA`, `PromiseInQCMA.of_reducible`,
   `AllConstantGapLHInQCMA`, and `constantGapLH_in_QCMA_collapses_QMA_karp`.
4. **Affirmative Gap-Amplification Bridge from `ThresholdLHPromise`**:
   `ThresholdLHPromise`, `localHamiltonianPromise_reduces_to_thresholdLH`,
   `quantumPCPConjecture_karp_of_thresholdLH_reduction`, and
   `quantumPCPConjecture_of_thresholdLH_reduction : ... → Claim.QuantumPCPConjecture`.
5. **Five Machine-Checked Finite-Dimensional Structural Obstructions and Clean-Ancilla Split**:
   * *Knill–Laflamme Bipartite Witness Decoupling* (`knillLaflamme_kronecker_compression`,
     `knillLaflamme_bipartite_energy_invariant`);
   * *Halfway-Unitary Black-Box Locality-Reduction Bound* (`halfway_unitary_term_energy_le`,
     `halfway_unitary_gadget_energy_le`);
   * *Spacetime Disjoint-Cut Bottleneck* (`disjoint_cuts_min_energy_le`);
   * *Reversible-Pebbling Markov Conductance Bottleneck* (`reversible_dirichlet_indicator_eq`,
     `reversible_markov_conductance_bottleneck`);
   * *Thickened-Cluster Logical Phase Blindness* (`wLocal_cross_overlap_eq_zero`,
     `hamming_separated_clusters_phase_blind`) and *Projector Clean-Ancilla Perturbation Lower
     Bound* (`projector_energy_split_ge`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.QuantumPCP

open Computability Turing StateTransition
open scoped BigOperators Matrix Kronecker ComplexOrder
open TruthMines.Core.Complexity.CookLevin
open TruthMines.Core.Complexity.FiniteStackTM2
open TruthMines.Core.OperatorTheory.ManyBody

/-! ## 1. `Kitaev.lift` Compatibility, Circuit Serialization Injectivity, and Non-Vacuity -/

/-- For qubits (`d = 2`), `LocalTermData.toMatrix` agrees definitionally with `Kitaev.lift`. -/
theorem localTermData_toMatrix_eq_kitaev_lift {n : ℕ} (t : LocalTermData 2 n) :
    t.toMatrix = Kitaev.lift t.sites (t.entries.map AlgEntry.toComplex) :=
  rfl

private lemma encodeNatField_inj {u₁ u₂ : ℕ} {r₁ r₂ : List CircuitSym}
    (h : encodeNatField u₁ ++ r₁ = encodeNatField u₂ ++ r₂) : u₁ = u₂ ∧ r₁ = r₂ := by
  unfold encodeNatField at h
  obtain ⟨hl, hr⟩ := take_drop_sep_inj (p := fun x : CircuitSym => x != CircuitSym.sep)
    (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; rfl)
    (fun x hx => by rw [List.mem_replicate] at hx; rw [hx.2]; rfl)
    (s := CircuitSym.sep) rfl h
  exact ⟨by simpa using congrArg List.length hl, hr⟩

private lemma encodeUnivGate_inj {N : ℕ} {g₁ g₂ : UnivGate N} {r₁ r₂ : List CircuitSym}
    (h : encodeUnivGate g₁ ++ r₁ = encodeUnivGate g₂ ++ r₂) : g₁ = g₂ ∧ r₁ = r₂ := by
  cases g₁ with
  | hadamard a =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | phaseS a =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | phaseSdg a =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | phaseT a =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | phaseTdg a =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | pauliX a =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | pauliZ a =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | cnot c t _ =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.append_assoc, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨h1, h⟩ := encodeNatField_inj h
      obtain ⟨h2, hr⟩ := encodeNatField_inj h
      cases Fin.ext h1; cases Fin.ext h2; exact ⟨rfl, hr⟩
  | toffoli c₁ c₂ t _ _ _ =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.append_assoc, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨h1, h⟩ := encodeNatField_inj h
      obtain ⟨h2, h⟩ := encodeNatField_inj h
      obtain ⟨h3, hr⟩ := encodeNatField_inj h
      cases Fin.ext h1; cases Fin.ext h2; cases Fin.ext h3; exact ⟨rfl, hr⟩

private lemma flatMap_encodeUnivGate_inj {N : ℕ} :
    ∀ (g₁ g₂ : List (UnivGate N)),
      g₁.flatMap encodeUnivGate = g₂.flatMap encodeUnivGate → g₁ = g₂
  | [], [] => fun _ => rfl
  | [], y :: _ => fun h => by cases y <;> simp [encodeUnivGate] at h
  | x :: _, [] => fun h => by cases x <;> simp [encodeUnivGate] at h
  | x :: xs, y :: ys => fun h => by
      simp only [List.flatMap_cons] at h
      obtain ⟨rfl, hr⟩ := encodeUnivGate_inj h
      exact congrArg (List.cons x) (flatMap_encodeUnivGate_inj xs ys hr)

theorem encodeQMAVerifier_injective : Function.Injective encodeQMAVerifier := by
  rintro ⟨n₁, hn₁, a₁, ha₁, o₁, g₁⟩ ⟨n₂, hn₂, a₂, ha₂, o₂, g₂⟩ h
  dsimp only [encodeQMAVerifier] at h
  simp only [List.append_assoc] at h
  obtain ⟨hn, h1⟩ := encodeNatField_inj h
  subst hn
  obtain ⟨ha, h2⟩ := encodeNatField_inj h1
  subst ha
  obtain ⟨ho, hg⟩ := encodeNatField_inj h2
  cases Fin.ext ho
  cases flatMap_encodeUnivGate_inj g₁ g₂ hg
  rfl

theorem encodeBQPSampler_injective : Function.Injective encodeBQPSampler := by
  rintro ⟨b₁, g₁⟩ ⟨b₂, g₂⟩ h
  dsimp only [encodeBQPSampler] at h
  obtain ⟨hb, hg⟩ := take_drop_sep_inj
    (a₁ := b₁.map fun b => if b then CircuitSym.opX else .opZ)
    (a₂ := b₂.map fun b => if b then CircuitSym.opX else .opZ)
    (p := fun x : CircuitSym => x != CircuitSym.stageSep)
    (fun _ hx => by rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; cases b <;> rfl)
    (fun _ hx => by rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; cases b <;> rfl)
    (s := CircuitSym.stageSep) rfl h
  have hmap : Function.Injective (List.map fun b : Bool => if b then CircuitSym.opX else .opZ) :=
    List.map_injective_iff.mpr fun x y hxy => by cases x <;> cases y <;> simp at hxy <;> rfl
  have hb' : b₁ = b₂ := hmap hb
  subst hb'
  cases flatMap_encodeUnivGate_inj g₁ g₂ hg
  rfl

/-- Embed any total language `L : Language αΓ` as a total `PromiseProblem (List αΓ)`. -/
def languageToPromise {αΓ : Type} (L : Language αΓ) : PromiseProblem (List αΓ) where
  yes := L
  no := Lᶜ
  disjoint := disjoint_compl_right

/-- Non-vacuity of `LocalHamiltonianPromise`: for every `2 ≤ d`, `0 ≤ a < b ≤ 1`, and `n ≥ 1`,
both `yes` and `no` contain explicit `n`-qudit `0`-local (`≤ k`-local) instances. -/
theorem localHamiltonianPromise_yes_no_nonempty (d k : ℕ) (a b : ℝ)
    (hd : 2 ≤ d) (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    (∃ I : LocalHamiltonianData d, I.n = n ∧
      encodeLHInstance d I ∈ (LocalHamiltonianPromise d k a b hd hab).yes) ∧
    (∃ J : LocalHamiltonianData d, J.n = n ∧
      encodeLHInstance d J ∈ (LocalHamiltonianPromise d k a b hd hab).no) := by
  let x₀ : QuditBasis d n := fun _ => ⟨0, by omega⟩
  let ψ₀ : QuditBasis d n → ℂ := fun x => if x = x₀ then 1 else 0
  have hnorm : Kitaev.vectorNormSq ψ₀ = 1 := by
    unfold Kitaev.vectorNormSq
    rw [Finset.sum_eq_single x₀]
    · simp [ψ₀]
    · intro x _ hne; simp [ψ₀, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ x₀))
  let tZero : LocalTermData d n := ⟨∅, 0⟩
  have hZeroMat : tZero.toMatrix = 0 := by
    ext x y; simp [LocalTermData.toMatrix, tZero, Kitaev.inflate_apply, AlgEntry.toComplex]
  let I : LocalHamiltonianData d := ⟨n, [tZero]⟩
  have hIHam : I.hamiltonian = 0 := by
    simp [LocalHamiltonianData.hamiltonian, I, hZeroMat]
  let tOne : LocalTermData d n := ⟨∅, Matrix.diagonal fun _ => (1, 0, 0, 0)⟩
  have hOneMat : tOne.toMatrix = 1 := by
    have hmap : tOne.entries.map AlgEntry.toComplex = 1 := by
      ext u v
      have huv : u = v := by funext j; exact False.elim (Finset.notMem_empty _ j.2)
      subst huv; simp [tOne, AlgEntry.toComplex]
    simp [LocalTermData.toMatrix, hmap]
  let J : LocalHamiltonianData d := ⟨n, [tOne]⟩
  have hJHam : J.hamiltonian = 1 := by
    simp [LocalHamiltonianData.hamiltonian, J, hOneMat]
  refine ⟨⟨I, rfl, I, rfl, ?_, ⟨ψ₀, hnorm, ?_⟩⟩, ⟨J, rfl, J, rfl, ?_, fun ψ => ?_⟩⟩
  · refine ⟨hn, by simp [I], fun t ht => ?_⟩
    simp only [I, List.mem_singleton] at ht; subst ht
    simp [tZero, hZeroMat, Matrix.PosSemidef.zero, Matrix.PosSemidef.one]
  · simp [hIHam, Kitaev.energy, Kitaev.overlap, ha]
  · refine ⟨hn, by simp [J], fun t ht => ?_⟩
    simp only [J, List.mem_singleton] at ht; subst ht
    simp [tOne, hOneMat, Matrix.PosSemidef.zero, Matrix.PosSemidef.one]
  · have hE : Kitaev.energy J.hamiltonian ψ = Kitaev.vectorNormSq ψ := by
      rw [hJHam]; unfold Kitaev.energy; rw [Matrix.one_mulVec, Kitaev.overlap_self]; rfl
    rw [hE]
    nlinarith [Kitaev.vectorNormSq_nonneg ψ]

private def pushCircuitSyms {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ Λ σ
  | [], q => q
  | a :: as, q => pushCircuitSyms k as (.push k (fun _ => a) q)

private abbrev boolToQMAVerifier (b : Bool) : QMAVerifierData :=
  { n := 1
    hn := le_rfl
    ancillaCount := 1
    hAnc := le_rfl
    out := ⟨0, Nat.zero_lt_one⟩
    gates := if b then [.pauliX ⟨0, Nat.zero_lt_one⟩] else [] }

private abbrev boolVerΓ : Bool → Type
  | false => Bool
  | true => CircuitSym

private def boolVerTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := boolVerΓ
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstance
  m := fun _ =>
    .pop false (fun _ o => o == some true)
      (.branch id
        (pushCircuitSyms (Γ := boolVerΓ) true (encodeQMAVerifier (boolToQMAVerifier true))
          (.load (fun _ => false) .halt))
        (pushCircuitSyms (Γ := boolVerΓ) true (encodeQMAVerifier (boolToQMAVerifier false))
          (.load (fun _ => false) .halt)))

private noncomputable def boolToQMAVerifier_polyTime :
    TM2ComputableInPolyTime encodeBool encodeQMAVerifier boolToQMAVerifier where
  tm := boolVerTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl CircuitSym
  time := Polynomial.C 1
  outputsFun b := by
    refine ⟨⟨1, ?_⟩, by simp⟩
    cases b <;>
      (refine congrArg some (congrArg (Turing.TM2.Cfg.mk none false) ?_)
       funext k; cases k <;> rfl)

private lemma boolToQMAVerifier_true_yes :
    ∃ w : QubitBasis (boolToQMAVerifier true).n → ℂ,
      (boolToQMAVerifier true).IsAllowedWitness w ∧
      Kitaev.vectorNormSq w = 1 ∧
      (2 : ℝ) / 3 ≤ (boolToQMAVerifier true).acceptProb w := by
  dsimp only [boolToQMAVerifier]
  let i₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  let x₀ : QubitBasis 1 := fun _ => false
  let x₁ : QubitBasis 1 := fun _ => true
  let w : QubitBasis 1 → ℂ := fun y => if y = x₀ then 1 else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro y ⟨j, _, hj⟩
    have hj0 : j = i₀ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj0
    have hy : y ≠ x₀ := fun h => by rw [h] at hj; cases hj
    simp only [w, hy, ↓reduceIte]
  · unfold Kitaev.vectorNormSq
    rw [Finset.sum_eq_single x₀]
    · simp [w]
    · intro y _ hne; simp [w, hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ x₀))
  · have hmul : evalUnivCircuit [UnivGate.pauliX i₀] *ᵥ w =
        fun y => if y = x₁ then 1 else 0 := by
      ext y
      simp only [evalUnivCircuit, List.foldl, Matrix.mul_one, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single x₀]
      · have hy : (y = updateWire x₀ i₀ (!x₀ i₀)) ↔ y = x₁ := by
          constructor <;> intro h <;> ext i
          · have hi : i = i₀ := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi; rw [h]; rfl
          · have hi : i = i₀ := Fin.ext (Nat.lt_one_iff.mp i.isLt); subst hi; rw [h]; rfl
        by_cases h1 : y = x₁
        · have h2 : y = updateWire x₀ i₀ (!x₀ i₀) := hy.mpr h1
          subst h1
          simp [evalUnivGate, w, ← h2]
        · have h2 : y ≠ updateWire x₀ i₀ (!x₀ i₀) := fun hc => h1 (hy.mp hc)
          simp [evalUnivGate, w, h1, h2]
      · intro z _ hne; simp [w, hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ x₀))
    change (2 : ℝ) / 3 ≤
      Kitaev.vectorNormSq (fun x => if x i₀ = true then (evalUnivCircuit [UnivGate.pauliX i₀] *ᵥ w) x else 0)
    rw [hmul]
    unfold Kitaev.vectorNormSq
    rw [Finset.sum_eq_single x₁]
    · have hx1 : x₁ i₀ = true := rfl
      simp only [hx1, ↓reduceIte, norm_one, one_pow]
      norm_num
    · intro y _ hne
      by_cases hy : y i₀ = true <;> simp [hy, hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ x₁))

private lemma boolToQMAVerifier_false_no :
    ∀ w : QubitBasis (boolToQMAVerifier false).n → ℂ,
      (boolToQMAVerifier false).IsAllowedWitness w →
      (boolToQMAVerifier false).acceptProb w ≤ ((1 : ℝ) / 3) * Kitaev.vectorNormSq w := by
  intro w hw
  let i₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  have hacc : (boolToQMAVerifier false).acceptProb w = 0 := by
    change Kitaev.vectorNormSq (fun y : QubitBasis 1 =>
      if y i₀ = true then (evalUnivCircuit ([] : List (UnivGate 1)) *ᵥ w) y else 0) = 0
    have hid : evalUnivCircuit ([] : List (UnivGate 1)) *ᵥ w = w := by
      simp [evalUnivCircuit]
    rw [hid]
    unfold Kitaev.vectorNormSq
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y i₀ = true
    · have hw0 : w y = 0 := hw y ⟨i₀, Nat.zero_lt_one, hy⟩
      simp only [hy, ↓reduceIte, hw0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
    · simp only [hy, Bool.false_eq_true, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  rw [hacc]
  nlinarith [Kitaev.vectorNormSq_nonneg w]

/-- Non-vacuity and complexity consistency of `InQMA`: every polynomial-time decidable language
`L ∈ P` embeds into `InQMA` (so `InQMA` is provably non-empty, ruling out vacuous `QMAHard`). -/
theorem inP_to_inQMA (L : Language Bool) (hL : InP L) : InQMA (languageToPromise L) := by
  rcases hL with ⟨f, hiff, ⟨hf⟩⟩
  refine ⟨Polynomial.C 1, Polynomial.C 1, boolToQMAVerifier ∘ f,
    ⟨compComputableInPolyTime hf boolToQMAVerifier_polyTime⟩, ?_, ?_, ?_⟩
  · intro x
    simp only [Polynomial.eval_C]
    change (boolToQMAVerifier (f x)).n ≤ 1 ∧ (boolToQMAVerifier (f x)).gates.length ≤ 1
    cases f x <;> decide
  · intro x hx
    change ∃ w, (boolToQMAVerifier (f x)).IsAllowedWitness w ∧
      Kitaev.vectorNormSq w = 1 ∧ (2 : ℝ) / 3 ≤ (boolToQMAVerifier (f x)).acceptProb w
    rw [(hiff x).mp hx]
    exact boolToQMAVerifier_true_yes
  · intro x hx
    have hfx : f x = false := by
      cases hfb : f x
      · rfl
      · exact False.elim (hx ((hiff x).mpr hfb))
    change ∀ w, (boolToQMAVerifier (f x)).IsAllowedWitness w →
      (boolToQMAVerifier (f x)).acceptProb w ≤ ((1 : ℝ) / 3) * Kitaev.vectorNormSq w
    rw [hfx]
    exact boolToQMAVerifier_false_no

private abbrev headTrueTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Bool × Bool
  initialState := (false, false)
  Γk₀Fin := inferInstance
  m
    | false =>
        .pop false (fun _ o => (o == some true, false)) (.goto fun _ => true)
    | true =>
        .pop false (fun v o => (v.1, o.isSome))
          (.branch Prod.snd (.goto fun _ => true)
            (.branch Prod.fst
              (.push true (fun _ => true) (.load (fun _ => (false, false)) .halt))
              (.push true (fun _ => false) (.load (fun _ => (false, false)) .halt))))

private lemma headTrueTM_drain (ans flag : Bool) :
    ∀ (ys : List Bool),
      (flip bind headTrueTM.step)^[ys.length + 1]
        (some ⟨some true, (ans, flag), fun k : Bool => if k then [] else ys⟩) =
      some (haltList headTrueTM [ans])
  | [] => by
      cases ans <;>
        (refine congrArg some (congrArg (Turing.TM2.Cfg.mk none (false, false)) ?_)
         funext k; cases k <;> rfl)
  | y :: ys => by
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hstep : headTrueTM.step ⟨some true, (ans, flag),
          fun k : Bool => if k then [] else y :: ys⟩ =
          some ⟨some true, (ans, true), fun k : Bool => if k then [] else ys⟩ := by
        refine congrArg some (congrArg (Turing.TM2.Cfg.mk (some true) (ans, true)) ?_)
        funext k; cases k <;> rfl
      change (flip bind headTrueTM.step)^[ys.length + 1]
        (headTrueTM.step ⟨some true, (ans, flag), fun k : Bool => if k then [] else y :: ys⟩) = _
      rw [hstep]
      exact headTrueTM_drain ans true ys

/-- Explicit unconditional non-vacuity of `InQMA`: there exists a promise problem in `InQMA`
whose `yes` and `no` sets are both non-empty. -/
theorem inQMA_nontrivial :
    ∃ P : PromiseProblem (List Bool), InQMA P ∧ P.yes.Nonempty ∧ P.no.Nonempty := by
  let L : Language Bool := { x | (x.head? == some true) = true }
  have hInP : InP L := by
    refine ⟨fun x => x.head? == some true, fun _ => Iff.rfl, ⟨{
      tm := headTrueTM
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.X + Polynomial.C 2
      outputsFun := fun xs => by
        have hmap : List.map (Equiv.refl Bool).invFun xs = xs := List.map_id xs
        have hinit : headTrueTM.step (initList headTrueTM xs) =
            some ⟨some true, (xs.head? == some true, false),
              fun k : Bool => if k then [] else xs.tail⟩ := by
          cases xs <;>
            (refine congrArg some (congrArg (Turing.TM2.Cfg.mk (some true) _) ?_)
             funext k; cases k <;> rfl)
        have hrun : (flip bind headTrueTM.step)^[xs.tail.length + 2]
            (some (initList headTrueTM (List.map (Equiv.refl Bool).invFun xs))) =
            some (haltList headTrueTM
              (List.map (Equiv.refl Bool).invFun (encodeBool (xs.head? == some true)))) := by
          rw [hmap, show xs.tail.length + 2 = (xs.tail.length + 1) + 1 by omega,
            Function.iterate_succ_apply]
          change (flip bind headTrueTM.step)^[xs.tail.length + 1]
            (headTrueTM.step (initList headTrueTM xs)) = _
          rw [hinit]
          exact headTrueTM_drain (xs.head? == some true) false xs.tail
        refine ⟨⟨xs.tail.length + 2, hrun⟩, ?_⟩
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, id_eq]
        have htl : xs.tail.length ≤ xs.length := by cases xs <;> simp
        omega }⟩⟩
  exact ⟨languageToPromise L, inP_to_inQMA L hInP,
    ⟨[true], rfl⟩, ⟨[false], by simp [languageToPromise, L]⟩⟩

/-! ## 2. Classical Karp Reduction Hierarchy (`Karp → Quantum`) and `P = QMA` Collapse Guard -/

/-- Polynomial-time many-one reduction between promise problems (`Goldreich 2006`; `KSV02`). -/
def PromisePolyTimeReducible {αΓ βΓ : Type}
    (P₁ : PromiseProblem (List αΓ)) (P₂ : PromiseProblem (List βΓ)) : Prop :=
  ∃ f : List αΓ → List βΓ,
    (∀ x ∈ P₁.yes, f x ∈ P₂.yes) ∧
    (∀ x ∈ P₁.no, f x ∈ P₂.no) ∧
    Nonempty (TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) f)

theorem PromisePolyTimeReducible.trans {αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {P₁ : PromiseProblem (List αΓ)} {P₂ : PromiseProblem (List βΓ)}
    {P₃ : PromiseProblem (List γΓ)}
    (h₁ : PromisePolyTimeReducible P₁ P₂) (h₂ : PromisePolyTimeReducible P₂ P₃) :
    PromisePolyTimeReducible P₁ P₃ := by
  rcases h₁ with ⟨f, hy₁, hn₁, ⟨hf⟩⟩
  rcases h₂ with ⟨g, hy₂, hn₂, ⟨hg⟩⟩
  exact ⟨g ∘ f, fun x hx => hy₂ (f x) (hy₁ x hx), fun x hx => hn₂ (f x) (hn₁ x hx),
    ⟨compComputableInPolyTime hf hg⟩⟩

/-- On total languages, `PromisePolyTimeReducible` agrees identically with `PolyTimeReducible`. -/
theorem promisePolyTimeReducible_iff_polyTimeReducible {αΓ βΓ : Type}
    (L₁ : Language αΓ) (L₂ : Language βΓ) :
    PromisePolyTimeReducible (languageToPromise L₁) (languageToPromise L₂) ↔
      PolyTimeReducible L₁ L₂ := by
  constructor
  · rintro ⟨f, hy, hn, htm⟩
    refine ⟨f, fun x => ⟨hy x, fun hfx => ?_⟩, htm⟩
    by_contra hx; exact hn x hx hfx
  · rintro ⟨f, hiff, htm⟩
    exact ⟨f, fun x hx => (hiff x).mp hx, fun x hx hfx => hx ((hiff x).mpr hfx), htm⟩

/-- `QMA`-hardness under classical polynomial-time many-one (Karp) promise reductions. -/
def QMAHardKarp {βΓ : Type} (Q : PromiseProblem (List βΓ)) : Prop :=
  ∀ P : PromiseProblem (List Bool), InQMA P → PromisePolyTimeReducible P Q

/-- **Classical-Karp Strengthening of the Quantum PCP Conjecture**:
There exist fixed `k ≥ 1`, fixed finite local dimension `d ≥ 2`, and constants `0 ≤ a < b ≤ 1`
such that `LocalHamiltonianPromise d k a b` is `QMA`-hard under classical polynomial-time many-one
(`Karp`) promise reductions. -/
def QuantumPCPConjecture_Karp : Prop :=
  ∃ (k d : ℕ) (a b : ℝ) (hd : 2 ≤ d) (hab : a < b),
    1 ≤ k ∧ 0 ≤ a ∧ b ≤ 1 ∧
    QMAHardKarp (LocalHamiltonianPromise d k a b hd hab)

/-- Self-delimiting 3-bit code of `LHSym` (`110` and `111` reserved as end-of-output / ancilla
padding). -/
def encodeLHSymBits : LHSym → List Bool
  | .bit false => [false, false, false]
  | .bit true  => [false, false, true]
  | .tick      => [false, true, false]
  | .neg       => [false, true, true]
  | .sep       => [true, false, false]
  | .termSep   => [true, false, true]

theorem decodeBitsToLHSym_flatMap (s : List LHSym) :
    decodeBitsToLHSym (s.flatMap encodeLHSymBits) = s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
      cases c with
      | bit b => cases b <;> simpa [encodeLHSymBits, decodeBitsToLHSym] using ih
      | _ => simpa [encodeLHSymBits, decodeBitsToLHSym] using ih

private lemma stepAux_pushCircuitSyms {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (q : Turing.TM2.Stmt Γ Λ σ) :
    ∀ (pref : List (Γ k)) (v : σ) (S : ∀ j, List (Γ j)),
      Turing.TM2.stepAux (pushCircuitSyms k pref q) v S =
        Turing.TM2.stepAux q v (Function.update S k (pref ++ S k))
  | [], _, S => by simp [pushCircuitSyms]
  | a :: as, v, S => by
      simp only [pushCircuitSyms]
      rw [stepAux_pushCircuitSyms k (.push k (fun _ => a) q) as v S]
      dsimp only [Turing.TM2.stepAux]
      simp [Function.update_idem]

private abbrev constBQPSampler (s : List LHSym) : BQPSamplerData :=
  { initBits := s.flatMap encodeLHSymBits
    gates := [] }

private def lhsymToInitRev (c : LHSym) : List CircuitSym :=
  ((encodeLHSymBits c).map fun b => if b then CircuitSym.opX else CircuitSym.opZ).reverse

private abbrev bqpEncStkΓ : MapStk → Type
  | .s0 => LHSym
  | .s1 => CircuitSym
  | .s2 => CircuitSym

private def bqpEncProg :
    MapStk → Turing.TM2.Stmt bqpEncStkΓ MapStk (Option LHSym × Option CircuitSym)
  | .s0 =>
      .pop .s0 (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.branch (fun v => v.1 == some (.bit false))
            (pushCircuitSyms (Γ := bqpEncStkΓ) .s1 (lhsymToInitRev (.bit false)) (.goto fun _ => .s0))
          (.branch (fun v => v.1 == some (.bit true))
            (pushCircuitSyms (Γ := bqpEncStkΓ) .s1 (lhsymToInitRev (.bit true)) (.goto fun _ => .s0))
          (.branch (fun v => v.1 == some .tick)
            (pushCircuitSyms (Γ := bqpEncStkΓ) .s1 (lhsymToInitRev .tick) (.goto fun _ => .s0))
          (.branch (fun v => v.1 == some .neg)
            (pushCircuitSyms (Γ := bqpEncStkΓ) .s1 (lhsymToInitRev .neg) (.goto fun _ => .s0))
          (.branch (fun v => v.1 == some .sep)
            (pushCircuitSyms (Γ := bqpEncStkΓ) .s1 (lhsymToInitRev .sep) (.goto fun _ => .s0))
            (pushCircuitSyms (Γ := bqpEncStkΓ) .s1 (lhsymToInitRev .termSep) (.goto fun _ => .s0)))))))
          (pushCircuitSyms (Γ := bqpEncStkΓ) .s1 [CircuitSym.stageSep] (.goto fun _ => .s1)))
  | .s1 =>
      revTransferStmt (Γ := bqpEncStkΓ) .s1 .s2 id CircuitSym.sep Prod.snd (fun v o => (v.1, o))
        .s1 .s2
  | .s2 => .load (fun _ => (none, none)) .halt

private abbrev bqpEncTM : FinTM2 where
  K := MapStk
  k₀ := .s0
  k₁ := .s2
  Γ := bqpEncStkΓ
  Λ := MapStk
  main := .s0
  σ := Option LHSym × Option CircuitSym
  initialState := (none, none)
  Γk₀Fin := inferInstance
  m := bqpEncProg

private lemma bqpEncTM_phase0 :
    ∀ (xs : List LHSym) (acc : List CircuitSym) (v : Option LHSym × Option CircuitSym),
      (flip bind bqpEncTM.step)^[xs.length + 1]
        (some ⟨some .s0, v, fun k => match k with | .s0 => xs | .s1 => acc | .s2 => []⟩) =
      some ⟨some .s1, (none, v.2),
        fun k => match k with
          | .s0 => []
          | .s1 => CircuitSym.stageSep :: ((xs.flatMap fun c => (lhsymToInitRev c).reverse).reverse ++ acc)
          | .s2 => []⟩
  | [], acc, v => by
      refine congrArg some (congrArg (Turing.TM2.Cfg.mk (some MapStk.s1) (none, v.2)) ?_)
      funext k; cases k <;> rfl
  | c :: xs, acc, v => by
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hstep : bqpEncTM.step
          ⟨some MapStk.s0, v, fun k => match k with | .s0 => c :: xs | .s1 => acc | .s2 => []⟩ =
          some ⟨some MapStk.s0, (some c, v.2),
            fun k => match k with | .s0 => xs | .s1 => lhsymToInitRev c ++ acc | .s2 => []⟩ := by
        cases c with
        | bit b =>
            cases b <;>
              (refine congrArg some (congrArg (Turing.TM2.Cfg.mk (some MapStk.s0) _) ?_)
               funext k; cases k <;> rfl)
        | _ =>
            refine congrArg some (congrArg (Turing.TM2.Cfg.mk (some MapStk.s0) _) ?_)
            funext k; cases k <;> rfl
      change (flip bind bqpEncTM.step)^[xs.length + 1]
        (bqpEncTM.step ⟨some MapStk.s0, v,
          fun k => match k with | .s0 => c :: xs | .s1 => acc | .s2 => []⟩) = _
      rw [hstep, bqpEncTM_phase0 xs (lhsymToInitRev c ++ acc) (some c, v.2)]
      simp [List.flatMap_cons, List.reverse_append, List.reverse_reverse, List.append_assoc]

private lemma flatMap_lhsymToInitRev :
    ∀ (s : List LHSym),
      (s.flatMap fun c => (lhsymToInitRev c).reverse) =
        ((s.flatMap encodeLHSymBits).map fun b => if b then CircuitSym.opX else .opZ)
  | [] => rfl
  | c :: cs => by
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, flatMap_lhsymToInitRev cs]
      simp [lhsymToInitRev]

private lemma length_flatMap_lhsymToInitRev :
    ∀ (s : List LHSym),
      (s.flatMap fun c => (lhsymToInitRev c).reverse).length = 3 * s.length
  | [] => rfl
  | c :: cs => by
      have hc : (lhsymToInitRev c).reverse.length = 3 := by
        cases c with | bit b => cases b <;> rfl | _ => rfl
      rw [List.flatMap_cons, List.length_append, hc, length_flatMap_lhsymToInitRev cs,
        List.length_cons]
      omega

private noncomputable def constBQPSampler_polyTime :
    TM2ComputableInPolyTime (id : List LHSym → List LHSym) encodeBQPSampler constBQPSampler where
  tm := bqpEncTM
  inputAlphabet := Equiv.refl LHSym
  outputAlphabet := Equiv.refl CircuitSym
  time := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
  outputsFun s := by
    let revOut : List CircuitSym :=
      CircuitSym.stageSep :: (s.flatMap fun c => (lhsymToInitRev c).reverse).reverse
    have hinit : initList bqpEncTM (List.map (Equiv.refl LHSym).invFun s) =
        ⟨some MapStk.s0, (none, none), fun k => match k with | .s0 => s | .s1 => [] | .s2 => []⟩ := by
      refine congrArg (Turing.TM2.Cfg.mk (some MapStk.s0) (none, none)) ?_
      funext k; cases k <;> simp [bqpEncTM]
    have hp0 := bqpEncTM_phase0 s [] (none, none)
    simp only [List.append_nil] at hp0
    let S1 : ∀ k : MapStk, List (bqpEncStkΓ k) :=
      fun k => match k with | .s0 => [] | .s1 => revOut | .s2 => []
    let ev0 : EvalsTo bqpEncTM.step (initList bqpEncTM (List.map (Equiv.refl LHSym).invFun s))
        (some ⟨some MapStk.s1, (none, none), S1⟩) := ⟨s.length + 1, by rw [hinit]; exact hp0⟩
    have hp1 := revTransfer_evals bqpEncProg .s1 .s2 (by decide) id CircuitSym.sep Prod.snd
      (fun v o => (v.1, o)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .s1 .s2 rfl
      revOut (none, none) S1 rfl rfl
    have hS2_empty : S1 .s2 = [] := rfl
    rw [hS2_empty, List.append_nil, List.map_id] at hp1
    let S2 := Function.update (Function.update S1 .s1 []) .s2 revOut.reverse
    let ev1 : EvalsTo bqpEncTM.step ⟨some MapStk.s1, (none, none), S1⟩
        (some ⟨some MapStk.s2, (none, none), S2⟩) := ⟨revOut.length + 1, hp1⟩
    have hrev_eq : revOut.reverse =
        List.map (Equiv.refl CircuitSym).invFun (encodeBQPSampler (constBQPSampler s)) := by
      have hmap_out : List.map (Equiv.refl CircuitSym).invFun
          (encodeBQPSampler (constBQPSampler s)) = encodeBQPSampler (constBQPSampler s) :=
        List.map_id _
      rw [hmap_out]
      simp [revOut, encodeBQPSampler, constBQPSampler, flatMap_lhsymToInitRev s]
    have hhalt : bqpEncTM.step ⟨some MapStk.s2, (none, none), S2⟩ =
        some (haltList bqpEncTM
          (List.map (Equiv.refl CircuitSym).invFun (encodeBQPSampler (constBQPSampler s)))) := by
      refine congrArg some (congrArg (Turing.TM2.Cfg.mk none (none, none)) ?_)
      funext k; cases k <;> simp [S2, S1, bqpEncTM, Function.update, hrev_eq]
    let ev2 : EvalsTo bqpEncTM.step ⟨some MapStk.s2, (none, none), S2⟩
        (some (haltList bqpEncTM
          (List.map (Equiv.refl CircuitSym).invFun (encodeBQPSampler (constBQPSampler s))))) :=
      ⟨1, hhalt⟩
    have hlen : revOut.length = 3 * s.length + 1 := by
      simp only [revOut, List.length_cons, List.length_reverse, length_flatMap_lhsymToInitRev s]
    refine ⟨evalsTo_seq (evalsTo_seq ev0 ev1) ev2, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      id_eq]
    dsimp only [evalsTo_seq, EvalsTo.trans, ev0, ev1, ev2]
    omega

private lemma constBQPSampler_outputProbIn (s : List LHSym) (T : Set (List LHSym))
    (hs : s ∈ T) : (2 : ℝ) / 3 ≤ (constBQPSampler s).outputProbIn T := by
  classical
  unfold BQPSamplerData.outputProbIn
  dsimp only [constBQPSampler]
  have hid : evalUnivCircuit ([] : List (UnivGate (s.flatMap encodeLHSymBits).length)) *ᵥ
      (constBQPSampler s).initVec = (constBQPSampler s).initVec := by
    simp [evalUnivCircuit]
  rw [hid]
  let y₀ : QubitBasis (s.flatMap encodeLHSymBits).length := (s.flatMap encodeLHSymBits).get
  have hdec : (constBQPSampler s).decodeOutcome y₀ = s := by
    unfold BQPSamplerData.decodeOutcome
    have hofFn : List.ofFn y₀ = s.flatMap encodeLHSymBits := List.ofFn_get _
    rw [hofFn]
    exact decodeBitsToLHSym_flatMap s
  have hsingle : (1 : ℝ) ≤ ∑ y : QubitBasis (s.flatMap encodeLHSymBits).length,
      if (constBQPSampler s).decodeOutcome y ∈ T then ‖(constBQPSampler s).initVec y‖ ^ 2 else 0 := by
    have hval : (if (constBQPSampler s).decodeOutcome y₀ ∈ T then
        ‖(constBQPSampler s).initVec y₀‖ ^ 2 else 0) = 1 := by
      simp [hdec, hs, BQPSamplerData.initVec, y₀]
    linarith [Finset.single_le_sum
      (f := fun y : QubitBasis (s.flatMap encodeLHSymBits).length =>
        if (constBQPSampler s).decodeOutcome y ∈ T then ‖(constBQPSampler s).initVec y‖ ^ 2 else 0)
      (fun y _ => by split_ifs <;> positivity) (Finset.mem_univ y₀)]
  linarith

/-- Every classical polynomial-time Karp promise reduction is a valid uniform quantum
polynomial-time (`BQP`) promise reduction. -/
theorem PromisePolyTimeReducible.toQuantum
    {P : PromiseProblem (List Bool)} {Q : PromiseProblem (List LHSym)}
    (h : PromisePolyTimeReducible P Q) : QuantumPolyTimeReducible P Q := by
  rcases h with ⟨f, hy, hn, ⟨hf⟩⟩
  exact ⟨constBQPSampler ∘ f, ⟨compComputableInPolyTime hf constBQPSampler_polyTime⟩,
    fun x hx => constBQPSampler_outputProbIn (f x) Q.yes (hy x hx),
    fun x hx => constBQPSampler_outputProbIn (f x) Q.no (hn x hx)⟩

/-- `QuantumPCPConjecture_Karp` strictly implies `Claim.QuantumPCPConjecture` (`AAV13` Conjecture 1.3). -/
theorem quantumPCPConjecture_of_karp (h : QuantumPCPConjecture_Karp) : Claim.QuantumPCPConjecture := by
  rcases h with ⟨k, d, a, b, hd, hab, hk, ha, hb, hhard⟩
  exact ⟨k, d, a, b, hd, hab, hk, ha, hb, fun P hP => (hhard P hP).toQuantum⟩

/-- Polynomial-time decidable promise problems (`Promise-P`). -/
def PromiseInP {αΓ : Type} (P : PromiseProblem (List αΓ)) : Prop :=
  ∃ f : List αΓ → Bool,
    (∀ x ∈ P.yes, f x = true) ∧
    (∀ x ∈ P.no, f x = false) ∧
    Nonempty (TM2ComputableInPolyTime (id : List αΓ → List αΓ) encodeBool f)

private abbrev boolLHΓ : Bool → Type
  | false => Bool
  | true => LHSym

private abbrev boolLHTM (sYes sNo : List LHSym) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := boolLHΓ
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstance
  m := fun _ =>
    .pop false (fun _ o => o == some true)
      (.branch id
        (pushCircuitSyms (Γ := boolLHΓ) true sYes (.load (fun _ => false) .halt))
        (pushCircuitSyms (Γ := boolLHΓ) true sNo (.load (fun _ => false) .halt)))

private noncomputable def boolToLH_polyTime (sYes sNo : List LHSym) :
    TM2ComputableInPolyTime encodeBool (id : List LHSym → List LHSym)
      (fun b : Bool => if b then sYes else sNo) where
  tm := boolLHTM sYes sNo
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl LHSym
  time := Polynomial.C 1
  outputsFun b := by
    refine ⟨⟨1, ?_⟩, by simp⟩
    cases b
    · change some (Turing.TM2.stepAux
        (pushCircuitSyms (Γ := boolLHΓ) true sNo (.load (fun _ => false) .halt)) false _) = _
      rw [stepAux_pushCircuitSyms]
      refine congrArg some (congrArg (Turing.TM2.Cfg.mk none false) ?_)
      funext k; cases k <;> simp [boolLHTM, Function.update, encodeBool, pure]
    · change some (Turing.TM2.stepAux
        (pushCircuitSyms (Γ := boolLHΓ) true sYes (.load (fun _ => false) .halt)) true _) = _
      rw [stepAux_pushCircuitSyms]
      refine congrArg some (congrArg (Turing.TM2.Cfg.mk none false) ?_)
      funext k; cases k <;> simp [boolLHTM, Function.update, encodeBool, pure]

/-- Collapse guard: if every problem in `InQMA` were decidable in `PromiseInP`, then
`QuantumPCPConjecture_Karp` (and hence `Claim.QuantumPCPConjecture`) would hold immediately. -/
theorem promiseP_eq_inQMA_implies_quantumPCP_karp
    (hCollapse : ∀ P : PromiseProblem (List Bool), InQMA P → PromiseInP P) :
    QuantumPCPConjecture_Karp := by
  obtain ⟨⟨I, _, hI⟩, ⟨J, _, hJ⟩⟩ :=
    localHamiltonianPromise_yes_no_nonempty 2 1 0 1 le_rfl zero_lt_one le_rfl le_rfl 1 le_rfl
  refine ⟨1, 2, 0, 1, le_rfl, zero_lt_one, le_rfl, le_rfl, le_rfl, fun P hP => ?_⟩
  rcases hCollapse P hP with ⟨f, hy, hn, ⟨hf⟩⟩
  refine ⟨(fun b : Bool => if b then encodeLHInstance 2 I else encodeLHInstance 2 J) ∘ f,
    fun x hx => ?_, fun x hx => ?_,
    ⟨compComputableInPolyTime hf (boolToLH_polyTime (encodeLHInstance 2 I) (encodeLHInstance 2 J))⟩⟩
  · simp only [Function.comp_apply, hy x hx, ↓reduceIte]; exact hI
  · simp only [Function.comp_apply, hn x hx, Bool.false_eq_true, ↓reduceIte]; exact hJ

/-! ## 3. `PromiseInNP` and Classical-Witness Refutation / Collapse Bridges -/

/-- A promise problem `P : PromiseProblem (List αΓ)` lies in `Promise-NP` if there exist a
polynomial witness-length bound `p` and a polynomial-time verifier `V` accepting at least one
bounded-length witness on every `x ∈ P.yes` and rejecting every witness on `x ∈ P.no`. -/
def PromiseInNP {αΓ : Type} (P : PromiseProblem (List αΓ)) : Prop :=
  ∃ (p : Polynomial ℕ) (V : List αΓ × List Bool → Bool),
    (∀ x ∈ P.yes, ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true) ∧
    (∀ x ∈ P.no, ∀ w : List Bool, V (x, w) = false) ∧
    Nonempty (TM2ComputableInPolyTime
      (encodingProd (encodingList αΓ) (encodingList Bool)).encode encodeBool V)

/-- Every `Promise-P` problem lies in `Promise-NP` (with empty witness bound `0`). -/
theorem PromiseInP.to_promiseInNP {αΓ : Type} [Fintype αΓ] [Inhabited αΓ]
    {P : PromiseProblem (List αΓ)} (hP : PromiseInP P) : PromiseInNP P := by
  rcases hP with ⟨f, hy, hn, ⟨hf_tm⟩⟩
  have hfst := finStackReencode (eb₂ := (id : List αΓ → List αΓ))
    (f₂ := fun p : List αΓ × List Bool => p.1)
    (fstFinStackTM2 (αΓ := αΓ) (βΓ := Bool))
    (encodingProd (encodingList αΓ) (encodingList Bool)).encode
    (fun _ => rfl)
    (fun p => by
      simp [encodingProd, encodingList, List.filterMap_append, List.filterMap_map])
  let hComp := compFinStackTM2 hfst (finStackOfTM2 hf_tm)
  refine ⟨Polynomial.C 0, fun p => f p.1, ?_, ?_, ⟨hComp.toTM2⟩⟩
  · intro x hx
    exact ⟨[], by simp, hy x hx⟩
  · intro x hx _
    exact hn x hx

/-- On total binary languages, `PromiseInNP (languageToPromise L)` is equivalent to `InNP L`. -/
theorem promiseInNP_language_iff_inNP (L : Language Bool) :
    PromiseInNP (languageToPromise L) ↔ InNP L := by
  constructor
  · rintro ⟨p, V, hy, hn, ⟨hV_tm⟩⟩
    refine ⟨p, V, fun x => ⟨fun hx => hy x hx, ?_⟩, ⟨hV_tm⟩⟩
    rintro ⟨w, _, hvw⟩
    by_contra hx
    have hfalse := hn x hx w
    rw [hfalse] at hvw
    cases hvw
  · rintro ⟨q, V, hV_iff, ⟨hV_tm⟩⟩
    let hHorner := hornerPolyCarryFinStackTM2 q
    let hHorner' := finStackReencode
      (eb₂ := fun p : List Bool × List Bool =>
        encodeTri p.1 p.2 (List.replicate (q.eval p.1.length) false))
      (f₂ := fun p : List Bool × List Bool => p)
      hHorner id (fun _ => rfl) (fun _ => rfl)
    let hCmp := finStackReencode
      (eb₂ := optPairEnc (αΓ := Bool))
      (f₂ := fun p : List Bool × List Bool =>
        if p.2.length ≤ q.eval p.1.length then some p else none)
      cmpLenTagFinStackTM2
      (fun p : List Bool × List Bool =>
        encodeTri p.1 p.2 (List.replicate (q.eval p.1.length) false))
      (fun _ => rfl)
      (fun p => by
        simp only [cmpLenTagFn, encodeTri, List.filterMap_append, List.filterMap_map,
          Function.comp_def, List.length_replicate, List.filterMap_some,
          List.filterMap_none, List.append_nil, List.nil_append]
        by_cases hw : p.2.length ≤ q.eval p.1.length
        · simp [hw, optPairEnc, encodingProd, encodingList, List.map_append, List.map_map,
            Function.comp_def]
        · simp [hw, optPairEnc])
    let hGuard := guardOptFinStackTM2 (finStackOfTM2 hV_tm)
    let hChain := compFinStackTM2 (compFinStackTM2 hHorner' hCmp) hGuard
    refine ⟨q, _, ?_, ?_, ⟨hChain.toTM2⟩⟩
    · intro x hx
      obtain ⟨w, hw, hvw⟩ := (hV_iff x).mp hx
      exact ⟨w, hw, by simp [Function.comp_def, hw, hvw]⟩
    · intro x hx w
      simp only [Function.comp_def]
      by_cases hw : w.length ≤ q.eval x.length
      · simp only [hw, ↓reduceIte]
        cases hv : V (x, w)
        · rfl
        · exact False.elim (hx ((hV_iff x).mpr ⟨w, hw, hv⟩))
      · simp [hw]

/-- `PromiseInNP` is closed under polynomial-time many-one promise reductions across arbitrary
finite alphabets (`P₁ ≤_p P₂` and `P₂ ∈ Promise-NP` imply `P₁ ∈ Promise-NP`). -/
theorem PromiseInNP.of_reducible {αΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    {P₁ : PromiseProblem (List αΓ)} {P₂ : PromiseProblem (List βΓ)}
    (hred : PromisePolyTimeReducible P₁ P₂) (hNP : PromiseInNP P₂) : PromiseInNP P₁ := by
  rcases hred with ⟨f, hy, hn, ⟨hf_tm⟩⟩
  rcases hNP with ⟨q, V, hV_yes, hV_no, ⟨hV_tm⟩⟩
  let hMap := mapFstFinStackTM2 (finStackOfTM2 hf_tm)
  let hComp := compFinStackTM2 hMap (finStackOfTM2 hV_tm)
  let p₁ : Polynomial ℕ := q.comp (outLenPoly hf_tm)
  refine ⟨p₁, fun p => V (f p.1, p.2), ?_, ?_, ⟨hComp.toTM2⟩⟩
  · intro x hx
    obtain ⟨w, hw, hvw⟩ := hV_yes (f x) (hy x hx)
    have hfx_le : (f x).length ≤ (outLenPoly hf_tm).eval x.length := by
      simpa using tm2ComputableInPolyTime_output_length_le hf_tm x
    refine ⟨w, le_trans hw ?_, hvw⟩
    simp only [p₁, Polynomial.eval_comp]
    exact poly_eval_mono q hfx_le
  · intro x hx w
    exact hV_no (f x) (hn x hx) w

/-- Hypothesis that every constant-promise-gap `(k, d)`-local Hamiltonian problem admits classical
`Promise-NP` verification. -/
def AllConstantGapLHInNP : Prop :=
  ∀ (k d : ℕ) (a b : ℝ) (hd : 2 ≤ d) (hab : a < b),
    1 ≤ k → 0 ≤ a → b ≤ 1 → PromiseInNP (LocalHamiltonianPromise d k a b hd hab)

/-- Refutation / complexity-collapse bridge: if every constant-gap `(k, d)`-local Hamiltonian
problem lies in `PromiseInNP`, then `QuantumPCPConjecture_Karp` collapses all of `InQMA` into
`PromiseInNP`. -/
theorem constantGapLH_in_NP_collapses_QMA_karp
    (hLH : AllConstantGapLHInNP) (hPCP : QuantumPCPConjecture_Karp) :
    ∀ P : PromiseProblem (List Bool), InQMA P → PromiseInNP P := by
  rcases hPCP with ⟨k, d, a, b, hd, hab, hk, ha, hb, hhard⟩
  intro P hP
  exact PromiseInNP.of_reducible (hhard P hP) (hLH k d a b hd hab hk ha hb)

/-- Language-level `QMA ⊆ NP` collapse under `AllConstantGapLHInNP` and `QuantumPCPConjecture_Karp`. -/
theorem constantGapLH_in_NP_collapses_QMA_languages
    (hLH : AllConstantGapLHInNP) (hPCP : QuantumPCPConjecture_Karp) :
    ∀ L : Language Bool, InQMA (languageToPromise L) → InNP L := by
  intro L hL
  exact (promiseInNP_language_iff_inNP L).mp (constantGapLH_in_NP_collapses_QMA_karp hLH hPCP _ hL)

/-- Computational-basis bitstring `c : QubitBasis D.n` vanishes on the leading `D.ancillaCount`
clean ancilla wires of `D : QMAVerifierData`. -/
def QMAVerifierData.IsClassicalWitness (D : QMAVerifierData) (c : QubitBasis D.n) : Prop :=
  ∀ j : Fin D.n, j.val < D.ancillaCount → c j = false

/-- Unit computational-basis state vector `|c⟩` associated with classical witness `c`. -/
def QMAVerifierData.classicalWitnessVec (D : QMAVerifierData) (c : QubitBasis D.n) :
    QubitBasis D.n → ℂ :=
  fun x => if x = c then 1 else 0

theorem classicalWitnessVec_allowed (D : QMAVerifierData) {c : QubitBasis D.n}
    (hc : D.IsClassicalWitness c) : D.IsAllowedWitness (D.classicalWitnessVec c) := by
  intro x ⟨j, hj, hxj⟩
  simp only [QMAVerifierData.classicalWitnessVec, ite_eq_right_iff]
  intro hxc; subst hxc
  have hfalse := hc j hj
  rw [hfalse] at hxj; cases hxj

theorem classicalWitnessVec_normSq (D : QMAVerifierData) (c : QubitBasis D.n) :
    Kitaev.vectorNormSq (D.classicalWitnessVec c) = 1 := by
  unfold Kitaev.vectorNormSq QMAVerifierData.classicalWitnessVec
  rw [Finset.sum_eq_single c]
  · simp
  · intro x _ hne; simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ c))

/-- Uniform `Promise-QCMA` (`completeness ≥ 2/3`, `soundness ≤ 1/3` over classical computational-
basis witnesses fed into a polynomial-time generated universal quantum verifier circuit `D`). -/
def PromiseInQCMA {αΓ : Type} (P : PromiseProblem (List αΓ)) : Prop :=
  ∃ (pN pGates : Polynomial ℕ) (gen : List αΓ → QMAVerifierData),
    Nonempty (TM2ComputableInPolyTime (id : List αΓ → List αΓ) encodeQMAVerifier gen) ∧
    (∀ x : List αΓ,
      (gen x).n ≤ pN.eval x.length ∧ (gen x).gates.length ≤ pGates.eval x.length) ∧
    (∀ x ∈ P.yes, ∃ c : QubitBasis (gen x).n,
      (gen x).IsClassicalWitness c ∧
      (2 : ℝ) / 3 ≤ (gen x).acceptProb ((gen x).classicalWitnessVec c)) ∧
    (∀ x ∈ P.no, ∀ c : QubitBasis (gen x).n,
      (gen x).IsClassicalWitness c →
      (gen x).acceptProb ((gen x).classicalWitnessVec c) ≤ (1 : ℝ) / 3)

/-- `PromiseInQCMA` is closed under polynomial-time many-one promise reductions across arbitrary
finite alphabets (`P₁ ≤_p P₂` and `P₂ ∈ Promise-QCMA` imply `P₁ ∈ Promise-QCMA`). -/
theorem PromiseInQCMA.of_reducible {αΓ βΓ : Type}
    [Fintype αΓ] [Inhabited αΓ] [Fintype βΓ] [Inhabited βΓ]
    {P₁ : PromiseProblem (List αΓ)} {P₂ : PromiseProblem (List βΓ)}
    (hred : PromisePolyTimeReducible P₁ P₂) (hQCMA : PromiseInQCMA P₂) :
    PromiseInQCMA P₁ := by
  rcases hred with ⟨f, hy, hn, ⟨hf_tm⟩⟩
  rcases hQCMA with ⟨pN, pGates, gen, ⟨hgen_tm⟩, hBounds, hYes, hNo⟩
  refine ⟨pN.comp (outLenPoly hf_tm), pGates.comp (outLenPoly hf_tm), gen ∘ f,
    ⟨compComputableInPolyTime hf_tm hgen_tm⟩, ?_, ?_, ?_⟩
  · intro x
    have hfx : (f x).length ≤ (outLenPoly hf_tm).eval x.length := by
      simpa using tm2ComputableInPolyTime_output_length_le hf_tm x
    obtain ⟨h1, h2⟩ := hBounds (f x)
    simp only [Function.comp_apply, Polynomial.eval_comp]
    exact ⟨le_trans h1 (poly_eval_mono pN hfx), le_trans h2 (poly_eval_mono pGates hfx)⟩
  · intro x hx
    exact hYes (f x) (hy x hx)
  · intro x hx
    exact hNo (f x) (hn x hx)

/-- Hypothesis that every constant-promise-gap `(k, d)`-local Hamiltonian problem admits a
classical-witness quantum verifier (`Promise-QCMA`, e.g. polynomial-size state-preparation
circuit witnesses). -/
def AllConstantGapLHInQCMA : Prop :=
  ∀ (k d : ℕ) (a b : ℝ) (hd : 2 ≤ d) (hab : a < b),
    1 ≤ k → 0 ≤ a → b ≤ 1 → PromiseInQCMA (LocalHamiltonianPromise d k a b hd hab)

/-- Refutation / complexity-collapse bridge: if every constant-gap `(k, d)`-local Hamiltonian
problem lies in `PromiseInQCMA`, then `QuantumPCPConjecture_Karp` collapses all of `InQMA` into
`PromiseInQCMA`. -/
theorem constantGapLH_in_QCMA_collapses_QMA_karp
    (hLH : AllConstantGapLHInQCMA) (hPCP : QuantumPCPConjecture_Karp) :
    ∀ P : PromiseProblem (List Bool), InQMA P → PromiseInQCMA P := by
  rcases hPCP with ⟨k, d, a, b, hd, hab, hk, ha, hb, hhard⟩
  intro P hP
  exact PromiseInQCMA.of_reducible (hhard P hP) (hLH k d a b hd hab hk ha hb)

/-! ## 4. Uniform Inverse-Polynomial-Gap Baseline and Gap-Amplification Bridges -/

/-- Uniform `k`-local Hamiltonian instance carrying its own rational promise thresholds `(a, b)`
inside the serialized input string. -/
structure ThresholdLHData (d : ℕ) where
  a : ℚ
  b : ℚ
  lh : LocalHamiltonianData d

/-- Lossless serialization of `ThresholdLHData d` over `LHSym`. -/
def encodeThresholdLH (d : ℕ) (T : ThresholdLHData d) : List LHSym :=
  encodeRat T.a ++ encodeRat T.b ++ encodeLHInstance d T.lh

theorem encodeThresholdLH_injective (d : ℕ) : Function.Injective (encodeThresholdLH d) := by
  rintro ⟨a₁, b₁, lh₁⟩ ⟨a₂, b₂, lh₂⟩ h
  dsimp only [encodeThresholdLH] at h
  simp only [List.append_assoc] at h
  obtain ⟨ha, h1⟩ := encodeRat_append_inj h
  obtain ⟨hb, h2⟩ := encodeRat_append_inj h1
  subst ha hb
  exact congrArg (ThresholdLHData.mk a₁ b₁) (encodeLHInstance_injective d h2)

/-- Uniform `k`-local Hamiltonian promise problem with inverse-polynomial promise gap
`b - a ≥ 1 / (pGap(n) + 1)` and serialized rational thresholds `(a, b)`. -/
def ThresholdLHPromise (d k : ℕ) (pGap : Polynomial ℕ) (_hd : 2 ≤ d) :
    PromiseProblem (List LHSym) where
  yes := { s | ∃ T : ThresholdLHData d,
    encodeThresholdLH d T = s ∧ 0 ≤ (T.a : ℝ) ∧ (T.b : ℝ) ≤ 1 ∧
    1 / (((pGap.eval T.lh.n : ℕ) : ℝ) + 1) ≤ (T.b : ℝ) - (T.a : ℝ) ∧
    T.lh.IsValid k ∧ HasGroundEnergyAtMost T.lh.hamiltonian (T.a : ℝ) }
  no := { s | ∃ T : ThresholdLHData d,
    encodeThresholdLH d T = s ∧ 0 ≤ (T.a : ℝ) ∧ (T.b : ℝ) ≤ 1 ∧
    1 / (((pGap.eval T.lh.n : ℕ) : ℝ) + 1) ≤ (T.b : ℝ) - (T.a : ℝ) ∧
    T.lh.IsValid k ∧ HasGroundEnergyAtLeast T.lh.hamiltonian (T.b : ℝ) }
  disjoint := by
    rw [Set.disjoint_left]
    rintro s ⟨T₁, h₁, _, _, hgap, _, hyes⟩ ⟨T₂, h₂, _, _, _, _, hno⟩
    have hEq : T₁ = T₂ := encodeThresholdLH_injective d (h₁.trans h₂.symm)
    subst hEq
    have hpos : (0 : ℝ) < 1 / (((pGap.eval T₁.lh.n : ℕ) : ℝ) + 1) := by positivity
    exact not_groundEnergyAtMost_and_atLeast T₁.lh.hamiltonian (by linarith) ⟨hyes, hno⟩

private def prependProg (pref : List LHSym) :
    MapStk → Turing.TM2.Stmt (mapStkΓ LHSym LHSym) MapStk (Option LHSym)
  | .s0 => revTransferStmt (Γ := mapStkΓ LHSym LHSym) .s0 .s1 id .sep id (fun _ o => o) .s0 .s1
  | .s1 => revTransferStmt (Γ := mapStkΓ LHSym LHSym) .s1 .s2 id .sep id (fun _ o => o) .s1 .s2
  | .s2 => pushCircuitSyms (Γ := mapStkΓ LHSym LHSym) .s2 pref (.load (fun _ => none) .halt)

private abbrev prependTM (pref : List LHSym) : FinTM2 where
  K := MapStk
  k₀ := .s0
  k₁ := .s2
  Γ := mapStkΓ LHSym LHSym
  Λ := MapStk
  main := .s0
  σ := Option LHSym
  initialState := none
  Γk₀Fin := inferInstance
  m := prependProg pref

private noncomputable def prependLHSym_polyTime (pref : List LHSym) :
    TM2ComputableInPolyTime (id : List LHSym → List LHSym) (id : List LHSym → List LHSym)
      (fun xs => pref ++ xs) where
  tm := prependTM pref
  inputAlphabet := Equiv.refl LHSym
  outputAlphabet := Equiv.refl LHSym
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun xs := by
    let prog := prependProg pref
    have hin0 : List.map (Equiv.refl LHSym).invFun xs = xs := List.map_id xs
    have hout0 : List.map (Equiv.refl LHSym).invFun (pref ++ xs) = pref ++ xs := List.map_id _
    have h0_stk : (initList (prependTM pref) (List.map (Equiv.refl LHSym).invFun xs)).stk .s0 = xs :=
      (initList_stk_eq (prependTM pref) _).trans hin0
    have hp1 := revTransfer_evals prog .s0 .s1 (by decide) id .sep id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .s0 .s1 rfl
      xs none (initList (prependTM pref) (List.map (Equiv.refl LHSym).invFun xs)).stk rfl h0_stk
    have h1_empty : (initList (prependTM pref) (List.map (Equiv.refl LHSym).invFun xs)).stk .s1 = [] := rfl
    rw [h1_empty, List.append_nil, List.map_id] at hp1
    let S1 := Function.update
      (Function.update (initList (prependTM pref) (List.map (Equiv.refl LHSym).invFun xs)).stk .s0 [])
      .s1 xs.reverse
    have hp2 := revTransfer_evals prog .s1 .s2 (by decide) id .sep id (fun _ o => o)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .s1 .s2 rfl
      xs.reverse none S1 rfl (Function.update_self ..)
    have h2_empty : S1 .s2 = [] := rfl
    rw [h2_empty, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp2
    let S2 := Function.update (Function.update S1 .s1 []) .s2 xs
    let ev1 : EvalsTo (prependTM pref).step
        (initList (prependTM pref) (List.map (Equiv.refl LHSym).invFun xs))
        (some ⟨some .s1, none, S1⟩) := ⟨xs.length + 1, hp1⟩
    let ev2 : EvalsTo (prependTM pref).step ⟨some .s1, none, S1⟩
        (some ⟨some .s2, none, S2⟩) := ⟨xs.length + 1, hp2⟩
    have hhalt : (prependTM pref).step ⟨some .s2, none, S2⟩ =
        some (haltList (prependTM pref) (List.map (Equiv.refl LHSym).invFun (pref ++ xs))) := by
      change some (Turing.TM2.stepAux
        (pushCircuitSyms (Γ := mapStkΓ LHSym LHSym) .s2 pref (.load (fun _ => none) .halt))
        none S2) = _
      rw [stepAux_pushCircuitSyms]
      refine congrArg some (congrArg (Turing.TM2.Cfg.mk none none) ?_)
      funext k; cases k <;> simp [S2, S1, prependTM, Function.update]
    let ev3 : EvalsTo (prependTM pref).step ⟨some .s2, none, S2⟩
        (some (haltList (prependTM pref) (List.map (Equiv.refl LHSym).invFun (pref ++ xs)))) :=
      ⟨1, hhalt⟩
    refine ⟨evalsTo_seq (evalsTo_seq ev1 ev2) ev3, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      id_eq]
    dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]
    omega

/-- Uniform reduction from fixed-rational-threshold `LocalHamiltonianPromise` to the input-encoded
inverse-polynomial-gap problem `ThresholdLHPromise`. -/
theorem localHamiltonianPromise_reduces_to_thresholdLH
    (d k : ℕ) (a b : ℚ) (hd : 2 ≤ d) (hab : (a : ℝ) < (b : ℝ))
    (ha : 0 ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 1) :
    PromisePolyTimeReducible
      (LocalHamiltonianPromise d k (a : ℝ) (b : ℝ) hd hab)
      (ThresholdLHPromise d k (Polynomial.C (Nat.ceil (1 / ((b : ℝ) - (a : ℝ))))) hd) := by
  have hgap_bound : ∀ n : ℕ,
      1 / (((Polynomial.eval n (Polynomial.C (Nat.ceil (1 / ((b : ℝ) - (a : ℝ))))) : ℕ) : ℝ) + 1) ≤
        (b : ℝ) - (a : ℝ) := by
    intro n
    simp only [Polynomial.eval_C]
    have hgap : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab
    have hceil : 1 / ((b : ℝ) - (a : ℝ)) ≤ (Nat.ceil (1 / ((b : ℝ) - (a : ℝ))) : ℝ) :=
      Nat.le_ceil _
    have hpos : (0 : ℝ) < (Nat.ceil (1 / ((b : ℝ) - (a : ℝ))) : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    have hmul : 1 ≤ ((b : ℝ) - (a : ℝ)) * (Nat.ceil (1 / ((b : ℝ) - (a : ℝ))) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hceil hgap.le
      rwa [mul_one_div_cancel hgap.ne'] at h1
    nlinarith
  refine ⟨fun s => (encodeRat a ++ encodeRat b) ++ s, ?_, ?_,
    ⟨prependLHSym_polyTime (encodeRat a ++ encodeRat b)⟩⟩
  · rintro s ⟨I, rfl, hval, hyes⟩
    exact ⟨⟨a, b, I⟩, by simp [encodeThresholdLH, List.append_assoc],
      ha, hb, hgap_bound I.n, hval, hyes⟩
  · rintro s ⟨I, rfl, hval, hno⟩
    exact ⟨⟨a, b, I⟩, by simp [encodeThresholdLH, List.append_assoc],
      ha, hb, hgap_bound I.n, hval, hno⟩

/-- Affirmative Karp bridge: combining `QMAHardKarp` of `ThresholdLHPromise d₀ k₀ pGap hd₀` with a
polynomial-time gap-amplification reduction to a constant-gap `LocalHamiltonianPromise` proves
`QuantumPCPConjecture_Karp`. -/
theorem quantumPCPConjecture_karp_of_thresholdLH_reduction
    {d₀ k₀ : ℕ} {pGap : Polynomial ℕ} {hd₀ : 2 ≤ d₀}
    (hBase : QMAHardKarp (ThresholdLHPromise d₀ k₀ pGap hd₀))
    {k d : ℕ} {a b : ℝ} {hd : 2 ≤ d} {hab : a < b}
    (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hAmp : PromisePolyTimeReducible
      (ThresholdLHPromise d₀ k₀ pGap hd₀)
      (LocalHamiltonianPromise d k a b hd hab)) :
    QuantumPCPConjecture_Karp :=
  ⟨k, d, a, b, hd, hab, hk, ha, hb, fun P hP => (hBase P hP).trans hAmp⟩

/-- Affirmative `AAV13` Conjecture 1.3 bridge directly concluding `Claim.QuantumPCPConjecture`. -/
theorem quantumPCPConjecture_of_thresholdLH_reduction
    {d₀ k₀ : ℕ} {pGap : Polynomial ℕ} {hd₀ : 2 ≤ d₀}
    (hBase : QMAHardKarp (ThresholdLHPromise d₀ k₀ pGap hd₀))
    {k d : ℕ} {a b : ℝ} {hd : 2 ≤ d} {hab : a < b}
    (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hAmp : PromisePolyTimeReducible
      (ThresholdLHPromise d₀ k₀ pGap hd₀)
      (LocalHamiltonianPromise d k a b hd hab)) :
    Claim.QuantumPCPConjecture :=
  quantumPCPConjecture_of_karp
    (quantumPCPConjecture_karp_of_thresholdLH_reduction hBase hk ha hb hAmp)

/-! ## 5. Machine-Checked Finite-Dimensional Structural Obstructions -/

/-- Tensor product of coordinate vectors `(ξ ⊗ᵥ χ) (a, b) = ξ a * χ b`. -/
def kronVec {α β : Type*} (ξ : α → ℂ) (χ : β → ℂ) : α × β → ℂ :=
  fun p => ξ p.1 * χ p.2

theorem kroneckerMap_mulVec_kronVec {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₂] [Fintype β₂]
    (A : Matrix α₁ α₂ ℂ) (B : Matrix β₁ β₂ ℂ) (ξ : α₂ → ℂ) (χ : β₂ → ℂ) :
    (A ⊗ₖ B) *ᵥ kronVec ξ χ = kronVec (A *ᵥ ξ) (B *ᵥ χ) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, kronVec,
    Fintype.sum_prod_type]
  calc
    ∑ a : α₂, ∑ b : β₂, A i a * B j b * (ξ a * χ b)
      = ∑ a : α₂, (A i a * ξ a) * ∑ b : β₂, B j b * χ b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = (∑ a : α₂, A i a * ξ a) * (∑ b : β₂, B j b * χ b) := by
          rw [← Finset.sum_mul]

theorem overlap_kronVec {α β : Type*} [Fintype α] [Fintype β]
    (ξ₁ ξ₂ : α → ℂ) (χ₁ χ₂ : β → ℂ) :
    Kitaev.overlap (kronVec ξ₁ χ₁) (kronVec ξ₂ χ₂) =
      Kitaev.overlap ξ₁ ξ₂ * Kitaev.overlap χ₁ χ₂ := by
  simp only [Kitaev.overlap, dotProduct, kronVec, Pi.star_apply, star_mul',
    Fintype.sum_prod_type]
  calc
    ∑ a : α, ∑ b : β, (star (ξ₁ a) * star (χ₁ b)) * (ξ₂ a * χ₂ b)
      = ∑ a : α, (star (ξ₁ a) * ξ₂ a) * ∑ b : β, star (χ₁ b) * χ₂ b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = (∑ a : α, star (ξ₁ a) * ξ₂ a) * (∑ b : β, star (χ₁ b) * χ₂ b) := by
          rw [← Finset.sum_mul]

theorem overlap_self_eq_vectorNormSq {ι : Type*} [Fintype ι] (ξ : ι → ℂ) :
    Kitaev.overlap ξ ξ = (Kitaev.vectorNormSq ξ : ℂ) := by
  simp only [Kitaev.overlap, dotProduct, Pi.star_apply, Kitaev.vectorNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (ξ i)

/-- **Obstruction 1a (Knill–Laflamme Bipartite Compression)**:
If `V : Matrix α L ℂ` satisfies `Vᴴ * P i * V = c i • 1` (`i ∈ S`), compressing any bipartite sum
`H = ∑ i ∈ S, P i ⊗ₖ Q i` by `V ⊗ₖ 1` decouples the logical witness space `L` completely. -/
theorem knillLaflamme_kronecker_compression
    {L α β ι : Type*} [Fintype L] [DecidableEq L] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (S : Finset ι) (V : Matrix α L ℂ)
    (P : ι → Matrix α α ℂ) (Q : ι → Matrix β β ℂ) (c : ι → ℂ)
    (hKL : ∀ i ∈ S, Vᴴ * P i * V = c i • (1 : Matrix L L ℂ)) :
    (V ⊗ₖ (1 : Matrix β β ℂ))ᴴ * (∑ i ∈ S, (P i ⊗ₖ Q i)) * (V ⊗ₖ (1 : Matrix β β ℂ)) =
      (1 : Matrix L L ℂ) ⊗ₖ (∑ i ∈ S, c i • Q i) := by
  have hconj : (V ⊗ₖ (1 : Matrix β β ℂ))ᴴ = Vᴴ ⊗ₖ (1 : Matrix β β ℂ) := by
    ext ⟨a, b⟩ ⟨l, b'⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul',
      Matrix.one_apply]
    by_cases h : b' = b
    · subst h; simp
    · have h2 : b ≠ b' := fun h' => h h'.symm
      simp [h, h2]
  have hsum : (1 : Matrix L L ℂ) ⊗ₖ (∑ i ∈ S, c i • Q i) =
      ∑ i ∈ S, ((1 : Matrix L L ℂ) ⊗ₖ (c i • Q i)) := by
    ext ⟨l₁, b₁⟩ ⟨l₂, b₂⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hconj, Matrix.mul_sum, Matrix.sum_mul, hsum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    hKL i hi, Matrix.smul_kronecker, Matrix.kronecker_smul]

private lemma star_dotProduct_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (x : α → ℂ) (A : Matrix α β ℂ) (y : β → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma energy_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (W : Matrix α β ℂ) (H : Matrix α α ℂ) (Φ : β → ℂ) :
    Kitaev.energy H (W *ᵥ Φ) = Kitaev.energy (Wᴴ * H * W) Φ := by
  unfold Kitaev.energy Kitaev.overlap
  congr 1
  calc
    star (W *ᵥ Φ) ⬝ᵥ (H *ᵥ (W *ᵥ Φ))
      = star ((Wᴴ)ᴴ *ᵥ Φ) ⬝ᵥ (H *ᵥ (W *ᵥ Φ)) := by rw [Matrix.conjTranspose_conjTranspose]
    _ = star Φ ⬝ᵥ (Wᴴ *ᵥ (H *ᵥ (W *ᵥ Φ))) := (star_dotProduct_mulVec _ _ _).symm
    _ = star Φ ⬝ᵥ ((Wᴴ * H * W) *ᵥ Φ) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Obstruction 1b (Knill–Laflamme Witness-Blind Energy Invariance)**:
For any bipartite Hamiltonian `H = ∑ i ∈ S, P i ⊗ₖ Q i` whose `A`-factors satisfy
`Vᴴ * P i * V = (c i : ℂ) • 1`, every unit-norm logical witness `ξ : L → ℂ` and auxiliary state
`χ : β → ℂ` yield the exact same Rayleigh energy `Kitaev.energy (∑ i ∈ S, (c i : ℂ) • Q i) χ` on
`(V ⊗ₖ 1) *ᵥ (ξ ⊗ᵥ χ)`. -/
theorem knillLaflamme_bipartite_energy_invariant
    {L α β ι : Type*} [Fintype L] [DecidableEq L] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (S : Finset ι) (V : Matrix α L ℂ)
    (P : ι → Matrix α α ℂ) (Q : ι → Matrix β β ℂ) (c : ι → ℝ)
    (hKL : ∀ i ∈ S, Vᴴ * P i * V = (c i : ℂ) • (1 : Matrix L L ℂ)) :
    (∀ Φ : L × β → ℂ,
      Kitaev.energy (∑ i ∈ S, (P i ⊗ₖ Q i)) ((V ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ Φ) =
        Kitaev.energy ((1 : Matrix L L ℂ) ⊗ₖ (∑ i ∈ S, (c i : ℂ) • Q i)) Φ) ∧
    (∀ (ξ : L → ℂ) (χ : β → ℂ), Kitaev.vectorNormSq ξ = 1 →
      Kitaev.energy (∑ i ∈ S, (P i ⊗ₖ Q i)) ((V ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ kronVec ξ χ) =
        Kitaev.energy (∑ i ∈ S, (c i : ℂ) • Q i) χ) := by
  have hcomp := knillLaflamme_kronecker_compression S V P Q (fun i => (c i : ℂ)) hKL
  have hEnt : ∀ Φ : L × β → ℂ,
      Kitaev.energy (∑ i ∈ S, (P i ⊗ₖ Q i)) ((V ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ Φ) =
        Kitaev.energy ((1 : Matrix L L ℂ) ⊗ₖ (∑ i ∈ S, (c i : ℂ) • Q i)) Φ := by
    intro Φ
    rw [energy_mulVec_eq, hcomp]
  refine ⟨hEnt, fun ξ χ hξ => ?_⟩
  rw [hEnt]
  unfold Kitaev.energy
  rw [kroneckerMap_mulVec_kronVec, Matrix.one_mulVec, overlap_kronVec,
    overlap_self_eq_vectorNormSq, hξ]
  simp

private lemma energy_le_vectorNormSq_of_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : Matrix ι ι ℂ} (h1 : (1 - h).PosSemidef) (v : ι → ℂ) :
    Kitaev.energy h v ≤ Kitaev.vectorNormSq v := by
  have h0 : 0 ≤ Kitaev.energy (1 - h) v :=
    (Complex.nonneg_iff.mp (h1.dotProduct_mulVec_nonneg v)).1
  have hdiff : Kitaev.energy (1 - h) v = Kitaev.vectorNormSq v - Kitaev.energy h v := by
    unfold Kitaev.energy Kitaev.overlap
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Kitaev.overlap,
      overlap_self_eq_vectorNormSq]
    simp
  linarith

/-- **Obstruction 2a (Single-Term Halfway-Unitary Perturbation Bound)**. -/
theorem halfway_unitary_term_energy_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : Matrix ι ι ℂ} (h0 : h.PosSemidef) (h1 : (1 - h).PosSemidef)
    {φ : ι → ℂ} (hker : h *ᵥ φ = 0) (v : ι → ℂ) :
    Kitaev.energy h v ≤ Kitaev.vectorNormSq (v - φ) := by
  have hEq : Kitaev.energy h v = Kitaev.energy h (v - φ) := by
    let Δ : ι → ℂ := v - φ
    have hv : h *ᵥ v = h *ᵥ Δ := by
      dsimp only [Δ]; rw [Matrix.mulVec_sub, hker, sub_zero]
    have horth : star φ ⬝ᵥ (h *ᵥ Δ) = 0 := by
      rw [star_dotProduct_mulVec, h0.isHermitian.eq, hker, star_zero, zero_dotProduct]
    have hsplit : star v ⬝ᵥ (h *ᵥ v) = star Δ ⬝ᵥ (h *ᵥ Δ) := by
      have hv_add : v = φ + Δ := by dsimp only [Δ]; abel
      rw [hv]
      conv_lhs => rw [hv_add]
      rw [star_add, add_dotProduct, horth, zero_add]
    unfold Kitaev.energy Kitaev.overlap
    rw [hsplit]
  rw [hEq]
  exact energy_le_vectorNormSq_of_contraction h1 (v - φ)

/-- **Obstruction 2b (Halfway-Unitary Black-Box Locality-Reduction Bound)**. -/
theorem halfway_unitary_gadget_energy_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset κ) (w : κ → ℝ) (hw0 : ∀ r ∈ S, 0 ≤ w r) (hw1 : ∑ r ∈ S, w r ≤ 1)
    (hYES V U : κ → Matrix ι ι ℂ) (W : Matrix ι ι ℂ) (ψYES : ι → ℂ) (δSq : ℝ) (hδ : 0 ≤ δSq)
    (hPSD : ∀ r ∈ S, (hYES r).PosSemidef ∧ (1 - hYES r).PosSemidef)
    (hKer : ∀ r ∈ S, hYES r *ᵥ (U r *ᵥ ψYES) = 0)
    (hClose : ∀ r ∈ S, Kitaev.vectorNormSq (((V r)ᴴ * W - U r) *ᵥ ψYES) ≤ δSq) :
    Kitaev.energy (∑ r ∈ S, (w r : ℂ) • (V r * hYES r * (V r)ᴴ)) (W *ᵥ ψYES) ≤ δSq := by
  have hsum : Kitaev.energy (∑ r ∈ S, (w r : ℂ) • (V r * hYES r * (V r)ᴴ)) (W *ᵥ ψYES) =
      ∑ r ∈ S, w r * Kitaev.energy (hYES r) (((V r)ᴴ * W) *ᵥ ψYES) := by
    unfold Kitaev.energy Kitaev.overlap
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    change Kitaev.energy (V r * hYES r * (V r)ᴴ) (W *ᵥ ψYES) =
      Kitaev.energy (hYES r) (((V r)ᴴ * W) *ᵥ ψYES)
    rw [energy_mulVec_eq, energy_mulVec_eq]
    congr 1
    simp [Matrix.mul_assoc]
  rw [hsum]
  calc
    ∑ r ∈ S, w r * Kitaev.energy (hYES r) (((V r)ᴴ * W) *ᵥ ψYES)
      ≤ ∑ r ∈ S, w r * δSq := by
          refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ?_ (hw0 r hr)
          calc
            Kitaev.energy (hYES r) (((V r)ᴴ * W) *ᵥ ψYES)
              ≤ Kitaev.vectorNormSq ((((V r)ᴴ * W) *ᵥ ψYES) - (U r *ᵥ ψYES)) :=
                  halfway_unitary_term_energy_le (hPSD r hr).1 (hPSD r hr).2 (hKer r hr) _
            _ = Kitaev.vectorNormSq (((V r)ᴴ * W - U r) *ᵥ ψYES) := by rw [Matrix.sub_mulVec]
            _ ≤ δSq := hClose r hr
    _ = (∑ r ∈ S, w r) * δSq := by rw [← Finset.sum_mul]
    _ ≤ 1 * δSq := mul_le_mul_of_nonneg_right hw1 hδ
    _ = δSq := one_mul δSq

/-- **Obstruction 3 (Spacetime Disjoint-Cut Bottleneck)**. -/
theorem disjoint_cuts_min_energy_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (S : Finset κ) (hS : 1 ≤ S.card) {D : ℕ} (hD : 1 ≤ D)
    (C : Fin D → Finset κ) (hSub : ∀ t, C t ⊆ S)
    (hDisj : Pairwise fun t₁ t₂ => Disjoint (C t₁) (C t₂))
    (h : κ → Matrix ι ι ℂ) (hPSD : ∀ i ∈ S, (h i).PosSemidef ∧ (1 - h i).PosSemidef) :
    ∃ t : Fin D,
      ((C t).card : ℝ) / (S.card : ℝ) ≤ 1 / (D : ℝ) ∧
      ∀ (ψ : ι → ℂ) (ε : ℝ), Kitaev.vectorNormSq ψ = 1 →
        (∑ i ∈ S \ C t, Kitaev.energy (h i) ψ) / (S.card : ℝ) ≤ ε →
        Kitaev.energy ((((S.card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i ∈ S, h i) ψ ≤ ε + 1 / (D : ℝ) := by
  have hne : (Finset.univ : Finset (Fin D)).Nonempty :=
    letI : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
    Finset.univ_nonempty
  obtain ⟨t, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun t => (C t).card) hne
  have hcard_sum : D * (C t).card ≤ S.card := by
    calc
      D * (C t).card = ∑ u : Fin D, (C t).card := by simp
      _ ≤ ∑ u : Fin D, (C u).card := Finset.sum_le_sum fun u hu => hmin u hu
      _ = (Finset.univ.biUnion C).card :=
          (Finset.card_biUnion fun u _ v _ huv => hDisj huv).symm
      _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun u _ => hSub u)
  have hm_pos : (0 : ℝ) < (S.card : ℝ) := by positivity
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hratio : ((C t).card : ℝ) / (S.card : ℝ) ≤ 1 / (D : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hD_pos, one_mul, mul_comm]
    exact_mod_cast hcard_sum
  refine ⟨t, hratio, fun ψ ε hnorm hoff => ?_⟩
  have hE : Kitaev.energy ((((S.card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i ∈ S, h i) ψ =
      (∑ i ∈ S, Kitaev.energy (h i) ψ) / (S.card : ℝ) := by
    unfold Kitaev.energy Kitaev.overlap
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum,
      div_eq_inv_mul]
  rw [hE, ← Finset.sum_sdiff (hSub t), add_div]
  have hcut : (∑ i ∈ C t, Kitaev.energy (h i) ψ) / (S.card : ℝ) ≤ 1 / (D : ℝ) := by
    calc
      (∑ i ∈ C t, Kitaev.energy (h i) ψ) / (S.card : ℝ)
        ≤ (∑ _i ∈ C t, (1 : ℝ)) / (S.card : ℝ) := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi => ?_) hm_pos.le
            have h1 := energy_le_vectorNormSq_of_contraction (hPSD i (hSub t hi)).2 ψ
            rwa [hnorm] at h1
      _ = ((C t).card : ℝ) / (S.card : ℝ) := by simp
      _ ≤ 1 / (D : ℝ) := hratio
  linarith

/-- Reversible Markov Dirichlet form with symmetric edge conductances `c` (`c x y = π x * K x y`)
and boundary absorption rates `B` on configuration space `Ω`. -/
noncomputable def reversibleDirichletForm {Ω : Type*} [Fintype Ω]
    (c : Ω → Ω → ℝ) (π B f : Ω → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * (∑ x : Ω, ∑ y : Ω, c x y * (f y - f x) ^ 2) +
    ∑ x : Ω, π x * B x * (f x) ^ 2

/-- Indicator test function `1_A` on a trapped subset `A ⊆ Ω`. -/
def setIndicator {Ω : Type*} [DecidableEq Ω] (A : Finset Ω) (x : Ω) : ℝ :=
  if x ∈ A then 1 else 0

/-- **Obstruction 4a (Exact Boundary-Cut Conductance Identity for Trapped Fault Subsets)**:
For any symmetric conductance `c` (`c x y = c y x`) and any subset `A : Finset Ω` whose states
experience zero open-boundary absorption (`∀ x ∈ A, B x = 0`), the Dirichlet energy of `setIndicator A`
equals the exact outgoing boundary conductance `∑ x ∈ A, ∑ y ∈ Finset.univ \ A, c x y`, while its
`L²(π)` norm squared equals `∑ x ∈ A, π x`. -/
theorem reversible_dirichlet_indicator_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (c : Ω → Ω → ℝ) (π B : Ω → ℝ) (A : Finset Ω)
    (hSymm : ∀ x y, c x y = c y x)
    (hNoAbs : ∀ x ∈ A, B x = 0) :
    reversibleDirichletForm c π B (setIndicator A) =
      ∑ x ∈ A, ∑ y ∈ Finset.univ \ A, c x y ∧
    (∑ x : Ω, π x * (setIndicator A x) ^ 2) = ∑ x ∈ A, π x := by
  have hAbs : (∑ x : Ω, π x * B x * (setIndicator A x) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ A
    · simp [setIndicator, hx, hNoAbs x hx]
    · simp [setIndicator, hx]
  have hSub : A ⊆ (Finset.univ : Finset Ω) := Finset.subset_univ A
  have hRowIn : ∀ x ∈ A,
      (∑ y : Ω, c x y * (setIndicator A y - setIndicator A x) ^ 2) =
        ∑ y ∈ Finset.univ \ A, c x y := by
    intro x hx
    rw [← Finset.sum_sdiff hSub]
    have hIn0 : (∑ y ∈ A, c x y * (setIndicator A y - setIndicator A x) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      simp [setIndicator, hx, hy]
    have hOut : (∑ y ∈ Finset.univ \ A, c x y * (setIndicator A y - setIndicator A x) ^ 2) =
        ∑ y ∈ Finset.univ \ A, c x y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
      simp [setIndicator, hx, hyA]
    rw [hOut, hIn0, add_zero]
  have hRowOut : ∀ x ∈ Finset.univ \ A,
      (∑ y : Ω, c x y * (setIndicator A y - setIndicator A x) ^ 2) =
        ∑ y ∈ A, c x y := by
    intro x hx
    have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
    rw [← Finset.sum_sdiff hSub]
    have hOut0 : (∑ y ∈ Finset.univ \ A, c x y * (setIndicator A y - setIndicator A x) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
      simp [setIndicator, hxA, hyA]
    have hIn : (∑ y ∈ A, c x y * (setIndicator A y - setIndicator A x) ^ 2) =
        ∑ y ∈ A, c x y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      simp [setIndicator, hxA, hy]
    rw [hOut0, hIn, zero_add]
  have hDouble : (∑ x : Ω, ∑ y : Ω, c x y * (setIndicator A y - setIndicator A x) ^ 2) =
      2 * (∑ x ∈ A, ∑ y ∈ Finset.univ \ A, c x y) := by
    rw [← Finset.sum_sdiff hSub]
    have h1 : (∑ x ∈ A, ∑ y : Ω, c x y * (setIndicator A y - setIndicator A x) ^ 2) =
        ∑ x ∈ A, ∑ y ∈ Finset.univ \ A, c x y := Finset.sum_congr rfl hRowIn
    have h2 : (∑ x ∈ Finset.univ \ A, ∑ y : Ω, c x y * (setIndicator A y - setIndicator A x) ^ 2) =
        ∑ x ∈ A, ∑ y ∈ Finset.univ \ A, c x y := by
      rw [Finset.sum_congr rfl hRowOut, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hSymm x y
    rw [h1, h2]
    ring
  refine ⟨?_, ?_⟩
  · unfold reversibleDirichletForm
    rw [hAbs, hDouble]
    ring
  · rw [← Finset.sum_sdiff hSub]
    have h0 : (∑ x ∈ Finset.univ \ A, π x * (setIndicator A x) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
      simp [setIndicator, hxA]
    have h1 : (∑ x ∈ A, π x * (setIndicator A x) ^ 2) = ∑ x ∈ A, π x := by
      refine Finset.sum_congr rfl fun x hx => by simp [setIndicator, hx]
    rw [h0, h1, zero_add]

/-- **Obstruction 4b (Reversible-Pebbling Kawasaki–Glauber Conductance Bottleneck)**:
If a non-absorbing trapped fault component `A` (`x₀ ∈ A`, `∀ x ∈ A, B x = 0`) can only exit `A`
through a high-pebbling boundary set `bdryA ⊆ Finset.univ \ A` (`c x y = 0` for `x ∈ A`,
`y ∈ (Finset.univ \ A) \ bdryA`) where every `y ∈ bdryA` satisfies `∑ x ∈ A, c x y ≤ Kmax * π y`
and `π y ≤ πPeb`, then the reversible Dirichlet energy of `setIndicator A` is suppressed by the
stationary-measure bottleneck ratio `πPeb / π x₀`:
`reversibleDirichletForm c π B (setIndicator A) ≤ (bdryA.card * Kmax * (πPeb / π x₀)) * ∑ x, π x * (setIndicator A x)^2`. -/
theorem reversible_markov_conductance_bottleneck {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (c : Ω → Ω → ℝ) (π B : Ω → ℝ) (A bdryA : Finset Ω) (x₀ : Ω) (Kmax πPeb : ℝ)
    (hSymm : ∀ x y, c x y = c y x)
    (hπ0 : ∀ x ∈ A, 0 ≤ π x)
    (hx₀ : x₀ ∈ A) (hπx₀ : 0 < π x₀)
    (hKmax : 0 ≤ Kmax) (hπPeb : 0 ≤ πPeb)
    (hNoAbs : ∀ x ∈ A, B x = 0)
    (hSubBdry : bdryA ⊆ Finset.univ \ A)
    (hExit : ∀ x ∈ A, ∀ y ∈ (Finset.univ \ A) \ bdryA, c x y = 0)
    (hRate : ∀ y ∈ bdryA, (∑ x ∈ A, c x y) ≤ Kmax * π y)
    (hPeb : ∀ y ∈ bdryA, π y ≤ πPeb) :
    reversibleDirichletForm c π B (setIndicator A) ≤
      ((bdryA.card : ℝ) * Kmax * (πPeb / π x₀)) *
        (∑ x : Ω, π x * (setIndicator A x) ^ 2) := by
  obtain ⟨hDir, hNorm⟩ := reversible_dirichlet_indicator_eq c π B A hSymm hNoAbs
  rw [hDir, hNorm]
  have hCut : (∑ x ∈ A, ∑ y ∈ Finset.univ \ A, c x y) = ∑ y ∈ bdryA, ∑ x ∈ A, c x y := by
    have hSplit : ∀ x ∈ A,
        (∑ y ∈ Finset.univ \ A, c x y) = ∑ y ∈ bdryA, c x y := by
      intro x hx
      rw [← Finset.sum_sdiff hSubBdry]
      have hZero : (∑ y ∈ (Finset.univ \ A) \ bdryA, c x y) = 0 :=
        Finset.sum_eq_zero fun y hy => hExit x hx y hy
      rw [hZero, zero_add]
    rw [Finset.sum_congr rfl hSplit, Finset.sum_comm]
  have hUpper : (∑ y ∈ bdryA, ∑ x ∈ A, c x y) ≤ (bdryA.card : ℝ) * (Kmax * πPeb) := by
    calc
      ∑ y ∈ bdryA, ∑ x ∈ A, c x y
        ≤ ∑ y ∈ bdryA, Kmax * π y := Finset.sum_le_sum fun y hy => hRate y hy
      _ ≤ ∑ _y ∈ bdryA, Kmax * πPeb :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hPeb y hy) hKmax
      _ = (bdryA.card : ℝ) * (Kmax * πPeb) := by simp
  have hLower : π x₀ ≤ ∑ x ∈ A, π x :=
    Finset.single_le_sum (fun x hx => hπ0 x hx) hx₀
  have hCoeffNonneg : 0 ≤ (bdryA.card : ℝ) * Kmax * (πPeb / π x₀) := by positivity
  calc
    ∑ x ∈ A, ∑ y ∈ Finset.univ \ A, c x y
      = ∑ y ∈ bdryA, ∑ x ∈ A, c x y := hCut
    _ ≤ (bdryA.card : ℝ) * (Kmax * πPeb) := hUpper
    _ = ((bdryA.card : ℝ) * Kmax * (πPeb / π x₀)) * π x₀ := by
          field_simp [hπx₀.ne']
    _ ≤ ((bdryA.card : ℝ) * Kmax * (πPeb / π x₀)) * (∑ x ∈ A, π x) :=
          mul_le_mul_of_nonneg_left hLower hCoeffNonneg

/-- Hamming distance between two `M`-qudit configurations `w₁, w₂ : QuditBasis d M`. -/
def quditHammingDist {d M : ℕ} (w₁ w₂ : QuditBasis d M) : ℕ :=
  (Finset.univ.filter fun j : Fin M => w₁ j ≠ w₂ j).card

/-- An operator `h` on `QuditBasis d M × β` has `W`-locality at most `k` if it acts diagonally
(identically) outside a subset `S ⊆ Fin M` of size `|S| ≤ k`, even if it acts arbitrarily on the
auxiliary register `β`. -/
def IsWLocal {d M : ℕ} {β : Type*} (k : ℕ)
    (h : Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ) : Prop :=
  ∃ S : Finset (Fin M), S.card ≤ k ∧
    ∀ (w₁ w₂ : QuditBasis d M) (b₁ b₂ : β),
      (∃ j : Fin M, j ∉ S ∧ w₁ j ≠ w₂ j) → h (w₁, b₁) (w₂, b₂) = 0

/-- **Obstruction 5a (`W`-Local Off-Diagonal Superselection Across Hamming-Separated Clusters)**:
If two states `Ψ₁, Ψ₂ : QuditBasis d M × β → ℂ` are supported on `W`-clusters `U₁, U₂` whose
pairwise Hamming distance strictly exceeds `k`, then every `k`-`W`-local operator `h` (even acting
globally on `β`) has identically zero matrix element `overlap Ψ₁ (h *ᵥ Ψ₂) = 0`. -/
theorem wLocal_cross_overlap_eq_zero {d M k : ℕ} {β : Type*} [Fintype β]
    {h : Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ} (hLoc : IsWLocal k h)
    {U₁ U₂ : Set (QuditBasis d M)}
    (hSep : ∀ w₁ ∈ U₁, ∀ w₂ ∈ U₂, k < quditHammingDist w₁ w₂)
    {Ψ₁ Ψ₂ : QuditBasis d M × β → ℂ}
    (hSupp₁ : ∀ w b, w ∉ U₁ → Ψ₁ (w, b) = 0)
    (hSupp₂ : ∀ w b, w ∉ U₂ → Ψ₂ (w, b) = 0) :
    Kitaev.overlap Ψ₁ (h *ᵥ Ψ₂) = 0 := by
  rcases hLoc with ⟨S, hScard, hDiag⟩
  simp only [Kitaev.overlap, dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun w₁ _ => Finset.sum_eq_zero fun b₁ _ => ?_
  by_cases hw₁ : w₁ ∈ U₁
  · suffices (∑ a : QuditBasis d M, ∑ b : β, h (w₁, b₁) (a, b) * Ψ₂ (a, b)) = 0 by
      rw [this, mul_zero]
    refine Finset.sum_eq_zero fun w₂ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    by_cases hw₂ : w₂ ∈ U₂
    · have hDist : S.card < (Finset.univ.filter fun j : Fin M => w₁ j ≠ w₂ j).card :=
        lt_of_le_of_lt hScard (hSep w₁ hw₁ w₂ hw₂)
      have hNotSub : ¬ (Finset.univ.filter fun j : Fin M => w₁ j ≠ w₂ j) ⊆ S :=
        fun hSub => not_le_of_gt hDist (Finset.card_le_card hSub)
      rw [Finset.not_subset] at hNotSub
      rcases hNotSub with ⟨j, hjFilter, hjNotS⟩
      have hjNe : w₁ j ≠ w₂ j := (Finset.mem_filter.mp hjFilter).2
      rw [hDiag w₁ w₂ b₁ b₂ ⟨j, hjNotS, hjNe⟩, zero_mul]
    · rw [hSupp₂ w₂ b₂ hw₂, mul_zero]
  · rw [hSupp₁ w₁ b₁ hw₁, star_zero, zero_mul]

/-- **Obstruction 5b (Thickened-Cluster Logical Phase Blindness)**:
For any finite logical basis `L`, any family of states `Ψ : L → (QuditBasis d M × β → ℂ)` supported
on thickened `W`-clusters `U : L → Set (QuditBasis d M)` separated pairwise by Hamming distance
`> k`, and any sum `H = ∑ i ∈ I, h i` of `k`-`W`-local terms (with arbitrary coupling to the
auxiliary register `β`), the Rayleigh energy of any logical superposition
`Φ p = ∑ α : L, γ α * Ψ α p` depends exclusively on the classical probability weights `‖γ α‖ ^ 2`
and is completely blind to all relative quantum phases of `γ`. -/
theorem hamming_separated_clusters_phase_blind
    {d M k : ℕ} {β L ι : Type*} [Fintype β] [Fintype L] [DecidableEq L]
    (I : Finset ι)
    (h : ι → Matrix (QuditBasis d M × β) (QuditBasis d M × β) ℂ)
    (hLoc : ∀ i ∈ I, IsWLocal k (h i))
    (U : L → Set (QuditBasis d M))
    (hSep : ∀ α₁ α₂ : L, α₁ ≠ α₂ → ∀ w₁ ∈ U α₁, ∀ w₂ ∈ U α₂, k < quditHammingDist w₁ w₂)
    (Ψ : L → (QuditBasis d M × β → ℂ))
    (hSupp : ∀ α w b, w ∉ U α → Ψ α (w, b) = 0)
    (γ : L → ℂ) :
    Kitaev.energy (∑ i ∈ I, h i) (fun p => ∑ α : L, γ α * Ψ α p) =
      ∑ α : L, ‖γ α‖ ^ 2 * Kitaev.energy (∑ i ∈ I, h i) (Ψ α) := by
  let Φ : QuditBasis d M × β → ℂ := fun p => ∑ α : L, γ α * Ψ α p
  have hCrossH : ∀ α₁ α₂ : L, α₁ ≠ α₂ →
      Kitaev.overlap (Ψ α₁) ((∑ i ∈ I, h i) *ᵥ Ψ α₂) = 0 := by
    intro α₁ α₂ hne
    unfold Kitaev.overlap
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun i hi =>
      wLocal_cross_overlap_eq_zero (hLoc i hi) (hSep α₁ α₂ hne) (hSupp α₁) (hSupp α₂)
  have hPhiEq : Φ = ∑ α : L, γ α • Ψ α := by
    ext p; simp [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change Kitaev.energy (∑ i ∈ I, h i) Φ = _
  rw [hPhiEq]
  unfold Kitaev.energy Kitaev.overlap
  rw [Matrix.mulVec_sum, star_sum, sum_dotProduct]
  have hDiagSum :
      (∑ α₁ : L, star (γ α₁ • Ψ α₁) ⬝ᵥ ∑ α₂ : L, (∑ i ∈ I, h i) *ᵥ (γ α₂ • Ψ α₂)) =
        ∑ α : L, (star (γ α) * γ α) * (star (Ψ α) ⬝ᵥ ((∑ i ∈ I, h i) *ᵥ Ψ α)) := by
    refine Finset.sum_congr rfl fun α₁ _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single α₁]
    · rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]
      ring
    · intro α₂ _ hne
      rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
      have h0 : star (Ψ α₁) ⬝ᵥ ((∑ i ∈ I, h i) *ᵥ Ψ α₂) = 0 := hCrossH α₁ α₂ hne.symm
      simp only [smul_eq_mul, h0, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ α₁))
  rw [hDiagSum, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hNormSq : star (γ α) * γ α = ((‖γ α‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm]
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (γ α)
  rw [hNormSq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Constant-Depth Clean-Ancilla Projector Perturbation Lower Bound**:
For any orthogonal projector `P` (`Pᴴ = P`, `P * P = P`) and any decomposition `v = x + y`
(for example splitting a state along clean `s = 0` versus corrupted `s ≠ 0` local ancillas inside
a backward lightcone), `Kitaev.energy P (x + y) ≥ (1 / 2) * Kitaev.energy P x - Kitaev.vectorNormSq y`. -/
theorem projector_energy_split_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hHerm : Pᴴ = P) (hIdem : P * P = P) (x y : ι → ℂ) :
    (1 / 2 : ℝ) * Kitaev.energy P x - Kitaev.vectorNormSq y ≤ Kitaev.energy P (x + y) := by
  have hEnergyNorm : ∀ z : ι → ℂ, Kitaev.energy P z = Kitaev.vectorNormSq (P *ᵥ z) := by
    intro z
    have hDot : star z ⬝ᵥ (P *ᵥ z) = star (P *ᵥ z) ⬝ᵥ (P *ᵥ z) := by
      calc
        star z ⬝ᵥ (P *ᵥ z) = star z ⬝ᵥ ((P * P) *ᵥ z) := by rw [hIdem]
        _ = star z ⬝ᵥ (Pᴴ *ᵥ (P *ᵥ z)) := by rw [← Matrix.mulVec_mulVec, hHerm]
        _ = star ((Pᴴ)ᴴ *ᵥ z) ⬝ᵥ (P *ᵥ z) := star_dotProduct_mulVec z (Pᴴ) (P *ᵥ z)
        _ = star (P *ᵥ z) ⬝ᵥ (P *ᵥ z) := by rw [Matrix.conjTranspose_conjTranspose]
    unfold Kitaev.energy Kitaev.overlap
    rw [hDot]
    change (Kitaev.overlap (P *ᵥ z) (P *ᵥ z)).re = _
    rw [overlap_self_eq_vectorNormSq, Complex.ofReal_re]
  have hOneSub : (1 - P).PosSemidef := by
    have hEq : (1 - P) = (1 - P)ᴴ * (1 - P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hHerm]
      calc
        1 - P = 1 - P - P + P * P := by rw [hIdem]; noncomm_ring
        _ = (1 - P) * (1 - P) := by noncomm_ring
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have hPy_le : Kitaev.vectorNormSq (P *ᵥ y) ≤ Kitaev.vectorNormSq y := by
    rw [← hEnergyNorm y]
    exact energy_le_vectorNormSq_of_contraction hOneSub y
  have hPointwise : ∀ a b : ℂ, (1 / 2 : ℝ) * ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
    intro a b
    have hSq : 0 ≤ (a.re + 2 * b.re) ^ 2 + (a.im + 2 * b.im) ^ 2 := by positivity
    have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hab : ‖a + b‖ ^ 2 = (a.re + b.re) ^ 2 + (a.im + b.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im]; ring
    linarith
  have hVecSplit :
      (1 / 2 : ℝ) * Kitaev.vectorNormSq (P *ᵥ x) - Kitaev.vectorNormSq (P *ᵥ y) ≤
        Kitaev.vectorNormSq (P *ᵥ x + P *ᵥ y) := by
    unfold Kitaev.vectorNormSq
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => hPointwise ((P *ᵥ x) i) ((P *ᵥ y) i)
  rw [hEnergyNorm (x + y), Matrix.mulVec_add, hEnergyNorm x]
  linarith

/-- **Dense Hermitian Entry-Approximation Energy Stability**:
Whenever two `n`-qudit (or general finite-dimensional) Hamiltonians `H` and `H'` satisfy the
two-sided Loewner operator-norm bound `|⟨ψ, (H - H') ψ⟩| ≤ η ‖ψ‖²` encoded by
`(η • 1 - (H - H')).PosSemidef` and `(η • 1 - (H' - H)).PosSemidef`, their Rayleigh energies differ
by at most `η * vectorNormSq ψ` on every vector `ψ`. In particular, at any constant promise gap
`b - a = Δ > 0` and fixed `(d, k)`, rounding arbitrary complex Hermitian `k`-local terms
`0 ≼ h_i ≼ 1` to dense `ℚ(i) ⊂ ℚ(i, √2)` entries within `η < Δ / 4` preserves YES/NO separation
for `PromiseInNP` and `PromiseInQCMA` containment. -/
theorem psd_perturbation_energy_abs_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H H' : Matrix ι ι ℂ) (η : ℝ)
    (hUpper : ((η : ℂ) • (1 : Matrix ι ι ℂ) - (H - H')).PosSemidef)
    (hLower : ((η : ℂ) • (1 : Matrix ι ι ℂ) - (H' - H)).PosSemidef)
    (ψ : ι → ℂ) :
    |Kitaev.energy H ψ - Kitaev.energy H' ψ| ≤ η * Kitaev.vectorNormSq ψ := by
  have hDiff : ∀ A B : Matrix ι ι ℂ,
      Kitaev.energy (A - B) ψ = Kitaev.energy A ψ - Kitaev.energy B ψ := by
    intro A B
    unfold Kitaev.energy Kitaev.overlap
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have hScaleOne : Kitaev.energy ((η : ℂ) • (1 : Matrix ι ι ℂ)) ψ =
      η * Kitaev.vectorNormSq ψ := by
    unfold Kitaev.energy Kitaev.overlap
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      ← Kitaev.overlap, overlap_self_eq_vectorNormSq, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : 0 ≤ Kitaev.energy ((η : ℂ) • (1 : Matrix ι ι ℂ) - (H - H')) ψ :=
    (Complex.nonneg_iff.mp (hUpper.dotProduct_mulVec_nonneg ψ)).1
  have h2 : 0 ≤ Kitaev.energy ((η : ℂ) • (1 : Matrix ι ι ℂ) - (H' - H)) ψ :=
    (Complex.nonneg_iff.mp (hLower.dotProduct_mulVec_nonneg ψ)).1
  rw [hDiff, hDiff H H', hScaleOne] at h1
  rw [hDiff, hDiff H' H, hScaleOne] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TruthMines.Results.QuantumPCP
