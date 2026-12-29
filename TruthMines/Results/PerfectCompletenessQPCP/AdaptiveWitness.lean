module

public import TruthMines.Core.Complexity.FiniteStackTM2.Certificates
public import TruthMines.Results.PerfectCompletenessQPCP.AdaptiveToNonAdaptive

/-!
# Infinite `P`-Uniform Family of Genuinely Adaptive Non-Vacuity Witnesses

Constructs an explicit infinite bitstring promise problem `adaptiveBasisSwitchPromise`
(`yes = {x | x.head? = some true}`, `no = {x | x.head? = some false}`, both infinite) and a
polynomial-time `FinStackTM2`-generated family of `2`-query gate-level adaptive quantum PCP
verifiers `adaptiveBasisSwitchGateGen : List Bool → GateAdaptiveVerifier 2` over
`UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}` on `M(x) = x.length + 3` proof qubits,
`L(x) = Nat.clog 2 (x.length + 3)` index qubits, and `w = 1` internal workspace qubit:

* **YES instances (`x.head? = some true`)**:
  - Stage `0` (`0` gates) queries proof qubit `0`;
  - Stage `1` (`4` gates) inspects proof qubit `0`: on `|0⟩` it sets the index register to `1`,
    whereas on `|1⟩` it sets the index register to `2` (so the second query index depends
    nontrivially on the first queried proof qubit across **every** `x ∈ yes`);
  - Stage `2` (`10` gates) applies zero-error `1`-controlled Hadamard (`ctrlUnivGate ... (.hadamard 0)`)
    from the first queried proof wire onto the second queried proof wire, then accepts (`out = true`)
    iff the rotated second wire is `|0⟩` (`Z_1 = +1` on branch `(0, 1)`, `X_2 = +1` on branch
    `(0, 2)`), accepting `|ψ_M⟩ = |+⟩_0 ⊗ |0⟩_1 ⊗ |+⟩_2 ⊗ |0^{M-3}⟩` with **exact probability `1`**.
* **NO instances (`x.head? = some false`)**:
  - Stage `0` (`1` gate) prepares internal workspace `anc_0` in `|+⟩`;
  - Stage `1` (`4` gates) executes the identical adaptive `(0, 1) / (0, 2)` query selection;
  - Stage `2` (`3` gates) accepts iff `pf_0 == anc_0`, forcing `rejectProb ξ ≥ 1 / 2` (hence
    `acceptProb ξ ≤ 1 / 2`) for **every** `M(x)`-qubit mixed state `ξ`.

Instantiates `uniform_adaptive_to_nonadaptive_perfect_completeness` (which internally applies
`compileGateNonAdaptive_simulation`) and `qpcp_adaptive_perfect_completeness_to_nonadaptive_family`,
certifying non-vacuity of `UniformAdaptiveQPCP1`, `UniformNonAdaptiveQPCP1`,
`DecidesAdaptivePerfectCompleteness`, and `DecidesNonAdaptivePerfectCompleteness`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PerfectCompletenessQPCP

open TruthMines.Core.Complexity.FiniteStackTM2

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## 1. Infinite Bitstring Promise Problem and Gate-Level Basis-Switching Verifier Family -/

/-- Infinite bitstring promise problem partitioned by the leading bit of `x : List Bool`
(`yes` and `no` are both infinite, with witness register size `M(x) = x.length + 3`). -/
def adaptiveBasisSwitchPromise : PromiseProblem (List Bool) where
  yes := {x : List Bool | x.head? = some true}
  no := {x : List Bool | x.head? = some false}
  disjoint := by
    rw [Set.disjoint_iff]
    intro x ⟨hy, hn⟩
    change x.head? = some true at hy
    change x.head? = some false at hn
    rw [hy] at hn
    cases hn

private lemma adaptiveBasisSwitchPromise_yes_infinite :
    adaptiveBasisSwitchPromise.yes.Infinite := by
  let f : ℕ → List Bool := fun k => true :: List.replicate k false
  have hinj : Function.Injective f := by
    intro a b hab
    simpa [f] using congrArg List.length hab
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  rfl

private lemma adaptiveBasisSwitchPromise_no_infinite :
    adaptiveBasisSwitchPromise.no.Infinite := by
  let f : ℕ → List Bool := fun k => false :: List.replicate k false
  have hinj : Function.Injective f := by
    intro a b hab
    simpa [f] using congrArg List.length hab
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  rfl

/-- Proof register qubit count `M(x) = x.length + 3 ≥ 3`. -/
abbrev basisSwitchM (x : List Bool) : ℕ :=
  x.length + 3

/-- Query-index register width `L(x) = ⌈log₂(x.length + 3)⌉ ≥ 2`. -/
abbrev basisSwitchL (x : List Bool) : ℕ :=
  Nat.clog 2 (x.length + 3)

private lemma zero_lt_basisSwitchM (x : List Bool) : 0 < basisSwitchM x := by
  dsimp [basisSwitchM]; omega

private lemma one_lt_basisSwitchM (x : List Bool) : 1 < basisSwitchM x := by
  dsimp [basisSwitchM]; omega

private lemma two_lt_basisSwitchM (x : List Bool) : 2 < basisSwitchM x := by
  dsimp [basisSwitchM]; omega

private lemma basisSwitchM_le_two_pow_L (x : List Bool) :
    basisSwitchM x ≤ 2 ^ basisSwitchL x :=
  Nat.le_pow_clog (by decide : 1 < 2) (x.length + 3)

private lemma two_le_basisSwitchL (x : List Bool) :
    2 ≤ basisSwitchL x := by
  have hML := basisSwitchM_le_two_pow_L x
  dsimp [basisSwitchM] at hML
  by_contra hlt
  have h01 : basisSwitchL x = 0 ∨ basisSwitchL x = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0] at hML; norm_num at hML
  · rw [h1] at hML; norm_num at hML

private lemma clog2_le_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  have hInv : ∀ (cur₀ acc₀ i : ℕ),
      (iterFrom (fun p : ℕ × (ℕ × ℕ) => clog2StepBody p.2) (cur₀, acc₀) i).2 ≤ acc₀ + i := by
    intro cur₀ acc₀ i
    induction i with
    | zero => simp [iterFrom]
    | succ k ih =>
        let st := iterFrom (fun p : ℕ × (ℕ × ℕ) => clog2StepBody p.2) (cur₀, acc₀) k
        have hst : st.2 ≤ acc₀ + k := ih
        change (if decide (1 < st.1) then ((st.1 + 1) / 2, st.2 + 1) else st).2 ≤ acc₀ + (k + 1)
        by_cases h : 1 < st.1
        · simp only [decide_eq_true h, ↓reduceIte]; omega
        · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega
  have hEq := clog2_iterFrom_eq m m 0 (le_refl m)
  have hLe := hInv m 0 m
  omega

/-- Stage-0 `UnivGate` list: identity on YES instances, Hadamard on `anc_0` on NO instances. -/
def basisSwitchStage0Gates (L : ℕ) (isYes : Bool) : List (UnivGate (L + 1 + 1 + 0)) :=
  if isYes then [] else [.hadamard ⟨L + 1, by omega⟩]

/-- Stage-1 `UnivGate` list (`2 ≤ L`): starting from `idx = 0`, sets `idx = 1` when `pf_0 = false`
and sets `idx = 2` when `pf_0 = true`, leaving `out`, `anc_0`, and `pf_0` unchanged. -/
def basisSwitchStage1Gates (L : ℕ) (hL : 2 ≤ L) : List (UnivGate (L + 1 + 1 + 1)) :=
  let bit0 : Fin (L + 1 + 1 + 1) := ⟨0, by omega⟩
  let bit1 : Fin (L + 1 + 1 + 1) := ⟨1, by omega⟩
  let pf0 : Fin (L + 1 + 1 + 1) := ⟨L + 2, by omega⟩
  [.pauliX pf0,
   .cnot pf0 bit0 (by intro h; have h' : L + 2 = 0 := congrArg Fin.val h; omega),
   .pauliX pf0,
   .cnot pf0 bit1 (by intro h; have h' : L + 2 = 1 := congrArg Fin.val h; omega)]

/-- Stage-2 `UnivGate` list:
* on YES (`10` gates): controlled-Hadamard from `pf_0` to `pf_1` followed by flipping `out` iff
  `pf_1 = false`;
* on NO (`3` gates): sets `out := (pf_0 == anc_0)` starting from `out = false`. -/
def basisSwitchStage2Gates (L : ℕ) (isYes : Bool) : List (UnivGate (L + 1 + 1 + 2)) :=
  let outW : Fin (L + 1 + 1 + 2) := ⟨L, by omega⟩
  let anc0 : Fin (L + 1 + 1 + 2) := ⟨L + 1, by omega⟩
  let pf0 : Fin (L + 1 + 1 + 2) := ⟨L + 2, by omega⟩
  let pf1 : Fin (L + 1 + 1 + 2) := ⟨L + 3, by omega⟩
  if isYes then
    let wPf1 : Fin 1 ↪ Fin (L + 1 + 1 + 2) :=
      ⟨fun _ => pf1, fun a b _ => Subsingleton.elim a b⟩
    ctrlUnivGate pf0 anc0
      (by intro h; have h' : L + 2 = L + 1 := congrArg Fin.val h; omega)
      wPf1
      (by intro _ h; have h' : L + 3 = L + 2 := congrArg Fin.val h; omega)
      (by intro _ h; have h' : L + 3 = L + 1 := congrArg Fin.val h; omega)
      (.hadamard 0) ++
    [.pauliX pf1,
     .cnot pf1 outW (by intro h; have h' : L + 3 = L := congrArg Fin.val h; omega),
     .pauliX pf1]
  else
    [.pauliX outW,
     .cnot pf0 outW (by intro h; have h' : L + 2 = L := congrArg Fin.val h; omega),
     .cnot anc0 outW (by intro h; have h' : L + 1 = L := congrArg Fin.val h; omega)]

/-- Concrete `P`-uniform `2`-query gate-level adaptive quantum PCP verifier family for
`adaptiveBasisSwitchPromise`. -/
def adaptiveBasisSwitchGateGen (x : List Bool) : GateAdaptiveVerifier 2 where
  M := basisSwitchM x
  w := 1
  L := basisSwitchL x
  hML := Nat.le_pow_clog (by decide : 1 < 2) (x.length + 3)
  stageGates t :=
    let isYes := decide (x.head? = some true)
    let L := basisSwitchL x
    have hL : 2 ≤ L := by
      have hML : x.length + 3 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (x.length + 3)
      by_contra hlt
      have h01 : L = 0 ∨ L = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0] at hML; norm_num at hML
      · rw [h1] at hML; norm_num at hML
    match t with
    | ⟨0, _⟩ => basisSwitchStage0Gates L isYes
    | ⟨1, _⟩ => basisSwitchStage1Gates L hL
    | ⟨2, _⟩ => basisSwitchStage2Gates L isYes

/-- Semantic `AdaptiveQPCPVerifier` realization typed directly with `(basisSwitchM x) 2 1 (basisSwitchL x)`. -/
noncomputable abbrev basisSwitchVerifier (x : List Bool) :
    AdaptiveQPCPVerifier (basisSwitchM x) 2 1 (basisSwitchL x) :=
  (adaptiveBasisSwitchGateGen x).toVerifier

private lemma totalStageGates_adaptiveBasisSwitchGateGen_le (x : List Bool) :
    totalStageGates (adaptiveBasisSwitchGateGen x) ≤ 14 := by
  unfold totalStageGates
  rw [Fin.sum_univ_three]
  dsimp [adaptiveBasisSwitchGateGen, basisSwitchStage0Gates, basisSwitchStage1Gates,
    basisSwitchStage2Gates, ctrlUnivGate]
  cases decide (x.head? = some true) <;> simp

/-! ## 2. Polynomial-Time `FinStackTM2` Generator Certificate -/

/-- Polynomial-time finite-stack `TM2` computability certificate (`[∀ k, Fintype (tm.Γ k)]`)
generating `encodeGateAdaptive (adaptiveBasisSwitchGateGen x)` from `x : List Bool`. -/
noncomputable def adaptiveBasisSwitchGateGen_finStackTM2ComputableInPolyTime :
    FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      encodeGateAdaptive adaptiveBasisSwitchGateGen :=
  let hM : PolyComp boolListEnc natEnc basisSwitchM :=
    PolyComp.add boolListLenPrim (PolyComp.const boolListEnc natEnc 3)
  let hL : PolyComp boolListEnc natEnc basisSwitchL :=
    hM.seq natClog2
  let hL1 := PolyComp.add hL (PolyComp.const boolListEnc natEnc 1)
  let hL2 := PolyComp.add hL (PolyComp.const boolListEnc natEnc 2)
  let hL3 := PolyComp.add hL (PolyComp.const boolListEnc natEnc 3)
  let hZ := PolyComp.const boolListEnc natEnc 0
  let hO := PolyComp.const boolListEnc natEnc 1
  let hSep := PolyComp.const boolListEnc rawEnc [.stageSep]
  let hHdr :=
    PolyComp.appendRaw (hM.seq encodeNatFieldComp)
      (PolyComp.appendRaw (hO.seq encodeNatFieldComp) (hL.seq encodeNatFieldComp))
  let hStg0 :=
    PolyComp.appendRaw
      (PolyComp.ite boolListHeadTrue
        (PolyComp.const boolListEnc rawEnc [])
        (PolyComp.gate1 .opH hL1))
      hSep
  let hStg1 :=
    PolyComp.appendRaw
      (PolyComp.appendRaw (PolyComp.gate1 .opX hL2)
        (PolyComp.appendRaw (PolyComp.gate2 .opCNOT hL2 hZ)
          (PolyComp.appendRaw (PolyComp.gate1 .opX hL2)
            (PolyComp.gate2 .opCNOT hL2 hO))))
      hSep
  let hCtrlH :=
    PolyComp.appendRaw (PolyComp.gate1 .opSdg hL3)
      (PolyComp.appendRaw (PolyComp.gate1 .opH hL3)
        (PolyComp.appendRaw (PolyComp.gate1 .opTdg hL3)
          (PolyComp.appendRaw (PolyComp.gate2 .opCNOT hL2 hL3)
            (PolyComp.appendRaw (PolyComp.gate1 .opT hL3)
              (PolyComp.appendRaw (PolyComp.gate1 .opH hL3)
                (PolyComp.gate1 .opS hL3))))))
  let hYes2 :=
    PolyComp.appendRaw hCtrlH
      (PolyComp.appendRaw (PolyComp.gate1 .opX hL3)
        (PolyComp.appendRaw (PolyComp.gate2 .opCNOT hL3 hL)
          (PolyComp.gate1 .opX hL3)))
  let hNo2 :=
    PolyComp.appendRaw (PolyComp.gate1 .opX hL)
      (PolyComp.appendRaw (PolyComp.gate2 .opCNOT hL2 hL)
        (PolyComp.gate2 .opCNOT hL1 hL))
  let hStg2 := PolyComp.appendRaw (PolyComp.ite boolListHeadTrue hYes2 hNo2) hSep
  let hRaw : PolyComp boolListEnc rawEnc
      (fun x => encodeGateAdaptive (adaptiveBasisSwitchGateGen x)) :=
    PolyComp.congr
      (fun x => by
        have hfr : List.finRange (2 + 1) = [(0 : Fin 3), 1, 2] := rfl
        dsimp only [encodeGateAdaptive, adaptiveBasisSwitchGateGen]
        rw [hfr]
        cases decide (x.head? = some true)
        · simp [basisSwitchM, basisSwitchL, basisSwitchStage0Gates, basisSwitchStage1Gates,
            basisSwitchStage2Gates, encodeUnivGate, rawGate1, rawGate2,
            List.append_assoc]
        · simp [basisSwitchM, basisSwitchL, basisSwitchStage0Gates, basisSwitchStage1Gates,
            basisSwitchStage2Gates, ctrlUnivGate, encodeUnivGate, rawGate1, rawGate2,
            List.append_assoc]
          rfl)
      (PolyComp.appendRaw hHdr
        (PolyComp.appendRaw hStg0 (PolyComp.appendRaw hStg1 hStg2)))
  finStackReencode
    (compFinStackTM2 (compFinStackTM2 boolListToTree hRaw) rawToCircuitSym)
    id (fun _ => rfl) (fun _ => rfl)

/-! ## 3. Exact Stage-Unitary Evaluation and `ValidDistinctQueries` -/

private lemma if_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn => False.elim (hn h)

private lemma if_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) {a b : α} :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => False.elim (h hp)

private def permGate {N : ℕ} (f : QubitBasis N → QubitBasis N) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  Matrix.of fun x y => if x = f y then 1 else 0

private lemma permGate_mul {N : ℕ} (g f : QubitBasis N → QubitBasis N) :
    permGate g * permGate f = permGate (fun y => g (f y)) := by
  ext x y
  rw [Matrix.mul_apply]
  have hterm : ∀ z : QubitBasis N,
      permGate g x z * permGate f z y =
        if z = f y then (if x = g (f y) then 1 else 0) else 0 := by
    intro z
    dsimp [permGate]
    by_cases hz : z = f y
    · subst hz; simp
    · simp [hz]
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (f y)]
  simp [permGate]

private lemma reindex_permGate_apply {L t : ℕ}
    (f : QubitBasis (L + 1 + 1 + t) → QubitBasis (L + 1 + 1 + t))
    (p₁ p₂ : AdaptiveWorkspace L 1 × QubitBasis t) :
    let e := decodeAdaptiveWiresEquiv L 1 t
    Matrix.reindex e e (permGate f) p₁ p₂ =
      if p₁ = decodeAdaptiveWires L 1 t (f (e.symm p₂)) then 1 else 0 := by
  intro e
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, permGate, Matrix.of_apply]
  have hiff : (e.symm p₁ = f (e.symm p₂)) ↔ p₁ = decodeAdaptiveWires L 1 t (f (e.symm p₂)) :=
    Equiv.symm_apply_eq e
  by_cases h : p₁ = decodeAdaptiveWires L 1 t (f (e.symm p₂))
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mpr h)), if_true_eq h]
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (h (hiff.mp hn)), if_false_eq h]

private lemma symm_decodeAdaptiveWires_idx {L t : ℕ}
    (p : AdaptiveWorkspace L 1 × QubitBasis t) (i : Fin L) :
    (decodeAdaptiveWiresEquiv L 1 t).symm p ⟨i.val, by omega⟩ = p.1.1 i := by
  have h := (decodeAdaptiveWiresEquiv L 1 t).right_inv p
  exact congrFun (congrArg (fun q => q.1.1) h) i

private lemma symm_decodeAdaptiveWires_out {L t : ℕ}
    (p : AdaptiveWorkspace L 1 × QubitBasis t) :
    (decodeAdaptiveWiresEquiv L 1 t).symm p ⟨L, by omega⟩ = p.1.2.1 := by
  have h := (decodeAdaptiveWiresEquiv L 1 t).right_inv p
  exact congrArg (fun q => q.1.2.1) h

private lemma symm_decodeAdaptiveWires_anc0 {L t : ℕ}
    (p : AdaptiveWorkspace L 1 × QubitBasis t) :
    (decodeAdaptiveWiresEquiv L 1 t).symm p ⟨L + 1, by omega⟩ = p.1.2.2 0 := by
  have h := (decodeAdaptiveWiresEquiv L 1 t).right_inv p
  exact congrFun (congrArg (fun q => q.1.2.2) h) 0

private lemma symm_decodeAdaptiveWires_pf {L t : ℕ}
    (p : AdaptiveWorkspace L 1 × QubitBasis t) (r : Fin t) :
    (decodeAdaptiveWiresEquiv L 1 t).symm p ⟨L + 1 + 1 + r.val, by omega⟩ = p.2 r := by
  have h := (decodeAdaptiveWiresEquiv L 1 t).right_inv p
  exact congrFun (congrArg (fun q => q.2) h) r

private lemma stage0_yes_apply (x : List Bool)
    (hx : decide (x.head? = some true) = true)
    (p₁ p₂ : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis 0) :
    ((basisSwitchVerifier x).stage 0) p₁ p₂ =
      if p₁ = p₂ then 1 else 0 := by
  change Matrix.reindex (decodeAdaptiveWiresEquiv (basisSwitchL x) 1 0)
    (decodeAdaptiveWiresEquiv (basisSwitchL x) 1 0)
    (evalUnivCircuit (basisSwitchStage0Gates (basisSwitchL x)
      (decide (x.head? = some true)))) p₁ p₂ = _
  rw [hx]
  simp [basisSwitchStage0Gates, Matrix.one_apply,
    (decodeAdaptiveWiresEquiv (basisSwitchL x) 1 0).symm.injective.eq_iff]

private lemma stage0_no_apply (x : List Bool)
    (hx : decide (x.head? = some true) = false)
    (p₁ p₂ : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis 0) :
    ((basisSwitchVerifier x).stage 0) p₁ p₂ =
      if p₁.1.1 = p₂.1.1 ∧ p₁.1.2.1 = p₂.1.2.1 then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if p₁.1.2.2 0 && p₂.1.2.2 0 then -1 else 1)
      else 0 := by
  let L := basisSwitchL x
  let e := decodeAdaptiveWiresEquiv L 1 0
  let anc0 : Fin (L + 1 + 1 + 0) := ⟨L + 1, by omega⟩
  change Matrix.reindex e e
    (evalUnivCircuit (basisSwitchStage0Gates L (decide (x.head? = some true)))) p₁ p₂ = _
  rw [hx]
  dsimp [basisSwitchStage0Gates]
  rw [evalUnivCircuit_cons, evalUnivCircuit_nil, Matrix.one_mul]
  simp only [evalUnivGate, Matrix.of_apply]
  have ha1 : e.symm p₁ anc0 = p₁.1.2.2 0 := symm_decodeAdaptiveWires_anc0 p₁
  have ha2 : e.symm p₂ anc0 = p₂.1.2.2 0 := symm_decodeAdaptiveWires_anc0 p₂
  rw [ha1, ha2]
  have hiff : (∀ k : Fin (L + 1 + 1 + 0), k ≠ anc0 → e.symm p₁ k = e.symm p₂ k) ↔
      (p₁.1.1 = p₂.1.1 ∧ p₁.1.2.1 = p₂.1.2.1) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · funext i
        rw [← symm_decodeAdaptiveWires_idx p₁ i, ← symm_decodeAdaptiveWires_idx p₂ i]
        exact h ⟨i.val, by omega⟩ (by intro heq; have h' : i.val = L + 1 := congrArg Fin.val heq; omega)
      · rw [← symm_decodeAdaptiveWires_out p₁, ← symm_decodeAdaptiveWires_out p₂]
        exact h ⟨L, by omega⟩ (by intro heq; have h' : L = L + 1 := congrArg Fin.val heq; omega)
    · rintro ⟨hidx, hout⟩ k hkne
      have hne_val : k.val ≠ L + 1 := fun hv => hkne (Fin.ext hv)
      by_cases hkL : k.val < L
      · have hk_eq : k = ⟨(⟨k.val, hkL⟩ : Fin L).val, by omega⟩ := Fin.ext rfl
        rw [hk_eq, symm_decodeAdaptiveWires_idx p₁ ⟨k.val, hkL⟩,
          symm_decodeAdaptiveWires_idx p₂ ⟨k.val, hkL⟩, hidx]
      · have hk_eq : k = ⟨L, by omega⟩ := Fin.ext (show k.val = L by omega)
        rw [hk_eq, symm_decodeAdaptiveWires_out p₁, symm_decodeAdaptiveWires_out p₂, hout]
  by_cases h : p₁.1.1 = p₂.1.1 ∧ p₁.1.2.1 = p₂.1.2.1
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mpr h)), if_true_eq h]
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (h (hiff.mp hn)), if_false_eq h]

private lemma stage1_apply_zeroIdx (x : List Bool)
    (p₁ : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis 1)
    (out : Bool) (anc : QubitBasis 1) (pf : QubitBasis 1) :
    ((basisSwitchVerifier x).stage 1)
        p₁ ((zeroQubits (basisSwitchL x), out, anc), pf) =
      if p₁ = ((if pf 0 then natToBitVec (basisSwitchL x) 2
                else natToBitVec (basisSwitchL x) 1, out, anc), pf) then
        1
      else 0 := by
  let L := basisSwitchL x
  have hL : 2 ≤ L := two_le_basisSwitchL x
  let e := decodeAdaptiveWiresEquiv L 1 1
  let bit0 : Fin (L + 1 + 1 + 1) := ⟨0, by omega⟩
  let bit1 : Fin (L + 1 + 1 + 1) := ⟨1, by omega⟩
  let pf0 : Fin (L + 1 + 1 + 1) := ⟨L + 2, by omega⟩
  let f₁ : QubitBasis (L + 1 + 1 + 1) → QubitBasis (L + 1 + 1 + 1) :=
    fun y => updateWire y pf0 (!y pf0)
  let f₂ : QubitBasis (L + 1 + 1 + 1) → QubitBasis (L + 1 + 1 + 1) :=
    fun y => updateWire y bit0 (xor (y pf0) (y bit0))
  let f₄ : QubitBasis (L + 1 + 1 + 1) → QubitBasis (L + 1 + 1 + 1) :=
    fun y => updateWire y bit1 (xor (y pf0) (y bit1))
  have hcirc : evalUnivCircuit (basisSwitchStage1Gates L hL) =
      permGate (fun y => f₄ (f₁ (f₂ (f₁ y)))) := by
    dsimp [basisSwitchStage1Gates]
    simp only [evalUnivCircuit_cons, evalUnivCircuit_nil, Matrix.one_mul]
    change ((permGate f₄ * permGate f₁) * permGate f₂) * permGate f₁ = _
    rw [permGate_mul, permGate_mul, permGate_mul]
  change Matrix.reindex e e (evalUnivCircuit (basisSwitchStage1Gates L hL))
    p₁ ((zeroQubits L, out, anc), pf) = _
  rw [hcirc, reindex_permGate_apply]
  set p₂ : AdaptiveWorkspace L 1 × QubitBasis 1 := ((zeroQubits L, out, anc), pf)
  suffices hdec : decodeAdaptiveWires L 1 1 (f₄ (f₁ (f₂ (f₁ (e.symm p₂))))) =
      ((if pf 0 then natToBitVec L 2 else natToBitVec L 1, out, anc), pf) by
    rw [hdec]
  have hbit0 : e.symm p₂ bit0 = false :=
    symm_decodeAdaptiveWires_idx p₂ ⟨0, by omega⟩
  have hbit1 : e.symm p₂ bit1 = false :=
    symm_decodeAdaptiveWires_idx p₂ ⟨1, by omega⟩
  have hout : e.symm p₂ ⟨L, by omega⟩ = out := symm_decodeAdaptiveWires_out p₂
  have hanc : e.symm p₂ ⟨L + 1, by omega⟩ = anc 0 := symm_decodeAdaptiveWires_anc0 p₂
  have hpf0 : e.symm p₂ pf0 = pf 0 := by
    simpa [pf0, Nat.add_assoc] using symm_decodeAdaptiveWires_pf p₂ 0
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · funext i
    dsimp [decodeAdaptiveWires, f₄, f₂, f₁]
    by_cases hi0 : i.val = 0
    · have hw : (⟨i.val, by omega⟩ : Fin (L + 1 + 1 + 1)) = bit0 := Fin.ext hi0
      have hne1 : bit0 ≠ bit1 := by intro h; have h' : 0 = 1 := congrArg Fin.val h; omega
      have hnep : bit0 ≠ pf0 := by intro h; have h' : 0 = L + 2 := congrArg Fin.val h; omega
      rw [hw]
      simp only [updateWire, hne1, hnep, ↓reduceIte, hpf0, hbit0, Bool.xor_false]
      cases hpf : pf 0 <;> simp [natToBitVec, hi0]
    · by_cases hi1 : i.val = 1
      · have hw : (⟨i.val, by omega⟩ : Fin (L + 1 + 1 + 1)) = bit1 := Fin.ext hi1
        have hne0 : bit1 ≠ bit0 := by intro h; have h' : 1 = 0 := congrArg Fin.val h; omega
        have hnep : bit1 ≠ pf0 := by intro h; have h' : 1 = L + 2 := congrArg Fin.val h; omega
        have hpne0 : pf0 ≠ bit0 := by intro h; have h' : L + 2 = 0 := congrArg Fin.val h; omega
        rw [hw]
        simp only [updateWire, hne0, hnep, hpne0, ↓reduceIte, hpf0, hbit1,
          Bool.not_not, Bool.xor_false]
        cases hpf : pf 0 <;> simp [natToBitVec, hi1] <;> decide
      · have hi2 : 2 ≤ i.val := by omega
        have hw0 : (⟨i.val, by omega⟩ : Fin (L + 1 + 1 + 1)) ≠ bit0 := by
          intro h; have h' : i.val = 0 := congrArg Fin.val h; omega
        have hw1 : (⟨i.val, by omega⟩ : Fin (L + 1 + 1 + 1)) ≠ bit1 := by
          intro h; have h' : i.val = 1 := congrArg Fin.val h; omega
        have hwp : (⟨i.val, by omega⟩ : Fin (L + 1 + 1 + 1)) ≠ pf0 := by
          intro h; have h' : i.val = L + 2 := congrArg Fin.val h; omega
        have hzi : e.symm p₂ ⟨i.val, by omega⟩ = false := symm_decodeAdaptiveWires_idx p₂ i
        simp only [updateWire, hw0, hw1, hwp, ↓reduceIte, hzi]
        have hpow : 4 ≤ 2 ^ i.val := by
          calc
            4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ i.val := Nat.pow_le_pow_right (by decide) hi2
        have ht1 : (1 : ℕ).testBit i.val = false := Nat.testBit_lt_two_pow (by omega)
        have ht2 : (2 : ℕ).testBit i.val = false := Nat.testBit_lt_two_pow (by omega)
        cases pf 0 <;> simp [natToBitVec, ht1, ht2]
  · dsimp [decodeAdaptiveWires, f₄, f₂, f₁]
    have h0 : (⟨L, by omega⟩ : Fin (L + 1 + 1 + 1)) ≠ bit0 := by
      intro h; have h' : L = 0 := congrArg Fin.val h; omega
    have h1 : (⟨L, by omega⟩ : Fin (L + 1 + 1 + 1)) ≠ bit1 := by
      intro h; have h' : L = 1 := congrArg Fin.val h; omega
    have hp : (⟨L, by omega⟩ : Fin (L + 1 + 1 + 1)) ≠ pf0 := by
      intro h; have h' : L = L + 2 := congrArg Fin.val h; omega
    simp [updateWire, h0, h1, hp, hout]
  · funext j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    dsimp [decodeAdaptiveWires, f₄, f₂, f₁]
    have h0 : (⟨L + 1 + 0, by omega⟩ : Fin (L + 1 + 1 + 1)) ≠ bit0 := by
      intro h; have h' : L + 1 + 0 = 0 := congrArg Fin.val h; omega
    have h1 : (⟨L + 1 + 0, by omega⟩ : Fin (L + 1 + 1 + 1)) ≠ bit1 := by
      intro h; have h' : L + 1 + 0 = 1 := congrArg Fin.val h; omega
    have hp : (⟨L + 1 + 0, by omega⟩ : Fin (L + 1 + 1 + 1)) ≠ pf0 := by
      intro h; have h' : L + 1 + 0 = L + 2 := congrArg Fin.val h; omega
    simpa [updateWire, h0, h1, hp] using hanc
  · funext r
    have hr0 : r = 0 := Subsingleton.elim r 0
    subst hr0
    dsimp [decodeAdaptiveWires, f₄, f₂, f₁]
    have hpf_eq : (⟨L + 1 + 1 + 0, by omega⟩ : Fin (L + 1 + 1 + 1)) = pf0 :=
      Fin.ext (by change L + 1 + 1 + 0 = L + 2; omega)
    have hp0 : pf0 ≠ bit0 := by intro h; have h' : L + 2 = 0 := congrArg Fin.val h; omega
    have hp1 : pf0 ≠ bit1 := by intro h; have h' : L + 2 = 1 := congrArg Fin.val h; omega
    rw [hpf_eq]
    simp [updateWire, hp0, hp1, hpf0]

private lemma stage2_no_apply_falseOut (x : List Bool)
    (hx : decide (x.head? = some true) = false)
    (p₁ : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis 2)
    (idx : QubitBasis (basisSwitchL x)) (anc : QubitBasis 1) (pf : QubitBasis 2) :
    ((basisSwitchVerifier x).stage 2)
        p₁ ((idx, false, anc), pf) =
      if p₁ = ((idx, pf 0 == anc 0, anc), pf) then 1 else 0 := by
  let L := basisSwitchL x
  let e := decodeAdaptiveWiresEquiv L 1 2
  let outW : Fin (L + 1 + 1 + 2) := ⟨L, by omega⟩
  let anc0 : Fin (L + 1 + 1 + 2) := ⟨L + 1, by omega⟩
  let pf0 : Fin (L + 1 + 1 + 2) := ⟨L + 2, by omega⟩
  let g₁ : QubitBasis (L + 1 + 1 + 2) → QubitBasis (L + 1 + 1 + 2) :=
    fun y => updateWire y outW (!y outW)
  let g₂ : QubitBasis (L + 1 + 1 + 2) → QubitBasis (L + 1 + 1 + 2) :=
    fun y => updateWire y outW (xor (y pf0) (y outW))
  let g₃ : QubitBasis (L + 1 + 1 + 2) → QubitBasis (L + 1 + 1 + 2) :=
    fun y => updateWire y outW (xor (y anc0) (y outW))
  change Matrix.reindex e e
    (evalUnivCircuit (basisSwitchStage2Gates L (decide (x.head? = some true))))
    p₁ ((idx, false, anc), pf) = _
  rw [hx]
  have hcirc : evalUnivCircuit (basisSwitchStage2Gates L false) =
      permGate (fun y => g₃ (g₂ (g₁ y))) := by
    dsimp [basisSwitchStage2Gates]
    simp only [evalUnivCircuit_cons, evalUnivCircuit_nil, Matrix.one_mul]
    change (permGate g₃ * permGate g₂) * permGate g₁ = _
    rw [permGate_mul, permGate_mul]
  rw [hcirc, reindex_permGate_apply]
  set p₂ : AdaptiveWorkspace L 1 × QubitBasis 2 := ((idx, false, anc), pf)
  suffices hdec : decodeAdaptiveWires L 1 2 (g₃ (g₂ (g₁ (e.symm p₂)))) =
      ((idx, pf 0 == anc 0, anc), pf) by
    rw [hdec]
  have hout : e.symm p₂ outW = false := symm_decodeAdaptiveWires_out p₂
  have hanc : e.symm p₂ anc0 = anc 0 := symm_decodeAdaptiveWires_anc0 p₂
  have hpf0 : e.symm p₂ pf0 = pf 0 := by
    simpa [pf0, Nat.add_assoc] using symm_decodeAdaptiveWires_pf p₂ 0
  have hpo : pf0 ≠ outW := by intro h; have h' : L + 2 = L := congrArg Fin.val h; omega
  have hao : anc0 ≠ outW := by intro h; have h' : L + 1 = L := congrArg Fin.val h; omega
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · funext i
    dsimp [decodeAdaptiveWires, g₃, g₂, g₁]
    have hne : (⟨i.val, by omega⟩ : Fin (L + 1 + 1 + 2)) ≠ outW := by
      intro h; have h' : i.val = L := congrArg Fin.val h; omega
    simpa [updateWire, hne] using symm_decodeAdaptiveWires_idx p₂ i
  · dsimp [decodeAdaptiveWires, g₃, g₂, g₁]
    simp only [show (⟨L, by omega⟩ : Fin (L + 1 + 1 + 2)) = outW from rfl,
      updateWire, ↓reduceIte, hpo, hao, hout, hpf0, hanc]
    cases pf 0 <;> cases anc 0 <;> rfl
  · funext j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    dsimp [decodeAdaptiveWires, g₃, g₂, g₁]
    have hne : (⟨L + 1 + 0, by omega⟩ : Fin (L + 1 + 1 + 2)) ≠ outW := by
      intro h; have h' : L + 1 + 0 = L := congrArg Fin.val h; omega
    simpa [updateWire, hne] using hanc
  · funext r
    dsimp [decodeAdaptiveWires, g₃, g₂, g₁]
    have hne : (⟨L + 1 + 1 + r.val, by omega⟩ : Fin (L + 1 + 1 + 2)) ≠ outW := by
      intro h; have h' : L + 1 + 1 + r.val = L := congrArg Fin.val h; omega
    simpa [updateWire, hne] using symm_decodeAdaptiveWires_pf p₂ r

private lemma stage2_yes_apply_trueOut (x : List Bool)
    (hx : decide (x.head? = some true) = true)
    (idx₁ idx : QubitBasis (basisSwitchL x))
    (anc₁ : QubitBasis 1) (pf₁ pf : QubitBasis 2) :
    ((basisSwitchVerifier x).stage 2)
        ((idx₁, true, anc₁), pf₁) ((idx, false, zeroQubits 1), pf) =
      if idx₁ = idx ∧ anc₁ = zeroQubits 1 ∧ pf₁ 0 = pf 0 ∧ pf₁ 1 = false then
        if pf 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
        else if pf 1 = false then 1 else 0
      else 0 := by
  let L := basisSwitchL x
  let e := decodeAdaptiveWiresEquiv L 1 2
  let outW : Fin (L + 1 + 1 + 2) := ⟨L, by omega⟩
  let anc0 : Fin (L + 1 + 1 + 2) := ⟨L + 1, by omega⟩
  let pf0 : Fin (L + 1 + 1 + 2) := ⟨L + 2, by omega⟩
  let pf1 : Fin (L + 1 + 1 + 2) := ⟨L + 3, by omega⟩
  let wPf1 : Fin 1 ↪ Fin (L + 1 + 1 + 2) :=
    ⟨fun _ => pf1, fun a b _ => Subsingleton.elim a b⟩
  have hpa : pf0 ≠ anc0 := by intro h; have h' : L + 2 = L + 1 := congrArg Fin.val h; omega
  have hwp0 : ∀ i : Fin 1, wPf1 i ≠ pf0 := by
    intro _ h; have h' : L + 3 = L + 2 := congrArg Fin.val h; omega
  have hwpa : ∀ i : Fin 1, wPf1 i ≠ anc0 := by
    intro _ h; have h' : L + 3 = L + 1 := congrArg Fin.val h; omega
  have hpo : pf1 ≠ outW := by intro h; have h' : L + 3 = L := congrArg Fin.val h; omega
  let yesOutFn : QubitBasis (L + 1 + 1 + 2) → QubitBasis (L + 1 + 1 + 2) :=
    fun u => updateWire u outW (xor (!u pf1) (u outW))
  have hyes_invol : ∀ u, yesOutFn (yesOutFn u) = u := by
    intro u; funext k
    dsimp [yesOutFn]
    by_cases hk : k = outW
    · subst hk
      simp only [updateWire, ↓reduceIte, hpo]
      cases u pf1 <;> cases u outW <;> rfl
    · simp [updateWire, hk]
  have hCout : evalUnivCircuit ([.pauliX pf1, .cnot pf1 outW hpo, .pauliX pf1] :
      List (UnivGate (L + 1 + 1 + 2))) = permGate yesOutFn := by
    simp only [evalUnivCircuit_cons, evalUnivCircuit_nil, Matrix.one_mul]
    let g₁ : QubitBasis (L + 1 + 1 + 2) → QubitBasis (L + 1 + 1 + 2) :=
      fun u => updateWire u pf1 (!u pf1)
    let g₂ : QubitBasis (L + 1 + 1 + 2) → QubitBasis (L + 1 + 1 + 2) :=
      fun u => updateWire u outW (xor (u pf1) (u outW))
    change (permGate g₁ * permGate g₂) * permGate g₁ = permGate yesOutFn
    rw [permGate_mul, permGate_mul]
    congr 1
    funext u k
    dsimp [g₁, g₂, yesOutFn]
    by_cases hk1 : k = pf1
    · subst hk1; simp [updateWire, hpo]
    · by_cases hk2 : k = outW
      · subst hk2; simp [updateWire, hk1]
      · simp [updateWire, hk1, hk2]
  set p₁ : AdaptiveWorkspace L 1 × QubitBasis 2 := ((idx₁, true, anc₁), pf₁)
  set p₂ : AdaptiveWorkspace L 1 × QubitBasis 2 := ((idx, false, zeroQubits 1), pf)
  set C_cH := ctrlUnivGate pf0 anc0 hpa wPf1 hwp0 hwpa (.hadamard 0)
  change Matrix.reindex e e
    (evalUnivCircuit (basisSwitchStage2Gates L (decide (x.head? = some true)))) p₁ p₂ = _
  rw [hx]
  have hstg2 : basisSwitchStage2Gates L true =
      C_cH ++ [.pauliX pf1, .cnot pf1 outW hpo, .pauliX pf1] := rfl
  rw [hstg2, evalUnivCircuit_append, hCout]
  have hmul_entry : (permGate yesOutFn * evalUnivCircuit C_cH) (e.symm p₁) (e.symm p₂) =
      evalUnivCircuit C_cH (yesOutFn (e.symm p₁)) (e.symm p₂) := by
    rw [Matrix.mul_apply]
    have hterm : ∀ z : QubitBasis (L + 1 + 1 + 2),
        permGate yesOutFn (e.symm p₁) z * evalUnivCircuit C_cH z (e.symm p₂) =
          if z = yesOutFn (e.symm p₁) then evalUnivCircuit C_cH z (e.symm p₂) else 0 := by
      intro z
      dsimp [permGate]
      have hiff : (e.symm p₁ = yesOutFn z) ↔ z = yesOutFn (e.symm p₁) := by
        constructor
        · intro h; rw [h, hyes_invol]
        · intro h; rw [h, hyes_invol]
      by_cases hz : z = yesOutFn (e.symm p₁)
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mpr hz)), one_mul, if_true_eq hz]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hz (hiff.mp hn)), zero_mul, if_false_eq hz]
    simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (yesOutFn (e.symm p₁))]
    simp only [Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hmul_entry]
  have hu₂_anc : e.symm p₂ anc0 = false := symm_decodeAdaptiveWires_anc0 p₂
  rw [evalUnivCircuit_ctrlUnivGate pf0 anc0 hpa wPf1 hwp0 hwpa (.hadamard 0)
    (yesOutFn (e.symm p₁)) (e.symm p₂) hu₂_anc]
  unfold liftCtrlOp
  rw [Matrix.of_apply]
  have hu₁_out : e.symm p₁ outW = true := symm_decodeAdaptiveWires_out p₁
  have hu₂_out : e.symm p₂ outW = false := symm_decodeAdaptiveWires_out p₂
  have hu₁_pf0 : e.symm p₁ pf0 = pf₁ 0 := by
    simpa [pf0, Nat.add_assoc] using symm_decodeAdaptiveWires_pf p₁ 0
  have hu₂_pf0 : e.symm p₂ pf0 = pf 0 := by
    simpa [pf0, Nat.add_assoc] using symm_decodeAdaptiveWires_pf p₂ 0
  have hu₁_pf1 : e.symm p₁ pf1 = pf₁ 1 := by
    simpa [pf1, Nat.add_assoc] using symm_decodeAdaptiveWires_pf p₁ 1
  have hu₂_pf1 : e.symm p₂ pf1 = pf 1 := by
    simpa [pf1, Nat.add_assoc] using symm_decodeAdaptiveWires_pf p₂ 1
  have hy_pf0 : yesOutFn (e.symm p₁) pf0 = pf₁ 0 := by
    dsimp [yesOutFn]
    have hne : pf0 ≠ outW := by intro h; have h' : L + 2 = L := congrArg Fin.val h; omega
    simp [updateWire, hne, hu₁_pf0]
  have hy_pf1 : yesOutFn (e.symm p₁) pf1 = pf₁ 1 := by
    dsimp [yesOutFn]; simp [updateWire, hpo, hu₁_pf1]
  have hy_out : yesOutFn (e.symm p₁) outW = pf₁ 1 := by
    dsimp [yesOutFn]; simp [updateWire, hu₁_pf1, hu₁_out]
  have hcompl_iff :
      (∀ j : Fin (L + 1 + 1 + 2), (∀ i : Fin 1, wPf1 i ≠ j) →
        yesOutFn (e.symm p₁) j = e.symm p₂ j) ↔
      (idx₁ = idx ∧ anc₁ = zeroQubits 1 ∧ pf₁ 0 = pf 0 ∧ pf₁ 1 = false) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · funext i
        have hj : (⟨i.val, by omega⟩ : Fin (L + 1 + 1 + 2)) ≠ pf1 := by
          intro heq; have h' : i.val = L + 3 := congrArg Fin.val heq; omega
        have hjo : (⟨i.val, by omega⟩ : Fin (L + 1 + 1 + 2)) ≠ outW := by
          intro heq; have h' : i.val = L := congrArg Fin.val heq; omega
        have hi := h ⟨i.val, by omega⟩ (fun _ => hj.symm)
        dsimp [yesOutFn] at hi
        rw [updateWire, if_false_eq hjo, symm_decodeAdaptiveWires_idx p₁ i,
          symm_decodeAdaptiveWires_idx p₂ i] at hi
        exact hi
      · funext j
        have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
        have hne1 : anc0 ≠ pf1 := by intro heq; have h' : L + 1 = L + 3 := congrArg Fin.val heq; omega
        have hneo : anc0 ≠ outW := by intro heq; have h' : L + 1 = L := congrArg Fin.val heq; omega
        have ha := h anc0 (fun _ => hne1.symm)
        dsimp [yesOutFn] at ha
        rw [updateWire, if_false_eq hneo, symm_decodeAdaptiveWires_anc0 p₁, hu₂_anc] at ha
        exact ha
      · have hne1 : pf0 ≠ pf1 := by intro heq; have h' : L + 2 = L + 3 := congrArg Fin.val heq; omega
        have hp := h pf0 (fun _ => hne1.symm)
        rw [hy_pf0, hu₂_pf0] at hp; exact hp
      · have ho := h outW (fun _ => hpo)
        rw [hy_out, hu₂_out] at ho; exact ho
    · rintro ⟨hidx, hanc, hpf0_eq, hpf1_f⟩ j hj_not_pf1
      have hj_ne_pf1 : j ≠ pf1 := fun heq => hj_not_pf1 0 heq.symm
      by_cases hjL : j.val < L
      · have hjeq : j = ⟨(⟨j.val, hjL⟩ : Fin L).val, by omega⟩ := Fin.ext rfl
        have hjo : j ≠ outW := by intro heq; have h' : j.val = L := congrArg Fin.val heq; omega
        dsimp [yesOutFn]
        rw [updateWire, if_false_eq hjo, hjeq, symm_decodeAdaptiveWires_idx p₁ ⟨j.val, hjL⟩,
          symm_decodeAdaptiveWires_idx p₂ ⟨j.val, hjL⟩]
        dsimp only [p₁, p₂]
        rw [hidx]
      · by_cases hj_out : j.val = L
        · have hjeq : j = outW := Fin.ext hj_out
          rw [hjeq, hy_out, hu₂_out, hpf1_f]
        · by_cases hj_anc : j.val = L + 1
          · have hjeq : j = anc0 := Fin.ext hj_anc
            have hjo : anc0 ≠ outW := by intro heq; have h' : L + 1 = L := congrArg Fin.val heq; omega
            rw [hjeq]; dsimp [yesOutFn]
            rw [updateWire, if_false_eq hjo, symm_decodeAdaptiveWires_anc0 p₁, hu₂_anc]
            dsimp only [p₁]
            rw [hanc]; rfl
          · have hj_pf0 : j.val = L + 2 := by
              have : j.val ≠ L + 3 := fun hv => hj_ne_pf1 (Fin.ext hv)
              omega
            have hjeq : j = pf0 := Fin.ext hj_pf0
            rw [hjeq, hy_pf0, hu₂_pf0, hpf0_eq]
  rw [hy_pf0, hu₂_pf0]
  by_cases hc : pf₁ 0 = pf 0
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc)]
    cases hpf0_val : pf 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq_iff : (yesOutFn (e.symm p₁) = e.symm p₂) ↔
          ((idx₁ = idx ∧ anc₁ = zeroQubits 1 ∧ pf₁ 0 = false ∧ pf₁ 1 = false) ∧ pf 1 = false) := by
        constructor
        · intro heq
          have hcomp : idx₁ = idx ∧ anc₁ = zeroQubits 1 ∧ pf₁ 0 = pf 0 ∧ pf₁ 1 = false :=
            hcompl_iff.mp fun j _ => congrFun heq j
          have h1 : yesOutFn (e.symm p₁) pf1 = e.symm p₂ pf1 := congrFun heq pf1
          rw [hy_pf1, hu₂_pf1, hcomp.2.2.2] at h1
          rw [hpf0_val] at hcomp
          exact ⟨hcomp, h1.symm⟩
        · rintro ⟨⟨hidx, hanc, h0, h1⟩, hp1⟩
          funext j
          by_cases hj : j = pf1
          · subst hj; rw [hy_pf1, hu₂_pf1, h1, hp1]
          · exact hcompl_iff.mpr ⟨hidx, hanc, h0.trans hpf0_val.symm, h1⟩ j
              (fun _ heq => hj heq.symm)
      by_cases hcond : idx₁ = idx ∧ anc₁ = zeroQubits 1 ∧ pf₁ 0 = false ∧ pf₁ 1 = false
      · rw [if_true_eq hcond]
        by_cases hp1 : pf 1 = false
        · rw [if_true_eq hp1, ite_eq_left_iff.mpr fun hn => False.elim (hn (heq_iff.mpr ⟨hcond, hp1⟩))]
        · rw [if_false_eq hp1, ite_eq_right_iff.mpr fun hn => False.elim (hp1 (heq_iff.mp hn).2)]
      · rw [if_false_eq hcond, ite_eq_right_iff.mpr fun hn => False.elim (hcond (heq_iff.mp hn).1)]
    · simp only [↓reduceIte]
      by_cases hcomp : ∀ j : Fin (L + 1 + 1 + 2), (∀ i : Fin 1, wPf1 i ≠ j) →
          yesOutFn (e.symm p₁) j = e.symm p₂ j
      · have hcond := hcompl_iff.mp hcomp
        rw [hpf0_val] at hcond
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcomp), if_true_eq hcond]
        dsimp [evalUnivGate, wPf1]
        change ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (if (yesOutFn (e.symm p₁) pf1 && e.symm p₂ pf1) = true then -1 else 1) = _
        rw [hy_pf1, hcond.2.2.2]
        simp
      · have hncond : ¬ (idx₁ = idx ∧ anc₁ = zeroQubits 1 ∧ pf₁ 0 = true ∧ pf₁ 1 = false) := by
          intro hc'
          apply hcomp
          apply hcompl_iff.mpr
          simpa [hpf0_val] using hc'
        rw [ite_eq_right_iff.mpr fun hn => False.elim (hcomp hn), if_false_eq hncond]
  · have hn : ¬ (idx₁ = idx ∧ anc₁ = zeroQubits 1 ∧ pf₁ 0 = pf 0 ∧ pf₁ 1 = false) :=
      fun h => hc h.2.2.1
    rw [ite_eq_right_iff.mpr fun hn' => False.elim (hc hn'), if_false_eq hn]

private lemma diagProj_kronecker_one_mul_apply
    {W γ : Type*} [Fintype W] [DecidableEq W] {M : ℕ}
    (P : W → Prop) [DecidablePred P]
    (B : Matrix (W × QubitBasis M) γ ℂ)
    (ws : W) (z : QubitBasis M) (col : γ) :
    (((Matrix.diagonal fun s : W => if P s then (1 : ℂ) else 0) ⊗ₖ
        (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) * B) (ws, z) col =
      if P ws then B (ws, z) col else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (ws, z)]
  · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
    split_ifs <;> ring
  · rintro ⟨ws', z'⟩ _ hne
    simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h1 : ws = ws'
    · subst h1
      have hz : z ≠ z' := fun h => hne (by subst h; rfl)
      simp [hz]
    · simp [h1]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma embedLocalOp_mul_diagProof_apply
    {W : Type*} [Fintype W] [DecidableEq W] {t M : ℕ}
    (wires : Fin t ↪ Fin M)
    (U : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ)
    (c : W → QubitBasis M → ℂ)
    (ws : W) (z y : QubitBasis M) :
    (embedLocalOp wires U *
      Matrix.of (fun (p : W × QubitBasis M) (q : QubitBasis M) =>
        if p.2 = q then c p.1 q else 0)) (ws, z) y =
    if ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → z j = y j then
      ∑ ws' : W, U (ws, fun a => z (wires a)) (ws', fun a => y (wires a)) * c ws' y
    else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hcond : ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → z j = y j
  · rw [if_true_eq hcond]
    refine Finset.sum_congr rfl fun ws' _ => ?_
    rw [Finset.sum_eq_single y]
    · change (if ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → z j = y j then
          U (ws, fun a => z (wires a)) (ws', fun a => y (wires a)) else 0) *
        (if y = y then c ws' y else 0) = _
      rw [if_true_eq hcond, if_true_eq rfl]
    · intro z' _ hne
      change embedLocalOp wires U (ws, z) (ws', z') * (if z' = y then c ws' y else 0) = 0
      rw [if_false_eq hne, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [if_false_eq hcond]
    refine Finset.sum_eq_zero fun ws' _ => Finset.sum_eq_zero fun z' _ => ?_
    by_cases hzy : z' = y
    · subst hzy
      change (if ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → z j = z' j then
          U (ws, fun a => z (wires a)) (ws', fun a => z' (wires a)) else 0) * _ = 0
      rw [if_false_eq hcond, zero_mul]
    · change embedLocalOp wires U (ws, z) (ws', z') * (if z' = y then c ws' y else 0) = 0
      rw [if_false_eq hzy, mul_zero]

private lemma stage0_embed_init_apply (x : List Bool)
    (wires : Fin 0 ↪ Fin (basisSwitchM x))
    (ws : AdaptiveWorkspace (basisSwitchL x) 1)
    (z y : QubitBasis (basisSwitchM x)) :
    (embedLocalOp wires ((basisSwitchVerifier x).stage 0) *
      workspaceInitEmbed (initAdaptiveWorkspace (basisSwitchL x) 1) (basisSwitchM x)) (ws, z) y =
    if z = y ∧ ws.1 = zeroQubits (basisSwitchL x) ∧ ws.2.1 = false then
      if decide (x.head? = some true) then
        if ws.2.2 = zeroQubits 1 then 1 else 0
      else
        ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else 0 := by
  let w₀ := initAdaptiveWorkspace (basisSwitchL x) 1
  have hw_eq : workspaceInitEmbed w₀ (basisSwitchM x) =
      Matrix.of (fun (p : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis (basisSwitchM x))
          (q : QubitBasis (basisSwitchM x)) =>
        if p.2 = q then (if p.1 = w₀ then (1 : ℂ) else 0) else 0) := by
    ext ⟨ws', z'⟩ q
    dsimp [workspaceInitEmbed]
    by_cases hz : z' = q
    · subst hz; by_cases hw : ws' = w₀ <;> simp [hw]
    · simp [hz]
  erw [hw_eq, embedLocalOp_mul_diagProof_apply (c := fun ws' _ => if ws' = w₀ then (1 : ℂ) else 0)]
  have hcond_iff : (∀ j : Fin (basisSwitchM x), (∀ a : Fin 0, wires a ≠ j) → z j = y j) ↔ z = y := by
    constructor
    · intro h; funext j; exact h j fun a => Fin.elim0 a
    · rintro rfl _ _; rfl
  by_cases hzy : z = y
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hcond_iff.mpr hzy))]
    rw [Finset.sum_eq_single w₀]
    · simp only [↓reduceIte, mul_one]
      have hpf_eq : (fun a : Fin 0 => z (wires a)) = (fun a : Fin 0 => y (wires a)) :=
        Subsingleton.elim _ _
      cases hYes : decide (x.head? = some true)
      · rw [stage0_no_apply x hYes]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h12 : ws.1 = zeroQubits (basisSwitchL x) ∧ ws.2.1 = false
        · have h12' : (ws, fun a => z (wires a)).1.1 = (w₀, fun a => y (wires a)).1.1 ∧
              (ws, fun a => z (wires a)).1.2.1 = (w₀, fun a => y (wires a)).1.2.1 := h12
          have hrhs : z = y ∧ ws.1 = zeroQubits (basisSwitchL x) ∧ ws.2.1 = false :=
            ⟨hzy, h12.1, h12.2⟩
          rw [if_true_eq h12', if_true_eq hrhs]
          have hwf : ((ws, fun a => z (wires a)).1.2.2 0 &&
              (w₀, fun a => y (wires a)).1.2.2 0) = false := Bool.and_false _
          rw [hwf]; simp
        · have h12' : ¬ ((ws, fun a => z (wires a)).1.1 = (w₀, fun a => y (wires a)).1.1 ∧
              (ws, fun a => z (wires a)).1.2.1 = (w₀, fun a => y (wires a)).1.2.1) := h12
          have hrhs : ¬ (z = y ∧ ws.1 = zeroQubits (basisSwitchL x) ∧ ws.2.1 = false) :=
            fun h => h12 ⟨h.2.1, h.2.2⟩
          rw [if_false_eq h12', if_false_eq hrhs]
      · rw [stage0_yes_apply x hYes, hpf_eq]
        simp only [↓reduceIte]
        rcases ws with ⟨idx, out, anc⟩
        by_cases h1 : idx = zeroQubits (basisSwitchL x) ∧ out = false
        · rcases h1 with ⟨rfl, rfl⟩
          have hrhs : z = y ∧
              (zeroQubits (basisSwitchL x), false, anc).1 = zeroQubits (basisSwitchL x) ∧
              (zeroQubits (basisSwitchL x), false, anc).2.1 = false := ⟨hzy, rfl, rfl⟩
          rw [if_true_eq hrhs]
          by_cases ha : anc = zeroQubits 1
          · subst ha
            have hlhs : ((zeroQubits (basisSwitchL x), false, zeroQubits 1),
                fun a => y (wires a)) = (w₀, fun a => y (wires a)) := rfl
            have ha' : (zeroQubits (basisSwitchL x), false, zeroQubits 1).2.2 = zeroQubits 1 := rfl
            rw [if_true_eq hlhs, if_true_eq ha']
          · have hlhs : ¬ (((zeroQubits (basisSwitchL x), false, anc),
                fun a => y (wires a)) = (w₀, fun a => y (wires a))) :=
              fun h => ha (congrArg (fun q : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis 0 => q.1.2.2) h)
            have ha' : ¬ ((zeroQubits (basisSwitchL x), false, anc).2.2 = zeroQubits 1) := ha
            rw [if_false_eq hlhs, if_false_eq ha']
        · have hn1 : ¬ (((idx, out, anc), fun a => y (wires a)) = (w₀, fun a => y (wires a))) :=
            fun heq => h1 ⟨congrArg (fun q : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis 0 => q.1.1) heq,
                           congrArg (fun q : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis 0 => q.1.2.1) heq⟩
          have hn2 : ¬ (z = y ∧ (idx, out, anc).1 = zeroQubits (basisSwitchL x) ∧
              (idx, out, anc).2.1 = false) := fun h => h1 ⟨h.2.1, h.2.2⟩
          rw [if_false_eq hn1, if_false_eq hn2]
    · intro ws' _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · have hn1 : ¬ (∀ j : Fin (basisSwitchM x), (∀ a : Fin 0, wires a ≠ j) → z j = y j) :=
      fun h => hzy (hcond_iff.mp h)
    have hn2 : ¬ (z = y ∧ ws.1 = zeroQubits (basisSwitchL x) ∧ ws.2.1 = false) := fun h => hzy h.1
    rw [ite_eq_right_iff.mpr fun hn => False.elim (hn1 hn), if_false_eq hn2]

private lemma bitVecToNat_zeroQubits (L : ℕ) :
    bitVecToNat (zeroQubits L) = 0 := by
  simp [bitVecToNat, zeroQubits]

private lemma natToBitVec_zero_eq_zeroQubits (L : ℕ) :
    natToBitVec L 0 = zeroQubits L := by
  funext k; simp [natToBitVec, zeroQubits]

private lemma prefix1_apply (x : List Bool)
    (wires : Fin 1 ↪ Fin (basisSwitchM x))
    (ws : AdaptiveWorkspace (basisSwitchL x) 1)
    (z y : QubitBasis (basisSwitchM x)) :
    adaptivePrefixOp (basisSwitchVerifier x) 1 (by decide) wires (ws, z) y =
      if (wires 0).val = 0 ∧ z = y ∧ ws.1 = zeroQubits (basisSwitchL x) ∧ ws.2.1 = false then
        if decide (x.head? = some true) then
          if ws.2.2 = zeroQubits 1 then 1 else 0
        else
          ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else 0 := by
  have h1 : adaptivePrefixOp (basisSwitchVerifier x) 1 (by decide) wires =
      ((adaptiveIdxProj (basisSwitchL x) 1
          (natToBitVec (basisSwitchL x) (wires ⟨0, Nat.lt_succ_self 0⟩).val)) ⊗ₖ
        (1 : Matrix (QubitBasis (basisSwitchM x)) (QubitBasis (basisSwitchM x)) ℂ)) *
        embedLocalOp (prefixWires (Nat.le_succ 0) wires) ((basisSwitchVerifier x).stage 0) *
        workspaceInitEmbed (initAdaptiveWorkspace (basisSwitchL x) 1) (basisSwitchM x) := rfl
  rw [h1]
  dsimp only [adaptiveIdxProj]
  erw [Matrix.mul_assoc, diagProj_kronecker_one_mul_apply, stage0_embed_init_apply]
  have hw0_lt : (wires 0).val < 2 ^ basisSwitchL x :=
    Nat.lt_of_lt_of_le (wires 0).isLt (basisSwitchM_le_two_pow_L x)
  have hfin0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
  rw [hfin0]
  by_cases hw0 : (wires 0).val = 0
  · have hbv : natToBitVec (basisSwitchL x) (wires 0).val = zeroQubits (basisSwitchL x) := by
      rw [hw0, natToBitVec_zero_eq_zeroQubits]
    rw [hbv]
    by_cases hws1 : ws.1 = zeroQubits (basisSwitchL x)
    · rw [if_true_eq hws1]
      by_cases hzb : z = y ∧ ws.2.1 = false
      · have hlhs : z = y ∧ ws.1 = zeroQubits (basisSwitchL x) ∧ ws.2.1 = false :=
          ⟨hzb.1, hws1, hzb.2⟩
        have hrhs : (wires 0).val = 0 ∧ z = y ∧ ws.1 = zeroQubits (basisSwitchL x) ∧ ws.2.1 = false :=
          ⟨hw0, hzb.1, hws1, hzb.2⟩
        rw [if_true_eq hlhs, if_true_eq hrhs]
      · have hlhs : ¬ (z = y ∧ ws.1 = zeroQubits (basisSwitchL x) ∧ ws.2.1 = false) :=
          fun h => hzb ⟨h.1, h.2.2⟩
        have hrhs : ¬ ((wires 0).val = 0 ∧ z = y ∧ ws.1 = zeroQubits (basisSwitchL x) ∧ ws.2.1 = false) :=
          fun h => hzb ⟨h.2.1, h.2.2.2⟩
        rw [if_false_eq hlhs, if_false_eq hrhs]
    · rw [if_false_eq hws1, if_false_eq (fun h => hws1 h.2.2.1)]
  · by_cases hws1 : ws.1 = natToBitVec (basisSwitchL x) (wires 0).val
    · have hne_z : ws.1 ≠ zeroQubits (basisSwitchL x) := by
        intro hz
        have hbn := congrArg bitVecToNat (hws1.symm.trans hz)
        rw [bitVecToNat_natToBitVec hw0_lt, bitVecToNat_zeroQubits] at hbn
        exact hw0 hbn
      rw [if_true_eq hws1, if_false_eq (fun h => hne_z h.2.1), if_false_eq (fun h => hw0 h.1)]
    · rw [if_false_eq hws1, if_false_eq (fun h => hw0 h.1)]

private lemma stage1_embed_prefix1_apply (x : List Bool)
    (wires : Fin 1 ↪ Fin (basisSwitchM x))
    (ws : AdaptiveWorkspace (basisSwitchL x) 1)
    (z y : QubitBasis (basisSwitchM x)) :
    (embedLocalOp wires ((basisSwitchVerifier x).stage 1) *
      adaptivePrefixOp (basisSwitchVerifier x) 1 (by decide) wires) (ws, z) y =
      if (wires 0).val = 0 ∧ z = y ∧
          ws.1 = (if y ⟨0, zero_lt_basisSwitchM x⟩ then
                    natToBitVec (basisSwitchL x) 2
                  else natToBitVec (basisSwitchL x) 1) ∧
          ws.2.1 = false then
        if decide (x.head? = some true) then
          if ws.2.2 = zeroQubits 1 then 1 else 0
        else
          ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else 0 := by
  let c₁ : AdaptiveWorkspace (basisSwitchL x) 1 → QubitBasis (basisSwitchM x) → ℂ := fun ws' _ =>
    if (wires 0).val = 0 ∧ ws'.1 = zeroQubits (basisSwitchL x) ∧ ws'.2.1 = false then
      if decide (x.head? = some true) then
        if ws'.2.2 = zeroQubits 1 then 1 else 0
      else ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else 0
  have hpref : adaptivePrefixOp (basisSwitchVerifier x) 1 (by decide) wires =
      Matrix.of (fun (p : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis (basisSwitchM x))
          (q : QubitBasis (basisSwitchM x)) =>
        if p.2 = q then c₁ p.1 q else 0) := by
    ext ⟨ws', z'⟩ q
    change adaptivePrefixOp (basisSwitchVerifier x) 1 (by decide) wires (ws', z') q =
      if z' = q then c₁ ws' q else 0
    rw [prefix1_apply]
    dsimp only [c₁]
    by_cases hzq : z' = q
    · subst hzq
      rw [if_true_eq rfl]
      by_cases hc : (wires 0).val = 0 ∧ ws'.1 = zeroQubits (basisSwitchL x) ∧ ws'.2.1 = false
      · rw [if_true_eq ⟨hc.1, rfl, hc.2.1, hc.2.2⟩, if_true_eq hc]
      · rw [if_false_eq (fun h => hc ⟨h.1, h.2.2.1, h.2.2.2⟩), if_false_eq hc]
    · rw [if_false_eq hzq, if_false_eq (fun h => hzq h.2.1)]
  erw [hpref, embedLocalOp_mul_diagProof_apply (c := c₁)]
  by_cases hw0 : (wires 0).val = 0
  · have hw0_eq : wires 0 = ⟨0, zero_lt_basisSwitchM x⟩ := Fin.ext hw0
    let targetIdx : QubitBasis (basisSwitchL x) :=
      if y ⟨0, zero_lt_basisSwitchM x⟩ then natToBitVec (basisSwitchL x) 2
      else natToBitVec (basisSwitchL x) 1
    by_cases hcompl : ∀ j : Fin (basisSwitchM x), (∀ a : Fin 1, wires a ≠ j) → z j = y j
    · rw [if_true_eq hcompl]
      rw [Finset.sum_eq_single (zeroQubits (basisSwitchL x), false, ws.2.2)]
      · dsimp only [c₁]
        rw [if_true_eq ⟨hw0, rfl, rfl⟩, stage1_apply_zeroIdx, hw0_eq]
        change (if (ws, fun a => z (wires a)) = ((targetIdx, false, ws.2.2), fun a => y (wires a))
          then (1 : ℂ) else 0) * _ = _
        by_cases hzy : z = y
        · subst hzy
          rcases ws with ⟨idx, out, anc⟩
          by_cases hio : idx = targetIdx ∧ out = false
          · rcases hio with ⟨rfl, rfl⟩
            have hlhs : ((targetIdx, false, anc), fun a => z (wires a)) =
              ((targetIdx, false, anc), fun a => z (wires a)) := rfl
            have hrhs : (⟨0, zero_lt_basisSwitchM x⟩ : Fin (basisSwitchM x)).val = 0 ∧ z = z ∧
                (targetIdx, false, anc).1 = targetIdx ∧ (targetIdx, false, anc).2.1 = false :=
              ⟨rfl, rfl, rfl, rfl⟩
            rw [if_true_eq hlhs, one_mul, if_true_eq hrhs]
          · have hne1 : ¬ (((idx, out, anc), fun a => z (wires a)) =
                ((targetIdx, false, anc), fun a => z (wires a))) :=
              fun h => hio ⟨congrArg (fun q => q.1.1) h, congrArg (fun q => q.1.2.1) h⟩
            rw [if_false_eq hne1, zero_mul, if_false_eq (fun h => hio ⟨h.2.2.1, h.2.2.2⟩)]
        · have hpf_ne : (fun a : Fin 1 => z (wires a)) ≠ (fun a : Fin 1 => y (wires a)) := by
            intro hpf
            apply hzy; funext j
            by_cases hj0 : j = wires 0
            · subst hj0; exact congrFun hpf 0
            · exact hcompl j fun a => by
                have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0; exact Ne.symm hj0
          rw [if_false_eq (fun h => hpf_ne (congrArg Prod.snd h)), zero_mul,
            if_false_eq (fun h => hzy h.2.1)]
      · rintro ⟨idx', out', anc'⟩ _ hne
        dsimp only [c₁]
        by_cases hiz : idx' = zeroQubits (basisSwitchL x) ∧ out' = false
        · rcases hiz with ⟨rfl, rfl⟩
          have hanc_ne : ws.2.2 ≠ anc' := fun h => hne (by subst h; rfl)
          rw [stage1_apply_zeroIdx]
          have hp_ne : (ws, fun a => z (wires a)) ≠
              ((if y (wires 0) then natToBitVec (basisSwitchL x) 2
                else natToBitVec (basisSwitchL x) 1, false, anc'),
               fun a => y (wires a)) :=
            fun heq => hanc_ne (congrArg (fun q => q.1.2.2) heq)
          rw [if_false_eq hp_ne, zero_mul]
        · rw [if_false_eq (fun h => hiz ⟨h.2.1, h.2.2⟩), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hzy : z ≠ y := fun h => hcompl (by subst h; intro _ _; rfl)
      rw [if_false_eq hcompl, if_false_eq (fun h => hzy h.2.1)]
  · have hrhs : ¬ ((wires 0).val = 0 ∧ z = y ∧
        ws.1 = (if y ⟨0, zero_lt_basisSwitchM x⟩ then
                  natToBitVec (basisSwitchL x) 2
                else natToBitVec (basisSwitchL x) 1) ∧
        ws.2.1 = false) := fun h => hw0 h.1
    rw [if_false_eq hrhs]
    by_cases hcompl : ∀ j : Fin (basisSwitchM x), (∀ a : Fin 1, wires a ≠ j) → z j = y j
    · rw [if_true_eq hcompl]
      refine Finset.sum_eq_zero fun ws' _ => ?_
      dsimp only [c₁]
      rw [if_false_eq (fun h => hw0 h.1), mul_zero]
    · rw [if_false_eq hcompl]

private lemma validDistinctQueries_adaptiveBasisSwitchGateGen (x : List Bool) :
    ValidDistinctQueries (basisSwitchVerifier x) := by
  have hML : basisSwitchM x ≤ 2 ^ basisSwitchL x := basisSwitchM_le_two_pow_L x
  have hM3 : 3 ≤ basisSwitchM x := by dsimp [basisSwitchM]; omega
  refine ⟨by omega, ?_⟩
  intro t ht wires b hbad
  have ht01 : t = 0 ∨ t = 1 := by omega
  rcases ht01 with rfl | rfl
  · ext ⟨ws, z⟩ y
    have h0 : adaptivePrefixOp (basisSwitchVerifier x) 0 (Nat.zero_le 2) wires =
        workspaceInitEmbed (initAdaptiveWorkspace (basisSwitchL x) 1) (basisSwitchM x) := rfl
    rw [h0]
    dsimp only [adaptiveIdxProj]
    erw [Matrix.mul_assoc, diagProj_kronecker_one_mul_apply, stage0_embed_init_apply]
    simp only [Matrix.zero_apply]
    by_cases hws : ws.1 = b
    · have hb_ne : b ≠ zeroQubits (basisSwitchL x) := by
        intro hbz
        rcases hbad with hge | ⟨s, _⟩
        · rw [hbz, bitVecToNat_zeroQubits] at hge; omega
        · exact Fin.elim0 s
      rw [if_true_eq hws, hws, if_false_eq (fun h => hb_ne h.2.1)]
    · rw [if_false_eq hws]
  · ext ⟨ws, z⟩ y
    dsimp only [adaptiveIdxProj]
    erw [Matrix.mul_assoc, diagProj_kronecker_one_mul_apply, stage1_embed_prefix1_apply]
    simp only [Matrix.zero_apply]
    by_cases hws : ws.1 = b
    · rw [if_true_eq hws]
      by_cases hw0 : (wires 0).val = 0
      · have h1_lt : 1 < 2 ^ basisSwitchL x := by omega
        have h2_lt : 2 < 2 ^ basisSwitchL x := by omega
        have hb_ne1 : b ≠ natToBitVec (basisSwitchL x) 1 := by
          intro hb1
          rcases hbad with hge | ⟨s, hs⟩
          · rw [hb1, bitVecToNat_natToBitVec h1_lt] at hge; omega
          · have hs0 : s = 0 := Subsingleton.elim s 0
            rw [hs0, hw0, hb1, bitVecToNat_natToBitVec h1_lt] at hs; omega
        have hb_ne2 : b ≠ natToBitVec (basisSwitchL x) 2 := by
          intro hb2
          rcases hbad with hge | ⟨s, hs⟩
          · rw [hb2, bitVecToNat_natToBitVec h2_lt] at hge; omega
          · have hs0 : s = 0 := Subsingleton.elim s 0
            rw [hs0, hw0, hb2, bitVecToNat_natToBitVec h2_lt] at hs; omega
        rw [hws]
        cases hy0 : y ⟨0, zero_lt_basisSwitchM x⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact if_false_eq (fun h => hb_ne1 h.2.2.1)
        · simp only [↓reduceIte]
          exact if_false_eq (fun h => hb_ne2 h.2.2.1)
      · exact if_false_eq (fun h => hw0 h.1)
    · rw [if_false_eq hws]

/-! ## 4. Prefix/Outcome Operators on `(0, 1)` and `(0, 2)`, Completeness, Adaptivity, and Soundness -/

/-- Query path `(0, 1)` inside `Fin (basisSwitchM x)`. -/
def basisSwitchWires01 (x : List Bool) : Fin 2 ↪ Fin (basisSwitchM x) where
  toFun a :=
    if a.val = 0 then ⟨0, by dsimp [basisSwitchM]; omega⟩
    else ⟨1, by dsimp [basisSwitchM]; omega⟩
  inj' a b hab := by
    have ha : a.val = 0 ∨ a.val = 1 := by omega
    have hb : b.val = 0 ∨ b.val = 1 := by omega
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · exact Fin.ext (ha0.trans hb0.symm)
    · simp [ha0, hb1] at hab
    · simp [ha1, hb0] at hab
    · exact Fin.ext (ha1.trans hb1.symm)

/-- Query path `(0, 2)` inside `Fin (basisSwitchM x)`. -/
def basisSwitchWires02 (x : List Bool) : Fin 2 ↪ Fin (basisSwitchM x) where
  toFun a :=
    if a.val = 0 then ⟨0, by dsimp [basisSwitchM]; omega⟩
    else ⟨2, by dsimp [basisSwitchM]; omega⟩
  inj' a b hab := by
    have ha : a.val = 0 ∨ a.val = 1 := by omega
    have hb : b.val = 0 ∨ b.val = 1 := by omega
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · exact Fin.ext (ha0.trans hb0.symm)
    · simp [ha0, hb1] at hab
    · simp [ha1, hb0] at hab
    · exact Fin.ext (ha1.trans hb1.symm)

private lemma basisSwitchWires01_ne_02 (x : List Bool) :
    basisSwitchWires01 x ≠ basisSwitchWires02 x := by
  intro h
  have h1 := congrArg (fun w : Fin 2 ↪ Fin (basisSwitchM x) => (w 1).val) h
  simp [basisSwitchWires01, basisSwitchWires02] at h1

private lemma prefix2_wires01_apply (x : List Bool)
    (ws : AdaptiveWorkspace (basisSwitchL x) 1)
    (z y : QubitBasis (basisSwitchM x)) :
    adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2)
        (basisSwitchWires01 x) (ws, z) y =
      if z = y ∧ y ⟨0, zero_lt_basisSwitchM x⟩ = false ∧
          ws.1 = natToBitVec (basisSwitchL x) 1 ∧ ws.2.1 = false then
        if decide (x.head? = some true) then
          if ws.2.2 = zeroQubits 1 then 1 else 0
        else
          ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else 0 := by
  have hML : basisSwitchM x ≤ 2 ^ basisSwitchL x := basisSwitchM_le_two_pow_L x
  have h1_ne_2 : natToBitVec (basisSwitchL x) 1 ≠ natToBitVec (basisSwitchL x) 2 := by
    intro heq
    have hbn := congrArg bitVecToNat heq
    have hM3 : 3 ≤ basisSwitchM x := by dsimp [basisSwitchM]; omega
    rw [bitVecToNat_natToBitVec (by omega), bitVecToNat_natToBitVec (by omega)] at hbn
    omega
  have h2 : adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2) (basisSwitchWires01 x) =
      ((adaptiveIdxProj (basisSwitchL x) 1
          (natToBitVec (basisSwitchL x) (basisSwitchWires01 x ⟨1, Nat.lt_succ_self 1⟩).val)) ⊗ₖ
        (1 : Matrix (QubitBasis (basisSwitchM x)) (QubitBasis (basisSwitchM x)) ℂ)) *
      embedLocalOp (prefixWires (Nat.le_succ 1) (basisSwitchWires01 x))
        ((basisSwitchVerifier x).stage 1) *
      adaptivePrefixOp (basisSwitchVerifier x) 1 (Nat.le_succ 1)
        (prefixWires (Nat.le_succ 1) (basisSwitchWires01 x)) := rfl
  rw [h2]
  dsimp only [adaptiveIdxProj]
  erw [Matrix.mul_assoc, diagProj_kronecker_one_mul_apply, stage1_embed_prefix1_apply]
  have hw0 : (prefixWires (Nat.le_succ 1) (basisSwitchWires01 x) 0).val = 0 := rfl
  have hw1 : (basisSwitchWires01 x ⟨1, Nat.lt_succ_self 1⟩).val = 1 := rfl
  rw [hw0, hw1]
  by_cases hws1 : ws.1 = natToBitVec (basisSwitchL x) 1
  · rw [if_true_eq hws1, hws1]
    cases hy0 : y ⟨0, zero_lt_basisSwitchM x⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    · simp only [↓reduceIte, Bool.true_eq_false]
      rw [if_false_eq (fun h => h1_ne_2 h.2.2.1), if_false_eq (fun h => h.2.1)]
  · rw [if_false_eq hws1, if_false_eq (fun h => hws1 h.2.2.1)]

private lemma prefix2_wires02_apply (x : List Bool)
    (ws : AdaptiveWorkspace (basisSwitchL x) 1)
    (z y : QubitBasis (basisSwitchM x)) :
    adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2)
        (basisSwitchWires02 x) (ws, z) y =
      if z = y ∧ y ⟨0, zero_lt_basisSwitchM x⟩ = true ∧
          ws.1 = natToBitVec (basisSwitchL x) 2 ∧ ws.2.1 = false then
        if decide (x.head? = some true) then
          if ws.2.2 = zeroQubits 1 then 1 else 0
        else
          ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else 0 := by
  have hML : basisSwitchM x ≤ 2 ^ basisSwitchL x := basisSwitchM_le_two_pow_L x
  have h2_ne_1 : natToBitVec (basisSwitchL x) 2 ≠ natToBitVec (basisSwitchL x) 1 := by
    intro heq
    have hbn := congrArg bitVecToNat heq
    have hM3 : 3 ≤ basisSwitchM x := by dsimp [basisSwitchM]; omega
    rw [bitVecToNat_natToBitVec (by omega), bitVecToNat_natToBitVec (by omega)] at hbn
    omega
  have h2 : adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2) (basisSwitchWires02 x) =
      ((adaptiveIdxProj (basisSwitchL x) 1
          (natToBitVec (basisSwitchL x) (basisSwitchWires02 x ⟨1, Nat.lt_succ_self 1⟩).val)) ⊗ₖ
        (1 : Matrix (QubitBasis (basisSwitchM x)) (QubitBasis (basisSwitchM x)) ℂ)) *
      embedLocalOp (prefixWires (Nat.le_succ 1) (basisSwitchWires02 x))
        ((basisSwitchVerifier x).stage 1) *
      adaptivePrefixOp (basisSwitchVerifier x) 1 (Nat.le_succ 1)
        (prefixWires (Nat.le_succ 1) (basisSwitchWires02 x)) := rfl
  rw [h2]
  dsimp only [adaptiveIdxProj]
  erw [Matrix.mul_assoc, diagProj_kronecker_one_mul_apply, stage1_embed_prefix1_apply]
  have hw0 : (prefixWires (Nat.le_succ 1) (basisSwitchWires02 x) 0).val = 0 := rfl
  have hw1 : (basisSwitchWires02 x ⟨1, Nat.lt_succ_self 1⟩).val = 2 := rfl
  rw [hw0, hw1]
  by_cases hws1 : ws.1 = natToBitVec (basisSwitchL x) 2
  · rw [if_true_eq hws1, hws1]
    cases hy0 : y ⟨0, zero_lt_basisSwitchM x⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [if_false_eq (fun h => h2_ne_1 h.2.2.1), if_false_eq (fun h => h.2.1)]
    · simp only [↓reduceIte, true_and]
  · rw [if_false_eq hws1, if_false_eq (fun h => hws1 h.2.2.1)]

private lemma isDensityMatrix_pureDensityMatrix
    {α : Type*} [Fintype α] [DecidableEq α] (ψ : α → ℂ)
    (hnorm : ∑ x : α, Complex.normSq (ψ x) = 1) :
    IsDensityMatrix (pureDensityMatrix ψ) := by
  refine ⟨?_, ?_⟩
  · let rowΨ : Matrix Unit α ℂ := fun _ y => star (ψ y)
    have hgram : pureDensityMatrix ψ = rowΨᴴ * rowΨ := by
      ext x y
      rw [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.conjTranspose_apply]
      dsimp [pureDensityMatrix, rowΨ]
      change ψ x * star (ψ y) = star (star (ψ x)) * star (ψ y)
      rw [star_star]
    rw [hgram]
    exact Matrix.posSemidef_conjTranspose_mul_self rowΨ
  · rw [Matrix.trace]
    have hterm : ∀ x : α, (pureDensityMatrix ψ).diag x = (Complex.normSq (ψ x) : ℂ) := by
      intro x
      simp [Matrix.diag_apply, pureDensityMatrix, RCLike.star_def, Complex.mul_conj]
    simp_rw [hterm, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]

private lemma trace_conjTranspose_mul_pureDensityMatrix
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix β α ℂ) (ψ : α → ℂ) :
    (Aᴴ * A * pureDensityMatrix ψ).trace.re =
      ∑ u : β, Complex.normSq ((A *ᵥ ψ) u) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᴴ (A * pureDensityMatrix ψ)]
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hdiag : (A * pureDensityMatrix ψ * Aᴴ) u u =
      (A *ᵥ ψ) u * star ((A *ᵥ ψ) u) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureDensityMatrix, Matrix.of_apply,
      Matrix.mulVec, dotProduct, RCLike.star_def, map_sum, map_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [Matrix.diag_apply, hdiag, RCLike.star_def, Complex.mul_conj]
  exact Complex.ofReal_re _

private lemma genuine_adaptivity_yes {x : List Bool}
    (hx : x ∈ adaptiveBasisSwitchPromise.yes) :
    let ρ0 := pureDensityMatrix (fun z : QubitBasis (basisSwitchM x) =>
      if z = zeroQubits (basisSwitchM x) then (1 : ℂ) else 0)
    let ρ1 := pureDensityMatrix (fun z : QubitBasis (basisSwitchM x) =>
      if z = (fun _ => true) then (1 : ℂ) else 0)
    (basisSwitchVerifier x).pathProb ρ0 (basisSwitchWires01 x) = 1 ∧
    (basisSwitchVerifier x).pathProb ρ1 (basisSwitchWires01 x) = 0 := by
  have hYes : decide (x.head? = some true) = true := decide_eq_true hx
  let P := adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2)
    (basisSwitchWires01 x)
  let ψ0 : QubitBasis (basisSwitchM x) → ℂ :=
    fun z => if z = zeroQubits (basisSwitchM x) then 1 else 0
  let ψ1 : QubitBasis (basisSwitchM x) → ℂ :=
    fun z => if z = (fun _ => true) then 1 else 0
  dsimp [AdaptiveQPCPVerifier.pathProb]
  rw [trace_conjTranspose_mul_pureDensityMatrix, trace_conjTranspose_mul_pureDensityMatrix]
  refine ⟨?_, ?_⟩
  · let u₀ : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis (basisSwitchM x) :=
      ((natToBitVec (basisSwitchL x) 1, false, zeroQubits 1), zeroQubits (basisSwitchM x))
    rw [Finset.sum_eq_single u₀]
    · have hval : (P *ᵥ ψ0) u₀ = 1 := by
        dsimp only [Matrix.mulVec, dotProduct, ψ0]
        rw [Finset.sum_eq_single (zeroQubits (basisSwitchM x))]
        · dsimp [P, u₀]
          rw [prefix2_wires01_apply]
          simp [hYes, zeroQubits]
        · intro y _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hval]; simp
    · rintro ⟨ws, z⟩ _ hne
      have hval : (P *ᵥ ψ0) (ws, z) = 0 := by
        dsimp only [Matrix.mulVec, dotProduct, ψ0]
        rw [Finset.sum_eq_single (zeroQubits (basisSwitchM x))]
        · dsimp [P]
          rw [prefix2_wires01_apply]
          simp only [hYes, ↓reduceIte, mul_one]
          by_cases hzz : z = zeroQubits (basisSwitchM x)
          · subst hzz
            rcases ws with ⟨idx, out, anc⟩
            by_cases hws : idx = natToBitVec (basisSwitchL x) 1 ∧ out = false ∧ anc = zeroQubits 1
            · rcases hws with ⟨rfl, rfl, rfl⟩
              exact False.elim (hne rfl)
            · by_cases h12 : idx = natToBitVec (basisSwitchL x) 1 ∧ out = false
              · rcases h12 with ⟨rfl, rfl⟩
                have hanc : anc ≠ zeroQubits 1 := fun ha => hws ⟨rfl, rfl, ha⟩
                simp [hanc]
              · have hn : ¬ (zeroQubits (basisSwitchM x) = zeroQubits (basisSwitchM x) ∧
                    (zeroQubits (basisSwitchM x)) ⟨0, zero_lt_basisSwitchM x⟩ = false ∧
                    idx = natToBitVec (basisSwitchL x) 1 ∧ out = false) :=
                  fun h => h12 ⟨h.2.2.1, h.2.2.2⟩
                rw [if_false_eq hn]
          · simp [hzz]
        · intro y _ hne'; simp [hne']
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hval]; simp
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun ⟨ws, z⟩ _ => ?_
    have hval : (P *ᵥ ψ1) (ws, z) = 0 := by
      dsimp only [Matrix.mulVec, dotProduct, ψ1]
      rw [Finset.sum_eq_single (fun _ : Fin (basisSwitchM x) => true)]
      · dsimp [P]
        rw [prefix2_wires01_apply]
        simp
      · intro y _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hval]; simp

/-- The `4` computational basis states supporting the honest YES witness
`|+⟩_0 ⊗ |0⟩_1 ⊗ |+⟩_2 ⊗ |0^{M-3}⟩`. -/
private def honestBasisState (x : List Bool) (b₀ b₂ : Bool) : QubitBasis (basisSwitchM x) :=
  fun i => if i.val = 0 then b₀ else if i.val = 2 then b₂ else false

private lemma honestBasisState_inj (x : List Bool) :
    Function.Injective (fun p : Bool × Bool => honestBasisState x p.1 p.2) := by
  rintro ⟨b₀, b₂⟩ ⟨c₀, c₂⟩ h
  have h0 := congrFun h ⟨0, zero_lt_basisSwitchM x⟩
  have h2 := congrFun h ⟨2, two_lt_basisSwitchM x⟩
  dsimp [honestBasisState] at h0 h2
  exact Prod.ext h0 h2

private lemma mem_honestSupport_iff (x : List Bool) (y : QubitBasis (basisSwitchM x)) :
    (y ⟨1, one_lt_basisSwitchM x⟩ = false ∧
      ∀ i : Fin (basisSwitchM x), 3 ≤ i.val → y i = false) ↔
    y ∈ Finset.image (fun p : Bool × Bool => honestBasisState x p.1 p.2) Finset.univ := by
  constructor
  · rintro ⟨hy1, hy3⟩
    rw [Finset.mem_image]
    refine ⟨(y ⟨0, zero_lt_basisSwitchM x⟩,
             y ⟨2, two_lt_basisSwitchM x⟩), Finset.mem_univ _, ?_⟩
    funext i
    dsimp [honestBasisState]
    by_cases h0 : i.val = 0
    · rw [if_true_eq h0]; exact congrArg y (Fin.ext h0).symm
    · rw [if_false_eq h0]
      by_cases h2 : i.val = 2
      · rw [if_true_eq h2]; exact congrArg y (Fin.ext h2).symm
      · rw [if_false_eq h2]
        by_cases h1 : i.val = 1
        · have hi1 : i = ⟨1, one_lt_basisSwitchM x⟩ := Fin.ext h1
          rw [hi1]; exact hy1.symm
        · exact (hy3 i (by omega)).symm
  · intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨⟨b₀, b₂⟩, _, rfl⟩
    refine ⟨by simp [honestBasisState], fun i hi => ?_⟩
    dsimp [honestBasisState]
    have h0 : i.val ≠ 0 := by omega
    have h2 : i.val ≠ 2 := by omega
    simp [h0, h2]

/-- Honest YES witness vector `|+⟩_0 ⊗ |0⟩_1 ⊗ |+⟩_2 ⊗ |0^{M-3}⟩` (amplitude `1 / 2` on each of the
`4` basis states `honestBasisState x b₀ b₂`). -/
private noncomputable def basisSwitchHonestVec (x : List Bool) : QubitBasis (basisSwitchM x) → ℂ :=
  fun y =>
    if y ⟨1, one_lt_basisSwitchM x⟩ = false ∧
        ∀ i : Fin (basisSwitchM x), 3 ≤ i.val → y i = false then
      (1 / 2 : ℂ)
    else 0

private lemma isDensityMatrix_basisSwitchHonest (x : List Bool) :
    IsDensityMatrix (pureDensityMatrix (basisSwitchHonestVec x)) := by
  refine isDensityMatrix_pureDensityMatrix _ ?_
  let S := Finset.image (fun p : Bool × Bool => honestBasisState x p.1 p.2) Finset.univ
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_image (fun a _ b _ hab => honestBasisState_inj x hab),
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    have hval : ∀ b₀ b₂ : Bool,
        Complex.normSq (basisSwitchHonestVec x (honestBasisState x b₀ b₂)) = 1 / 4 := by
      intro b₀ b₂
      have hmem : honestBasisState x b₀ b₂ ∈ S :=
        Finset.mem_image.mpr ⟨(b₀, b₂), Finset.mem_univ _, rfl⟩
      have hcond := (mem_honestSupport_iff x _).mpr hmem
      dsimp only [basisSwitchHonestVec]
      rw [if_true_eq hcond]
      norm_num
    simp only [hval]
    norm_num
  · intro y _ hynot
    have hn : ¬ (y ⟨1, one_lt_basisSwitchM x⟩ = false ∧
        ∀ i : Fin (basisSwitchM x), 3 ≤ i.val → y i = false) :=
      fun h => hynot ((mem_honestSupport_iff x y).mp h)
    dsimp only [basisSwitchHonestVec]
    rw [if_false_eq hn]
    simp

private lemma yes_outcome01_true_apply (x : List Bool)
    (hYes : decide (x.head? = some true) = true)
    (ws : AdaptiveWorkspace (basisSwitchL x) 1)
    (z y : QubitBasis (basisSwitchM x)) :
    adaptiveOutcomeOp (basisSwitchVerifier x)
        (basisSwitchWires01 x) true (ws, z) y =
      if ws = (natToBitVec (basisSwitchL x) 1, true, zeroQubits 1) ∧
          z = y ∧
          y ⟨0, zero_lt_basisSwitchM x⟩ = false ∧
          y ⟨1, one_lt_basisSwitchM x⟩ = false then
        1
      else 0 := by
  let ws_pre : AdaptiveWorkspace (basisSwitchL x) 1 :=
    (natToBitVec (basisSwitchL x) 1, false, zeroQubits 1)
  let c₂ : AdaptiveWorkspace (basisSwitchL x) 1 → QubitBasis (basisSwitchM x) → ℂ := fun ws' q =>
    if ws' = ws_pre ∧ q ⟨0, zero_lt_basisSwitchM x⟩ = false then 1 else 0
  have hpref : adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2)
      (basisSwitchWires01 x) =
      Matrix.of (fun (p : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis (basisSwitchM x))
          (q : QubitBasis (basisSwitchM x)) =>
        if p.2 = q then c₂ p.1 q else 0) := by
    ext ⟨ws', z'⟩ q
    change adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2) (basisSwitchWires01 x) (ws', z') q =
      if z' = q then c₂ ws' q else 0
    rw [prefix2_wires01_apply]
    simp only [hYes, ↓reduceIte]
    dsimp only [c₂, ws_pre]
    by_cases hzq : z' = q
    · subst hzq
      rw [if_true_eq rfl]
      rcases ws' with ⟨idx', out', anc'⟩
      by_cases hy0 : z' ⟨0, zero_lt_basisSwitchM x⟩ = false
      · by_cases hio : idx' = natToBitVec (basisSwitchL x) 1 ∧ out' = false
        · rcases hio with ⟨rfl, rfl⟩
          rw [if_true_eq ⟨rfl, hy0, rfl, rfl⟩]
          by_cases ha : anc' = zeroQubits 1
          · subst ha
            have hc1 : ((natToBitVec (basisSwitchL x) 1, false, zeroQubits 1) :
                AdaptiveWorkspace (basisSwitchL x) 1) = ws_pre ∧
              z' ⟨0, zero_lt_basisSwitchM x⟩ = false := ⟨rfl, hy0⟩
            rw [if_true_eq (rfl : zeroQubits 1 = zeroQubits 1), if_true_eq hc1]
          · rw [if_false_eq ha, if_false_eq (fun h => ha (congrArg (fun u => u.2.2) h.1))]
        · rw [if_false_eq (fun h => hio ⟨h.2.2.1, h.2.2.2⟩),
            if_false_eq (fun h => hio ⟨congrArg (fun u => u.1) h.1, congrArg (fun u => u.2.1) h.1⟩)]
      · rw [if_false_eq (fun h => hy0 h.2.1), if_false_eq (fun h => hy0 h.2)]
    · rw [if_false_eq hzq, if_false_eq (fun h => hzq h.1)]
  dsimp only [adaptiveOutcomeOp, adaptiveOutProj]
  erw [Matrix.mul_assoc, diagProj_kronecker_one_mul_apply, hpref,
    embedLocalOp_mul_diagProof_apply (c := c₂)]
  rcases ws with ⟨idx, out, anc⟩
  by_cases hout : out = true
  · subst hout
    simp only [↓reduceIte]
    by_cases hcompl : ∀ j : Fin (basisSwitchM x),
        (∀ a : Fin 2, basisSwitchWires01 x a ≠ j) → z j = y j
    · rw [if_true_eq hcompl, Finset.sum_eq_single ws_pre]
      · dsimp only [c₂, ws_pre]
        by_cases hy0 : y ⟨0, zero_lt_basisSwitchM x⟩ = false
        · rw [if_true_eq ⟨rfl, hy0⟩, mul_one]
          erw [stage2_yes_apply_trueOut x hYes]
          have hw0 : basisSwitchWires01 x 0 = ⟨0, zero_lt_basisSwitchM x⟩ := rfl
          have hw1 : basisSwitchWires01 x 1 = ⟨1, one_lt_basisSwitchM x⟩ := rfl
          rw [hw0, hw1, hy0]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hzy : z = y
          · subst hzy
            by_cases hy1 : z ⟨1, one_lt_basisSwitchM x⟩ = false
            · by_cases hia : idx = natToBitVec (basisSwitchL x) 1 ∧ anc = zeroQubits 1
              · rcases hia with ⟨rfl, rfl⟩
                have hlhs : natToBitVec (basisSwitchL x) 1 = natToBitVec (basisSwitchL x) 1 ∧
                    zeroQubits 1 = zeroQubits 1 ∧
                    z ⟨0, zero_lt_basisSwitchM x⟩ = false ∧
                    z ⟨1, one_lt_basisSwitchM x⟩ = false := ⟨rfl, rfl, hy0, hy1⟩
                have hrhs : ((natToBitVec (basisSwitchL x) 1, true, zeroQubits 1) :
                      AdaptiveWorkspace (basisSwitchL x) 1) =
                    (natToBitVec (basisSwitchL x) 1, true, zeroQubits 1) ∧
                    z = z ∧ True ∧
                    z ⟨1, one_lt_basisSwitchM x⟩ = false := ⟨rfl, rfl, trivial, hy1⟩
                rw [if_true_eq hlhs, if_true_eq hy1, if_true_eq hrhs]
              · rw [if_false_eq (fun h => hia ⟨h.1, h.2.1⟩),
                  if_false_eq (fun h => hia ⟨congrArg (fun u => u.1) h.1, congrArg (fun u => u.2.2) h.1⟩)]
            · rw [if_false_eq (fun h => hy1 h.2.2.2), if_false_eq (fun h => hy1 h.2.2.2)]
          · have hnot : ¬ (z ⟨0, zero_lt_basisSwitchM x⟩ = false ∧
                z ⟨1, one_lt_basisSwitchM x⟩ = false ∧
                y ⟨1, one_lt_basisSwitchM x⟩ = false) := by
              rintro ⟨hz0, hz1, hy1⟩
              apply hzy; funext j
              by_cases hj0 : j = ⟨0, zero_lt_basisSwitchM x⟩
              · subst hj0; exact hz0.trans hy0.symm
              · by_cases hj1 : j = ⟨1, one_lt_basisSwitchM x⟩
                · subst hj1; exact hz1.trans hy1.symm
                · exact hcompl j fun a => by
                    have ha : a = 0 ∨ a = 1 := by
                      have : a.val = 0 ∨ a.val = 1 := by omega
                      rcases this with h | h
                      · left; exact Fin.ext h
                      · right; exact Fin.ext h
                    rcases ha with rfl | rfl
                    · exact Ne.symm hj0
                    · exact Ne.symm hj1
            have hrhs_ne : ¬ (((idx, true, anc) : AdaptiveWorkspace (basisSwitchL x) 1) =
                (natToBitVec (basisSwitchL x) 1, true, zeroQubits 1) ∧
                z = y ∧ True ∧ y ⟨1, one_lt_basisSwitchM x⟩ = false) :=
              fun h => hzy h.2.1
            rw [if_false_eq hrhs_ne]
            by_cases hc : idx = natToBitVec (basisSwitchL x) 1 ∧ anc = zeroQubits 1 ∧
                z ⟨0, zero_lt_basisSwitchM x⟩ = false ∧
                z ⟨1, one_lt_basisSwitchM x⟩ = false
            · rw [if_true_eq hc, if_false_eq (fun hy1 => hnot ⟨hc.2.2.1, hc.2.2.2, hy1⟩)]
            · rw [if_false_eq hc]
        · rw [if_false_eq (fun h => hy0 h.2), mul_zero, if_false_eq (fun h => hy0 h.2.2.1)]
      · intro ws' _ hne; dsimp only [c₂]; rw [if_false_eq (fun h => hne h.1), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hzy : z ≠ y := fun h => hcompl (by subst h; intro _ _; rfl)
      rw [if_false_eq hcompl, if_false_eq (fun h => hzy h.2.1)]
  · rw [if_false_eq hout, if_false_eq (fun h => hout (congrArg (fun u => u.2.1) h.1))]

private lemma yes_outcome02_true_apply (x : List Bool)
    (hYes : decide (x.head? = some true) = true)
    (ws : AdaptiveWorkspace (basisSwitchL x) 1)
    (z y : QubitBasis (basisSwitchM x)) :
    adaptiveOutcomeOp (basisSwitchVerifier x)
        (basisSwitchWires02 x) true (ws, z) y =
      if ws = (natToBitVec (basisSwitchL x) 2, true, zeroQubits 1) ∧
          (∀ j : Fin (basisSwitchM x),
            j ≠ ⟨2, two_lt_basisSwitchM x⟩ → z j = y j) ∧
          z ⟨2, two_lt_basisSwitchM x⟩ = false ∧
          y ⟨0, zero_lt_basisSwitchM x⟩ = true then
        ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else 0 := by
  let ws_pre : AdaptiveWorkspace (basisSwitchL x) 1 :=
    (natToBitVec (basisSwitchL x) 2, false, zeroQubits 1)
  let c₂ : AdaptiveWorkspace (basisSwitchL x) 1 → QubitBasis (basisSwitchM x) → ℂ := fun ws' q =>
    if ws' = ws_pre ∧ q ⟨0, zero_lt_basisSwitchM x⟩ = true then 1 else 0
  have hpref : adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2)
      (basisSwitchWires02 x) =
      Matrix.of (fun (p : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis (basisSwitchM x))
          (q : QubitBasis (basisSwitchM x)) =>
        if p.2 = q then c₂ p.1 q else 0) := by
    ext ⟨ws', z'⟩ q
    change adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2) (basisSwitchWires02 x) (ws', z') q =
      if z' = q then c₂ ws' q else 0
    rw [prefix2_wires02_apply]
    simp only [hYes, ↓reduceIte]
    dsimp only [c₂, ws_pre]
    by_cases hzq : z' = q
    · subst hzq
      rw [if_true_eq rfl]
      rcases ws' with ⟨idx', out', anc'⟩
      by_cases hy0 : z' ⟨0, zero_lt_basisSwitchM x⟩ = true
      · by_cases hio : idx' = natToBitVec (basisSwitchL x) 2 ∧ out' = false
        · rcases hio with ⟨rfl, rfl⟩
          rw [if_true_eq ⟨rfl, hy0, rfl, rfl⟩]
          by_cases ha : anc' = zeroQubits 1
          · subst ha
            have hc2 : ((natToBitVec (basisSwitchL x) 2, false, zeroQubits 1) :
                AdaptiveWorkspace (basisSwitchL x) 1) = ws_pre ∧
              z' ⟨0, zero_lt_basisSwitchM x⟩ = true := ⟨rfl, hy0⟩
            rw [if_true_eq (rfl : zeroQubits 1 = zeroQubits 1), if_true_eq hc2]
          · rw [if_false_eq ha, if_false_eq (fun h => ha (congrArg (fun u => u.2.2) h.1))]
        · rw [if_false_eq (fun h => hio ⟨h.2.2.1, h.2.2.2⟩),
            if_false_eq (fun h => hio ⟨congrArg (fun u => u.1) h.1, congrArg (fun u => u.2.1) h.1⟩)]
      · rw [if_false_eq (fun h => hy0 h.2.1), if_false_eq (fun h => hy0 h.2)]
    · rw [if_false_eq hzq, if_false_eq (fun h => hzq h.1)]
  dsimp only [adaptiveOutcomeOp, adaptiveOutProj]
  erw [Matrix.mul_assoc, diagProj_kronecker_one_mul_apply, hpref,
    embedLocalOp_mul_diagProof_apply (c := c₂)]
  rcases ws with ⟨idx, out, anc⟩
  have hw0 : basisSwitchWires02 x 0 = ⟨0, zero_lt_basisSwitchM x⟩ := rfl
  have hw1 : basisSwitchWires02 x 1 = ⟨2, two_lt_basisSwitchM x⟩ := rfl
  by_cases hout : out = true
  · subst hout
    simp only [↓reduceIte]
    by_cases hcompl : ∀ j : Fin (basisSwitchM x),
        (∀ a : Fin 2, basisSwitchWires02 x a ≠ j) → z j = y j
    · rw [if_true_eq hcompl, Finset.sum_eq_single ws_pre]
      · dsimp only [c₂, ws_pre]
        by_cases hy0 : y ⟨0, zero_lt_basisSwitchM x⟩ = true
        · rw [if_true_eq ⟨rfl, hy0⟩, mul_one]
          erw [stage2_yes_apply_trueOut x hYes]
          rw [hw0, hw1, hy0]
          simp only [↓reduceIte]
          have hall_iff :
              (z ⟨0, zero_lt_basisSwitchM x⟩ = true) ↔
              (∀ j : Fin (basisSwitchM x), j ≠ ⟨2, two_lt_basisSwitchM x⟩ → z j = y j) := by
            constructor
            · intro hz0 j hj2
              by_cases hj0 : j = ⟨0, zero_lt_basisSwitchM x⟩
              · subst hj0; exact hz0.trans hy0.symm
              · exact hcompl j fun a => by
                  have ha : a = 0 ∨ a = 1 := by
                    have : a.val = 0 ∨ a.val = 1 := by omega
                    rcases this with h | h
                    · left; exact Fin.ext h
                    · right; exact Fin.ext h
                  rcases ha with rfl | rfl
                  · exact Ne.symm hj0
                  · exact Ne.symm hj2
            · intro hall
              exact (hall ⟨0, zero_lt_basisSwitchM x⟩ (by intro h; cases h)).trans hy0
          by_cases hws : idx = natToBitVec (basisSwitchL x) 2 ∧ anc = zeroQubits 1
          · rcases hws with ⟨rfl, rfl⟩
            by_cases hz2 : z ⟨2, two_lt_basisSwitchM x⟩ = false
            · by_cases hz0 : z ⟨0, zero_lt_basisSwitchM x⟩ = true
              · have hall := hall_iff.mp hz0
                have hlhs : natToBitVec (basisSwitchL x) 2 = natToBitVec (basisSwitchL x) 2 ∧
                    zeroQubits 1 = zeroQubits 1 ∧
                    z ⟨0, zero_lt_basisSwitchM x⟩ = true ∧
                    z ⟨2, two_lt_basisSwitchM x⟩ = false := ⟨rfl, rfl, hz0, hz2⟩
                have hrhs : ((natToBitVec (basisSwitchL x) 2, true, zeroQubits 1) :
                      AdaptiveWorkspace (basisSwitchL x) 1) =
                    (natToBitVec (basisSwitchL x) 2, true, zeroQubits 1) ∧
                    (∀ j : Fin (basisSwitchM x), j ≠ ⟨2, two_lt_basisSwitchM x⟩ → z j = y j) ∧
                    z ⟨2, two_lt_basisSwitchM x⟩ = false ∧ True := ⟨rfl, hall, hz2, trivial⟩
                rw [if_true_eq hlhs, if_true_eq hrhs]
              · have hnall : ¬ ∀ j : Fin (basisSwitchM x),
                    j ≠ ⟨2, two_lt_basisSwitchM x⟩ → z j = y j :=
                  fun hall => hz0 (hall_iff.mpr hall)
                rw [if_false_eq (fun h => hz0 h.2.2.1), if_false_eq (fun h => hnall h.2.1)]
            · rw [if_false_eq (fun h => hz2 h.2.2.2), if_false_eq (fun h => hz2 h.2.2.1)]
          · rw [if_false_eq (fun h => hws ⟨h.1, h.2.1⟩),
              if_false_eq (fun h => hws ⟨congrArg (fun u => u.1) h.1, congrArg (fun u => u.2.2) h.1⟩)]
        · rw [if_false_eq (fun h => hy0 h.2), mul_zero, if_false_eq (fun h => hy0 h.2.2.2)]
      · intro ws' _ hne; dsimp only [c₂]; rw [if_false_eq (fun h => hne h.1), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hnall : ¬ ∀ j : Fin (basisSwitchM x),
          j ≠ ⟨2, two_lt_basisSwitchM x⟩ → z j = y j := by
        intro hall; apply hcompl; intro j hj
        exact hall j (fun h => hj 1 (hw1.trans h.symm))
      rw [if_false_eq hcompl, if_false_eq (fun h => hnall h.2.1)]
  · rw [if_false_eq hout, if_false_eq (fun h => hout (congrArg (fun u => u.2.1) h.1))]

private lemma completeness_yes {x : List Bool}
    (hx : x ∈ adaptiveBasisSwitchPromise.yes) :
    (basisSwitchVerifier x).acceptProb
      (pureDensityMatrix (basisSwitchHonestVec x)) = 1 := by
  have hYes : decide (x.head? = some true) = true := decide_eq_true hx
  let V := (basisSwitchVerifier x)
  let ξ := pureDensityMatrix (basisSwitchHonestVec x)
  have hdm : IsDensityMatrix ξ := isDensityMatrix_basisSwitchHonest x
  have hvalid : ValidDistinctQueries V := validDistinctQueries_adaptiveBasisSwitchGateGen x
  have hsum1 := acceptProb_add_rejectProb_eq_one V hvalid hdm
  have hrej_nn : 0 ≤ V.rejectProb ξ :=
    Finset.sum_nonneg fun w _ => pathOutcomeProb_nonneg V hdm w false
  have hacc_le : V.acceptProb ξ ≤ 1 := by linarith
  -- Lower-bound `V.acceptProb ξ` by `wires01` + `wires02`
  have hpair_le :
      V.pathOutcomeProb ξ (basisSwitchWires01 x) true +
        V.pathOutcomeProb ξ (basisSwitchWires02 x) true ≤
      V.acceptProb ξ := by
    rw [← Finset.sum_pair (f := fun w => V.pathOutcomeProb ξ w true) (basisSwitchWires01_ne_02 x)]
    exact Finset.sum_le_univ_sum_of_nonneg fun w => pathOutcomeProb_nonneg V hdm w true
  -- Branch `(0, 1)` contributes `1 / 2`
  have h01 : V.pathOutcomeProb ξ (basisSwitchWires01 x) true = 1 / 2 := by
    dsimp [AdaptiveQPCPVerifier.pathOutcomeProb, ξ]
    rw [trace_conjTranspose_mul_pureDensityMatrix]
    let ws1 : AdaptiveWorkspace (basisSwitchL x) 1 :=
      (natToBitVec (basisSwitchL x) 1, true, zeroQubits 1)
    let uF := (ws1, honestBasisState x false false)
    let uT := (ws1, honestBasisState x false true)
    have hne_u : uF ≠ uT := by
      intro h
      have := @honestBasisState_inj x (false, false) (false, true) (congrArg Prod.snd h)
      cases this
    rw [← Finset.sum_subset (Finset.subset_univ ({uF, uT} : Finset _)), Finset.sum_pair hne_u]
    · have eval_b : ∀ b₂ : Bool,
          (adaptiveOutcomeOp V (basisSwitchWires01 x) true *ᵥ basisSwitchHonestVec x)
            (ws1, honestBasisState x false b₂) = (1 / 2 : ℂ) := by
        intro b₂
        dsimp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (honestBasisState x false b₂)]
        · rw [yes_outcome01_true_apply x hYes]
          have h0 : honestBasisState x false b₂ ⟨0, zero_lt_basisSwitchM x⟩ = false := rfl
          have h1 : honestBasisState x false b₂ ⟨1, one_lt_basisSwitchM x⟩ = false := rfl
          have hsupp : honestBasisState x false b₂ ⟨1, one_lt_basisSwitchM x⟩ = false ∧
              ∀ i : Fin (basisSwitchM x), 3 ≤ i.val →
                honestBasisState x false b₂ i = false :=
            (mem_honestSupport_iff x _).mpr
              (Finset.mem_image.mpr ⟨(false, b₂), Finset.mem_univ _, rfl⟩)
          have hmatch : ws1 = (natToBitVec (basisSwitchL x) 1, true, zeroQubits 1) ∧
              honestBasisState x false b₂ = honestBasisState x false b₂ ∧
              honestBasisState x false b₂ ⟨0, zero_lt_basisSwitchM x⟩ = false ∧
              honestBasisState x false b₂ ⟨1, one_lt_basisSwitchM x⟩ = false :=
            ⟨rfl, rfl, h0, h1⟩
          dsimp only [basisSwitchHonestVec]
          rw [if_true_eq hmatch, if_true_eq hsupp, one_mul]
        · intro y _ hne
          rw [yes_outcome01_true_apply x hYes]
          have hn : ¬ (ws1 = ws1 ∧ honestBasisState x false b₂ = y ∧
              y ⟨0, zero_lt_basisSwitchM x⟩ = false ∧
              y ⟨1, one_lt_basisSwitchM x⟩ = false) := fun h => hne h.2.1.symm
          rw [if_false_eq hn, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [eval_b false, eval_b true]
      norm_num
    · rintro ⟨ws, z⟩ _ hnot
      have hzero : (adaptiveOutcomeOp V (basisSwitchWires01 x) true *ᵥ basisSwitchHonestVec x)
          (ws, z) = 0 := by
        dsimp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single z]
        · rw [yes_outcome01_true_apply x hYes]
          by_cases h1 : ws = ws1 ∧ z = z ∧
              z ⟨0, zero_lt_basisSwitchM x⟩ = false ∧
              z ⟨1, one_lt_basisSwitchM x⟩ = false
          · rcases h1 with ⟨rfl, _, hz0, hz1⟩
            by_cases hsupp : z ⟨1, one_lt_basisSwitchM x⟩ = false ∧
                ∀ i : Fin (basisSwitchM x), 3 ≤ i.val → z i = false
            · exfalso
              have hmem := (mem_honestSupport_iff x z).mp hsupp
              rw [Finset.mem_image] at hmem
              rcases hmem with ⟨⟨b₀, b₂⟩, _, hzeq⟩
              have hb0 : b₀ = false := by
                have := congrFun hzeq ⟨0, zero_lt_basisSwitchM x⟩
                dsimp [honestBasisState] at this
                exact this.trans hz0
              subst hb0; subst hzeq
              cases b₂
              · exact hnot (by simp [uF])
              · exact hnot (by simp [uT])
            · dsimp only [basisSwitchHonestVec]; rw [if_false_eq hsupp, mul_zero]
          · rw [if_false_eq h1, zero_mul]
        · intro y _ hne
          rw [yes_outcome01_true_apply x hYes]
          have hn : ¬ (ws = ws1 ∧ z = y ∧
              y ⟨0, zero_lt_basisSwitchM x⟩ = false ∧
              y ⟨1, one_lt_basisSwitchM x⟩ = false) := fun h => hne h.2.1.symm
          rw [if_false_eq hn, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hzero]; simp
  -- Branch `(0, 2)` contributes `1 / 2`
  have h02 : V.pathOutcomeProb ξ (basisSwitchWires02 x) true = 1 / 2 := by
    dsimp [AdaptiveQPCPVerifier.pathOutcomeProb, ξ]
    rw [trace_conjTranspose_mul_pureDensityMatrix]
    let ws2 : AdaptiveWorkspace (basisSwitchL x) 1 :=
      (natToBitVec (basisSwitchL x) 2, true, zeroQubits 1)
    let uStar := (ws2, honestBasisState x true false)
    rw [Finset.sum_eq_single uStar]
    · have hval : (adaptiveOutcomeOp V (basisSwitchWires02 x) true *ᵥ basisSwitchHonestVec x)
          uStar = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        dsimp only [Matrix.mulVec, dotProduct, uStar]
        let yF := honestBasisState x true false
        let yT := honestBasisState x true true
        have hne_y : yF ≠ yT := fun h => by
          have := @honestBasisState_inj x (true, false) (true, true) h; cases this
        rw [← Finset.sum_subset (Finset.subset_univ ({yF, yT} : Finset _)),
          Finset.sum_pair hne_y]
        · have hy_eval : ∀ b₂ : Bool,
              adaptiveOutcomeOp V (basisSwitchWires02 x) true (ws2, yF)
                (honestBasisState x true b₂) *
                basisSwitchHonestVec x (honestBasisState x true b₂) =
              ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 / 2 : ℂ) := by
            intro b₂
            rw [yes_outcome02_true_apply x hYes]
            have hall : ∀ j : Fin (basisSwitchM x),
                j ≠ ⟨2, two_lt_basisSwitchM x⟩ →
                  yF j = honestBasisState x true b₂ j := by
              intro j hj2
              have hj2v : j.val ≠ 2 := fun hv => hj2 (Fin.ext hv)
              dsimp [yF, honestBasisState]; simp [hj2v]
            have hz2 : yF ⟨2, two_lt_basisSwitchM x⟩ = false := rfl
            have hy0 : honestBasisState x true b₂ ⟨0, zero_lt_basisSwitchM x⟩ = true := rfl
            have hsupp : honestBasisState x true b₂ ⟨1, one_lt_basisSwitchM x⟩ = false ∧
                ∀ i : Fin (basisSwitchM x), 3 ≤ i.val →
                  honestBasisState x true b₂ i = false :=
              (mem_honestSupport_iff x _).mpr
                (Finset.mem_image.mpr ⟨(true, b₂), Finset.mem_univ _, rfl⟩)
            have hmatch : ws2 = (natToBitVec (basisSwitchL x) 2, true, zeroQubits 1) ∧
                (∀ j : Fin (basisSwitchM x), j ≠ ⟨2, two_lt_basisSwitchM x⟩ →
                  yF j = honestBasisState x true b₂ j) ∧
                yF ⟨2, two_lt_basisSwitchM x⟩ = false ∧
                honestBasisState x true b₂ ⟨0, zero_lt_basisSwitchM x⟩ = true :=
              ⟨rfl, hall, hz2, hy0⟩
            dsimp only [basisSwitchHonestVec]
            rw [if_true_eq hmatch, if_true_eq hsupp]
          rw [hy_eval false, hy_eval true]
          ring
        · intro y _ hynot
          rw [yes_outcome02_true_apply x hYes]
          by_cases h1 : ws2 = ws2 ∧
              (∀ j : Fin (basisSwitchM x),
                j ≠ ⟨2, two_lt_basisSwitchM x⟩ → yF j = y j) ∧
              yF ⟨2, two_lt_basisSwitchM x⟩ = false ∧
              y ⟨0, zero_lt_basisSwitchM x⟩ = true
          · rcases h1 with ⟨_, hall, _, hy0⟩
            have hy1 : y ⟨1, one_lt_basisSwitchM x⟩ = false := by
              rw [← hall ⟨1, one_lt_basisSwitchM x⟩ (by intro h; cases h)]
              rfl
            have hy3 : ∀ i : Fin (basisSwitchM x), 3 ≤ i.val → y i = false := by
              intro i hi
              rw [← hall i (by intro h; subst h; change 3 ≤ 2 at hi; omega)]
              dsimp [yF, honestBasisState]
              have h0 : i.val ≠ 0 := by omega
              have h2 : i.val ≠ 2 := by omega
              simp [h0, h2]
            exfalso
            have hmem := (mem_honestSupport_iff x y).mp ⟨hy1, hy3⟩
            rw [Finset.mem_image] at hmem
            rcases hmem with ⟨⟨b₀, b₂⟩, _, hyeq⟩
            have hb0 : b₀ = true := by
              have := congrFun hyeq ⟨0, zero_lt_basisSwitchM x⟩
              dsimp [honestBasisState] at this
              exact this.trans hy0
            subst hb0; subst hyeq
            cases b₂
            · exact hynot (by simp [yF])
            · exact hynot (by simp [yT])
          · rw [if_false_eq h1, zero_mul]
      rw [hval, Complex.normSq_ofReal]
      have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      exact hsq
    · rintro ⟨ws, z⟩ _ hne
      have hzero : (adaptiveOutcomeOp V (basisSwitchWires02 x) true *ᵥ basisSwitchHonestVec x)
          (ws, z) = 0 := by
        dsimp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [yes_outcome02_true_apply x hYes]
        by_cases h1 : ws = ws2 ∧
            (∀ j : Fin (basisSwitchM x),
              j ≠ ⟨2, two_lt_basisSwitchM x⟩ → z j = y j) ∧
            z ⟨2, two_lt_basisSwitchM x⟩ = false ∧
            y ⟨0, zero_lt_basisSwitchM x⟩ = true
        · rcases h1 with ⟨rfl, hall, hz2, hy0⟩
          by_cases hsupp : y ⟨1, one_lt_basisSwitchM x⟩ = false ∧
              ∀ i : Fin (basisSwitchM x), 3 ≤ i.val → y i = false
          · exfalso
            apply hne
            dsimp [uStar]
            congr 1
            funext i
            dsimp [honestBasisState]
            by_cases hi0 : i.val = 0
            · rw [if_true_eq hi0]
              have hi : i = ⟨0, zero_lt_basisSwitchM x⟩ := Fin.ext hi0
              rw [hi, hall _ (by intro h; cases h), hy0]
            · rw [if_false_eq hi0]
              by_cases hi2 : i.val = 2
              · rw [if_true_eq hi2]
                have hi : i = ⟨2, two_lt_basisSwitchM x⟩ := Fin.ext hi2
                rw [hi, hz2]
              · rw [if_false_eq hi2, hall i (fun h => hi2 (congrArg Fin.val h))]
                by_cases hi1 : i.val = 1
                · have hi : i = ⟨1, one_lt_basisSwitchM x⟩ := Fin.ext hi1
                  rw [hi, hsupp.1]
                · exact hsupp.2 i (by omega)
          · dsimp only [basisSwitchHonestVec]; rw [if_false_eq hsupp, mul_zero]
        · rw [if_false_eq h1, zero_mul]
      rw [hzero]; simp
    · intro h; exact False.elim (h (Finset.mem_univ _))
  linarith

private lemma no_outcome01_false_apply (x : List Bool)
    (hNo : decide (x.head? = some true) = false)
    (ws : AdaptiveWorkspace (basisSwitchL x) 1)
    (z y : QubitBasis (basisSwitchM x)) :
    adaptiveOutcomeOp (basisSwitchVerifier x)
        (basisSwitchWires01 x) false (ws, z) y =
      if ws = (natToBitVec (basisSwitchL x) 1, false, fun _ => true) ∧
          z = y ∧ y ⟨0, zero_lt_basisSwitchM x⟩ = false then
        ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else 0 := by
  let c₂ : AdaptiveWorkspace (basisSwitchL x) 1 → QubitBasis (basisSwitchM x) → ℂ := fun ws' q =>
    if ws'.1 = natToBitVec (basisSwitchL x) 1 ∧ ws'.2.1 = false ∧
        q ⟨0, zero_lt_basisSwitchM x⟩ = false then
      ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else 0
  have hpref : adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2)
      (basisSwitchWires01 x) =
      Matrix.of (fun (p : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis (basisSwitchM x))
          (q : QubitBasis (basisSwitchM x)) =>
        if p.2 = q then c₂ p.1 q else 0) := by
    ext ⟨ws', z'⟩ q
    change adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2) (basisSwitchWires01 x) (ws', z') q =
      if z' = q then c₂ ws' q else 0
    rw [prefix2_wires01_apply]
    simp only [hNo, Bool.false_eq_true, ↓reduceIte]
    dsimp only [c₂]
    by_cases hzq : z' = q
    · subst hzq
      rw [if_true_eq rfl]
      by_cases hc : ws'.1 = natToBitVec (basisSwitchL x) 1 ∧ ws'.2.1 = false ∧
          z' ⟨0, zero_lt_basisSwitchM x⟩ = false
      · rw [if_true_eq ⟨rfl, hc.2.2, hc.1, hc.2.1⟩, if_true_eq hc]
      · rw [if_false_eq (fun h => hc ⟨h.2.2.1, h.2.2.2, h.2.1⟩), if_false_eq hc]
    · rw [if_false_eq hzq, if_false_eq (fun h => hzq h.1)]
  dsimp only [adaptiveOutcomeOp, adaptiveOutProj]
  erw [Matrix.mul_assoc, diagProj_kronecker_one_mul_apply, hpref,
    embedLocalOp_mul_diagProof_apply (c := c₂)]
  rcases ws with ⟨idx, out, anc⟩
  by_cases hout : out = false
  · subst hout
    simp only [↓reduceIte]
    by_cases hcompl : ∀ j : Fin (basisSwitchM x),
        (∀ a : Fin 2, basisSwitchWires01 x a ≠ j) → z j = y j
    · rw [if_true_eq hcompl]
      let ancT : QubitBasis 1 := fun _ => true
      rw [Finset.sum_eq_single (natToBitVec (basisSwitchL x) 1, false, ancT)]
      · dsimp only [c₂]
        by_cases hy0 : y ⟨0, zero_lt_basisSwitchM x⟩ = false
        · rw [if_true_eq ⟨rfl, rfl, hy0⟩]
          erw [stage2_no_apply_falseOut x hNo]
          have hw0 : basisSwitchWires01 x 0 = ⟨0, zero_lt_basisSwitchM x⟩ := rfl
          have hbeq : ((fun a : Fin 2 => y (basisSwitchWires01 x a)) 0 == ancT 0) = false := by
            change (y (basisSwitchWires01 x 0) == true) = false
            rw [hw0, hy0]; rfl
          rw [hbeq]
          by_cases hzy : z = y
          · subst hzy
            by_cases hws : idx = natToBitVec (basisSwitchL x) 1 ∧ anc = ancT
            · rcases hws with ⟨rfl, rfl⟩
              have hlhs : ((natToBitVec (basisSwitchL x) 1, false, ancT),
                  fun a => z (basisSwitchWires01 x a)) =
                ((natToBitVec (basisSwitchL x) 1, false, ancT),
                  fun a => z (basisSwitchWires01 x a)) := rfl
              have hrhs : ((natToBitVec (basisSwitchL x) 1, false, ancT) :
                    AdaptiveWorkspace (basisSwitchL x) 1) =
                  (natToBitVec (basisSwitchL x) 1, false, fun _ => true) ∧
                  z = z ∧ z ⟨0, zero_lt_basisSwitchM x⟩ = false := ⟨rfl, rfl, hy0⟩
              rw [if_true_eq hlhs, one_mul, if_true_eq hrhs]
            · rw [if_false_eq (fun h => hws ⟨congrArg (fun u => u.1.1) h, congrArg (fun u => u.1.2.2) h⟩),
                zero_mul,
                if_false_eq (fun h => hws ⟨congrArg (fun u => u.1) h.1, congrArg (fun u => u.2.2) h.1⟩)]
          · have hpf_ne : (fun a : Fin 2 => z (basisSwitchWires01 x a)) ≠
                (fun a : Fin 2 => y (basisSwitchWires01 x a)) := by
              intro hpf; apply hzy; funext j
              by_cases hj0 : j = basisSwitchWires01 x 0
              · subst hj0; exact congrFun hpf 0
              · by_cases hj1 : j = basisSwitchWires01 x 1
                · subst hj1; exact congrFun hpf 1
                · exact hcompl j fun a => by
                    have ha : a = 0 ∨ a = 1 := by
                      have : a.val = 0 ∨ a.val = 1 := by omega
                      rcases this with h | h
                      · left; exact Fin.ext h
                      · right; exact Fin.ext h
                    rcases ha with rfl | rfl
                    · exact Ne.symm hj0
                    · exact Ne.symm hj1
            rw [if_false_eq (fun h => hpf_ne (congrArg Prod.snd h)), zero_mul,
              if_false_eq (fun h => hzy h.2.1)]
        · rw [if_false_eq (fun h => hy0 h.2.2), mul_zero, if_false_eq (fun h => hy0 h.2.2)]
      · rintro ⟨idx', out', anc'⟩ _ hne
        dsimp only [c₂]
        by_cases h1 : idx' = natToBitVec (basisSwitchL x) 1 ∧ out' = false ∧
            y ⟨0, zero_lt_basisSwitchM x⟩ = false
        · rcases h1 with ⟨rfl, rfl, hy0⟩
          have hanc_f : anc' 0 = false := by
            cases ha0 : anc' 0
            · rfl
            · exfalso; apply hne
              congr 2; funext j; have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0; exact ha0
          erw [stage2_no_apply_falseOut x hNo]
          have hw0 : basisSwitchWires01 x 0 = ⟨0, zero_lt_basisSwitchM x⟩ := rfl
          have hbeq : ((fun a : Fin 2 => y (basisSwitchWires01 x a)) 0 == anc' 0) = true := by
            change (y (basisSwitchWires01 x 0) == anc' 0) = true
            rw [hw0, hy0, hanc_f]; rfl
          rw [hbeq]
          have hne_out : ((idx, false, anc), fun a => z (basisSwitchWires01 x a)) ≠
              ((natToBitVec (basisSwitchL x) 1, true, anc'), fun a => y (basisSwitchWires01 x a)) :=
            fun h => Bool.noConfusion (congrArg (fun u => u.1.2.1) h)
          rw [if_false_eq hne_out, zero_mul]
        · rw [if_false_eq h1, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hzy : z ≠ y := fun h => hcompl (by subst h; intro _ _; rfl)
      rw [if_false_eq hcompl, if_false_eq (fun h => hzy h.2.1)]
  · rw [if_false_eq hout, if_false_eq (fun h => hout (congrArg (fun u => u.2.1) h.1))]

private lemma no_outcome02_false_apply (x : List Bool)
    (hNo : decide (x.head? = some true) = false)
    (ws : AdaptiveWorkspace (basisSwitchL x) 1)
    (z y : QubitBasis (basisSwitchM x)) :
    adaptiveOutcomeOp (basisSwitchVerifier x)
        (basisSwitchWires02 x) false (ws, z) y =
      if ws = (natToBitVec (basisSwitchL x) 2, false, fun _ => false) ∧
          z = y ∧ y ⟨0, zero_lt_basisSwitchM x⟩ = true then
        ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else 0 := by
  let c₂ : AdaptiveWorkspace (basisSwitchL x) 1 → QubitBasis (basisSwitchM x) → ℂ := fun ws' q =>
    if ws'.1 = natToBitVec (basisSwitchL x) 2 ∧ ws'.2.1 = false ∧
        q ⟨0, zero_lt_basisSwitchM x⟩ = true then
      ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else 0
  have hpref : adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2)
      (basisSwitchWires02 x) =
      Matrix.of (fun (p : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis (basisSwitchM x))
          (q : QubitBasis (basisSwitchM x)) =>
        if p.2 = q then c₂ p.1 q else 0) := by
    ext ⟨ws', z'⟩ q
    change adaptivePrefixOp (basisSwitchVerifier x) 2 (le_refl 2) (basisSwitchWires02 x) (ws', z') q =
      if z' = q then c₂ ws' q else 0
    rw [prefix2_wires02_apply]
    simp only [hNo, Bool.false_eq_true, ↓reduceIte]
    dsimp only [c₂]
    by_cases hzq : z' = q
    · subst hzq
      rw [if_true_eq rfl]
      by_cases hc : ws'.1 = natToBitVec (basisSwitchL x) 2 ∧ ws'.2.1 = false ∧
          z' ⟨0, zero_lt_basisSwitchM x⟩ = true
      · rw [if_true_eq ⟨rfl, hc.2.2, hc.1, hc.2.1⟩, if_true_eq hc]
      · rw [if_false_eq (fun h => hc ⟨h.2.2.1, h.2.2.2, h.2.1⟩), if_false_eq hc]
    · rw [if_false_eq hzq, if_false_eq (fun h => hzq h.1)]
  dsimp only [adaptiveOutcomeOp, adaptiveOutProj]
  erw [Matrix.mul_assoc, diagProj_kronecker_one_mul_apply, hpref,
    embedLocalOp_mul_diagProof_apply (c := c₂)]
  rcases ws with ⟨idx, out, anc⟩
  by_cases hout : out = false
  · subst hout
    simp only [↓reduceIte]
    by_cases hcompl : ∀ j : Fin (basisSwitchM x),
        (∀ a : Fin 2, basisSwitchWires02 x a ≠ j) → z j = y j
    · rw [if_true_eq hcompl]
      let ancF : QubitBasis 1 := fun _ => false
      rw [Finset.sum_eq_single (natToBitVec (basisSwitchL x) 2, false, ancF)]
      · dsimp only [c₂]
        by_cases hy0 : y ⟨0, zero_lt_basisSwitchM x⟩ = true
        · rw [if_true_eq ⟨rfl, rfl, hy0⟩]
          erw [stage2_no_apply_falseOut x hNo]
          have hw0 : basisSwitchWires02 x 0 = ⟨0, zero_lt_basisSwitchM x⟩ := rfl
          have hbeq : ((fun a : Fin 2 => y (basisSwitchWires02 x a)) 0 == ancF 0) = false := by
            change (y (basisSwitchWires02 x 0) == false) = false
            rw [hw0, hy0]; rfl
          rw [hbeq]
          by_cases hzy : z = y
          · subst hzy
            by_cases hws : idx = natToBitVec (basisSwitchL x) 2 ∧ anc = ancF
            · rcases hws with ⟨rfl, rfl⟩
              have hlhs : ((natToBitVec (basisSwitchL x) 2, false, ancF),
                  fun a => z (basisSwitchWires02 x a)) =
                ((natToBitVec (basisSwitchL x) 2, false, ancF),
                  fun a => z (basisSwitchWires02 x a)) := rfl
              have hrhs : ((natToBitVec (basisSwitchL x) 2, false, ancF) :
                    AdaptiveWorkspace (basisSwitchL x) 1) =
                  (natToBitVec (basisSwitchL x) 2, false, fun _ => false) ∧
                  z = z ∧ z ⟨0, zero_lt_basisSwitchM x⟩ = true := ⟨rfl, rfl, hy0⟩
              rw [if_true_eq hlhs, one_mul, if_true_eq hrhs]
            · rw [if_false_eq (fun h => hws ⟨congrArg (fun u => u.1.1) h, congrArg (fun u => u.1.2.2) h⟩),
                zero_mul,
                if_false_eq (fun h => hws ⟨congrArg (fun u => u.1) h.1, congrArg (fun u => u.2.2) h.1⟩)]
          · have hpf_ne : (fun a : Fin 2 => z (basisSwitchWires02 x a)) ≠
                (fun a : Fin 2 => y (basisSwitchWires02 x a)) := by
              intro hpf; apply hzy; funext j
              by_cases hj0 : j = basisSwitchWires02 x 0
              · subst hj0; exact congrFun hpf 0
              · by_cases hj1 : j = basisSwitchWires02 x 1
                · subst hj1; exact congrFun hpf 1
                · exact hcompl j fun a => by
                    have ha : a = 0 ∨ a = 1 := by
                      have : a.val = 0 ∨ a.val = 1 := by omega
                      rcases this with h | h
                      · left; exact Fin.ext h
                      · right; exact Fin.ext h
                    rcases ha with rfl | rfl
                    · exact Ne.symm hj0
                    · exact Ne.symm hj1
            rw [if_false_eq (fun h => hpf_ne (congrArg Prod.snd h)), zero_mul,
              if_false_eq (fun h => hzy h.2.1)]
        · rw [if_false_eq (fun h => hy0 h.2.2), mul_zero, if_false_eq (fun h => hy0 h.2.2)]
      · rintro ⟨idx', out', anc'⟩ _ hne
        dsimp only [c₂]
        by_cases h1 : idx' = natToBitVec (basisSwitchL x) 2 ∧ out' = false ∧
            y ⟨0, zero_lt_basisSwitchM x⟩ = true
        · rcases h1 with ⟨rfl, rfl, hy0⟩
          have hanc_t : anc' 0 = true := by
            cases ha0 : anc' 0
            · exfalso; apply hne
              congr 2; funext j; have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0; exact ha0
            · rfl
          erw [stage2_no_apply_falseOut x hNo]
          have hw0 : basisSwitchWires02 x 0 = ⟨0, zero_lt_basisSwitchM x⟩ := rfl
          have hbeq : ((fun a : Fin 2 => y (basisSwitchWires02 x a)) 0 == anc' 0) = true := by
            change (y (basisSwitchWires02 x 0) == anc' 0) = true
            rw [hw0, hy0, hanc_t]; rfl
          rw [hbeq]
          have hne_out : ((idx, false, anc), fun a => z (basisSwitchWires02 x a)) ≠
              ((natToBitVec (basisSwitchL x) 2, true, anc'), fun a => y (basisSwitchWires02 x a)) :=
            fun h => Bool.noConfusion (congrArg (fun u => u.1.2.1) h)
          rw [if_false_eq hne_out, zero_mul]
        · rw [if_false_eq h1, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · have hzy : z ≠ y := fun h => hcompl (by subst h; intro _ _; rfl)
      rw [if_false_eq hcompl, if_false_eq (fun h => hzy h.2.1)]
  · rw [if_false_eq hout, if_false_eq (fun h => hout (congrArg (fun u => u.2.1) h.1))]

private lemma soundness_no {x : List Bool}
    (hx : x ∈ adaptiveBasisSwitchPromise.no)
    (ξ : Matrix (QubitBasis (basisSwitchM x)) (QubitBasis (basisSwitchM x)) ℂ)
    (hξ : IsDensityMatrix ξ) :
    (basisSwitchVerifier x).acceptProb ξ ≤ 1 / 2 := by
  have hx_f : x.head? = some false := hx
  have hNo : decide (x.head? = some true) = false := by simp [hx_f]
  let V := (basisSwitchVerifier x)
  have hvalid : ValidDistinctQueries V := validDistinctQueries_adaptiveBasisSwitchGateGen x
  have hsum1 := acceptProb_add_rejectProb_eq_one V hvalid hξ
  have hpair_le :
      V.pathOutcomeProb ξ (basisSwitchWires01 x) false +
        V.pathOutcomeProb ξ (basisSwitchWires02 x) false ≤
      V.rejectProb ξ := by
    rw [← Finset.sum_pair (f := fun w => V.pathOutcomeProb ξ w false) (basisSwitchWires01_ne_02 x)]
    exact Finset.sum_le_univ_sum_of_nonneg fun w => pathOutcomeProb_nonneg V hξ w false
  let B₀₁ := adaptiveOutcomeOp V (basisSwitchWires01 x) false
  let B₀₂ := adaptiveOutcomeOp V (basisSwitchWires02 x) false
  have hsq2 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hsum_op : B₀₁ᴴ * B₀₁ + B₀₂ᴴ * B₀₂ =
      ((1 / 2 : ℂ)) • (1 : Matrix (QubitBasis (basisSwitchM x)) (QubitBasis (basisSwitchM x)) ℂ) := by
    ext y₁ y₂
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    let u₁ : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis (basisSwitchM x) :=
      ((natToBitVec (basisSwitchL x) 1, false, fun _ => true), y₁)
    let u₂ : AdaptiveWorkspace (basisSwitchL x) 1 × QubitBasis (basisSwitchM x) :=
      ((natToBitVec (basisSwitchL x) 2, false, fun _ => false), y₁)
    have ht1 : (∑ u, B₀₁ᴴ y₁ u * B₀₁ u y₂) =
        if y₁ = y₂ ∧ y₁ ⟨0, zero_lt_basisSwitchM x⟩ = false then (1 / 2 : ℂ) else 0 := by
      rw [Finset.sum_eq_single u₁]
      · rw [Matrix.conjTranspose_apply]
        dsimp only [B₀₁, u₁]
        rw [no_outcome01_false_apply x hNo, no_outcome01_false_apply x hNo]
        by_cases hy : y₁ = y₂ ∧ y₁ ⟨0, zero_lt_basisSwitchM x⟩ = false
        · rcases hy with ⟨rfl, hy0⟩
          have h1 : ((natToBitVec (basisSwitchL x) 1, false, fun _ : Fin 1 => true) :
                AdaptiveWorkspace (basisSwitchL x) 1) =
              (natToBitVec (basisSwitchL x) 1, false, fun _ => true) ∧
              y₁ = y₁ ∧ y₁ ⟨0, zero_lt_basisSwitchM x⟩ = false := ⟨rfl, rfl, hy0⟩
          have hrhs : y₁ = y₁ ∧ y₁ ⟨0, zero_lt_basisSwitchM x⟩ = false := ⟨rfl, hy0⟩
          rw [if_true_eq h1, if_true_eq hrhs]
          rw [RCLike.star_def, Complex.conj_ofReal, hsq2]
        · rw [if_false_eq hy]
          have hn2 : ¬ (((natToBitVec (basisSwitchL x) 1, false, fun _ : Fin 1 => true) :
                AdaptiveWorkspace (basisSwitchL x) 1) =
              (natToBitVec (basisSwitchL x) 1, false, fun _ => true) ∧
              y₁ = y₂ ∧ y₂ ⟨0, zero_lt_basisSwitchM x⟩ = false) := by
            rintro ⟨_, rfl, h0⟩; exact hy ⟨rfl, h0⟩
          rw [if_false_eq hn2, mul_zero]
      · rintro ⟨ws, z⟩ _ hne
        rw [Matrix.conjTranspose_apply]
        dsimp only [B₀₁]
        rw [no_outcome01_false_apply x hNo]
        have hn : ¬ (ws = (natToBitVec (basisSwitchL x) 1, false, fun _ => true) ∧
            z = y₁ ∧ y₁ ⟨0, zero_lt_basisSwitchM x⟩ = false) := by
          rintro ⟨rfl, rfl, _⟩; exact hne rfl
        rw [if_false_eq hn]
        erw [star_zero, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have ht2 : (∑ u, B₀₂ᴴ y₁ u * B₀₂ u y₂) =
        if y₁ = y₂ ∧ y₁ ⟨0, zero_lt_basisSwitchM x⟩ = true then (1 / 2 : ℂ) else 0 := by
      rw [Finset.sum_eq_single u₂]
      · rw [Matrix.conjTranspose_apply]
        dsimp only [B₀₂, u₂]
        rw [no_outcome02_false_apply x hNo, no_outcome02_false_apply x hNo]
        by_cases hy : y₁ = y₂ ∧ y₁ ⟨0, zero_lt_basisSwitchM x⟩ = true
        · rcases hy with ⟨rfl, hy0⟩
          have h1 : ((natToBitVec (basisSwitchL x) 2, false, fun _ : Fin 1 => false) :
                AdaptiveWorkspace (basisSwitchL x) 1) =
              (natToBitVec (basisSwitchL x) 2, false, fun _ => false) ∧
              y₁ = y₁ ∧ y₁ ⟨0, zero_lt_basisSwitchM x⟩ = true := ⟨rfl, rfl, hy0⟩
          have hrhs : y₁ = y₁ ∧ y₁ ⟨0, zero_lt_basisSwitchM x⟩ = true := ⟨rfl, hy0⟩
          rw [if_true_eq h1, if_true_eq hrhs]
          rw [RCLike.star_def, Complex.conj_ofReal, hsq2]
        · rw [if_false_eq hy]
          have hn2 : ¬ (((natToBitVec (basisSwitchL x) 2, false, fun _ : Fin 1 => false) :
                AdaptiveWorkspace (basisSwitchL x) 1) =
              (natToBitVec (basisSwitchL x) 2, false, fun _ => false) ∧
              y₁ = y₂ ∧ y₂ ⟨0, zero_lt_basisSwitchM x⟩ = true) := by
            rintro ⟨_, rfl, h0⟩; exact hy ⟨rfl, h0⟩
          rw [if_false_eq hn2, mul_zero]
      · rintro ⟨ws, z⟩ _ hne
        rw [Matrix.conjTranspose_apply]
        dsimp only [B₀₂]
        rw [no_outcome02_false_apply x hNo]
        have hn : ¬ (ws = (natToBitVec (basisSwitchL x) 2, false, fun _ => false) ∧
            z = y₁ ∧ y₁ ⟨0, zero_lt_basisSwitchM x⟩ = true) := by
          rintro ⟨rfl, rfl, _⟩; exact hne rfl
        rw [if_false_eq hn]
        erw [star_zero, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [ht1, ht2]
    by_cases hy : y₁ = y₂
    · subst hy
      cases y₁ ⟨0, zero_lt_basisSwitchM x⟩ <;> simp
    · simp [hy]
  have hhalf :
      V.pathOutcomeProb ξ (basisSwitchWires01 x) false +
        V.pathOutcomeProb ξ (basisSwitchWires02 x) false = 1 / 2 := by
    dsimp [AdaptiveQPCPVerifier.pathOutcomeProb]
    change (B₀₁ᴴ * B₀₁ * ξ).trace.re + (B₀₂ᴴ * B₀₂ * ξ).trace.re = 1 / 2
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.add_mul, hsum_op,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hξ.2, smul_eq_mul, mul_one]
    norm_num
  linarith

/-! ## 5. Main `P`-Uniform and Template-Family Non-Vacuity Instantiations -/

/-- **`P`-Uniform `2`-Query Adaptive Perfect-Completeness Membership of
`adaptiveBasisSwitchPromise`**:
certifies that `UniformAdaptiveQPCP1 2 (fun _ => 1 / 2) adaptiveBasisSwitchPromise` holds with
explicit linear register/gate bounds and polynomial-time `FinStackTM2` circuit generation. -/
theorem adaptiveBasisSwitch_uniformAdaptiveQPCP1 :
    UniformAdaptiveQPCP1 2 (fun _ => (1 / 2 : ℝ)) adaptiveBasisSwitchPromise := by
  refine ⟨Polynomial.X + Polynomial.C 3, Polynomial.C 1, Polynomial.X + Polynomial.C 3,
    Polynomial.C 14, adaptiveBasisSwitchGateGen, encodeGateAdaptive_injective,
    ⟨adaptiveBasisSwitchGateGen_finStackTM2ComputableInPolyTime⟩, ?_,
    validDistinctQueries_adaptiveBasisSwitchGateGen, ?_, ?_⟩
  · intro x
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact ⟨le_refl _, le_refl _, clog2_le_self (x.length + 3),
      totalStageGates_adaptiveBasisSwitchGateGen_le x⟩
  · intro x hx
    exact ⟨pureDensityMatrix (basisSwitchHonestVec x),
      isDensityMatrix_basisSwitchHonest x, completeness_yes hx⟩
  · intro x hx ξ hξ
    exact soundness_no hx ξ hξ

/-- **Complete Infinite Non-Vacuity & End-to-End Instantiation Theorem**:
1. Both `adaptiveBasisSwitchPromise.yes` and `adaptiveBasisSwitchPromise.no` are infinite;
2. Across **every** `x ∈ adaptiveBasisSwitchPromise.yes`, `adaptiveBasisSwitchGateGen x` is
   **genuinely adaptive**: the probability of following query path `(0, 1)` is `1` on `|0⋯0⟩` and
   `0` on `|1⋯1⟩`;
3. Applying `uniform_adaptive_to_nonadaptive_perfect_completeness` yields a constant-query
   `P`-uniform non-adaptive verifier family in
   `UniformNonAdaptiveQPCP1 (amplificationRounds 2 (1 / 2) (1 / 3) * 2) (fun _ => 1 / 3)` with
   exact perfect completeness `c' = 1` and untouched single-copy witness restoration
   `outputWitnessState ξ = ξ`;
4. Applying `qpcp_adaptive_perfect_completeness_to_nonadaptive_family` yields the corresponding
   black-box template-compiled family decision and polynomial template-length certificates. -/
theorem adaptiveBasisSwitch_nonvacuity :
    adaptiveBasisSwitchPromise.yes.Infinite ∧
    adaptiveBasisSwitchPromise.no.Infinite ∧
    (∀ x ∈ adaptiveBasisSwitchPromise.yes,
      let ρ0 := pureDensityMatrix (fun z : QubitBasis (basisSwitchM x) =>
        if z = zeroQubits (basisSwitchM x) then (1 : ℂ) else 0)
      let ρ1 := pureDensityMatrix (fun z : QubitBasis (basisSwitchM x) =>
        if z = (fun _ => true) then (1 : ℂ) else 0)
      (adaptiveBasisSwitchGateGen x).toVerifier.pathProb ρ0 (basisSwitchWires01 x) = 1 ∧
      (adaptiveBasisSwitchGateGen x).toVerifier.pathProb ρ1 (basisSwitchWires01 x) = 0) ∧
    Function.Injective (@encodeTimedGateAdaptive 2) ∧
    UniformNonAdaptiveQPCP1 (amplificationRounds 2 (1 / 2 : ℝ) (1 / 3 : ℝ) * 2)
      (fun _ => (1 / 3 : ℝ)) adaptiveBasisSwitchPromise ∧
    (let R := amplificationRounds 2 (1 / 2 : ℝ) (1 / 3 : ℝ)
     let T : List Bool → ℕ := fun x => requiredDummyTrials (basisSwitchM x) 2 (1 / 2 : ℝ)
     let w' : List Bool → ℕ := fun x =>
       compiledWorkspaceWidth (basisSwitchM x) 2 1 (basisSwitchL x) R (T x)
     let V_NA : ∀ x : List Bool,
         NonAdaptiveQPCPVerifier (basisSwitchM x) (min (R * 2) (basisSwitchM x))
           (w' x) (basisSwitchL x) :=
       fun x => compileNonAdaptive R (T x) (adaptiveBasisSwitchGateGen x).toVerifier
     DecidesNonAdaptivePerfectCompleteness adaptiveBasisSwitchPromise
       basisSwitchM (fun x => min (R * 2) (basisSwitchM x)) w' basisSwitchL
       (fun _ => (1 / 3 : ℝ)) V_NA ∧
     ∀ x : List Bool,
       (selectTemplate (basisSwitchM x) 2 1 (basisSwitchL x) R (T x)).length ≤
         selectTemplatePolyBound (basisSwitchM x) 2 (basisSwitchL x) R ∧
       (verifyTemplate (basisSwitchM x) 2 1 (basisSwitchL x) R (T x)).length ≤
         verifyTemplatePolyBound (basisSwitchM x) 2 1 (basisSwitchL x) R (T x)) := by
  refine ⟨adaptiveBasisSwitchPromise_yes_infinite, adaptiveBasisSwitchPromise_no_infinite,
    fun _ hx => genuine_adaptivity_yes hx, encodeTimedGateAdaptive_injective,
    uniform_adaptive_to_nonadaptive_perfect_completeness_proof (by decide) (by norm_num) (by norm_num)
      (by norm_num) adaptiveBasisSwitch_uniformAdaptiveQPCP1, ?_⟩
  refine qpcp_adaptive_perfect_completeness_to_nonadaptive_family
    adaptiveBasisSwitchPromise basisSwitchM (fun _ => 1) basisSwitchL 2 (by decide)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x => (adaptiveBasisSwitchGateGen x).toVerifier)
    ⟨validDistinctQueries_adaptiveBasisSwitchGateGen,
     fun x hx => ⟨pureDensityMatrix (basisSwitchHonestVec x),
       isDensityMatrix_basisSwitchHonest x, completeness_yes hx⟩,
     fun x hx ξ hξ => soundness_no hx ξ hξ⟩

end TruthMines.Results.PerfectCompletenessQPCP
end
