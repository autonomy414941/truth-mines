module

public import TruthMines.Core.Complexity.FiniteStackTM2.Certificates
public import TruthMines.PerfectCompletenessQPCP.PolyTimeUniformity

/-!
# Polynomial-Time `TM2` Compiler (`compileGateNonAdaptive`) and Uniform Perfect-Completeness `QPCP` Classes

Completes the polynomial-time `TM2` synthesis of `compileGateNonAdaptive` over `CircuitSym` and
defines the per-instance uniform perfect-completeness quantum PCP classes `UniformAdaptiveQPCP1`
and `UniformNonAdaptiveQPCP1` over bitstring promise problems `PromiseProblem (List Bool)`:

1. **Lossless Serialization (`encodeGateAdaptive_injective`, `encodeGateNonAdaptive_injective`)**:
   Both flat `CircuitSym` encodings are injective (`Function.Injective`).
2. **Stage Extraction & Polynomial Evaluation (`nthStageRaw`, `polyEvalComp`)**:
   `FinStackTM2ComputableInPolyTime` primitives extracting any stage `t`'s serialized `UnivGate`
   list and evaluating any `P : Polynomial ℕ` in unary.
3. **Full Gate-Level Compiler Machine (`compileGateNonAdaptive_finStackTM2ComputableInPolyTime`)**:
   `FinStackTM2ComputableInPolyTime` certificate (`Turing.TM2ComputableInPolyTime` with
   `[∀ k, Fintype (tm.Γ k)]`) computing `encodeGateNonAdaptive (compileGateNonAdaptive R T D)` from
   `(T, encodeGateAdaptive D)`.
4. **Instance-Uniform `UnivGate` Perfect-Completeness Classes (`UniformAdaptiveQPCP1`,
   `UniformNonAdaptiveQPCP1`)**:
   Adapt Buhrman, Helsen, and Weggemans's `QPCP` and `QPCP_NA` definitions (*Quantum* **9**, 1791
   (2025), Definitions 4, 4a, 5, and 5a, pp. 12–13) to the exact perfect-completeness (`c = 1`)
   setting by fixing the exact universal gate set `UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}`
   (avoiding Solovay–Kitaev completeness loss) and generating a hardcoded verifier `gen x` in
   polynomial time from each input bitstring `x : List Bool` (cf. BHW25 Remark 1, p. 12) with
   `Polynomial ℕ` upper bounds in `x.length` on proof size, workspace width, index width, and gate
   count.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCompletenessQPCP

open TruthMines.Core.Complexity.FiniteStackTM2

open scoped BigOperators
open Turing

/-! ## 1. Stage-Blob Extraction (`nthStageRaw`) and Lossless Serialization Injectivity -/

/-- Concatenated `.stageSep`-terminated stage blob inside `encodeGateAdaptive D`. -/
def stagesBlob {q : ℕ} (D : GateAdaptiveVerifier q) : List CircuitSym :=
  (List.finRange (q + 1)).flatMap fun t =>
    ((D.stageGates t).flatMap encodeUnivGate) ++ [.stageSep]

lemma encodeGateAdaptive_eq_header_stagesBlob {q : ℕ} (D : GateAdaptiveVerifier q) :
    encodeGateAdaptive D =
      encodeNatField D.M ++ (encodeNatField D.w ++ (encodeNatField D.L ++ stagesBlob D)) := by
  simp [encodeGateAdaptive, stagesBlob, List.append_assoc]

lemma dropStageRawFn_length_le (xs : List CircuitSym) :
    (dropStageRawFn xs).length ≤ xs.length := by
  have h := takeWhile_add_dropWhile_length (· != .stageSep) xs
  unfold dropStageRawFn
  cases hdw : xs.dropWhile (· != .stageSep) with
  | nil => simp
  | cons _ tl => rw [hdw] at h; simp at h ⊢; omega

/-- Pure specification of `nthStageRaw`: drops `inp.1` `.stageSep`-delimited blocks, then takes
the next stage block up to `.stageSep`. -/
def nthStageRawFn (inp : ℕ × List CircuitSym) : List CircuitSym :=
  takeStageRawFn
    (_root_.TruthMines.PerfectCompletenessQPCP.forLoop
      (fun p : ℕ × List CircuitSym => dropStageRawFn p.2) (inp.1, inp.2))

noncomputable def nthStageRaw :
    PolyComp (pairEnc natEnc rawEnc) rawEnc nthStageRawFn :=
  let stepDrop : PolyComp (pairEnc natEnc rawEnc) rawEnc (fun p => dropStageRawFn p.2) :=
    (PolyComp.snd natEnc rawEnc).seq dropStageRaw
  have hLe : ∀ (s₀ : List CircuitSym) (i : ℕ),
      (iterFrom (fun p : ℕ × List CircuitSym => dropStageRawFn p.2) s₀ i).length ≤ s₀.length := by
    intro s₀ i
    induction i with
    | zero => exact le_refl _
    | succ k ih =>
        dsimp only [iterFrom]
        exact le_trans (dropStageRawFn_length_le _) ih
  have hBound : ∀ (n : ℕ) (s₀ : List CircuitSym) (i : ℕ), i ≤ n →
      (rawEnc.encode (iterFrom (fun p : ℕ × List CircuitSym => dropStageRawFn p.2) s₀ i)).length ≤
        (Polynomial.X : Polynomial ℕ).eval (((pairEnc natEnc rawEnc).encode (n, s₀)).length) := by
    intro n s₀ i _
    have h1 := hLe s₀ i
    dsimp [pairEnc, natEnc, rawEnc]
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_map,
      List.length_nil, Polynomial.eval_X]
    omega
  (PolyComp.forLoop stepDrop Polynomial.X hBound).seq takeStageRaw

private lemma iterFrom_dropStage_stages {α : Type*} (N : α → ℕ)
    (C : ∀ a : α, List (UnivGate (N a))) :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length),
      takeStageRawFn
        (iterFrom (fun p : ℕ × List CircuitSym => dropStageRawFn p.2)
          (l.flatMap fun a => (C a).flatMap encodeUnivGate ++ [.stageSep]) k) =
      (C l[k]).flatMap encodeUnivGate
  | [], _, hk => by simp at hk
  | a :: _, 0, _ => by
      dsimp only [iterFrom]
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append, List.getElem_cons_zero]
      exact takeStageRawFn_stage (C a) _
  | a :: rest, k + 1, hk => by
      rw [iterFrom_const_succ]
      simp only [List.flatMap_cons, List.append_assoc, List.singleton_append, List.getElem_cons_succ]
      rw [dropStageRawFn_stage (C a)]
      exact iterFrom_dropStage_stages N C rest k (by simp at hk; omega)

@[simp]
theorem nthStageRawFn_stagesBlob {q : ℕ} (D : GateAdaptiveVerifier q) (t : Fin (q + 1)) :
    nthStageRawFn (t.val, stagesBlob D) = (D.stageGates t).flatMap encodeUnivGate := by
  unfold nthStageRawFn stagesBlob
  rw [forLoop_eq_iterFrom]
  have hlt : t.val < (List.finRange (q + 1)).length := by simp only [List.length_finRange]; exact t.isLt
  have h := iterFrom_dropStage_stages (fun s : Fin (q + 1) => D.L + 1 + D.w + s.val)
    D.stageGates (List.finRange (q + 1)) t.val hlt
  have hget : (List.finRange (q + 1))[t.val] = t := by simp
  rw [hget] at h
  exact h

private lemma encodeNatField_append_inj {n₁ n₂ : ℕ} {r₁ r₂ : List CircuitSym}
    (h : encodeNatField n₁ ++ r₁ = encodeNatField n₂ ++ r₂) :
    n₁ = n₂ ∧ r₁ = r₂ :=
  ⟨by simpa using congrArg parseNatFieldFn h, by simpa using congrArg dropNatFieldFn h⟩

private lemma encodeUnivGate_append_inj {N : ℕ} {g₁ g₂ : UnivGate N}
    {r₁ r₂ : List CircuitSym}
    (h : encodeUnivGate g₁ ++ r₁ = encodeUnivGate g₂ ++ r₂) :
    g₁ = g₂ ∧ r₁ = r₂ := by
  cases g₁ with
  | hadamard a₁ =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_append_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | phaseS a₁ =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_append_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | phaseSdg a₁ =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_append_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | phaseT a₁ =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_append_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | phaseTdg a₁ =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_append_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | pauliX a₁ =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_append_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | pauliZ a₁ =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨ha, hr⟩ := encodeNatField_append_inj h; cases Fin.ext ha; exact ⟨rfl, hr⟩
  | cnot c₁ t₁ _ =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.append_assoc, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨h1, h⟩ := encodeNatField_append_inj h
      obtain ⟨h2, hr⟩ := encodeNatField_append_inj h
      cases Fin.ext h1; cases Fin.ext h2; exact ⟨rfl, hr⟩
  | toffoli a₁ b₁ t₁ _ _ _ =>
      cases g₂ <;> simp only [encodeUnivGate, List.cons_append, List.append_assoc, List.cons.injEq,
        reduceCtorEq, false_and, true_and] at h
      obtain ⟨h1, h⟩ := encodeNatField_append_inj h
      obtain ⟨h2, h⟩ := encodeNatField_append_inj h
      obtain ⟨h3, hr⟩ := encodeNatField_append_inj h
      cases Fin.ext h1; cases Fin.ext h2; cases Fin.ext h3; exact ⟨rfl, hr⟩

lemma flatMap_encodeUnivGate_injective {N : ℕ} :
    Function.Injective (fun C : List (UnivGate N) => C.flatMap encodeUnivGate) := by
  intro C₁
  induction C₁ with
  | nil =>
      intro C₂ h
      cases C₂ with
      | nil => rfl
      | cons g₂ _ => exfalso; cases g₂ <;> simp [encodeUnivGate] at h
  | cons g₁ rest₁ ih =>
      intro C₂ h
      cases C₂ with
      | nil => exfalso; cases g₁ <;> simp [encodeUnivGate] at h
      | cons g₂ rest₂ =>
          simp only [List.flatMap_cons] at h
          obtain ⟨rfl, hrest⟩ := encodeUnivGate_append_inj h
          rw [ih hrest]

/-- `encodeGateAdaptive` is lossless (injective) for every fixed query bound `q`. -/
theorem encodeGateAdaptive_injective {q : ℕ} :
    Function.Injective (@encodeGateAdaptive q) := by
  intro D₁ D₂ h0
  rw [encodeGateAdaptive_eq_header_stagesBlob, encodeGateAdaptive_eq_header_stagesBlob] at h0
  obtain ⟨hM, h1⟩ := encodeNatField_append_inj h0
  obtain ⟨hw, h2⟩ := encodeNatField_append_inj h1
  obtain ⟨hL, hblob⟩ := encodeNatField_append_inj h2
  cases D₁; cases D₂
  dsimp at hM hw hL hblob
  subst hM hw hL
  congr
  funext t
  apply flatMap_encodeUnivGate_injective
  have ht := congrArg (fun b => nthStageRawFn (t.val, b)) hblob
  simpa only [nthStageRawFn_stagesBlob] using ht

/-- `encodeGateNonAdaptive` is lossless (injective). -/
theorem encodeGateNonAdaptive_injective :
    Function.Injective encodeGateNonAdaptive := by
  intro D₁ D₂ h0
  simp only [encodeGateNonAdaptive, List.append_assoc, List.singleton_append] at h0
  obtain ⟨hM, h1⟩ := encodeNatField_append_inj h0
  obtain ⟨hq, h2⟩ := encodeNatField_append_inj h1
  obtain ⟨hw, h3⟩ := encodeNatField_append_inj h2
  obtain ⟨hL, h4⟩ := encodeNatField_append_inj h3
  cases D₁; cases D₂
  dsimp at hM hq hw hL h4
  subst hM hq hw hL
  congr
  · apply flatMap_encodeUnivGate_injective
    have hs := congrArg takeStageRawFn h4
    simpa only [takeStageRawFn_stage] using hs
  · apply flatMap_encodeUnivGate_injective
    have hd := congrArg (fun b => takeStageRawFn (dropStageRawFn b)) h4
    simpa only [dropStageRawFn_stage, takeStageRawFn_stage] using hd

/-! ## 2. Polynomial Evaluation (`polyEvalComp`) and `encExpand` Bridge Lemmas -/

noncomputable def natPowConst : ∀ d : ℕ, PolyComp natEnc natEnc (fun n => n ^ d)
  | 0 => PolyComp.congr (fun _ => (pow_zero _).symm) (PolyComp.const natEnc natEnc 1)
  | d + 1 =>
      PolyComp.congr (fun n => (pow_succ n d).symm)
        (PolyComp.mul (natPowConst d) (PolyComp.idComp natEnc))

noncomputable def polySumTermsComp (P : Polynomial ℕ) :
    ∀ k : ℕ, PolyComp natEnc natEnc (fun n => ∑ i ∈ Finset.range k, P.coeff i * n ^ i)
  | 0 => PolyComp.congr (fun _ => by simp) (PolyComp.const natEnc natEnc 0)
  | k + 1 =>
      PolyComp.congr (fun n => (Finset.sum_range_succ (fun i => P.coeff i * n ^ i) k).symm)
        (PolyComp.add (polySumTermsComp P k)
          (PolyComp.mul (PolyComp.const natEnc natEnc (P.coeff k)) (natPowConst k)))

/-- Every `P : Polynomial ℕ` is computable in polynomial time in unary by a finite-stack `TM2`. -/
noncomputable def polyEvalComp (P : Polynomial ℕ) : PolyComp natEnc natEnc P.eval :=
  PolyComp.congr (fun n => (Polynomial.eval_eq_sum_range (p := P) n).symm)
    (polySumTermsComp P (P.natDegree + 1))

/-- Serialized compute-act-uncompute combinator `compRaw ++ midRaw ++ revInvRawFn compRaw`. -/
def conjRevRawFn (compRaw midRaw : List CircuitSym) : List CircuitSym :=
  compRaw ++ midRaw ++ revInvRawFn compRaw

noncomputable def PolyComp.conjRevRaw {α : Type} {ea : TreeEnc α}
    {f g : α → List CircuitSym}
    (hf : PolyComp ea rawEnc f) (hg : PolyComp ea rawEnc g) :
    PolyComp ea rawEnc (fun a => conjRevRawFn (f a) (g a)) :=
  PolyComp.appendRaw (PolyComp.appendRaw hf hg) (hf.seq revInvRaw)

lemma finRange_map_val (K : ℕ) : (List.finRange K).map Fin.val = List.range K := by
  apply List.ext_getElem <;> simp

/-- Serialized `UnivGate` expansion of a `TemplateCircuit`. -/
def encExpand {q N : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (C : TemplateCircuit q D.L D.w N) : List CircuitSym :=
  (expandTemplateCircuitToUniv D scr C).flatMap encodeUnivGate

@[simp]
lemma encExpand_nil {q N : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N) :
    encExpand D scr [] = [] := rfl

lemma encExpand_append {q N : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (A B : TemplateCircuit q D.L D.w N) :
    encExpand D scr (A ++ B) = encExpand D scr A ++ encExpand D scr B := by
  simp [encExpand, expandTemplateCircuitToUniv, List.flatMap_append]

@[simp]
lemma encExpand_hadamard {q N : ℕ} (D : GateAdaptiveVerifier q) (scr a : Fin N) :
    encExpand D scr [.hadamard a] = rawGate1 .opH a.val := by
  simp [encExpand, expandTemplateCircuitToUniv, expandTemplateStepToUniv, encodeUnivGate, rawGate1]

@[simp]
lemma encExpand_pauliX {q N : ℕ} (D : GateAdaptiveVerifier q) (scr a : Fin N) :
    encExpand D scr [.pauliX a] = rawGate1 .opX a.val := by
  simp [encExpand, expandTemplateCircuitToUniv, expandTemplateStepToUniv, encodeUnivGate, rawGate1]

@[simp]
lemma encExpand_pauliZ {q N : ℕ} (D : GateAdaptiveVerifier q) (scr a : Fin N) :
    encExpand D scr [.pauliZ a] = rawGate1 .opZ a.val := by
  simp [encExpand, expandTemplateCircuitToUniv, expandTemplateStepToUniv, encodeUnivGate, rawGate1]

@[simp]
lemma encExpand_cnot {q N : ℕ} (D : GateAdaptiveVerifier q) (scr c t : Fin N) (h : c ≠ t) :
    encExpand D scr [.cnot c t h] = rawGate2 .opCNOT c.val t.val := by
  simp [encExpand, expandTemplateCircuitToUniv, expandTemplateStepToUniv, encodeUnivGate, rawGate2]

@[simp]
lemma encExpand_toffoli {q N : ℕ} (D : GateAdaptiveVerifier q) (scr c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    encExpand D scr [.toffoli c₁ c₂ t h₁₂ h₁t h₂t] = rawGate3 .opToffoli c₁.val c₂.val t.val := by
  simp [encExpand, expandTemplateCircuitToUniv, expandTemplateStepToUniv, encodeUnivGate, rawGate3]

lemma encExpand_ctrlStage_false {q N : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (t : Fin (q + 1)) (ctrl : Fin N)
    (wires : Fin (D.L + 1 + D.w + t.val) ↪ Fin N)
    (hcw : ∀ i, wires i ≠ ctrl)
    (hcs : ctrl ≠ scr) (hscr : ∀ i, wires i ≠ scr)
    (splitPt base₀ gap : ℕ)
    (hwires : ∀ i, (wires i).val = affWire splitPt base₀ gap i.val) :
    encExpand D scr [.ctrlStage t false ctrl wires hcw] =
      ctrlExpandRawFn ((ctrl.val, (scr.val, (splitPt, (base₀, gap)))),
        nthStageRawFn (t.val, stagesBlob D)) := by
  rw [nthStageRawFn_stagesBlob,
    ctrlExpandRawFn_spec ctrl scr hcs wires hcw hscr splitPt base₀ gap hwires (D.stageGates t)]
  simp [encExpand, expandTemplateCircuitToUniv, expandTemplateStepToUniv,
    dite_eq_left_of_eq_true (eq_true hcs), dite_eq_left_of_eq_true (eq_true hscr)]

lemma encExpand_conj_inv {q N : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (A B : TemplateCircuit q D.L D.w N) :
    encExpand D scr (A ++ B ++ invertTemplateCircuit A) =
      conjRevRawFn (encExpand D scr A) (encExpand D scr B) := by
  rw [encExpand_append, encExpand_append]
  unfold conjRevRawFn encExpand
  rw [revInvRawFn_spec, expandTemplateCircuitToUniv_invertTemplateCircuit]

lemma encExpand_conj_rev {q N : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (A B : TemplateCircuit q D.L D.w N)
    (hA : ∀ g ∈ A, hasNoCtrlStage g = true) :
    encExpand D scr (A ++ B ++ A.reverse) =
      conjRevRawFn (encExpand D scr A) (encExpand D scr B) := by
  rw [encExpand_append, encExpand_append]
  unfold conjRevRawFn encExpand
  rw [revInvRawFn_spec, expandTemplateCircuitToUniv_reverse_of_noCtrlStage D scr A hA]

lemma encExpand_finRange_flatMap {q N K : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (F : Fin K → TemplateCircuit q D.L D.w N) (rawF : ℕ → List CircuitSym)
    (hF : ∀ i : Fin K, encExpand D scr (F i) = rawF i.val) :
    encExpand D scr ((List.finRange K).flatMap F) = (List.range K).flatMap rawF := by
  have h1 : encExpand D scr ((List.finRange K).flatMap F) =
      (List.finRange K).flatMap (fun i => encExpand D scr (F i)) := by
    simp [encExpand, expandTemplateCircuitToUniv, List.flatMap_assoc]
  rw [h1]
  have h2 : (List.finRange K).flatMap (fun i => encExpand D scr (F i)) =
      (List.finRange K).flatMap (fun i => rawF i.val) :=
    List.flatMap_congr fun i _ => hF i
  rw [h2, ← List.flatMap_map, finRange_map_val]

lemma encExpand_finRange_map {q N K : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (G : Fin K → TemplateStep q D.L D.w N) (rawG : ℕ → List CircuitSym)
    (hG : ∀ i : Fin K, encExpand D scr [G i] = rawG i.val) :
    encExpand D scr ((List.finRange K).map G) = (List.range K).flatMap rawG := by
  have hmap : (List.finRange K).map G = (List.finRange K).flatMap (fun i => [G i]) := by
    induction (List.finRange K) with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hmap]
  exact encExpand_finRange_flatMap D scr (fun i => [G i]) rawG hG

lemma noCtrl_of_isClassical {q L w N : ℕ} {C : TemplateCircuit q L w N}
    (hC : IsClassicalCircuit C) : ∀ g ∈ C, hasNoCtrlStage g = true := by
  intro g hg
  have h := hC g hg
  cases g <;> simp [IsClassicalStep, hasNoCtrlStage] at h ⊢

lemma noCtrl_append {q L w N : ℕ} {A B : TemplateCircuit q L w N}
    (hA : ∀ g ∈ A, hasNoCtrlStage g = true) (hB : ∀ g ∈ B, hasNoCtrlStage g = true) :
    ∀ g ∈ A ++ B, hasNoCtrlStage g = true := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hA g h
  · exact hB g h

lemma noCtrl_reverse {q L w N : ℕ} {A : TemplateCircuit q L w N}
    (hA : ∀ g ∈ A, hasNoCtrlStage g = true) :
    ∀ g ∈ A.reverse, hasNoCtrlStage g = true :=
  fun g hg => hA g (List.mem_reverse.mp hg)

lemma noCtrl_flatMap {α : Type*} {q L w N : ℕ} (l : List α)
    (f : α → TemplateCircuit q L w N)
    (hf : ∀ a ∈ l, ∀ g ∈ f a, hasNoCtrlStage g = true) :
    ∀ g ∈ l.flatMap f, hasNoCtrlStage g = true := by
  intro g hg
  rcases List.mem_flatMap.mp hg with ⟨a, ha, hga⟩
  exact hf a ha g hga

/-- Direct integer-comparison predicate equivalent to `k < integerGroverSteps q T n` for `k < T`. -/
def groverStepActive (q T n k : ℕ) : Bool :=
  decide (0 < n) && decide ((2 * k + 3) * (2 * k + 3) * 2 ^ (q + 1) * n ≤ 2 * T)

lemma groverStepActive_eq {q T n k : ℕ} (hk : k < T) :
    groverStepActive q T n k = decide (k < integerGroverSteps q T n) := by
  unfold groverStepActive integerGroverSteps
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    simp only [hn0, ↓reduceIte, decide_eq_true hn_pos, Bool.true_and]
    let S := (Finset.range (T + 1)).filter fun r => (2 * r + 3) ^ 2 * 2 ^ (q + 1) * n ≤ 2 * T
    have hdown : ∀ {a b : ℕ}, a ≤ b → b ∈ S → a ∈ S := by
      intro a b hab hb
      rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
      refine ⟨by omega, le_trans ?_ hb.2⟩
      have hsq : (2 * a + 3) ^ 2 ≤ (2 * b + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hmul := Nat.mul_le_mul_right (2 ^ (q + 1) * n) hsq
      simpa [Nat.mul_assoc] using hmul
    have hiff : ((2 * k + 3) * (2 * k + 3) * 2 ^ (q + 1) * n ≤ 2 * T) ↔ k < S.card := by
      have hkS : k ∈ S ↔ (2 * k + 3) * (2 * k + 3) * 2 ^ (q + 1) * n ≤ 2 * T := by
        simp [S, sq, Nat.mul_assoc, show k < T + 1 by omega]
      rw [← hkS]
      constructor
      · intro hk_mem
        have hsub : Finset.range (k + 1) ⊆ S := fun r hr =>
          hdown (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hk_mem
        have hc := Finset.card_le_card hsub
        rw [Finset.card_range] at hc
        omega
      · intro hlt
        by_contra hnot
        have hsub : S ⊆ Finset.range k := fun r hr => by
          rw [Finset.mem_range]
          by_contra hge
          exact hnot (hdown (Nat.le_of_not_lt hge) hr)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_range] at hc
        omega
    exact decide_eq_decide.mpr hiff

/-! ## 3. Serialized Subcircuit Primitives and `PolyComp` Implementations -/

def czWireRaw (ctrl targ : ℕ) : List CircuitSym :=
  rawGate1 .opH targ ++ rawGate2 .opCNOT ctrl targ ++ rawGate1 .opH targ

noncomputable def czWireComp {α : Type} {ea : TreeEnc α} {ctrl targ : α → ℕ}
    (hCtrl : PolyComp ea natEnc ctrl) (hTarg : PolyComp ea natEnc targ) :
    PolyComp ea rawEnc (fun x => czWireRaw (ctrl x) (targ x)) :=
  PolyComp.appendRaw
    (PolyComp.appendRaw (PolyComp.gate1 .opH hTarg) (PolyComp.gate2 .opCNOT hCtrl hTarg))
    (PolyComp.gate1 .opH hTarg)

lemma encExpand_czWireCircuit {q N : ℕ} (D : GateAdaptiveVerifier q) (scr ctrl targ : Fin N)
    (hne : ctrl ≠ targ) :
    encExpand D scr (czWireCircuit ctrl targ hne) = czWireRaw ctrl.val targ.val := by
  have h : (czWireCircuit ctrl targ hne : TemplateCircuit q D.L D.w N) =
      [.hadamard targ] ++ [.cnot ctrl targ hne] ++ [.hadamard targ] := rfl
  rw [h, encExpand_append, encExpand_append, encExpand_hadamard, encExpand_cnot]
  rfl

def cswapRaw (ctrl a b : ℕ) : List CircuitSym :=
  rawGate2 .opCNOT a b ++ rawGate3 .opToffoli ctrl b a ++ rawGate2 .opCNOT a b

noncomputable def cswapComp {α : Type} {ea : TreeEnc α} {ctrl a b : α → ℕ}
    (hCtrl : PolyComp ea natEnc ctrl) (hA : PolyComp ea natEnc a) (hB : PolyComp ea natEnc b) :
    PolyComp ea rawEnc (fun x => cswapRaw (ctrl x) (a x) (b x)) :=
  PolyComp.appendRaw
    (PolyComp.appendRaw (PolyComp.gate2 .opCNOT hA hB) (PolyComp.gate3 .opToffoli hCtrl hB hA))
    (PolyComp.gate2 .opCNOT hA hB)

lemma encExpand_cswapCircuit {q N : ℕ} (D : GateAdaptiveVerifier q) (scr ctrl a b : Fin N)
    (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b) :
    encExpand D scr (cswapCircuit ctrl a b hca hcb hab) = cswapRaw ctrl.val a.val b.val := by
  have h : (cswapCircuit ctrl a b hca hcb hab : TemplateCircuit q D.L D.w N) =
      [.cnot a b hab] ++ [.toffoli ctrl b a hcb hca hab.symm] ++ [.cnot a b hab] := rfl
  rw [h, encExpand_append, encExpand_append, encExpand_cnot, encExpand_toffoli]
  rfl

def matchBitRaw (inp accCur accNext : ℕ) (patBit : Bool) : List CircuitSym :=
  if patBit then
    rawGate3 .opToffoli accCur inp accNext
  else
    rawGate1 .opX inp ++ rawGate3 .opToffoli accCur inp accNext ++ rawGate1 .opX inp

noncomputable def matchBitConstComp {α : Type} {ea : TreeEnc α} (patBit : Bool)
    {inp cur nxt : α → ℕ}
    (hInp : PolyComp ea natEnc inp) (hCur : PolyComp ea natEnc cur)
    (hNxt : PolyComp ea natEnc nxt) :
    PolyComp ea rawEnc (fun x => matchBitRaw (inp x) (cur x) (nxt x) patBit) :=
  match patBit with
  | true =>
      PolyComp.congr (fun _ => rfl) (PolyComp.gate3 .opToffoli hCur hInp hNxt)
  | false =>
      PolyComp.congr (fun _ => rfl)
        (PolyComp.appendRaw
          (PolyComp.appendRaw (PolyComp.gate1 .opX hInp)
            (PolyComp.gate3 .opToffoli hCur hInp hNxt))
          (PolyComp.gate1 .opX hInp))

lemma encExpand_matchBitStep {q N : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (inp accCur accNext : Fin N) (patBit : Bool)
    (h_ca : accCur ≠ inp) (h_cn : accCur ≠ accNext) (h_in : inp ≠ accNext) :
    encExpand D scr (matchBitStep inp accCur accNext patBit h_ca h_cn h_in) =
      matchBitRaw inp.val accCur.val accNext.val patBit := by
  cases patBit
  · have h : (matchBitStep inp accCur accNext false h_ca h_cn h_in :
        TemplateCircuit q D.L D.w N) =
        [.pauliX inp] ++ [.toffoli accCur inp accNext h_ca h_cn h_in] ++ [.pauliX inp] := rfl
    rw [h, encExpand_append, encExpand_append, encExpand_pauliX, encExpand_toffoli]
    rfl
  · simp [matchBitStep, matchBitRaw]

def prefixMatchConstRaw (K : ℕ) (inpFn : ℕ → ℕ) (patBit : Bool) (accBase : ℕ) :
    List CircuitSym :=
  rawGate1 .opX accBase ++
    ((List.range K).flatMap fun i =>
      matchBitRaw (inpFn i) (accBase + i) (accBase + (i + 1)) patBit)

noncomputable def prefixMatchConstComp {α : Type} {ea : TreeEnc α} (patBit : Bool)
    {K accBase : α → ℕ} {inpFn : α → ℕ → ℕ}
    (hK : PolyComp ea natEnc K)
    (hInp : PolyComp (pairEnc ea natEnc) natEnc (fun p => inpFn p.1 p.2))
    (hAccBase : PolyComp ea natEnc accBase) :
    PolyComp ea rawEnc
      (fun x => prefixMatchConstRaw (K x) (inpFn x) patBit (accBase x)) :=
  let pA := PolyComp.fst ea natEnc
  let pI := PolyComp.snd ea natEnc
  let pBase := pA.seq hAccBase
  let pCur := PolyComp.add pBase pI
  let pNxt := PolyComp.add pBase (PolyComp.add pI (PolyComp.const _ natEnc 1))
  PolyComp.appendRaw (PolyComp.gate1 .opX hAccBase)
    (PolyComp.flatMapRange hK (matchBitConstComp patBit hInp pCur pNxt))

lemma encExpand_prefixMatchCircuit_const {q N K : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (inp : Fin K → Fin N) (patBit : Bool) (acc : Fin (K + 1) ↪ Fin N)
    (hdisj : ∀ (i : Fin K) (s : Fin (K + 1)), inp i ≠ acc s)
    (inpRaw : ℕ → ℕ) (accBase : ℕ)
    (hInp : ∀ i : Fin K, (inp i).val = inpRaw i.val)
    (hAcc : ∀ s : Fin (K + 1), (acc s).val = accBase + s.val) :
    encExpand D scr (prefixMatchCircuit inp (fun _ => patBit) acc hdisj) =
      prefixMatchConstRaw K inpRaw patBit accBase := by
  have hacc0 : (acc 0).val = accBase := by rw [hAcc 0]; simp
  unfold prefixMatchCircuit prefixMatchConstRaw
  rw [encExpand_append, encExpand_pauliX, hacc0]
  congr 1
  refine encExpand_finRange_flatMap D scr _ _ fun i => ?_
  rw [encExpand_matchBitStep, hInp i, hAcc i.castSucc, hAcc i.succ]
  rfl

def eqBitBlockRaw (K aBase bBase scrBase outW : ℕ) : List CircuitSym :=
  let xnorPrep := (List.range K).flatMap fun i =>
    rawGate1 .opX (scrBase + i) ++
      rawGate2 .opCNOT (aBase + i) (scrBase + i) ++
      rawGate2 .opCNOT (bBase + i) (scrBase + i)
  let comp := xnorPrep ++ prefixMatchConstRaw K (fun i => scrBase + i) true (scrBase + K)
  conjRevRawFn comp (rawGate2 .opCNOT (scrBase + K + K) outW)

noncomputable def eqBitBlockComp {α : Type} {ea : TreeEnc α}
    {K aBase bBase scrBase outW : α → ℕ}
    (hK : PolyComp ea natEnc K)
    (hA : PolyComp ea natEnc aBase) (hB : PolyComp ea natEnc bBase)
    (hScr : PolyComp ea natEnc scrBase) (hOut : PolyComp ea natEnc outW) :
    PolyComp ea rawEnc
      (fun x => eqBitBlockRaw (K x) (aBase x) (bBase x) (scrBase x) (outW x)) :=
  let pX := PolyComp.fst ea natEnc
  let pI := PolyComp.snd ea natEnc
  let pDi := PolyComp.add (pX.seq hScr) pI
  let pAi := PolyComp.add (pX.seq hA) pI
  let pBi := PolyComp.add (pX.seq hB) pI
  let xnorBody :=
    PolyComp.appendRaw
      (PolyComp.appendRaw (PolyComp.gate1 .opX pDi) (PolyComp.gate2 .opCNOT pAi pDi))
      (PolyComp.gate2 .opCNOT pBi pDi)
  let hXnor := PolyComp.flatMapRange hK xnorBody
  let hPm := prefixMatchConstComp true hK pDi (PolyComp.add hScr hK)
  let hComp := PolyComp.appendRaw hXnor hPm
  let hLast := PolyComp.add (PolyComp.add hScr hK) hK
  PolyComp.conjRevRaw hComp (PolyComp.gate2 .opCNOT hLast hOut)

lemma encExpand_eqBitBlockCircuit {q N K : ℕ} (D : GateAdaptiveVerifier q) (scrW : Fin N)
    (a b : Fin K → Fin N) (scr : Fin (2 * K + 1) ↪ Fin N) (outWire : Fin N)
    (ha_scr : ∀ i s, a i ≠ scr s) (hb_scr : ∀ i s, b i ≠ scr s)
    (ha_out : ∀ i, a i ≠ outWire) (hb_out : ∀ i, b i ≠ outWire)
    (hscr_out : ∀ s, scr s ≠ outWire)
    (aBase bBase scrBase : ℕ)
    (hA : ∀ i : Fin K, (a i).val = aBase + i.val)
    (hB : ∀ i : Fin K, (b i).val = bBase + i.val)
    (hScr : ∀ s : Fin (2 * K + 1), (scr s).val = scrBase + s.val) :
    encExpand D scrW
      (eqBitBlockCircuit a b scr outWire ha_scr hb_scr ha_out hb_out hscr_out) =
      eqBitBlockRaw K aBase bBase scrBase outWire.val := by
  let d (i : Fin K) : Fin N := scr ⟨i.val, by omega⟩
  let acc : Fin (K + 1) ↪ Fin N :=
    ⟨fun s => scr ⟨K + s.val, by omega⟩, fun s₁ s₂ h => by
      have h1 : K + s₁.val = K + s₂.val := congrArg Fin.val (scr.injective h)
      exact Fin.ext (by omega)⟩
  have hd_acc : ∀ (i : Fin K) (s : Fin (K + 1)), d i ≠ acc s := fun i s h => by
    have h1 : i.val = K + s.val := congrArg Fin.val (scr.injective h)
    omega
  let xnorPrep : TemplateCircuit q D.L D.w N :=
    (List.finRange K).flatMap fun i =>
      [.pauliX (d i),
       .cnot (a i) (d i) (ha_scr i ⟨i.val, by omega⟩),
       .cnot (b i) (d i) (hb_scr i ⟨i.val, by omega⟩)]
  let comp : TemplateCircuit q D.L D.w N :=
    xnorPrep ++ prefixMatchCircuit d (fun _ => true) acc hd_acc
  have hnoCtrl : ∀ g ∈ comp, hasNoCtrlStage g = true := by
    refine noCtrl_of_isClassical (isClassicalCircuit_append ?_
      (isClassicalCircuit_prefixMatchCircuit d (fun _ => true) acc hd_acc))
    refine isClassicalCircuit_flatMap _ _ fun i _ g hg => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rfl
  change encExpand D scrW
    (comp ++ [.cnot (acc (Fin.last K)) outWire (hscr_out ⟨K + K, by omega⟩)] ++ comp.reverse) = _
  rw [encExpand_conj_rev D scrW comp _ hnoCtrl]
  unfold eqBitBlockRaw
  dsimp only
  congr 1
  · dsimp only [comp]
    rw [encExpand_append]
    congr 1
    · refine encExpand_finRange_flatMap D scrW _ _ fun i => ?_
      have h3 : ([.pauliX (d i),
          .cnot (a i) (d i) (ha_scr i ⟨i.val, by omega⟩),
          .cnot (b i) (d i) (hb_scr i ⟨i.val, by omega⟩)] : TemplateCircuit q D.L D.w N) =
          [.pauliX (d i)] ++ [.cnot (a i) (d i) (ha_scr i ⟨i.val, by omega⟩)] ++
            [.cnot (b i) (d i) (hb_scr i ⟨i.val, by omega⟩)] := rfl
      rw [h3, encExpand_append, encExpand_append, encExpand_pauliX, encExpand_cnot,
        encExpand_cnot, hA i, hB i]
      have hdi : (d i).val = scrBase + i.val := hScr ⟨i.val, by omega⟩
      rw [hdi]
    · exact encExpand_prefixMatchCircuit_const D scrW d true acc hd_acc
        (fun i => scrBase + i) (scrBase + K)
        (fun i => hScr ⟨i.val, by omega⟩)
        (fun s => by
          change (scr ⟨K + s.val, _⟩).val = scrBase + K + s.val
          rw [hScr]; simp [Nat.add_assoc])
  · rw [encExpand_cnot]
    have hlast : (acc (Fin.last K)).val = scrBase + K + K := by
      change (scr ⟨K + K, _⟩).val = scrBase + K + K
      rw [hScr]; simp [Nat.add_assoc]
    rw [hlast]

def oneHotCountRaw (C indBase dpBase : ℕ) : List CircuitSym :=
  rawGate1 .opX dpBase ++
    ((List.range C).flatMap fun j =>
      (List.range (C + 1)).flatMap fun m =>
        let indW := indBase + j
        let dpCur := dpBase + (j * (C + 1) + m)
        let dpNxt := dpBase + ((j + 1) * (C + 1) + m)
        let zeroBr :=
          rawGate1 .opX indW ++ rawGate3 .opToffoli indW dpCur dpNxt ++ rawGate1 .opX indW
        let oneBr :=
          if decide (0 < m) then
            rawGate3 .opToffoli indW (dpBase + (j * (C + 1) + (m - 1))) dpNxt
          else []
        zeroBr ++ oneBr)

noncomputable def oneHotCountComp {α : Type} {ea : TreeEnc α}
    {C indBase dpBase : α → ℕ}
    (hC : PolyComp ea natEnc C)
    (hInd : PolyComp ea natEnc indBase) (hDp : PolyComp ea natEnc dpBase) :
    PolyComp ea rawEnc (fun x => oneHotCountRaw (C x) (indBase x) (dpBase x)) :=
  let e1 := pairEnc ea natEnc
  let e2 := pairEnc e1 natEnc
  let pE1 := PolyComp.fst e1 natEnc
  let pX := pE1.seq (PolyComp.fst ea natEnc)
  let pJ := pE1.seq (PolyComp.snd ea natEnc)
  let pM := PolyComp.snd e1 natEnc
  let pC1 := PolyComp.add (pX.seq hC) (PolyComp.const e2 natEnc 1)
  let pDp := pX.seq hDp
  let pIndW := PolyComp.add (pX.seq hInd) pJ
  let pDpCur := PolyComp.add pDp (PolyComp.add (PolyComp.mul pJ pC1) pM)
  let pDpNxt := PolyComp.add pDp
    (PolyComp.add (PolyComp.mul (PolyComp.add pJ (PolyComp.const e2 natEnc 1)) pC1) pM)
  let pDpPrev := PolyComp.add pDp
    (PolyComp.add (PolyComp.mul pJ pC1) (PolyComp.sub pM (PolyComp.const e2 natEnc 1)))
  let zeroBr :=
    PolyComp.appendRaw
      (PolyComp.appendRaw (PolyComp.gate1 .opX pIndW)
        (PolyComp.gate3 .opToffoli pIndW pDpCur pDpNxt))
      (PolyComp.gate1 .opX pIndW)
  let oneBr :=
    PolyComp.ite (pM.seq natIsPos)
      (PolyComp.gate3 .opToffoli pIndW pDpPrev pDpNxt)
      (PolyComp.const e2 rawEnc [])
  let innerLoop :=
    PolyComp.flatMapRange
      (PolyComp.add ((PolyComp.fst ea natEnc).seq hC) (PolyComp.const e1 natEnc 1))
      (PolyComp.appendRaw zeroBr oneBr)
  PolyComp.appendRaw (PolyComp.gate1 .opX hDp) (PolyComp.flatMapRange hC innerLoop)

lemma encExpand_oneHotCountCircuit {q N C : ℕ} (D : GateAdaptiveVerifier q) (scrW : Fin N)
    (ind : Fin C → Fin N) (dp : (Fin (C + 1) × Fin (C + 1)) ↪ Fin N)
    (hdisj : ∀ (j : Fin C) (p : Fin (C + 1) × Fin (C + 1)), ind j ≠ dp p)
    (indBase dpBase : ℕ)
    (hInd : ∀ j : Fin C, (ind j).val = indBase + j.val)
    (hDp : ∀ p : Fin (C + 1) × Fin (C + 1), (dp p).val = dpBase + (p.1.val * (C + 1) + p.2.val)) :
    encExpand D scrW (oneHotCountCircuit ind dp hdisj) =
      oneHotCountRaw C indBase dpBase := by
  unfold oneHotCountCircuit oneHotCountRaw
  rw [encExpand_append, encExpand_pauliX, hDp (0, 0)]
  have h00 : dpBase + ((0 : Fin (C + 1)).val * (C + 1) + (0 : Fin (C + 1)).val) = dpBase := by
    simp
  rw [h00]
  congr 1
  refine encExpand_finRange_flatMap D scrW _ _ fun j => ?_
  refine encExpand_finRange_flatMap D scrW _ _ fun m => ?_
  unfold oneHotCellStep
  dsimp only
  rw [encExpand_append]
  congr 1
  · have h3 : ([.pauliX (ind j),
        .toffoli (ind j) (dp (j.castSucc, m)) (dp (j.succ, m)) _ _ _,
        .pauliX (ind j)] : TemplateCircuit q D.L D.w N) =
        [.pauliX (ind j)] ++
          [.toffoli (ind j) (dp (j.castSucc, m)) (dp (j.succ, m))
            (hdisj j (j.castSucc, m)) (hdisj j (j.succ, m))
            (fun h => Nat.ne_of_lt (Nat.lt_succ_self j.val)
              (Fin.mk.inj (congrArg Prod.fst (dp.injective h))))] ++
          [.pauliX (ind j)] := rfl
    rw [h3, encExpand_append, encExpand_append, encExpand_pauliX, encExpand_toffoli,
      hInd j, hDp (j.castSucc, m), hDp (j.succ, m)]
    rfl
  · by_cases hm : 0 < m.val
    · rw [dite_eq_left_of_eq_true (eq_true hm),
        ite_eq_left_iff.mpr fun hn => False.elim (hn (decide_eq_true hm)),
        encExpand_toffoli, hInd j, hDp (j.castSucc, ⟨m.val - 1, by omega⟩), hDp (j.succ, m)]
      rfl
    · rw [dite_eq_right_iff.mpr fun h => False.elim (hm h),
        ite_eq_right_iff.mpr fun h => False.elim (hm (of_decide_eq_true h)), encExpand_nil]

def dummyTrialRaw (q w L oneW scrW blkBase : ℕ) (stages : List CircuitSym) :
    List CircuitSym :=
  let bellPrep := (List.range q).flatMap fun s =>
    let sysW := blkBase + (q * L + (L + 1 + w) + s)
    let envW := blkBase + (q * L + (L + 1 + w) + q + s)
    rawGate1 .opH sysW ++ rawGate2 .opCNOT sysW envW
  let stagesLoop := (List.range q).flatMap fun s =>
    ctrlExpandRawFn ((oneW, (scrW, (L + 1 + w, (blkBase + q * L, 0)))),
      nthStageRawFn (s, stages)) ++
    ((List.range L).flatMap fun bit =>
      rawGate2 .opCNOT (blkBase + (q * L + bit)) (blkBase + (s * L + bit)))
  bellPrep ++ stagesLoop

noncomputable def dummyTrialComp {α : Type} {ea : TreeEnc α} (q : ℕ)
    {w L oneW scrW blkBase : α → ℕ} {stages : α → List CircuitSym}
    (hw : PolyComp ea natEnc w) (hL : PolyComp ea natEnc L)
    (hOneW : PolyComp ea natEnc oneW) (hScrW : PolyComp ea natEnc scrW)
    (hBlk : PolyComp ea natEnc blkBase) (hStages : PolyComp ea rawEnc stages) :
    PolyComp ea rawEnc
      (fun x => dummyTrialRaw q (w x) (L x) (oneW x) (scrW x) (blkBase x) (stages x)) :=
  let e1 := pairEnc ea natEnc
  let pX1 := PolyComp.fst ea natEnc
  let pS := PolyComp.snd ea natEnc
  let pW1 := pX1.seq hw
  let pL1 := pX1.seq hL
  let pBlk1 := pX1.seq hBlk
  let pqL1 := PolyComp.mul (PolyComp.const e1 natEnc q) pL1
  let pL1w1 := PolyComp.add (PolyComp.add pL1 (PolyComp.const e1 natEnc 1)) pW1
  let pSys := PolyComp.add pBlk1 (PolyComp.add (PolyComp.add pqL1 pL1w1) pS)
  let pEnv := PolyComp.add pBlk1
    (PolyComp.add (PolyComp.add (PolyComp.add pqL1 pL1w1) (PolyComp.const e1 natEnc q)) pS)
  let hBell := PolyComp.flatMapRange (PolyComp.const ea natEnc q)
    (PolyComp.appendRaw (PolyComp.gate1 .opH pSys) (PolyComp.gate2 .opCNOT pSys pEnv))
  let pPrm : PolyComp e1 ctrlParamsEnc _ :=
    PolyComp.pair (pX1.seq hOneW)
      (PolyComp.pair (pX1.seq hScrW)
        (PolyComp.pair pL1w1
          (PolyComp.pair (PolyComp.add pBlk1 pqL1) (PolyComp.const e1 natEnc 0))))
  let pStageS := (PolyComp.pair pS (pX1.seq hStages)).seq nthStageRaw
  let hCtrlCall := (PolyComp.pair pPrm pStageS).seq ctrlExpandRaw
  let e2 := pairEnc e1 natEnc
  let pE1_2 := PolyComp.fst e1 natEnc
  let pBit := PolyComp.snd e1 natEnc
  let pBlk2 := pE1_2.seq pBlk1
  let pL2 := pE1_2.seq pL1
  let pS2 := pE1_2.seq pS
  let hCopyL := PolyComp.flatMapRange pL1
    (PolyComp.gate2 .opCNOT
      (PolyComp.add pBlk2 (PolyComp.add (PolyComp.mul (PolyComp.const e2 natEnc q) pL2) pBit))
      (PolyComp.add pBlk2 (PolyComp.add (PolyComp.mul pS2 pL2) pBit)))
  let hStagesLoop := PolyComp.flatMapRange (PolyComp.const ea natEnc q)
    (PolyComp.appendRaw hCtrlCall hCopyL)
  PolyComp.appendRaw hBell hStagesLoop

lemma encExpand_dummyTrialCircuit {q N : ℕ} (D : GateAdaptiveVerifier q)
    (oneW scrW : Fin N) (blk : Fin (dummyTrialWidth q D.w D.L) ↪ Fin N)
    (hone : ∀ u, blk u ≠ oneW)
    (hcs : oneW ≠ scrW) (hscr : ∀ u, blk u ≠ scrW)
    (blkBase : ℕ) (hBlk : ∀ u, (blk u).val = blkBase + u.val) :
    encExpand D scrW (dummyTrialCircuit oneW blk hone) =
      dummyTrialRaw q D.w D.L oneW.val scrW.val blkBase (stagesBlob D) := by
  unfold dummyTrialCircuit dummyTrialRaw
  dsimp only
  rw [encExpand_append]
  congr 1
  · refine encExpand_finRange_flatMap D scrW _ _ fun s => ?_
    rw [show ([.hadamard _, .cnot _ _ _] : TemplateCircuit q D.L D.w N) =
        [.hadamard _] ++ [.cnot _ _ _] from rfl,
      encExpand_append, encExpand_hadamard, encExpand_cnot, hBlk, hBlk]
  · refine encExpand_finRange_flatMap D scrW _ _ fun s => ?_
    rw [encExpand_append]
    congr 1
    · refine encExpand_ctrlStage_false D scrW ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ oneW _ _ hcs
        (fun i => hscr _) (D.L + 1 + D.w) (blkBase + q * D.L) 0 fun idx => ?_
      change (blk (if hk : idx.val < D.L + 1 + D.w then ⟨q * D.L + idx.val, _⟩
        else ⟨q * D.L + (D.L + 1 + D.w) + (idx.val - (D.L + 1 + D.w)), _⟩)).val = _
      rw [hBlk]
      unfold affWire
      by_cases hk : idx.val < D.L + 1 + D.w
      · simp [hk]; omega
      · simp [hk]; omega
    · refine encExpand_finRange_map D scrW _ _ fun bit => ?_
      rw [encExpand_cnot, hBlk, hBlk]

def ctrlPathSimRaw (q w L ctrlW scrW roundBase : ℕ) (stages : List CircuitSym) :
    List CircuitSym :=
  let preStages := (List.range q).flatMap fun s =>
    ctrlExpandRawFn ((ctrlW, (scrW, (L + 1 + w, (roundBase, q * L)))),
      nthStageRawFn (s, stages)) ++
    ((List.range L).flatMap fun bit =>
      rawGate3 .opToffoli ctrlW (roundBase + bit)
        (roundBase + ((L + 1 + w) + (s * L + bit))))
  let finalStage :=
    ctrlExpandRawFn ((ctrlW, (scrW, (L + 1 + w, (roundBase, q * L)))),
      nthStageRawFn (q, stages))
  preStages ++ finalStage

noncomputable def ctrlPathSimComp {α : Type} {ea : TreeEnc α} (q : ℕ)
    {w L ctrlW scrW roundBase : α → ℕ} {stages : α → List CircuitSym}
    (hw : PolyComp ea natEnc w) (hL : PolyComp ea natEnc L)
    (hCtrl : PolyComp ea natEnc ctrlW) (hScr : PolyComp ea natEnc scrW)
    (hBase : PolyComp ea natEnc roundBase) (hStages : PolyComp ea rawEnc stages) :
    PolyComp ea rawEnc
      (fun x => ctrlPathSimRaw q (w x) (L x) (ctrlW x) (scrW x) (roundBase x) (stages x)) :=
  let pL1w0 := PolyComp.add (PolyComp.add hL (PolyComp.const ea natEnc 1)) hw
  let pqL0 := PolyComp.mul (PolyComp.const ea natEnc q) hL
  let pPrm0 : PolyComp ea ctrlParamsEnc _ :=
    PolyComp.pair hCtrl (PolyComp.pair hScr (PolyComp.pair pL1w0 (PolyComp.pair hBase pqL0)))
  let e1 := pairEnc ea natEnc
  let pX1 := PolyComp.fst ea natEnc
  let pS := PolyComp.snd ea natEnc
  let hCtrlCallS :=
    (PolyComp.pair (pX1.seq pPrm0)
      ((PolyComp.pair pS (pX1.seq hStages)).seq nthStageRaw)).seq ctrlExpandRaw
  let pE1_2 := PolyComp.fst e1 natEnc
  let pBit := PolyComp.snd e1 natEnc
  let pX2 := pE1_2.seq pX1
  let pBase2 := pX2.seq hBase
  let pL2 := pX2.seq hL
  let pL1w2 := pX2.seq pL1w0
  let pS2 := pE1_2.seq pS
  let hHistCopy := PolyComp.flatMapRange (pX1.seq hL)
    (PolyComp.gate3 .opToffoli (pX2.seq hCtrl)
      (PolyComp.add pBase2 pBit)
      (PolyComp.add pBase2 (PolyComp.add pL1w2 (PolyComp.add (PolyComp.mul pS2 pL2) pBit))))
  let hPre := PolyComp.flatMapRange (PolyComp.const ea natEnc q)
    (PolyComp.appendRaw hCtrlCallS hHistCopy)
  let hFin :=
    (PolyComp.pair pPrm0
      ((PolyComp.pair (PolyComp.const ea natEnc q) hStages).seq nthStageRaw)).seq ctrlExpandRaw
  PolyComp.appendRaw hPre hFin

lemma encExpand_ctrlPathSimCircuit {q R T : ℕ} (D : GateAdaptiveVerifier q)
    (r : Fin R) (ctrl : Fin (verTotalWires D.M q D.w D.L R T))
    (hctrl : ∀ u : Fin (roundSimWidth q D.w D.L),
      vWire D.M q D.w D.L R T (selRoundSimBlockWire D.M q D.w D.L R T r u) ≠ ctrl)
    (hcs : ctrl ≠ vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T)) :
    encExpand D (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T))
      (ctrlPathSimCircuit D.M q D.w D.L R T r ctrl hctrl) =
      ctrlPathSimRaw q D.w D.L ctrl.val
        (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T)).val
        (offRoundSim D.M q D.w D.L R T + r.val * roundSimWidth q D.w D.L)
        (stagesBlob D) := by
  let scr := vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T)
  let roundBase := offRoundSim D.M q D.w D.L R T + r.val * roundSimWidth q D.w D.L
  have hscr_blk : ∀ u : Fin (roundSimWidth q D.w D.L),
      vWire D.M q D.w D.L R T (selRoundSimBlockWire D.M q D.w D.L R T r u) ≠ scr :=
    fun _ => vWire_ne D.M q D.w D.L R T (mkBlockWire_ne_of_ge (by
      unfold offRoundSim offEstDummy offDedup offSelDummy; omega))
  unfold ctrlPathSimCircuit ctrlPathSimRaw
  dsimp only
  rw [encExpand_append]
  congr 1
  · refine encExpand_finRange_flatMap D scr _ _ fun s => ?_
    rw [encExpand_append]
    congr 1
    · refine encExpand_ctrlStage_false D scr ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ ctrl _ _ hcs
        (fun _ => hscr_blk _) (D.L + 1 + D.w) roundBase (q * D.L) fun idx => ?_
      change offRoundSim D.M q D.w D.L R T +
        (r.val * roundSimWidth q D.w D.L +
          (if hk : idx.val < D.L + 1 + D.w then (⟨idx.val, _⟩ : Fin (roundSimWidth q D.w D.L))
           else ⟨(D.L + 1 + D.w) + q * D.L + (idx.val - (D.L + 1 + D.w)), _⟩).val) = _
      unfold affWire
      by_cases hk : idx.val < D.L + 1 + D.w
      · simp [hk]; dsimp [roundBase]; omega
      · simp [hk]; dsimp [roundBase]; omega
    · refine encExpand_finRange_map D scr _ _ fun bit => ?_
      rw [encExpand_toffoli]
      simp only [vWire, liftSelWire_val, selSimWSWire, selSimHistWire, selRoundSimBlockWire,
        mkBlockWire_val, Nat.add_assoc]
  · refine encExpand_ctrlStage_false D scr ⟨q, Nat.lt_succ_self q⟩ ctrl _ _ hcs
      (fun _ => hscr_blk _) (D.L + 1 + D.w) roundBase (q * D.L) fun idx => ?_
    change offRoundSim D.M q D.w D.L R T +
      (r.val * roundSimWidth q D.w D.L +
        (if hk : idx.val < D.L + 1 + D.w then (⟨idx.val, _⟩ : Fin (roundSimWidth q D.w D.L))
         else ⟨(D.L + 1 + D.w) + q * D.L + (idx.val - (D.L + 1 + D.w)), _⟩).val) = _
    unfold affWire
    by_cases hk : idx.val < D.L + 1 + D.w
    · simp [hk]; dsimp [roundBase]; omega
    · simp [hk]; dsimp [roundBase]; omega

/-! ## 4. Compiler Context (`CompCtx`), Wire-Offset `PolyComp`s, and `selectGatesComp` -/

/-- Parsed compiler context `((T, (M, (w, L))), stages)`. -/
abbrev CompCtx : Type := (ℕ × (ℕ × (ℕ × ℕ))) × List CircuitSym

def compCtxEnc : TreeEnc CompCtx :=
  pairEnc (pairEnc natEnc (pairEnc natEnc (pairEnc natEnc natEnc))) rawEnc

abbrev ctxT (c : CompCtx) : ℕ := c.1.1
abbrev ctxM (c : CompCtx) : ℕ := c.1.2.1
abbrev ctxW (c : CompCtx) : ℕ := c.1.2.2.1
abbrev ctxL (c : CompCtx) : ℕ := c.1.2.2.2
abbrev ctxStages (c : CompCtx) : List CircuitSym := c.2

def mkCompCtx {q : ℕ} (T : ℕ) (D : GateAdaptiveVerifier q) : CompCtx :=
  ((T, (D.M, (D.w, D.L))), stagesBlob D)

def parseCompCtxFn (p : ℕ × List CircuitSym) : CompCtx :=
  let r0 := p.2
  let M := parseNatFieldFn r0
  let r1 := dropNatFieldFn r0
  let w := parseNatFieldFn r1
  let r2 := dropNatFieldFn r1
  let L := parseNatFieldFn r2
  let stages := dropNatFieldFn r2
  ((p.1, (M, (w, L))), stages)

@[simp]
lemma parseCompCtxFn_encodeGateAdaptive {q : ℕ} (T : ℕ) (D : GateAdaptiveVerifier q) :
    parseCompCtxFn (T, encodeGateAdaptive D) = mkCompCtx T D := by
  rw [encodeGateAdaptive_eq_header_stagesBlob]
  simp [parseCompCtxFn, mkCompCtx]

noncomputable def parseCompCtx : PolyComp (pairEnc natEnc rawEnc) compCtxEnc parseCompCtxFn :=
  let pT := PolyComp.fst natEnc rawEnc
  let pR0 := PolyComp.snd natEnc rawEnc
  let pM := pR0.seq parseNatField
  let pR1 := pR0.seq dropNatField
  let pw := pR1.seq parseNatField
  let pR2 := pR1.seq dropNatField
  let pL := pR2.seq parseNatField
  let pStg := pR2.seq dropNatField
  PolyComp.pair (PolyComp.pair pT (PolyComp.pair pM (PolyComp.pair pw pL))) pStg

section CtxOffsets

variable {α : Type} {ea : TreeEnc α} {c : α → CompCtx}

noncomputable def cTComp (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => ctxT (c x)) :=
  (hc.seq (PolyComp.fst _ rawEnc)).seq (PolyComp.fst natEnc _)

noncomputable def cMComp (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => ctxM (c x)) :=
  ((hc.seq (PolyComp.fst _ rawEnc)).seq (PolyComp.snd natEnc _)).seq (PolyComp.fst natEnc _)

noncomputable def cWComp (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => ctxW (c x)) :=
  (((hc.seq (PolyComp.fst _ rawEnc)).seq (PolyComp.snd natEnc _)).seq
    (PolyComp.snd natEnc _)).seq (PolyComp.fst natEnc natEnc)

noncomputable def cLComp (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => ctxL (c x)) :=
  (((hc.seq (PolyComp.fst _ rawEnc)).seq (PolyComp.snd natEnc _)).seq
    (PolyComp.snd natEnc _)).seq (PolyComp.snd natEnc natEnc)

noncomputable def cStagesComp (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea rawEnc (fun x => ctxStages (c x)) :=
  hc.seq (PolyComp.snd _ rawEnc)

noncomputable def cQueryCountComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => compiledQueryCount (ctxM (c x)) q R) :=
  (PolyComp.pair (PolyComp.const ea natEnc (R * q)) (cMComp hc)).seq natMin

noncomputable def cCandCountComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => dedupCandCount (ctxM (c x)) q R) :=
  PolyComp.add (PolyComp.const ea natEnc (R * q)) (cMComp hc)

noncomputable def cDummyWidthComp (q : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => dummyTrialWidth q (ctxW (c x)) (ctxL (c x))) :=
  let hL := cLComp hc
  let hw := cWComp hc
  PolyComp.add
    (PolyComp.add (PolyComp.mul (PolyComp.const ea natEnc q) hL)
      (PolyComp.add (PolyComp.add hL (PolyComp.const ea natEnc 1)) hw))
    (PolyComp.const ea natEnc (2 * q))

noncomputable def cRoundSimWidthComp (q : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => roundSimWidth q (ctxW (c x)) (ctxL (c x))) :=
  let hL := cLComp hc
  let hw := cWComp hc
  PolyComp.add
    (PolyComp.add
      (PolyComp.add (PolyComp.add (PolyComp.add hL (PolyComp.const ea natEnc 1)) hw)
        (PolyComp.mul (PolyComp.const ea natEnc q) hL))
      (PolyComp.const ea natEnc q))
    (PolyComp.const ea natEnc 1)

noncomputable def cDedupScrWidthComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => dedupScratchWidth (ctxM (c x)) q (ctxL (c x)) R) :=
  let hq' := cQueryCountComp q R hc
  let hC := cCandCountComp q R hc
  let hL := cLComp hc
  let hC1 := PolyComp.add hC (PolyComp.const ea natEnc 1)
  PolyComp.add
    (PolyComp.add
      (PolyComp.add
        (PolyComp.add
          (PolyComp.add
            (PolyComp.add (PolyComp.mul hC hL) (PolyComp.mul hC hC))
            hC)
          (PolyComp.mul hC1 hC1))
        (PolyComp.mul hC hq'))
      (PolyComp.add (PolyComp.mul (PolyComp.const ea natEnc 2) hL) (PolyComp.const ea natEnc 1)))
    hC1

noncomputable def cVerifyScrWidthComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => verifyScratchWidth q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  let hT := cTComp hc
  let hL := cLComp hc
  let hw := cWComp hc
  let hT1 := PolyComp.add hT (PolyComp.const ea natEnc 1)
  let hqL := PolyComp.mul (PolyComp.const ea natEnc q) hL
  let h1 := PolyComp.const ea natEnc 1
  PolyComp.add
    (PolyComp.add
      (PolyComp.add
        (PolyComp.add
          (PolyComp.add
            (PolyComp.add
              (PolyComp.add hT (PolyComp.mul hT1 hT1))
              hT)
            (PolyComp.add (PolyComp.mul (PolyComp.const ea natEnc 2) hqL) h1))
          h1)
        (PolyComp.add
          (PolyComp.add (PolyComp.add (PolyComp.add hL h1) hw) hqL)
          h1))
      h1)
    (PolyComp.const ea natEnc (R + 1))

noncomputable def cWorkspaceWidthComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => compiledWorkspaceWidth (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  let hDum := cDummyWidthComp q hc
  PolyComp.add
    (PolyComp.add
      (PolyComp.add
        (PolyComp.add
          (PolyComp.add (PolyComp.const ea natEnc 2)
            (PolyComp.mul (PolyComp.const ea natEnc R) hDum))
          (cDedupScrWidthComp q R hc))
        (PolyComp.mul (PolyComp.mul (PolyComp.const ea natEnc R) (cTComp hc)) hDum))
      (PolyComp.mul (PolyComp.const ea natEnc R) (cRoundSimWidthComp q hc)))
    (cVerifyScrWidthComp q R hc)

noncomputable def cSelTotalWiresComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => selTotalWires (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  PolyComp.add
    (PolyComp.add (PolyComp.mul (cQueryCountComp q R hc) (cLComp hc)) (PolyComp.const ea natEnc 1))
    (cWorkspaceWidthComp q R hc)

noncomputable def cOffNAOutComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offNAOut (ctxM (c x)) q (ctxL (c x)) R) :=
  PolyComp.mul (cQueryCountComp q R hc) (cLComp hc)

noncomputable def cOffCtrlConstsComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offCtrlConsts (ctxM (c x)) q (ctxL (c x)) R) :=
  PolyComp.add (cOffNAOutComp q R hc) (PolyComp.const ea natEnc 1)

noncomputable def cScrWireComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offCtrlConsts (ctxM (c x)) q (ctxL (c x)) R + 1) :=
  PolyComp.add (cOffCtrlConstsComp q R hc) (PolyComp.const ea natEnc 1)

noncomputable def cOffSelDummyComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offSelDummy (ctxM (c x)) q (ctxL (c x)) R) :=
  PolyComp.add (cOffCtrlConstsComp q R hc) (PolyComp.const ea natEnc 2)

noncomputable def cOffCandComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offCand (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R) :=
  PolyComp.add (cOffSelDummyComp q R hc)
    (PolyComp.mul (PolyComp.const ea natEnc R) (cDummyWidthComp q hc))

noncomputable def cOffDupPairComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offDupPair (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R) :=
  PolyComp.add (cOffCandComp q R hc) (PolyComp.mul (cCandCountComp q R hc) (cLComp hc))

noncomputable def cOffIsUniqueComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offIsUnique (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R) :=
  let hC := cCandCountComp q R hc
  PolyComp.add (cOffDupPairComp q R hc) (PolyComp.mul hC hC)

noncomputable def cOffDedupDPComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offDedupDP (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R) :=
  PolyComp.add (cOffIsUniqueComp q R hc) (cCandCountComp q R hc)

noncomputable def cOffWriteMatchComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offWriteMatch (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R) :=
  let hC1 := PolyComp.add (cCandCountComp q R hc) (PolyComp.const ea natEnc 1)
  PolyComp.add (cOffDedupDPComp q R hc) (PolyComp.mul hC1 hC1)

noncomputable def cOffEqScrLComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offEqScrL (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R) :=
  PolyComp.add (cOffWriteMatchComp q R hc)
    (PolyComp.mul (cCandCountComp q R hc) (cQueryCountComp q R hc))

noncomputable def cOffPrefScrCComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offPrefScrC (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R) :=
  PolyComp.add (cOffEqScrLComp q R hc)
    (PolyComp.add (PolyComp.mul (PolyComp.const ea natEnc 2) (cLComp hc))
      (PolyComp.const ea natEnc 1))

noncomputable def cOffEstDummyComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc (fun x => offEstDummy (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R) :=
  PolyComp.add (cOffCandComp q R hc) (cDedupScrWidthComp q R hc)

noncomputable def cOffRoundSimComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => offRoundSim (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  PolyComp.add (cOffEstDummyComp q R hc)
    (PolyComp.mul (PolyComp.mul (PolyComp.const ea natEnc R) (cTComp hc)) (cDummyWidthComp q hc))

noncomputable def cOffEstHitComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => offEstHit (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  PolyComp.add (cOffRoundSimComp q R hc)
    (PolyComp.mul (PolyComp.const ea natEnc R) (cRoundSimWidthComp q hc))

noncomputable def cOffEstDPComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => offEstDP (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  PolyComp.add (cOffEstHitComp q R hc) (cTComp hc)

noncomputable def cOffRunStepComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => offRunStep (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  let hT1 := PolyComp.add (cTComp hc) (PolyComp.const ea natEnc 1)
  PolyComp.add (cOffEstDPComp q R hc) (PolyComp.mul hT1 hT1)

noncomputable def cOffEqScrQLComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => offEqScrQL (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  PolyComp.add (cOffRunStepComp q R hc) (cTComp hc)

noncomputable def cOffRejResComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => offRejRes (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  PolyComp.add (cOffEqScrQLComp q R hc)
    (PolyComp.add
      (PolyComp.mul (PolyComp.const ea natEnc 2)
        (PolyComp.mul (PolyComp.const ea natEnc q) (cLComp hc)))
      (PolyComp.const ea natEnc 1))

noncomputable def cOffInMatchAccComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => offInMatchAcc (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  PolyComp.add (cOffRejResComp q R hc) (PolyComp.const ea natEnc 1)

noncomputable def cOffRouteMatchComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => offRouteMatch (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  let h1 := PolyComp.const ea natEnc 1
  let hL := cLComp hc
  PolyComp.add (cOffInMatchAccComp q R hc)
    (PolyComp.add
      (PolyComp.add (PolyComp.add (PolyComp.add hL h1) (cWComp hc))
        (PolyComp.mul (PolyComp.const ea natEnc q) hL))
      h1)

noncomputable def cOffOutMatchAccComp (q R : ℕ) (hc : PolyComp ea compCtxEnc c) :
    PolyComp ea natEnc
      (fun x => offOutMatchAcc (ctxM (c x)) q (ctxW (c x)) (ctxL (c x)) R (ctxT (c x))) :=
  PolyComp.add (cOffRouteMatchComp q R hc) (PolyComp.const ea natEnc 1)

end CtxOffsets

/-! ### Serialized `selectTemplate` Synthesis (`selectGatesRaw`, `selectGatesComp`) -/

def dedupCandPrepRaw (q R : ℕ) (c : CompCtx) : List CircuitSym :=
  let M := ctxM c; let w := ctxW c; let L := ctxL c
  let copySampled :=
    (List.range R).flatMap fun r =>
      (List.range q).flatMap fun s =>
        (List.range L).flatMap fun bit =>
          rawGate2 .opCNOT
            (offSelDummy M q L R + (r * dummyTrialWidth q w L + (s * L + bit)))
            (offCand M q w L R + ((r * q + s) * L + bit))
  let initPad :=
    (List.range M).flatMap fun m =>
      (List.range L).flatMap fun bit =>
        if m.testBit bit then
          rawGate1 .opX (offCand M q w L R + ((R * q + m) * L + bit))
        else []
  copySampled ++ initPad

noncomputable def dedupCandPrepComp (q R : ℕ) :
    PolyComp compCtxEnc rawEnc (dedupCandPrepRaw q R) :=
  let e0 := compCtxEnc
  let e1 := pairEnc e0 natEnc
  let e2 := pairEnc e1 natEnc
  let e3 := pairEnc e2 natEnc
  let hc0 := PolyComp.idComp e0
  let hc1 := PolyComp.fst e0 natEnc
  let hc2 := (PolyComp.fst e1 natEnc).seq hc1
  let hc3 := (PolyComp.fst e2 natEnc).seq hc2
  let pR3 := ((PolyComp.fst e2 natEnc).seq (PolyComp.fst e1 natEnc)).seq (PolyComp.snd e0 natEnc)
  let pS3 := (PolyComp.fst e2 natEnc).seq (PolyComp.snd e1 natEnc)
  let pBit3 := PolyComp.snd e2 natEnc
  let hL3 := cLComp hc3
  let hCopyBody :=
    PolyComp.gate2 .opCNOT
      (PolyComp.add (cOffSelDummyComp q R hc3)
        (PolyComp.add (PolyComp.mul pR3 (cDummyWidthComp q hc3))
          (PolyComp.add (PolyComp.mul pS3 hL3) pBit3)))
      (PolyComp.add (cOffCandComp q R hc3)
        (PolyComp.add
          (PolyComp.mul (PolyComp.add (PolyComp.mul pR3 (PolyComp.const e3 natEnc q)) pS3) hL3)
          pBit3))
  let hCopy :=
    PolyComp.flatMapRange (PolyComp.const e0 natEnc R)
      (PolyComp.flatMapRange (PolyComp.const e1 natEnc q)
        (PolyComp.flatMapRange (cLComp hc2) hCopyBody))
  let pM2 := (PolyComp.fst e1 natEnc).seq (PolyComp.snd e0 natEnc)
  let pBit2 := PolyComp.snd e1 natEnc
  let hL2 := cLComp hc2
  let hPadBody :=
    PolyComp.ite ((PolyComp.pair pM2 pBit2).seq natTestBit)
      (PolyComp.gate1 .opX
        (PolyComp.add (cOffCandComp q R hc2)
          (PolyComp.add
            (PolyComp.mul (PolyComp.add (PolyComp.const e2 natEnc (R * q)) pM2) hL2)
            pBit2)))
      (PolyComp.const e2 rawEnc [])
  let hPad := PolyComp.flatMapRange (cMComp hc0) (PolyComp.flatMapRange (cLComp hc1) hPadBody)
  PolyComp.appendRaw hCopy hPad

lemma encExpand_dedupCandPrepCircuit {q R T : ℕ} (D : GateAdaptiveVerifier q) :
    encExpand D (selCtrlScratchWire D.M q D.w D.L R T)
      (dedupCandPrepCircuit D.M q D.w D.L R T) =
      dedupCandPrepRaw q R (mkCompCtx T D) := by
  let scr := selCtrlScratchWire D.M q D.w D.L R T
  unfold dedupCandPrepCircuit dedupCandPrepRaw
  dsimp only [mkCompCtx, ctxM, ctxW, ctxL]
  rw [encExpand_append]
  congr 1
  · refine encExpand_finRange_flatMap D scr _ _ fun r => ?_
    refine encExpand_finRange_flatMap D scr _ _ fun s => ?_
    refine encExpand_finRange_map D scr _ _ fun bit => ?_
    rw [encExpand_cnot]
    rfl
  · refine encExpand_finRange_flatMap D scr _ _ fun m => ?_
    refine encExpand_finRange_flatMap D scr _ _ fun bit => ?_
    change encExpand D scr (if m.val.testBit bit.val then [.pauliX _] else []) = _
    cases htb : m.val.testBit bit.val
    · simp
    · simp

def dedupDupPairRaw (q R : ℕ) (c : CompCtx) : List CircuitSym :=
  let M := ctxM c; let w := ctxW c; let L := ctxL c
  let C := dedupCandCount M q R
  (List.range C).flatMap fun i =>
    (List.range C).flatMap fun j =>
      if decide (j < i) then
        eqBitBlockRaw L (offCand M q w L R + i * L) (offCand M q w L R + j * L)
          (offEqScrL M q w L R) (offDupPair M q w L R + (i * C + j))
      else []

noncomputable def dedupDupPairComp (q R : ℕ) :
    PolyComp compCtxEnc rawEnc (dedupDupPairRaw q R) :=
  let e0 := compCtxEnc
  let e1 := pairEnc e0 natEnc
  let e2 := pairEnc e1 natEnc
  let hc0 := PolyComp.idComp e0
  let hc1 := PolyComp.fst e0 natEnc
  let hc2 := (PolyComp.fst e1 natEnc).seq hc1
  let pI2 := (PolyComp.fst e1 natEnc).seq (PolyComp.snd e0 natEnc)
  let pJ2 := PolyComp.snd e1 natEnc
  let hL2 := cLComp hc2
  let hCand2 := cOffCandComp q R hc2
  let hC2 := cCandCountComp q R hc2
  let hEq := eqBitBlockComp hL2
    (PolyComp.add hCand2 (PolyComp.mul pI2 hL2))
    (PolyComp.add hCand2 (PolyComp.mul pJ2 hL2))
    (cOffEqScrLComp q R hc2)
    (PolyComp.add (cOffDupPairComp q R hc2) (PolyComp.add (PolyComp.mul pI2 hC2) pJ2))
  let hBody := PolyComp.ite ((PolyComp.pair pJ2 pI2).seq natLt) hEq (PolyComp.const e2 rawEnc [])
  PolyComp.flatMapRange (cCandCountComp q R hc0)
    (PolyComp.flatMapRange (cCandCountComp q R hc1) hBody)

lemma encExpand_dedupDupPairCircuit {q R T : ℕ} (D : GateAdaptiveVerifier q) :
    encExpand D (selCtrlScratchWire D.M q D.w D.L R T)
      (dedupDupPairCircuit D.M q D.w D.L R T) =
      dedupDupPairRaw q R (mkCompCtx T D) := by
  let scr := selCtrlScratchWire D.M q D.w D.L R T
  unfold dedupDupPairCircuit dedupDupPairRaw
  dsimp only [mkCompCtx, ctxM, ctxW, ctxL]
  refine encExpand_finRange_flatMap D scr _ _ fun i => ?_
  refine encExpand_finRange_flatMap D scr _ _ fun j => ?_
  by_cases hji : j.val < i.val
  · rw [dite_eq_left_of_eq_true (eq_true hji),
      ite_eq_left_iff.mpr fun hn => False.elim (hn (decide_eq_true hji))]
    exact encExpand_eqBitBlockCircuit D scr _ _ _ _ _ _ _ _ _
      (offCand D.M q D.w D.L R + i.val * D.L)
      (offCand D.M q D.w D.L R + j.val * D.L)
      (offEqScrL D.M q D.w D.L R)
      (fun bit => by simp [selCandWire, mkBlockWire_val, Nat.add_assoc])
      (fun bit => by simp [selCandWire, mkBlockWire_val, Nat.add_assoc])
      (fun s => rfl)
  · rw [dite_eq_right_iff.mpr fun h => False.elim (hji h),
      ite_eq_right_iff.mpr fun h => False.elim (hji (of_decide_eq_true h)), encExpand_nil]

def dedupIsUniqueRaw (q R : ℕ) (c : CompCtx) : List CircuitSym :=
  let M := ctxM c; let w := ctxW c; let L := ctxL c
  let C := dedupCandCount M q R
  (List.range C).flatMap fun i =>
    conjRevRawFn
      (prefixMatchConstRaw C (fun j => offDupPair M q w L R + (i * C + j))
        false (offPrefScrC M q w L R))
      (rawGate2 .opCNOT (offPrefScrC M q w L R + C) (offIsUnique M q w L R + i))

def dedupIsUniqueInpFn (q R : ℕ) (ci : CompCtx × ℕ) (j : ℕ) : ℕ :=
  offDupPair (ctxM ci.1) q (ctxW ci.1) (ctxL ci.1) R +
    (ci.2 * dedupCandCount (ctxM ci.1) q R + j)

noncomputable def dedupIsUniqueInpComp (q R : ℕ) :
    PolyComp (pairEnc (pairEnc compCtxEnc natEnc) natEnc) natEnc
      (fun p => dedupIsUniqueInpFn q R p.1 p.2) :=
  let e1 := pairEnc compCtxEnc natEnc
  let pE1_2 := PolyComp.fst e1 natEnc
  let pJ2 := PolyComp.snd e1 natEnc
  let hc2 := pE1_2.seq (PolyComp.fst compCtxEnc natEnc)
  let pI2 := pE1_2.seq (PolyComp.snd compCtxEnc natEnc)
  PolyComp.add (cOffDupPairComp q R hc2)
    (PolyComp.add (PolyComp.mul pI2 (cCandCountComp q R hc2)) pJ2)

noncomputable def dedupIsUniqueComp (q R : ℕ) :
    PolyComp compCtxEnc rawEnc (dedupIsUniqueRaw q R) :=
  let e0 := compCtxEnc
  let hc0 := PolyComp.idComp e0
  let hc1 := PolyComp.fst e0 natEnc
  let pI1 := PolyComp.snd e0 natEnc
  let hC1 := cCandCountComp q R hc1
  let hPref1 := cOffPrefScrCComp q R hc1
  let hPm := prefixMatchConstComp false hC1 (dedupIsUniqueInpComp q R) hPref1
  let hMid := PolyComp.gate2 .opCNOT (PolyComp.add hPref1 hC1)
    (PolyComp.add (cOffIsUniqueComp q R hc1) pI1)
  PolyComp.flatMapRange (cCandCountComp q R hc0) (PolyComp.conjRevRaw hPm hMid)

lemma encExpand_dedupIsUniqueCircuit {q R T : ℕ} (D : GateAdaptiveVerifier q) :
    encExpand D (selCtrlScratchWire D.M q D.w D.L R T)
      (dedupIsUniqueCircuit D.M q D.w D.L R T) =
      dedupIsUniqueRaw q R (mkCompCtx T D) := by
  let scr := selCtrlScratchWire D.M q D.w D.L R T
  unfold dedupIsUniqueCircuit dedupIsUniqueRaw
  dsimp only [mkCompCtx, ctxM, ctxW, ctxL]
  refine encExpand_finRange_flatMap D scr _ _ fun i => ?_
  rw [encExpand_conj_rev D scr _ _ (noCtrl_of_isClassical (isClassicalCircuit_prefixMatchCircuit _ _ _ _))]
  congr 1
  · exact encExpand_prefixMatchCircuit_const D scr _ false _ _
      (fun j => offDupPair D.M q D.w D.L R + (i.val * dedupCandCount D.M q R + j))
      (offPrefScrC D.M q D.w D.L R)
      (fun _ => rfl) (fun _ => rfl)
  · rw [encExpand_cnot]; rfl

def dedupWriteMatchRaw (q R : ℕ) (c : CompCtx) : List CircuitSym :=
  let M := ctxM c; let w := ctxW c; let L := ctxL c
  let C := dedupCandCount M q R
  let q' := compiledQueryCount M q R
  (List.range C).flatMap fun i =>
    (List.range q').flatMap fun a =>
      rawGate3 .opToffoli
        (offIsUnique M q w L R + i)
        (offDedupDP M q w L R + (i * (C + 1) + a))
        (offWriteMatch M q w L R + (i * q' + a))

noncomputable def dedupWriteMatchComp (q R : ℕ) :
    PolyComp compCtxEnc rawEnc (dedupWriteMatchRaw q R) :=
  let e0 := compCtxEnc
  let e1 := pairEnc e0 natEnc
  let e2 := pairEnc e1 natEnc
  let hc0 := PolyComp.idComp e0
  let hc1 := PolyComp.fst e0 natEnc
  let hc2 := (PolyComp.fst e1 natEnc).seq hc1
  let pI2 := (PolyComp.fst e1 natEnc).seq (PolyComp.snd e0 natEnc)
  let pA2 := PolyComp.snd e1 natEnc
  let hC1_2 := PolyComp.add (cCandCountComp q R hc2) (PolyComp.const e2 natEnc 1)
  let hq'2 := cQueryCountComp q R hc2
  PolyComp.flatMapRange (cCandCountComp q R hc0)
    (PolyComp.flatMapRange (cQueryCountComp q R hc1)
      (PolyComp.gate3 .opToffoli
        (PolyComp.add (cOffIsUniqueComp q R hc2) pI2)
        (PolyComp.add (cOffDedupDPComp q R hc2) (PolyComp.add (PolyComp.mul pI2 hC1_2) pA2))
        (PolyComp.add (cOffWriteMatchComp q R hc2) (PolyComp.add (PolyComp.mul pI2 hq'2) pA2))))

lemma encExpand_dedupWriteMatchCircuit {q R T : ℕ} (D : GateAdaptiveVerifier q) :
    encExpand D (selCtrlScratchWire D.M q D.w D.L R T)
      (dedupWriteMatchCircuit D.M q D.w D.L R T) =
      dedupWriteMatchRaw q R (mkCompCtx T D) := by
  let scr := selCtrlScratchWire D.M q D.w D.L R T
  unfold dedupWriteMatchCircuit dedupWriteMatchRaw
  dsimp only [mkCompCtx, ctxM, ctxW, ctxL]
  refine encExpand_finRange_flatMap D scr _ _ fun i => ?_
  refine encExpand_finRange_map D scr _ _ fun a => ?_
  rw [encExpand_toffoli]; rfl

def dedupCopyRaw (q R : ℕ) (c : CompCtx) : List CircuitSym :=
  let M := ctxM c; let w := ctxW c; let L := ctxL c
  let C := dedupCandCount M q R
  let q' := compiledQueryCount M q R
  (List.range C).flatMap fun i =>
    (List.range q').flatMap fun a =>
      (List.range L).flatMap fun bit =>
        rawGate3 .opToffoli
          (offWriteMatch M q w L R + (i * q' + a))
          (offCand M q w L R + (i * L + bit))
          (a * L + bit)

noncomputable def dedupCopyComp (q R : ℕ) :
    PolyComp compCtxEnc rawEnc (dedupCopyRaw q R) :=
  let e0 := compCtxEnc
  let e1 := pairEnc e0 natEnc
  let e2 := pairEnc e1 natEnc
  let hc0 := PolyComp.idComp e0
  let hc1 := PolyComp.fst e0 natEnc
  let hc2 := (PolyComp.fst e1 natEnc).seq hc1
  let hc3 := (PolyComp.fst e2 natEnc).seq hc2
  let pI3 := ((PolyComp.fst e2 natEnc).seq (PolyComp.fst e1 natEnc)).seq (PolyComp.snd e0 natEnc)
  let pA3 := (PolyComp.fst e2 natEnc).seq (PolyComp.snd e1 natEnc)
  let pBit3 := PolyComp.snd e2 natEnc
  let hL3 := cLComp hc3
  let hq'3 := cQueryCountComp q R hc3
  PolyComp.flatMapRange (cCandCountComp q R hc0)
    (PolyComp.flatMapRange (cQueryCountComp q R hc1)
      (PolyComp.flatMapRange (cLComp hc2)
        (PolyComp.gate3 .opToffoli
          (PolyComp.add (cOffWriteMatchComp q R hc3) (PolyComp.add (PolyComp.mul pI3 hq'3) pA3))
          (PolyComp.add (cOffCandComp q R hc3) (PolyComp.add (PolyComp.mul pI3 hL3) pBit3))
          (PolyComp.add (PolyComp.mul pA3 hL3) pBit3))))

lemma encExpand_dedupCopyCircuit {q R T : ℕ} (D : GateAdaptiveVerifier q) :
    encExpand D (selCtrlScratchWire D.M q D.w D.L R T)
      (dedupCopyCircuit D.M q D.w D.L R T) =
      dedupCopyRaw q R (mkCompCtx T D) := by
  let scr := selCtrlScratchWire D.M q D.w D.L R T
  unfold dedupCopyCircuit dedupCopyRaw
  dsimp only [mkCompCtx, ctxM, ctxW, ctxL]
  refine encExpand_finRange_flatMap D scr _ _ fun i => ?_
  refine encExpand_finRange_flatMap D scr _ _ fun a => ?_
  refine encExpand_finRange_map D scr _ _ fun bit => ?_
  rw [encExpand_toffoli]
  simp [selNAQueryWire, mkBlockWire_val]

def selectGatesRaw (q R : ℕ) (c : CompCtx) : List CircuitSym :=
  let M := ctxM c; let w := ctxW c; let L := ctxL c
  let oneW := offCtrlConsts M q L R
  let scrW := offCtrlConsts M q L R + 1
  let runSelDummies :=
    (List.range R).flatMap fun r =>
      dummyTrialRaw q w L oneW scrW
        (offSelDummy M q L R + r * dummyTrialWidth q w L) (ctxStages c)
  let dedupComp :=
    dedupCandPrepRaw q R c ++
      dedupDupPairRaw q R c ++
      dedupIsUniqueRaw q R c ++
      oneHotCountRaw (dedupCandCount M q R) (offIsUnique M q w L R) (offDedupDP M q w L R) ++
      dedupWriteMatchRaw q R c
  rawGate1 .opX oneW ++
    runSelDummies ++
    conjRevRawFn dedupComp (dedupCopyRaw q R c) ++
    rawGate1 .opX oneW

noncomputable def selectGatesComp (q R : ℕ) :
    PolyComp compCtxEnc rawEnc (selectGatesRaw q R) :=
  let e0 := compCtxEnc
  let hc0 := PolyComp.idComp e0
  let hc1 := PolyComp.fst e0 natEnc
  let pR1 := PolyComp.snd e0 natEnc
  let hOne0 := cOffCtrlConstsComp q R hc0
  let hDummies := PolyComp.flatMapRange (PolyComp.const e0 natEnc R)
    (dummyTrialComp q (cWComp hc1) (cLComp hc1)
      (cOffCtrlConstsComp q R hc1) (cScrWireComp q R hc1)
      (PolyComp.add (cOffSelDummyComp q R hc1) (PolyComp.mul pR1 (cDummyWidthComp q hc1)))
      (cStagesComp hc1))
  let hPop := oneHotCountComp (cCandCountComp q R hc0)
    (cOffIsUniqueComp q R hc0) (cOffDedupDPComp q R hc0)
  let hDedupComp :=
    PolyComp.appendRaw
      (PolyComp.appendRaw
        (PolyComp.appendRaw
          (PolyComp.appendRaw (dedupCandPrepComp q R) (dedupDupPairComp q R))
          (dedupIsUniqueComp q R))
        hPop)
      (dedupWriteMatchComp q R)
  let hDedupPad := PolyComp.conjRevRaw hDedupComp (dedupCopyComp q R)
  PolyComp.appendRaw
    (PolyComp.appendRaw
      (PolyComp.appendRaw (PolyComp.gate1 .opX hOne0) hDummies)
      hDedupPad)
    (PolyComp.gate1 .opX hOne0)

private lemma noCtrl_dedupComputeCircuit (M q w L R T : ℕ) :
    ∀ g ∈ dedupComputeCircuit M q w L R T, hasNoCtrlStage g = true := by
  unfold dedupComputeCircuit
  refine noCtrl_append (noCtrl_append (noCtrl_append (noCtrl_append ?_ ?_) ?_) ?_) ?_
  · unfold dedupCandPrepCircuit
    refine noCtrl_append
      (noCtrl_flatMap _ _ fun _ _ => noCtrl_flatMap _ _ fun _ _ g hg => ?_)
      (noCtrl_flatMap _ _ fun _ _ => noCtrl_flatMap _ _ fun _ _ g hg => ?_)
    · rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl
    · split_ifs at hg
      · simp at hg; subst hg; rfl
      · simp at hg
  · unfold dedupDupPairCircuit
    refine noCtrl_flatMap _ _ fun _ _ => noCtrl_flatMap _ _ fun _ _ => ?_
    split_ifs
    · exact noCtrl_of_isClassical (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _)
    · intro _ h; simp at h
  · unfold dedupIsUniqueCircuit
    refine noCtrl_flatMap _ _ fun _ _ => ?_
    exact noCtrl_append
      (noCtrl_append (noCtrl_of_isClassical (isClassicalCircuit_prefixMatchCircuit _ _ _ _))
        (by intro g hg; simp at hg; subst hg; rfl))
      (noCtrl_reverse (noCtrl_of_isClassical (isClassicalCircuit_prefixMatchCircuit _ _ _ _)))
  · exact noCtrl_of_isClassical (isClassicalCircuit_oneHotCountCircuit _ _ _)
  · unfold dedupWriteMatchCircuit
    refine noCtrl_flatMap _ _ fun _ _ g hg => ?_
    rcases List.mem_map.mp hg with ⟨_, _, rfl⟩; rfl

theorem selectGatesRaw_spec {q R T : ℕ} (D : GateAdaptiveVerifier q) :
    selectGatesRaw q R (mkCompCtx T D) =
      ((compileGateNonAdaptive R T D).selectGates).flatMap encodeUnivGate := by
  change selectGatesRaw q R (mkCompCtx T D) =
    encExpand D (selCtrlScratchWire D.M q D.w D.L R T) (selectTemplate D.M q D.w D.L R T)
  let scr := selCtrlScratchWire D.M q D.w D.L R T
  symm
  unfold selectTemplate selectGatesRaw
  dsimp only [mkCompCtx, ctxM, ctxW, ctxL, ctxStages]
  rw [encExpand_append, encExpand_append, encExpand_append, encExpand_pauliX]
  have hone_val : (selOneWire D.M q D.w D.L R T).val = offCtrlConsts D.M q D.L R := by
    simp [selOneWire, mkBlockWire_val]
  have hscr_val : scr.val = offCtrlConsts D.M q D.L R + 1 := by
    simp [scr, selCtrlScratchWire, mkBlockWire_val]
  rw [hone_val]
  congr 1
  congr 1
  · congr 1
    refine encExpand_finRange_flatMap D scr _ _ fun r => ?_
    rw [encExpand_dummyTrialCircuit D (selOneWire D.M q D.w D.L R T) scr
      (selDummyBlockEmb D.M q D.w D.L R T r) _
      (fin_ne_of_lt (by rw [hone_val, hscr_val]; omega))
      (fun u => fin_ne_of_gt (by
        rw [hscr_val]
        simp only [selDummyBlockEmb, Function.Embedding.coeFn_mk, selDummyBlockWire,
          mkBlockWire_val]
        unfold offSelDummy; omega))
      (offSelDummy D.M q D.L R + r.val * dummyTrialWidth q D.w D.L)
      (fun u => by simp [selDummyBlockEmb, selDummyBlockWire, mkBlockWire_val, Nat.add_assoc]),
      hone_val, hscr_val]
  · unfold dedupPadCircuit
    rw [encExpand_conj_rev D scr _ _ (noCtrl_dedupComputeCircuit D.M q D.w D.L R T),
      encExpand_dedupCopyCircuit D]
    congr 1
    unfold dedupComputeCircuit
    rw [encExpand_append, encExpand_append, encExpand_append, encExpand_append,
      encExpand_dedupCandPrepCircuit D, encExpand_dedupDupPairCircuit D,
      encExpand_dedupIsUniqueCircuit D, encExpand_dedupWriteMatchCircuit D]
    congr 2
    unfold dedupPopcountCircuit
    exact encExpand_oneHotCountCircuit D scr _ _ _
      (offIsUnique D.M q D.w D.L R) (offDedupDP D.M q D.w D.L R)
      (fun _ => rfl) (fun _ => rfl)

/-! ## 5. Serialized `verifyTemplate` Synthesis (`verifyGatesRaw`, `verifyGatesComp`) -/

def estScheduleComputeRaw (q R : ℕ) (c : CompCtx) (r : ℕ) : List CircuitSym :=
  let T := ctxT c; let M := ctxM c; let w := ctxW c; let L := ctxL c
  let hitComp :=
    (List.range T).flatMap fun j =>
      eqBitBlockRaw (q * L)
        (offEstDummy M q w L R + (r * T + j) * dummyTrialWidth q w L)
        (offSelDummy M q L R + r * dummyTrialWidth q w L)
        (offEqScrQL M q w L R T)
        (offEstHit M q w L R T + j)
  let popDP := oneHotCountRaw T (offEstHit M q w L R T) (offEstDP M q w L R T)
  let thresh :=
    (List.range (T + 1)).flatMap fun n =>
      (List.range T).flatMap fun k =>
        if groverStepActive q T n k then
          rawGate2 .opCNOT
            (offEstDP M q w L R T + (T * (T + 1) + n))
            (offRunStep M q w L R T + k)
        else []
  hitComp ++ popDP ++ thresh

noncomputable def estScheduleComputeComp (q R : ℕ) :
    PolyComp (pairEnc compCtxEnc natEnc) rawEnc (fun p => estScheduleComputeRaw q R p.1 p.2) :=
  let e1 := pairEnc compCtxEnc natEnc
  let e2 := pairEnc e1 natEnc
  let e3 := pairEnc e2 natEnc
  let hc1 := PolyComp.fst compCtxEnc natEnc
  let pR1 := PolyComp.snd compCtxEnc natEnc
  let hc2 := (PolyComp.fst e1 natEnc).seq hc1
  let pR2 := (PolyComp.fst e1 natEnc).seq pR1
  let pJ2 := PolyComp.snd e1 natEnc
  let hDum2 := cDummyWidthComp q hc2
  let hHit := PolyComp.flatMapRange (cTComp hc1)
    (eqBitBlockComp
      (PolyComp.mul (PolyComp.const e2 natEnc q) (cLComp hc2))
      (PolyComp.add (cOffEstDummyComp q R hc2)
        (PolyComp.mul (PolyComp.add (PolyComp.mul pR2 (cTComp hc2)) pJ2) hDum2))
      (PolyComp.add (cOffSelDummyComp q R hc2) (PolyComp.mul pR2 hDum2))
      (cOffEqScrQLComp q R hc2)
      (PolyComp.add (cOffEstHitComp q R hc2) pJ2))
  let hPop := oneHotCountComp (cTComp hc1) (cOffEstHitComp q R hc1) (cOffEstDPComp q R hc1)
  let hc3 := (PolyComp.fst e2 natEnc).seq hc2
  let pN3 := (PolyComp.fst e2 natEnc).seq pJ2
  let pK3 := PolyComp.snd e2 natEnc
  let hT3 := cTComp hc3
  let p2k3 := PolyComp.add (PolyComp.mul (PolyComp.const e3 natEnc 2) pK3)
    (PolyComp.const e3 natEnc 3)
  let pLhs := PolyComp.mul
    (PolyComp.mul (PolyComp.mul p2k3 p2k3) (PolyComp.const e3 natEnc (2 ^ (q + 1))))
    pN3
  let pRhs := PolyComp.mul (PolyComp.const e3 natEnc 2) hT3
  let pAct := (PolyComp.pair (pN3.seq natIsPos) ((PolyComp.pair pLhs pRhs).seq natLe)).seq boolAnd
  let hT1_3 := PolyComp.add hT3 (PolyComp.const e3 natEnc 1)
  let hThreshBody := PolyComp.ite pAct
    (PolyComp.gate2 .opCNOT
      (PolyComp.add (cOffEstDPComp q R hc3)
        (PolyComp.add (PolyComp.mul hT3 hT1_3) pN3))
      (PolyComp.add (cOffRunStepComp q R hc3) pK3))
    (PolyComp.const e3 rawEnc [])
  let hThresh := PolyComp.flatMapRange
    (PolyComp.add (cTComp hc1) (PolyComp.const e1 natEnc 1))
    (PolyComp.flatMapRange (cTComp hc2) hThreshBody)
  PolyComp.appendRaw (PolyComp.appendRaw hHit hPop) hThresh

lemma encExpand_estScheduleComputeCircuit {q R T : ℕ} (D : GateAdaptiveVerifier q) (r : Fin R) :
    encExpand D (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T))
      (estScheduleComputeCircuit D.M q D.w D.L R T r) =
      estScheduleComputeRaw q R (mkCompCtx T D) r.val := by
  let scr := vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T)
  unfold estScheduleComputeCircuit estScheduleComputeRaw
  dsimp only [mkCompCtx, ctxT, ctxM, ctxW, ctxL]
  rw [encExpand_append, encExpand_append]
  congr 1
  · congr 1
    · refine encExpand_finRange_flatMap D scr _ _ fun j => ?_
      exact encExpand_eqBitBlockCircuit D scr _ _ _ _ _ _ _ _ _
        (offEstDummy D.M q D.w D.L R + (r.val * T + j.val) * dummyTrialWidth q D.w D.L)
        (offSelDummy D.M q D.L R + r.val * dummyTrialWidth q D.w D.L)
        (offEqScrQL D.M q D.w D.L R T)
        (fun idx => by
          have hd := Nat.div_add_mod' idx.val D.L
          simp only [vWire, liftSelWire_val, selEstPathWire, selEstDummyBlockWire, mkBlockWire_val]
          omega)
        (fun idx => by
          have hd := Nat.div_add_mod' idx.val D.L
          simp only [vWire, liftSelWire_val, selPathWire, selDummyBlockWire, mkBlockWire_val]
          omega)
        (fun _ => rfl)
    · exact encExpand_oneHotCountCircuit D scr _ _ _
        (offEstHit D.M q D.w D.L R T) (offEstDP D.M q D.w D.L R T)
        (fun _ => rfl) (fun _ => rfl)
  · refine encExpand_finRange_flatMap D scr _ _ fun n => ?_
    refine encExpand_finRange_flatMap D scr _ _ fun k => ?_
    rw [groverStepActive_eq k.isLt]
    by_cases hk : k.val < integerGroverSteps q T n.val
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hk),
        ite_eq_left_iff.mpr fun hn => False.elim (hn (decide_eq_true hk)), encExpand_cnot]
      rfl
    · rw [ite_eq_right_iff.mpr fun h => False.elim (hk h),
        ite_eq_right_iff.mpr fun h => False.elim (hk (of_decide_eq_true h)), encExpand_nil]

def routeSwapRaw (q R : ℕ) (c : CompCtx) (r : ℕ) : List CircuitSym :=
  let T := ctxT c; let M := ctxM c; let w := ctxW c; let L := ctxL c
  let q' := compiledQueryCount M q R
  let rmW := offRouteMatch M q w L R T
  let roundBase := offRoundSim M q w L R T + r * roundSimWidth q w L
  (List.range q).flatMap fun s =>
    (List.range q').flatMap fun a =>
      conjRevRawFn
        (eqBitBlockRaw L
          (offSelDummy M q L R + (r * dummyTrialWidth q w L + s * L))
          (a * L) (offEqScrL M q w L R) rmW)
        (cswapRaw rmW
          (roundBase + ((L + 1 + w) + q * L + s))
          (selTotalWires M q w L R T + a))

noncomputable def routeSwapComp (q R : ℕ) :
    PolyComp (pairEnc compCtxEnc natEnc) rawEnc (fun p => routeSwapRaw q R p.1 p.2) :=
  let e1 := pairEnc compCtxEnc natEnc
  let e2 := pairEnc e1 natEnc
  let e3 := pairEnc e2 natEnc
  let hc1 := PolyComp.fst compCtxEnc natEnc
  let pR1 := PolyComp.snd compCtxEnc natEnc
  let hc2 := (PolyComp.fst e1 natEnc).seq hc1
  let hc3 := (PolyComp.fst e2 natEnc).seq hc2
  let pR3 := ((PolyComp.fst e2 natEnc).seq (PolyComp.fst e1 natEnc)).seq pR1
  let pS3 := (PolyComp.fst e2 natEnc).seq (PolyComp.snd e1 natEnc)
  let pA3 := PolyComp.snd e2 natEnc
  let hL3 := cLComp hc3
  let hRm3 := cOffRouteMatchComp q R hc3
  let hRoundBase3 := PolyComp.add (cOffRoundSimComp q R hc3)
    (PolyComp.mul pR3 (cRoundSimWidthComp q hc3))
  let hActPf3 := PolyComp.add hRoundBase3
    (PolyComp.add
      (PolyComp.add
        (PolyComp.add (PolyComp.add hL3 (PolyComp.const e3 natEnc 1)) (cWComp hc3))
        (PolyComp.mul (PolyComp.const e3 natEnc q) hL3))
      pS3)
  let hCmp := eqBitBlockComp hL3
    (PolyComp.add (cOffSelDummyComp q R hc3)
      (PolyComp.add (PolyComp.mul pR3 (cDummyWidthComp q hc3)) (PolyComp.mul pS3 hL3)))
    (PolyComp.mul pA3 hL3)
    (cOffEqScrLComp q R hc3) hRm3
  let hSwp := cswapComp hRm3 hActPf3 (PolyComp.add (cSelTotalWiresComp q R hc3) pA3)
  PolyComp.flatMapRange (PolyComp.const e1 natEnc q)
    (PolyComp.flatMapRange (cQueryCountComp q R hc2) (PolyComp.conjRevRaw hCmp hSwp))

lemma encExpand_routeSwapCircuit {q R T : ℕ} (D : GateAdaptiveVerifier q) (r : Fin R) :
    encExpand D (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T))
      (routeSwapCircuit D.M q D.w D.L R T r) =
      routeSwapRaw q R (mkCompCtx T D) r.val := by
  let scr := vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T)
  unfold routeSwapCircuit routeSwapRaw
  dsimp only [mkCompCtx, ctxT, ctxM, ctxW, ctxL]
  refine encExpand_finRange_flatMap D scr _ _ fun s => ?_
  refine encExpand_finRange_flatMap D scr _ _ fun a => ?_
  rw [encExpand_conj_rev D scr _ _
    (noCtrl_of_isClassical (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _))]
  congr 1
  · exact encExpand_eqBitBlockCircuit D scr _ _ _ _ _ _ _ _ _
      (offSelDummy D.M q D.L R + (r.val * dummyTrialWidth q D.w D.L + s.val * D.L))
      (a.val * D.L) (offEqScrL D.M q D.w D.L R)
      (fun bit => by simp [vWire, liftSelWire_val, selPathWire, selDummyBlockWire,
        mkBlockWire_val, Nat.add_assoc])
      (fun bit => by simp [vWire, liftSelWire_val, selNAQueryWire, mkBlockWire_val])
      (fun _ => rfl)
  · rw [encExpand_cswapCircuit]
    simp [vWire, liftSelWire_val, selRouteMatchWire, selActivePfWire, selRoundSimBlockWire,
      mkBlockWire_val, Nat.add_assoc]

def rejPredicateComputeRaw (q R : ℕ) (c : CompCtx) (r : ℕ) : List CircuitSym :=
  let T := ctxT c; let M := ctxM c; let w := ctxW c; let L := ctxL c
  let roundBase := offRoundSim M q w L R T + r * roundSimWidth q w L
  let outW := roundBase + L
  let eqBit := offRouteMatch M q w L R T
  let resW := offRejRes M q w L R T
  conjRevRawFn
    (eqBitBlockRaw (q * L)
      (roundBase + (L + 1 + w))
      (offSelDummy M q L R + r * dummyTrialWidth q w L)
      (offEqScrQL M q w L R T) eqBit)
    (rawGate1 .opX outW ++ rawGate3 .opToffoli eqBit outW resW ++ rawGate1 .opX outW)

noncomputable def rejPredicateComputeComp (q R : ℕ) :
    PolyComp (pairEnc compCtxEnc natEnc) rawEnc
      (fun p => rejPredicateComputeRaw q R p.1 p.2) :=
  let e1 := pairEnc compCtxEnc natEnc
  let hc1 := PolyComp.fst compCtxEnc natEnc
  let pR1 := PolyComp.snd compCtxEnc natEnc
  let hL1 := cLComp hc1
  let hRoundBase1 := PolyComp.add (cOffRoundSimComp q R hc1)
    (PolyComp.mul pR1 (cRoundSimWidthComp q hc1))
  let hOutW := PolyComp.add hRoundBase1 hL1
  let hEqBit := cOffRouteMatchComp q R hc1
  let hResW := cOffRejResComp q R hc1
  let hEq := eqBitBlockComp
    (PolyComp.mul (PolyComp.const e1 natEnc q) hL1)
    (PolyComp.add hRoundBase1
      (PolyComp.add (PolyComp.add hL1 (PolyComp.const e1 natEnc 1)) (cWComp hc1)))
    (PolyComp.add (cOffSelDummyComp q R hc1) (PolyComp.mul pR1 (cDummyWidthComp q hc1)))
    (cOffEqScrQLComp q R hc1) hEqBit
  let hMid := PolyComp.appendRaw
    (PolyComp.appendRaw (PolyComp.gate1 .opX hOutW)
      (PolyComp.gate3 .opToffoli hEqBit hOutW hResW))
    (PolyComp.gate1 .opX hOutW)
  PolyComp.conjRevRaw hEq hMid

lemma encExpand_rejPredicateComputeCircuit {q R T : ℕ} (D : GateAdaptiveVerifier q) (r : Fin R) :
    encExpand D (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T))
      (rejPredicateComputeCircuit D.M q D.w D.L R T r) =
      rejPredicateComputeRaw q R (mkCompCtx T D) r.val := by
  let scr := vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T)
  unfold rejPredicateComputeCircuit rejPredicateComputeRaw
  dsimp only [mkCompCtx, ctxT, ctxM, ctxW, ctxL]
  rw [encExpand_conj_rev D scr _ _
    (noCtrl_of_isClassical (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _))]
  congr 1
  · exact encExpand_eqBitBlockCircuit D scr _ _ _ _ _ _ _ _ _
      (offRoundSim D.M q D.w D.L R T + r.val * roundSimWidth q D.w D.L + (D.L + 1 + D.w))
      (offSelDummy D.M q D.L R + r.val * dummyTrialWidth q D.w D.L)
      (offEqScrQL D.M q D.w D.L R T)
      (fun idx => by
        have hd := Nat.div_add_mod' idx.val D.L
        simp only [vWire, liftSelWire_val, selSimHistWire, selRoundSimBlockWire, mkBlockWire_val]
        omega)
      (fun idx => by
        have hd := Nat.div_add_mod' idx.val D.L
        simp only [vWire, liftSelWire_val, selPathWire, selDummyBlockWire, mkBlockWire_val]
        omega)
      (fun _ => rfl)
  · change encExpand D scr ([.pauliX _] ++ [.toffoli _ _ _ _ _ _] ++ [.pauliX _]) = _
    rw [encExpand_append, encExpand_append, encExpand_pauliX, encExpand_toffoli]
    simp [vWire, liftSelWire_val, selRouteMatchWire, selSimWSWire, selRoundSimBlockWire,
      selRejResWire, mkBlockWire_val, Nat.add_assoc]

private lemma noCtrl_rejPredicateComputeCircuit (M q w L R T : ℕ) (r : Fin R) :
    ∀ g ∈ rejPredicateComputeCircuit M q w L R T r, hasNoCtrlStage g = true := by
  unfold rejPredicateComputeCircuit
  dsimp only
  refine noCtrl_append
    (noCtrl_append
      (noCtrl_of_isClassical (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _)) ?_)
    (noCtrl_reverse
      (noCtrl_of_isClassical (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _)))
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> rfl

def ctrlJordanStepRaw (q R : ℕ) (c : CompCtx) (r k : ℕ) : List CircuitSym :=
  let T := ctxT c; let M := ctxM c; let w := ctxW c; let L := ctxL c
  let ctrlW := offRunStep M q w L R T + k
  let scrW := offCtrlConsts M q L R + 1
  let roundBase := offRoundSim M q w L R T + r * roundSimWidth q w L
  let K_in := L + 1 + w + q * L
  let cURaw := ctrlPathSimRaw q w L ctrlW scrW roundBase (ctxStages c)
  let reflRej := conjRevRawFn (rejPredicateComputeRaw q R c r)
    (czWireRaw ctrlW (offRejRes M q w L R T))
  let reflIn :=
    conjRevRawFn
      (prefixMatchConstRaw K_in (fun idx => roundBase + idx) false (offInMatchAcc M q w L R T))
      (czWireRaw ctrlW (offInMatchAcc M q w L R T + K_in)) ++
    rawGate1 .opZ ctrlW
  conjRevRawFn cURaw reflRej ++ reflIn

noncomputable def ctrlJordanStepComp (q R : ℕ) :
    PolyComp (pairEnc (pairEnc compCtxEnc natEnc) natEnc) rawEnc
      (fun p => ctrlJordanStepRaw q R p.1.1 p.1.2 p.2) :=
  let e1 := pairEnc compCtxEnc natEnc
  let e2 := pairEnc e1 natEnc
  let pE1 := PolyComp.fst e1 natEnc
  let pK2 := PolyComp.snd e1 natEnc
  let hc2 := pE1.seq (PolyComp.fst compCtxEnc natEnc)
  let pR2 := pE1.seq (PolyComp.snd compCtxEnc natEnc)
  let hL2 := cLComp hc2
  let hw2 := cWComp hc2
  let hCtrl2 := PolyComp.add (cOffRunStepComp q R hc2) pK2
  let hRoundBase2 := PolyComp.add (cOffRoundSimComp q R hc2)
    (PolyComp.mul pR2 (cRoundSimWidthComp q hc2))
  let hKin2 := PolyComp.add
    (PolyComp.add (PolyComp.add hL2 (PolyComp.const e2 natEnc 1)) hw2)
    (PolyComp.mul (PolyComp.const e2 natEnc q) hL2)
  let hcU := ctrlPathSimComp q hw2 hL2 hCtrl2 (cScrWireComp q R hc2) hRoundBase2
    (cStagesComp hc2)
  let hReflRej := PolyComp.conjRevRaw (pE1.seq (rejPredicateComputeComp q R))
    (czWireComp hCtrl2 (cOffRejResComp q R hc2))
  let pE2_3 := PolyComp.fst e2 natEnc
  let pIdx3 := PolyComp.snd e2 natEnc
  let hInMatch2 := cOffInMatchAccComp q R hc2
  let hPmIn := prefixMatchConstComp false hKin2
    (PolyComp.add (pE2_3.seq hRoundBase2) pIdx3) hInMatch2
  let hReflIn := PolyComp.appendRaw
    (PolyComp.conjRevRaw hPmIn (czWireComp hCtrl2 (PolyComp.add hInMatch2 hKin2)))
    (PolyComp.gate1 .opZ hCtrl2)
  PolyComp.appendRaw (PolyComp.conjRevRaw hcU hReflRej) hReflIn

lemma encExpand_ctrlJordanStepCircuit {q R T : ℕ} (D : GateAdaptiveVerifier q)
    (r : Fin R) (k : Fin T) :
    encExpand D (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T))
      (ctrlJordanStepCircuit D.M q D.w D.L R T r k) =
      ctrlJordanStepRaw q R (mkCompCtx T D) r.val k.val := by
  let scr := vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T)
  unfold ctrlJordanStepCircuit ctrlJordanStepRaw
  dsimp only [mkCompCtx, ctxT, ctxM, ctxW, ctxL, ctxStages]
  rw [encExpand_append, encExpand_conj_inv]
  congr 1
  · congr 1
    · rw [encExpand_ctrlPathSimCircuit D r _ _
        (vWire_ne D.M q D.w D.L R T (mkBlockWire_ne_of_ge (by
          unfold offRunStep offEstDP offEstHit offVerifyScr offRoundSim offEstDummy offDedup
            offSelDummy; omega)))]
      rfl
    · unfold ctrlReflRejCircuit
      rw [encExpand_conj_rev D scr _ _ (noCtrl_rejPredicateComputeCircuit D.M q D.w D.L R T r),
        encExpand_rejPredicateComputeCircuit D r, encExpand_czWireCircuit]
      rfl
  · unfold ctrlReflInCircuit
    rw [encExpand_append,
      encExpand_conj_rev D scr _ _
        (noCtrl_of_isClassical (isClassicalCircuit_prefixMatchCircuit _ _ _ _)),
      encExpand_pauliZ]
    congr 1
    congr 1
    · exact encExpand_prefixMatchCircuit_const D scr _ false _ _
        (fun idx => offRoundSim D.M q D.w D.L R T + r.val * roundSimWidth q D.w D.L + idx)
        (offInMatchAcc D.M q D.w D.L R T)
        (fun idx => by simp [vWire, liftSelWire_val, selRoundSimBlockWire, mkBlockWire_val,
          Nat.add_assoc])
        (fun _ => rfl)
    · rw [encExpand_czWireCircuit]; rfl

def roundSimRaw (q R : ℕ) (c : CompCtx) (r : ℕ) : List CircuitSym :=
  let T := ctxT c; let M := ctxM c; let w := ctxW c; let L := ctxL c
  let oneW := offCtrlConsts M q L R
  let scrW := offCtrlConsts M q L R + 1
  let roundBase := offRoundSim M q w L R T + r * roundSimWidth q w L
  let jordanAll := (List.range T).flatMap fun k => ctrlJordanStepRaw q R c r k
  let cUOne := ctrlPathSimRaw q w L oneW scrW roundBase (ctxStages c)
  let recFlag := conjRevRawFn (rejPredicateComputeRaw q R c r)
    (rawGate2 .opCNOT (offRejRes M q w L R T) (roundBase + ((L + 1 + w) + q * L + q)))
  let mid1 := conjRevRawFn cUOne recFlag
  let mid2 := conjRevRawFn (routeSwapRaw q R c r) (jordanAll ++ mid1)
  conjRevRawFn (estScheduleComputeRaw q R c r) mid2

noncomputable def roundSimComp (q R : ℕ) :
    PolyComp (pairEnc compCtxEnc natEnc) rawEnc (fun p => roundSimRaw q R p.1 p.2) :=
  let e1 := pairEnc compCtxEnc natEnc
  let hc1 := PolyComp.fst compCtxEnc natEnc
  let pR1 := PolyComp.snd compCtxEnc natEnc
  let hL1 := cLComp hc1
  let hw1 := cWComp hc1
  let hRoundBase1 := PolyComp.add (cOffRoundSimComp q R hc1)
    (PolyComp.mul pR1 (cRoundSimWidthComp q hc1))
  let hJordanAll := PolyComp.flatMapRange (cTComp hc1) (ctrlJordanStepComp q R)
  let hcUOne := ctrlPathSimComp q hw1 hL1
    (cOffCtrlConstsComp q R hc1) (cScrWireComp q R hc1) hRoundBase1 (cStagesComp hc1)
  let hFlagW := PolyComp.add hRoundBase1
    (PolyComp.add
      (PolyComp.add
        (PolyComp.add (PolyComp.add hL1 (PolyComp.const e1 natEnc 1)) hw1)
        (PolyComp.mul (PolyComp.const e1 natEnc q) hL1))
      (PolyComp.const e1 natEnc q))
  let hRec := PolyComp.conjRevRaw (rejPredicateComputeComp q R)
    (PolyComp.gate2 .opCNOT (cOffRejResComp q R hc1) hFlagW)
  let hMid1 := PolyComp.conjRevRaw hcUOne hRec
  let hMid2 := PolyComp.conjRevRaw (routeSwapComp q R) (PolyComp.appendRaw hJordanAll hMid1)
  PolyComp.conjRevRaw (estScheduleComputeComp q R) hMid2

private lemma noCtrl_estScheduleComputeCircuit (M q w L R T : ℕ) (r : Fin R) :
    ∀ g ∈ estScheduleComputeCircuit M q w L R T r, hasNoCtrlStage g = true := by
  unfold estScheduleComputeCircuit
  refine noCtrl_append (noCtrl_append ?_ ?_) ?_
  · exact noCtrl_flatMap _ _ fun _ _ =>
      noCtrl_of_isClassical (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _)
  · exact noCtrl_of_isClassical (isClassicalCircuit_oneHotCountCircuit _ _ _)
  · refine noCtrl_flatMap _ _ fun _ _ => noCtrl_flatMap _ _ fun _ _ g hg => ?_
    split_ifs at hg
    · simp at hg; subst hg; rfl
    · simp at hg

private lemma noCtrl_routeSwapCircuit (M q w L R T : ℕ) (r : Fin R) :
    ∀ g ∈ routeSwapCircuit M q w L R T r, hasNoCtrlStage g = true := by
  unfold routeSwapCircuit
  refine noCtrl_flatMap _ _ fun _ _ => noCtrl_flatMap _ _ fun _ _ => ?_
  dsimp only
  exact noCtrl_append
    (noCtrl_append
      (noCtrl_of_isClassical (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _))
      (noCtrl_of_isClassical (isClassicalCircuit_cswapCircuit _ _ _ _ _ _)))
    (noCtrl_reverse
      (noCtrl_of_isClassical (isClassicalCircuit_eqBitBlockCircuit _ _ _ _ _ _ _ _ _)))

lemma encExpand_roundSimCircuit {q R T : ℕ} (D : GateAdaptiveVerifier q) (r : Fin R) :
    encExpand D (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T))
      (roundSimCircuit D.M q D.w D.L R T r) =
      roundSimRaw q R (mkCompCtx T D) r.val := by
  let scr := vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T)
  let sched := estScheduleComputeCircuit D.M q D.w D.L R T r
  let route := routeSwapCircuit D.M q D.w D.L R T r
  let oneW := vWire D.M q D.w D.L R T (selOneWire D.M q D.w D.L R T)
  have hone : ∀ u : Fin (roundSimWidth q D.w D.L),
      vWire D.M q D.w D.L R T (selRoundSimBlockWire D.M q D.w D.L R T r u) ≠ oneW :=
    fun _ => vWire_ne D.M q D.w D.L R T (mkBlockWire_ne_of_le (by
      unfold offRoundSim offEstDummy offDedup offSelDummy; omega)).symm
  let cU_one := ctrlPathSimCircuit D.M q D.w D.L R T r oneW hone
  let jord := (List.finRange T).flatMap fun k => ctrlJordanStepCircuit D.M q D.w D.L R T r k
  let recC := recordRoundFlagCircuit D.M q D.w D.L R T r
  have hassoc : roundSimCircuit D.M q D.w D.L R T r =
      sched ++
        (route ++
          (jord ++ (cU_one ++ recC ++ invertTemplateCircuit cU_one)) ++
          route.reverse) ++
        sched.reverse := by
    unfold roundSimCircuit
    dsimp only [sched, route, oneW, cU_one, jord, recC]
    simp only [List.append_assoc]
  rw [hassoc,
    encExpand_conj_rev D scr sched _ (noCtrl_estScheduleComputeCircuit D.M q D.w D.L R T r),
    encExpand_conj_rev D scr route _ (noCtrl_routeSwapCircuit D.M q D.w D.L R T r),
    encExpand_append,
    encExpand_conj_inv D scr cU_one recC,
    encExpand_estScheduleComputeCircuit D r,
    encExpand_routeSwapCircuit D r]
  unfold roundSimRaw
  dsimp only [mkCompCtx, ctxT, ctxM, ctxW, ctxL, ctxStages]
  congr 1
  congr 1
  congr 1
  · exact encExpand_finRange_flatMap D scr _ _ fun k => encExpand_ctrlJordanStepCircuit D r k
  · congr 1
    · rw [encExpand_ctrlPathSimCircuit D r oneW hone
        (vWire_ne D.M q D.w D.L R T (fin_ne_of_lt (by
          simp [selOneWire, selCtrlScratchWire, mkBlockWire_val])))]
      rfl
    · dsimp only [recC]
      unfold recordRoundFlagCircuit
      rw [encExpand_conj_rev D scr _ _ (noCtrl_rejPredicateComputeCircuit D.M q D.w D.L R T r),
        encExpand_rejPredicateComputeCircuit D r, encExpand_cnot]
      simp [mkCompCtx, vWire, liftSelWire_val, selRejResWire, selRoundFlagWire,
        selRoundSimBlockWire, mkBlockWire_val, Nat.add_assoc]

def verifyGatesRaw (q R : ℕ) (c : CompCtx) : List CircuitSym :=
  let T := ctxT c; let M := ctxM c; let w := ctxW c; let L := ctxL c
  let oneW := offCtrlConsts M q L R
  let scrW := offCtrlConsts M q L R + 1
  let runEstDummies :=
    (List.range R).flatMap fun r =>
      (List.range T).flatMap fun j =>
        dummyTrialRaw q w L oneW scrW
          (offEstDummy M q w L R + (r * T + j) * dummyTrialWidth q w L)
          (ctxStages c)
  let rounds := (List.range R).flatMap fun r => roundSimRaw q R c r
  let finOut :=
    conjRevRawFn
      (prefixMatchConstRaw R
        (fun r => offRoundSim M q w L R T + (r * roundSimWidth q w L + ((L + 1 + w) + q * L + q)))
        false (offOutMatchAcc M q w L R T))
      (rawGate2 .opCNOT (offOutMatchAcc M q w L R T + R) (offNAOut M q L R))
  rawGate1 .opX oneW ++ runEstDummies ++ rounds ++ finOut ++ rawGate1 .opX oneW

noncomputable def verifyGatesComp (q R : ℕ) :
    PolyComp compCtxEnc rawEnc (verifyGatesRaw q R) :=
  let e0 := compCtxEnc
  let e1 := pairEnc e0 natEnc
  let hc0 := PolyComp.idComp e0
  let hc1 := PolyComp.fst e0 natEnc
  let pR1 := PolyComp.snd e0 natEnc
  let hc2 := (PolyComp.fst e1 natEnc).seq hc1
  let pR2 := (PolyComp.fst e1 natEnc).seq pR1
  let pJ2 := PolyComp.snd e1 natEnc
  let hOne0 := cOffCtrlConstsComp q R hc0
  let hEstDummies :=
    PolyComp.flatMapRange (PolyComp.const e0 natEnc R)
      (PolyComp.flatMapRange (cTComp hc1)
        (dummyTrialComp q (cWComp hc2) (cLComp hc2)
          (cOffCtrlConstsComp q R hc2) (cScrWireComp q R hc2)
          (PolyComp.add (cOffEstDummyComp q R hc2)
            (PolyComp.mul (PolyComp.add (PolyComp.mul pR2 (cTComp hc2)) pJ2)
              (cDummyWidthComp q hc2)))
          (cStagesComp hc2)))
  let hRounds := PolyComp.flatMapRange (PolyComp.const e0 natEnc R) (roundSimComp q R)
  let hL1 := cLComp hc1
  let hFlagInp1 := PolyComp.add (cOffRoundSimComp q R hc1)
    (PolyComp.add (PolyComp.mul pR1 (cRoundSimWidthComp q hc1))
      (PolyComp.add
        (PolyComp.add
          (PolyComp.add (PolyComp.add hL1 (PolyComp.const e1 natEnc 1)) (cWComp hc1))
          (PolyComp.mul (PolyComp.const e1 natEnc q) hL1))
        (PolyComp.const e1 natEnc q)))
  let hOutAcc0 := cOffOutMatchAccComp q R hc0
  let hFinOut := PolyComp.conjRevRaw
    (prefixMatchConstComp false (PolyComp.const e0 natEnc R) hFlagInp1 hOutAcc0)
    (PolyComp.gate2 .opCNOT
      (PolyComp.add hOutAcc0 (PolyComp.const e0 natEnc R))
      (cOffNAOutComp q R hc0))
  PolyComp.appendRaw
    (PolyComp.appendRaw
      (PolyComp.appendRaw
        (PolyComp.appendRaw (PolyComp.gate1 .opX hOne0) hEstDummies)
        hRounds)
      hFinOut)
    (PolyComp.gate1 .opX hOne0)

theorem verifyGatesRaw_spec {q R T : ℕ} (D : GateAdaptiveVerifier q) :
    verifyGatesRaw q R (mkCompCtx T D) =
      ((compileGateNonAdaptive R T D).verifyGates).flatMap encodeUnivGate := by
  change verifyGatesRaw q R (mkCompCtx T D) =
    encExpand D (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T))
      (verifyTemplate D.M q D.w D.L R T)
  let scr := vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T)
  let oneW := vWire D.M q D.w D.L R T (selOneWire D.M q D.w D.L R T)
  symm
  unfold verifyTemplate verifyGatesRaw
  dsimp only [mkCompCtx, ctxT, ctxM, ctxW, ctxL, ctxStages]
  rw [encExpand_append, encExpand_append, encExpand_append, encExpand_append, encExpand_pauliX]
  have hone_val : oneW.val = offCtrlConsts D.M q D.L R := by
    simp [oneW, vWire, liftSelWire_val, selOneWire, mkBlockWire_val]
  have hscr_val : scr.val = offCtrlConsts D.M q D.L R + 1 := by
    simp [scr, vWire, liftSelWire_val, selCtrlScratchWire, mkBlockWire_val]
  rw [hone_val]
  congr 1
  congr 1
  · congr 1
    · congr 1
      refine encExpand_finRange_flatMap D scr _ _ fun r => ?_
      refine encExpand_finRange_flatMap D scr _ _ fun j => ?_
      rw [encExpand_dummyTrialCircuit D oneW scr
        (verEstDummyBlockEmb D.M q D.w D.L R T r j) _
        (fin_ne_of_lt (by rw [hone_val, hscr_val]; omega))
        (fun _ => vWire_ne D.M q D.w D.L R T (mkBlockWire_ne_of_ge (by
          unfold offEstDummy offDedup offSelDummy; omega)))
        (offEstDummy D.M q D.w D.L R + (r.val * T + j.val) * dummyTrialWidth q D.w D.L)
        (fun u => by
          simp [verEstDummyBlockEmb, liftSelWire_val, selEstDummyBlockWire, mkBlockWire_val,
            Nat.add_assoc]),
        hone_val, hscr_val]
    · exact encExpand_finRange_flatMap D scr _ _ fun r => encExpand_roundSimCircuit D r
  · unfold finalOutCircuit
    rw [encExpand_conj_rev D scr _ _
      (noCtrl_of_isClassical (isClassicalCircuit_prefixMatchCircuit _ _ _ _))]
    congr 1
    · exact encExpand_prefixMatchCircuit_const D scr _ false _ _
        (fun r => offRoundSim D.M q D.w D.L R T +
          (r * roundSimWidth q D.w D.L + ((D.L + 1 + D.w) + q * D.L + q)))
        (offOutMatchAcc D.M q D.w D.L R T)
        (fun _ => rfl) (fun _ => rfl)
    · rw [encExpand_cnot]; rfl

/-! ## 6. Full Finite-Stack `TM2` Compiler and `P`-Uniform `QPCP` Complexity Classes -/

def compileGateNonAdaptiveCtxRaw (q R : ℕ) (c : CompCtx) : List CircuitSym :=
  let T := ctxT c; let M := ctxM c; let w := ctxW c; let L := ctxL c
  let q' := compiledQueryCount M q R
  let w' := compiledWorkspaceWidth M q w L R T
  encodeNatField M ++ encodeNatField q' ++ encodeNatField w' ++ encodeNatField L ++
    selectGatesRaw q R c ++ [.stageSep] ++ verifyGatesRaw q R c ++ [.stageSep]

def compileGateNonAdaptiveRawFn (q R : ℕ) (inp : ℕ × List CircuitSym) : List CircuitSym :=
  compileGateNonAdaptiveCtxRaw q R (parseCompCtxFn inp)

noncomputable def compileGateNonAdaptiveRaw (q R : ℕ) :
    PolyComp (pairEnc natEnc rawEnc) rawEnc (compileGateNonAdaptiveRawFn q R) :=
  let hc0 := PolyComp.idComp compCtxEnc
  let hHdr := PolyComp.appendRaw
    (PolyComp.appendRaw
      (PolyComp.appendRaw
        ((cMComp hc0).seq encodeNatFieldComp)
        ((cQueryCountComp q R hc0).seq encodeNatFieldComp))
      ((cWorkspaceWidthComp q R hc0).seq encodeNatFieldComp))
    ((cLComp hc0).seq encodeNatFieldComp)
  let hSep := PolyComp.const compCtxEnc rawEnc [.stageSep]
  let hCtxBody : PolyComp compCtxEnc rawEnc (compileGateNonAdaptiveCtxRaw q R) :=
    PolyComp.appendRaw
      (PolyComp.appendRaw
        (PolyComp.appendRaw
          (PolyComp.appendRaw hHdr (selectGatesComp q R))
          hSep)
        (verifyGatesComp q R))
      hSep
  parseCompCtx.seq hCtxBody

theorem compileGateNonAdaptiveRawFn_spec {q : ℕ} (R T : ℕ) (D : GateAdaptiveVerifier q) :
    compileGateNonAdaptiveRawFn q R (T, encodeGateAdaptive D) =
      encodeGateNonAdaptive (compileGateNonAdaptive R T D) := by
  unfold compileGateNonAdaptiveRawFn
  rw [parseCompCtxFn_encodeGateAdaptive]
  unfold compileGateNonAdaptiveCtxRaw encodeGateNonAdaptive
  rw [selectGatesRaw_spec D, verifyGatesRaw_spec D]
  rfl

/-- Lossless flat `CircuitSym` serialization of a timed adaptive input `(T, D)`. -/
def encodeTimedGateAdaptive {q : ℕ} (p : ℕ × GateAdaptiveVerifier q) : List CircuitSym :=
  encodeNatField p.1 ++ encodeGateAdaptive p.2

theorem encodeTimedGateAdaptive_injective {q : ℕ} :
    Function.Injective (@encodeTimedGateAdaptive q) := by
  intro ⟨T₁, D₁⟩ ⟨T₂, D₂⟩ h
  dsimp [encodeTimedGateAdaptive] at h
  obtain ⟨rfl, hD⟩ := encodeNatField_append_inj h
  rw [encodeGateAdaptive_injective hD]

/-- **Polynomial-Time `TM2` Computability of `compileGateNonAdaptive`**:
for every fixed query bound `q` and repetition count `R`, a `Turing.FinTM2` with
`[∀ k, Fintype (tm.Γ k)]` computes `encodeGateNonAdaptive (compileGateNonAdaptive R T D)` from
`encodeTimedGateAdaptive (T, D)` in polynomial time. -/
noncomputable def compileGateNonAdaptive_finStackTM2ComputableInPolyTime {q : ℕ} (R : ℕ) :
    FinStackTM2ComputableInPolyTime (@encodeTimedGateAdaptive q) encodeGateNonAdaptive
      (fun p : ℕ × GateAdaptiveVerifier q => compileGateNonAdaptive R p.1 p.2) :=
  let hSplit : PolyComp rawEnc (pairEnc natEnc rawEnc)
      (fun raw => (parseNatFieldFn raw, dropNatFieldFn raw)) :=
    PolyComp.pair parseNatField dropNatField
  let hCore := hSplit.seq (compileGateNonAdaptiveRaw q R)
  let hList := compFinStackTM2 (compFinStackTM2 circuitSymToRaw hCore) rawToCircuitSym
  finStackReencode hList (@encodeTimedGateAdaptive q)
    (fun _ => rfl)
    (fun ⟨T, D⟩ => by
      dsimp [encodeTimedGateAdaptive]
      rw [parseNatFieldFn_encodeNatField, dropNatFieldFn_encodeNatField,
        compileGateNonAdaptiveRawFn_spec])

/-- Composes any polynomial-time bitstring-to-`GateAdaptiveVerifier q` generator `gen` and
polynomial trial schedule `pT : Polynomial ℕ` with
`compileGateNonAdaptive_finStackTM2ComputableInPolyTime` to obtain a polynomial-time `TM2`
generator for `x ↦ compileGateNonAdaptive R (pT.eval x.length) (gen x)`. -/
noncomputable def composeUniformCompilerTM {q : ℕ} (R : ℕ) (pT : Polynomial ℕ)
    (gen : List Bool → GateAdaptiveVerifier q)
    (hGen : FinStackTM2ComputableInPolyTime (id : List Bool → List Bool) encodeGateAdaptive gen) :
    FinStackTM2ComputableInPolyTime (id : List Bool → List Bool) encodeGateNonAdaptive
      (fun x : List Bool => compileGateNonAdaptive R (pT.eval x.length) (gen x)) :=
  let hGenId : FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List CircuitSym → List CircuitSym) (fun x => encodeGateAdaptive (gen x)) :=
    finStackReencode hGen id (fun _ => rfl) (fun _ => rfl)
  let hGenRaw : PolyComp boolListEnc rawEnc (fun x => encodeGateAdaptive (gen x)) :=
    compFinStackTM2 (compFinStackTM2 treeToBoolList hGenId) circuitSymToRaw
  let hTRaw : PolyComp boolListEnc rawEnc (fun x => encodeNatField (pT.eval x.length)) :=
    (boolListLenPrim.seq (polyEvalComp pT)).seq encodeNatFieldComp
  let hTimedRaw : PolyComp boolListEnc rawEnc
      (fun x => encodeTimedGateAdaptive (pT.eval x.length, gen x)) :=
    PolyComp.appendRaw hTRaw hGenRaw
  let hTimedPair : FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      (@encodeTimedGateAdaptive q) (fun x : List Bool => (pT.eval x.length, gen x)) :=
    finStackReencode
      (compFinStackTM2 (compFinStackTM2 boolListToTree hTimedRaw) rawToCircuitSym)
      id (fun _ => rfl) (fun _ => rfl)
  compFinStackTM2 hTimedPair (compileGateNonAdaptive_finStackTM2ComputableInPolyTime R)

/-- **Instance-Uniform `UnivGate` Adaptive Perfect-Completeness Quantum PCP Class**:
adapts Buhrman, Helsen, and Weggemans (*Quantum* **9**, 1791 (2025), Definitions 4 & 5 and
Remark 1, pp. 12–13) to the exact `c = 1` setting over the fixed gate set
`UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}` with per-instance polynomial-time circuit
generation `x ↦ gen x` (`FinStackTM2ComputableInPolyTime` under `encodeGateAdaptive`, rather than a
single circuit `V_n` generated from `1^n` with a separate `n`-qubit input register), polynomial
upper bounds `pM pw pL pGates : Polynomial ℕ` in `x.length`, `ValidDistinctQueries` (matching
Definition 4's duplicate-free query convention), perfect completeness `c = 1`, and soundness
`s x`. -/
def UniformAdaptiveQPCP1 (q : ℕ) (s : List Bool → ℝ) (P : PromiseProblem (List Bool)) : Prop :=
  ∃ (pM pw pL pGates : Polynomial ℕ) (gen : List Bool → GateAdaptiveVerifier q),
    Function.Injective (@encodeGateAdaptive q) ∧
    Nonempty (FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      encodeGateAdaptive gen) ∧
    (∀ x : List Bool,
      (gen x).M ≤ pM.eval x.length ∧
      (gen x).w ≤ pw.eval x.length ∧
      (gen x).L ≤ pL.eval x.length ∧
      totalStageGates (gen x) ≤ pGates.eval x.length) ∧
    (∀ x : List Bool, ValidDistinctQueries (gen x).toVerifier) ∧
    (∀ x ∈ P.yes, ∃ ξ : Matrix (QubitBasis (gen x).M) (QubitBasis (gen x).M) ℂ,
      IsDensityMatrix ξ ∧ (gen x).toVerifier.acceptProb ξ = 1) ∧
    (∀ x ∈ P.no, ∀ ξ : Matrix (QubitBasis (gen x).M) (QubitBasis (gen x).M) ℂ,
      IsDensityMatrix ξ → (gen x).toVerifier.acceptProb ξ ≤ s x)

/-- **Instance-Uniform `UnivGate` Non-Adaptive Perfect-Completeness Quantum PCP Class**:
adapts Buhrman, Helsen, and Weggemans (*Quantum* **9**, 1791 (2025), Definitions 4a & 5a and
Remark 1, pp. 12–13) to the exact `c = 1` setting over `UnivGate` with per-instance polynomial-time
circuit generation `x ↦ genNA x` (`FinStackTM2ComputableInPolyTime` under `encodeGateNonAdaptive`),
polynomial upper bounds `pM pw' pL' pGates' : Polynomial ℕ` in `x.length`, at most `q_max`
simultaneous duplicate-free queries (`ValidDistinctQueriesNA`), perfect completeness `c = 1` with
exact single-copy witness restoration `outputWitnessState ξ = ξ`, and soundness `s' x`. -/
def UniformNonAdaptiveQPCP1 (q_max : ℕ) (s' : List Bool → ℝ)
    (P : PromiseProblem (List Bool)) : Prop :=
  ∃ (pM pw' pL' pGates' : Polynomial ℕ) (genNA : List Bool → GateNonAdaptiveVerifier),
    Function.Injective encodeGateNonAdaptive ∧
    Nonempty (FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      encodeGateNonAdaptive genNA) ∧
    (∀ x : List Bool,
      (genNA x).q' ≤ q_max ∧
      (genNA x).M ≤ pM.eval x.length ∧
      (genNA x).w' ≤ pw'.eval x.length ∧
      (genNA x).L' ≤ pL'.eval x.length ∧
      (genNA x).selectGates.length + (genNA x).verifyGates.length ≤ pGates'.eval x.length) ∧
    (∀ x : List Bool, ValidDistinctQueriesNA (genNA x).toVerifier) ∧
    (∀ x ∈ P.yes, ∃ ξ : Matrix (QubitBasis (genNA x).M) (QubitBasis (genNA x).M) ℂ,
      IsDensityMatrix ξ ∧
      (genNA x).toVerifier.acceptProbNA ξ = 1 ∧
      (genNA x).toVerifier.outputWitnessState ξ = ξ) ∧
    (∀ x ∈ P.no, ∀ ξ : Matrix (QubitBasis (genNA x).M) (QubitBasis (genNA x).M) ℂ,
      IsDensityMatrix ξ → (genNA x).toVerifier.acceptProbNA ξ ≤ s' x)

end TruthMines.PerfectCompletenessQPCP
end
