module

public import TruthMines.PerfectCompletenessQPCP.VerifySemantics

/-!
# Concrete Zero-Error `UnivGate` Synthesis and Computable Gate-Level Non-Adaptive Compiler

Establishes exact elementary-gate compilation from `TemplateCircuit` to `UnivGate`:
1. Exact `1`-gate inversion (`invertUnivGate`, `invertUnivCircuit`) over
   `UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}`.
2. Exact **zero-error** `1`-controlled gate synthesis (`ctrlUnivGate`, `ctrlUnivCircuit`) over
   `UnivGate` using at most `7` elementary gates per stage gate and one clean `|0⟩` scratch qubit
   (`selCtrlScratchWire`), which is restored to `|0⟩` after every gate:
   - Controlled-`H`: `S† · H · T† · CNOT · T · H · S` (`7` gates, ancilla-free);
   - Controlled-`{S, S†, T, T†, Z}`: `Toffoli(ctrl, a, scr) · D(scr) · Toffoli(ctrl, a, scr)` (`3` gates);
   - Controlled-`X`: `CNOT(ctrl, a)` (`1` gate);
   - Controlled-`CNOT`: `Toffoli(ctrl, c, t)` (`1` gate);
   - Controlled-`Toffoli`: `Toffoli(ctrl, c₁, scr) · Toffoli(scr, c₂, t) · Toffoli(ctrl, c₁, scr)` (`3` gates).
3. Pure computable gate-level non-adaptive compiler
   `compileGateNonAdaptive (R T : ℕ) (D : GateAdaptiveVerifier q) : GateNonAdaptiveVerifier`
   instantiating the verifier-independent templates `(selectTemplate, verifyTemplate)`, together
   with exact matrix-level equivalence of `(compileGateNonAdaptive R T D).toVerifier` and
   `compileNonAdaptive R T D.toVerifier` (`naOutcomeOp`, `acceptProbNA`, `rejectProbNA`,
   `outputWitnessState`, `ValidDistinctQueriesNA`) and explicit polynomial gate-count bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## 1. `evalUnivCircuit` Composition and Exact `1`-Gate Inversion -/

@[simp]
lemma evalUnivCircuit_nil {N : ℕ} :
    evalUnivCircuit ([] : List (UnivGate N)) = 1 := rfl

private lemma evalUnivCircuit_foldl_mul {N : ℕ} (C : List (UnivGate N))
    (acc : Matrix (QubitBasis N) (QubitBasis N) ℂ) :
    C.foldl (fun a g => evalUnivGate g * a) acc = evalUnivCircuit C * acc := by
  induction C generalizing acc with
  | nil => simp [evalUnivCircuit]
  | cons g rest ih =>
      simp only [List.foldl_cons]
      rw [ih (evalUnivGate g * acc)]
      conv_rhs => rw [evalUnivCircuit, List.foldl_cons, ih (evalUnivGate g * 1)]
      rw [Matrix.mul_one, Matrix.mul_assoc]

@[simp]
lemma evalUnivCircuit_cons {N : ℕ} (g : UnivGate N) (rest : List (UnivGate N)) :
    evalUnivCircuit (g :: rest) = evalUnivCircuit rest * evalUnivGate g := by
  conv_lhs => unfold evalUnivCircuit; simp only [List.foldl_cons]
  rw [evalUnivCircuit_foldl_mul, Matrix.mul_one]

lemma evalUnivCircuit_append {N : ℕ} (C₁ C₂ : List (UnivGate N)) :
    evalUnivCircuit (C₁ ++ C₂) = evalUnivCircuit C₂ * evalUnivCircuit C₁ := by
  induction C₁ with
  | nil => simp
  | cons g rest ih =>
      rw [List.cons_append, evalUnivCircuit_cons, ih, evalUnivCircuit_cons, Matrix.mul_assoc]

/-- Exact `1`-gate syntactic inverse over `UnivGate`. -/
def invertUnivGate {N : ℕ} (g : UnivGate N) : UnivGate N :=
  match g with
  | .hadamard a => .hadamard a
  | .phaseS a => .phaseSdg a
  | .phaseSdg a => .phaseS a
  | .phaseT a => .phaseTdg a
  | .phaseTdg a => .phaseT a
  | .pauliX a => .pauliX a
  | .pauliZ a => .pauliZ a
  | .cnot c t h => .cnot c t h
  | .toffoli c₁ c₂ t h₁₂ h₁t h₂t => .toffoli c₁ c₂ t h₁₂ h₁t h₂t

/-- Exact gate-by-gate syntactic inverse of an elementary `UnivGate` circuit. -/
def invertUnivCircuit {N : ℕ} (C : List (UnivGate N)) : List (UnivGate N) :=
  C.reverse.map invertUnivGate

@[simp]
lemma length_invertUnivCircuit {N : ℕ} (C : List (UnivGate N)) :
    (invertUnivCircuit C).length = C.length := by
  simp [invertUnivCircuit]

private lemma updateWire_invol_not {N : ℕ} (y : QubitBasis N) (a : Fin N) :
    updateWire (updateWire y a (!y a)) a (!(updateWire y a (!y a) a)) = y := by
  funext i
  by_cases hi : i = a
  · subst hi; simp [updateWire]
  · simp [updateWire, hi]

private lemma updateWire_invol_xor {N : ℕ} (y : QubitBasis N) (a : Fin N) (b : Bool) :
    updateWire (updateWire y a (xor b (y a))) a (xor b (updateWire y a (xor b (y a)) a)) = y := by
  funext i
  by_cases hi : i = a
  · subst hi; cases b <;> cases y i <;> simp [updateWire]
  · simp [updateWire, hi]

theorem evalUnivGate_invertUnivGate {N : ℕ} (g : UnivGate N) :
    evalUnivGate (invertUnivGate g) = (evalUnivGate g)ᴴ := by
  ext x y
  cases g with
  | hadamard a =>
      simp only [invertUnivGate, evalUnivGate, Matrix.of_apply, Matrix.conjTranspose_apply]
      by_cases h : ∀ i : Fin N, i ≠ a → x i = y i
      · have hsym : ∀ i : Fin N, i ≠ a → y i = x i := fun i hi => (h i hi).symm
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h),
            ite_eq_left_iff.mpr fun hn => False.elim (hn hsym)]
        cases x a <;> cases y a <;> simp
      · have hnsym : ¬ ∀ i : Fin N, i ≠ a → y i = x i :=
          fun hsym => h fun i hi => (hsym i hi).symm
        simp [h, hnsym]
  | phaseS a =>
      simp only [invertUnivGate, evalUnivGate, Matrix.of_apply, Matrix.conjTranspose_apply]
      by_cases h : x = y
      · subst h; cases x a <;> simp
      · have h' : y ≠ x := Ne.symm h; simp [h, h']
  | phaseSdg a =>
      simp only [invertUnivGate, evalUnivGate, Matrix.of_apply, Matrix.conjTranspose_apply]
      by_cases h : x = y
      · subst h; cases x a <;> simp
      · have h' : y ≠ x := Ne.symm h; simp [h, h']
  | phaseT a =>
      simp only [invertUnivGate, evalUnivGate, Matrix.of_apply, Matrix.conjTranspose_apply]
      by_cases h : x = y
      · subst h
        cases x a
        · simp
        · simp [sub_eq_add_neg]
      · have h' : y ≠ x := Ne.symm h; simp [h, h']
  | phaseTdg a =>
      simp only [invertUnivGate, evalUnivGate, Matrix.of_apply, Matrix.conjTranspose_apply]
      by_cases h : x = y
      · subst h
        cases x a
        · simp
        · simp [sub_eq_add_neg]
      · have h' : y ≠ x := Ne.symm h; simp [h, h']
  | pauliX a =>
      simp only [invertUnivGate, evalUnivGate, Matrix.of_apply, Matrix.conjTranspose_apply]
      have hiff : (x = updateWire y a (!y a)) ↔ (y = updateWire x a (!x a)) := by
        constructor
        · rintro rfl; exact (updateWire_invol_not y a).symm
        · rintro rfl; exact (updateWire_invol_not x a).symm
      by_cases h : x = updateWire y a (!y a)
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp h))]; simp
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn),
            ite_eq_right_iff.mpr fun hn => False.elim (h (hiff.mpr hn))]; simp
  | pauliZ a =>
      simp only [invertUnivGate, evalUnivGate, Matrix.of_apply, Matrix.conjTranspose_apply]
      by_cases h : x = y
      · subst h; cases x a <;> simp
      · have h' : y ≠ x := Ne.symm h; simp [h, h']
  | cnot c t hct =>
      simp only [invertUnivGate, evalUnivGate, Matrix.of_apply, Matrix.conjTranspose_apply]
      have hiff : (x = updateWire y t (xor (y c) (y t))) ↔
          (y = updateWire x t (xor (x c) (x t))) := by
        constructor
        · rintro rfl
          have hc : updateWire y t (xor (y c) (y t)) c = y c := by simp [updateWire, hct]
          rw [hc]; exact (updateWire_invol_xor y t (y c)).symm
        · rintro rfl
          have hc : updateWire x t (xor (x c) (x t)) c = x c := by simp [updateWire, hct]
          rw [hc]; exact (updateWire_invol_xor x t (x c)).symm
      by_cases h : x = updateWire y t (xor (y c) (y t))
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp h))]; simp
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn),
            ite_eq_right_iff.mpr fun hn => False.elim (h (hiff.mpr hn))]; simp
  | toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
      simp only [invertUnivGate, evalUnivGate, Matrix.of_apply, Matrix.conjTranspose_apply]
      have hiff : (x = updateWire y t (xor (y c₁ && y c₂) (y t))) ↔
          (y = updateWire x t (xor (x c₁ && x c₂) (x t))) := by
        constructor
        · rintro rfl
          have hc₁ : updateWire y t (xor (y c₁ && y c₂) (y t)) c₁ = y c₁ := by simp [updateWire, h₁t]
          have hc₂ : updateWire y t (xor (y c₁ && y c₂) (y t)) c₂ = y c₂ := by simp [updateWire, h₂t]
          rw [hc₁, hc₂]; exact (updateWire_invol_xor y t (y c₁ && y c₂)).symm
        · rintro rfl
          have hc₁ : updateWire x t (xor (x c₁ && x c₂) (x t)) c₁ = x c₁ := by simp [updateWire, h₁t]
          have hc₂ : updateWire x t (xor (x c₁ && x c₂) (x t)) c₂ = x c₂ := by simp [updateWire, h₂t]
          rw [hc₁, hc₂]; exact (updateWire_invol_xor x t (x c₁ && x c₂)).symm
      by_cases h : x = updateWire y t (xor (y c₁ && y c₂) (y t))
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h),
            ite_eq_left_iff.mpr fun hn => False.elim (hn (hiff.mp h))]; simp
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn),
            ite_eq_right_iff.mpr fun hn => False.elim (h (hiff.mpr hn))]; simp

theorem evalUnivCircuit_invertUnivCircuit {N : ℕ} (C : List (UnivGate N)) :
    evalUnivCircuit (invertUnivCircuit C) = (evalUnivCircuit C)ᴴ := by
  induction C with
  | nil => simp [invertUnivCircuit]
  | cons g rest ih =>
      unfold invertUnivCircuit
      rw [List.reverse_cons, List.map_append, List.map_singleton, evalUnivCircuit_append,
        evalUnivCircuit_cons, evalUnivCircuit_nil, Matrix.one_mul, evalUnivGate_invertUnivGate]
      change (evalUnivGate g)ᴴ * evalUnivCircuit (invertUnivCircuit rest) = _
      rw [ih, evalUnivCircuit_cons, Matrix.conjTranspose_mul]

/-! ## 2. Exact Zero-Error `1`-Controlled `UnivGate` Synthesis with One Clean `|0⟩` Ancilla -/

/-- Exact zero-error `1`-controlled synthesis of a single `UnivGate K` embedded along `wires` on
`N` qubits, controlled on `ctrl : Fin N` and using one clean `|0⟩`-initialized ancilla `scr : Fin N`
(which is restored to `|0⟩` at the end of the expansion). -/
def ctrlUnivGate {K N : ℕ} (ctrl scr : Fin N) (hcs : ctrl ≠ scr)
    (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (g : UnivGate K) : List (UnivGate N) :=
  match g with
  | .hadamard a =>
      [.phaseSdg (wires a), .hadamard (wires a), .phaseTdg (wires a),
       .cnot ctrl (wires a) (hctrl a).symm,
       .phaseT (wires a), .hadamard (wires a), .phaseS (wires a)]
  | .phaseS a =>
      [.toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a),
       .phaseS scr,
       .toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a)]
  | .phaseSdg a =>
      [.toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a),
       .phaseSdg scr,
       .toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a)]
  | .phaseT a =>
      [.toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a),
       .phaseT scr,
       .toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a)]
  | .phaseTdg a =>
      [.toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a),
       .phaseTdg scr,
       .toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a)]
  | .pauliX a =>
      [.cnot ctrl (wires a) (hctrl a).symm]
  | .pauliZ a =>
      [.toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a),
       .pauliZ scr,
       .toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a)]
  | .cnot c t hct =>
      [.toffoli ctrl (wires c) (wires t) (hctrl c).symm (hctrl t).symm
        (fun h => hct (wires.injective h))]
  | .toffoli c₁ c₂ t _ _ h₂t =>
      [.toffoli ctrl (wires c₁) scr (hctrl c₁).symm hcs (hscr c₁),
       .toffoli scr (wires c₂) (wires t) (hscr c₂).symm (hscr t).symm
        (fun h => h₂t (wires.injective h)),
       .toffoli ctrl (wires c₁) scr (hctrl c₁).symm hcs (hscr c₁)]

/-- Gate-by-gate zero-error `1`-controlled expansion of an entire `List (UnivGate K)`. -/
def ctrlUnivCircuit {K N : ℕ} (ctrl scr : Fin N) (hcs : ctrl ≠ scr)
    (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (C : List (UnivGate K)) : List (UnivGate N) :=
  C.flatMap (ctrlUnivGate ctrl scr hcs wires hctrl hscr)

lemma length_ctrlUnivGate_le {K N : ℕ} (ctrl scr : Fin N) (hcs : ctrl ≠ scr)
    (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (g : UnivGate K) :
    (ctrlUnivGate ctrl scr hcs wires hctrl hscr g).length ≤ 7 := by
  cases g <;> simp [ctrlUnivGate]

lemma length_ctrlUnivCircuit_le {K N : ℕ} (ctrl scr : Fin N) (hcs : ctrl ≠ scr)
    (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (C : List (UnivGate K)) :
    (ctrlUnivCircuit ctrl scr hcs wires hctrl hscr C).length ≤ 7 * C.length := by
  induction C with
  | nil => simp [ctrlUnivCircuit]
  | cons g rest ih =>
      simp only [ctrlUnivCircuit, List.flatMap_cons, List.length_append, List.length_cons]
      have hg := length_ctrlUnivGate_le ctrl scr hcs wires hctrl hscr g
      change _ + (ctrlUnivCircuit ctrl scr hcs wires hctrl hscr rest).length ≤ _
      omega

/-- Exact `1`-controlled subsystem lifting of a `K`-qubit matrix `A` onto `N` qubits along `wires`
controlled on `ctrl : Fin N`. -/
noncomputable def liftCtrlOp {K N : ℕ} (ctrl : Fin N) (wires : Fin K ↪ Fin N)
    (A : Matrix (QubitBasis K) (QubitBasis K) ℂ) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  Matrix.of fun x y =>
    if x ctrl = y ctrl then
      if y ctrl then
        if ∀ j : Fin N, (∀ i : Fin K, wires i ≠ j) → x j = y j then
          A (fun i => x (wires i)) (fun i => y (wires i))
        else 0
      else
        if x = y then 1 else 0
    else 0

lemma liftCtrlOp_apply_merge {K N : ℕ} (ctrl : Fin N) (wires : Fin K ↪ Fin N)
    (hctrl : ∀ i : Fin K, wires i ≠ ctrl)
    (A : Matrix (QubitBasis K) (QubitBasis K) ℂ)
    (u₁ u₂ : QubitBasis K) (v₁ v₂ : ComplWires wires → Bool) :
    liftCtrlOp ctrl wires A (mergeWires wires u₁ v₁) (mergeWires wires u₂ v₂) =
      if v₁ = v₂ then
        if v₂ ⟨ctrl, hctrl⟩ then A u₁ u₂ else (1 : Matrix _ _ ℂ) u₁ u₂
      else 0 := by
  unfold liftCtrlOp
  rw [Matrix.of_apply]
  let cC : ComplWires wires := ⟨ctrl, hctrl⟩
  have hc1 : mergeWires wires u₁ v₁ ctrl = v₁ cC := mergeWires_compl wires u₁ v₁ cC
  have hc2 : mergeWires wires u₂ v₂ ctrl = v₂ cC := mergeWires_compl wires u₂ v₂ cC
  have hu1 : (fun i => mergeWires wires u₁ v₁ (wires i)) = u₁ := funext (mergeWires_wires wires u₁ v₁)
  have hu2 : (fun i => mergeWires wires u₂ v₂ (wires i)) = u₂ := funext (mergeWires_wires wires u₂ v₂)
  have hcompl_iff :
      (∀ j : Fin N, (∀ i : Fin K, wires i ≠ j) →
        mergeWires wires u₁ v₁ j = mergeWires wires u₂ v₂ j) ↔ v₁ = v₂ := by
    constructor
    · intro h; funext j; simpa only [mergeWires_compl] using h j.1 j.2
    · rintro rfl j hj
      exact (mergeWires_compl wires u₁ v₁ ⟨j, hj⟩).trans
        (mergeWires_compl wires u₂ v₁ ⟨j, hj⟩).symm
  rw [hc1, hc2, hu1, hu2]
  by_cases hv : v₁ = v₂
  · subst hv
    simp only [↓reduceIte, mergeWires_inj, and_true]
    by_cases hvc : v₁ cC
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hvc),
          ite_eq_left_iff.mpr fun hn => False.elim (hn hvc),
          ite_eq_left_iff.mpr fun hn => False.elim (hn (hcompl_iff.mpr rfl))]
    · simp [cC, hvc, Matrix.one_apply]
  · simp only [hv, ↓reduceIte]
    by_cases hvcEq : v₁ cC = v₂ cC
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hvcEq)]
      by_cases hvc2 : v₂ cC
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hvc2),
            ite_eq_right_iff.mpr fun hn => False.elim (hv (hcompl_iff.mp hn))]
      · simp [hvc2, mergeWires_inj, hv]
    · simp [hvcEq]

lemma liftCtrlOp_one {K N : ℕ} (ctrl : Fin N) (wires : Fin K ↪ Fin N)
    (hctrl : ∀ i : Fin K, wires i ≠ ctrl) :
    liftCtrlOp ctrl wires (1 : Matrix (QubitBasis K) (QubitBasis K) ℂ) = 1 := by
  ext x y
  obtain ⟨⟨u₁, v₁⟩, rfl⟩ := (splitWiresEquiv wires).surjective x
  obtain ⟨⟨u₂, v₂⟩, rfl⟩ := (splitWiresEquiv wires).surjective y
  change liftCtrlOp ctrl wires 1 (mergeWires wires u₁ v₁) (mergeWires wires u₂ v₂) =
    (1 : Matrix (QubitBasis N) (QubitBasis N) ℂ) (mergeWires wires u₁ v₁) (mergeWires wires u₂ v₂)
  rw [liftCtrlOp_apply_merge ctrl wires hctrl, Matrix.one_apply]
  simp only [mergeWires_inj, Matrix.one_apply]
  by_cases hv : v₁ = v₂ <;> by_cases hu : u₁ = u₂ <;> simp [hv, hu]

lemma liftCtrlOp_mul {K N : ℕ} (ctrl : Fin N) (wires : Fin K ↪ Fin N)
    (hctrl : ∀ i : Fin K, wires i ≠ ctrl)
    (A B : Matrix (QubitBasis K) (QubitBasis K) ℂ) :
    liftCtrlOp ctrl wires (A * B) = liftCtrlOp ctrl wires A * liftCtrlOp ctrl wires B := by
  ext x y
  obtain ⟨⟨u₁, v₁⟩, rfl⟩ := (splitWiresEquiv wires).surjective x
  obtain ⟨⟨u₂, v₂⟩, rfl⟩ := (splitWiresEquiv wires).surjective y
  change liftCtrlOp ctrl wires (A * B) (mergeWires wires u₁ v₁) (mergeWires wires u₂ v₂) =
    (liftCtrlOp ctrl wires A * liftCtrlOp ctrl wires B)
      (mergeWires wires u₁ v₁) (mergeWires wires u₂ v₂)
  rw [liftCtrlOp_apply_merge ctrl wires hctrl]
  conv_rhs =>
    rw [Matrix.mul_apply, ← Equiv.sum_comp (splitWiresEquiv wires), Fintype.sum_prod_type]
  dsimp only [splitWiresEquiv, Equiv.coe_fn_mk]
  have hinner : ∀ u_m : QubitBasis K,
      (∑ v_m : ComplWires wires → Bool,
        liftCtrlOp ctrl wires A (mergeWires wires u₁ v₁) (mergeWires wires u_m v_m) *
          liftCtrlOp ctrl wires B (mergeWires wires u_m v_m) (mergeWires wires u₂ v₂)) =
      if v₁ = v₂ then
        (if v₂ ⟨ctrl, hctrl⟩ then A u₁ u_m else (1 : Matrix _ _ ℂ) u₁ u_m) *
        (if v₂ ⟨ctrl, hctrl⟩ then B u_m u₂ else (1 : Matrix _ _ ℂ) u_m u₂)
      else 0 := by
    intro u_m
    rw [Finset.sum_eq_single v₁
      (fun v_m _ hne => by
        rw [liftCtrlOp_apply_merge ctrl wires hctrl]
        simp [hne.symm])
      (by simp)]
    rw [liftCtrlOp_apply_merge ctrl wires hctrl, liftCtrlOp_apply_merge ctrl wires hctrl]
    by_cases hv : v₁ = v₂
    · subst hv; simp
    · simp [hv]
  simp_rw [hinner]
  by_cases hv : v₁ = v₂
  · subst hv
    simp only [↓reduceIte]
    by_cases hc : v₁ ⟨ctrl, hctrl⟩
    · simp [hc, Matrix.mul_apply]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have h1 : (1 : Matrix (QubitBasis K) (QubitBasis K) ℂ) * 1 = 1 := Matrix.one_mul 1
      simpa [Matrix.mul_apply] using (congr_fun (congr_fun h1 u₁) u₂).symm
  · simp [hv]

lemma liftCtrlOp_eq_zero_of_scr_ne {K N : ℕ} (ctrl scr : Fin N) (wires : Fin K ↪ Fin N)
    (hscr : ∀ i : Fin K, wires i ≠ scr)
    (A : Matrix (QubitBasis K) (QubitBasis K) ℂ)
    {x y : QubitBasis N} (hne : x scr ≠ y scr) :
    liftCtrlOp ctrl wires A x y = 0 := by
  unfold liftCtrlOp
  rw [Matrix.of_apply]
  by_cases hc : x ctrl = y ctrl
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc)]
    by_cases hyc : y ctrl
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hyc)]
      exact ite_eq_right_iff.mpr fun hcompl => False.elim (hne (hcompl scr hscr))
    · simp only [hyc, Bool.false_eq_true, ↓reduceIte]
      exact ite_eq_right_iff.mpr fun hxy => False.elim (hne (congrFun hxy scr))
  · simp [hc]

/-! ### Helper Lemmas for Individual Controlled `UnivGate` Expansions -/

private lemma mul_diag_left {N : ℕ} (ph : QubitBasis N → ℂ)
    (A : Matrix (QubitBasis N) (QubitBasis N) ℂ) (x y : QubitBasis N) :
    ((Matrix.of fun u v : QubitBasis N => if u = v then ph v else 0) * A) x y =
      ph x * A x y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x
    (fun z _ hne => by simp [hne.symm])
    (by simp)]
  simp

private lemma mul_diag_right {N : ℕ} (A : Matrix (QubitBasis N) (QubitBasis N) ℂ)
    (ph : QubitBasis N → ℂ) (x y : QubitBasis N) :
    (A * (Matrix.of fun u v : QubitBasis N => if u = v then ph v else 0)) x y =
      A x y * ph y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y
    (fun z _ hne => by simp [hne])
    (by simp)]
  simp

private lemma mul_toffoli_right {N : ℕ} (A : Matrix (QubitBasis N) (QubitBasis N) ℂ)
    (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (x y : QubitBasis N) :
    (A * evalUnivGate (.toffoli c₁ c₂ t h₁₂ h₁t h₂t)) x y =
      A x (updateWire y t (xor (y c₁ && y c₂) (y t))) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (updateWire y t (xor (y c₁ && y c₂) (y t)))
    (fun z _ hne => by simp [evalUnivGate, hne])
    (by simp)]
  simp [evalUnivGate]

private lemma mul_toffoli_left {N : ℕ} (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t)
    (h₂t : c₂ ≠ t) (A : Matrix (QubitBasis N) (QubitBasis N) ℂ)
    (x y : QubitBasis N) :
    (evalUnivGate (.toffoli c₁ c₂ t h₁₂ h₁t h₂t) * A) x y =
      A (updateWire x t (xor (x c₁ && x c₂) (x t))) y := by
  have hiff : ∀ z : QubitBasis N,
      (x = updateWire z t (xor (z c₁ && z c₂) (z t))) ↔
      (z = updateWire x t (xor (x c₁ && x c₂) (x t))) := by
    intro z; constructor
    · rintro rfl
      have hc₁ : updateWire z t (xor (z c₁ && z c₂) (z t)) c₁ = z c₁ := by simp [updateWire, h₁t]
      have hc₂ : updateWire z t (xor (z c₁ && z c₂) (z t)) c₂ = z c₂ := by simp [updateWire, h₂t]
      rw [hc₁, hc₂]; exact (updateWire_invol_xor z t (z c₁ && z c₂)).symm
    · rintro rfl
      have hc₁ : updateWire x t (xor (x c₁ && x c₂) (x t)) c₁ = x c₁ := by simp [updateWire, h₁t]
      have hc₂ : updateWire x t (xor (x c₁ && x c₂) (x t)) c₂ = x c₂ := by simp [updateWire, h₂t]
      rw [hc₁, hc₂]; exact (updateWire_invol_xor x t (x c₁ && x c₂)).symm
  rw [Matrix.mul_apply, Finset.sum_eq_single (updateWire x t (xor (x c₁ && x c₂) (x t)))
    (fun z _ hne => by
      simp only [evalUnivGate, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr fun hx => False.elim (hne ((hiff z).mp hx)), zero_mul])
    (by simp)]
  simp only [evalUnivGate, Matrix.of_apply]
  rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ((hiff _).mpr rfl)), one_mul]

/-- Exact Toffoli-diagonal-Toffoli sandwich identity on a clean `y scr = false` scratch qubit:
`Toffoli(ctrl, b, scr) · diag(1, ω)_{scr} · Toffoli(ctrl, b, scr)` implements controlled-`diag(1, ω)`
on `(ctrl, b)` and restores `scr` to `false`. -/
private lemma evalUnivCircuit_toffoli_diag_sandwich {K N : ℕ}
    (ctrl scr : Fin N) (hcs : ctrl ≠ scr)
    (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (a : Fin K) (dGate : UnivGate N) (ω : ℂ)
    (hdGate : ∀ u v : QubitBasis N,
      evalUnivGate dGate u v = if u = v then (if v scr then ω else 1) else 0)
    (dLocal : UnivGate K)
    (hdLocal : ∀ u v : QubitBasis K,
      evalUnivGate dLocal u v = if u = v then (if v a then ω else 1) else 0)
    (x y : QubitBasis N) (hy_scr : y scr = false) :
    evalUnivCircuit
      ([.toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a),
        dGate,
        .toffoli ctrl (wires a) scr (hctrl a).symm hcs (hscr a)] : List (UnivGate N)) x y =
      liftCtrlOp ctrl wires (evalUnivGate dLocal) x y := by
  have hd_mat : evalUnivGate dGate =
      Matrix.of (fun u v : QubitBasis N => if u = v then (if v scr then ω else 1) else 0) := by
    ext u v; exact hdGate u v
  simp only [evalUnivCircuit_cons, evalUnivCircuit_nil, Matrix.one_mul]
  rw [Matrix.mul_assoc, mul_toffoli_left, hd_mat, mul_toffoli_right]
  rw [Matrix.of_apply]
  set x' := updateWire x scr (xor (x ctrl && x (wires a)) (x scr))
  set y' := updateWire y scr (xor (y ctrl && y (wires a)) (y scr))
  have hxy'_iff : x' = y' ↔ x = y := by
    constructor
    · intro h
      have hctrl_eq : x ctrl = y ctrl := by
        have := congrFun h ctrl; simpa [x', y', updateWire, hcs] using this
      have ha_eq : x (wires a) = y (wires a) := by
        have := congrFun h (wires a); simpa [x', y', updateWire, hscr a] using this
      funext j
      by_cases hj : j = scr
      · subst j
        have hscr_eq := congrFun h scr
        dsimp [x', y', updateWire] at hscr_eq
        simp only [↓reduceIte, hctrl_eq, ha_eq] at hscr_eq
        revert hscr_eq; cases (y ctrl && y (wires a)) <;> cases (x scr) <;> cases (y scr) <;> simp
      · have := congrFun h j; simpa [x', y', updateWire, hj] using this
    · rintro rfl; rfl
  -- Compare with `liftCtrlOp ctrl wires (evalUnivGate dLocal) x y`!
  unfold liftCtrlOp
  rw [Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy
    have hx'y' : x' = y' := rfl
    rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hx'y')]
    simp only [↓reduceIte]
    have hy'_scr : y' scr = (x ctrl && x (wires a)) := by
      simp [y', updateWire, hy_scr]
    rw [hy'_scr]
    by_cases hc : x ctrl
    · simp only [hc, ↓reduceIte, Bool.true_and]
      rw [hdLocal]
      simp
    · simp [hc]
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (hxy (hxy'_iff.mp hn))]
    by_cases hc : x ctrl = y ctrl
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc)]
      by_cases hyc : y ctrl
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hyc)]
        by_cases hcompl : ∀ j : Fin N, (∀ i : Fin K, wires i ≠ j) → x j = y j
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl), hdLocal]
          have hne_u : (fun i => x (wires i)) ≠ (fun i => y (wires i)) := by
            intro hu
            apply hxy
            funext j
            by_cases hex : ∃ i : Fin K, wires i = j
            · rcases hex with ⟨i, rfl⟩; exact congrFun hu i
            · exact hcompl j fun i hi => hex ⟨i, hi⟩
          simp [hne_u]
        · simp [hcompl]
      · simp [hyc, hxy]
    · simp [hc]

/-- Exact ancilla-free `7`-gate synthesis of Controlled-`H`:
`S(b) · H(b) · T(b) · CNOT(ctrl, b) · T†(b) · H(b) · S†(b)` implements `1`-controlled `H` on
`b = wires a` controlled on `ctrl`. -/
private lemma evalUnivCircuit_ctrlHadamard {K N : ℕ}
    (ctrl : Fin N) (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl)
    (a : Fin K) (x y : QubitBasis N) :
    evalUnivCircuit
      ([.phaseSdg (wires a), .hadamard (wires a), .phaseTdg (wires a),
        .cnot ctrl (wires a) (hctrl a).symm,
        .phaseT (wires a), .hadamard (wires a), .phaseS (wires a)] : List (UnivGate N)) x y =
      liftCtrlOp ctrl wires (evalUnivGate (.hadamard a)) x y := by
  let b := wires a
  have hne : ctrl ≠ b := (hctrl a).symm
  let r : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hr2 : r * r = (1 / 2 : ℂ) := by
    have hreal : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = (1 / 2 : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    dsimp [r]
    have hcast : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        (((1 / 2 : ℝ) : ℂ)) := by exact_mod_cast hreal
    rw [hcast]; norm_num
  let phS (bit : Bool) : ℂ := if bit then Complex.I else 1
  let phSdg (bit : Bool) : ℂ := if bit then -Complex.I else 1
  let phT (bit : Bool) : ℂ := if bit then r * (1 + Complex.I) else 1
  let phTdg (bit : Bool) : ℂ := if bit then r * (1 - Complex.I) else 1
  have hS : evalUnivGate (.phaseS b) =
      Matrix.of (fun u v : QubitBasis N => if u = v then phS (v b) else 0) := rfl
  have hSdg : evalUnivGate (.phaseSdg b) =
      Matrix.of (fun u v : QubitBasis N => if u = v then phSdg (v b) else 0) := rfl
  have hT : evalUnivGate (.phaseT b) =
      Matrix.of (fun u v : QubitBasis N => if u = v then phT (v b) else 0) := rfl
  have hTdg : evalUnivGate (.phaseTdg b) =
      Matrix.of (fun u v : QubitBasis N => if u = v then phTdg (v b) else 0) := rfl
  simp only [evalUnivCircuit_cons, evalUnivCircuit_nil, Matrix.one_mul]
  have hassoc_cH :
      evalUnivGate (.phaseS b) * evalUnivGate (.hadamard b) * evalUnivGate (.phaseT b) *
        evalUnivGate (.cnot ctrl b hne) * evalUnivGate (.phaseTdg b) *
        evalUnivGate (.hadamard b) * evalUnivGate (.phaseSdg b) =
      evalUnivGate (.phaseS b) *
        ((evalUnivGate (.hadamard b) *
          (evalUnivGate (.phaseT b) * evalUnivGate (.cnot ctrl b hne) * evalUnivGate (.phaseTdg b)) *
          evalUnivGate (.hadamard b)) * evalUnivGate (.phaseSdg b)) := by
    simp [Matrix.mul_assoc]
  change (evalUnivGate (.phaseS b) * evalUnivGate (.hadamard b) * evalUnivGate (.phaseT b) *
      evalUnivGate (.cnot ctrl b hne) * evalUnivGate (.phaseTdg b) *
      evalUnivGate (.hadamard b) * evalUnivGate (.phaseSdg b)) x y = _
  rw [hassoc_cH]
  rw [hS, mul_diag_left, hSdg, mul_diag_right]
  -- Evaluate the inner matrix `(H_b * (D_T * CN * D_Tdg) * H_b) x y`.
  let Mid := evalUnivGate (.phaseT b) * evalUnivGate (.cnot ctrl b hne) * evalUnivGate (.phaseTdg b)
  have hMid : ∀ u v : QubitBasis N,
      Mid u v =
        if u = updateWire v b (xor (v ctrl) (v b)) then phT (u b) * phTdg (v b) else 0 := by
    intro u v
    dsimp [Mid]
    rw [hT, Matrix.mul_assoc, mul_diag_left, hTdg, mul_diag_right]
    simp only [evalUnivGate, Matrix.of_apply]
    by_cases huv : u = updateWire v b (xor (v ctrl) (v b))
    · simp [huv]
    · simp [huv]
  have hMidH : ∀ u : QubitBasis N,
      (Mid * evalUnivGate (.hadamard b)) u y =
        if ∀ j : Fin N, j ≠ b → u j = y j then
          let vb := xor (y ctrl) (u b)
          phT (u b) * phTdg vb * (r * (if vb && y b then -1 else 1))
        else 0 := by
    intro u
    rw [Matrix.mul_apply]
    let v₀ := updateWire u b (xor (u ctrl) (u b))
    have hiff_v : ∀ v : QubitBasis N,
        u = updateWire v b (xor (v ctrl) (v b)) ↔ v = v₀ := by
      intro v; constructor
      · rintro rfl
        have hc : updateWire v b (xor (v ctrl) (v b)) ctrl = v ctrl := by simp [updateWire, hne]
        dsimp [v₀]; rw [hc]; exact (updateWire_invol_xor v b (v ctrl)).symm
      · rintro rfl
        have hc : v₀ ctrl = u ctrl := by dsimp [v₀]; simp [updateWire, hne]
        rw [hc]; exact (updateWire_invol_xor u b (u ctrl)).symm
    rw [Finset.sum_eq_single v₀
      (fun v _ hvne => by
        rw [hMid u v, ite_eq_right_iff.mpr fun hu => False.elim (hvne ((hiff_v v).mp hu)), zero_mul])
      (by simp)]
    rw [hMid u v₀, ite_eq_left_iff.mpr fun hn => False.elim (hn ((hiff_v v₀).mpr rfl))]
    simp only [evalUnivGate, Matrix.of_apply]
    have hv₀_other : (∀ j : Fin N, j ≠ b → v₀ j = y j) ↔ (∀ j : Fin N, j ≠ b → u j = y j) := by
      constructor <;> intro h j hj
      · have := h j hj; simpa [v₀, updateWire, hj] using this
      · simp [v₀, updateWire, hj, h j hj]
    by_cases hother : ∀ j : Fin N, j ≠ b → u j = y j
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hv₀_other.mpr hother)),
          ite_eq_left_iff.mpr fun hn => False.elim (hn hother)]
      have huc : u ctrl = y ctrl := hother ctrl hne
      have hv₀b : v₀ b = xor (y ctrl) (u b) := by simp [v₀, updateWire, huc]
      rw [hv₀b]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hother (hv₀_other.mp hn)),
          ite_eq_right_iff.mpr fun hn => False.elim (hother hn), mul_zero]
  rw [Matrix.mul_assoc (evalUnivGate (.hadamard b)) Mid (evalUnivGate (.hadamard b)),
    Matrix.mul_apply]
  by_cases hxy_other : ∀ j : Fin N, j ≠ b → x j = y j
  · -- Only `u₀ := updateWire x b false` and `u₁ := updateWire x b true` contribute!
    let u_of (ub : Bool) : QubitBasis N := updateWire x b ub
    have hu_inj : Function.Injective u_of := by
      intro b₁ b₂ heq
      have := congrFun heq b
      simpa [u_of, updateWire] using this
    have hrestrict :
        (∑ u : QubitBasis N,
          evalUnivGate (.hadamard b) x u * (Mid * evalUnivGate (.hadamard b)) u y) =
        ∑ u ∈ (Finset.univ : Finset Bool).map ⟨u_of, hu_inj⟩,
          evalUnivGate (.hadamard b) x u * (Mid * evalUnivGate (.hadamard b)) u y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot => ?_
      have hnot_x : ¬ ∀ j : Fin N, j ≠ b → x j = u j := by
        intro hxu
        apply hnot
        rw [Finset.mem_map]
        refine ⟨u b, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j = b
        · subst hj; simp [u_of, updateWire]
        · simp [u_of, updateWire, hj, hxu j hj]
      simp only [evalUnivGate, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr fun hn => False.elim (hnot_x hn), zero_mul]
    rw [hrestrict, Finset.sum_map]
    have hterm_b : ∀ ub : Bool,
        evalUnivGate (.hadamard b) x (u_of ub) *
          (Mid * evalUnivGate (.hadamard b)) (u_of ub) y =
        (r * (if x b && ub then -1 else 1)) *
          (phT ub * phTdg (xor (y ctrl) ub) *
            (r * (if (xor (y ctrl) ub) && y b then -1 else 1))) := by
      intro ub
      rw [hMidH (u_of ub)]
      have h1 : ∀ j : Fin N, j ≠ b → x j = u_of ub j := by
        intro j hj; simp [u_of, updateWire, hj]
      have h2 : ∀ j : Fin N, j ≠ b → u_of ub j = y j := by
        intro j hj; simp [u_of, updateWire, hj, hxy_other j hj]
      have hub : u_of ub b = ub := by simp [u_of, updateWire]
      simp only [evalUnivGate, Matrix.of_apply]
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h1),
          ite_eq_left_iff.mpr fun hn => False.elim (hn h2), hub]
    dsimp only [Function.Embedding.coeFn_mk]
    simp_rw [hterm_b]
    have hbool_univ : (Finset.univ : Finset Bool) = {false, true} := by ext b₀; cases b₀ <;> simp
    rw [hbool_univ, Finset.sum_pair Bool.false_ne_true, ← mul_assoc]
    -- Evaluate RHS `liftCtrlOp ctrl wires (evalUnivGate (.hadamard a)) x y`!
    unfold liftCtrlOp
    rw [Matrix.of_apply]
    have hxc : x ctrl = y ctrl := hxy_other ctrl hne
    rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hxc)]
    have hcompl_true : ∀ j : Fin N, (∀ i : Fin K, wires i ≠ j) → x j = y j :=
      fun j hj => hxy_other j fun hjb => hj a hjb.symm
    have hwire_other : ∀ i : Fin K, i ≠ a → x (wires i) = y (wires i) :=
      fun i hia => hxy_other (wires i) fun hw => hia (wires.injective hw)
    by_cases hyc : y ctrl
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hyc),
          ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl_true)]
      simp only [evalUnivGate, Matrix.of_apply]
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hwire_other)]
      change phS (x b) * _ * phSdg (y b) = r * (if x b && y b then -1 else 1)
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      cases hxb : x b <;> cases hyb : y b
      · simp only [hyc, phS, phSdg, phT, phTdg]
        dsimp
        calc
          1 * ((r * 1 * (1 * (r * (1 - Complex.I)) * (r * 1)) +
                r * 1 * (r * (1 + Complex.I) * 1 * (r * 1)))) * 1
              = (r * r) * (2 * r) := by ring
          _ = r * 1 := by rw [hr2]; ring
      · simp only [hyc, phS, phSdg, phT, phTdg]
        dsimp
        calc
          1 * ((r * 1 * (1 * (r * (1 - Complex.I)) * (r * -1)) +
                r * 1 * (r * (1 + Complex.I) * 1 * (r * 1)))) * (-Complex.I)
              = (r * r) * r * (-(2 * (Complex.I * Complex.I))) := by ring
          _ = r * 1 := by rw [hr2, hI2]; ring
      · simp only [hyc, phS, phSdg, phT, phTdg]
        dsimp
        calc
          Complex.I * ((r * 1 * (1 * (r * (1 - Complex.I)) * (r * 1)) +
                r * -1 * (r * (1 + Complex.I) * 1 * (r * 1)))) * 1
              = (r * r) * r * (-(2 * (Complex.I * Complex.I))) := by ring
          _ = r * 1 := by rw [hr2, hI2]; ring
      · simp only [hyc, phS, phSdg, phT, phTdg]
        dsimp
        calc
          Complex.I * ((r * 1 * (1 * (r * (1 - Complex.I)) * (r * -1)) +
                r * -1 * (r * (1 + Complex.I) * 1 * (r * 1)))) * (-Complex.I)
              = (r * r) * r * (2 * (Complex.I * Complex.I)) := by ring
          _ = r * -1 := by rw [hr2, hI2]; ring
    · have hyc_f : y ctrl = false := Bool.eq_false_iff.mpr hyc
      simp only [hyc_f, Bool.false_eq_true, ↓reduceIte]
      have hxy_iff_b : x = y ↔ x b = y b := by
        constructor
        · rintro rfl; rfl
        · intro hb; funext j
          by_cases hj : j = b
          · subst hj; exact hb
          · exact hxy_other j hj
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      cases hxb : x b <;> cases hyb : y b
      · have hxy_eq : x = y := hxy_iff_b.mpr (hxb.trans hyb.symm)
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hxy_eq)]
        simp only [phS, phSdg, phT, phTdg]
        dsimp
        calc
          1 * ((r * 1 * (1 * 1 * (r * 1)) +
                r * 1 * (r * (1 + Complex.I) * (r * (1 - Complex.I)) * (r * 1)))) * 1
              = (r * r) + (r * r) * (r * r) * (1 - Complex.I * Complex.I) := by ring
          _ = 1 := by rw [hr2, hI2]; ring
      · have hxy_ne : x ≠ y := fun h => by rw [hxy_iff_b.mp h] at hxb; simp [hyb] at hxb
        rw [ite_eq_right_iff.mpr fun hn => False.elim (hxy_ne hn)]
        simp only [phS, phSdg, phT, phTdg]
        dsimp
        calc
          1 * ((r * 1 * (1 * 1 * (r * 1)) +
                r * 1 * (r * (1 + Complex.I) * (r * (1 - Complex.I)) * (r * -1)))) * (-Complex.I)
              = ((r * r) - (r * r) * (r * r) * (1 - Complex.I * Complex.I)) * (-Complex.I) := by ring
          _ = 0 := by rw [hr2, hI2]; ring
      · have hxy_ne : x ≠ y := fun h => by rw [hxy_iff_b.mp h] at hxb; simp [hyb] at hxb
        rw [ite_eq_right_iff.mpr fun hn => False.elim (hxy_ne hn)]
        simp only [phS, phSdg, phT, phTdg]
        dsimp
        calc
          Complex.I * ((r * 1 * (1 * 1 * (r * 1)) +
                r * -1 * (r * (1 + Complex.I) * (r * (1 - Complex.I)) * (r * 1)))) * 1
              = Complex.I * ((r * r) - (r * r) * (r * r) * (1 - Complex.I * Complex.I)) := by ring
          _ = 0 := by rw [hr2, hI2]; ring
      · have hxy_eq : x = y := hxy_iff_b.mpr (hxb.trans hyb.symm)
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hxy_eq)]
        simp only [phS, phSdg, phT, phTdg]
        dsimp
        calc
          Complex.I * ((r * 1 * (1 * 1 * (r * 1)) +
                r * -1 * (r * (1 + Complex.I) * (r * (1 - Complex.I)) * (r * -1)))) * (-Complex.I)
              = (-(Complex.I * Complex.I)) *
                  ((r * r) + (r * r) * (r * r) * (1 - Complex.I * Complex.I)) := by ring
          _ = 1 := by rw [hr2, hI2]; ring
  · -- Some `j₀ ≠ b` has `x j₀ ≠ y j₀`, so both sides vanish!
    have hlhs0 :
        (∑ u : QubitBasis N,
          evalUnivGate (.hadamard b) x u * (Mid * evalUnivGate (.hadamard b)) u y) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [hMidH u]
      simp only [evalUnivGate, Matrix.of_apply]
      by_cases hxu : ∀ j : Fin N, j ≠ b → x j = u j
      · have hnot_uy : ¬ ∀ j : Fin N, j ≠ b → u j = y j :=
          fun huy => hxy_other fun j hj => (hxu j hj).trans (huy j hj)
        rw [ite_eq_right_iff.mpr fun hn => False.elim (hnot_uy hn), mul_zero]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hxu hn), zero_mul]
    rw [hlhs0, zero_mul, mul_zero]
    unfold liftCtrlOp
    rw [Matrix.of_apply]
    by_cases hc : x ctrl = y ctrl
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc)]
      by_cases hyc : y ctrl
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hyc)]
        by_cases hcompl : ∀ j : Fin N, (∀ i : Fin K, wires i ≠ j) → x j = y j
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl)]
          simp only [evalUnivGate, Matrix.of_apply]
          have hnot_w : ¬ ∀ i : Fin K, i ≠ a → x (wires i) = y (wires i) := by
            intro hw
            apply hxy_other
            intro j hj
            by_cases hex : ∃ i : Fin K, wires i = j
            · rcases hex with ⟨i, rfl⟩
              have hia : i ≠ a := fun h => hj (by subst h; rfl)
              exact hw i hia
            · exact hcompl j fun i hi => hex ⟨i, hi⟩
          exact (ite_eq_right_iff.mpr fun hn => False.elim (hnot_w hn)).symm
        · simp [hcompl]
      · have hne_xy : x ≠ y := fun h => hxy_other fun j _ => congrFun h j
        simp [hyc, hne_xy]
    · simp [hc]

/-- Exact zero-error `1`-controlled single-gate theorem: for every `g : UnivGate K` and every
initial state `y` with `y scr = false`, `ctrlUnivGate` matches `liftCtrlOp` identically across all
`2^N` output basis states `x`. -/
theorem evalUnivCircuit_ctrlUnivGate {K N : ℕ}
    (ctrl scr : Fin N) (hcs : ctrl ≠ scr)
    (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (g : UnivGate K) (x y : QubitBasis N) (hy_scr : y scr = false) :
    evalUnivCircuit (ctrlUnivGate ctrl scr hcs wires hctrl hscr g) x y =
      liftCtrlOp ctrl wires (evalUnivGate g) x y := by
  cases g with
  | hadamard a =>
      exact evalUnivCircuit_ctrlHadamard ctrl wires hctrl a x y
  | phaseS a =>
      exact evalUnivCircuit_toffoli_diag_sandwich ctrl scr hcs wires hctrl hscr a
        (.phaseS scr) Complex.I (fun _ _ => rfl) (.phaseS a) (fun _ _ => rfl) x y hy_scr
  | phaseSdg a =>
      exact evalUnivCircuit_toffoli_diag_sandwich ctrl scr hcs wires hctrl hscr a
        (.phaseSdg scr) (-Complex.I) (fun _ _ => rfl) (.phaseSdg a) (fun _ _ => rfl) x y hy_scr
  | phaseT a =>
      exact evalUnivCircuit_toffoli_diag_sandwich ctrl scr hcs wires hctrl hscr a
        (.phaseT scr) (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I))
        (fun _ _ => rfl) (.phaseT a) (fun _ _ => rfl) x y hy_scr
  | phaseTdg a =>
      exact evalUnivCircuit_toffoli_diag_sandwich ctrl scr hcs wires hctrl hscr a
        (.phaseTdg scr) (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I))
        (fun _ _ => rfl) (.phaseTdg a) (fun _ _ => rfl) x y hy_scr
  | pauliZ a =>
      exact evalUnivCircuit_toffoli_diag_sandwich ctrl scr hcs wires hctrl hscr a
        (.pauliZ scr) (-1) (fun _ _ => rfl) (.pauliZ a) (fun _ _ => rfl) x y hy_scr
  | pauliX a =>
      simp only [ctrlUnivGate, evalUnivCircuit_cons, evalUnivCircuit_nil, Matrix.one_mul,
        evalUnivGate, liftCtrlOp, Matrix.of_apply]
      have hne : ctrl ≠ wires a := (hctrl a).symm
      by_cases hc : x ctrl = y ctrl
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc)]
        by_cases hyc : y ctrl
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hyc)]
          have hiff : (x = updateWire y (wires a) (xor (y ctrl) (y (wires a)))) ↔
              ((∀ j : Fin N, (∀ i : Fin K, wires i ≠ j) → x j = y j) ∧
               (fun i => x (wires i)) = updateWire (fun i => y (wires i)) a (!y (wires a))) := by
            simp only [hyc, Bool.true_xor]
            constructor
            · rintro rfl
              refine ⟨fun j hj => by simp [updateWire, (hj a).symm], ?_⟩
              funext i
              by_cases hia : i = a
              · subst hia; simp [updateWire]
              · have hwne : wires i ≠ wires a := fun h => hia (wires.injective h)
                simp [updateWire, hia, hwne]
            · rintro ⟨hcompl, hw⟩
              funext j
              by_cases hex : ∃ i : Fin K, wires i = j
              · rcases hex with ⟨i, rfl⟩
                have hi := congrFun hw i
                by_cases hia : i = a
                · subst hia; simpa [updateWire] using hi
                · have hwne : wires i ≠ wires a := fun h => hia (wires.injective h)
                  simpa [updateWire, hia, hwne] using hi
              · have hj : j ≠ wires a := fun h => hex ⟨a, h.symm⟩
                simp [updateWire, hj, hcompl j fun i hi => hex ⟨i, hi⟩]
          by_cases h1 : x = updateWire y (wires a) (xor (y ctrl) (y (wires a)))
          · rcases hiff.mp h1 with ⟨hc1, hc2⟩
            rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h1),
                ite_eq_left_iff.mpr fun hn => False.elim (hn hc1),
                ite_eq_left_iff.mpr fun hn => False.elim (hn hc2)]
          · rw [ite_eq_right_iff.mpr fun hn => False.elim (h1 hn)]
            by_cases hc1 : ∀ j : Fin N, (∀ i : Fin K, wires i ≠ j) → x j = y j
            · have hnc2 : (fun i => x (wires i)) ≠
                  updateWire (fun i => y (wires i)) a (!y (wires a)) :=
                fun hc2 => h1 (hiff.mpr ⟨hc1, hc2⟩)
              rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc1),
                  ite_eq_right_iff.mpr fun hn => False.elim (hnc2 hn)]
            · simp [hc1]
        · have hyc_f : y ctrl = false := Bool.eq_false_iff.mpr hyc
          have hupd : updateWire y (wires a) (y (wires a)) = y := by
            funext j; by_cases hj : j = wires a
            · subst hj; simp [updateWire]
            · simp [updateWire, hj]
          simp [hyc_f, hupd]
      · have hne_upd : x ≠ updateWire y (wires a) (xor (y ctrl) (y (wires a))) := by
          intro h; apply hc; rw [h]; simp [updateWire, hne]
        simp [hc, hne_upd]
  | cnot c t hct =>
      simp only [ctrlUnivGate, evalUnivCircuit_cons, evalUnivCircuit_nil, Matrix.one_mul,
        evalUnivGate, liftCtrlOp, Matrix.of_apply]
      by_cases hc_eq : x ctrl = y ctrl
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc_eq)]
        by_cases hyc : y ctrl
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hyc)]
          have hiff : (x = updateWire y (wires t) (xor (y ctrl && y (wires c)) (y (wires t)))) ↔
              ((∀ j : Fin N, (∀ i : Fin K, wires i ≠ j) → x j = y j) ∧
               (fun i => x (wires i)) =
                 updateWire (fun i => y (wires i)) t (xor (y (wires c)) (y (wires t)))) := by
            simp only [hyc, Bool.true_and]
            constructor
            · rintro rfl
              refine ⟨fun j hj => by simp [updateWire, (hj t).symm], ?_⟩
              funext i
              by_cases hit : i = t
              · subst hit; simp [updateWire]
              · have hwne : wires i ≠ wires t := fun h => hit (wires.injective h)
                simp [updateWire, hit, hwne]
            · rintro ⟨hcompl, hw⟩
              funext j
              by_cases hex : ∃ i : Fin K, wires i = j
              · rcases hex with ⟨i, rfl⟩
                have hi := congrFun hw i
                by_cases hit : i = t
                · subst hit; simpa [updateWire] using hi
                · have hwne : wires i ≠ wires t := fun h => hit (wires.injective h)
                  simpa [updateWire, hit, hwne] using hi
              · have hj : j ≠ wires t := fun h => hex ⟨t, h.symm⟩
                simp [updateWire, hj, hcompl j fun i hi => hex ⟨i, hi⟩]
          by_cases h1 : x = updateWire y (wires t) (xor (y ctrl && y (wires c)) (y (wires t)))
          · rcases hiff.mp h1 with ⟨hc1, hc2⟩
            rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h1),
                ite_eq_left_iff.mpr fun hn => False.elim (hn hc1),
                ite_eq_left_iff.mpr fun hn => False.elim (hn hc2)]
          · rw [ite_eq_right_iff.mpr fun hn => False.elim (h1 hn)]
            by_cases hc1 : ∀ j : Fin N, (∀ i : Fin K, wires i ≠ j) → x j = y j
            · have hnc2 : (fun i => x (wires i)) ≠
                  updateWire (fun i => y (wires i)) t (xor (y (wires c)) (y (wires t))) :=
                fun hc2 => h1 (hiff.mpr ⟨hc1, hc2⟩)
              rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc1),
                  ite_eq_right_iff.mpr fun hn => False.elim (hnc2 hn)]
            · simp [hc1]
        · have hyc_f : y ctrl = false := Bool.eq_false_iff.mpr hyc
          have hupd : updateWire y (wires t) (y (wires t)) = y := by
            funext j; by_cases hj : j = wires t
            · subst hj; simp [updateWire]
            · simp [updateWire, hj]
          simp [hyc_f, hupd]
      · have hne_upd : x ≠ updateWire y (wires t) (xor (y ctrl && y (wires c)) (y (wires t))) := by
          intro h; apply hc_eq; rw [h]; simp [updateWire, (hctrl t).symm]
        simp [hc_eq, hne_upd]
  | toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
      simp only [ctrlUnivGate, evalUnivCircuit_cons, evalUnivCircuit_nil, Matrix.one_mul]
      rw [Matrix.mul_assoc, mul_toffoli_left, mul_toffoli_right]
      simp only [evalUnivGate, liftCtrlOp, Matrix.of_apply]
      -- Simplify the 3-Toffoli action on `y` with `y scr = false`!
      set y₁ := updateWire y scr (xor (y ctrl && y (wires c₁)) (y scr))
      set x₁ := updateWire x scr (xor (x ctrl && x (wires c₁)) (x scr))
      have hy₁_scr : y₁ scr = (y ctrl && y (wires c₁)) := by simp [y₁, updateWire, hy_scr]
      have hy₁_other : ∀ j : Fin N, j ≠ scr → y₁ j = y j :=
        fun j hj => by simp [y₁, updateWire, hj]
      have htarget :
          (x₁ = updateWire y₁ (wires t) (xor (y₁ scr && y₁ (wires c₂)) (y₁ (wires t)))) ↔
          (x = updateWire y (wires t)
            (xor ((y ctrl && y (wires c₁)) && y (wires c₂)) (y (wires t)))) := by
        rw [hy₁_scr, hy₁_other (wires c₂) (hscr c₂), hy₁_other (wires t) (hscr t)]
        constructor
        · intro hx1
          have hxc : x ctrl = y ctrl := by
            have := congrFun hx1 ctrl
            simpa [x₁, y₁, updateWire, hcs, (hctrl t).symm] using this
          have hxc1 : x (wires c₁) = y (wires c₁) := by
            have := congrFun hx1 (wires c₁)
            have hne1t : wires c₁ ≠ wires t := fun h => h₁t (wires.injective h)
            simpa [x₁, y₁, updateWire, hscr c₁, hne1t] using this
          funext j
          by_cases hj_scr : j = scr
          · subst j
            have hscr_eq := congrFun hx1 scr
            have hts : scr ≠ wires t := (hscr t).symm
            dsimp [x₁, y₁, updateWire] at hscr_eq
            simp only [↓reduceIte, hts, hxc, hxc1, hy_scr] at hscr_eq
            dsimp [updateWire]
            simp only [hts, ↓reduceIte, hy_scr]
            revert hscr_eq; cases (y ctrl && y (wires c₁)) <;> cases (x scr) <;> simp
          · have := congrFun hx1 j
            by_cases hjt : j = wires t
            · subst hjt; simpa [x₁, y₁, updateWire, hj_scr] using this
            · simpa [x₁, y₁, updateWire, hj_scr, hjt] using this
        · rintro rfl
          funext j
          by_cases hj_scr : j = scr
          · subst j
            have hts : scr ≠ wires t := (hscr t).symm
            have hct : ctrl ≠ wires t := (hctrl t).symm
            have hc1t : wires c₁ ≠ wires t := fun h => h₁t (wires.injective h)
            dsimp [x₁, y₁, updateWire]
            simp [hts, hct, hc1t, hy_scr]
          · by_cases hjt : j = wires t
            · subst hjt; simp [x₁, y₁, updateWire, hj_scr]
            · simp [x₁, y₁, updateWire, hj_scr, hjt]
      by_cases hc_eq : x ctrl = y ctrl
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc_eq)]
        by_cases hyc : y ctrl
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hyc)]
          have hiff : (x = updateWire y (wires t)
              (xor ((y ctrl && y (wires c₁)) && y (wires c₂)) (y (wires t)))) ↔
              ((∀ j : Fin N, (∀ i : Fin K, wires i ≠ j) → x j = y j) ∧
               (fun i => x (wires i)) =
                 updateWire (fun i => y (wires i)) t
                   (xor (y (wires c₁) && y (wires c₂)) (y (wires t)))) := by
            simp only [hyc, Bool.true_and]
            constructor
            · rintro rfl
              refine ⟨fun j hj => by simp [updateWire, (hj t).symm], ?_⟩
              funext i
              by_cases hit : i = t
              · subst hit; simp [updateWire]
              · have hwne : wires i ≠ wires t := fun h => hit (wires.injective h)
                simp [updateWire, hit, hwne]
            · rintro ⟨hcompl, hw⟩
              funext j
              by_cases hex : ∃ i : Fin K, wires i = j
              · rcases hex with ⟨i, rfl⟩
                have hi := congrFun hw i
                by_cases hit : i = t
                · subst hit; simpa [updateWire] using hi
                · have hwne : wires i ≠ wires t := fun h => hit (wires.injective h)
                  simpa [updateWire, hit, hwne] using hi
              · have hj : j ≠ wires t := fun h => hex ⟨t, h.symm⟩
                simp [updateWire, hj, hcompl j fun i hi => hex ⟨i, hi⟩]
          by_cases h1 : x₁ = updateWire y₁ (wires t) (xor (y₁ scr && y₁ (wires c₂)) (y₁ (wires t)))
          · rcases hiff.mp (htarget.mp h1) with ⟨hc1, hc2⟩
            rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h1),
                ite_eq_left_iff.mpr fun hn => False.elim (hn hc1),
                ite_eq_left_iff.mpr fun hn => False.elim (hn hc2)]
          · rw [ite_eq_right_iff.mpr fun hn => False.elim (h1 hn)]
            by_cases hc1 : ∀ j : Fin N, (∀ i : Fin K, wires i ≠ j) → x j = y j
            · have hnc2 : (fun i => x (wires i)) ≠
                  updateWire (fun i => y (wires i)) t
                    (xor (y (wires c₁) && y (wires c₂)) (y (wires t))) :=
                fun hc2 => h1 (htarget.mpr (hiff.mpr ⟨hc1, hc2⟩))
              rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc1),
                  ite_eq_right_iff.mpr fun hn => False.elim (hnc2 hn)]
            · simp [hc1]
        · have hyc_f : y ctrl = false := Bool.eq_false_iff.mpr hyc
          simp only [hyc_f, Bool.false_eq_true, ↓reduceIte]
          have hupd : updateWire y (wires t)
              (xor ((y ctrl && y (wires c₁)) && y (wires c₂)) (y (wires t))) = y := by
            funext j; by_cases hj : j = wires t <;> simp [updateWire, hj, hyc_f]
          by_cases h1 : x₁ = updateWire y₁ (wires t) (xor (y₁ scr && y₁ (wires c₂)) (y₁ (wires t)))
          · have hxy : x = y := by have := htarget.mp h1; rwa [hupd] at this
            simp [h1, hxy]
          · have hxy : x ≠ y := fun h => h1 (htarget.mpr (by rw [hupd]; exact h))
            simp [h1, hxy]
      · have hne1 : x₁ ≠ updateWire y₁ (wires t) (xor (y₁ scr && y₁ (wires c₂)) (y₁ (wires t))) := by
          intro h1
          have hx := htarget.mp h1
          apply hc_eq
          rw [hx]; simp [updateWire, (hctrl t).symm]
        simp [hc_eq, hne1]

/-- Exact zero-error `1`-controlled circuit theorem: `ctrlUnivCircuit` matches `liftCtrlOp` on
every input basis state `y` with `y scr = false`. -/
theorem evalUnivCircuit_ctrlUnivCircuit {K N : ℕ}
    (ctrl scr : Fin N) (hcs : ctrl ≠ scr)
    (wires : Fin K ↪ Fin N) (hctrl : ∀ i, wires i ≠ ctrl) (hscr : ∀ i, wires i ≠ scr)
    (C : List (UnivGate K)) (x y : QubitBasis N) (hy_scr : y scr = false) :
    evalUnivCircuit (ctrlUnivCircuit ctrl scr hcs wires hctrl hscr C) x y =
      liftCtrlOp ctrl wires (evalUnivCircuit C) x y := by
  induction C generalizing x y with
  | nil =>
      simp only [ctrlUnivCircuit, List.flatMap_nil, evalUnivCircuit_nil]
      rw [liftCtrlOp_one ctrl wires hctrl]
  | cons g rest ih =>
      simp only [ctrlUnivCircuit, List.flatMap_cons]
      rw [evalUnivCircuit_append, evalUnivCircuit_cons, liftCtrlOp_mul ctrl wires hctrl,
        Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [evalUnivCircuit_ctrlUnivGate ctrl scr hcs wires hctrl hscr g z y hy_scr]
      by_cases hz_scr : z scr = false
      · change evalUnivCircuit (ctrlUnivCircuit ctrl scr hcs wires hctrl hscr rest) x z * _ = _
        rw [ih x z hz_scr]
      · have hne_scr : z scr ≠ y scr := by rw [hy_scr]; simp [hz_scr]
        rw [liftCtrlOp_eq_zero_of_scr_ne ctrl scr wires hscr (evalUnivGate g) hne_scr,
          mul_zero, mul_zero]

/-! ## 3. Template Expansion to `UnivGate` and `compileGateNonAdaptive` -/

/-- Pure computable expansion of a single `TemplateStep q D.L D.w N` into elementary `UnivGate N`s
using `D.stageGates` and clean scratch wire `scr : Fin N`. -/
def expandTemplateStepToUniv {q N : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (step : TemplateStep q D.L D.w N) : List (UnivGate N) :=
  match step with
  | .hadamard a => [.hadamard a]
  | .pauliX a => [.pauliX a]
  | .pauliZ a => [.pauliZ a]
  | .cnot c t h => [.cnot c t h]
  | .toffoli c₁ c₂ t h₁₂ h₁t h₂t => [.toffoli c₁ c₂ t h₁₂ h₁t h₂t]
  | .ctrlStage t invert ctrl wires hdisj =>
      if hcs : ctrl ≠ scr then
        if hscr : ∀ i, wires i ≠ scr then
          let C_stage := if invert then invertUnivCircuit (D.stageGates t) else D.stageGates t
          ctrlUnivCircuit ctrl scr hcs wires hdisj hscr C_stage
        else []
      else []

/-- Pure computable expansion of an entire `TemplateCircuit q D.L D.w N` into `List (UnivGate N)`. -/
def expandTemplateCircuitToUniv {q N : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (C : TemplateCircuit q D.L D.w N) : List (UnivGate N) :=
  C.flatMap (expandTemplateStepToUniv D scr)

/-- Total gate count across all `q + 1` stage circuits of `D : GateAdaptiveVerifier q`. -/
def totalStageGates {q : ℕ} (D : GateAdaptiveVerifier q) : ℕ :=
  ∑ t : Fin (q + 1), (D.stageGates t).length

lemma length_expandTemplateStepToUniv_le {q N : ℕ} (D : GateAdaptiveVerifier q) (scr : Fin N)
    (step : TemplateStep q D.L D.w N) :
    (expandTemplateStepToUniv D scr step).length ≤ 1 + 7 * totalStageGates D := by
  cases step with
  | hadamard _ => simp [expandTemplateStepToUniv]
  | pauliX _ => simp [expandTemplateStepToUniv]
  | pauliZ _ => simp [expandTemplateStepToUniv]
  | cnot _ _ _ => simp [expandTemplateStepToUniv]
  | toffoli _ _ _ _ _ _ => simp [expandTemplateStepToUniv]
  | ctrlStage t invert ctrl wires hdisj =>
      have ht_le : (D.stageGates t).length ≤ totalStageGates D :=
        Finset.single_le_sum (f := fun s : Fin (q + 1) => (D.stageGates s).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      dsimp only [expandTemplateStepToUniv]
      split_ifs with hcs hscr hinv
      · have h1 := length_ctrlUnivCircuit_le ctrl scr hcs wires hdisj hscr
          (invertUnivCircuit (D.stageGates t))
        rw [length_invertUnivCircuit] at h1; omega
      · have h1 := length_ctrlUnivCircuit_le ctrl scr hcs wires hdisj hscr (D.stageGates t)
        omega
      · simp
      · simp

theorem length_expandTemplateCircuitToUniv_le {q N : ℕ} (D : GateAdaptiveVerifier q)
    (scr : Fin N) (C : TemplateCircuit q D.L D.w N) :
    (expandTemplateCircuitToUniv D scr C).length ≤ C.length * (1 + 7 * totalStageGates D) := by
  induction C with
  | nil => simp [expandTemplateCircuitToUniv]
  | cons g rest ih =>
      simp only [expandTemplateCircuitToUniv, List.flatMap_cons, List.length_append,
        List.length_cons]
      have hg := length_expandTemplateStepToUniv_le D scr g
      change _ + (expandTemplateCircuitToUniv D scr rest).length ≤ _
      calc
        (expandTemplateStepToUniv D scr g).length +
            (expandTemplateCircuitToUniv D scr rest).length
            ≤ (1 + 7 * totalStageGates D) + rest.length * (1 + 7 * totalStageGates D) :=
          Nat.add_le_add hg ih
        _ = (rest.length + 1) * (1 + 7 * totalStageGates D) := by ring

private lemma evalTemplateStep_eq_zero_of_disjoint_ne {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (step : TemplateStep q L w N) (scr : Fin N)
    (hdisj : stepDisjointWire step scr) {x y : QubitBasis N} (hne : x scr ≠ y scr) :
    evalTemplateStep V step x y = 0 := by
  cases step with
  | hadamard a =>
      simp only [evalTemplateStep, Matrix.of_apply]
      exact ite_eq_right_iff.mpr fun h => False.elim (hne (h scr hdisj))
  | pauliX a =>
      simp only [evalTemplateStep, Matrix.of_apply]
      refine ite_eq_right_iff.mpr fun h => False.elim (hne ?_)
      have hne_a : scr ≠ a := hdisj
      rw [h]; dsimp [updateWire]; simp [hne_a]
  | pauliZ a =>
      simp only [evalTemplateStep, Matrix.of_apply]
      exact ite_eq_right_iff.mpr fun h => False.elim (hne (congrFun h scr))
  | cnot c t _ =>
      simp only [evalTemplateStep, Matrix.of_apply]
      refine ite_eq_right_iff.mpr fun h => False.elim (hne ?_)
      have hne_t : scr ≠ t := hdisj.2
      rw [h]; dsimp [updateWire]; simp [hne_t]
  | toffoli c₁ c₂ t _ _ _ =>
      simp only [evalTemplateStep, Matrix.of_apply]
      refine ite_eq_right_iff.mpr fun h => False.elim (hne ?_)
      have hne_t : scr ≠ t := hdisj.2.2
      rw [h]; dsimp [updateWire]; simp [hne_t]
  | ctrlStage t invert ctrl wires _ =>
      simp only [evalTemplateStep, Matrix.of_apply]
      by_cases hc : x ctrl = y ctrl
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc)]
        by_cases hyc : y ctrl
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hyc)]
          exact ite_eq_right_iff.mpr fun hcompl => False.elim (hne (hcompl scr hdisj.2))
        · simp only [hyc, Bool.false_eq_true, ↓reduceIte]
          exact ite_eq_right_iff.mpr fun hxy => False.elim (hne (congrFun hxy scr))
      · simp [hc]

theorem evalUnivCircuit_expandTemplateStepToUniv {q N : ℕ}
    (D : GateAdaptiveVerifier q) (scr : Fin N) (step : TemplateStep q D.L D.w N)
    (hdisj : stepDisjointWire step scr)
    (x y : QubitBasis N) (hy_scr : y scr = false) :
    evalUnivCircuit (expandTemplateStepToUniv D scr step) x y =
      evalTemplateStep D.toVerifier step x y := by
  cases step with
  | hadamard a => simp [expandTemplateStepToUniv, evalTemplateStep, evalUnivGate]
  | pauliX a => simp [expandTemplateStepToUniv, evalTemplateStep, evalUnivGate]
  | pauliZ a => simp [expandTemplateStepToUniv, evalTemplateStep, evalUnivGate]
  | cnot c t h => simp [expandTemplateStepToUniv, evalTemplateStep, evalUnivGate]
  | toffoli c₁ c₂ t h₁₂ h₁t h₂t => simp [expandTemplateStepToUniv, evalTemplateStep, evalUnivGate]
  | ctrlStage t invert ctrl wires hcw =>
      rcases hdisj with ⟨hscr_ne_ctrl, hscr_wires⟩
      have hcs : ctrl ≠ scr := hscr_ne_ctrl.symm
      have hexp_eq : expandTemplateStepToUniv D scr (.ctrlStage t invert ctrl wires hcw) =
          ctrlUnivCircuit ctrl scr hcs wires hcw hscr_wires
            (if invert then invertUnivCircuit (D.stageGates t) else D.stageGates t) := by
        dsimp only [expandTemplateStepToUniv]
        split_ifs <;> rfl
      rw [hexp_eq, evalUnivCircuit_ctrlUnivCircuit ctrl scr hcs wires hcw hscr_wires _ x y hy_scr]
      -- Match `liftCtrlOp ctrl wires (evalUnivCircuit C_stage)` with `evalTemplateStep D.toVerifier`!
      unfold liftCtrlOp evalTemplateStep
      simp only [Matrix.of_apply]
      by_cases hc : x ctrl = y ctrl
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hc),
            ite_eq_left_iff.mpr fun hn => False.elim (hn hc)]
        by_cases hyc : y ctrl
        · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hyc),
              ite_eq_left_iff.mpr fun hn => False.elim (hn hyc)]
          by_cases hcompl : ∀ j : Fin N, (∀ i, wires i ≠ j) → x j = y j
          · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl),
                ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl)]
            let e := decodeAdaptiveWiresEquiv D.L D.w t.val
            have he_inv : ∀ u : QubitBasis (D.L + 1 + D.w + t.val),
                e.symm (decodeAdaptiveWires D.L D.w t.val u) = u := e.symm_apply_apply
            cases invert
            · simp only [Bool.false_eq_true, ↓reduceIte]
              change _ = (Matrix.reindex e e (evalUnivCircuit (D.stageGates t)))
                (decodeAdaptiveWires D.L D.w t.val (fun i => x (wires i)))
                (decodeAdaptiveWires D.L D.w t.val (fun i => y (wires i)))
              rw [Matrix.reindex_apply, Matrix.submatrix_apply, he_inv, he_inv]
            · simp only [↓reduceIte, evalUnivCircuit_invertUnivCircuit, Matrix.conjTranspose_apply,
                Matrix.conjTranspose_apply]
              congr 1
              change _ = (Matrix.reindex e e (evalUnivCircuit (D.stageGates t)))
                (decodeAdaptiveWires D.L D.w t.val (fun i => y (wires i)))
                (decodeAdaptiveWires D.L D.w t.val (fun i => x (wires i)))
              rw [Matrix.reindex_apply, Matrix.submatrix_apply, he_inv, he_inv]
          · simp [hcompl]
        · simp [hyc]
      · simp [hc]

/-- **Exact Template-to-`UnivGate` Expansion Theorem**: whenever `scr` is untouched by every step
of `C`, `expandTemplateCircuitToUniv D scr C` has identical matrix entries to
`evalTemplateCircuit D.toVerifier C` on every input basis state `y` with `y scr = false`. -/
theorem evalUnivCircuit_expandTemplateCircuitToUniv {q N : ℕ}
    (D : GateAdaptiveVerifier q) (scr : Fin N) (C : TemplateCircuit q D.L D.w N)
    (hdisj : ∀ step ∈ C, stepDisjointWire step scr)
    (x y : QubitBasis N) (hy_scr : y scr = false) :
    evalUnivCircuit (expandTemplateCircuitToUniv D scr C) x y =
      evalTemplateCircuit D.toVerifier C x y := by
  induction C generalizing x y with
  | nil => simp [expandTemplateCircuitToUniv]
  | cons g rest ih =>
      have het_cons : evalTemplateCircuit D.toVerifier (g :: rest) =
          evalTemplateCircuit D.toVerifier rest * evalTemplateStep D.toVerifier g := by
        have happ := evalTemplateCircuit_append D.toVerifier [g] rest
        have h1 : evalTemplateCircuit D.toVerifier [g] = evalTemplateStep D.toVerifier g := by
          simp [evalTemplateCircuit]
        simpa [List.singleton_append, h1] using happ
      simp only [expandTemplateCircuitToUniv, List.flatMap_cons]
      rw [evalUnivCircuit_append, het_cons, Matrix.mul_apply, Matrix.mul_apply]
      have hg_disj := hdisj g List.mem_cons_self
      have hrest_disj : ∀ s ∈ rest, stepDisjointWire s scr :=
        fun s hs => hdisj s (List.mem_cons_of_mem _ hs)
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [evalUnivCircuit_expandTemplateStepToUniv D scr g hg_disj z y hy_scr]
      by_cases hz_scr : z scr = false
      · change evalUnivCircuit (expandTemplateCircuitToUniv D scr rest) x z * _ = _
        rw [ih hrest_disj x z hz_scr]
      · have hne : z scr ≠ y scr := by rw [hy_scr]; simp [hz_scr]
        rw [evalTemplateStep_eq_zero_of_disjoint_ne D.toVerifier g scr hg_disj hne,
          mul_zero, mul_zero]

/-- **Computable Gate-Level Non-Adaptive Compiler (`compileGateNonAdaptive`)**:
compiles any concrete `GateAdaptiveVerifier q` into a concrete `GateNonAdaptiveVerifier` over
`UnivGate` by expanding the fixed templates `(selectTemplate, verifyTemplate)` with zero error. -/
def compileGateNonAdaptive {q : ℕ} (R T : ℕ) (D : GateAdaptiveVerifier q) :
    GateNonAdaptiveVerifier where
  M := D.M
  q' := compiledQueryCount D.M q R
  w' := compiledWorkspaceWidth D.M q D.w D.L R T
  L' := D.L
  hML := D.hML
  selectGates :=
    expandTemplateCircuitToUniv D (selCtrlScratchWire D.M q D.w D.L R T)
      (selectTemplate D.M q D.w D.L R T)
  verifyGates :=
    expandTemplateCircuitToUniv D
      (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T))
      (verifyTemplate D.M q D.w D.L R T)

/-! ## 4. Exact Semantic Equivalence Between `compileGateNonAdaptive` and `compileNonAdaptive` -/

theorem selectUnitary_compileGateNonAdaptive_init {q : ℕ} (R T : ℕ)
    (D : GateAdaptiveVerifier q)
    (ws : NAWorkspace (compiledQueryCount D.M q R) D.L
      (compiledWorkspaceWidth D.M q D.w D.L R T)) :
    (compileGateNonAdaptive R T D).toVerifier.selectUnitary ws
      (initNAWorkspace (compiledQueryCount D.M q R) D.L
        (compiledWorkspaceWidth D.M q D.w D.L R T)) =
    (compileNonAdaptive R T D.toVerifier).selectUnitary ws
      (initNAWorkspace (compiledQueryCount D.M q R) D.L
        (compiledWorkspaceWidth D.M q D.w D.L R T)) := by
  let q' := compiledQueryCount D.M q R
  let w' := compiledWorkspaceWidth D.M q D.w D.L R T
  let e_ws := decodeNAWorkspaceWiresEquiv q' D.L w'
  have hinit : e_ws.symm (initNAWorkspace q' D.L w') =
      zeroQubits (selTotalWires D.M q D.w D.L R T) := by
    apply e_ws.injective; rw [e_ws.apply_symm_apply]; rfl
  change (Matrix.reindex e_ws e_ws (evalUnivCircuit (compileGateNonAdaptive R T D).selectGates))
      ws (initNAWorkspace q' D.L w') =
    (Matrix.reindex e_ws e_ws
      (evalTemplateCircuit D.toVerifier (selectTemplate D.M q D.w D.L R T)))
      ws (initNAWorkspace q' D.L w')
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    hinit]
  exact evalUnivCircuit_expandTemplateCircuitToUniv D
    (selCtrlScratchWire D.M q D.w D.L R T) (selectTemplate D.M q D.w D.L R T)
    (stepDisjointWire_selectTemplate_ctrlScratch D.M q D.w D.L R T)
    (e_ws.symm ws) (zeroQubits (selTotalWires D.M q D.w D.L R T)) rfl

theorem validDistinctQueriesNA_compileGateNonAdaptive {q : ℕ} (R T : ℕ)
    (D : GateAdaptiveVerifier q) (hvalid : ValidDistinctQueries D.toVerifier) :
    ValidDistinctQueriesNA (compileGateNonAdaptive R T D).toVerifier := by
  change @ValidDistinctQueriesNA D.M (compiledQueryCount D.M q R)
    (compiledWorkspaceWidth D.M q D.w D.L R T) D.L (compileGateNonAdaptive R T D).toVerifier
  have hbase := validDistinctQueriesNA_compileNonAdaptive R T D.toVerifier hvalid
  refine ⟨hbase.1, fun raw hbad s => ?_⟩
  have h0 := hbase.2 raw hbad s
  simp only [naRawTupleProj, Matrix.diagonal_mul] at h0 ⊢
  rw [selectUnitary_compileGateNonAdaptive_init R T D s]
  exact h0

theorem naOutcomeOp_compileGateNonAdaptive_eq {q : ℕ} (R T : ℕ)
    (D : GateAdaptiveVerifier q) (hvalid : ValidDistinctQueries D.toVerifier)
    (J : Fin (compiledQueryCount D.M q R) ↪ Fin D.M) (accept : Bool) :
    naOutcomeOp
      ((compileGateNonAdaptive R T D).toVerifier :
        NonAdaptiveQPCPVerifier D.M (compiledQueryCount D.M q R)
          (compiledWorkspaceWidth D.M q D.w D.L R T) D.L)
      J accept =
      naOutcomeOp (compileNonAdaptive R T D.toVerifier) J accept := by
  let q' := compiledQueryCount D.M q R
  let w' := compiledWorkspaceWidth D.M q D.w D.L R T
  let V_G : NonAdaptiveQPCPVerifier D.M q' w' D.L := (compileGateNonAdaptive R T D).toVerifier
  let V_T : NonAdaptiveQPCPVerifier D.M q' w' D.L := compileNonAdaptive R T D.toVerifier
  let e_ws := decodeNAWorkspaceWiresEquiv q' D.L w'
  let e_ver := decodeNAVerifyWiresEquiv q' D.L w'
  have hS_eq :
      ((naTupleProj q' D.L w' J * V_G.selectUnitary) ⊗ₖ
        (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
        workspaceInitEmbed (initNAWorkspace q' D.L w') D.M =
      ((naTupleProj q' D.L w' J * V_T.selectUnitary) ⊗ₖ
        (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
        workspaceInitEmbed (initNAWorkspace q' D.L w') D.M := by
    ext ⟨ws_m, pm⟩ p_in
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ⟨w₀, q₀⟩ _ => ?_
    by_cases hw₀ : w₀ = initNAWorkspace q' D.L w'
    · subst hw₀
      simp only [Matrix.kroneckerMap_apply, naTupleProj, naRawTupleProj, Matrix.diagonal_mul]
      rw [selectUnitary_compileGateNonAdaptive_init R T D ws_m]
    · simp [workspaceInitEmbed, hw₀]
  suffices hUV :
      embedLocalOp J V_G.verifyUnitary *
        (((naTupleProj q' D.L w' J * V_T.selectUnitary) ⊗ₖ
          (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
          workspaceInitEmbed (initNAWorkspace q' D.L w') D.M) =
      embedLocalOp J V_T.verifyUnitary *
        (((naTupleProj q' D.L w' J * V_T.selectUnitary) ⊗ₖ
          (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
          workspaceInitEmbed (initNAWorkspace q' D.L w') D.M) by
    change naOutcomeOp V_G J accept = naOutcomeOp V_T J accept
    unfold naOutcomeOp
    rw [hS_eq, Matrix.mul_assoc, Matrix.mul_assoc, hUV]
  ext ⟨ws_out, p_out⟩ p_in
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ⟨ws_m, pm⟩ _ => ?_
  -- Whenever the right factor is nonzero, `e_ws.symm ws_m (selCtrlScratchWire ...) = false`!
  by_cases hscr0 : (e_ws.symm ws_m) (selCtrlScratchWire D.M q D.w D.L R T) = false
  · congr 1
    unfold embedLocalOp
    simp only [Matrix.of_apply]
    by_cases hcompl : ∀ j : Fin D.M, (∀ a : Fin q', J a ≠ j) → p_out j = pm j
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl),
          ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl)]
      change (Matrix.reindex e_ver e_ver
          (evalUnivCircuit (compileGateNonAdaptive R T D).verifyGates))
          (ws_out, fun a => p_out (J a)) (ws_m, fun a => pm (J a)) =
        (Matrix.reindex e_ver e_ver
          (evalTemplateCircuit D.toVerifier (verifyTemplate D.M q D.w D.L R T)))
          (ws_out, fun a => p_out (J a)) (ws_m, fun a => pm (J a))
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      have hy_scr : (e_ver.symm (ws_m, fun a => pm (J a)))
          (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T)) = false := by
        dsimp only [e_ver, decodeNAVerifyWiresEquiv, Equiv.coe_fn_symm_mk]
        have hlt : (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T)).val <
            q' * D.L + 1 + w' :=
          (selCtrlScratchWire D.M q D.w D.L R T).isLt
        split_ifs with hlt'
        · exact hscr0
        · exact False.elim (hlt' hlt)
      exact evalUnivCircuit_expandTemplateCircuitToUniv D
        (vWire D.M q D.w D.L R T (selCtrlScratchWire D.M q D.w D.L R T))
        (verifyTemplate D.M q D.w D.L R T)
        (stepDisjointWire_verifyTemplate_ctrlScratch D.M q D.w D.L R T)
        (e_ver.symm (ws_out, fun a => p_out (J a)))
        (e_ver.symm (ws_m, fun a => pm (J a))) hy_scr
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hcompl hn),
          ite_eq_right_iff.mpr fun hn => False.elim (hcompl hn)]
  · -- Right factor vanishes because `selectTemplate` leaves `selCtrlScratchWire` at `false`!
    have hr0 :
        ((((naTupleProj q' D.L w' J * V_T.selectUnitary) ⊗ₖ
          (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
          workspaceInitEmbed (initNAWorkspace q' D.L w') D.M)) (ws_m, pm) p_in = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (initNAWorkspace q' D.L w')
        (fun w₀ _ hw₀ => Finset.sum_eq_zero fun q₀ _ => by simp [workspaceInitEmbed, hw₀])
        (by simp)]
      rw [Finset.sum_eq_single p_in
        (fun q₀ _ hq₀ => by simp [workspaceInitEmbed, hq₀])
        (by simp)]
      simp only [workspaceInitEmbed, Matrix.of_apply, true_and, ↓reduceIte, mul_one,
        Matrix.kroneckerMap_apply, naTupleProj, naRawTupleProj, Matrix.diagonal_mul]
      have hinit : e_ws.symm (initNAWorkspace q' D.L w') =
          zeroQubits (selTotalWires D.M q D.w D.L R T) := by
        apply e_ws.injective; rw [e_ws.apply_symm_apply]; rfl
      have hsel : V_T.selectUnitary ws_m (initNAWorkspace q' D.L w') = 0 := by
        change (Matrix.reindex e_ws e_ws
            (evalTemplateCircuit D.toVerifier (selectTemplate D.M q D.w D.L R T)))
            ws_m (initNAWorkspace q' D.L w') = 0
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, hinit,
          evalTemplateCircuit_selectTemplate D.toVerifier hvalid (e_ws.symm ws_m)]
        dsimp only
        refine ite_eq_right_iff.mpr fun hcond => False.elim (hscr0 ?_)
        rw [hcond.2]
        exact (selFinalBits_props T rfl D.hML _ hcond.1).2.2.2.2.2.2.1
      rw [hsel]; simp
    rw [hr0, mul_zero, mul_zero]

@[simp]
theorem compileGateNonAdaptive_acceptProbNA_eq {q : ℕ} (R T : ℕ)
    (D : GateAdaptiveVerifier q) (hvalid : ValidDistinctQueries D.toVerifier)
    (ξ : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ) :
    (compileGateNonAdaptive R T D).toVerifier.acceptProbNA ξ =
      (compileNonAdaptive R T D.toVerifier).acceptProbNA ξ := by
  unfold NonAdaptiveQPCPVerifier.acceptProbNA
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [naOutcomeOp_compileGateNonAdaptive_eq R T D hvalid J true]; rfl

@[simp]
theorem compileGateNonAdaptive_rejectProbNA_eq {q : ℕ} (R T : ℕ)
    (D : GateAdaptiveVerifier q) (hvalid : ValidDistinctQueries D.toVerifier)
    (ξ : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ) :
    (compileGateNonAdaptive R T D).toVerifier.rejectProbNA ξ =
      (compileNonAdaptive R T D.toVerifier).rejectProbNA ξ := by
  unfold NonAdaptiveQPCPVerifier.rejectProbNA
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [naOutcomeOp_compileGateNonAdaptive_eq R T D hvalid J false]; rfl

@[simp]
theorem compileGateNonAdaptive_outputWitnessState_eq {q : ℕ} (R T : ℕ)
    (D : GateAdaptiveVerifier q) (hvalid : ValidDistinctQueries D.toVerifier)
    (ξ : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ) :
    (compileGateNonAdaptive R T D).toVerifier.outputWitnessState ξ =
      (compileNonAdaptive R T D.toVerifier).outputWitnessState ξ := by
  unfold NonAdaptiveQPCPVerifier.outputWitnessState
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [naOutcomeOp_compileGateNonAdaptive_eq R T D hvalid J true,
    naOutcomeOp_compileGateNonAdaptive_eq R T D hvalid J false]; rfl

/-! ## 5. Explicit Gate-Count Bounds for `compileGateNonAdaptive` -/

theorem compileGateNonAdaptive_selectGates_length_le {q : ℕ} (R T : ℕ)
    (D : GateAdaptiveVerifier q) :
    (compileGateNonAdaptive R T D).selectGates.length ≤
      (selectTemplate D.M q D.w D.L R T).length * (1 + 7 * totalStageGates D) :=
  length_expandTemplateCircuitToUniv_le D _ _

theorem compileGateNonAdaptive_verifyGates_length_le {q : ℕ} (R T : ℕ)
    (D : GateAdaptiveVerifier q) :
    (compileGateNonAdaptive R T D).verifyGates.length ≤
      (verifyTemplate D.M q D.w D.L R T).length * (1 + 7 * totalStageGates D) :=
  length_expandTemplateCircuitToUniv_le D _ _


private lemma length_flatMap_finRange_le {α : Type*} (K B : ℕ) (f : Fin K → List α)
    (hf : ∀ i : Fin K, (f i).length ≤ B) :
    ((List.finRange K).flatMap f).length ≤ K * B := by
  have hgen : ∀ l : List (Fin K), (l.flatMap f).length ≤ l.length * B := by
    intro l
    induction l with
    | nil => simp
    | cons i rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hi := hf i
        calc
          (f i).length + (rest.flatMap f).length ≤ B + rest.length * B := Nat.add_le_add hi ih
          _ = (rest.length + 1) * B := by ring
  simpa using hgen (List.finRange K)

private lemma length_prefixMatchCircuit_le {q L w N K : ℕ}
    (inp : Fin K → Fin N) (pat : Fin K → Bool) (acc : Fin (K + 1) ↪ Fin N)
    (hdisj : ∀ (i : Fin K) (s : Fin (K + 1)), inp i ≠ acc s) :
    (prefixMatchCircuit inp pat acc hdisj : TemplateCircuit q L w N).length ≤ 1 + K * 3 := by
  unfold prefixMatchCircuit
  rw [List.length_append]
  have h1 : ([TemplateStep.pauliX (acc 0)] : TemplateCircuit q L w N).length = 1 := rfl
  rw [h1]
  refine Nat.add_le_add_left (length_flatMap_finRange_le K 3 _ fun i => ?_) 1
  dsimp only [matchBitStep]
  cases pat i <;> simp

private lemma length_conj_rev_le {α : Type*} {b₁ b₂ : ℕ} {l₁ l₂ : List α}
    (h₁ : l₁.length ≤ b₁) (h₂ : l₂.length ≤ b₂) :
    (l₁ ++ l₂ ++ l₁.reverse).length ≤ 2 * b₁ + b₂ := by
  simp only [List.length_append, List.length_reverse]
  omega

private lemma length_conj_inv_le {q L w N b₁ b₂ : ℕ} {l₁ l₂ : TemplateCircuit q L w N}
    (h₁ : l₁.length ≤ b₁) (h₂ : l₂.length ≤ b₂) :
    (l₁ ++ l₂ ++ invertTemplateCircuit l₁).length ≤ 2 * b₁ + b₂ := by
  simp only [List.length_append, invertTemplateCircuit_length]
  omega

private lemma length_eqBitBlockCircuit_le {q L w N K : ℕ}
    (a b : Fin K → Fin N) (scr : Fin (2 * K + 1) ↪ Fin N) (outWire : Fin N)
    (ha_scr : ∀ i s, a i ≠ scr s) (hb_scr : ∀ i s, b i ≠ scr s)
    (ha_out : ∀ i, a i ≠ outWire) (hb_out : ∀ i, b i ≠ outWire)
    (hscr_out : ∀ s, scr s ≠ outWire) :
    (eqBitBlockCircuit a b scr outWire ha_scr hb_scr ha_out hb_out hscr_out :
      TemplateCircuit q L w N).length ≤ 12 * K + 3 := by
  unfold eqBitBlockCircuit
  dsimp only
  calc
    _ ≤ 2 * (K * 3 + (1 + K * 3)) + 1 :=
        length_conj_rev_le
          (by
            rw [List.length_append]
            exact Nat.add_le_add
              (length_flatMap_finRange_le K 3 _ fun _ => le_refl 3)
              (length_prefixMatchCircuit_le _ _ _ _))
          (le_refl 1)
    _ = 12 * K + 3 := by ring

private lemma length_oneHotCountCircuit_le {q L w N C : ℕ}
    (ind : Fin C → Fin N) (dp : (Fin (C + 1) × Fin (C + 1)) ↪ Fin N)
    (hdisj : ∀ (j : Fin C) (p : Fin (C + 1) × Fin (C + 1)), ind j ≠ dp p) :
    (oneHotCountCircuit ind dp hdisj : TemplateCircuit q L w N).length ≤
      1 + C * ((C + 1) * 4) := by
  unfold oneHotCountCircuit
  rw [List.length_append]
  have h0 : ([TemplateStep.pauliX (dp (0, 0))] : TemplateCircuit q L w N).length = 1 := rfl
  rw [h0]
  refine Nat.add_le_add_left (length_flatMap_finRange_le C ((C + 1) * 4) _ fun j => ?_) 1
  refine length_flatMap_finRange_le (C + 1) 4 _ fun m => ?_
  unfold oneHotCellStep
  dsimp only
  split_ifs <;> simp

private lemma length_dummyTrialCircuit_le {q L w N : ℕ} (oneW : Fin N)
    (blk : Fin (dummyTrialWidth q w L) ↪ Fin N) (hone : ∀ u, blk u ≠ oneW) :
    (dummyTrialCircuit oneW blk hone : TemplateCircuit q L w N).length ≤
      q * 2 + q * (1 + L) := by
  unfold dummyTrialCircuit
  rw [List.length_append]
  refine Nat.add_le_add
    (length_flatMap_finRange_le q 2 _ fun _ => le_refl 2)
    (length_flatMap_finRange_le q (1 + L) _ fun _ => ?_)
  simp

/-- Explicit `{+, *}`-polynomial upper bound on `(selectTemplate M q w L R T).length`. -/
def selectTemplatePolyBound (M q L R : ℕ) : ℕ :=
  let C := R * q + M
  let dedupComp :=
    R * (q * L) + M * L +
      C * (C * (12 * L + 3)) +
      C * (2 * (1 + C * 3) + 1) +
      (1 + C * ((C + 1) * 4)) +
      C * C
  2 + R * (q * 2 + q * (1 + L)) + (2 * dedupComp + C * (C * L))

lemma selectTemplatePolyBound_mono {M₁ M₂ q L₁ L₂ R₁ R₂ : ℕ}
    (hM : M₁ ≤ M₂) (hL : L₁ ≤ L₂) (hR : R₁ ≤ R₂) :
    selectTemplatePolyBound M₁ q L₁ R₁ ≤ selectTemplatePolyBound M₂ q L₂ R₂ := by
  unfold selectTemplatePolyBound
  dsimp only
  repeat first
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul
    | exact hM | exact hL | exact hR | exact le_refl _

theorem length_selectTemplate_le (M q w L R T : ℕ) :
    (selectTemplate M q w L R T).length ≤ selectTemplatePolyBound M q L R := by
  let C := dedupCandCount M q R
  let q' := compiledQueryCount M q R
  have hq'C : q' ≤ C := by
    have : q' ≤ M := Nat.min_le_right _ _
    dsimp [C, dedupCandCount]; omega
  have hprep : (dedupCandPrepCircuit M q w L R T).length ≤ R * (q * L) + M * L := by
    unfold dedupCandPrepCircuit
    rw [List.length_append]
    refine Nat.add_le_add
      (length_flatMap_finRange_le R (q * L) _ fun _ =>
        length_flatMap_finRange_le q L _ fun _ => by simp)
      (length_flatMap_finRange_le M L _ fun m => ?_)
    simpa using length_flatMap_finRange_le L 1 _ fun bit => by
      by_cases hb : (natToBitVec L m.val) bit <;> simp [hb]
  have hdup : (dedupDupPairCircuit M q w L R T).length ≤ C * (C * (12 * L + 3)) := by
    unfold dedupDupPairCircuit
    refine length_flatMap_finRange_le C (C * (12 * L + 3)) _ fun i =>
      length_flatMap_finRange_le C (12 * L + 3) _ fun j => ?_
    split_ifs
    · exact length_eqBitBlockCircuit_le _ _ _ _ _ _ _ _ _
    · simp
  have huniq : (dedupIsUniqueCircuit M q w L R T).length ≤ C * (2 * (1 + C * 3) + 1) := by
    unfold dedupIsUniqueCircuit
    refine length_flatMap_finRange_le C (2 * (1 + C * 3) + 1) _ fun i => ?_
    dsimp only
    exact length_conj_rev_le (length_prefixMatchCircuit_le _ _ _ _) (le_refl 1)
  have hpop : (dedupPopcountCircuit M q w L R T).length ≤ 1 + C * ((C + 1) * 4) :=
    length_oneHotCountCircuit_le _ _ _
  have hwm : (dedupWriteMatchCircuit M q w L R T).length ≤ C * C := by
    unfold dedupWriteMatchCircuit
    calc
      ((List.finRange C).flatMap _).length ≤ C * q' :=
        length_flatMap_finRange_le C q' _ fun _ => by simp [q']
      _ ≤ C * C := Nat.mul_le_mul_left C hq'C
  have hcopy : (dedupCopyCircuit M q w L R T).length ≤ C * (C * L) := by
    unfold dedupCopyCircuit
    calc
      ((List.finRange C).flatMap _).length ≤ C * (q' * L) :=
        length_flatMap_finRange_le C (q' * L) _ fun _ =>
          length_flatMap_finRange_le q' L _ fun _ => by simp
      _ ≤ C * (C * L) := Nat.mul_le_mul_left C (Nat.mul_le_mul_right L hq'C)
  have hcomp : (dedupComputeCircuit M q w L R T).length ≤
      R * (q * L) + M * L + C * (C * (12 * L + 3)) +
        C * (2 * (1 + C * 3) + 1) + (1 + C * ((C + 1) * 4)) + C * C := by
    unfold dedupComputeCircuit
    simp only [List.length_append]
    omega
  have hpad : (dedupPadCircuit M q w L R T).length ≤
      2 * (R * (q * L) + M * L + C * (C * (12 * L + 3)) +
        C * (2 * (1 + C * 3) + 1) + (1 + C * ((C + 1) * 4)) + C * C) + C * (C * L) := by
    unfold dedupPadCircuit
    exact length_conj_rev_le hcomp hcopy
  have hdum : ((List.finRange R).flatMap fun r =>
      dummyTrialCircuit (selOneWire M q w L R T) (selDummyBlockEmb M q w L R T r)
        (fun _ => by
          dsimp only [selDummyBlockEmb, Function.Embedding.coeFn_mk]
          exact mkBlockWire_ne_of_ge (by unfold offSelDummy; omega))).length ≤
      R * (q * 2 + q * (1 + L)) :=
    length_flatMap_finRange_le R _ _ fun _ => length_dummyTrialCircuit_le _ _ _
  unfold selectTemplate selectTemplatePolyBound
  dsimp only [C, dedupCandCount] at hpad ⊢
  simp only [List.length_append, List.length_singleton]
  omega

/-- Explicit `{+, *}`-polynomial upper bound on `(verifyTemplate M q w L R T).length`. -/
def verifyTemplatePolyBound (M q w L R T : ℕ) : ℕ :=
  let sched := T * (12 * (q * L) + 3) + (1 + T * ((T + 1) * 4)) + (T + 1) * T
  let route := q * (M * (2 * (12 * L + 3) + 3))
  let pathSim := q * (1 + L) + 1
  let rejPred := 2 * (12 * (q * L) + 3) + 3
  let reflRej := 2 * rejPred + 3
  let reflIn := 2 * (1 + (L + 1 + w + q * L) * 3) + 4
  let jordan := 2 * pathSim + reflRej + reflIn
  let recFlag := 2 * rejPred + 1
  let roundSim := 2 * sched + 2 * route + T * jordan + 2 * pathSim + recFlag
  let finOut := 2 * (1 + R * 3) + 1
  2 + R * (T * (q * 2 + q * (1 + L))) + R * roundSim + finOut

lemma verifyTemplatePolyBound_mono {M₁ M₂ q w₁ w₂ L₁ L₂ R₁ R₂ T₁ T₂ : ℕ}
    (hM : M₁ ≤ M₂) (hw : w₁ ≤ w₂) (hL : L₁ ≤ L₂) (hR : R₁ ≤ R₂) (hT : T₁ ≤ T₂) :
    verifyTemplatePolyBound M₁ q w₁ L₁ R₁ T₁ ≤ verifyTemplatePolyBound M₂ q w₂ L₂ R₂ T₂ := by
  unfold verifyTemplatePolyBound
  dsimp only
  repeat first
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul
    | exact hM | exact hw | exact hL | exact hR | exact hT | exact le_refl _

theorem length_verifyTemplate_le (M q w L R T : ℕ) :
    (verifyTemplate M q w L R T).length ≤ verifyTemplatePolyBound M q w L R T := by
  have hsched : ∀ r : Fin R, (estScheduleComputeCircuit M q w L R T r).length ≤
      T * (12 * (q * L) + 3) + (1 + T * ((T + 1) * 4)) + (T + 1) * T := by
    intro r
    unfold estScheduleComputeCircuit
    dsimp only
    rw [List.length_append, List.length_append]
    refine Nat.add_le_add
      (Nat.add_le_add
        (length_flatMap_finRange_le T (12 * (q * L) + 3) _ fun _ =>
          length_eqBitBlockCircuit_le _ _ _ _ _ _ _ _ _)
        (length_oneHotCountCircuit_le _ _ _))
      (length_flatMap_finRange_le (T + 1) T _ fun n => ?_)
    refine le_trans (length_flatMap_finRange_le T 1 _ fun k => ?_) (le_of_eq (Nat.mul_one T))
    split_ifs <;> simp
  have hroute : ∀ r : Fin R, (routeSwapCircuit M q w L R T r).length ≤
      q * (M * (2 * (12 * L + 3) + 3)) := by
    intro r
    unfold routeSwapCircuit
    refine length_flatMap_finRange_le q (M * (2 * (12 * L + 3) + 3)) _ fun s => ?_
    have hq'M : compiledQueryCount M q R ≤ M := Nat.min_le_right _ _
    calc
      _ ≤ compiledQueryCount M q R * (2 * (12 * L + 3) + 3) :=
        length_flatMap_finRange_le _ (2 * (12 * L + 3) + 3) _ fun a => by
          dsimp only
          exact length_conj_rev_le (length_eqBitBlockCircuit_le _ _ _ _ _ _ _ _ _) (le_refl 3)
      _ ≤ M * (2 * (12 * L + 3) + 3) := Nat.mul_le_mul_right _ hq'M
  have hps : ∀ (r : Fin R) ctrl hctrl,
      (ctrlPathSimCircuit M q w L R T r ctrl hctrl).length ≤ q * (1 + L) + 1 := by
    intro r ctrl hctrl
    unfold ctrlPathSimCircuit
    rw [List.length_append]
    refine Nat.add_le_add (length_flatMap_finRange_le q (1 + L) _ fun _ => by simp) (le_refl 1)
  have hrej : ∀ r : Fin R, (rejPredicateComputeCircuit M q w L R T r).length ≤
      2 * (12 * (q * L) + 3) + 3 := by
    intro r
    unfold rejPredicateComputeCircuit
    dsimp only
    exact length_conj_rev_le (length_eqBitBlockCircuit_le _ _ _ _ _ _ _ _ _) (le_refl 3)
  have hrrej : ∀ (r : Fin R) (k : Fin T), (ctrlReflRejCircuit M q w L R T r k).length ≤
      2 * (2 * (12 * (q * L) + 3) + 3) + 3 := by
    intro r k
    unfold ctrlReflRejCircuit
    dsimp only
    exact length_conj_rev_le (hrej r) (le_refl 3)
  have hrin : ∀ (r : Fin R) (k : Fin T), (ctrlReflInCircuit M q w L R T r k).length ≤
      2 * (1 + (L + 1 + w + q * L) * 3) + 4 := by
    intro r k
    unfold ctrlReflInCircuit
    dsimp only
    rw [List.length_append]
    exact le_trans
      (Nat.add_le_add
        (length_conj_rev_le (length_prefixMatchCircuit_le _ _ _ _) (le_refl 3))
        (le_refl 1))
      (by omega)
  have hjord : ∀ (r : Fin R) (k : Fin T), (ctrlJordanStepCircuit M q w L R T r k).length ≤
      2 * (q * (1 + L) + 1) + (2 * (2 * (12 * (q * L) + 3) + 3) + 3) +
        (2 * (1 + (L + 1 + w + q * L) * 3) + 4) := by
    intro r k
    unfold ctrlJordanStepCircuit
    dsimp only
    rw [List.length_append]
    exact Nat.add_le_add (length_conj_inv_le (hps r _ _) (hrrej r k)) (hrin r k)
  have hrec : ∀ r : Fin R, (recordRoundFlagCircuit M q w L R T r).length ≤
      2 * (2 * (12 * (q * L) + 3) + 3) + 1 := by
    intro r
    unfold recordRoundFlagCircuit
    dsimp only
    exact length_conj_rev_le (hrej r) (le_refl 1)
  have hround : ∀ r : Fin R, (roundSimCircuit M q w L R T r).length ≤
      2 * (T * (12 * (q * L) + 3) + (1 + T * ((T + 1) * 4)) + (T + 1) * T) +
        2 * (q * (M * (2 * (12 * L + 3) + 3))) +
        T * (2 * (q * (1 + L) + 1) + (2 * (2 * (12 * (q * L) + 3) + 3) + 3) +
          (2 * (1 + (L + 1 + w + q * L) * 3) + 4)) +
        2 * (q * (1 + L) + 1) +
        (2 * (2 * (12 * (q * L) + 3) + 3) + 1) := by
    intro r
    unfold roundSimCircuit
    simp only [List.length_append, List.length_reverse, invertTemplateCircuit_length]
    have h1 := hsched r
    have h2 := hroute r
    have h3 := length_flatMap_finRange_le T _ (fun k => ctrlJordanStepCircuit M q w L R T r k)
      (hjord r)
    have h4 := hps r (vWire M q w L R T (selOneWire M q w L R T))
      (fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offRoundSim offEstDummy offDedup offSelDummy; omega)).symm)
    have h5 := hrec r
    omega
  have hfout : (finalOutCircuit M q w L R T).length ≤ 2 * (1 + R * 3) + 1 := by
    unfold finalOutCircuit
    dsimp only
    exact length_conj_rev_le (length_prefixMatchCircuit_le _ _ _ _) (le_refl 1)
  have hest : ((List.finRange R).flatMap fun r =>
      (List.finRange T).flatMap fun j =>
        dummyTrialCircuit (vWire M q w L R T (selOneWire M q w L R T))
          (verEstDummyBlockEmb M q w L R T r j)
          (fun _ => by
            dsimp only [verEstDummyBlockEmb, Function.Embedding.coeFn_mk]
            exact vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
              unfold offEstDummy offDedup offSelDummy; omega)))).length ≤
      R * (T * (q * 2 + q * (1 + L))) :=
    length_flatMap_finRange_le R _ _ fun _ =>
      length_flatMap_finRange_le T _ _ fun _ => length_dummyTrialCircuit_le _ _ _
  have hallR := length_flatMap_finRange_le R _ (fun r => roundSimCircuit M q w L R T r) hround
  unfold verifyTemplate verifyTemplatePolyBound
  dsimp only
  simp only [List.length_append, List.length_singleton]
  omega

lemma compiledWorkspaceWidth_mono {M₁ M₂ q w₁ w₂ L₁ L₂ R₁ R₂ T₁ T₂ : ℕ}
    (hM : M₁ ≤ M₂) (hw : w₁ ≤ w₂) (hL : L₁ ≤ L₂) (hR : R₁ ≤ R₂) (hT : T₁ ≤ T₂) :
    compiledWorkspaceWidth M₁ q w₁ L₁ R₁ T₁ ≤ compiledWorkspaceWidth M₂ q w₂ L₂ R₂ T₂ := by
  have hq' : compiledQueryCount M₁ q R₁ ≤ compiledQueryCount M₂ q R₂ :=
    min_le_min (Nat.mul_le_mul_right q hR) hM
  unfold compiledWorkspaceWidth verifyScratchWidth dedupScratchWidth roundSimWidth dummyTrialWidth
    dedupCandCount
  repeat first
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul
    | exact hq' | exact hM | exact hw | exact hL | exact hR | exact hT | exact le_refl _

end TruthMines.PerfectCompletenessQPCP
end
