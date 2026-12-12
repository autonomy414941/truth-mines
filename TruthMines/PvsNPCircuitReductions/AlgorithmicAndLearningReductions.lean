import TruthMines.PvsNPCircuitReductions.TensorVolumeElementDistinctness

/-!
# Non-Weakening Algorithmic, Derandomization, and Learning Reductions over `B₂`

This module establishes Pillar 3 of `TruthMines.PvsNPCircuitReductions`: strictly non-weakening,
shared-DAG and zero/constant-overhead circuit reductions linking `NP` decision complexity,
self-reducible witness synthesis, `PromiseBPP`/`CAPP` derandomization, Goldberg–Juvekar–Kabanets
implicit total-consistency learning (`ECCC TR26-091` Lemma 60), and deterministic functional
implicit Partial-MCSP / CGL over the full binary basis `B₂`.

## Main Results
1. **Shared-DAG Subcircuit Embedding & Self-Reducible Decision-to-Witness Equivalence**
   (`embedSubcircuit`, `selfReducible_witness_from_prefix_deciders`,
   `witness_and_verifier_implies_decision_circuit`, `selfReducible_decision_iff_witness_circuit`):
   Embedding `m` prefix-extension deciders of size `≤ s` sequentially onto a single shared DAG
   synthesizes a valid `m`-bit `NP` witness in `≤ 1 + m * (s + 1)` gates (avoiding exponential
   tree expansion), and conversely any witness synthesizer of size `s_W` plus verifier of size
   `s_V` yields a decision circuit of size `s_W + m + s_V + 1`.
2. **Zero-Overhead Right-Input Currying & `CAPP` Derandomization Bridge**
   (`curryRightInput`, `capp_approximator_implies_promiseBpp_decision`):
   Exploiting the full 16-operation basis `B₂`, fixing the left `n`-bit input `u` of any
   `C : FullBinaryCircuit (n + r)` (`1 ≤ r`) yields a circuit `curryRightInput hr C u` over the
   `r` random bits with **zero extra gates** (`numGates = C.numGates`) and identical evaluation,
   transferring any `CAPP` circuit-acceptance-probability approximator directly to `PromiseBPP`.
3. **Deterministic `+ 4`-Gate Full-Support Learning `coNP`-Hardness & Exact Witness-Density Barrier**
   (`gjkTotalLabelerCircuit`, `gjkTotalLabeler_error_count_eq`,
   `gjkTotalLabeler_deterministic_coNP_reduction`, `gjkTotalLabeler_witnessDensity_barrier`):
   For any target `G : FullBinaryCircuit k` and `Circuit-SAT` instance `φ : FullBinaryCircuit m`,
   the deterministic `(G.numGates + φ.numGates + 4)`-gate labeler `(x, u, d) ↦ G(x) + φ(u) * d`
   achieves zero error on `{0, 1}^{k + m + 1}` if and only if `φ` is UNSAT, while its exact
   disagreement identity `2 * |UNSAT(φ)| * |{x : h(x) ≠ G(x)}| + 2^k * |SAT(φ)|` proves why
   achieving constant error gap `ε > 0` at `s ≥ |G|` forces SAT witness density `≥ 2 ε` (formally
   explaining why Goldberg–Juvekar–Kabanets Lemma 60 required Valiant–Vazirani `RP`-isolation).
4. **Deterministic Functional Implicit Partial-MCSP / CGL Dichotomy over `B₂`**
   (`orChainCircuit`, `functionalPartialMcsp_always_consistent`,
   `functionalPartialMcsp_deterministic_iff_unsat`):
   A deterministic sample family in `{0, 1}^{s + 2} × {0, 1}` that is **100% functionally
   consistent and `(s + 1)`-gate realizable for every `φ`**, yet admits a consistent
   `FullBinaryCircuit (s + 2)` of size `≤ s` if and only if `φ` is UNSAT (via the Pillar 1
   external-port capacity bound `card_activeInputs_le_numGates_succ`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PvsNPCircuitReductions

/-! ## Section A: Shared-DAG Subcircuit Embedding and Decision-to-Witness Equivalence -/

/-- Remaps wire `u : Fin (p + t)` of an embedded `p`-input subcircuit into `Fin (n + (base + t))`
by sending primary subcircuit inputs `u < p` to `wireMap u` and internal subcircuit gates `p + j`
to `n + base + j`. -/
def remapSubWire {n base p t : ℕ} (wireMap : Fin p → Fin (n + base))
    (u : Fin (p + t)) : Fin (n + (base + t)) :=
  if hu : u.val < p then
    ⟨(wireMap ⟨u.val, hu⟩).val, by
      have hlt := (wireMap ⟨u.val, hu⟩).isLt
      omega⟩
  else
    ⟨n + base + (u.val - p), by omega⟩

/-- Embeds all internal gates and output pin of `G : FullBinaryCircuit p` on top of
`C : FullBinaryCircuit n` along `wireMap : Fin p → Fin (n + C.numGates)` with zero extra gates
beyond `C.numGates + G.numGates`. -/
def embedSubcircuitBody {n p : ℕ} (C : FullBinaryCircuit n) (G : FullBinaryCircuit p)
    (wireMap : Fin p → Fin (n + C.numGates)) : FullBinaryCircuit n where
  numGates := C.numGates + G.numGates
  gates := fun idx =>
    if h : idx.val < C.numGates then
      C.gates ⟨idx.val, h⟩
    else
      let j : Fin G.numGates := ⟨idx.val - C.numGates, by omega⟩
      let g := G.gates j
      { op := g.op
        left := ⟨(remapSubWire wireMap g.left).val, by
          have hlt := (remapSubWire wireMap g.left).isLt
          dsimp [j] at hlt
          omega⟩
        right := ⟨(remapSubWire wireMap g.right).val, by
          have hlt := (remapSubWire wireMap g.right).isLt
          dsimp [j] at hlt
          omega⟩ }
  output :=
    match G.output with
    | OutputPin.constBit b => OutputPin.constBit b
    | OutputPin.wireLit u neg => OutputPin.wireLit (remapSubWire wireMap u) neg

@[simp] lemma embedSubcircuitBody_numGates {n p : ℕ} (C : FullBinaryCircuit n)
    (G : FullBinaryCircuit p) (wireMap : Fin p → Fin (n + C.numGates)) :
    (embedSubcircuitBody C G wireMap).numGates = C.numGates + G.numGates := rfl

lemma embedSubcircuitBody_gates_old {n p : ℕ} (C : FullBinaryCircuit n)
    (G : FullBinaryCircuit p) (wireMap : Fin p → Fin (n + C.numGates))
    {t : ℕ} (ht : t < C.numGates) (ht' : t < (embedSubcircuitBody C G wireMap).numGates) :
    (embedSubcircuitBody C G wireMap).gates ⟨t, ht'⟩ = C.gates ⟨t, ht⟩ := by
  dsimp [embedSubcircuitBody]
  simp [ht]

lemma embedSubcircuitBody_gates_new {n p : ℕ} (C : FullBinaryCircuit n)
    (G : FullBinaryCircuit p) (wireMap : Fin p → Fin (n + C.numGates))
    {t : ℕ} (ht : t < G.numGates)
    (ht' : C.numGates + t < (embedSubcircuitBody C G wireMap).numGates) :
    (embedSubcircuitBody C G wireMap).gates ⟨C.numGates + t, ht'⟩ =
      { op := (G.gates ⟨t, ht⟩).op
        left := remapSubWire wireMap (G.gates ⟨t, ht⟩).left
        right := remapSubWire wireMap (G.gates ⟨t, ht⟩).right } := by
  have hnot : ¬ (C.numGates + t < C.numGates) := by omega
  dsimp [embedSubcircuitBody]
  simp only [hnot, ↓reduceDIte]
  have hsub : (C.numGates + t) - C.numGates = t := Nat.add_sub_cancel_left _ _
  have hj : (⟨(C.numGates + t) - C.numGates, by omega⟩ : Fin G.numGates) = ⟨t, ht⟩ :=
    Fin.ext hsub
  simp
  refine ⟨congrArg (fun j : Fin G.numGates => (G.gates j).op) hj,
    Fin.ext (congrArg (fun j : Fin G.numGates => (remapSubWire wireMap (G.gates j).left).val) hj),
    Fin.ext (congrArg (fun j : Fin G.numGates => (remapSubWire wireMap (G.gates j).right).val) hj)⟩

lemma embedSubcircuitBody_prefix_old {n p : ℕ} (C : FullBinaryCircuit n)
    (G : FullBinaryCircuit p) (wireMap : Fin p → Fin (n + C.numGates))
    (x : Fin n → ZMod 2) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates) (w : Fin (n + t)),
      (embedSubcircuitBody C G wireMap).prefixEval x t
        (le_trans ht (Nat.le_add_right _ _)) w =
        C.prefixEval x t ht w
  | 0, _, _ => rfl
  | t + 1, ht, w => by
      dsimp only [FullBinaryCircuit.prefixEval]
      by_cases hw : w.val < n + t
      · simp only [hw, ↓reduceDIte]
        exact embedSubcircuitBody_prefix_old C G wireMap x t (Nat.le_of_succ_le ht) ⟨w.val, hw⟩
      · simp only [hw, ↓reduceDIte]
        rw [embedSubcircuitBody_gates_old C G wireMap ht
          (le_trans ht (Nat.le_add_right _ _))]
        rw [embedSubcircuitBody_prefix_old C G wireMap x t (Nat.le_of_succ_le ht)
            (C.gates ⟨t, ht⟩).left,
          embedSubcircuitBody_prefix_old C G wireMap x t (Nat.le_of_succ_le ht)
            (C.gates ⟨t, ht⟩).right]

lemma embedSubcircuitBody_wireEval_old {n p : ℕ} (C : FullBinaryCircuit n)
    (G : FullBinaryCircuit p) (wireMap : Fin p → Fin (n + C.numGates))
    (x : Fin n → ZMod 2) (w : Fin (n + C.numGates)) :
    (embedSubcircuitBody C G wireMap).wireEval x ⟨w.val, by simp; omega⟩ =
      C.wireEval x w := by
  let E := embedSubcircuitBody C G wireMap
  unfold FullBinaryCircuit.wireEval
  have hle : C.numGates ≤ E.numGates := Nat.le_add_right _ _
  rw [E.prefixEval_mono x hle le_rfl w]
  exact embedSubcircuitBody_prefix_old C G wireMap x C.numGates le_rfl w

lemma embedSubcircuitBody_prefix_sub {n p : ℕ} (C : FullBinaryCircuit n)
    (G : FullBinaryCircuit p) (wireMap : Fin p → Fin (n + C.numGates))
    (x : Fin n → ZMod 2) :
    ∀ (t : ℕ) (ht : t ≤ G.numGates) (u : Fin (p + t)),
      (embedSubcircuitBody C G wireMap).prefixEval x (C.numGates + t)
        (Nat.add_le_add_left ht _) (remapSubWire wireMap u) =
        G.prefixEval (fun j => C.wireEval x (wireMap j)) t ht u
  | 0, _, u => by
      have hu : u.val < p := by omega
      have hrem : remapSubWire wireMap u =
          ⟨(wireMap ⟨u.val, hu⟩).val, by have := (wireMap ⟨u.val, hu⟩).isLt; omega⟩ := by
        simp [remapSubWire, hu]
      rw [hrem]
      have h0 : C.numGates + 0 = C.numGates := Nat.add_zero _
      have heq := embedSubcircuitBody_prefix_old C G wireMap x C.numGates le_rfl (wireMap ⟨u.val, hu⟩)
      simpa [FullBinaryCircuit.prefixEval, FullBinaryCircuit.wireEval] using heq
  | t + 1, ht, u => by
      let E := embedSubcircuitBody C G wireMap
      have hstep : C.numGates + (t + 1) = (C.numGates + t) + 1 := by omega
      by_cases hu : u.val < p + t
      · have hrem_lt : (remapSubWire wireMap u).val < n + (C.numGates + t) := by
          unfold remapSubWire
          by_cases hup : u.val < p
          · simp only [hup, ↓reduceDIte]
            have hlt := (wireMap ⟨u.val, hup⟩).isLt
            omega
          · simp only [hup, ↓reduceDIte]
            omega
        have hrem_cast :
            (⟨(remapSubWire wireMap u).val, hrem_lt⟩ : Fin (n + (C.numGates + t))) =
              remapSubWire wireMap ⟨u.val, hu⟩ := by
          apply Fin.ext
          unfold remapSubWire
          by_cases hup : u.val < p <;> simp [hup]
        have hlhs :
            E.prefixEval x (C.numGates + (t + 1)) (Nat.add_le_add_left ht _)
              (remapSubWire wireMap u) =
            E.prefixEval x (C.numGates + t)
              (Nat.add_le_add_left (Nat.le_of_succ_le ht) _)
              (remapSubWire wireMap ⟨u.val, hu⟩) := by
          rw [← hrem_cast]
          exact E.prefixEval_mono x (by omega : C.numGates + t ≤ C.numGates + (t + 1))
            (Nat.add_le_add_left ht _) ⟨(remapSubWire wireMap u).val, hrem_lt⟩
        rw [hlhs]
        dsimp only [FullBinaryCircuit.prefixEval]
        simp only [hu, ↓reduceDIte]
        exact embedSubcircuitBody_prefix_sub C G wireMap x t (Nat.le_of_succ_le ht) ⟨u.val, hu⟩
      · have hu_eq : u.val = p + t := by omega
        have hnot_p : ¬ u.val < p := by omega
        have hrem_val : (remapSubWire wireMap u).val = n + (C.numGates + t) := by
          unfold remapSubWire
          simp only [hnot_p, ↓reduceDIte]
          omega
        have hnot_rem : ¬ (remapSubWire wireMap u).val < n + (C.numGates + t) := by
          rw [hrem_val]; exact Nat.lt_irrefl _
        let wTop := @remapSubWire n C.numGates p (t + 1) wireMap u
        change E.prefixEval x ((C.numGates + t) + 1) (by dsimp [E]; omega) wTop = _
        dsimp only [FullBinaryCircuit.prefixEval]
        have hnot_wTop : ¬ wTop.val < n + (C.numGates + t) := hnot_rem
        simp only [hnot_wTop, hu, ↓reduceDIte]
        rw [embedSubcircuitBody_gates_new C G wireMap ht (by dsimp [E]; omega)]
        dsimp only
        have hL_eq := embedSubcircuitBody_prefix_sub C G wireMap x t (Nat.le_of_succ_le ht)
          (G.gates ⟨t, ht⟩).left
        have hR_eq := embedSubcircuitBody_prefix_sub C G wireMap x t (Nat.le_of_succ_le ht)
          (G.gates ⟨t, ht⟩).right
        rw [hL_eq, hR_eq]

lemma embedSubcircuitBody_output {n p : ℕ} (C : FullBinaryCircuit n)
    (G : FullBinaryCircuit p) (wireMap : Fin p → Fin (n + C.numGates)) :
    (embedSubcircuitBody C G wireMap).output =
      match G.output with
      | OutputPin.constBit b => OutputPin.constBit b
      | OutputPin.wireLit u neg => OutputPin.wireLit (remapSubWire wireMap u) neg := rfl

lemma embedSubcircuitBody_eval {n p : ℕ} (C : FullBinaryCircuit n)
    (G : FullBinaryCircuit p) (wireMap : Fin p → Fin (n + C.numGates))
    (x : Fin n → ZMod 2) :
    (embedSubcircuitBody C G wireMap).eval x =
      G.eval (fun j => C.wireEval x (wireMap j)) := by
  unfold FullBinaryCircuit.eval
  rw [embedSubcircuitBody_output C G wireMap]
  cases hout : G.output with
  | constBit b => rfl
  | wireLit u neg =>
      dsimp only
      congr 1
      change (embedSubcircuitBody C G wireMap).prefixEval x (C.numGates + G.numGates)
        (Nat.add_le_add_left le_rfl _) (remapSubWire wireMap u) =
        G.prefixEval (fun j => C.wireEval x (wireMap j)) G.numGates le_rfl u
      exact embedSubcircuitBody_prefix_sub C G wireMap x G.numGates le_rfl u

lemma materializeOutputPin_eval_eq_top {n : ℕ} (C : FullBinaryCircuit n)
    (out : OutputPin (n + C.numGates)) (hn_pos : 1 ≤ n) (x : Fin n → ZMod 2) :
    (materializeOutputPin C out hn_pos).eval x =
      (materializeOutputPin C out hn_pos).wireEval x
        ⟨n + C.numGates, by cases out <;> simp [materializeOutputPin]⟩ := by
  cases out <;> simp [materializeOutputPin, appendTopGate, FullBinaryCircuit.eval]

/-- Embeds `G : FullBinaryCircuit p` on top of `C : FullBinaryCircuit n` (`1 ≤ n`) and
materializes `G`'s output as the top gate wire `n + C.numGates + G.numGates` using
`G.numGates + 1` additional gates. -/
def embedSubcircuit {n p : ℕ} (C : FullBinaryCircuit n) (G : FullBinaryCircuit p)
    (wireMap : Fin p → Fin (n + C.numGates)) (hn_pos : 1 ≤ n) : FullBinaryCircuit n :=
  let B := embedSubcircuitBody C G wireMap
  materializeOutputPin B B.output hn_pos

@[simp] lemma embedSubcircuit_numGates {n p : ℕ} (C : FullBinaryCircuit n)
    (G : FullBinaryCircuit p) (wireMap : Fin p → Fin (n + C.numGates)) (hn_pos : 1 ≤ n) :
    (embedSubcircuit C G wireMap hn_pos).numGates = C.numGates + G.numGates + 1 := by
  simp [embedSubcircuit]

lemma embedSubcircuit_spec {n p : ℕ} (C : FullBinaryCircuit n)
    (G : FullBinaryCircuit p) (wireMap : Fin p → Fin (n + C.numGates))
    (hn_pos : 1 ≤ n) (x : Fin n → ZMod 2) :
    let E := embedSubcircuit C G wireMap hn_pos
    E.numGates = C.numGates + G.numGates + 1 ∧
    (∀ w : Fin (n + C.numGates),
      E.wireEval x ⟨w.val, by simp [E]; omega⟩ = C.wireEval x w) ∧
    E.wireEval x ⟨n + C.numGates + G.numGates, by simp [E]; omega⟩ =
      G.eval (fun j => C.wireEval x (wireMap j)) ∧
    E.eval x = G.eval (fun j => C.wireEval x (wireMap j)) := by
  let B := embedSubcircuitBody C G wireMap
  rcases materializeOutputPin_spec B B.output hn_pos x with ⟨hg, hold_B, htop_B⟩
  have hB_eq : ({ numGates := B.numGates, gates := B.gates, output := B.output } : FullBinaryCircuit n) = B :=
    rfl
  rw [hB_eq, embedSubcircuitBody_eval C G wireMap x] at htop_B
  refine ⟨by simp [embedSubcircuit], fun w => ?_, ?_, ?_⟩
  · have h1 := hold_B ⟨w.val, by simp [B]; omega⟩
    have h2 := embedSubcircuitBody_wireEval_old C G wireMap x w
    exact h1.trans h2
  · have hidx :
        (⟨n + C.numGates + G.numGates, by simp [embedSubcircuit]; omega⟩ :
          Fin (n + (embedSubcircuit C G wireMap hn_pos).numGates)) =
        ⟨n + B.numGates, by simp [embedSubcircuit, B]⟩ :=
      Fin.ext (by simp [B, Nat.add_assoc])
    rw [hidx]
    exact htop_B
  · have hev_top :
        (embedSubcircuit C G wireMap hn_pos).eval x =
          (embedSubcircuit C G wireMap hn_pos).wireEval x
            ⟨n + B.numGates, by simp [embedSubcircuit, B]⟩ :=
      materializeOutputPin_eval_eq_top B B.output hn_pos x
    rw [hev_top]
    exact htop_B

/-- Appends one trailing bit `b : ZMod 2` to `pref : Fin k → ZMod 2`. -/
def snocZModVec {k : ℕ} (pref : Fin k → ZMod 2) (b : ZMod 2) : Fin (k + 1) → ZMod 2 :=
  fun j => if hj : j.val < k then pref ⟨j.val, hj⟩ else b

/-- Prefix-extension witness relation: `pref : Fin k → ZMod 2` (`k ≤ m`) extends to a full
valid `m`-bit witness `y : Fin m → ZMod 2` satisfying `R x y`. -/
def ExtendsToWitness {n m : ℕ} (R : (Fin n → ZMod 2) → (Fin m → ZMod 2) → Prop)
    (x : Fin n → ZMod 2) (k : ℕ) (hk : k ≤ m) (pref : Fin k → ZMod 2) : Prop :=
  ∃ y : Fin m → ZMod 2, (∀ j : Fin k, y ⟨j.val, by omega⟩ = pref j) ∧ R x y

lemma extendsToWitness_zero_iff {n m : ℕ}
    (R : (Fin n → ZMod 2) → (Fin m → ZMod 2) → Prop) (x : Fin n → ZMod 2)
    (pref : Fin 0 → ZMod 2) :
    ExtendsToWitness R x 0 (Nat.zero_le m) pref ↔ ∃ y : Fin m → ZMod 2, R x y := by
  unfold ExtendsToWitness
  constructor
  · rintro ⟨y, _, hy⟩; exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩; exact ⟨y, fun j => Fin.elim0 j, hy⟩

lemma extendsToWitness_full_iff {n m : ℕ}
    (R : (Fin n → ZMod 2) → (Fin m → ZMod 2) → Prop) (x : Fin n → ZMod 2)
    (pref : Fin m → ZMod 2) :
    ExtendsToWitness R x m le_rfl pref ↔ R x pref := by
  unfold ExtendsToWitness
  constructor
  · rintro ⟨y, hpref, hy⟩
    have heq : y = pref := funext fun j => hpref j
    rwa [← heq]
  · intro h; exact ⟨pref, fun _ => rfl, h⟩

lemma extendsToWitness_step_of_decider {n m k : ℕ}
    (R : (Fin n → ZMod 2) → (Fin m → ZMod 2) → Prop)
    (x : Fin n → ZMod 2) (hk : k + 1 ≤ m) (pref : Fin k → ZMod 2)
    (hext : ExtendsToWitness R x k (Nat.le_of_succ_le hk) pref)
    (b : ZMod 2)
    (hb_iff : b = 1 ↔ ExtendsToWitness R x (k + 1) hk (snocZModVec pref 1)) :
    ExtendsToWitness R x (k + 1) hk (snocZModVec pref b) := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · have hnot_one : ¬ ExtendsToWitness R x (k + 1) hk (snocZModVec pref 1) := by
      intro h1
      exact zero_ne_one (hb_iff.mpr h1)
    rcases hext with ⟨y, hy_pref, hyR⟩
    rcases zmod_two_eq_zero_or_one (y ⟨k, hk⟩) with hyk | hyk
    · refine ⟨y, fun j => ?_, hyR⟩
      unfold snocZModVec
      by_cases hj : j.val < k
      · simp [hj, hy_pref ⟨j.val, hj⟩]
      · have hjk : j.val = k := by omega
        have hfin : (⟨j.val, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext hjk
        simp [hj, hfin, hyk]
    · exfalso
      apply hnot_one
      refine ⟨y, fun j => ?_, hyR⟩
      unfold snocZModVec
      by_cases hj : j.val < k
      · simp [hj, hy_pref ⟨j.val, hj⟩]
      · have hjk : j.val = k := by omega
        have hfin : (⟨j.val, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext hjk
        simp [hj, hfin, hyk]
  · exact hb_iff.mp rfl

/-- **Shared-DAG Self-Reducible Decision-to-Witness Synthesis Theorem**:
Given prefix-extension decision circuits `D k : FullBinaryCircuit (n + (k.val + 1))` of size
`≤ s` for each `k : Fin m` (`1 ≤ n`), sequentially embedding `D 0, ..., D (m - 1)` onto a single
shared DAG synthesizes a multi-output witness circuit `W : MultiOutputBinaryCircuit n m` of total
size `W.numGates ≤ 1 + m * (s + 1)` that outputs a valid `R`-witness on every satisfiable input `x`. -/
theorem selfReducible_witness_from_prefix_deciders {n m s : ℕ} (hn_pos : 1 ≤ n)
    (R : (Fin n → ZMod 2) → (Fin m → ZMod 2) → Prop)
    (D : (k : Fin m) → FullBinaryCircuit (n + (k.val + 1)))
    (hsize : ∀ k : Fin m, (D k).numGates ≤ s)
    (hdec : ∀ (k : Fin m) (x : Fin n → ZMod 2) (pref : Fin k.val → ZMod 2) (b : ZMod 2),
      (D k).eval (appendZModVec x (snocZModVec pref b)) = 1 ↔
        ExtendsToWitness R x (k.val + 1) k.isLt (snocZModVec pref b)) :
    ∃ W : MultiOutputBinaryCircuit n m,
      W.numGates ≤ 1 + m * (s + 1) ∧
      ∀ x : Fin n → ZMod 2, (∃ y : Fin m → ZMod 2, R x y) → R x (W.evalOut x) := by
  let baseC : FullBinaryCircuit n :=
    { numGates := 1
      gates := fun _ =>
        { op := fun _ _ => 1
          left := ⟨0, by omega⟩
          right := ⟨0, by omega⟩ }
      output := OutputPin.wireLit ⟨n, by omega⟩ 0 }
  have hbase_one : ∀ x : Fin n → ZMod 2, baseC.wireEval x ⟨n, by dsimp [baseC]; omega⟩ = 1 := by
    intro x
    have hg := baseC.wireEval_gate x ⟨0, by dsimp [baseC]; omega⟩
    simpa [baseC] using hg
  have hbuild :
      ∀ (k : ℕ) (hk : k ≤ m),
        ∃ (Ck : FullBinaryCircuit n) (wOne : Fin (n + Ck.numGates))
          (witWires : Fin k → Fin (n + Ck.numGates)),
          Ck.numGates ≤ 1 + k * (s + 1) ∧
          (∀ x : Fin n → ZMod 2, Ck.wireEval x wOne = 1) ∧
          (∀ x : Fin n → ZMod 2,
            (∃ y : Fin m → ZMod 2, R x y) →
            ExtendsToWitness R x k hk (fun j => Ck.wireEval x (witWires j))) := by
    intro k
    induction k with
    | zero =>
        intro hk
        refine ⟨baseC, ⟨n, by dsimp [baseC]; omega⟩, fun j => Fin.elim0 j,
          by dsimp [baseC]; omega, hbase_one, fun x hex => ?_⟩
        exact (extendsToWitness_zero_iff R x _).mpr hex
    | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨Ck, wOne, witWires, hgk, hone_k, hext_k⟩
        let kFin : Fin m := ⟨k, hk⟩
        let wireMap : Fin (n + (k + 1)) → Fin (n + Ck.numGates) := fun u =>
          if hu : u.val < n then
            ⟨u.val, by omega⟩
          else if huk : u.val - n < k then
            witWires ⟨u.val - n, huk⟩
          else
            wOne
        let Cnext := embedSubcircuit Ck (D kFin) wireMap hn_pos
        let wOneNext : Fin (n + Cnext.numGates) :=
          ⟨wOne.val, by simp [Cnext]; omega⟩
        let wNew : Fin (n + Cnext.numGates) :=
          ⟨n + Ck.numGates + (D kFin).numGates, by simp [Cnext]; omega⟩
        let witNext : Fin (k + 1) → Fin (n + Cnext.numGates) := fun j =>
          if hj : j.val < k then
            ⟨(witWires ⟨j.val, hj⟩).val, by
              have hlt := (witWires ⟨j.val, hj⟩).isLt
              simp [Cnext]; omega⟩
          else
            wNew
        have hg_bound : Cnext.numGates ≤ 1 + (k + 1) * (s + 1) := by
          have hDk : (D kFin).numGates ≤ s := hsize kFin
          have hmul : (k + 1) * (s + 1) = k * (s + 1) + (s + 1) := by ring
          simp only [Cnext, embedSubcircuit_numGates]
          omega
        refine ⟨Cnext, wOneNext, witNext, hg_bound, fun x => ?_, fun x hex => ?_⟩
        · rcases embedSubcircuit_spec Ck (D kFin) wireMap hn_pos x with ⟨_, hold, _, _⟩
          rw [hold wOne]
          exact hone_k x
        · rcases embedSubcircuit_spec Ck (D kFin) wireMap hn_pos x with ⟨_, hold, htop, _⟩
          let pref : Fin k → ZMod 2 := fun j => Ck.wireEval x (witWires j)
          have hmap_eq :
              (fun u : Fin (n + (k + 1)) => Ck.wireEval x (wireMap u)) =
                appendZModVec x (snocZModVec pref 1) := by
            ext u
            dsimp only [wireMap, appendZModVec, snocZModVec]
            by_cases hu : u.val < n
            · simp only [hu, ↓reduceDIte]
              exact Ck.wireEval_input x ⟨u.val, hu⟩
            · simp only [hu, ↓reduceDIte]
              by_cases huk : u.val - n < k
              · simp [huk, pref]
              · simp [huk, hone_k x]
          have htop_eq :
              Cnext.wireEval x wNew =
                (D kFin).eval (appendZModVec x (snocZModVec pref 1)) := by
            dsimp only [wNew]
            rw [htop, hmap_eq]
          have hwit_eq :
              (fun j : Fin (k + 1) => Cnext.wireEval x (witNext j)) =
                snocZModVec pref (Cnext.wireEval x wNew) := by
            ext j
            dsimp only [witNext, snocZModVec, pref]
            by_cases hj : j.val < k
            · simp only [hj, ↓reduceDIte]
              exact hold (witWires ⟨j.val, hj⟩)
            · simp [hj]
          rw [hwit_eq]
          apply extendsToWitness_step_of_decider R x hk pref (hext_k x hex)
          rw [htop_eq]
          exact hdec kFin x pref 1
  rcases hbuild m le_rfl with ⟨Cm, _, witWires, hgm, _, hext_m⟩
  let W : MultiOutputBinaryCircuit n m :=
    { numGates := Cm.numGates
      gates := Cm.gates
      outputs := fun j => OutputPin.wireLit (witWires j) 0 }
  refine ⟨W, hgm, fun x hex => ?_⟩
  have hout_eq : W.evalOut x = fun j => Cm.wireEval x (witWires j) := by
    ext j
    unfold MultiOutputBinaryCircuit.evalOut FullBinaryCircuit.eval
    dsimp [W]
    have hw_same :
        ({ numGates := Cm.numGates, gates := Cm.gates,
           output := OutputPin.wireLit (witWires j) 0 } : FullBinaryCircuit n).wireEval x (witWires j) =
        Cm.wireEval x (witWires j) :=
      wireEval_mk_eq Cm _ x (witWires j)
    rw [hw_same, add_zero]
  rw [hout_eq]
  exact (extendsToWitness_full_iff R x _).mp (hext_m x hex)

/-- **Converse Witness-to-Decision Synthesis Theorem**:
Combining any `m`-output witness circuit `W : MultiOutputBinaryCircuit n m` (`1 ≤ n`) with any
verifier circuit `V : FullBinaryCircuit (n + m)` produces a single decision circuit
`C_dec : FullBinaryCircuit n` of size `W.numGates + m + V.numGates + 1` deciding `∃ y, R x y`. -/
theorem witness_and_verifier_implies_decision_circuit {n m : ℕ} (hn_pos : 1 ≤ n)
    (R : (Fin n → ZMod 2) → (Fin m → ZMod 2) → Prop)
    (W : MultiOutputBinaryCircuit n m)
    (hwit : ∀ x : Fin n → ZMod 2, (∃ y : Fin m → ZMod 2, R x y) → R x (W.evalOut x))
    (V : FullBinaryCircuit (n + m))
    (hver : ∀ (x : Fin n → ZMod 2) (y : Fin m → ZMod 2),
      V.eval (appendZModVec x y) = 1 ↔ R x y) :
    ∃ C_dec : FullBinaryCircuit n,
      C_dec.numGates = W.numGates + m + V.numGates + 1 ∧
      ∀ x : Fin n → ZMod 2, C_dec.eval x = 1 ↔ ∃ y : Fin m → ZMod 2, R x y := by
  let baseC : FullBinaryCircuit n :=
    { numGates := W.numGates
      gates := W.gates
      output := OutputPin.constBit 0 }
  have hmat :
      ∀ (k : ℕ) (hk_le : k ≤ m),
        ∃ (Ck : FullBinaryCircuit n) (hgk : Ck.numGates = W.numGates + k),
          ∀ x : Fin n → ZMod 2,
            (∀ w : Fin (n + W.numGates),
              Ck.wireEval x ⟨w.val, by omega⟩ = baseC.wireEval x w) ∧
            (∀ i : ℕ, (hi : i < k) →
              Ck.wireEval x ⟨n + W.numGates + i, by omega⟩ =
                W.evalOut x ⟨i, by omega⟩) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨baseC, by simp [baseC], fun _ => ⟨fun _ => rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩
    | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨Ck, hgk, hsemk⟩
        let outPin : OutputPin (n + Ck.numGates) :=
          match W.outputs ⟨k, hk⟩ with
          | OutputPin.constBit b => OutputPin.constBit b
          | OutputPin.wireLit w neg => OutputPin.wireLit ⟨w.val, by omega⟩ neg
        let Cnext := materializeOutputPin Ck outPin hn_pos
        have hg_next : Cnext.numGates = W.numGates + (k + 1) := by
          simp [Cnext, hgk, Nat.add_assoc]
        refine ⟨Cnext, hg_next, fun x => ?_⟩
        rcases materializeOutputPin_spec Ck outPin hn_pos x with ⟨_, hold_n, hnew_n⟩
        rcases hsemk x with ⟨hold_k, hprev_k⟩
        refine ⟨fun w => ?_, fun i hi => ?_⟩
        · have h1 := hold_n ⟨w.val, by omega⟩
          dsimp only [Cnext]
          rw [h1]
          exact hold_k w
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hik
          · have h1 := hold_n ⟨n + W.numGates + i, by omega⟩
            dsimp only [Cnext]
            rw [h1]
            exact hprev_k i hlt
          · subst hik
            have hidx : n + W.numGates + i = n + Ck.numGates := by omega
            have h1 :
                Cnext.wireEval x ⟨n + W.numGates + i, by omega⟩ =
                Cnext.wireEval x ⟨n + Ck.numGates, by simp [Cnext]⟩ := by
              congr 1; exact Fin.ext hidx
            rw [h1]
            dsimp only [Cnext] at hnew_n ⊢
            rw [hnew_n]
            unfold MultiOutputBinaryCircuit.evalOut FullBinaryCircuit.eval
            dsimp only [outPin]
            cases hout_k : W.outputs ⟨i, hk⟩ with
            | constBit b => rfl
            | wireLit w neg =>
                dsimp only
                rw [wireEval_mk_eq, hold_k w]
                exact (wireEval_mk_eq baseC (OutputPin.wireLit w neg) x w).symm ▸ rfl
  rcases hmat m le_rfl with ⟨Cm, hgm, hsem_m⟩
  let wireMap : Fin (n + m) → Fin (n + Cm.numGates) := fun u =>
    if hu : u.val < n then
      ⟨u.val, by omega⟩
    else
      ⟨n + W.numGates + (u.val - n), by omega⟩
  let C_dec := embedSubcircuit Cm V wireMap hn_pos
  refine ⟨C_dec, by simp [C_dec, hgm], fun x => ?_⟩
  rcases embedSubcircuit_spec Cm V wireMap hn_pos x with ⟨_, _, _, hev⟩
  rw [hev]
  have hmap_eq :
      (fun u : Fin (n + m) => Cm.wireEval x (wireMap u)) =
        appendZModVec x (W.evalOut x) := by
    ext u
    dsimp only [wireMap, appendZModVec]
    by_cases hu : u.val < n
    · simp only [hu, ↓reduceDIte]
      exact Cm.wireEval_input x ⟨u.val, hu⟩
    · simp only [hu, ↓reduceDIte]
      exact (hsem_m x).2 (u.val - n) (by omega)
  rw [hmap_eq, hver x (W.evalOut x)]
  constructor
  · intro hR; exact ⟨W.evalOut x, hR⟩
  · intro hex; exact hwit x hex

/-- **Non-Weakening Bidirectional Self-Reducible Decision-to-Witness Circuit Equivalence**:
For any relation `R` with an `s_V`-gate verifier circuit `V`, prefix-extension decision circuits of
size `≤ s` imply a shared-DAG witness synthesizer of size `≤ 1 + m * (s + 1)`, while any witness
synthesizer of size `≤ s_W` implies a single decision circuit of size `≤ s_W + m + s_V + 1`. -/
theorem selfReducible_decision_iff_witness_circuit {n m : ℕ} (hn_pos : 1 ≤ n)
    (R : (Fin n → ZMod 2) → (Fin m → ZMod 2) → Prop)
    (V : FullBinaryCircuit (n + m))
    (hver : ∀ (x : Fin n → ZMod 2) (y : Fin m → ZMod 2),
      V.eval (appendZModVec x y) = 1 ↔ R x y) :
    (∀ s : ℕ,
      (∃ D : (k : Fin m) → FullBinaryCircuit (n + (k.val + 1)),
        (∀ k : Fin m, (D k).numGates ≤ s) ∧
        ∀ (k : Fin m) (x : Fin n → ZMod 2) (pref : Fin k.val → ZMod 2) (b : ZMod 2),
          (D k).eval (appendZModVec x (snocZModVec pref b)) = 1 ↔
            ExtendsToWitness R x (k.val + 1) k.isLt (snocZModVec pref b)) →
      ∃ W : MultiOutputBinaryCircuit n m,
        W.numGates ≤ 1 + m * (s + 1) ∧
        ∀ x : Fin n → ZMod 2, (∃ y : Fin m → ZMod 2, R x y) → R x (W.evalOut x)) ∧
    (∀ sW : ℕ,
      (∃ W : MultiOutputBinaryCircuit n m,
        W.numGates ≤ sW ∧
        ∀ x : Fin n → ZMod 2, (∃ y : Fin m → ZMod 2, R x y) → R x (W.evalOut x)) →
      ∃ C_dec : FullBinaryCircuit n,
        C_dec.numGates ≤ sW + m + V.numGates + 1 ∧
        ∀ x : Fin n → ZMod 2, C_dec.eval x = 1 ↔ ∃ y : Fin m → ZMod 2, R x y) := by
  constructor
  · intro s ⟨D, hsize, hdec⟩
    exact selfReducible_witness_from_prefix_deciders hn_pos R D hsize hdec
  · intro sW ⟨W, hsW, hwit⟩
    rcases witness_and_verifier_implies_decision_circuit hn_pos R W hwit V hver with
      ⟨C_dec, hgates, hdec⟩
    exact ⟨C_dec, by omega, hdec⟩

/-! ## Section B: Zero-Overhead Right-Input Currying and `CAPP` Derandomization Bridge -/

/-- Specializes a gate `g : FullBinaryGate (n + r) k` (`1 ≤ r`) on fixed left primary input
`u : Fin n → ZMod 2` using the closure of the full 16-operation basis `B₂` under partial constant
specialization, introducing **zero** extra gates. -/
def curryLeftGate {n r k : ℕ} (hr : 1 ≤ r) (u : Fin n → ZMod 2)
    (g : FullBinaryGate (n + r) k) : FullBinaryGate r k :=
  if hL : g.left.val < n then
    if hR : g.right.val < n then
      { op := fun _ _ => g.op (u ⟨g.left.val, hL⟩) (u ⟨g.right.val, hR⟩)
        left := ⟨0, by omega⟩
        right := ⟨0, by omega⟩ }
    else
      { op := fun _ b => g.op (u ⟨g.left.val, hL⟩) b
        left := ⟨0, by omega⟩
        right := ⟨g.right.val - n, by have := g.right.isLt; omega⟩ }
  else
    if hR : g.right.val < n then
      { op := fun a _ => g.op a (u ⟨g.right.val, hR⟩)
        left := ⟨g.left.val - n, by have := g.left.isLt; omega⟩
        right := ⟨0, by omega⟩ }
    else
      { op := g.op
        left := ⟨g.left.val - n, by have := g.left.isLt; omega⟩
        right := ⟨g.right.val - n, by have := g.right.isLt; omega⟩ }

/-- Zero-overhead partial specialization of `C : FullBinaryCircuit (n + r)` (`1 ≤ r`) fixing its
first `n` input bits to `u : Fin n → ZMod 2` and leaving an `r`-input circuit of identical size
`C.numGates`. -/
def curryRightInput {n r : ℕ} (hr : 1 ≤ r) (C : FullBinaryCircuit (n + r))
    (u : Fin n → ZMod 2) : FullBinaryCircuit r where
  numGates := C.numGates
  gates := fun idx => curryLeftGate hr u (C.gates idx)
  output :=
    match C.output with
    | OutputPin.constBit b => OutputPin.constBit b
    | OutputPin.wireLit w neg =>
        if hw : w.val < n then
          OutputPin.constBit (u ⟨w.val, hw⟩ + neg)
        else
          OutputPin.wireLit ⟨w.val - n, by have := w.isLt; omega⟩ neg

@[simp] lemma curryRightInput_numGates {n r : ℕ} (hr : 1 ≤ r)
    (C : FullBinaryCircuit (n + r)) (u : Fin n → ZMod 2) :
    (curryRightInput hr C u).numGates = C.numGates := rfl

lemma curryRightInput_prefix_eq {n r : ℕ} (hr : 1 ≤ r)
    (C : FullBinaryCircuit (n + r)) (u : Fin n → ZMod 2) (z : Fin r → ZMod 2) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates) (w : Fin ((n + r) + t)),
      C.prefixEval (appendZModVec u z) t ht w =
        if hw : w.val < n then
          u ⟨w.val, hw⟩
        else
          (curryRightInput hr C u).prefixEval z t ht ⟨w.val - n, by have := w.isLt; omega⟩
  | 0, _, _ => rfl
  | t + 1, ht, w => by
      by_cases hw_prev : w.val < (n + r) + t
      · by_cases hwn : w.val < n
        · dsimp only [FullBinaryCircuit.prefixEval]
          simp only [hw_prev, hwn, ↓reduceDIte]
          rw [curryRightInput_prefix_eq hr C u z t (Nat.le_of_succ_le ht) ⟨w.val, hw_prev⟩]
          simp [hwn]
        · have hsub_lt : w.val - n < r + t := by omega
          dsimp only [FullBinaryCircuit.prefixEval]
          simp only [hw_prev, hwn, hsub_lt, ↓reduceDIte]
          rw [curryRightInput_prefix_eq hr C u z t (Nat.le_of_succ_le ht) ⟨w.val, hw_prev⟩]
          simp [hwn]
      · have hw_eq : w.val = (n + r) + t := by omega
        have hnot_n : ¬ w.val < n := by omega
        have hnot_sub : ¬ (w.val - n < r + t) := by omega
        dsimp only [FullBinaryCircuit.prefixEval]
        simp only [hw_prev, hnot_n, hnot_sub, ↓reduceDIte]
        let g := C.gates ⟨t, ht⟩
        rw [curryRightInput_prefix_eq hr C u z t (Nat.le_of_succ_le ht) g.left,
          curryRightInput_prefix_eq hr C u z t (Nat.le_of_succ_le ht) g.right]
        dsimp only [curryRightInput, curryLeftGate]
        by_cases hL : g.left.val < n <;> by_cases hR : g.right.val < n <;>
          simp [g, hL, hR]

lemma curryRightInput_output {n r : ℕ} (hr : 1 ≤ r)
    (C : FullBinaryCircuit (n + r)) (u : Fin n → ZMod 2) :
    (curryRightInput hr C u).output =
      match C.output with
      | OutputPin.constBit b => OutputPin.constBit b
      | OutputPin.wireLit w neg =>
          if hw : w.val < n then
            OutputPin.constBit (u ⟨w.val, hw⟩ + neg)
          else
            OutputPin.wireLit ⟨w.val - n, by simp; have := w.isLt; omega⟩ neg := rfl

/-- Exact evaluation preservation under zero-overhead right-input currying. -/
theorem curryRightInput_eval {n r : ℕ} (hr : 1 ≤ r)
    (C : FullBinaryCircuit (n + r)) (u : Fin n → ZMod 2) (z : Fin r → ZMod 2) :
    (curryRightInput hr C u).eval z = C.eval (appendZModVec u z) := by
  unfold FullBinaryCircuit.eval FullBinaryCircuit.wireEval
  rw [curryRightInput_output hr C u]
  cases hout : C.output with
  | constBit b => rfl
  | wireLit w neg =>
      dsimp only
      have hpref := curryRightInput_prefix_eq hr C u z C.numGates le_rfl w
      by_cases hw : w.val < n
      · simp [hw, hpref]
      · simp [hw, hpref]

/-- Number of accepting random seeds `z : Fin r → ZMod 2` of `D : FullBinaryCircuit r`. -/
def acceptCount {r : ℕ} (D : FullBinaryCircuit r) : ℕ :=
  (Finset.univ.filter fun z : Fin r → ZMod 2 => D.eval z = 1).card

/-- **Zero-Overhead `CAPP`-to-`PromiseBPP` Derandomization Bridge**:
For any randomized circuit `C : FullBinaryCircuit (n + r)` (`1 ≤ r`) deciding a promise problem
`(Yes, No)` with acceptance-count thresholds `low < high`, any `CAPP` distinguisher `Approx`
accurate on `r`-input circuits of size `≤ C.numGates` deterministically separates `Yes` from `No`
via `u ↦ Approx (curryRightInput hr C u)` with zero gate overhead. -/
theorem capp_approximator_implies_promiseBpp_decision {n r low high : ℕ}
    (hr : 1 ≤ r)
    (C : FullBinaryCircuit (n + r))
    (Yes No : Set (Fin n → ZMod 2))
    (hyes : ∀ u ∈ Yes,
      high ≤ (Finset.univ.filter fun z : Fin r → ZMod 2 => C.eval (appendZModVec u z) = 1).card)
    (hno : ∀ u ∈ No,
      (Finset.univ.filter fun z : Fin r → ZMod 2 => C.eval (appendZModVec u z) = 1).card ≤ low)
    (Approx : FullBinaryCircuit r → Bool)
    (happrox_yes : ∀ D : FullBinaryCircuit r, D.numGates ≤ C.numGates →
      high ≤ acceptCount D → Approx D = true)
    (happrox_no : ∀ D : FullBinaryCircuit r, D.numGates ≤ C.numGates →
      acceptCount D ≤ low → Approx D = false) :
    (∀ u ∈ Yes, (curryRightInput hr C u).numGates = C.numGates ∧
      Approx (curryRightInput hr C u) = true) ∧
    (∀ u ∈ No, (curryRightInput hr C u).numGates = C.numGates ∧
      Approx (curryRightInput hr C u) = false) := by
  have hcount_eq :
      ∀ u : Fin n → ZMod 2,
        acceptCount (curryRightInput hr C u) =
          (Finset.univ.filter fun z : Fin r → ZMod 2 => C.eval (appendZModVec u z) = 1).card := by
    intro u
    unfold acceptCount
    congr 1
    ext z
    simp [curryRightInput_eval hr C u z]
  constructor
  · intro u hu
    refine ⟨rfl, happrox_yes _ le_rfl ?_⟩
    rw [hcount_eq u]
    exact hyes u hu
  · intro u hu
    refine ⟨rfl, happrox_no _ le_rfl ?_⟩
    rw [hcount_eq u]
    exact hno u hu

/-! ## Section C: Deterministic Full-Support Learning `coNP`-Hardness and Witness-Density Barrier -/

/-- Packs `(x, u, d) ∈ (Fin k → ZMod 2) × (Fin m → ZMod 2) × ZMod 2` into
`Fin (k + m + 1) → ZMod 2`. -/
def packTripleVec {k m : ℕ} (x : Fin k → ZMod 2) (u : Fin m → ZMod 2) (d : ZMod 2) :
    Fin (k + m + 1) → ZMod 2 :=
  fun i =>
    if hx : i.val < k then
      x ⟨i.val, hx⟩
    else if hu : i.val - k < m then
      u ⟨i.val - k, hu⟩
    else
      d

/-- Extracts the primary feature vector `x : Fin k → ZMod 2` from `z : Fin (k + m + 1) → ZMod 2`. -/
def projFeatureVec {k m : ℕ} (z : Fin (k + m + 1) → ZMod 2) : Fin k → ZMod 2 :=
  fun i => z ⟨i.val, by omega⟩

/-- Extracts the SAT-candidate vector `u : Fin m → ZMod 2` from `z : Fin (k + m + 1) → ZMod 2`. -/
def projWitnessVec {k m : ℕ} (z : Fin (k + m + 1) → ZMod 2) : Fin m → ZMod 2 :=
  fun j => z ⟨k + j.val, by omega⟩

/-- Extracts the noise-mask bit `d : ZMod 2` from `z : Fin (k + m + 1) → ZMod 2`. -/
def projMaskBit {k m : ℕ} (z : Fin (k + m + 1) → ZMod 2) : ZMod 2 :=
  z ⟨k + m, by omega⟩

@[simp] lemma projFeatureVec_packTripleVec {k m : ℕ}
    (x : Fin k → ZMod 2) (u : Fin m → ZMod 2) (d : ZMod 2) :
    projFeatureVec (packTripleVec x u d) = x := by
  ext i
  simp [projFeatureVec, packTripleVec, i.isLt]

@[simp] lemma projWitnessVec_packTripleVec {k m : ℕ}
    (x : Fin k → ZMod 2) (u : Fin m → ZMod 2) (d : ZMod 2) :
    projWitnessVec (packTripleVec x u d) = u := by
  ext j
  have hnot_k : ¬ (k + j.val < k) := by omega
  have hsub : (k + j.val) - k = j.val := Nat.add_sub_cancel_left _ _
  dsimp [projWitnessVec, packTripleVec]
  simp [hnot_k, hsub, j.isLt]

@[simp] lemma projMaskBit_packTripleVec {k m : ℕ}
    (x : Fin k → ZMod 2) (u : Fin m → ZMod 2) (d : ZMod 2) :
    projMaskBit (packTripleVec x u d) = d := by
  have hnot_k : ¬ (k + m < k) := by omega
  dsimp [projMaskBit, packTripleVec]
  simp [hnot_k]

/-- Explicit equivalence `((Fin k → ZMod 2) × (Fin m → ZMod 2) × ZMod 2) ≃ (Fin (k + m + 1) → ZMod 2)`. -/
def tripleVecEquiv (k m : ℕ) :
    ((Fin k → ZMod 2) × (Fin m → ZMod 2) × ZMod 2) ≃ (Fin (k + m + 1) → ZMod 2) where
  toFun := fun ⟨x, u, d⟩ => packTripleVec x u d
  invFun := fun z => (projFeatureVec z, projWitnessVec z, projMaskBit z)
  left_inv := fun ⟨x, u, d⟩ => by simp
  right_inv := fun z => by
    ext i
    dsimp [packTripleVec, projFeatureVec, projWitnessVec, projMaskBit]
    by_cases hx : i.val < k
    · simp [hx]
    · by_cases hu : i.val - k < m
      · simp only [hx, hu, ↓reduceDIte]
        exact congrArg z (Fin.ext (by dsimp; omega))
      · simp only [hx, hu, ↓reduceDIte]
        have hi_lt := i.isLt
        exact congrArg z (Fin.ext (by dsimp; omega))

/-- Deterministic full-support total-consistency labeler circuit
`L_{G, φ} : FullBinaryCircuit (k + m + 1)` computing `(x, u, d) ↦ G.eval x + φ.eval u * d`
in `G.numGates + φ.numGates + 4` gates. -/
def gjkTotalLabelerCircuit {k m : ℕ} (G : FullBinaryCircuit k) (φ : FullBinaryCircuit m) :
    FullBinaryCircuit (k + m + 1) :=
  let hn_pos : 1 ≤ k + m + 1 := by omega
  let Cempty : FullBinaryCircuit (k + m + 1) :=
    { numGates := 0, gates := fun idx => Fin.elim0 idx, output := OutputPin.constBit 0 }
  let CG := embedSubcircuit Cempty G (fun i => ⟨i.val, by omega⟩) hn_pos
  let CPhi := embedSubcircuit CG φ (fun j => ⟨k + j.val, by simp [CG]; omega⟩) hn_pos
  let wPhi : Fin ((k + m + 1) + CPhi.numGates) :=
    ⟨(k + m + 1) + CG.numGates + φ.numGates, by simp [CPhi, CG]; omega⟩
  let wD : Fin ((k + m + 1) + CPhi.numGates) :=
    ⟨k + m, by simp [CPhi, CG]; omega⟩
  let CProd := appendTopGate CPhi (fun a b => a * b) wPhi wD
  let wG : Fin ((k + m + 1) + CProd.numGates) :=
    ⟨(k + m + 1) + G.numGates, by simp [CProd, CPhi, CG]; omega⟩
  let wP : Fin ((k + m + 1) + CProd.numGates) :=
    ⟨(k + m + 1) + CPhi.numGates, by simp [CProd]⟩
  appendTopGate CProd (fun a b => a + b) wG wP

@[simp] lemma gjkTotalLabelerCircuit_numGates {k m : ℕ}
    (G : FullBinaryCircuit k) (φ : FullBinaryCircuit m) :
    (gjkTotalLabelerCircuit G φ).numGates = G.numGates + φ.numGates + 4 := by
  unfold gjkTotalLabelerCircuit
  dsimp only
  rw [appendTopGate_numGates, appendTopGate_numGates,
    embedSubcircuit_numGates, embedSubcircuit_numGates]
  dsimp only
  omega

lemma gjkTotalLabelerCircuit_eval {k m : ℕ}
    (G : FullBinaryCircuit k) (φ : FullBinaryCircuit m)
    (z : Fin (k + m + 1) → ZMod 2) :
    (gjkTotalLabelerCircuit G φ).eval z =
      G.eval (projFeatureVec z) + φ.eval (projWitnessVec z) * projMaskBit z := by
  let hn_pos : 1 ≤ k + m + 1 := by omega
  let Cempty : FullBinaryCircuit (k + m + 1) :=
    { numGates := 0, gates := fun idx => Fin.elim0 idx, output := OutputPin.constBit 0 }
  let CG := embedSubcircuit Cempty G (fun i => ⟨i.val, by omega⟩) hn_pos
  let CPhi := embedSubcircuit CG φ (fun j => ⟨k + j.val, by simp [CG]; try omega⟩) hn_pos
  let wPhi : Fin ((k + m + 1) + CPhi.numGates) :=
    ⟨(k + m + 1) + CG.numGates + φ.numGates, by simp [CPhi, CG]; try omega⟩
  let wD : Fin ((k + m + 1) + CPhi.numGates) :=
    ⟨k + m, by simp [CPhi, CG]; try omega⟩
  let CProd := appendTopGate CPhi (fun a b => a * b) wPhi wD
  let wG : Fin ((k + m + 1) + CProd.numGates) :=
    ⟨(k + m + 1) + G.numGates, by simp [CProd, CPhi, CG]; try omega⟩
  let wP : Fin ((k + m + 1) + CProd.numGates) :=
    ⟨(k + m + 1) + CPhi.numGates, by simp [CProd]⟩
  change (appendTopGate CProd (fun a b => a + b) wG wP).eval z = _
  rw [appendTopGate_eval]
  have hwG_val : CProd.wireEval z wG = G.eval (projFeatureVec z) := by
    have h1 : CProd.wireEval z wG =
        CPhi.wireEval z ⟨(k + m + 1) + G.numGates, by simp [CPhi, CG]; try omega⟩ :=
      appendTopGate_wireEval_old CPhi _ _ _ z ⟨(k + m + 1) + G.numGates, by simp [CPhi, CG]; try omega⟩
    rcases embedSubcircuit_spec CG φ (fun j => ⟨k + j.val, by simp [CG]; try omega⟩) hn_pos z with
      ⟨_, holdPhi, _, _⟩
    have h2 := holdPhi ⟨(k + m + 1) + G.numGates, by simp [CG]⟩
    rcases embedSubcircuit_spec Cempty G (fun i => ⟨i.val, by omega⟩) hn_pos z with
      ⟨_, _, htopG, _⟩
    have hidxG :
        (⟨(k + m + 1) + G.numGates, by simp [CG]⟩ : Fin ((k + m + 1) + CG.numGates)) =
        ⟨(k + m + 1) + Cempty.numGates + G.numGates, by simp [CG, Cempty]⟩ :=
      Fin.ext (by simp [Cempty])
    have hmapG :
        (fun i : Fin k => Cempty.wireEval z ⟨i.val, by dsimp [Cempty]; omega⟩) = projFeatureVec z := by
      ext i
      exact Cempty.wireEval_input z ⟨i.val, by omega⟩
    rw [h1]
    dsimp only [CPhi] at h2 ⊢
    rw [h2, hidxG]
    dsimp only [CG] at htopG ⊢
    rw [htopG, hmapG]
  have hwP_val : CProd.wireEval z wP = φ.eval (projWitnessVec z) * projMaskBit z := by
    have hpe : CProd.wireEval z wP = CProd.eval z := by
      dsimp [CProd, appendTopGate, FullBinaryCircuit.eval, wP]; simp
    rw [hpe, appendTopGate_eval]
    rcases embedSubcircuit_spec CG φ (fun j => ⟨k + j.val, by simp [CG]; try omega⟩) hn_pos z with
      ⟨_, _, htopPhi, _⟩
    have hmapPhi :
        (fun j : Fin m => CG.wireEval z ⟨k + j.val, by simp [CG]; try omega⟩) = projWitnessVec z := by
      ext j
      exact CG.wireEval_input z ⟨k + j.val, by omega⟩
    have hphi_val : CPhi.wireEval z wPhi = φ.eval (projWitnessVec z) := by
      dsimp only [CPhi, wPhi] at htopPhi ⊢
      rw [htopPhi, hmapPhi]
    have hd_val : CPhi.wireEval z wD = projMaskBit z :=
      CPhi.wireEval_input z ⟨k + m, by omega⟩
    rw [hphi_val, hd_val]
  rw [hwG_val, hwP_val]

/-- **Exact Full-Support Disagreement Identity for `gjkTotalLabelerCircuit`**:
For every target circuit `G : FullBinaryCircuit k`, `Circuit-SAT` instance `φ : FullBinaryCircuit m`,
and hypothesis function `h : (Fin k → ZMod 2) → ZMod 2`, the exact number of inputs
`z : Fin (k + m + 1) → ZMod 2` on which `h (projFeatureVec z)` disagrees with
`(gjkTotalLabelerCircuit G φ).eval z` is
`2 * |{u : φ(u) = 0}| * |{x : h(x) ≠ G(x)}| + 2^k * |{u : φ(u) = 1}|`. -/
theorem gjkTotalLabeler_error_count_eq {k m : ℕ}
    (G : FullBinaryCircuit k) (φ : FullBinaryCircuit m)
    (h : (Fin k → ZMod 2) → ZMod 2) :
    (Finset.univ.filter fun z : Fin (k + m + 1) → ZMod 2 =>
        h (projFeatureVec z) ≠ (gjkTotalLabelerCircuit G φ).eval z).card =
      2 * (Finset.univ.filter fun u : Fin m → ZMod 2 => φ.eval u = 0).card *
          (Finset.univ.filter fun x : Fin k → ZMod 2 => h x ≠ G.eval x).card +
      (2 ^ k) * (Finset.univ.filter fun u : Fin m → ZMod 2 => φ.eval u = 1).card := by
  let P : Fin (k + m + 1) → ZMod 2 → Prop := fun _ _ => True
  have hsum_card :
      (Finset.univ.filter fun z : Fin (k + m + 1) → ZMod 2 =>
        h (projFeatureVec z) ≠ (gjkTotalLabelerCircuit G φ).eval z).card =
      ∑ z : Fin (k + m + 1) → ZMod 2,
        if h (projFeatureVec z) ≠ (gjkTotalLabelerCircuit G φ).eval z then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_card, ← Equiv.sum_comp (tripleVecEquiv k m)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hpoint :
      ∀ (x : Fin k → ZMod 2) (u : Fin m → ZMod 2) (d : ZMod 2),
        (if h (projFeatureVec ((tripleVecEquiv k m) (x, u, d))) ≠
            (gjkTotalLabelerCircuit G φ).eval ((tripleVecEquiv k m) (x, u, d))
         then (1 : ℕ) else 0) =
        if h x ≠ G.eval x + φ.eval u * d then 1 else 0 := by
    intro x u d
    simp only [tripleVecEquiv, Equiv.coe_fn_mk, gjkTotalLabelerCircuit_eval,
      projFeatureVec_packTripleVec, projWitnessVec_packTripleVec, projMaskBit_packTripleVec]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  have dinner :
      ∀ u : Fin m → ZMod 2,
        (∑ x : Fin k → ZMod 2, ∑ d : ZMod 2,
          if h x ≠ G.eval x + φ.eval u * d then (1 : ℕ) else 0) =
        if φ.eval u = 0 then
          2 * (Finset.univ.filter fun x : Fin k → ZMod 2 => h x ≠ G.eval x).card
        else
          2 ^ k := by
    intro u
    have hsum_zmod2 :
        ∀ f : ZMod 2 → ℕ, (∑ d : ZMod 2, f d) = f 0 + f 1 := by
      intro f
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
    rcases zmod_two_eq_zero_or_one (φ.eval u) with hu0 | hu1
    · simp only [hu0, ↓reduceIte, zero_mul, add_zero]
      simp_rw [hsum_zmod2]
      have htwo :
          (∑ x : Fin k → ZMod 2,
            ((if h x ≠ G.eval x then (1 : ℕ) else 0) +
             (if h x ≠ G.eval x then 1 else 0))) =
          2 * ∑ x : Fin k → ZMod 2, (if h x ≠ G.eval x then (1 : ℕ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by omega
      rw [htwo, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    · have hnot0 : φ.eval u ≠ 0 := by rw [hu1]; decide
      simp only [hnot0, ↓reduceIte]
      simp only [hu1, one_mul]
      simp_rw [hsum_zmod2, add_zero]
      have hone_each :
          ∀ x : Fin k → ZMod 2,
            (if h x ≠ G.eval x then (1 : ℕ) else 0) +
            (if h x ≠ G.eval x + 1 then 1 else 0) = 1 := by
        intro x
        rcases zmod_two_eq_zero_or_one (h x) with hh | hh <;>
          rcases zmod_two_eq_zero_or_one (G.eval x) with hg | hg <;>
          rw [hh, hg] <;> decide
      simp_rw [hone_each]
      simp [Fintype.card_pi]
  simp_rw [dinner]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  simp only [smul_eq_mul]
  have hpart :
      (Finset.univ.filter fun u : Fin m → ZMod 2 => ¬ φ.eval u = 0) =
      (Finset.univ.filter fun u : Fin m → ZMod 2 => φ.eval u = 1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod_two_eq_zero_or_one (φ.eval u) with hbit | hbit <;> simp [hbit]
  rw [hpart]
  ring

/-- **Unconditional Deterministic Many-One `coNP`-Hardness of Zero-Error Full-Support Learning**:
For every target circuit `G : FullBinaryCircuit k`, every size threshold `s ≥ G.numGates`, and
every `Circuit-SAT` instance `φ : FullBinaryCircuit m`, there exists a circuit
`H : FullBinaryCircuit k` of size `H.numGates ≤ s` achieving zero error against the deterministic
`(G.numGates + φ.numGates + 4)`-gate labeler `gjkTotalLabelerCircuit G φ` across `{0, 1}^{k + m + 1}`
**if and only if** `φ` is unsatisfiable (`∀ u, φ.eval u = 0`). -/
theorem gjkTotalLabeler_deterministic_coNP_reduction {k m s : ℕ}
    (G : FullBinaryCircuit k) (φ : FullBinaryCircuit m) (hs : G.numGates ≤ s) :
    (∃ H : FullBinaryCircuit k,
      H.numGates ≤ s ∧
      ∀ z : Fin (k + m + 1) → ZMod 2,
        H.eval (projFeatureVec z) = (gjkTotalLabelerCircuit G φ).eval z) ↔
    (∀ u : Fin m → ZMod 2, φ.eval u = 0) := by
  constructor
  · rintro ⟨H, _, hzero⟩ u
    have herr_empty :
        (Finset.univ.filter fun z : Fin (k + m + 1) → ZMod 2 =>
          H.eval (projFeatureVec z) ≠ (gjkTotalLabelerCircuit G φ).eval z) = ∅ := by
      ext z
      simp [hzero z]
    have hcard0 :
        (Finset.univ.filter fun z : Fin (k + m + 1) → ZMod 2 =>
          H.eval (projFeatureVec z) ≠ (gjkTotalLabelerCircuit G φ).eval z).card = 0 := by
      rw [herr_empty, Finset.card_empty]
    rw [gjkTotalLabeler_error_count_eq G φ H.eval] at hcard0
    have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hsat_zero : (Finset.univ.filter fun u' : Fin m → ZMod 2 => φ.eval u' = 1).card = 0 := by
      have hle : (2 ^ k) * (Finset.univ.filter fun u' : Fin m → ZMod 2 => φ.eval u' = 1).card ≤ 0 :=
        by omega
      have hmul0 : (2 ^ k) * (Finset.univ.filter fun u' : Fin m → ZMod 2 => φ.eval u' = 1).card = 0 :=
        Nat.eq_zero_of_le_zero hle
      exact (mul_eq_zero.mp hmul0).resolve_left (Nat.ne_of_gt hpow_pos)
    rcases zmod_two_eq_zero_or_one (φ.eval u) with hu0 | hu1
    · exact hu0
    · exfalso
      have hpos : 0 < (Finset.univ.filter fun u' : Fin m → ZMod 2 => φ.eval u' = 1).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1⟩⟩
      omega
  · intro hunsat
    refine ⟨G, hs, fun z => ?_⟩
    rw [gjkTotalLabelerCircuit_eval, hunsat (projWitnessVec z), zero_mul, add_zero]

/-- **Exact Witness-Density Sharpness Barrier for Constant-Gap Full-Support Learning**:
Across all hypotheses `h : (Fin k → ZMod 2) → ZMod 2` (regardless of circuit size), the minimum
possible disagreement count against `gjkTotalLabelerCircuit G φ` on `{0, 1}^{k + m + 1}` is
attained at `h = G.eval` and equals **exact** `2 ^ k * |{u : φ(u) = 1}|` out of `2 ^ (k + m + 1)`.
Consequently, an error threshold `E` separates `φ` from UNSAT at `s ≥ G.numGates` if and only if
`2 ^ k * |{u : φ(u) = 1}| > E` (proving formally why achieving constant fractional error gap
`ε > 0` requires SAT witness density `> 2 ε`, and why Goldberg–Juvekar–Kabanets `ECCC TR26-091`
Lemma 60 required randomized Valiant–Vazirani isolation when witness density can be `2^{-m}`). -/
theorem gjkTotalLabeler_witnessDensity_barrier {k m : ℕ}
    (G : FullBinaryCircuit k) (φ : FullBinaryCircuit m) :
    (Finset.univ.filter fun z : Fin (k + m + 1) → ZMod 2 =>
        G.eval (projFeatureVec z) ≠ (gjkTotalLabelerCircuit G φ).eval z).card =
      (2 ^ k) * (Finset.univ.filter fun u : Fin m → ZMod 2 => φ.eval u = 1).card ∧
    ∀ h : (Fin k → ZMod 2) → ZMod 2,
      (2 ^ k) * (Finset.univ.filter fun u : Fin m → ZMod 2 => φ.eval u = 1).card ≤
        (Finset.univ.filter fun z : Fin (k + m + 1) → ZMod 2 =>
          h (projFeatureVec z) ≠ (gjkTotalLabelerCircuit G φ).eval z).card := by
  constructor
  · rw [gjkTotalLabeler_error_count_eq G φ G.eval]
    have hemp : (Finset.univ.filter fun x : Fin k → ZMod 2 => G.eval x ≠ G.eval x) = ∅ := by
      ext x; simp
    rw [hemp, Finset.card_empty, mul_zero, zero_add]
  · intro h
    rw [gjkTotalLabeler_error_count_eq G φ h]
    omega

/-! ## Section D: Deterministic Functional Implicit Partial-MCSP / CGL Dichotomy over `B₂` -/

/-- Zero bit-vector `0 ∈ {0, 1}^n`. -/
def zeroBitVec (n : ℕ) : Fin n → ZMod 2 :=
  fun _ => 0

/-- Standard basis bit-vector `e_{idx} ∈ {0, 1}^n` (`1` at coordinate `idx`, `0` elsewhere). -/
def basisBitVec (n idx : ℕ) : Fin n → ZMod 2 :=
  fun j => if j.val = idx then 1 else 0

/-- Output wire index of `orChainCircuit n s hs`: primary input wire `0` when `s = 0`, and top
gate wire `n + k` when `s = k + 1`. -/
def orChainOutWire (n : ℕ) : (s : ℕ) → s + 1 ≤ n → Fin (n + s)
  | 0, hs => ⟨0, by omega⟩
  | k + 1, _ => ⟨n + k, by omega⟩

/-- Auxiliary sized construction of the `s`-gate fan-in-two OR-chain circuit over `n` inputs
(`s + 1 ≤ n`), carrying its exact gate count `C.numGates = s`. -/
def orChainCircuitAux (n : ℕ) : (s : ℕ) → (hs : s + 1 ≤ n) →
    { C : FullBinaryCircuit n // C.numGates = s }
  | 0, hs =>
      ⟨{ numGates := 0
         gates := fun idx => Fin.elim0 idx
         output := OutputPin.wireLit ⟨0, by omega⟩ 0 }, rfl⟩
  | k + 1, hs =>
      let prevSub := orChainCircuitAux n k (by omega)
      let prev := prevSub.1
      have hprev_g : prev.numGates = k := prevSub.2
      let wPrev : Fin (n + prev.numGates) :=
        ⟨(orChainOutWire n k (by omega)).val, by
          have hlt := (orChainOutWire n k (by omega)).isLt
          omega⟩
      let wNext : Fin (n + prev.numGates) := ⟨k + 1, by omega⟩
      ⟨appendTopGate prev (fun a b => a + b + a * b) wPrev wNext, by
        rw [appendTopGate_numGates, hprev_g]⟩
termination_by s => s

/-- Explicit `s`-gate fan-in-two OR-chain circuit over `n` inputs (`s + 1 ≤ n`) computing the
disjunction of the first `s + 1` input bits `x_0 ∨ x_1 ∨ ⋯ ∨ x_s`. -/
def orChainCircuit (n s : ℕ) (hs : s + 1 ≤ n) : FullBinaryCircuit n :=
  (orChainCircuitAux n s hs).1

@[simp] lemma orChainCircuit_numGates (n s : ℕ) (hs : s + 1 ≤ n) :
    (orChainCircuit n s hs).numGates = s :=
  (orChainCircuitAux n s hs).2

lemma orChainCircuit_zero (n : ℕ) (hs : 0 + 1 ≤ n) :
    orChainCircuit n 0 hs =
      { numGates := 0
        gates := fun idx => Fin.elim0 idx
        output := OutputPin.wireLit ⟨0, by omega⟩ 0 } := by
  unfold orChainCircuit orChainCircuitAux
  rfl

lemma orChainCircuit_succ (n k : ℕ) (hs : (k + 1) + 1 ≤ n) :
    orChainCircuit n (k + 1) hs =
      let prev := orChainCircuit n k (by omega)
      let wPrev : Fin (n + prev.numGates) :=
        ⟨(orChainOutWire n k (by omega)).val, by
          have hlt := (orChainOutWire n k (by omega)).isLt
          rw [orChainCircuit_numGates]; exact hlt⟩
      let wNext : Fin (n + prev.numGates) :=
        ⟨k + 1, by rw [orChainCircuit_numGates]; omega⟩
      appendTopGate prev (fun a b => a + b + a * b) wPrev wNext := by
  unfold orChainCircuit
  conv_lhs => unfold orChainCircuitAux

lemma eval_eq_wireEval_of_circuit_eq {n : ℕ} (C D : FullBinaryCircuit n)
    (hCD : C = D) (v : ℕ) (hvC : v < n + C.numGates) (hvD : v < n + D.numGates)
    (x : Fin n → ZMod 2)
    (hD : D.eval x = D.wireEval x ⟨v, hvD⟩) :
    C.eval x = C.wireEval x ⟨v, hvC⟩ := by
  subst hCD
  exact hD

lemma orChainCircuit_outWire_eval (n : ℕ) (x : Fin n → ZMod 2) :
    ∀ (s : ℕ) (hs : s + 1 ≤ n),
      (orChainCircuit n s hs).eval x =
        (orChainCircuit n s hs).wireEval x
          ⟨(orChainOutWire n s hs).val, by
            have hlt := (orChainOutWire n s hs).isLt
            rw [orChainCircuit_numGates]
            exact hlt⟩ ∧
      (orChainCircuit n s hs).eval x =
        if ∃ (i : ℕ) (hi : i < s + 1), x ⟨i, by omega⟩ = 1 then 1 else 0
  | 0, hs => by
      have hout_w :
          (orChainCircuit n 0 hs).eval x =
            (orChainCircuit n 0 hs).wireEval x ⟨0, by simp; omega⟩ := by
        refine eval_eq_wireEval_of_circuit_eq (orChainCircuit n 0 hs) _
          (orChainCircuit_zero n hs) 0 (by simp; omega) (by dsimp; omega) x ?_
        unfold FullBinaryCircuit.eval
        dsimp only
        rw [add_zero]
      refine ⟨hout_w, ?_⟩
      rw [hout_w, (orChainCircuit n 0 hs).wireEval_input x ⟨0, by omega⟩]
      have hex_iff :
          (∃ (i : ℕ) (hi : i < 1), x ⟨i, by omega⟩ = 1) ↔ x ⟨0, by omega⟩ = 1 := by
        constructor
        · rintro ⟨i, hi, hx⟩
          have hi0 : i = 0 := by omega
          subst hi0; exact hx
        · intro hx; exact ⟨0, by omega, hx⟩
      simp only [hex_iff]
      rcases zmod_two_eq_zero_or_one (x ⟨0, by omega⟩) with hbit | hbit <;> simp [hbit]
  | k + 1, hs => by
      let prev := orChainCircuit n k (by omega)
      rcases orChainCircuit_outWire_eval n x k (by omega) with ⟨hprev_out, hprev_sem⟩
      have hsucc := orChainCircuit_succ n k hs
      have hout_top :
          (orChainCircuit n (k + 1) hs).eval x =
            (orChainCircuit n (k + 1) hs).wireEval x
              ⟨n + k, by rw [orChainCircuit_numGates]; omega⟩ := by
        refine eval_eq_wireEval_of_circuit_eq (orChainCircuit n (k + 1) hs) _
          hsucc (n + k) (by rw [orChainCircuit_numGates]; omega)
          (by dsimp; rw [orChainCircuit_numGates]; omega) x ?_
        unfold FullBinaryCircuit.eval
        dsimp only [appendTopGate]
        rw [add_zero]
        congr 1
        apply Fin.ext
        dsimp
        rw [orChainCircuit_numGates]
      refine ⟨hout_top, ?_⟩
      rw [hsucc, appendTopGate_eval]
      have hw1 :
          prev.wireEval x
            ⟨(orChainOutWire n k (by omega)).val, by
              have hlt := (orChainOutWire n k (by omega)).isLt
              dsimp [prev]; rw [orChainCircuit_numGates]; exact hlt⟩ =
            prev.eval x := hprev_out.symm
      have hw2 :
          prev.wireEval x ⟨k + 1, by dsimp [prev]; rw [orChainCircuit_numGates]; omega⟩ =
            x ⟨k + 1, by omega⟩ :=
        prev.wireEval_input x ⟨k + 1, by omega⟩
      rw [hw1, hw2]
      dsimp only [prev] at hprev_sem ⊢
      rw [hprev_sem]
      have hex_split :
          (∃ (i : ℕ) (hi : i < (k + 1) + 1), x ⟨i, by omega⟩ = 1) ↔
            ((∃ (i : ℕ) (hi : i < k + 1), x ⟨i, by omega⟩ = 1) ∨ x ⟨k + 1, by omega⟩ = 1) := by
        constructor
        · rintro ⟨i, hi, hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hieq
          · exact Or.inl ⟨i, hlt, hx⟩
          · subst hieq; exact Or.inr hx
        · rintro (⟨i, hi, hx⟩ | hx)
          · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
          · exact ⟨k + 1, Nat.lt_succ_self _, hx⟩
      simp only [hex_split]
      by_cases hp : ∃ (i : ℕ) (hi : i < k + 1), x ⟨i, by omega⟩ = 1
      · simp only [hp, true_or, ↓reduceIte]
        rcases zmod_two_eq_zero_or_one (x ⟨k + 1, by omega⟩) with hx | hx <;> rw [hx] <;> decide
      · simp only [hp, false_or, ↓reduceIte]
        rcases zmod_two_eq_zero_or_one (x ⟨k + 1, by omega⟩) with hx | hx <;> rw [hx] <;> decide

/-- Deterministic sample point generator in `{0, 1}^{s + 2}` for implicit Partial-MCSP / CGL over
`B₂` given `φ : FullBinaryCircuit m` and size threshold `s`. -/
def partialMcspPoint (s : ℕ) {m : ℕ} (φ : FullBinaryCircuit m)
    (tag : Fin (s + 3)) (u : Fin m → ZMod 2) : Fin (s + 2) → ZMod 2 :=
  if tag.val = 0 then
    zeroBitVec (s + 2)
  else if tag.val ≤ s + 1 then
    basisBitVec (s + 2) (tag.val - 1)
  else if φ.eval u = 1 then
    basisBitVec (s + 2) (s + 1)
  else
    zeroBitVec (s + 2)

/-- Deterministic sample label generator in `{0, 1}` paired with `partialMcspPoint s φ`. -/
def partialMcspLabel (s : ℕ) {m : ℕ} (φ : FullBinaryCircuit m)
    (tag : Fin (s + 3)) (u : Fin m → ZMod 2) : ZMod 2 :=
  if tag.val = 0 then
    0
  else if tag.val ≤ s + 1 then
    1
  else
    φ.eval u

/-- **Universal Functional Consistency & `(s + 1)`-Gate Realizability of `partialMcsp` Samples**:
For **every** circuit `φ : FullBinaryCircuit m` (whether satisfiable or unsatisfiable), the
`(s + 1)`-gate circuit `orChainCircuit (s + 2) (s + 1) le_rfl` agrees with 100% of all generated
samples `(partialMcspPoint s φ tag u, partialMcspLabel s φ tag u)`, guaranteeing that the sample
family is always a collision-free partial Boolean function of circuit complexity `≤ s + 1`. -/
theorem functionalPartialMcsp_always_consistent (s : ℕ) {m : ℕ} (φ : FullBinaryCircuit m) :
    (orChainCircuit (s + 2) (s + 1) le_rfl).numGates = s + 1 ∧
    (∀ (tag : Fin (s + 3)) (u : Fin m → ZMod 2),
      (orChainCircuit (s + 2) (s + 1) le_rfl).eval (partialMcspPoint s φ tag u) =
        partialMcspLabel s φ tag u) ∧
    (∀ (tA tB : Fin (s + 3)) (uA uB : Fin m → ZMod 2),
      partialMcspPoint s φ tA uA = partialMcspPoint s φ tB uB →
        partialMcspLabel s φ tA uA = partialMcspLabel s φ tB uB) := by
  have hreal :
      ∀ (tag : Fin (s + 3)) (u : Fin m → ZMod 2),
        (orChainCircuit (s + 2) (s + 1) le_rfl).eval (partialMcspPoint s φ tag u) =
          partialMcspLabel s φ tag u := by
    intro tag u
    rw [(orChainCircuit_outWire_eval (s + 2) (partialMcspPoint s φ tag u) (s + 1) le_rfl).2]
    unfold partialMcspPoint partialMcspLabel
    by_cases ht0 : tag.val = 0
    · simp [ht0, zeroBitVec]
    · simp only [ht0, ↓reduceIte]
      by_cases htle : tag.val ≤ s + 1
      · simp only [htle, ↓reduceIte]
        have hex : ∃ (i : ℕ) (hi : i < (s + 1) + 1),
            basisBitVec (s + 2) (tag.val - 1) ⟨i, by omega⟩ = 1 :=
          ⟨tag.val - 1, by omega, by simp [basisBitVec]⟩
        split_ifs with hcond
        · rfl
        · exfalso; exact hcond hex
      · simp only [htle, ↓reduceIte]
        rcases zmod_two_eq_zero_or_one (φ.eval u) with hu0 | hu1
        · have hnot1 : (0 : ZMod 2) ≠ 1 := zero_ne_one
          simp [hu0, hnot1, zeroBitVec]
        · simp only [hu1, ↓reduceIte]
          have hex : ∃ (i : ℕ) (hi : i < (s + 1) + 1),
              basisBitVec (s + 2) (s + 1) ⟨i, by omega⟩ = 1 :=
            ⟨s + 1, by omega, by simp [basisBitVec]⟩
          split_ifs with hcond
          · rfl
          · exfalso; exact hcond hex
  refine ⟨orChainCircuit_numGates (s + 2) (s + 1) le_rfl, hreal, ?_⟩
  intro tA tB uA uB hpt
  rw [← hreal tA uA, ← hreal tB uB, hpt]

/-- **Deterministic Non-Weakening Implicit Partial-MCSP / CGL Dichotomy over `B₂`**:
For every circuit `φ : FullBinaryCircuit m` and every size threshold `s : ℕ`, there exists an
unrestricted `B₂` circuit `H : FullBinaryCircuit (s + 2)` of size `H.numGates ≤ s` consistent with
all deterministic samples `(partialMcspPoint s φ tag u, partialMcspLabel s φ tag u)` **if and only
if** `φ` is unsatisfiable (`∀ u, φ.eval u = 0`). -/
theorem functionalPartialMcsp_deterministic_iff_unsat (s : ℕ) {m : ℕ}
    (φ : FullBinaryCircuit m) :
    (∃ H : FullBinaryCircuit (s + 2),
      H.numGates ≤ s ∧
      ∀ (tag : Fin (s + 3)) (u : Fin m → ZMod 2),
        H.eval (partialMcspPoint s φ tag u) = partialMcspLabel s φ tag u) ↔
    (∀ u : Fin m → ZMod 2, φ.eval u = 0) := by
  constructor
  · rintro ⟨H, hH_gates, hH_cons⟩ u₀
    rcases zmod_two_eq_zero_or_one (φ.eval u₀) with hu0 | hu1
    · exact hu0
    · exfalso
      have hzero_val : H.eval (zeroBitVec (s + 2)) = 0 := by
        have h := hH_cons ⟨0, by omega⟩ u₀
        simpa [partialMcspPoint, partialMcspLabel] using h
      have hbasis_val : ∀ idx : Fin (s + 2), H.eval (basisBitVec (s + 2) idx.val) = 1 := by
        intro idx
        by_cases hlt : idx.val < s + 1
        · have h := hH_cons ⟨idx.val + 1, by omega⟩ u₀
          have hne0 : idx.val + 1 ≠ 0 := by omega
          have hle : idx.val + 1 ≤ s + 1 := by omega
          simpa [partialMcspPoint, partialMcspLabel, hne0, hle] using h
        · have heq : idx.val = s + 1 := by omega
          have h := hH_cons ⟨s + 2, by omega⟩ u₀
          have hne0 : s + 2 ≠ 0 := by omega
          have hnle : ¬ (s + 2 ≤ s + 1) := by omega
          rw [heq]
          simpa [partialMcspPoint, partialMcspLabel, hne0, hnle, hu1] using h
      have hall_act : H.activeInputs = Finset.univ := by
        ext idx
        simp only [Finset.mem_univ, iff_true]
        by_contra hnot_act
        have heq_ev : H.eval (zeroBitVec (s + 2)) = H.eval (basisBitVec (s + 2) idx.val) := by
          apply H.eval_eq_of_eq_on_activeInputs
          intro k hk_act
          have hkne : k.val ≠ idx.val := fun h => hnot_act (Fin.ext h ▸ hk_act)
          simp [zeroBitVec, basisBitVec, hkne]
        rw [hzero_val, hbasis_val idx] at heq_ev
        exact zero_ne_one heq_ev
      have hact_card : H.activeInputs.card = s + 2 := by
        rw [hall_act, Finset.card_univ, Fintype.card_fin]
      have hcap := H.card_activeInputs_le_numGates_succ
      omega
  · intro hunsat
    let H₀ := orChainCircuit (s + 2) s (Nat.le_succ (s + 1))
    refine ⟨H₀, le_of_eq (orChainCircuit_numGates (s + 2) s _), fun tag u => ?_⟩
    dsimp only [H₀]
    rw [(orChainCircuit_outWire_eval (s + 2) (partialMcspPoint s φ tag u) s
      (Nat.le_succ (s + 1))).2]
    unfold partialMcspPoint partialMcspLabel
    by_cases ht0 : tag.val = 0
    · simp [ht0, zeroBitVec]
    · simp only [ht0, ↓reduceIte]
      by_cases htle : tag.val ≤ s + 1
      · simp only [htle, ↓reduceIte]
        have hex : ∃ (i : ℕ) (hi : i < s + 1),
            basisBitVec (s + 2) (tag.val - 1) ⟨i, by omega⟩ = 1 :=
          ⟨tag.val - 1, by omega, by simp [basisBitVec]⟩
        split_ifs with hcond
        · rfl
        · exfalso; exact hcond hex
      · simp only [htle, ↓reduceIte, hunsat u]
        have hnot1 : (0 : ZMod 2) ≠ 1 := zero_ne_one
        simp [hnot1, zeroBitVec]

end TruthMines.PvsNPCircuitReductions
