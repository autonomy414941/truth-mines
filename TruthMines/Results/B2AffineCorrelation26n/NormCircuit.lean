module

public import TruthMines.Results.B2AffineCorrelation26n.AffineTilesAndHoeffding

/-!
# Normalized `B₂`-Circuit DAGs, Monotonicity (`Lemma 3AN.1`), and Affine Substitution

Self-contained DAG representation `B2Dag n` with stable gate identifiers (`id : ℕ`), topological
well-formedness (`B2Dag.WF`), pointwise `1`-variable potential `B2Dag.mu`, bridge
`ofFullBinaryCircuit` from `FullBinaryCircuit n`, equivalence-preserving local normalization rules
`(N1)`–`(N4)`, monotonicity (`Lemma 3AN.1`), and pure-affine variable substitution (`substAffine`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.B2AffineCorrelation26n

open scoped BigOperators
open TruthMines.Results.PvsNPCircuitReductions

lemma ite_pos_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs; rfl

lemma ite_neg_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs; rfl

lemma dite_pos_eq {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬ P → α) :
    (if hp : P then a hp else b hp) = a h := by
  split_ifs; rfl

lemma dite_neg_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (a : P → α) (b : ¬ P → α) :
    (if hp : P then a hp else b hp) = b h := by
  split_ifs; rfl

/-! ## Section 1: `B₂`-DAG Syntax, Semantics, Degrees, and Potential `μ` -/

/-- Reference to either a primary input variable `Fin n` or an internal gate by stable ID `ℕ`. -/
inductive BaseRef (n : ℕ) : Type
  | var (i : Fin n)
  | gate (gid : ℕ)
  deriving DecidableEq

/-- A circuit wire: either a fixed Boolean constant or a possibly negated reference literal. -/
inductive Wire (n : ℕ) : Type
  | const (b : ZMod 2)
  | lit (src : BaseRef n) (neg : ZMod 2)
  deriving DecidableEq

namespace Wire

/-- Shift a wire by an additive constant `c : ZMod 2`. -/
def addConst {n : ℕ} (w : Wire n) (c : ZMod 2) : Wire n :=
  match w with
  | .const b => .const (b + c)
  | .lit src neg => .lit src (neg + c)

/-- Number of times (`0` or `1`) this wire reads `r : BaseRef n`. -/
def reads {n : ℕ} (r : BaseRef n) : Wire n → ℕ
  | .const _ => 0
  | .lit src _ => if src = r then 1 else 0

/-- Whether all gate references in this wire belong to `defined : Finset ℕ`. -/
def Valid {n : ℕ} (defined : Finset ℕ) : Wire n → Prop
  | .const _ => True
  | .lit (.var _) _ => True
  | .lit (.gate gid) _ => gid ∈ defined

/-- Evaluate a wire in a base-reference environment `env : BaseRef n → ZMod 2`. -/
def evalEnv {n : ℕ} (env : BaseRef n → ZMod 2) : Wire n → ZMod 2
  | .const b => b
  | .lit src neg => env src + neg

/-- Replace references to `.gate targetId` in `u` with `w` (shifted by `u`'s negation bit). -/
def substGate {n : ℕ} (u : Wire n) (targetId : ℕ) (w : Wire n) : Wire n :=
  match u with
  | .const b => .const b
  | .lit (.var i) neg => .lit (.var i) neg
  | .lit (.gate gid) neg =>
      if gid = targetId then w.addConst neg else .lit (.gate gid) neg

/-- Replace references to `.var i` in `u` with `w` (shifted by `u`'s negation bit). -/
def substVar {n : ℕ} (u : Wire n) (i : Fin n) (w : Wire n) : Wire n :=
  match u with
  | .const b => .const b
  | .lit (.var j) neg =>
      if j = i then w.addConst neg else .lit (.var j) neg
  | .lit (.gate gid) neg => .lit (.gate gid) neg

lemma evalEnv_congr {n : ℕ} {env₁ env₂ : BaseRef n → ZMod 2} {defined : Finset ℕ}
    {w : Wire n} (hw : w.Valid defined)
    (hvars : ∀ i : Fin n, env₁ (.var i) = env₂ (.var i))
    (hgates : ∀ gid ∈ defined, env₁ (.gate gid) = env₂ (.gate gid)) :
    w.evalEnv env₁ = w.evalEnv env₂ := by
  cases w with
  | const _ => rfl
  | lit src neg =>
      dsimp [evalEnv]
      cases src with
      | var i => rw [hvars i]
      | gate gid => rw [hgates gid hw]

@[simp]
lemma evalEnv_addConst {n : ℕ} (env : BaseRef n → ZMod 2) (c : ZMod 2) (w : Wire n) :
    (w.addConst c).evalEnv env = w.evalEnv env + c := by
  cases w <;> simp [addConst, evalEnv, add_assoc]

@[simp]
lemma reads_addConst {n : ℕ} (r : BaseRef n) (c : ZMod 2) (w : Wire n) :
    (w.addConst c).reads r = w.reads r := by
  cases w <;> simp [addConst, reads]

lemma valid_addConst {n : ℕ} {defined : Finset ℕ} (c : ZMod 2) {w : Wire n}
    (hw : w.Valid defined) : (w.addConst c).Valid defined := by
  cases w with
  | const _ => trivial
  | lit src _ => cases src <;> exact hw

lemma valid_mono {n : ℕ} {d₁ d₂ : Finset ℕ} (hsub : d₁ ⊆ d₂) {w : Wire n}
    (hw : w.Valid d₁) : w.Valid d₂ := by
  cases w with
  | const _ => trivial
  | lit src _ =>
      cases src with
      | var _ => trivial
      | gate gid => exact hsub hw

lemma reads_le_one {n : ℕ} (r : BaseRef n) (w : Wire n) : w.reads r ≤ 1 := by
  cases w with
  | const _ => exact Nat.zero_le 1
  | lit src _ =>
      dsimp [reads]
      split_ifs <;> omega

lemma reads_gate_zero_of_valid {n : ℕ} {defined : Finset ℕ} {gid : ℕ}
    (hnot : gid ∉ defined) {w : Wire n} (hw : w.Valid defined) :
    w.reads (.gate gid) = 0 := by
  cases w with
  | const _ => rfl
  | lit src _ =>
      cases src with
      | var _ => rfl
      | gate gid' =>
          dsimp [reads]
          have hne : BaseRef.gate (n := n) gid' ≠ BaseRef.gate gid := by
            intro h; cases h; exact hnot hw
          simp [hne]

lemma substGate_eq_self_of_valid {n : ℕ} {defined : Finset ℕ} {targetId : ℕ}
    (hnot : targetId ∉ defined) (w : Wire n) {u : Wire n} (hu : u.Valid defined) :
    u.substGate targetId w = u := by
  cases u with
  | const _ => rfl
  | lit src neg =>
      cases src with
      | var _ => rfl
      | gate gid =>
          dsimp [substGate]
          have hne : gid ≠ targetId := fun h => hnot (h ▸ hu)
          simp [hne]

lemma valid_substGate {n : ℕ} {defined : Finset ℕ} {targetId : ℕ} {w u : Wire n}
    (hu : u.Valid defined) (hw : w.Valid (defined.erase targetId)) :
    (u.substGate targetId w).Valid (defined.erase targetId) := by
  cases u with
  | const _ => trivial
  | lit src neg =>
      cases src with
      | var _ => trivial
      | gate gid =>
          dsimp [substGate]
          by_cases h : gid = targetId
          · rw [ite_pos_eq h]
            exact valid_addConst neg hw
          · rw [ite_neg_eq h]
            exact Finset.mem_erase.mpr ⟨h, hu⟩

lemma reads_substGate {n : ℕ} (targetId : ℕ) (w u : Wire n) {r : BaseRef n}
    (hr : r ≠ .gate targetId) :
    (u.substGate targetId w).reads r = u.reads r + u.reads (.gate targetId) * w.reads r := by
  cases u with
  | const _ => simp [substGate, reads]
  | lit src neg =>
      cases src with
      | var i => simp [substGate, reads]
      | gate gid =>
          dsimp [substGate]
          by_cases h : gid = targetId
          · subst h
            have hne : (BaseRef.gate gid : BaseRef n) ≠ r := hr.symm
            rw [ite_pos_eq rfl, reads_addConst]
            simp [reads, hne]
          · have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate targetId := fun hc =>
              h (by cases hc; rfl)
            rw [ite_neg_eq h]; simp [reads, hne]

lemma evalEnv_substGate {n : ℕ} (env₁ env₂ : BaseRef n → ZMod 2) (targetId : ℕ)
    (w u : Wire n)
    (hother : ∀ r : BaseRef n, r ≠ .gate targetId → env₁ r = env₂ r)
    (htarget : w.evalEnv env₁ = env₂ (.gate targetId)) :
    (u.substGate targetId w).evalEnv env₁ = u.evalEnv env₂ := by
  cases u with
  | const _ => rfl
  | lit src neg =>
      cases src with
      | var i =>
          dsimp [substGate, evalEnv]
          rw [hother (.var i) (by simp)]
      | gate gid =>
          dsimp [substGate]
          by_cases h : gid = targetId
          · subst h
            rw [ite_pos_eq rfl, evalEnv_addConst, htarget]
            rfl
          · rw [ite_neg_eq h]
            dsimp [evalEnv]
            rw [hother (.gate gid) (fun hc => h (by cases hc; rfl))]

end Wire

/-- An internal fan-in-two Boolean gate over `B₂` with stable identifier `id : ℕ`. -/
structure GateNode (n : ℕ) where
  id : ℕ
  op : ZMod 2 → ZMod 2 → ZMod 2
  in1 : Wire n
  in2 : Wire n

namespace GateNode

/-- Number of input wires (`0`, `1`, or `2`) of gate `g` reading `r : BaseRef n`. -/
def reads {n : ℕ} (r : BaseRef n) (g : GateNode n) : ℕ :=
  g.in1.reads r + g.in2.reads r

/-- Evaluate gate `g` in a base-reference environment `env`. -/
def evalEnv {n : ℕ} (env : BaseRef n → ZMod 2) (g : GateNode n) : ZMod 2 :=
  g.op (g.in1.evalEnv env) (g.in2.evalEnv env)

/-- Validity of `g`'s two inputs with respect to a set `defined` of earlier gate IDs. -/
def InputsValid {n : ℕ} (defined : Finset ℕ) (g : GateNode n) : Prop :=
  g.in1.Valid defined ∧ g.in2.Valid defined

/-- Substitute `.gate targetId ↦ w` into `g`'s two inputs. -/
def substGate {n : ℕ} (g : GateNode n) (targetId : ℕ) (w : Wire n) : GateNode n :=
  { g with
    in1 := g.in1.substGate targetId w
    in2 := g.in2.substGate targetId w }

lemma inputsValid_mono {n : ℕ} {d₁ d₂ : Finset ℕ} (hsub : d₁ ⊆ d₂) {g : GateNode n}
    (hg : g.InputsValid d₁) : g.InputsValid d₂ :=
  ⟨Wire.valid_mono hsub hg.1, Wire.valid_mono hsub hg.2⟩

lemma reads_gate_zero_of_valid {n : ℕ} {defined : Finset ℕ} {gid : ℕ}
    (hnot : gid ∉ defined) {g : GateNode n} (hg : g.InputsValid defined) :
    g.reads (.gate gid) = 0 := by
  unfold reads
  rw [Wire.reads_gate_zero_of_valid hnot hg.1, Wire.reads_gate_zero_of_valid hnot hg.2]

lemma reads_substGate {n : ℕ} (g : GateNode n) (targetId : ℕ) (w : Wire n) {r : BaseRef n}
    (hr : r ≠ .gate targetId) :
    (g.substGate targetId w).reads r =
      g.reads r + g.reads (.gate targetId) * w.reads r := by
  unfold substGate reads
  dsimp
  rw [Wire.reads_substGate targetId w g.in1 hr, Wire.reads_substGate targetId w g.in2 hr]
  ring

end GateNode

/-- Set of gate IDs appearing in a gate list `gs`. -/
def gateIds {n : ℕ} (gs : List (GateNode n)) : Finset ℕ :=
  (gs.map GateNode.id).toFinset

@[simp]
lemma gateIds_nil {n : ℕ} : gateIds ([] : List (GateNode n)) = ∅ := rfl

@[simp]
lemma gateIds_cons {n : ℕ} (g : GateNode n) (rest : List (GateNode n)) :
    gateIds (g :: rest) = insert g.id (gateIds rest) := by
  simp [gateIds]

lemma mem_gateIds_iff {n : ℕ} {gs : List (GateNode n)} {gid : ℕ} :
    gid ∈ gateIds gs ↔ ∃ g ∈ gs, g.id = gid := by
  simp [gateIds]

/-- Bottom-up topological well-formedness of a gate list (`g :: rest` has `g` reading `rest`,
with unique gate IDs). -/
def GatesWF {n : ℕ} : List (GateNode n) → Prop
  | [] => True
  | g :: rest => g.id ∉ gateIds rest ∧ g.InputsValid (gateIds rest) ∧ GatesWF rest

lemma card_gateIds_of_wf {n : ℕ} {gs : List (GateNode n)} (hwf : GatesWF gs) :
    (gateIds gs).card = gs.length := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      obtain ⟨hnot, _, hrest⟩ := hwf
      rw [gateIds_cons, Finset.card_insert_of_notMem hnot, ih hrest, List.length_cons]

lemma nodup_map_id_of_wf {n : ℕ} {gs : List (GateNode n)} (hwf : GatesWF gs) :
    (gs.map GateNode.id).Nodup := by
  induction gs with
  | nil => exact List.nodup_nil
  | cons g rest ih =>
      obtain ⟨hnot, _, hrest⟩ := hwf
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hrest⟩
      intro hmem
      exact hnot (List.mem_toFinset.mpr hmem)

lemma eq_of_mem_of_id_eq {n : ℕ} {gs : List (GateNode n)} (hwf : GatesWF gs)
    {g₁ g₂ : GateNode n} (h₁ : g₁ ∈ gs) (h₂ : g₂ ∈ gs) (hid : g₁.id = g₂.id) :
    g₁ = g₂ := by
  induction gs with
  | nil => nomatch h₁
  | cons g rest ih =>
      obtain ⟨hnot, _, hrest⟩ := hwf
      rcases List.mem_cons.mp h₁ with rfl | hm₁ <;>
        rcases List.mem_cons.mp h₂ with rfl | hm₂
      · rfl
      · exfalso
        exact hnot (mem_gateIds_iff.mpr ⟨g₂, hm₂, hid.symm⟩)
      · exfalso
        exact hnot (mem_gateIds_iff.mpr ⟨g₁, hm₁, hid⟩)
      · exact ih hrest hm₁ hm₂

/-- Unrestricted-fan-out `B₂`-circuit DAG on `n` primary variables. -/
structure B2Dag (n : ℕ) where
  gates : List (GateNode n)
  out : Wire n

namespace B2Dag

/-- Full DAG well-formedness. -/
def WF {n : ℕ} (C : B2Dag n) : Prop :=
  GatesWF C.gates ∧ C.out.Valid (gateIds C.gates)

/-- Base-reference evaluation environment produced by `gs : List (GateNode n)` on `x`. -/
def evalBase {n : ℕ} (x : Fin n → ZMod 2) : List (GateNode n) → BaseRef n → ZMod 2
  | [], .var i => x i
  | [], .gate _ => 0
  | g :: rest, r =>
      let env := evalBase x rest
      if r = .gate g.id then g.evalEnv env else env r

@[simp]
lemma evalBase_var {n : ℕ} (x : Fin n → ZMod 2) (gs : List (GateNode n)) (i : Fin n) :
    evalBase x gs (.var i) = x i := by
  induction gs with
  | nil => rfl
  | cons g rest ih => simp [evalBase, ih]

lemma evalBase_not_mem {n : ℕ} (x : Fin n → ZMod 2) {gs : List (GateNode n)} {gid : ℕ}
    (hnot : gid ∉ gateIds gs) :
    evalBase x gs (.gate gid) = 0 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      simp only [gateIds_cons, Finset.mem_insert, not_or] at hnot
      have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate g.id := by
        intro h; cases h; exact hnot.1 rfl
      simp [evalBase, hne, ih hnot.2]

lemma inputsValid_of_mem_wf {n : ℕ} {gs : List (GateNode n)} (hwf : GatesWF gs)
    {g : GateNode n} (hg : g ∈ gs) :
    g.InputsValid (gateIds gs) := by
  induction gs with
  | nil => nomatch hg
  | cons g₀ rest ih =>
      obtain ⟨_, hval, hrest⟩ := hwf
      rcases List.mem_cons.mp hg with h_eq | hmem
      · rw [h_eq]
        exact GateNode.inputsValid_mono (by simp) hval
      · exact GateNode.inputsValid_mono (by simp) (ih hrest hmem)

lemma evalBase_eq_of_mem {n : ℕ} (x : Fin n → ZMod 2) {gs : List (GateNode n)}
    (hwf : GatesWF gs) {g : GateNode n} (hg : g ∈ gs) :
    evalBase x gs (.gate g.id) = g.evalEnv (evalBase x gs) := by
  induction gs with
  | nil => nomatch hg
  | cons g₀ rest ih =>
      obtain ⟨hnot, hval, hrest⟩ := hwf
      rcases List.mem_cons.mp hg with h_eq | hmem
      · rw [h_eq]
        simp only [evalBase, ↓reduceIte]
        unfold GateNode.evalEnv
        congr 1
        · refine Wire.evalEnv_congr hval.1 (fun _ => by simp) fun gid hgid => ?_
          have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate g₀.id := by
            intro h; cases h; exact hnot hgid
          simp [hne]
        · refine Wire.evalEnv_congr hval.2 (fun _ => by simp) fun gid hgid => ?_
          have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate g₀.id := by
            intro h; cases h; exact hnot hgid
          simp [hne]
      · have hne_id : g.id ≠ g₀.id := fun h => hnot (mem_gateIds_iff.mpr ⟨g, hmem, h⟩)
        have hne : (BaseRef.gate g.id : BaseRef n) ≠ .gate g₀.id := fun h =>
          hne_id (by injection h)
        have hg_sub : g.InputsValid (gateIds rest) := inputsValid_of_mem_wf hrest hmem
        simp only [evalBase, hne, ↓reduceIte]
        rw [ih hrest hmem]
        unfold GateNode.evalEnv
        congr 1
        · refine Wire.evalEnv_congr hg_sub.1 (fun _ => by simp) fun gid hgid => ?_
          have hne' : (BaseRef.gate gid : BaseRef n) ≠ .gate g₀.id := by
            intro h; cases h; exact hnot hgid
          simp [hne']
        · refine Wire.evalEnv_congr hg_sub.2 (fun _ => by simp) fun gid hgid => ?_
          have hne' : (BaseRef.gate gid : BaseRef n) ≠ .gate g₀.id := by
            intro h; cases h; exact hnot hgid
          simp [hne']

/-- Boolean value computed by `C : B2Dag n` at `x : Fin n → ZMod 2`. -/
def eval {n : ℕ} (C : B2Dag n) (x : Fin n → ZMod 2) : ZMod 2 :=
  C.out.evalEnv (evalBase x C.gates)

/-- Internal out-degree of `r : BaseRef n` (total gate-input wires in `C.gates` reading `r`). -/
def outdeg {n : ℕ} (C : B2Dag n) (r : BaseRef n) : ℕ :=
  (C.gates.map (GateNode.reads r)).sum

/-- Internal out-degree of primary variable `v : Fin n`. -/
def varDeg {n : ℕ} (C : B2Dag n) (v : Fin n) : ℕ :=
  C.outdeg (.var v)

/-- Syntactically referenced primary variables (`C.gates` or `C.out`). -/
def usedVars {n : ℕ} (C : B2Dag n) : Finset (Fin n) :=
  Finset.univ.filter fun v => 1 ≤ C.varDeg v + C.out.reads (.var v)

/-- Active primary variables feeding at least one internal gate (`i(C)`). -/
def activeGateVars {n : ℕ} (C : B2Dag n) : Finset (Fin n) :=
  Finset.univ.filter fun v => 1 ≤ C.varDeg v

/-- `1`-variables feeding exactly one internal-gate wire (`i₁(C)`). -/
def oneVars {n : ℕ} (C : B2Dag n) : Finset (Fin n) :=
  Finset.univ.filter fun v => C.varDeg v = 1

/-- Whether `C` has at least one internal gate (`s(C) ≥ 1`). -/
def isNontrivial {n : ℕ} (C : B2Dag n) : Bool :=
  !C.gates.isEmpty

lemma isNontrivial_iff {n : ℕ} (C : B2Dag n) :
    C.isNontrivial = true ↔ C.gates ≠ [] := by
  unfold isNontrivial
  cases h : C.gates <;> simp

/-- Pointwise variable contribution to `μ(C) = s(C) + 6 i(C) - (1/5) i₁(C)`. -/
noncomputable def varWeight : ℕ → ℝ
  | 0 => 0
  | 1 => (29 : ℝ) / 5
  | _ + 2 => 6

lemma varWeight_nonneg (d : ℕ) : 0 ≤ varWeight d := by
  rcases d with _ | _ | d
  · simp [varWeight]
  · simp [varWeight]; norm_num
  · simp [varWeight]

lemma varWeight_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : varWeight d₁ ≤ varWeight d₂ := by
  rcases d₁ with _ | _ | d₁ <;> rcases d₂ with _ | _ | d₂ <;>
    simp [varWeight] at h ⊢ <;> try omega
  all_goals norm_num

lemma varWeight_pos_drop_ge {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) :
    -(1 : ℝ) / 5 ≤ varWeight d₁ - varWeight d₂ := by
  rcases d₁ with _ | _ | d₁
  · omega
  · rcases d₂ with _ | _ | d₂ <;> simp [varWeight] <;> norm_num
  · rcases d₂ with _ | _ | d₂ <;> simp [varWeight] <;> norm_num

lemma varWeight_two_le_same {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) :
    varWeight d₁ = varWeight d₂ := by
  rcases d₁ with _ | _ | d₁ <;> rcases d₂ with _ | _ | d₂ <;> try omega
  rfl

/-- Potential `μ(C) = s(C) + 6 i(C) - (1/5) i₁(C)` when `s(C) ≥ 1`, and `0` when `s(C) = 0`. -/
noncomputable def mu {n : ℕ} (C : B2Dag n) : ℝ :=
  if C.gates.isEmpty then 0
  else (C.gates.length : ℝ) + ∑ v : Fin n, varWeight (C.varDeg v)

lemma sum_varWeight_eq_active_sub_oneVars {n : ℕ} (C : B2Dag n) :
    (∑ v : Fin n, varWeight (C.varDeg v)) =
      6 * (C.activeGateVars.card : ℝ) - (1 : ℝ) / 5 * (C.oneVars.card : ℝ) := by
  have h1 : (C.activeGateVars.card : ℝ) =
      ∑ v : Fin n, if 1 ≤ C.varDeg v then (1 : ℝ) else 0 := by
    unfold activeGateVars
    rw [← Finset.sum_filter]
    simp
  have h2 : (C.oneVars.card : ℝ) =
      ∑ v : Fin n, if C.varDeg v = 1 then (1 : ℝ) else 0 := by
    unfold oneVars
    rw [← Finset.sum_filter]
    simp
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases hdeg : C.varDeg v with _ | _ | d
  · simp [varWeight]
  · simp [varWeight]; norm_num
  · simp [varWeight]

lemma mu_nonneg {n : ℕ} (C : B2Dag n) : 0 ≤ C.mu := by
  unfold mu
  split_ifs
  · exact le_rfl
  · refine add_nonneg (Nat.cast_nonneg _) ?_
    exact Finset.sum_nonneg fun v _ => varWeight_nonneg _

lemma mu_eq_of_nontrivial {n : ℕ} {C : B2Dag n} (h : C.isNontrivial = true) :
    C.mu = (C.gates.length : ℝ) + ∑ v : Fin n, varWeight (C.varDeg v) := by
  unfold mu isNontrivial at *
  cases hgs : C.gates with
  | nil => simp [hgs] at h
  | cons _ _ => rfl

/-- Terminal witness `TrivialSpec` when `C` has zero internal gates (`¬ C.isNontrivial = true`). -/
def trivialSpec {n : ℕ} (C : B2Dag n) (hWF : C.WF) (h : ¬ (C.isNontrivial = true)) :
    TrivialSpec C.eval C.usedVars := by
  have hnil : C.gates = [] := by
    by_contra hne
    exact h ((isNontrivial_iff C).mpr hne)
  have hout_valid : C.out.Valid ∅ := by
    have hv := hWF.2
    rwa [hnil, gateIds_nil] at hv
  cases hout : C.out with
  | const b =>
      refine TrivialSpec.const b fun x => ?_
      simp [eval, hout, Wire.evalEnv]
  | lit src neg =>
      cases src with
      | gate gid =>
          rw [hout] at hout_valid
          exact False.elim (Finset.notMem_empty gid hout_valid)
      | var i =>
          refine TrivialSpec.literal i neg ?_ fun x => ?_
          · simp [usedVars, hout, Wire.reads]
          · simp [eval, hnil, hout, Wire.evalEnv]

end B2Dag

/-! ## Section 2: Bridge from `FullBinaryCircuit n` (`ofFullBinaryCircuit`) -/

/-- Convert a wire index `w : Fin (n + t)` of `FullBinaryCircuit n` to `BaseRef n`. -/
def baseRefOfFin (n : ℕ) {t : ℕ} (w : Fin (n + t)) : BaseRef n :=
  if h : w.val < n then .var ⟨w.val, h⟩ else .gate (w.val - n)

/-- Build the bottom-up gate list for the first `t` gates of `C : FullBinaryCircuit n`. -/
def prefixGatesOfFull {n : ℕ} (C : FullBinaryCircuit n) :
    (t : ℕ) → t ≤ C.numGates → List (GateNode n)
  | 0, _ => []
  | t + 1, ht =>
      let g := C.gates ⟨t, ht⟩
      { id := t
        op := g.op
        in1 := .lit (baseRefOfFin n g.left) 0
        in2 := .lit (baseRefOfFin n g.right) 0 } ::
        prefixGatesOfFull C t (Nat.le_of_succ_le ht)

lemma gateIds_prefixGatesOfFull {n : ℕ} (C : FullBinaryCircuit n) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates),
      gateIds (prefixGatesOfFull C t ht) = Finset.range t
  | 0, _ => by simp [prefixGatesOfFull]
  | t + 1, ht => by
      simp [prefixGatesOfFull, gateIds_prefixGatesOfFull C t (Nat.le_of_succ_le ht),
        Finset.range_add_one]

lemma length_prefixGatesOfFull {n : ℕ} (C : FullBinaryCircuit n) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates),
      (prefixGatesOfFull C t ht).length = t
  | 0, _ => rfl
  | t + 1, ht => by
      simp [prefixGatesOfFull, length_prefixGatesOfFull C t (Nat.le_of_succ_le ht)]

lemma gatesWF_prefixGatesOfFull {n : ℕ} (C : FullBinaryCircuit n) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates),
      GatesWF (prefixGatesOfFull C t ht)
  | 0, _ => trivial
  | t + 1, ht => by
      dsimp [prefixGatesOfFull, GatesWF]
      rw [gateIds_prefixGatesOfFull]
      refine ⟨by simp, ⟨?_, ?_⟩, gatesWF_prefixGatesOfFull C t (Nat.le_of_succ_le ht)⟩
      · dsimp only [Wire.Valid, baseRefOfFin]
        by_cases h : (C.gates ⟨t, ht⟩).left.val < n
        · rw [dite_pos_eq h]; trivial
        · rw [dite_neg_eq h]; dsimp [Wire.Valid]; rw [Finset.mem_range]
          have hlt := (C.gates ⟨t, ht⟩).left.isLt; dsimp at hlt; omega
      · dsimp only [Wire.Valid, baseRefOfFin]
        by_cases h : (C.gates ⟨t, ht⟩).right.val < n
        · rw [dite_pos_eq h]; trivial
        · rw [dite_neg_eq h]; dsimp [Wire.Valid]; rw [Finset.mem_range]
          have hlt := (C.gates ⟨t, ht⟩).right.isLt; dsimp at hlt; omega

lemma evalBase_prefixGatesOfFull {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates) (w : Fin (n + t)),
      B2Dag.evalBase x (prefixGatesOfFull C t ht) (baseRefOfFin n w) =
        C.prefixEval x t ht w
  | 0, _, w => by
      have hw : w.val < n := by omega
      simp [prefixGatesOfFull, baseRefOfFin, hw, FullBinaryCircuit.prefixEval]
  | t + 1, ht, w => by
      dsimp [prefixGatesOfFull, B2Dag.evalBase, FullBinaryCircuit.prefixEval]
      by_cases hw : w.val < n + t
      · rw [dite_pos_eq hw]
        have hne : baseRefOfFin n w ≠ BaseRef.gate t := by
          unfold baseRefOfFin
          split_ifs with hvn
          · simp
          · intro h; injection h with h'; omega
        rw [ite_neg_eq hne]
        have href_eq : baseRefOfFin n w = baseRefOfFin n ⟨w.val, hw⟩ := rfl
        rw [href_eq]
        exact evalBase_prefixGatesOfFull C x t (Nat.le_of_succ_le ht) ⟨w.val, hw⟩
      · rw [dite_neg_eq hw]
        have hvn : ¬ w.val < n := by omega
        have href : baseRefOfFin n w = BaseRef.gate t := by
          unfold baseRefOfFin
          rw [dite_neg_eq hvn]
          congr 1
          omega
        rw [href, ite_pos_eq rfl]
        dsimp [GateNode.evalEnv, Wire.evalEnv]
        rw [add_zero, add_zero,
          evalBase_prefixGatesOfFull C x t (Nat.le_of_succ_le ht) (C.gates ⟨t, ht⟩).left,
          evalBase_prefixGatesOfFull C x t (Nat.le_of_succ_le ht) (C.gates ⟨t, ht⟩).right]

/-- Translate `C : FullBinaryCircuit n` into an equivalent `B2Dag n`. -/
def ofFullBinaryCircuit {n : ℕ} (C : FullBinaryCircuit n) : B2Dag n where
  gates := prefixGatesOfFull C C.numGates le_rfl
  out :=
    match C.output with
    | OutputPin.constBit b => .const b
    | OutputPin.wireLit w neg => .lit (baseRefOfFin n w) neg

lemma ofFullBinaryCircuit_wf {n : ℕ} (C : FullBinaryCircuit n) :
    (ofFullBinaryCircuit C).WF := by
  refine ⟨gatesWF_prefixGatesOfFull C C.numGates le_rfl, ?_⟩
  dsimp [ofFullBinaryCircuit]
  rw [gateIds_prefixGatesOfFull]
  cases C.output with
  | constBit _ => trivial
  | wireLit w _ =>
      dsimp only [Wire.Valid, baseRefOfFin]
      by_cases h : w.val < n
      · rw [dite_pos_eq h]; trivial
      · rw [dite_neg_eq h]; dsimp [Wire.Valid]; rw [Finset.mem_range]; omega

lemma ofFullBinaryCircuit_eval {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2) :
    (ofFullBinaryCircuit C).eval x = C.eval x := by
  unfold B2Dag.eval ofFullBinaryCircuit FullBinaryCircuit.eval FullBinaryCircuit.wireEval
  cases C.output with
  | constBit _ => rfl
  | wireLit w _ =>
      dsimp [Wire.evalEnv]
      rw [evalBase_prefixGatesOfFull C x C.numGates le_rfl w]

lemma ofFullBinaryCircuit_usedVars_subset {n : ℕ} (C : FullBinaryCircuit n) :
    (ofFullBinaryCircuit C).usedVars ⊆ C.syntacticUsedInputs := by
  intro i hi
  simp only [B2Dag.usedVars, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  simp only [FullBinaryCircuit.syntacticUsedInputs, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hout : (ofFullBinaryCircuit C).out.reads (.var i) ≥ 1
  · right
    dsimp [ofFullBinaryCircuit] at hout
    cases ho : C.output with
    | constBit b =>
        rw [ho] at hout
        simp [Wire.reads] at hout
    | wireLit w neg =>
        rw [ho] at hout
        dsimp only [baseRefOfFin] at hout
        by_cases hlt : w.val < n
        · rw [dite_pos_eq hlt] at hout
          dsimp [Wire.reads] at hout
          have heq : (⟨w.val, hlt⟩ : Fin n) = i := by
            by_contra hne
            have hne' : BaseRef.var ⟨w.val, hlt⟩ ≠ BaseRef.var i := fun h => hne (by cases h; rfl)
            rw [ite_neg_eq hne'] at hout
            omega
          dsimp [FullBinaryCircuit.isOutputWire]
          exact congrArg Fin.val heq
        · rw [dite_neg_eq hlt] at hout
          dsimp [Wire.reads] at hout
          simp at hout
  · left
    have hdeg : 1 ≤ (ofFullBinaryCircuit C).varDeg i := by omega
    unfold B2Dag.varDeg B2Dag.outdeg ofFullBinaryCircuit at hdeg
    have hex : ∀ (t : ℕ) (ht : t ≤ C.numGates),
        1 ≤ ((prefixGatesOfFull C t ht).map (GateNode.reads (.var i))).sum →
        ∃ idx : Fin C.numGates,
          (C.gates idx).left.val = i.val ∨ (C.gates idx).right.val = i.val := by
      intro t ht hsum
      induction t with
      | zero => simp [prefixGatesOfFull] at hsum
      | succ t ih =>
          simp only [prefixGatesOfFull, List.map_cons, List.sum_cons] at hsum
          by_cases hg : 1 ≤ GateNode.reads (.var i)
              { id := t
                op := (C.gates ⟨t, ht⟩).op
                in1 := .lit (baseRefOfFin n (C.gates ⟨t, ht⟩).left) 0
                in2 := .lit (baseRefOfFin n (C.gates ⟨t, ht⟩).right) 0 }
          · refine ⟨⟨t, ht⟩, ?_⟩
            have hl_or_hr :
                baseRefOfFin n (C.gates ⟨t, ht⟩).left = .var i ∨
                  baseRefOfFin n (C.gates ⟨t, ht⟩).right = .var i := by
              dsimp [GateNode.reads, Wire.reads] at hg
              by_cases h1 : baseRefOfFin n (C.gates ⟨t, ht⟩).left = .var i
              · exact Or.inl h1
              · by_cases h2 : baseRefOfFin n (C.gates ⟨t, ht⟩).right = .var i
                · exact Or.inr h2
                · rw [ite_neg_eq h1, ite_neg_eq h2] at hg
                  omega
            have href_to_val : ∀ {w : Fin (n + t)},
                baseRefOfFin n w = .var i → w.val = i.val := by
              intro w hw_eq
              unfold baseRefOfFin at hw_eq
              by_cases hlt : w.val < n
              · rw [dite_pos_eq hlt] at hw_eq
                injection hw_eq with hfin
                exact congrArg Fin.val hfin
              · rw [dite_neg_eq hlt] at hw_eq
                nomatch hw_eq
            rcases hl_or_hr with h1 | h2
            · exact Or.inl (href_to_val h1)
            · exact Or.inr (href_to_val h2)
          · exact ih (Nat.le_of_succ_le ht) (by omega)
    exact hex C.numGates le_rfl hdeg

lemma ofFullBinaryCircuit_mu_le {n : ℕ} (C : FullBinaryCircuit n) {Δ : ℝ}
    (hsize : (C.numGates : ℝ) ≤
      (13 : ℝ) / 5 * (n : ℝ) + 6 * (C.syntacticUnusedInputs.card : ℝ) - Δ) :
    (ofFullBinaryCircuit C).mu ≤ (43 : ℝ) / 5 * (n : ℝ) - Δ := by
  let D := ofFullBinaryCircuit C
  have hunused : C.syntacticUnusedInputs.card + C.syntacticUsedInputs.card = n := by
    unfold FullBinaryCircuit.syntacticUnusedInputs
    have hsub : C.syntacticUsedInputs ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    simpa using this
  have hu_le_n : (C.syntacticUnusedInputs.card : ℝ) ≤ (n : ℝ) := by
    have : C.syntacticUnusedInputs.card ≤ n := by omega
    exact_mod_cast this
  by_cases hnt : D.isNontrivial = true
  · rw [B2Dag.mu_eq_of_nontrivial hnt, B2Dag.sum_varWeight_eq_active_sub_oneVars]
    have hlen : D.gates.length = C.numGates := length_prefixGatesOfFull C C.numGates le_rfl
    have hact_sub : D.activeGateVars ⊆ C.syntacticUsedInputs := by
      refine Finset.Subset.trans ?_ (ofFullBinaryCircuit_usedVars_subset C)
      intro v hv
      dsimp [D] at hv
      simp only [B2Dag.activeGateVars, B2Dag.usedVars, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv ⊢
      omega
    have hact_real :
        (D.activeGateVars.card : ℝ) ≤ (n : ℝ) - (C.syntacticUnusedInputs.card : ℝ) := by
      have hc1 : (D.activeGateVars.card : ℝ) ≤ (C.syntacticUsedInputs.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hact_sub)
      have hc2 :
          (C.syntacticUnusedInputs.card : ℝ) + (C.syntacticUsedInputs.card : ℝ) = (n : ℝ) := by
        exact_mod_cast hunused
      linarith
    have hone_nonneg : 0 ≤ (1 : ℝ) / 5 * (D.oneVars.card : ℝ) := by positivity
    rw [hlen]
    linarith
  · unfold B2Dag.mu
    have hnil : D.gates = [] := by
      by_contra hne
      exact hnt ((B2Dag.isNontrivial_iff D).mpr hne)
    rw [hnil]
    simp only [List.isEmpty_nil, ↓reduceIte]
    have hcg_nonneg : (0 : ℝ) ≤ (C.numGates : ℝ) := Nat.cast_nonneg _
    linarith

/-! ## Section 3: Exact `B₂` Gate Classification and Atomic Gate Folding (`foldGate`) -/

/-- Exact canonical normal form of a `GateNode n`:
either collapsible to a single `Wire n` (constant, unary, or duplicate-input), or a genuine
two-input `XOR` (`r₁ + r₂ + c` with `r₁ ≠ r₂`), or a genuine two-input `AND`
(`(r₁ + a)(r₂ + b) + c` with `r₁ ≠ r₂`). -/
inductive GateForm (n : ℕ) : Type
  | collapsible (w : Wire n)
  | xor2 (r₁ r₂ : BaseRef n) (c : ZMod 2)
  | and2 (r₁ r₂ : BaseRef n) (a b c : ZMod 2)

/-- Classify any `GateNode n` by inspecting its two input wires and the 4-point `𝔽₂` ANF of `op`. -/
def classifyGate {n : ℕ} (g : GateNode n) : GateForm n :=
  match g.in1, g.in2 with
  | .const b₁, .const b₂ => .collapsible (.const (g.op b₁ b₂))
  | .const b₁, .lit r₂ n₂ =>
      let v₀ := g.op b₁ n₂
      let v₁ := g.op b₁ (1 + n₂)
      if v₀ = v₁ then .collapsible (.const v₀) else .collapsible (.lit r₂ v₀)
  | .lit r₁ n₁, .const b₂ =>
      let v₀ := g.op n₁ b₂
      let v₁ := g.op (1 + n₁) b₂
      if v₀ = v₁ then .collapsible (.const v₀) else .collapsible (.lit r₁ v₀)
  | .lit r₁ n₁, .lit r₂ n₂ =>
      if r₁ = r₂ then
        let v₀ := g.op n₁ n₂
        let v₁ := g.op (1 + n₁) (1 + n₂)
        if v₀ = v₁ then .collapsible (.const v₀) else .collapsible (.lit r₁ v₀)
      else
        let eff := fun u v : ZMod 2 => g.op (u + n₁) (v + n₂)
        let c₀ := eff 0 0
        let l := eff 1 0 + eff 0 0
        let r := eff 0 1 + eff 0 0
        let q := eff 1 1 + eff 1 0 + eff 0 1 + eff 0 0
        if q = 0 then
          if l = 0 then
            if r = 0 then .collapsible (.const c₀)
            else .collapsible (.lit r₂ c₀)
          else
            if r = 0 then .collapsible (.lit r₁ c₀)
            else .xor2 r₁ r₂ c₀
        else
          .and2 r₁ r₂ r l (c₀ + l * r)

private lemma zmod2_unary_eval (f : ZMod 2 → ZMod 2) (u : ZMod 2) :
    f u = if f 0 = f 1 then f 0 else u + f 0 := by
  rcases zmod2_eq_zero_or_one (f 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (f 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one u with rfl | rfl
  all_goals rw [h0]
  all_goals try rw [h1]
  all_goals decide

private lemma zmod2_binary_anf (eff : ZMod 2 → ZMod 2 → ZMod 2) (u v : ZMod 2) :
    eff u v =
      eff 0 0 + (eff 1 0 + eff 0 0) * u + (eff 0 1 + eff 0 0) * v +
        (eff 1 1 + eff 1 0 + eff 0 1 + eff 0 0) * u * v := by
  have htab : ∀ a00 a01 a10 a11 x y : ZMod 2,
      (if x = 0 then (if y = 0 then a00 else a01) else (if y = 0 then a10 else a11)) =
        a00 + (a10 + a00) * x + (a01 + a00) * y + (a11 + a10 + a01 + a00) * x * y := by
    intro a00 a01 a10 a11 x y
    rcases zmod2_eq_zero_or_one a00 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a01 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a10 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a11 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide
  have hm : eff u v =
      (if u = 0 then (if v = 0 then eff 0 0 else eff 0 1)
       else (if v = 0 then eff 1 0 else eff 1 1)) := by
    rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one v with rfl | rfl <;> rfl
  rw [hm]
  exact htab (eff 0 0) (eff 0 1) (eff 1 0) (eff 1 1) u v

lemma classifyGate_collapsible_spec {n : ℕ} {g : GateNode n} {w : Wire n}
    (hc : classifyGate g = .collapsible w) :
    (∀ env : BaseRef n → ZMod 2, g.evalEnv env = w.evalEnv env) ∧
    (∀ {defined : Finset ℕ}, g.InputsValid defined → w.Valid defined) ∧
    (∀ r : BaseRef n, 1 ≤ w.reads r → 1 ≤ g.reads r) := by
  unfold classifyGate at hc
  cases h1 : g.in1 with
  | const b₁ =>
      rw [h1] at hc
      cases h2 : g.in2 with
      | const b₂ =>
          rw [h2] at hc
          cases hc
          refine ⟨fun env => by simp [GateNode.evalEnv, h1, h2, Wire.evalEnv],
            fun _ => trivial, fun r hr => by simp [Wire.reads] at hr⟩
      | lit r₂ n₂ =>
          rw [h2] at hc
          dsimp only at hc
          by_cases heq : g.op b₁ n₂ = g.op b₁ (1 + n₂)
          · rw [ite_pos_eq heq] at hc
            cases hc
            refine ⟨fun env => ?_, fun _ => trivial, fun r hr => by simp [Wire.reads] at hr⟩
            simp only [GateNode.evalEnv, h1, h2, Wire.evalEnv]
            have hu := zmod2_unary_eval (fun u => g.op b₁ (u + n₂)) (env r₂)
            simpa [zero_add, heq] using hu
          · rw [ite_neg_eq heq] at hc
            cases hc
            refine ⟨fun env => ?_, fun hv => by have h2v := hv.2; rw [h2] at h2v; cases r₂ <;> exact h2v, fun r hr => ?_⟩
            · simp only [GateNode.evalEnv, h1, h2, Wire.evalEnv]
              have hu := zmod2_unary_eval (fun u => g.op b₁ (u + n₂)) (env r₂)
              simpa [zero_add, heq] using hu
            · simp only [GateNode.reads, h1, h2, Wire.reads] at hr ⊢
              omega
  | lit r₁ n₁ =>
      rw [h1] at hc
      cases h2 : g.in2 with
      | const b₂ =>
          rw [h2] at hc
          dsimp only at hc
          by_cases heq : g.op n₁ b₂ = g.op (1 + n₁) b₂
          · rw [ite_pos_eq heq] at hc
            cases hc
            refine ⟨fun env => ?_, fun _ => trivial, fun r hr => by simp [Wire.reads] at hr⟩
            simp only [GateNode.evalEnv, h1, h2, Wire.evalEnv]
            have hu := zmod2_unary_eval (fun u => g.op (u + n₁) b₂) (env r₁)
            simpa [zero_add, heq] using hu
          · rw [ite_neg_eq heq] at hc
            cases hc
            refine ⟨fun env => ?_, fun hv => by have h1v := hv.1; rw [h1] at h1v; cases r₁ <;> exact h1v, fun r hr => ?_⟩
            · simp only [GateNode.evalEnv, h1, h2, Wire.evalEnv]
              have hu := zmod2_unary_eval (fun u => g.op (u + n₁) b₂) (env r₁)
              simpa [zero_add, heq] using hu
            · simp only [GateNode.reads, h1, h2, Wire.reads] at hr ⊢
              omega
      | lit r₂ n₂ =>
          rw [h2] at hc
          dsimp only at hc
          by_cases hsame : r₁ = r₂
          · subst hsame
            rw [ite_pos_eq rfl] at hc
            by_cases heq : g.op n₁ n₂ = g.op (1 + n₁) (1 + n₂)
            · rw [ite_pos_eq heq] at hc
              cases hc
              refine ⟨fun env => ?_, fun _ => trivial, fun r hr => by simp [Wire.reads] at hr⟩
              simp only [GateNode.evalEnv, h1, h2, Wire.evalEnv]
              have hu := zmod2_unary_eval (fun u => g.op (u + n₁) (u + n₂)) (env r₁)
              simpa [zero_add, heq] using hu
            · rw [ite_neg_eq heq] at hc
              cases hc
              refine ⟨fun env => ?_, fun hv => by have h1v := hv.1; rw [h1] at h1v; cases r₁ <;> exact h1v, fun r hr => ?_⟩
              · simp only [GateNode.evalEnv, h1, h2, Wire.evalEnv]
                have hu := zmod2_unary_eval (fun u => g.op (u + n₁) (u + n₂)) (env r₁)
                simpa [zero_add, heq] using hu
              · simp only [GateNode.reads, h1, h2, Wire.reads] at hr ⊢
                omega
          · rw [ite_neg_eq hsame] at hc
            let eff := fun u v : ZMod 2 => g.op (u + n₁) (v + n₂)
            let c₀ := eff 0 0
            let l := eff 1 0 + eff 0 0
            let r := eff 0 1 + eff 0 0
            let q := eff 1 1 + eff 1 0 + eff 0 1 + eff 0 0
            change (if q = 0 then
                if l = 0 then if r = 0 then GateForm.collapsible (.const c₀)
                else .collapsible (.lit r₂ c₀)
                else if r = 0 then .collapsible (.lit r₁ c₀) else .xor2 r₁ r₂ c₀
              else .and2 r₁ r₂ r l (c₀ + l * r)) = .collapsible w at hc
            rcases zmod2_eq_zero_or_one q with hq0 | hq1
            · rw [ite_pos_eq hq0] at hc
              rcases zmod2_eq_zero_or_one l with hl0 | hl1 <;>
                rcases zmod2_eq_zero_or_one r with hr0 | hr1
              · rw [ite_pos_eq hl0, ite_pos_eq hr0] at hc
                cases hc
                refine ⟨fun env => ?_, fun _ => trivial, fun r' hr' => by simp [Wire.reads] at hr'⟩
                simp only [GateNode.evalEnv, h1, h2, Wire.evalEnv]
                have hanf := zmod2_binary_anf eff (env r₁) (env r₂)
                change eff (env r₁) (env r₂) = c₀
                rw [hanf]
                change c₀ + l * env r₁ + r * env r₂ + q * env r₁ * env r₂ = c₀
                rw [hq0, hl0, hr0]
                ring
              · rw [ite_pos_eq hl0, ite_neg_eq (by rw [hr1]; exact one_ne_zero)] at hc
                cases hc
                refine ⟨fun env => ?_, fun hv => by have h2v := hv.2; rw [h2] at h2v; cases r₂ <;> exact h2v, fun r' hr' => ?_⟩
                · simp only [GateNode.evalEnv, h1, h2, Wire.evalEnv]
                  have hanf := zmod2_binary_anf eff (env r₁) (env r₂)
                  change eff (env r₁) (env r₂) = env r₂ + c₀
                  rw [hanf]
                  change c₀ + l * env r₁ + r * env r₂ + q * env r₁ * env r₂ = env r₂ + c₀
                  rw [hq0, hl0, hr1]
                  ring
                · simp only [GateNode.reads, h1, h2, Wire.reads] at hr' ⊢; omega
              · rw [ite_neg_eq (by rw [hl1]; exact one_ne_zero), ite_pos_eq hr0] at hc
                cases hc
                refine ⟨fun env => ?_, fun hv => by have h1v := hv.1; rw [h1] at h1v; cases r₁ <;> exact h1v, fun r' hr' => ?_⟩
                · simp only [GateNode.evalEnv, h1, h2, Wire.evalEnv]
                  have hanf := zmod2_binary_anf eff (env r₁) (env r₂)
                  change eff (env r₁) (env r₂) = env r₁ + c₀
                  rw [hanf]
                  change c₀ + l * env r₁ + r * env r₂ + q * env r₁ * env r₂ = env r₁ + c₀
                  rw [hq0, hl1, hr0]
                  ring
                · simp only [GateNode.reads, h1, h2, Wire.reads] at hr' ⊢; omega
              · rw [ite_neg_eq (by rw [hl1]; exact one_ne_zero),
                  ite_neg_eq (by rw [hr1]; exact one_ne_zero)] at hc
                nomatch hc
            · rw [ite_neg_eq (by rw [hq1]; exact one_ne_zero)] at hc
              nomatch hc

lemma classifyGate_xor2_spec {n : ℕ} {g : GateNode n} {r₁ r₂ : BaseRef n} {c : ZMod 2}
    (hx : classifyGate g = .xor2 r₁ r₂ c) :
    r₁ ≠ r₂ ∧
    (∀ env : BaseRef n → ZMod 2, g.evalEnv env = env r₁ + env r₂ + c) ∧
    (∀ r : BaseRef n, g.reads r = (if r₁ = r then 1 else 0) + (if r₂ = r then 1 else 0)) := by
  unfold classifyGate at hx
  cases h1 : g.in1 with
  | const _ =>
      rw [h1] at hx
      cases h2 : g.in2 with
      | const _ => rw [h2] at hx; nomatch hx
      | lit _ _ => rw [h2] at hx; dsimp at hx; split_ifs at hx
  | lit s₁ n₁ =>
      rw [h1] at hx
      cases h2 : g.in2 with
      | const _ => rw [h2] at hx; dsimp at hx; split_ifs at hx
      | lit s₂ n₂ =>
          rw [h2] at hx
          dsimp only at hx
          by_cases hsame : s₁ = s₂
          · rw [ite_pos_eq hsame] at hx; split_ifs at hx
          · rw [ite_neg_eq hsame] at hx
            let eff := fun u v : ZMod 2 => g.op (u + n₁) (v + n₂)
            let c₀ := eff 0 0
            let l := eff 1 0 + eff 0 0
            let r := eff 0 1 + eff 0 0
            let q := eff 1 1 + eff 1 0 + eff 0 1 + eff 0 0
            change (if q = 0 then
                if l = 0 then if r = 0 then GateForm.collapsible (.const c₀)
                else .collapsible (.lit s₂ c₀)
                else if r = 0 then .collapsible (.lit s₁ c₀) else .xor2 s₁ s₂ c₀
              else .and2 s₁ s₂ r l (c₀ + l * r)) = .xor2 r₁ r₂ c at hx
            rcases zmod2_eq_zero_or_one q with hq0 | hq1
            · rw [ite_pos_eq hq0] at hx
              rcases zmod2_eq_zero_or_one l with hl0 | hl1
              · rw [ite_pos_eq hl0] at hx; split_ifs at hx
              · rw [ite_neg_eq (by rw [hl1]; exact one_ne_zero)] at hx
                rcases zmod2_eq_zero_or_one r with hr0 | hr1
                · rw [ite_pos_eq hr0] at hx; nomatch hx
                · rw [ite_neg_eq (by rw [hr1]; exact one_ne_zero)] at hx
                  injection hx with hs1 hs2 hc0
                  subst hs1; subst hs2; subst hc0
                  refine ⟨hsame, fun env => ?_, fun r' => by simp [GateNode.reads, h1, h2, Wire.reads]⟩
                  simp only [GateNode.evalEnv, h1, h2, Wire.evalEnv]
                  have hanf := zmod2_binary_anf eff (env s₁) (env s₂)
                  change eff (env s₁) (env s₂) = env s₁ + env s₂ + c₀
                  rw [hanf]
                  change c₀ + l * env s₁ + r * env s₂ + q * env s₁ * env s₂ = env s₁ + env s₂ + c₀
                  rw [hq0, hl1, hr1]
                  ring
            · rw [ite_neg_eq (by rw [hq1]; exact one_ne_zero)] at hx
              nomatch hx

lemma classifyGate_and2_spec {n : ℕ} {g : GateNode n} {r₁ r₂ : BaseRef n} {a b c : ZMod 2}
    (ha : classifyGate g = .and2 r₁ r₂ a b c) :
    r₁ ≠ r₂ ∧
    (∀ env : BaseRef n → ZMod 2, g.evalEnv env = (env r₁ + a) * (env r₂ + b) + c) ∧
    (∀ r : BaseRef n, g.reads r = (if r₁ = r then 1 else 0) + (if r₂ = r then 1 else 0)) := by
  unfold classifyGate at ha
  cases h1 : g.in1 with
  | const _ =>
      rw [h1] at ha
      cases h2 : g.in2 with
      | const _ => rw [h2] at ha; nomatch ha
      | lit _ _ => rw [h2] at ha; dsimp at ha; split_ifs at ha
  | lit s₁ n₁ =>
      rw [h1] at ha
      cases h2 : g.in2 with
      | const _ => rw [h2] at ha; dsimp at ha; split_ifs at ha
      | lit s₂ n₂ =>
          rw [h2] at ha
          dsimp only at ha
          by_cases hsame : s₁ = s₂
          · rw [ite_pos_eq hsame] at ha; split_ifs at ha
          · rw [ite_neg_eq hsame] at ha
            let eff := fun u v : ZMod 2 => g.op (u + n₁) (v + n₂)
            let c₀ := eff 0 0
            let l := eff 1 0 + eff 0 0
            let r := eff 0 1 + eff 0 0
            let q := eff 1 1 + eff 1 0 + eff 0 1 + eff 0 0
            change (if q = 0 then
                if l = 0 then if r = 0 then GateForm.collapsible (.const c₀)
                else .collapsible (.lit s₂ c₀)
                else if r = 0 then .collapsible (.lit s₁ c₀) else .xor2 s₁ s₂ c₀
              else .and2 s₁ s₂ r l (c₀ + l * r)) = .and2 r₁ r₂ a b c at ha
            rcases zmod2_eq_zero_or_one q with hq0 | hq1
            · rw [ite_pos_eq hq0] at ha; split_ifs at ha
            · rw [ite_neg_eq (by rw [hq1]; exact one_ne_zero)] at ha
              injection ha with hs1 hs2 ha0 hb0 hc0
              subst hs1; subst hs2; subst ha0; subst hb0; subst hc0
              refine ⟨hsame, fun env => ?_, fun r' => by simp [GateNode.reads, h1, h2, Wire.reads]⟩
              simp only [GateNode.evalEnv, h1, h2, Wire.evalEnv]
              have hanf := zmod2_binary_anf eff (env s₁) (env s₂)
              change eff (env s₁) (env s₂) = (env s₁ + r) * (env s₂ + l) + (c₀ + l * r)
              rw [hanf]
              change c₀ + l * env s₁ + r * env s₂ + q * env s₁ * env s₂ =
                (env s₁ + r) * (env s₂ + l) + (c₀ + l * r)
              rw [hq1]
              have hlr : l * r + l * r = 0 := zmod2_add_self (l * r)
              calc
                c₀ + l * env s₁ + r * env s₂ + 1 * env s₁ * env s₂
                  = c₀ + l * env s₁ + r * env s₂ + env s₁ * env s₂ + (l * r + l * r) := by
                      rw [hlr, one_mul, add_zero]
                _ = (env s₁ + r) * (env s₂ + l) + (c₀ + l * r) := by ring

/-- Remove gate `targetId` from a bottom-up gate list and substitute `.gate targetId ↦ w` in all
later gates. -/
def foldGateList {n : ℕ} (targetId : ℕ) (w : Wire n) :
    List (GateNode n) → List (GateNode n)
  | [] => []
  | g :: rest =>
      if g.id = targetId then
        rest
      else
        g.substGate targetId w :: foldGateList targetId w rest

lemma gateIds_foldGateList {n : ℕ} (targetId : ℕ) (w : Wire n) :
    ∀ {gs : List (GateNode n)}, GatesWF gs →
      gateIds (foldGateList targetId w gs) = (gateIds gs).erase targetId
  | [], _ => by simp [foldGateList]
  | g :: rest, hwf => by
      obtain ⟨hnot, _, hrest⟩ := hwf
      dsimp [foldGateList]
      by_cases h : g.id = targetId
      · subst h
        rw [ite_pos_eq rfl, gateIds_cons, Finset.erase_insert hnot]
      · rw [ite_neg_eq h, gateIds_cons, gateIds_cons]
        change insert g.id (gateIds (foldGateList targetId w rest)) =
          (insert g.id (gateIds rest)).erase targetId
        rw [gateIds_foldGateList targetId w hrest, Finset.erase_insert_of_ne h]

lemma length_foldGateList {n : ℕ} (targetId : ℕ) (w : Wire n) :
    ∀ {gs : List (GateNode n)}, GatesWF gs → targetId ∈ gateIds gs →
      (foldGateList targetId w gs).length + 1 = gs.length
  | [], _, hmem => by simp at hmem
  | g :: rest, hwf, hmem => by
      obtain ⟨hnot, _, hrest⟩ := hwf
      dsimp [foldGateList]
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h]
      · rw [ite_neg_eq h]
        dsimp only [List.length_cons]
        have hmem' : targetId ∈ gateIds rest := by
          rw [gateIds_cons] at hmem; rcases Finset.mem_insert.mp hmem with rfl | hm
          · exact False.elim (h rfl)
          · exact hm
        have ih := length_foldGateList targetId w hrest hmem'
        omega

/-- Locate the gate with `id = targetId` together with its earlier topological suffix `rest₀`. -/
def findGateSuffix {n : ℕ} (targetId : ℕ) :
    List (GateNode n) → Option (GateNode n × List (GateNode n))
  | [] => none
  | g :: rest =>
      if g.id = targetId then some (g, rest)
      else findGateSuffix targetId rest

lemma findGateSuffix_some_props {n : ℕ} {targetId : ℕ} {gs : List (GateNode n)}
    (hwf : GatesWF gs) {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId gs = some (g₀, rest₀)) :
    g₀ ∈ gs ∧ g₀.id = targetId ∧ targetId ∈ gateIds gs ∧
    g₀.InputsValid (gateIds rest₀) ∧ GatesWF rest₀ ∧
    targetId ∉ gateIds rest₀ ∧ gateIds rest₀ ⊆ (gateIds gs).erase targetId := by
  induction gs with
  | nil => simp [findGateSuffix] at hf
  | cons g rest ih =>
      obtain ⟨hnot, hval, hrest⟩ := hwf
      dsimp [findGateSuffix] at hf
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h] at hf
        cases hf
        subst h
        refine ⟨List.mem_cons_self .., rfl, by simp, hval, hrest, hnot, ?_⟩
        rw [gateIds_cons, Finset.erase_insert hnot]
      · rw [ite_neg_eq h] at hf
        obtain ⟨hmem, hid, htid, hval₀, hwf₀, hnot₀, hsub₀⟩ := ih hrest hf
        refine ⟨List.mem_cons_of_mem _ hmem, hid, (by rw [gateIds_cons]; exact Finset.mem_insert_of_mem htid),
          hval₀, hwf₀, hnot₀, ?_⟩
        refine Finset.Subset.trans hsub₀ ?_
        intro x hx
        obtain ⟨hxne, hxm⟩ := Finset.mem_erase.mp hx
        rw [gateIds_cons]; exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_insert_of_mem hxm⟩

lemma sum_reads_gate_zero_of_not_mem {n : ℕ} {gs : List (GateNode n)}
    (hwf : GatesWF gs) {gid : ℕ} (hnot : gid ∉ gateIds gs) :
    (gs.map (GateNode.reads (.gate gid))).sum = 0 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      obtain ⟨_, hval, hrest⟩ := hwf
      simp only [gateIds_cons, Finset.mem_insert, not_or] at hnot
      simp only [List.map_cons, List.sum_cons]
      rw [GateNode.reads_gate_zero_of_valid hnot.2 hval, ih hrest hnot.2]

lemma gatesWF_foldGateList {n : ℕ} {targetId : ℕ} {w : Wire n}
    {gs : List (GateNode n)} (hwf : GatesWF gs)
    {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId gs = some (g₀, rest₀))
    (hw : w.Valid (gateIds rest₀)) :
    GatesWF (foldGateList targetId w gs) := by
  induction gs with
  | nil => simp [findGateSuffix] at hf
  | cons g rest ih =>
      obtain ⟨hnot, hval, hrest⟩ := hwf
      dsimp [findGateSuffix] at hf
      dsimp [foldGateList]
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h] at hf ⊢
        exact hrest
      · rw [ite_neg_eq h] at hf ⊢
        obtain ⟨_, _, _, _, _, _, hsub₀⟩ := findGateSuffix_some_props hrest hf
        have hw_rest : w.Valid ((gateIds rest).erase targetId) := Wire.valid_mono hsub₀ hw
        dsimp [GatesWF]
        rw [gateIds_foldGateList targetId w hrest]
        refine ⟨fun hm => hnot (Finset.mem_of_mem_erase hm), ?_, ih hrest hf⟩
        exact ⟨Wire.valid_substGate hval.1 hw_rest, Wire.valid_substGate hval.2 hw_rest⟩

lemma evalBase_foldGateList {n : ℕ} (x : Fin n → ZMod 2) {targetId : ℕ} {w : Wire n}
    {gs : List (GateNode n)} (hwf : GatesWF gs)
    {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId gs = some (g₀, rest₀))
    (hw : w.Valid (gateIds rest₀))
    (heq₀ : w.evalEnv (B2Dag.evalBase x rest₀) = g₀.evalEnv (B2Dag.evalBase x rest₀)) :
    (∀ r : BaseRef n, r ≠ .gate targetId →
      B2Dag.evalBase x (foldGateList targetId w gs) r = B2Dag.evalBase x gs r) ∧
    w.evalEnv (B2Dag.evalBase x (foldGateList targetId w gs)) =
      B2Dag.evalBase x gs (.gate targetId) := by
  induction gs with
  | nil => simp [findGateSuffix] at hf
  | cons g rest ih =>
      obtain ⟨hnot, hval, hrest⟩ := hwf
      dsimp [findGateSuffix] at hf
      dsimp [foldGateList]
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h] at hf ⊢
        cases hf
        subst h
        refine ⟨fun r hr => ?_, ?_⟩
        · simp [B2Dag.evalBase, hr]
        · simp [B2Dag.evalBase, heq₀]
      · rw [ite_neg_eq h] at hf ⊢
        obtain ⟨hother, htarget⟩ := ih hrest hf
        obtain ⟨_, _, _, _, _, _, hsub₀⟩ := findGateSuffix_some_props hrest hf
        have hgeval :
            (g.substGate targetId w).evalEnv (B2Dag.evalBase x (foldGateList targetId w rest)) =
              g.evalEnv (B2Dag.evalBase x rest) := by
          unfold GateNode.substGate GateNode.evalEnv
          dsimp
          rw [Wire.evalEnv_substGate _ _ targetId w g.in1 hother htarget,
            Wire.evalEnv_substGate _ _ targetId w g.in2 hother htarget]
        refine ⟨fun r hr => ?_, ?_⟩
        · dsimp [B2Dag.evalBase]
          change (if r = .gate g.id then
              (g.substGate targetId w).evalEnv (B2Dag.evalBase x (foldGateList targetId w rest))
            else B2Dag.evalBase x (foldGateList targetId w rest) r) = _
          by_cases hrg : r = .gate g.id
          · rw [ite_pos_eq hrg, ite_pos_eq hrg, hgeval]
          · rw [ite_neg_eq hrg, ite_neg_eq hrg, hother r hr]
        · have hw_fold : w.Valid (gateIds (foldGateList targetId w rest)) := by
            rw [gateIds_foldGateList targetId w hrest]
            exact Wire.valid_mono hsub₀ hw
          have hg_not_fold : g.id ∉ gateIds (foldGateList targetId w rest) := by
            rw [gateIds_foldGateList targetId w hrest]
            exact fun hm => hnot (Finset.mem_of_mem_erase hm)
          have hw_unchanged :
              w.evalEnv (B2Dag.evalBase x (g.substGate targetId w ::
                foldGateList targetId w rest)) =
              w.evalEnv (B2Dag.evalBase x (foldGateList targetId w rest)) := by
            refine Wire.evalEnv_congr hw_fold (fun _ => by simp) fun gid hgid => ?_
            have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate (g.substGate targetId w).id := by
              dsimp [GateNode.substGate]
              intro hc; cases hc; exact hg_not_fold hgid
            simp [B2Dag.evalBase, hne]
          have htid_ne : (BaseRef.gate targetId : BaseRef n) ≠ .gate g.id := by
            intro hc; cases hc; exact h rfl
          rw [hw_unchanged, htarget]
          simp [B2Dag.evalBase, htid_ne]

lemma outdeg_foldGateList {n : ℕ} {targetId : ℕ} {w : Wire n}
    {gs : List (GateNode n)} (hwf : GatesWF gs)
    {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId gs = some (g₀, rest₀))
    {r : BaseRef n} (hr : r ≠ .gate targetId) :
    ((foldGateList targetId w gs).map (GateNode.reads r)).sum + g₀.reads r =
      (gs.map (GateNode.reads r)).sum +
        (gs.map (GateNode.reads (.gate targetId))).sum * w.reads r := by
  induction gs with
  | nil => simp [findGateSuffix] at hf
  | cons g rest ih =>
      obtain ⟨hnot, hval, hrest⟩ := hwf
      dsimp [findGateSuffix] at hf
      dsimp [foldGateList]
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h] at hf ⊢
        cases hf
        subst h
        simp only [List.map_cons, List.sum_cons]
        have hg0_tid : g₀.reads (.gate g₀.id) = 0 :=
          GateNode.reads_gate_zero_of_valid hnot hval
        have hrest_tid : (rest₀.map (GateNode.reads (.gate g₀.id))).sum = 0 :=
          sum_reads_gate_zero_of_not_mem hrest hnot
        rw [hg0_tid, hrest_tid]
        omega
      · rw [ite_neg_eq h] at hf ⊢
        simp only [List.map_cons, List.sum_cons]
        have hih := ih hrest hf
        have hgsub := GateNode.reads_substGate g targetId w hr
        change (g.substGate targetId w).reads r +
            ((foldGateList targetId w rest).map (GateNode.reads r)).sum + g₀.reads r =
          (g.reads r + (rest.map (GateNode.reads r)).sum) +
            (g.reads (.gate targetId) + (rest.map (GateNode.reads (.gate targetId))).sum) *
              w.reads r
        rw [hgsub, Nat.add_mul]
        omega

namespace B2Dag

/-- Fold gate `targetId` into all downstream wires and `C.out` as `w : Wire n`, removing `targetId`. -/
def foldGate {n : ℕ} (C : B2Dag n) (targetId : ℕ) (w : Wire n) : B2Dag n where
  gates := foldGateList targetId w C.gates
  out := C.out.substGate targetId w

lemma foldGate_wf {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {targetId : ℕ} {w : Wire n} {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId C.gates = some (g₀, rest₀))
    (hw : w.Valid (gateIds rest₀)) :
    (C.foldGate targetId w).WF := by
  obtain ⟨_, _, _, _, _, _, hsub₀⟩ := findGateSuffix_some_props hWF.1 hf
  refine ⟨gatesWF_foldGateList hWF.1 hf hw, ?_⟩
  dsimp [foldGate]
  rw [gateIds_foldGateList targetId w hWF.1]
  exact Wire.valid_substGate hWF.2 (Wire.valid_mono hsub₀ hw)

lemma foldGate_gates_length {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {targetId : ℕ} (w : Wire n) {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId C.gates = some (g₀, rest₀)) :
    (C.foldGate targetId w).gates.length + 1 = C.gates.length := by
  obtain ⟨_, _, htid, _, _, _, _⟩ := findGateSuffix_some_props hWF.1 hf
  exact length_foldGateList targetId w hWF.1 htid

lemma foldGate_eval {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {targetId : ℕ} {w : Wire n} {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId C.gates = some (g₀, rest₀))
    (hw : w.Valid (gateIds rest₀))
    (heq₀ : ∀ x : Fin n → ZMod 2,
      w.evalEnv (evalBase x rest₀) = g₀.evalEnv (evalBase x rest₀)) :
    ∀ x : Fin n → ZMod 2, (C.foldGate targetId w).eval x = C.eval x := by
  intro x
  obtain ⟨hother, htarget⟩ := evalBase_foldGateList x hWF.1 hf hw (heq₀ x)
  unfold eval foldGate
  dsimp
  exact Wire.evalEnv_substGate _ _ targetId w C.out hother htarget

lemma foldGate_outdeg {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {targetId : ℕ} (w : Wire n) {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId C.gates = some (g₀, rest₀))
    {r : BaseRef n} (hr : r ≠ .gate targetId) :
    (C.foldGate targetId w).outdeg r + g₀.reads r =
      C.outdeg r + C.outdeg (.gate targetId) * w.reads r :=
  outdeg_foldGateList hWF.1 hf hr

lemma foldGate_usedVars_subset {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {targetId : ℕ} {w : Wire n} {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId C.gates = some (g₀, rest₀))
    (hreads_w : ∀ v : Fin n, 1 ≤ w.reads (.var v) → 1 ≤ g₀.reads (.var v)) :
    (C.foldGate targetId w).usedVars ⊆ C.usedVars := by
  obtain ⟨hg₀_mem, _, _, _, _, _, _⟩ := findGateSuffix_some_props hWF.1 hf
  have hg₀_le : ∀ v : Fin n, g₀.reads (.var v) ≤ C.varDeg v := by
    intro v
    unfold varDeg outdeg
    exact List.le_sum_of_mem (List.mem_map_of_mem hg₀_mem)
  intro v hv
  simp only [usedVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  have hdeg := C.foldGate_outdeg hWF w hf (r := .var v) (by simp)
  have hout := Wire.reads_substGate targetId w C.out (r := .var v) (by simp)
  change 1 ≤ (C.foldGate targetId w).varDeg v + (C.out.substGate targetId w).reads (.var v) at hv
  by_cases hwv : 1 ≤ w.reads (.var v)
  · have h1 := hreads_w v hwv
    have h2 := hg₀_le v
    omega
  · have hw0 : w.reads (.var v) = 0 := by omega
    unfold varDeg at hv ⊢
    rw [hw0, mul_zero, add_zero] at hdeg hout
    omega

lemma foldGate_mu_drop {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {targetId : ℕ} {w : Wire n} {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId C.gates = some (g₀, rest₀))
    (hreads_w : ∀ v : Fin n, 1 ≤ w.reads (.var v) → 1 ≤ g₀.reads (.var v)) :
    (C.foldGate targetId w).mu ≤ C.mu ∧
    ((C.foldGate targetId w).isNontrivial = true →
      (4 : ℝ) / 5 ≤ C.mu - (C.foldGate targetId w).mu) := by
  let C' := C.foldGate targetId w
  obtain ⟨hg₀_mem, _, _, _, _, _, _⟩ := findGateSuffix_some_props hWF.1 hf
  have hlen : C'.gates.length + 1 = C.gates.length := C.foldGate_gates_length hWF w hf
  have hntC : C.isNontrivial = true := by
    rw [isNontrivial_iff]
    intro hnil
    rw [hnil] at hlen
    simp at hlen
  by_cases hnt' : C'.isNontrivial = true
  · have hcore : (4 : ℝ) / 5 ≤ C.mu - C'.mu := by
      rw [mu_eq_of_nontrivial hntC, mu_eq_of_nontrivial hnt']
      have hlen_real : (C.gates.length : ℝ) - (C'.gates.length : ℝ) = 1 := by
        have hc : (C'.gates.length : ℝ) + 1 = (C.gates.length : ℝ) := by exact_mod_cast hlen
        linarith
      have hvar_drop :
          -(1 : ℝ) / 5 ≤
            (∑ v : Fin n, varWeight (C.varDeg v)) - ∑ v : Fin n, varWeight (C'.varDeg v) := by
        rw [← Finset.sum_sub_distrib]
        cases hw_form : w with
        | const b =>
            have hnonneg : ∀ v ∈ (Finset.univ : Finset (Fin n)),
                0 ≤ varWeight (C.varDeg v) - varWeight (C'.varDeg v) := by
              intro v _
              have hd := C.foldGate_outdeg hWF w hf (r := .var v) (by simp)
              have hw0 : w.reads (.var v) = 0 := by simp [hw_form, Wire.reads]
              rw [hw0, mul_zero, add_zero] at hd
              have hle : C'.varDeg v ≤ C.varDeg v := by dsimp [C']; unfold varDeg; omega
              linarith [varWeight_mono hle]
            linarith [Finset.sum_nonneg hnonneg]
        | lit src neg =>
            cases src with
            | gate gid' =>
                have hnonneg : ∀ v ∈ (Finset.univ : Finset (Fin n)),
                    0 ≤ varWeight (C.varDeg v) - varWeight (C'.varDeg v) := by
                  intro v _
                  have hd := C.foldGate_outdeg hWF w hf (r := .var v) (by simp)
                  have hw0 : w.reads (.var v) = 0 := by simp [hw_form, Wire.reads]
                  rw [hw0, mul_zero, add_zero] at hd
                  have hle : C'.varDeg v ≤ C.varDeg v := by dsimp [C']; unfold varDeg; omega
                  linarith [varWeight_mono hle]
                linarith [Finset.sum_nonneg hnonneg]
            | var u =>
                have hu_pos : 1 ≤ C.varDeg u := by
                  have h1 : 1 ≤ w.reads (.var u) := by simp [hw_form, Wire.reads]
                  have h2 := hreads_w u h1
                  have h3 : g₀.reads (.var u) ≤ C.varDeg u :=
                    List.le_sum_of_mem (List.mem_map_of_mem hg₀_mem)
                  omega
                have hsplit :=
                  Finset.add_sum_erase (Finset.univ : Finset (Fin n))
                    (fun v => varWeight (C.varDeg v) - varWeight (C'.varDeg v))
                    (Finset.mem_univ u)
                rw [← hsplit]
                have hu_ge : -(1 : ℝ) / 5 ≤ varWeight (C.varDeg u) - varWeight (C'.varDeg u) :=
                  varWeight_pos_drop_ge hu_pos
                have hrest_ge :
                    0 ≤ ∑ v ∈ Finset.univ.erase u,
                      (varWeight (C.varDeg v) - varWeight (C'.varDeg v)) := by
                  refine Finset.sum_nonneg fun v hv => ?_
                  have hvne : v ≠ u := (Finset.mem_erase.mp hv).1
                  have hne' : BaseRef.var u ≠ BaseRef.var v := fun hc => hvne (by cases hc; rfl)
                  have hd := C.foldGate_outdeg hWF w hf (r := .var v) (by simp)
                  have hw0 : w.reads (.var v) = 0 := by simp [hw_form, Wire.reads, hne']
                  rw [hw0, mul_zero, add_zero] at hd
                  have hle : C'.varDeg v ≤ C.varDeg v := by dsimp [C']; unfold varDeg; omega
                  linarith [varWeight_mono hle]
                linarith
      linarith
    exact ⟨by linarith, fun _ => hcore⟩
  · refine ⟨?_, fun h => False.elim (hnt' h)⟩
    have hnil' : C'.gates = [] := by
      by_contra hne
      exact hnt' ((isNontrivial_iff C').mpr hne)
    have hmu0 : C'.mu = 0 := by simp [mu, hnil']
    rw [hmu0]
    exact C.mu_nonneg

end B2Dag

private lemma filter_cons_true {α : Type*} (p : α → Bool) (a : α) (xs : List α)
    (h : p a = true) :
    List.filter p (a :: xs) = a :: List.filter p xs := by
  simp [h]

private lemma filter_cons_false {α : Type*} (p : α → Bool) (a : α) (xs : List α)
    (h : p a = false) :
    List.filter p (a :: xs) = List.filter p xs := by
  simp [h]

/-! ## Section 4: Closed Dead-Subgraph Pruning and Local Normalization Steps `(N1)`–`(N3)` -/

/-- Remove all gates whose IDs lie in `deadIds : Finset ℕ`. -/
def pruneGates {n : ℕ} (deadIds : Finset ℕ) (gs : List (GateNode n)) : List (GateNode n) :=
  gs.filter fun g => decide (g.id ∉ deadIds)

lemma gateIds_pruneGates {n : ℕ} (deadIds : Finset ℕ) :
    ∀ (gs : List (GateNode n)),
      gateIds (pruneGates deadIds gs) = gateIds gs \ deadIds
  | [] => by simp [pruneGates]
  | g :: rest => by
      dsimp [pruneGates]
      by_cases h : g.id ∉ deadIds
      · have hd : decide (g.id ∉ deadIds) = true := decide_eq_true h
        rw [filter_cons_true _ g rest hd, gateIds_cons]
        change insert g.id (gateIds (pruneGates deadIds rest)) = _
        rw [gateIds_pruneGates deadIds rest, gateIds_cons]
        ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff]
        constructor
        · rintro (rfl | ⟨hx, hnot⟩)
          · exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr hx, hnot⟩
        · rintro ⟨rfl | hx, hnot⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hnot⟩
      · have hneg : decide (g.id ∉ deadIds) = false := decide_eq_false h
        have hmem : g.id ∈ deadIds := by simpa using h
        rw [filter_cons_false _ g rest hneg]
        change gateIds (pruneGates deadIds rest) = _
        rw [gateIds_cons, gateIds_pruneGates deadIds rest]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hx, hnot⟩
          exact ⟨Or.inr hx, hnot⟩
        · rintro ⟨rfl | hx, hnot⟩
          · exact False.elim (hnot hmem)
          · exact ⟨hx, hnot⟩

lemma length_pruneGates_add_card {n : ℕ} {deadIds : Finset ℕ} {gs : List (GateNode n)}
    (hwf : GatesWF gs) (hsub : deadIds ⊆ gateIds gs) :
    (pruneGates deadIds gs).length + deadIds.card = gs.length := by
  induction gs generalizing deadIds with
  | nil =>
      have hemp : deadIds = ∅ := Finset.subset_empty.mp hsub
      simp [pruneGates, hemp]
  | cons g rest ih =>
      obtain ⟨hnot, _, hrest⟩ := hwf
      dsimp [pruneGates]
      by_cases h : g.id ∈ deadIds
      · have hneg : decide (g.id ∉ deadIds) = false := decide_eq_false (not_not.mpr h)
        rw [filter_cons_false _ g rest hneg]
        have herase_sub : deadIds.erase g.id ⊆ gateIds rest := by
          intro x hx
          obtain ⟨hxne, hxd⟩ := Finset.mem_erase.mp hx
          have hxg := hsub hxd
          rw [gateIds_cons] at hxg
          rcases Finset.mem_insert.mp hxg with rfl | hxr
          · exact False.elim (hxne rfl)
          · exact hxr
        have hpr_eq : pruneGates (deadIds.erase g.id) rest = pruneGates deadIds rest := by
          unfold pruneGates
          refine List.filter_congr fun g' hg' => ?_
          have hne : g'.id ≠ g.id := fun hc => hnot (mem_gateIds_iff.mpr ⟨g', hg', hc⟩)
          simp [Finset.mem_erase, hne]
        have hcard : (deadIds.erase g.id).card + 1 = deadIds.card :=
          Finset.card_erase_add_one h
        have hih := ih hrest herase_sub
        rw [hpr_eq] at hih
        unfold pruneGates at hih
        omega
      · have hd : decide (g.id ∉ deadIds) = true := decide_eq_true h
        rw [filter_cons_true _ g rest hd]
        dsimp only [List.length_cons]
        have hsub' : deadIds ⊆ gateIds rest := by
          intro x hxd
          have hxg := hsub hxd
          rw [gateIds_cons] at hxg
          rcases Finset.mem_insert.mp hxg with rfl | hxr
          · exact False.elim (h hxd)
          · exact hxr
        have hih := ih hrest hsub'
        unfold pruneGates at hih
        omega

lemma wire_valid_sdiff_of_reads_zero {n : ℕ} {defined deadIds : Finset ℕ} {u : Wire n}
    (hu : u.Valid defined)
    (hclosed : ∀ gid ∈ deadIds, u.reads (.gate gid) = 0) :
    u.Valid (defined \ deadIds) := by
  cases u with
  | const _ => trivial
  | lit src neg =>
      cases src with
      | var _ => trivial
      | gate gid =>
          refine Finset.mem_sdiff.mpr ⟨hu, ?_⟩
          intro hmem
          have h0 := hclosed gid hmem
          simp [Wire.reads] at h0

lemma gatesWF_pruneGates {n : ℕ} {deadIds : Finset ℕ} {gs : List (GateNode n)}
    (hwf : GatesWF gs)
    (hclosed : ∀ g ∈ gs, g.id ∉ deadIds → ∀ gid ∈ deadIds, g.reads (.gate gid) = 0) :
    GatesWF (pruneGates deadIds gs) := by
  induction gs with
  | nil => trivial
  | cons g rest ih =>
      obtain ⟨hnot, hval, hrest⟩ := hwf
      have hclosed_rest :
          ∀ g' ∈ rest, g'.id ∉ deadIds → ∀ gid ∈ deadIds, g'.reads (.gate gid) = 0 :=
        fun g' hg' => hclosed g' (List.mem_cons_of_mem _ hg')
      dsimp [pruneGates]
      by_cases h : g.id ∉ deadIds
      · have hd : decide (g.id ∉ deadIds) = true := decide_eq_true h
        rw [filter_cons_true _ g rest hd]
        dsimp [GatesWF]
        change g.id ∉ gateIds (pruneGates deadIds rest) ∧
          g.InputsValid (gateIds (pruneGates deadIds rest)) ∧
          GatesWF (pruneGates deadIds rest)
        rw [gateIds_pruneGates]
        have hg_cl := hclosed g (List.mem_cons_self ..) h
        refine ⟨fun hm => hnot (Finset.mem_sdiff.mp hm).1, ⟨?_, ?_⟩, ih hrest hclosed_rest⟩
        · refine wire_valid_sdiff_of_reads_zero hval.1 fun gid hgid => ?_
          have := hg_cl gid hgid; unfold GateNode.reads at this; omega
        · refine wire_valid_sdiff_of_reads_zero hval.2 fun gid hgid => ?_
          have := hg_cl gid hgid; unfold GateNode.reads at this; omega
      · have hneg : decide (g.id ∉ deadIds) = false := decide_eq_false h
        rw [filter_cons_false _ g rest hneg]
        exact ih hrest hclosed_rest

lemma evalBase_pruneGates {n : ℕ} (x : Fin n → ZMod 2) {deadIds : Finset ℕ}
    {gs : List (GateNode n)} (hwf : GatesWF gs)
    (hclosed : ∀ g ∈ gs, g.id ∉ deadIds → ∀ gid ∈ deadIds, g.reads (.gate gid) = 0) :
    ∀ r : BaseRef n, (∀ gid ∈ deadIds, r ≠ .gate gid) →
      B2Dag.evalBase x (pruneGates deadIds gs) r = B2Dag.evalBase x gs r := by
  induction gs with
  | nil => intro _ _; rfl
  | cons g rest ih =>
      obtain ⟨_, hval, hrest⟩ := hwf
      have hclosed_rest :
          ∀ g' ∈ rest, g'.id ∉ deadIds → ∀ gid ∈ deadIds, g'.reads (.gate gid) = 0 :=
        fun g' hg' => hclosed g' (List.mem_cons_of_mem _ hg')
      intro r hr
      dsimp [pruneGates]
      by_cases h : g.id ∉ deadIds
      · have hd : decide (g.id ∉ deadIds) = true := decide_eq_true h
        rw [filter_cons_true _ g rest hd]
        dsimp [B2Dag.evalBase]
        by_cases hrg : r = .gate g.id
        · rw [ite_pos_eq hrg, ite_pos_eq hrg]
          have hg_cl := hclosed g (List.mem_cons_self ..) h
          have hv1 : g.in1.Valid (gateIds rest \ deadIds) :=
            wire_valid_sdiff_of_reads_zero hval.1 fun gid hgid => by
              have := hg_cl gid hgid; unfold GateNode.reads at this; omega
          have hv2 : g.in2.Valid (gateIds rest \ deadIds) :=
            wire_valid_sdiff_of_reads_zero hval.2 fun gid hgid => by
              have := hg_cl gid hgid; unfold GateNode.reads at this; omega
          unfold GateNode.evalEnv
          congr 1
          · refine Wire.evalEnv_congr hv1 (fun _ => by simp) fun gid hgid => ?_
            exact ih hrest hclosed_rest (.gate gid) fun d hd hc =>
              (Finset.mem_sdiff.mp hgid).2 (by injection hc with h'; subst h'; exact hd)
          · refine Wire.evalEnv_congr hv2 (fun _ => by simp) fun gid hgid => ?_
            exact ih hrest hclosed_rest (.gate gid) fun d hd hc =>
              (Finset.mem_sdiff.mp hgid).2 (by injection hc with h'; subst h'; exact hd)
        · rw [ite_neg_eq hrg, ite_neg_eq hrg]
          exact ih hrest hclosed_rest r hr
      · have hneg : decide (g.id ∉ deadIds) = false := decide_eq_false h
        have hmem : g.id ∈ deadIds := by simpa using h
        have hne : r ≠ .gate g.id := hr g.id hmem
        rw [filter_cons_false _ g rest hneg]
        dsimp [B2Dag.evalBase]
        rw [ite_neg_eq hne]
        exact ih hrest hclosed_rest r hr

lemma sum_reads_pruneGates {n : ℕ} (deadIds : Finset ℕ) (r : BaseRef n) :
    ∀ (gs : List (GateNode n)),
      ((pruneGates deadIds gs).map (GateNode.reads r)).sum +
        ((gs.filter fun g => decide (g.id ∈ deadIds)).map (GateNode.reads r)).sum =
      (gs.map (GateNode.reads r)).sum
  | [] => rfl
  | g :: rest => by
      dsimp [pruneGates]
      have ih := sum_reads_pruneGates deadIds r rest
      unfold pruneGates at ih
      by_cases h : g.id ∈ deadIds
      · have h1 : decide (g.id ∉ deadIds) = false := decide_eq_false (not_not.mpr h)
        have h2 : decide (g.id ∈ deadIds) = true := decide_eq_true h
        rw [filter_cons_false _ g rest h1, filter_cons_true _ g rest h2]
        simp only [List.map_cons, List.sum_cons]
        omega
      · have h1 : decide (g.id ∉ deadIds) = true := decide_eq_true h
        have h2 : decide (g.id ∈ deadIds) = false := decide_eq_false h
        rw [filter_cons_true _ g rest h1, filter_cons_false _ g rest h2]
        simp only [List.map_cons, List.sum_cons]
        omega

/-- Build the replacement consumer gate `E'` in `(N3)` when `E` reads `.gate D.id` and one of
`D`'s two distinct literal inputs `(r₁, r₂)`. -/
def rewireUselessConsumer? {n : ℕ} (D E : GateNode n) : Option (GateNode n) :=
  match D.in1, D.in2, E.in1, E.in2 with
  | .lit r₁ dn₁, .lit r₂ dn₂, .lit e₁ en₁, .lit e₂ en₂ =>
      if r₁ = r₂ ∨ r₁ = .gate D.id ∨ r₂ = .gate D.id then none
      else if e₁ = .gate D.id ∧ e₂ = r₁ then
        some
          { id := E.id
            in1 := .lit r₁ 0
            in2 := .lit r₂ 0
            op := fun u₁ u₂ => E.op (D.op (u₁ + dn₁) (u₂ + dn₂) + en₁) (u₁ + en₂) }
      else if e₁ = .gate D.id ∧ e₂ = r₂ then
        some
          { id := E.id
            in1 := .lit r₁ 0
            in2 := .lit r₂ 0
            op := fun u₁ u₂ => E.op (D.op (u₁ + dn₁) (u₂ + dn₂) + en₁) (u₂ + en₂) }
      else if e₂ = .gate D.id ∧ e₁ = r₁ then
        some
          { id := E.id
            in1 := .lit r₁ 0
            in2 := .lit r₂ 0
            op := fun u₁ u₂ => E.op (u₁ + en₁) (D.op (u₁ + dn₁) (u₂ + dn₂) + en₂) }
      else if e₂ = .gate D.id ∧ e₁ = r₂ then
        some
          { id := E.id
            in1 := .lit r₁ 0
            in2 := .lit r₂ 0
            op := fun u₁ u₂ => E.op (u₂ + en₁) (D.op (u₁ + dn₁) (u₂ + dn₂) + en₂) }
      else none
  | _, _, _, _ => none

lemma rewireUselessConsumer?_spec {n : ℕ} {D E E' : GateNode n}
    (hrw : rewireUselessConsumer? D E = some E') :
    E'.id = E.id ∧
    (∀ {defined : Finset ℕ}, D.InputsValid defined → E'.InputsValid defined) ∧
    (∀ env : BaseRef n → ZMod 2, env (.gate D.id) = D.evalEnv env →
      E'.evalEnv env = E.evalEnv env) ∧
    E.reads (.gate D.id) = 1 ∧
    E'.reads (.gate D.id) = 0 ∧
    (∀ r : BaseRef n, E'.reads r = D.reads r) := by
  unfold rewireUselessConsumer? at hrw
  cases hd1 : D.in1 with
  | const _ => rw [hd1] at hrw; simp at hrw
  | lit r₁ dn₁ =>
      rw [hd1] at hrw
      cases hd2 : D.in2 with
      | const _ => rw [hd2] at hrw; simp at hrw
      | lit r₂ dn₂ =>
          rw [hd2] at hrw
          cases he1 : E.in1 with
          | const _ => rw [he1] at hrw; simp at hrw
          | lit e₁ en₁ =>
              rw [he1] at hrw
              cases he2 : E.in2 with
              | const _ => rw [he2] at hrw; simp at hrw
              | lit e₂ en₂ =>
                  rw [he2] at hrw
                  dsimp only at hrw
                  by_cases hbad : r₁ = r₂ ∨ r₁ = .gate D.id ∨ r₂ = .gate D.id
                  · rw [ite_pos_eq hbad] at hrw; nomatch hrw
                  · rw [ite_neg_eq hbad] at hrw
                    have hr1D : r₁ ≠ .gate D.id := fun h => hbad (Or.inr (Or.inl h))
                    have hr2D : r₂ ≠ .gate D.id := fun h => hbad (Or.inr (Or.inr h))
                    have hDval : ∀ {defined : Finset ℕ}, D.InputsValid defined →
                        (Wire.lit r₁ 0).Valid defined ∧ (Wire.lit r₂ 0).Valid defined := by
                      intro defined hv
                      have hv1 := hv.1; rw [hd1] at hv1
                      have hv2 := hv.2; rw [hd2] at hv2
                      exact ⟨by cases r₁ <;> exact hv1, by cases r₂ <;> exact hv2⟩
                    by_cases hc1 : e₁ = .gate D.id ∧ e₂ = r₁
                    · rw [ite_pos_eq hc1] at hrw
                      injection hrw with hE'; subst hE'
                      rcases hc1 with ⟨rfl, rfl⟩
                      refine ⟨rfl, hDval, fun env hD => ?_, ?_, ?_, ?_⟩
                      · simp [GateNode.evalEnv, Wire.evalEnv, hd1, hd2, he1, he2, hD]
                      · simp [GateNode.reads, he1, he2, Wire.reads, hr1D]
                      · simp [GateNode.reads, Wire.reads, hr1D, hr2D]
                      · intro r; simp [GateNode.reads, hd1, hd2, Wire.reads]
                    · rw [ite_neg_eq hc1] at hrw
                      by_cases hc2 : e₁ = .gate D.id ∧ e₂ = r₂
                      · rw [ite_pos_eq hc2] at hrw
                        injection hrw with hE'; subst hE'
                        rcases hc2 with ⟨rfl, rfl⟩
                        refine ⟨rfl, hDval, fun env hD => ?_, ?_, ?_, ?_⟩
                        · simp [GateNode.evalEnv, Wire.evalEnv, hd1, hd2, he1, he2, hD]
                        · simp [GateNode.reads, he1, he2, Wire.reads, hr2D]
                        · simp [GateNode.reads, Wire.reads, hr1D, hr2D]
                        · intro r; simp [GateNode.reads, hd1, hd2, Wire.reads]
                      · rw [ite_neg_eq hc2] at hrw
                        by_cases hc3 : e₂ = .gate D.id ∧ e₁ = r₁
                        · rw [ite_pos_eq hc3] at hrw
                          injection hrw with hE'; subst hE'
                          rcases hc3 with ⟨rfl, rfl⟩
                          refine ⟨rfl, hDval, fun env hD => ?_, ?_, ?_, ?_⟩
                          · simp [GateNode.evalEnv, Wire.evalEnv, hd1, hd2, he1, he2, hD]
                          · simp [GateNode.reads, he1, he2, Wire.reads, hr1D]
                          · simp [GateNode.reads, Wire.reads, hr1D, hr2D]
                          · intro r; simp [GateNode.reads, hd1, hd2, Wire.reads]
                        · rw [ite_neg_eq hc3] at hrw
                          by_cases hc4 : e₂ = .gate D.id ∧ e₁ = r₂
                          · rw [ite_pos_eq hc4] at hrw
                            injection hrw with hE'; subst hE'
                            rcases hc4 with ⟨rfl, rfl⟩
                            refine ⟨rfl, hDval, fun env hD => ?_, ?_, ?_, ?_⟩
                            · simp [GateNode.evalEnv, Wire.evalEnv, hd1, hd2, he1, he2, hD]
                            · simp [GateNode.reads, he1, he2, Wire.reads, hr2D]
                            · simp [GateNode.reads, Wire.reads, hr1D, hr2D]
                            · intro r; simp [GateNode.reads, hd1, hd2, Wire.reads]
                          · rw [ite_neg_eq hc4] at hrw
                            nomatch hrw

/-- Replace the gate having `id = targetId` in place with `gNew` (`gNew.id = targetId`). -/
def replaceGateInList {n : ℕ} (targetId : ℕ) (gNew : GateNode n) :
    List (GateNode n) → List (GateNode n)
  | [] => []
  | g :: rest =>
      if g.id = targetId then gNew :: rest
      else g :: replaceGateInList targetId gNew rest

lemma gateIds_replaceGateInList {n : ℕ} (targetId : ℕ) {gNew : GateNode n}
    (hid : gNew.id = targetId) :
    ∀ (gs : List (GateNode n)),
      gateIds (replaceGateInList targetId gNew gs) = gateIds gs
  | [] => rfl
  | g :: rest => by
      dsimp [replaceGateInList]
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h, gateIds_cons, gateIds_cons, hid, h]
      · rw [ite_neg_eq h, gateIds_cons, gateIds_cons, gateIds_replaceGateInList targetId hid rest]

lemma length_replaceGateInList {n : ℕ} (targetId : ℕ) (gNew : GateNode n) :
    ∀ (gs : List (GateNode n)),
      (replaceGateInList targetId gNew gs).length = gs.length
  | [] => rfl
  | g :: rest => by
      dsimp [replaceGateInList]
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h]; rfl
      · rw [ite_neg_eq h]
        dsimp only [List.length_cons]
        rw [length_replaceGateInList targetId gNew rest]

lemma mem_of_findGateSuffix_rest {n : ℕ} {targetId : ℕ} {gs : List (GateNode n)}
    {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId gs = some (g₀, rest₀))
    {d : GateNode n} (hd : d ∈ rest₀) :
    d ∈ gs := by
  induction gs with
  | nil => simp [findGateSuffix] at hf
  | cons g rest ih =>
      dsimp [findGateSuffix] at hf
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h] at hf
        cases hf
        exact List.mem_cons_of_mem _ hd
      · rw [ite_neg_eq h] at hf
        exact List.mem_cons_of_mem _ (ih hf)

lemma mem_replaceGateInList_of_ne {n : ℕ} {targetId : ℕ} (gNew : GateNode n)
    {gs : List (GateNode n)} {d : GateNode n} (hd : d ∈ gs) (hne : d.id ≠ targetId) :
    d ∈ replaceGateInList targetId gNew gs := by
  induction gs with
  | nil => nomatch hd
  | cons g rest ih =>
      dsimp [replaceGateInList]
      rcases List.mem_cons.mp hd with rfl | hm
      · rw [ite_neg_eq hne]
        exact List.mem_cons_self ..
      · by_cases h : g.id = targetId
        · rw [ite_pos_eq h]; exact List.mem_cons_of_mem _ hm
        · rw [ite_neg_eq h]; exact List.mem_cons_of_mem _ (ih hm)

lemma gatesWF_replaceGateInList {n : ℕ} {targetId : ℕ} {gNew : GateNode n}
    (hid : gNew.id = targetId) {gs : List (GateNode n)} (hwf : GatesWF gs)
    {gOld : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId gs = some (gOld, rest₀))
    (hval_new : gNew.InputsValid (gateIds rest₀)) :
    GatesWF (replaceGateInList targetId gNew gs) := by
  induction gs with
  | nil => simp [findGateSuffix] at hf
  | cons g rest ih =>
      obtain ⟨hnot, hval, hrest⟩ := hwf
      dsimp [findGateSuffix] at hf
      dsimp [replaceGateInList]
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h] at hf ⊢
        cases hf
        dsimp [GatesWF]
        rw [hid]
        rw [h] at hnot
        exact ⟨hnot, hval_new, hrest⟩
      · rw [ite_neg_eq h] at hf ⊢
        dsimp [GatesWF]
        rw [gateIds_replaceGateInList targetId hid rest]
        exact ⟨hnot, hval, ih hrest hf⟩

lemma evalBase_replaceGateInList {n : ℕ} (x : Fin n → ZMod 2)
    {targetId : ℕ} {gNew : GateNode n} (hid : gNew.id = targetId)
    {gs : List (GateNode n)} (hwf : GatesWF gs)
    {gOld : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId gs = some (gOld, rest₀))
    (heq_new : gNew.evalEnv (B2Dag.evalBase x rest₀) = gOld.evalEnv (B2Dag.evalBase x rest₀)) :
    ∀ r : BaseRef n,
      B2Dag.evalBase x (replaceGateInList targetId gNew gs) r = B2Dag.evalBase x gs r := by
  induction gs with
  | nil => simp [findGateSuffix] at hf
  | cons g rest ih =>
      obtain ⟨_, _, hrest⟩ := hwf
      dsimp [findGateSuffix] at hf
      dsimp [replaceGateInList]
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h] at hf ⊢
        cases hf
        intro r
        dsimp [B2Dag.evalBase]
        rw [hid, h, heq_new]
      · rw [ite_neg_eq h] at hf ⊢
        intro r
        dsimp [B2Dag.evalBase]
        have hih := ih hrest hf
        have hge : g.evalEnv (B2Dag.evalBase x (replaceGateInList targetId gNew rest)) =
            g.evalEnv (B2Dag.evalBase x rest) := by
          unfold GateNode.evalEnv
          have hw1 : g.in1.evalEnv (B2Dag.evalBase x (replaceGateInList targetId gNew rest)) =
              g.in1.evalEnv (B2Dag.evalBase x rest) := by
            cases g.in1 with
            | const _ => rfl
            | lit src neg => dsimp [Wire.evalEnv]; rw [hih src]
          have hw2 : g.in2.evalEnv (B2Dag.evalBase x (replaceGateInList targetId gNew rest)) =
              g.in2.evalEnv (B2Dag.evalBase x rest) := by
            cases g.in2 with
            | const _ => rfl
            | lit src neg => dsimp [Wire.evalEnv]; rw [hih src]
          rw [hw1, hw2]
        rw [hge, hih r]

lemma sum_reads_replaceGateInList {n : ℕ} {targetId : ℕ} (gNew : GateNode n) (r : BaseRef n)
    {gs : List (GateNode n)} (hwf : GatesWF gs)
    {gOld : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId gs = some (gOld, rest₀)) :
    ((replaceGateInList targetId gNew gs).map (GateNode.reads r)).sum + gOld.reads r =
      (gs.map (GateNode.reads r)).sum + gNew.reads r := by
  induction gs with
  | nil => simp [findGateSuffix] at hf
  | cons g rest ih =>
      obtain ⟨_, _, hrest⟩ := hwf
      dsimp [findGateSuffix] at hf
      dsimp [replaceGateInList]
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h] at hf ⊢
        cases hf
        simp only [List.map_cons, List.sum_cons]
        omega
      · rw [ite_neg_eq h] at hf ⊢
        simp only [List.map_cons, List.sum_cons]
        have hih := ih hrest hf
        omega

namespace B2Dag

/-- Prune a closed dead set of gate IDs `deadIds` from `C`. -/
def pruneDeadSet {n : ℕ} (C : B2Dag n) (deadIds : Finset ℕ) : B2Dag n where
  gates := pruneGates deadIds C.gates
  out := C.out

lemma pruneDeadSet_wf {n : ℕ} {C : B2Dag n} (hWF : C.WF) {deadIds : Finset ℕ}
    (hclosed_gates : ∀ g ∈ C.gates, g.id ∉ deadIds → ∀ gid ∈ deadIds, g.reads (.gate gid) = 0)
    (hclosed_out : ∀ gid ∈ deadIds, C.out.reads (.gate gid) = 0) :
    (C.pruneDeadSet deadIds).WF := by
  refine ⟨gatesWF_pruneGates hWF.1 hclosed_gates, ?_⟩
  dsimp [pruneDeadSet]
  rw [gateIds_pruneGates]
  exact wire_valid_sdiff_of_reads_zero hWF.2 hclosed_out

lemma pruneDeadSet_eval {n : ℕ} {C : B2Dag n} (hWF : C.WF) {deadIds : Finset ℕ}
    (hclosed_gates : ∀ g ∈ C.gates, g.id ∉ deadIds → ∀ gid ∈ deadIds, g.reads (.gate gid) = 0)
    (hclosed_out : ∀ gid ∈ deadIds, C.out.reads (.gate gid) = 0) :
    ∀ x : Fin n → ZMod 2, (C.pruneDeadSet deadIds).eval x = C.eval x := by
  intro x
  unfold eval pruneDeadSet
  dsimp
  have hv_out : C.out.Valid (gateIds C.gates \ deadIds) :=
    wire_valid_sdiff_of_reads_zero hWF.2 hclosed_out
  refine Wire.evalEnv_congr hv_out (fun _ => by simp) fun gid hgid => ?_
  exact evalBase_pruneGates x hWF.1 hclosed_gates (.gate gid) fun d hd hc =>
    (Finset.mem_sdiff.mp hgid).2 (by injection hc with h'; subst h'; exact hd)

lemma pruneDeadSet_length {n : ℕ} {C : B2Dag n} (hWF : C.WF) {deadIds : Finset ℕ}
    (hsub : deadIds ⊆ gateIds C.gates) :
    (C.pruneDeadSet deadIds).gates.length + deadIds.card = C.gates.length :=
  length_pruneGates_add_card hWF.1 hsub

lemma pruneDeadSet_outdeg_le {n : ℕ} (C : B2Dag n) (deadIds : Finset ℕ) (r : BaseRef n) :
    (C.pruneDeadSet deadIds).outdeg r ≤ C.outdeg r := by
  have h := sum_reads_pruneGates deadIds r C.gates
  unfold pruneDeadSet outdeg
  dsimp
  omega

lemma pruneDeadSet_usedVars_subset {n : ℕ} (C : B2Dag n) (deadIds : Finset ℕ) :
    (C.pruneDeadSet deadIds).usedVars ⊆ C.usedVars := by
  intro v hv
  simp only [usedVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  have hle : (C.pruneDeadSet deadIds).varDeg v ≤ C.varDeg v :=
    C.pruneDeadSet_outdeg_le deadIds (.var v)
  have hout : (C.pruneDeadSet deadIds).out = C.out := rfl
  rw [hout] at hv
  omega

/-- **(N1) Dead-Gate Removal Step**: delete the first internal gate `g` with `out.reads = 0` and
`outdeg = 0`. -/
def stepN1 {n : ℕ} (C : B2Dag n) : Option (B2Dag n) :=
  match C.gates.find? fun g =>
      decide (C.out.reads (.gate g.id) = 0 ∧ C.outdeg (.gate g.id) = 0) with
  | none => none
  | some g => some (C.pruneDeadSet {g.id})

lemma stepN1_spec {n : ℕ} {C C' : B2Dag n} (hWF : C.WF) (hs : C.stepN1 = some C') :
    C'.WF ∧
    C'.gates.length < C.gates.length ∧
    (∀ x : Fin n → ZMod 2, C'.eval x = C.eval x) ∧
    C'.usedVars ⊆ C.usedVars ∧
    C'.mu ≤ C.mu ∧
    (C'.isNontrivial = true → (4 : ℝ) / 5 ≤ C.mu - C'.mu) := by
  unfold stepN1 at hs
  let pred : GateNode n → Bool := fun g =>
    decide (C.out.reads (.gate g.id) = 0 ∧ C.outdeg (.gate g.id) = 0)
  cases hf : C.gates.find? pred with
  | none =>
      change (match C.gates.find? pred with | none => none | some g => _) = some C' at hs
      rw [hf] at hs; nomatch hs
  | some g₀ =>
      change (match C.gates.find? pred with | none => none | some g => _) = some C' at hs
      rw [hf] at hs
      injection hs with hC'
      subst hC'
      have hmem : g₀ ∈ C.gates := List.mem_of_find?_eq_some hf
      have hdec : pred g₀ = true := List.find?_some hf
      obtain ⟨hout0, hdeg0⟩ := of_decide_eq_true hdec
      have hclosed_gates :
          ∀ g ∈ C.gates, g.id ∉ ({g₀.id} : Finset ℕ) →
            ∀ gid ∈ ({g₀.id} : Finset ℕ), g.reads (.gate gid) = 0 := by
        intro g hg _ gid hgid
        rcases Finset.mem_singleton.mp hgid with rfl
        have hle : g.reads (.gate g₀.id) ≤ C.outdeg (.gate g₀.id) :=
          List.le_sum_of_mem (List.mem_map_of_mem hg)
        omega
      have hclosed_out : ∀ gid ∈ ({g₀.id} : Finset ℕ), C.out.reads (.gate gid) = 0 := by
        intro gid hgid
        rcases Finset.mem_singleton.mp hgid with rfl
        exact hout0
      have hsub : ({g₀.id} : Finset ℕ) ⊆ gateIds C.gates := by
        intro gid hgid
        rcases Finset.mem_singleton.mp hgid with rfl
        exact mem_gateIds_iff.mpr ⟨g₀, hmem, rfl⟩
      have hlen_eq := C.pruneDeadSet_length hWF hsub
      rw [Finset.card_singleton] at hlen_eq
      refine ⟨C.pruneDeadSet_wf hWF hclosed_gates hclosed_out, by omega,
        C.pruneDeadSet_eval hWF hclosed_gates hclosed_out,
        C.pruneDeadSet_usedVars_subset {g₀.id}, ?_, ?_⟩
      · by_cases hnt' : (C.pruneDeadSet {g₀.id}).isNontrivial = true
        · have hntC : C.isNontrivial = true := by
            rw [isNontrivial_iff]; intro hnil; rw [hnil] at hlen_eq; simp at hlen_eq
          rw [mu_eq_of_nontrivial hnt', mu_eq_of_nontrivial hntC]
          have hsum_le :
              (∑ v : Fin n, varWeight ((C.pruneDeadSet {g₀.id}).varDeg v)) ≤
                ∑ v : Fin n, varWeight (C.varDeg v) :=
            Finset.sum_le_sum fun v _ => varWeight_mono (C.pruneDeadSet_outdeg_le {g₀.id} (.var v))
          have hlen_cast :
              ((C.pruneDeadSet {g₀.id}).gates.length : ℝ) + 1 = (C.gates.length : ℝ) := by
            exact_mod_cast hlen_eq
          linarith
        · have hnil' : (C.pruneDeadSet {g₀.id}).gates = [] := by
            by_contra hne; exact hnt' ((isNontrivial_iff _).mpr hne)
          have h0 : (C.pruneDeadSet {g₀.id}).mu = 0 := by simp [mu, hnil']
          rw [h0]; exact C.mu_nonneg
      · intro hnt'
        have hntC : C.isNontrivial = true := by
          rw [isNontrivial_iff]; intro hnil; rw [hnil] at hlen_eq; simp at hlen_eq
        rw [mu_eq_of_nontrivial hntC, mu_eq_of_nontrivial hnt']
        have hsum_le :
            (∑ v : Fin n, varWeight ((C.pruneDeadSet {g₀.id}).varDeg v)) ≤
              ∑ v : Fin n, varWeight (C.varDeg v) :=
          Finset.sum_le_sum fun v _ => varWeight_mono (C.pruneDeadSet_outdeg_le {g₀.id} (.var v))
        have hlen_cast :
            ((C.pruneDeadSet {g₀.id}).gates.length : ℝ) + 1 = (C.gates.length : ℝ) := by
          exact_mod_cast hlen_eq
        linarith

/-- **(N2) Collapsible-Gate Folding Step**: fold the first internal gate `g` with
`classifyGate g = .collapsible w`. -/
def stepN2 {n : ℕ} (C : B2Dag n) : Option (B2Dag n) :=
  let rec go : List (GateNode n) → Option (B2Dag n)
    | [] => none
    | g :: rest =>
        match classifyGate g with
        | .collapsible w => some (C.foldGate g.id w)
        | _ => go rest
  go C.gates

lemma findGateSuffix_of_mem_wf {n : ℕ} {gs : List (GateNode n)} (hwf : GatesWF gs)
    {g : GateNode n} (hg : g ∈ gs) :
    ∃ rest₀ : List (GateNode n), findGateSuffix g.id gs = some (g, rest₀) := by
  induction gs with
  | nil => nomatch hg
  | cons g₀ rest ih =>
      obtain ⟨hnot, _, hrest⟩ := hwf
      dsimp [findGateSuffix]
      rcases List.mem_cons.mp hg with h_eq | hmem
      · rw [h_eq, ite_pos_eq rfl]
        exact ⟨rest, rfl⟩
      · have hne : g₀.id ≠ g.id := fun hc => hnot (mem_gateIds_iff.mpr ⟨g, hmem, hc.symm⟩)
        rw [ite_neg_eq hne]
        exact ih hrest hmem

lemma stepN2_spec {n : ℕ} {C C' : B2Dag n} (hWF : C.WF) (hs : C.stepN2 = some C') :
    C'.WF ∧
    C'.gates.length < C.gates.length ∧
    (∀ x : Fin n → ZMod 2, C'.eval x = C.eval x) ∧
    C'.usedVars ⊆ C.usedVars ∧
    C'.mu ≤ C.mu ∧
    (C'.isNontrivial = true → (4 : ℝ) / 5 ≤ C.mu - C'.mu) := by
  unfold stepN2 at hs
  have hfind : ∀ (sub : List (GateNode n)),
      (∀ g ∈ sub, g ∈ C.gates) →
      stepN2.go C sub = some C' →
      ∃ g ∈ C.gates, ∃ w : Wire n,
        classifyGate g = .collapsible w ∧ C' = C.foldGate g.id w := by
    intro sub hsub hgo
    induction sub with
    | nil => simp [stepN2.go] at hgo
    | cons g rest ih =>
        dsimp [stepN2.go] at hgo
        cases hcl : classifyGate g with
        | collapsible w =>
            rw [hcl] at hgo
            injection hgo with hC'
            exact ⟨g, hsub g (List.mem_cons_self ..), w, hcl, hC'.symm⟩
        | xor2 _ _ _ =>
            rw [hcl] at hgo
            exact ih (fun g' hg' => hsub g' (List.mem_cons_of_mem _ hg')) hgo
        | and2 _ _ _ _ _ =>
            rw [hcl] at hgo
            exact ih (fun g' hg' => hsub g' (List.mem_cons_of_mem _ hg')) hgo
  obtain ⟨g₀, hg₀_mem, w, hcl, rfl⟩ := hfind C.gates (fun _ h => h) hs
  obtain ⟨rest₀, hf⟩ := findGateSuffix_of_mem_wf hWF.1 hg₀_mem
  obtain ⟨_, _, _, hval₀, _, _, _⟩ := findGateSuffix_some_props hWF.1 hf
  obtain ⟨heval_w, hvalid_w, hreads_w⟩ := classifyGate_collapsible_spec hcl
  have hw_val : w.Valid (gateIds rest₀) := hvalid_w hval₀
  have hlen := C.foldGate_gates_length hWF w hf
  have hmu := C.foldGate_mu_drop hWF hf (fun v hv => hreads_w (.var v) hv)
  exact ⟨C.foldGate_wf hWF hf hw_val, by omega,
    C.foldGate_eval hWF hf hw_val (fun x => (heval_w _).symm),
    C.foldGate_usedVars_subset hWF hf (fun v hv => hreads_w (.var v) hv),
    hmu.1, hmu.2⟩

/-- **(N3) Useless `1`-Gate Rewiring Step**: scan for a consumer gate `E` and an earlier `1`-gate
`D ∈ rest_E` (`C.out.reads (.gate D.id) = 0`, `C.outdeg (.gate D.id) = 1`) sharing an input with
`E`, rewire `E` to `E'`, and prune the now-dead `{D.id}`. -/
def stepN3 {n : ℕ} (C : B2Dag n) : Option (B2Dag n) :=
  let rec findD (E : GateNode n) : List (GateNode n) → Option (B2Dag n)
    | [] => none
    | D :: restD =>
        if C.out.reads (.gate D.id) = 0 ∧ C.outdeg (.gate D.id) = 1 then
          match rewireUselessConsumer? D E with
          | some E' =>
              let C₁ : B2Dag n :=
                { gates := replaceGateInList E.id E' C.gates
                  out := C.out }
              some (C₁.pruneDeadSet {D.id})
          | none => findD E restD
        else
          findD E restD
  let rec scanE : List (GateNode n) → Option (B2Dag n)
    | [] => none
    | E :: restE =>
        match findD E restE with
        | some C' => some C'
        | none => scanE restE
  scanE C.gates

lemma stepN3_spec {n : ℕ} {C C' : B2Dag n} (hWF : C.WF) (hs : C.stepN3 = some C') :
    C'.WF ∧
    C'.gates.length < C.gates.length ∧
    (∀ x : Fin n → ZMod 2, C'.eval x = C.eval x) ∧
    C'.usedVars ⊆ C.usedVars ∧
    C'.mu ≤ C.mu ∧
    (C'.isNontrivial = true → (4 : ℝ) / 5 ≤ C.mu - C'.mu) := by
  unfold stepN3 at hs
  have hfindD : ∀ (E : GateNode n) (subD : List (GateNode n)) {C_out : B2Dag n},
      stepN3.findD C E subD = some C_out →
      ∃ D ∈ subD, ∃ E' : GateNode n,
        C.out.reads (.gate D.id) = 0 ∧
        C.outdeg (.gate D.id) = 1 ∧
        rewireUselessConsumer? D E = some E' ∧
        C_out = ({ gates := replaceGateInList E.id E' C.gates, out := C.out } : B2Dag n).pruneDeadSet
          {D.id} := by
    intro E subD C_out hf
    induction subD with
    | nil => simp [stepN3.findD] at hf
    | cons D restD ih =>
        dsimp [stepN3.findD] at hf
        by_cases hc : C.out.reads (.gate D.id) = 0 ∧ C.outdeg (.gate D.id) = 1
        · rw [ite_pos_eq hc] at hf
          cases hrw : rewireUselessConsumer? D E with
          | some E' =>
              rw [hrw] at hf
              injection hf with hEq
              exact ⟨D, List.mem_cons_self .., E', hc.1, hc.2, hrw, hEq.symm⟩
          | none =>
              rw [hrw] at hf
              obtain ⟨D', hD', rest⟩ := ih hf
              exact ⟨D', List.mem_cons_of_mem _ hD', rest⟩
        · rw [ite_neg_eq hc] at hf
          obtain ⟨D', hD', rest⟩ := ih hf
          exact ⟨D', List.mem_cons_of_mem _ hD', rest⟩
  have hscanE : ∀ (subE : List (GateNode n)),
      GatesWF subE →
      (∀ E restE, findGateSuffix E.id subE = some (E, restE) →
        findGateSuffix E.id C.gates = some (E, restE)) →
      stepN3.scanE C subE = some C' →
      ∃ (E : GateNode n) (restE : List (GateNode n)) (D : GateNode n) (E' : GateNode n),
        findGateSuffix E.id C.gates = some (E, restE) ∧
        D ∈ restE ∧
        C.out.reads (.gate D.id) = 0 ∧
        C.outdeg (.gate D.id) = 1 ∧
        rewireUselessConsumer? D E = some E' ∧
        C' = ({ gates := replaceGateInList E.id E' C.gates, out := C.out } : B2Dag n).pruneDeadSet
          {D.id} := by
    intro subE hwfE hsuf hsc
    induction subE with
    | nil => simp [stepN3.scanE] at hsc
    | cons E restE ih =>
        obtain ⟨hnotE, _, hwfRest⟩ := hwfE
        dsimp [stepN3.scanE] at hsc
        cases hfd : stepN3.findD C E restE with
        | some C_out =>
            rw [hfd] at hsc
            injection hsc with hEq; subst hEq
            obtain ⟨D, hD_mem, E', hout0, hdeg1, hrw, hCout⟩ := hfindD E restE hfd
            have hfE : findGateSuffix E.id C.gates = some (E, restE) :=
              hsuf E restE (by simp [findGateSuffix])
            exact ⟨E, restE, D, E', hfE, hD_mem, hout0, hdeg1, hrw, hCout⟩
        | none =>
            rw [hfd] at hsc
            refine ih hwfRest (fun E₁ r₁ hf₁ => hsuf E₁ r₁ ?_) hsc
            dsimp [findGateSuffix]
            obtain ⟨hm₁, _, _, _, _, _, _⟩ := findGateSuffix_some_props hwfRest hf₁
            have hne : E.id ≠ E₁.id := fun hc => hnotE (mem_gateIds_iff.mpr ⟨E₁, hm₁, hc.symm⟩)
            rw [ite_neg_eq hne]
            exact hf₁
  obtain ⟨E, restE, D, E', hfE, hD_in_restE, hout0, hdeg1, hrw, hC'_eq⟩ :=
    hscanE C.gates hWF.1 (fun _ _ h => h) hs
  obtain ⟨_, _, _, _, hwfRestE, hE_not_restE, _⟩ := findGateSuffix_some_props hWF.1 hfE
  obtain ⟨hid_E', hval_E', heval_E', hE_readD, hE'_readD, hE'_reads_eq_D⟩ :=
    rewireUselessConsumer?_spec hrw
  have hD_val_restE : D.InputsValid (gateIds restE) := inputsValid_of_mem_wf hwfRestE hD_in_restE
  have hE'_val_restE : E'.InputsValid (gateIds restE) := hval_E' hD_val_restE
  let C₁ : B2Dag n := { gates := replaceGateInList E.id E' C.gates, out := C.out }
  have hC'_def : C' = C₁.pruneDeadSet {D.id} := hC'_eq
  rw [hC'_def]
  have hWF₁ : C₁.WF := by
    refine ⟨gatesWF_replaceGateInList hid_E' hWF.1 hfE hE'_val_restE, ?_⟩
    change C.out.Valid (gateIds (replaceGateInList E.id E' C.gates))
    rw [gateIds_replaceGateInList E.id hid_E' C.gates]
    exact hWF.2
  have heval₁ : ∀ x : Fin n → ZMod 2, C₁.eval x = C.eval x := by
    intro x
    have hD_eval_restE : evalBase x restE (.gate D.id) = D.evalEnv (evalBase x restE) :=
      evalBase_eq_of_mem x hwfRestE hD_in_restE
    have hE'_eq_E : E'.evalEnv (evalBase x restE) = E.evalEnv (evalBase x restE) :=
      heval_E' (evalBase x restE) hD_eval_restE
    have hbase := evalBase_replaceGateInList x hid_E' hWF.1 hfE hE'_eq_E
    unfold eval
    change C.out.evalEnv (evalBase x (replaceGateInList E.id E' C.gates)) = _
    refine Wire.evalEnv_congr hWF₁.2 (fun i => hbase (.var i)) fun gid _ => hbase (.gate gid)
  have houtdeg₁_D : C₁.outdeg (.gate D.id) = 0 := by
    have hsum := sum_reads_replaceGateInList E' (.gate D.id) hWF.1 hfE
    change ((replaceGateInList E.id E' C.gates).map (GateNode.reads (.gate D.id))).sum = 0
    have hcdeg : (C.gates.map (GateNode.reads (.gate D.id))).sum = 1 := hdeg1
    omega
  have hclosed₁_gates :
      ∀ g ∈ C₁.gates, g.id ∉ ({D.id} : Finset ℕ) →
        ∀ gid ∈ ({D.id} : Finset ℕ), g.reads (.gate gid) = 0 := by
    intro g hg _ gid hgid
    rcases Finset.mem_singleton.mp hgid with rfl
    have hle : g.reads (.gate D.id) ≤ C₁.outdeg (.gate D.id) :=
      List.le_sum_of_mem (List.mem_map_of_mem hg)
    omega
  have hclosed₁_out : ∀ gid ∈ ({D.id} : Finset ℕ), C₁.out.reads (.gate gid) = 0 := by
    intro gid hgid
    rcases Finset.mem_singleton.mp hgid with rfl
    exact hout0
  have hD_in_C : D ∈ C.gates := mem_of_findGateSuffix_rest hfE hD_in_restE
  have hD_ne_E : D.id ≠ E.id := fun hc =>
    hE_not_restE (mem_gateIds_iff.mpr ⟨D, hD_in_restE, hc⟩)
  have hD_mem1 : D ∈ C₁.gates := mem_replaceGateInList_of_ne E' hD_in_C hD_ne_E
  have hsubD : ({D.id} : Finset ℕ) ⊆ gateIds C₁.gates := by
    intro gid hgid
    rcases Finset.mem_singleton.mp hgid with rfl
    exact mem_gateIds_iff.mpr ⟨D, hD_mem1, rfl⟩
  have hlen₁ : C₁.gates.length = C.gates.length := length_replaceGateInList E.id E' C.gates
  have hlen_prune := C₁.pruneDeadSet_length hWF₁ hsubD
  rw [Finset.card_singleton, hlen₁] at hlen_prune
  have hvarDeg_le : ∀ v : Fin n, (C₁.pruneDeadSet {D.id}).varDeg v ≤ C.varDeg v := by
    intro v
    have hrep : (C₁.gates.map (GateNode.reads (.var v))).sum + E.reads (.var v) =
        (C.gates.map (GateNode.reads (.var v))).sum + E'.reads (.var v) :=
      sum_reads_replaceGateInList E' (.var v) hWF.1 hfE
    have hpr : ((C₁.pruneDeadSet {D.id}).gates.map (GateNode.reads (.var v))).sum +
        ((C₁.gates.filter fun g => decide (g.id ∈ ({D.id} : Finset ℕ))).map
          (GateNode.reads (.var v))).sum =
        (C₁.gates.map (GateNode.reads (.var v))).sum :=
      sum_reads_pruneGates ({D.id} : Finset ℕ) (.var v) C₁.gates
    have hD_in_C1 : D ∈ C₁.gates.filter (fun g => decide (g.id ∈ ({D.id} : Finset ℕ))) :=
      List.mem_filter.mpr ⟨hD_mem1, decide_eq_true (Finset.mem_singleton_self _)⟩
    have hD_reads_le :
        D.reads (.var v) ≤
          ((C₁.gates.filter fun g => decide (g.id ∈ ({D.id} : Finset ℕ))).map
            (GateNode.reads (.var v))).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hD_in_C1)
    have hED : E'.reads (.var v) = D.reads (.var v) := hE'_reads_eq_D (.var v)
    change ((C₁.pruneDeadSet {D.id}).gates.map (GateNode.reads (.var v))).sum ≤
      (C.gates.map (GateNode.reads (.var v))).sum
    omega
  refine ⟨C₁.pruneDeadSet_wf hWF₁ hclosed₁_gates hclosed₁_out, by omega,
    fun x => (C₁.pruneDeadSet_eval hWF₁ hclosed₁_gates hclosed₁_out x).trans (heval₁ x),
    ?_, ?_, ?_⟩
  · intro v hv
    simp only [usedVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hle := hvarDeg_le v
    have hout_eq : (C₁.pruneDeadSet {D.id}).out = C.out := rfl
    rw [hout_eq] at hv
    omega
  · by_cases hnt' : (C₁.pruneDeadSet {D.id}).isNontrivial = true
    · have hntC : C.isNontrivial = true := by
        rw [isNontrivial_iff]; intro hnil; rw [hnil] at hlen_prune; simp at hlen_prune
      rw [mu_eq_of_nontrivial hnt', mu_eq_of_nontrivial hntC]
      have hsum_le :
          (∑ v : Fin n, varWeight ((C₁.pruneDeadSet {D.id}).varDeg v)) ≤
            ∑ v : Fin n, varWeight (C.varDeg v) :=
        Finset.sum_le_sum fun v _ => varWeight_mono (hvarDeg_le v)
      have hlen_cast :
          ((C₁.pruneDeadSet {D.id}).gates.length : ℝ) + 1 = (C.gates.length : ℝ) := by
        exact_mod_cast hlen_prune
      linarith
    · have hnil' : (C₁.pruneDeadSet {D.id}).gates = [] := by
        by_contra hne; exact hnt' ((isNontrivial_iff _).mpr hne)
      have h0 : (C₁.pruneDeadSet {D.id}).mu = 0 := by simp [mu, hnil']
      rw [h0]; exact C.mu_nonneg
  · intro hnt'
    have hntC : C.isNontrivial = true := by
      rw [isNontrivial_iff]; intro hnil; rw [hnil] at hlen_prune; simp at hlen_prune
    rw [mu_eq_of_nontrivial hntC, mu_eq_of_nontrivial hnt']
    have hsum_le :
        (∑ v : Fin n, varWeight ((C₁.pruneDeadSet {D.id}).varDeg v)) ≤
          ∑ v : Fin n, varWeight (C.varDeg v) :=
      Finset.sum_le_sum fun v _ => varWeight_mono (hvarDeg_le v)
    have hlen_cast :
        ((C₁.pruneDeadSet {D.id}).gates.length : ℝ) + 1 = (C.gates.length : ℝ) := by
      exact_mod_cast hlen_prune
    linarith

end B2Dag

/-! ## Section 5a: Fresh `XOR`-Chains and Pure-Affine Variable Substitution (`substAffine`) -/

/-- Build an exclusive `1-xor` chain of `vs.length - 1` gates starting at gate ID `baseId`
computing `(vs.map x).sum`. -/
def buildXorChain {n : ℕ} (baseId : ℕ) : List (Fin n) → List (GateNode n) × Wire n
  | [] => ([], .const 0)
  | [v] => ([], .lit (.var v) 0)
  | v :: v₂ :: rest =>
      let sub := buildXorChain baseId (v₂ :: rest)
      let gid := baseId + rest.length
      ({ id := gid
         op := (· + ·)
         in1 := .lit (.var v) 0
         in2 := sub.2 } :: sub.1,
       .lit (.gate gid) 0)

lemma buildXorChain_length {n : ℕ} (baseId : ℕ) :
    ∀ (vs : List (Fin n)), (buildXorChain baseId vs).1.length = vs.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: v₂ :: rest => by
      dsimp [buildXorChain]
      rw [buildXorChain_length baseId (v₂ :: rest)]
      simp

lemma buildXorChain_gateIds_bounds {n : ℕ} (baseId : ℕ) :
    ∀ (vs : List (Fin n)) {gid : ℕ},
      gid ∈ gateIds (buildXorChain baseId vs).1 →
        baseId ≤ gid ∧ gid < baseId + (vs.length - 1)
  | [], _, h => by simp [buildXorChain] at h
  | [_], _, h => by simp [buildXorChain] at h
  | _ :: v₂ :: rest, gid, h => by
      dsimp [buildXorChain] at h
      rw [gateIds_cons] at h
      rcases Finset.mem_insert.mp h with rfl | hsub
      · simp
      · have hb := buildXorChain_gateIds_bounds baseId (v₂ :: rest) hsub
        simp at hb ⊢
        omega

lemma buildXorChain_wf {n : ℕ} (baseId : ℕ) :
    ∀ (vs : List (Fin n)),
      GatesWF (buildXorChain baseId vs).1 ∧
      (buildXorChain baseId vs).2.Valid (gateIds (buildXorChain baseId vs).1)
  | [] => ⟨trivial, trivial⟩
  | [_] => ⟨trivial, trivial⟩
  | v :: v₂ :: rest => by
      obtain ⟨hwf_sub, hval_sub⟩ := buildXorChain_wf baseId (v₂ :: rest)
      dsimp [buildXorChain, GatesWF]
      refine ⟨⟨?_, ⟨trivial, hval_sub⟩, hwf_sub⟩, ?_⟩
      · intro hmem
        have hb := buildXorChain_gateIds_bounds baseId (v₂ :: rest) hmem
        have : baseId + rest.length < baseId + rest.length := by simpa using hb.2
        omega
      · dsimp [Wire.Valid]
        rw [gateIds_cons]
        exact Finset.mem_insert_self _ _

lemma buildXorChain_eval {n : ℕ} (baseId : ℕ) (x : Fin n → ZMod 2) :
    ∀ (vs : List (Fin n)),
      (buildXorChain baseId vs).2.evalEnv (B2Dag.evalBase x (buildXorChain baseId vs).1) =
        (vs.map x).sum
  | [] => by simp [buildXorChain, Wire.evalEnv]
  | [v] => by simp [buildXorChain, Wire.evalEnv]
  | v :: v₂ :: rest => by
      have ih := buildXorChain_eval baseId x (v₂ :: rest)
      dsimp only [buildXorChain]
      change B2Dag.evalBase x
          ({ id := baseId + rest.length
             op := (· + ·)
             in1 := .lit (.var v) 0
             in2 := (buildXorChain baseId (v₂ :: rest)).2 } ::
            (buildXorChain baseId (v₂ :: rest)).1)
          (.gate (baseId + rest.length)) + 0 = _
      rw [add_zero]
      dsimp only [B2Dag.evalBase]
      rw [ite_pos_eq rfl]
      unfold GateNode.evalEnv
      dsimp only
      have h1 : (Wire.lit (.var v) 0).evalEnv
          (B2Dag.evalBase x (buildXorChain baseId (v₂ :: rest)).1) = x v := by
        simp [Wire.evalEnv]
      rw [h1, ih]
      simp [List.map_cons, List.sum_cons]

lemma buildXorChain_reads_var {n : ℕ} (baseId : ℕ) (v : Fin n) :
    ∀ (vs : List (Fin n)),
      (vs.length ≤ 1 →
        ((buildXorChain baseId vs).1.map (GateNode.reads (.var v))).sum = 0 ∧
        (buildXorChain baseId vs).2.reads (.var v) = vs.count v) ∧
      (2 ≤ vs.length →
        ((buildXorChain baseId vs).1.map (GateNode.reads (.var v))).sum = vs.count v ∧
        (buildXorChain baseId vs).2.reads (.var v) = 0)
  | [] => ⟨fun _ => by simp [buildXorChain, Wire.reads], fun h => by simp at h⟩
  | [u] => by
      refine ⟨fun _ => ⟨rfl, ?_⟩, fun h => by simp at h⟩
      dsimp [buildXorChain, Wire.reads]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : (BaseRef.var u : BaseRef n) ≠ .var v := fun hc => huv (by injection hc)
        simp [hne, huv]
  | u :: u₂ :: rest => by
      refine ⟨fun h => by simp at h, fun _ => ⟨?_, rfl⟩⟩
      dsimp [buildXorChain]
      simp only [List.map_cons, List.sum_cons, GateNode.reads]
      have hhead : (Wire.lit (.var u) 0).reads (.var v) = if u = v then 1 else 0 := by
        dsimp [Wire.reads]
        by_cases huv : u = v
        · subst huv; simp
        · have hne : (BaseRef.var u : BaseRef n) ≠ .var v := fun hc => huv (by injection hc)
          simp [hne, huv]
      rw [hhead]
      have ih := buildXorChain_reads_var baseId v (u₂ :: rest)
      rcases rest with _ | ⟨u₃, rest'⟩
      · obtain ⟨ih1, ih2⟩ := ih.1 (by simp)
        rw [ih1, ih2]
        simp only [List.count_cons, List.count_nil, beq_iff_eq]
        by_cases huv : u = v <;> by_cases hu2v : u₂ = v <;> simp [huv, hu2v]
      · obtain ⟨ih1, ih2⟩ := ih.2 (by simp)
        rw [ih1, ih2]
        simp only [List.count_cons, beq_iff_eq]
        by_cases huv : u = v <;> by_cases hu2v : u₂ = v <;> simp [huv, hu2v] <;> omega

lemma buildXorChain_reads_lt_gate {n : ℕ} {baseId gid : ℕ} (hlt : gid < baseId) :
    ∀ (vs : List (Fin n)),
      ((buildXorChain baseId vs).1.map (GateNode.reads (.gate gid))).sum = 0 ∧
      (buildXorChain baseId vs).2.reads (.gate gid) = 0
  | [] => ⟨rfl, rfl⟩
  | [_] => ⟨rfl, rfl⟩
  | _ :: v₂ :: rest => by
      obtain ⟨ih1, ih2⟩ := buildXorChain_reads_lt_gate hlt (v₂ :: rest)
      dsimp [buildXorChain]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, GateNode.reads, ih1, ih2]; simp [Wire.reads]
      · dsimp [Wire.reads]
        have hne : BaseRef.gate (n := n) (baseId + rest.length) ≠ .gate gid := by
          intro hc; injection hc with h'; omega
        simp [hne]

lemma gateIds_append {n : ℕ} (gs₁ gs₂ : List (GateNode n)) :
    gateIds (gs₁ ++ gs₂) = gateIds gs₁ ∪ gateIds gs₂ := by
  simp [gateIds, List.map_append]

lemma gatesWF_append {n : ℕ} {gs₁ gs₂ : List (GateNode n)}
    (hwf₁ : GatesWF gs₁) (hwf₂ : GatesWF gs₂)
    (hdisj : Disjoint (gateIds gs₁) (gateIds gs₂))
    :
    GatesWF (gs₁ ++ gs₂) := by
  induction gs₁ with
  | nil => simpa using hwf₂
  | cons g rest ih =>
      obtain ⟨hnot, hval, hrest⟩ := hwf₁
      rw [gateIds_cons] at hdisj
      have hg_not₂ : g.id ∉ gateIds gs₂ :=
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
      have hdisj_rest : Disjoint (gateIds rest) (gateIds gs₂) :=
        hdisj.mono_left (Finset.subset_insert _ _)
      dsimp [GatesWF]
      rw [gateIds_append]
      refine ⟨?_, GateNode.inputsValid_mono Finset.subset_union_left hval, ih hrest hdisj_rest⟩
      rw [Finset.mem_union, not_or]
      exact ⟨hnot, hg_not₂⟩

lemma evalBase_append_right {n : ℕ} (x : Fin n → ZMod 2) {gs₁ gs₂ : List (GateNode n)}
    (hdisj : Disjoint (gateIds gs₁) (gateIds gs₂))
    {w : Wire n} (hw : w.Valid (gateIds gs₂)) :
    w.evalEnv (B2Dag.evalBase x (gs₁ ++ gs₂)) = w.evalEnv (B2Dag.evalBase x gs₂) := by
  refine Wire.evalEnv_congr hw (fun _ => by simp) fun gid hgid => ?_
  induction gs₁ with
  | nil => rfl
  | cons g rest ih =>
      rw [gateIds_cons] at hdisj
      have hgid_ne : gid ≠ g.id := fun hc =>
        Finset.disjoint_left.mp hdisj (hc ▸ Finset.mem_insert_self g.id (gateIds rest)) hgid
      have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate g.id := fun hc =>
        hgid_ne (by injection hc)
      dsimp [B2Dag.evalBase]
      rw [ite_neg_eq hne]
      exact ih (hdisj.mono_left (Finset.subset_insert _ _))

namespace Wire

lemma valid_substVar {n : ℕ} {defined : Finset ℕ} {i : Fin n} {w u : Wire n}
    (hu : u.Valid defined) (hw : w.Valid defined) :
    (u.substVar i w).Valid defined := by
  cases u with
  | const _ => trivial
  | lit src neg =>
      cases src with
      | gate _ => exact hu
      | var j =>
          dsimp [substVar]
          by_cases h : j = i
          · rw [ite_pos_eq h]; exact valid_addConst neg hw
          · rw [ite_neg_eq h]; trivial

lemma reads_substVar {n : ℕ} (u : Wire n) (i : Fin n) (w : Wire n) {r : BaseRef n}
    (hr : r ≠ .var i) :
    (u.substVar i w).reads r = u.reads r + u.reads (.var i) * w.reads r := by
  cases u with
  | const _ => simp [substVar, reads]
  | lit src neg =>
      cases src with
      | gate gid => simp [substVar, reads]
      | var j =>
          dsimp [substVar]
          by_cases h : j = i
          · subst h
            have hne : (BaseRef.var j : BaseRef n) ≠ r := hr.symm
            rw [ite_pos_eq rfl, reads_addConst]
            simp [reads, hne]
          · have hne : (BaseRef.var j : BaseRef n) ≠ .var i := fun hc => h (by injection hc)
            rw [ite_neg_eq h]
            simp [reads, hne]

lemma reads_substVar_self {n : ℕ} (u : Wire n) (i : Fin n) {w : Wire n}
    (hw0 : w.reads (.var i) = 0) :
    (u.substVar i w).reads (.var i) = 0 := by
  cases u with
  | const _ => rfl
  | lit src neg =>
      cases src with
      | gate _ => rfl
      | var j =>
          dsimp [substVar]
          by_cases h : j = i
          · rw [ite_pos_eq h, reads_addConst, hw0]
          · have hne : (BaseRef.var j : BaseRef n) ≠ .var i := fun hc => h (by injection hc)
            rw [ite_neg_eq h]
            simp [reads, hne]

lemma evalEnv_substVar {n : ℕ} (env₁ env₂ : BaseRef n → ZMod 2) (i : Fin n)
    (w u : Wire n) {defined : Finset ℕ} (hu : u.Valid defined)
    (hvars : ∀ j : Fin n, j ≠ i → env₁ (.var j) = env₂ (.var j))
    (hgates : ∀ gid ∈ defined, env₁ (.gate gid) = env₂ (.gate gid))
    (htarget : w.evalEnv env₁ = env₂ (.var i)) :
    (u.substVar i w).evalEnv env₁ = u.evalEnv env₂ := by
  cases u with
  | const _ => rfl
  | lit src neg =>
      cases src with
      | gate gid =>
          dsimp [substVar, evalEnv]
          rw [hgates gid hu]
      | var j =>
          dsimp [substVar]
          by_cases h : j = i
          · subst h
            rw [ite_pos_eq rfl, evalEnv_addConst, htarget]
            rfl
          · rw [ite_neg_eq h]
            dsimp [evalEnv]
            rw [hvars j h]

end Wire

namespace GateNode

/-- Substitute `.var i ↦ w` into `g`'s two inputs. -/
def substVar {n : ℕ} (g : GateNode n) (i : Fin n) (w : Wire n) : GateNode n :=
  { g with
    in1 := g.in1.substVar i w
    in2 := g.in2.substVar i w }

lemma reads_substVar {n : ℕ} (g : GateNode n) (i : Fin n) (w : Wire n) {r : BaseRef n}
    (hr : r ≠ .var i) :
    (g.substVar i w).reads r = g.reads r + g.reads (.var i) * w.reads r := by
  unfold substVar reads
  dsimp
  rw [Wire.reads_substVar g.in1 i w hr, Wire.reads_substVar g.in2 i w hr]
  ring

lemma reads_substVar_self {n : ℕ} (g : GateNode n) (i : Fin n) {w : Wire n}
    (hw0 : w.reads (.var i) = 0) :
    (g.substVar i w).reads (.var i) = 0 := by
  unfold substVar reads
  dsimp
  rw [Wire.reads_substVar_self g.in1 i hw0, Wire.reads_substVar_self g.in2 i hw0]

end GateNode

lemma gateIds_map_substVar {n : ℕ} (i : Fin n) (w : Wire n) (gs : List (GateNode n)) :
    gateIds (gs.map fun g => g.substVar i w) = gateIds gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih => rw [List.map_cons, gateIds_cons, gateIds_cons, ih]; rfl

lemma gatesWF_map_substVar_append {n : ℕ} (i : Fin n) {w : Wire n}
    {gs chain : List (GateNode n)}
    (hwf_gs : GatesWF gs) (hwf_ch : GatesWF chain)
    (hdisj : Disjoint (gateIds gs) (gateIds chain))
    (hw_val : w.Valid (gateIds chain)) :
    GatesWF ((gs.map fun g => g.substVar i w) ++ chain) := by
  induction gs with
  | nil => simpa using hwf_ch
  | cons g rest ih =>
      obtain ⟨hnot, hval, hrest⟩ := hwf_gs
      rw [gateIds_cons] at hdisj
      have hg_not_ch : g.id ∉ gateIds chain :=
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
      have hdisj_rest : Disjoint (gateIds rest) (gateIds chain) :=
        hdisj.mono_left (Finset.subset_insert _ _)
      simp only [List.map_cons, List.cons_append]
      dsimp [GatesWF]
      rw [gateIds_append, gateIds_map_substVar]
      have hw_u : w.Valid (gateIds rest ∪ gateIds chain) :=
        Wire.valid_mono Finset.subset_union_right hw_val
      have hv1 : g.in1.Valid (gateIds rest ∪ gateIds chain) :=
        Wire.valid_mono Finset.subset_union_left hval.1
      have hv2 : g.in2.Valid (gateIds rest ∪ gateIds chain) :=
        Wire.valid_mono Finset.subset_union_left hval.2
      refine ⟨?_, ⟨Wire.valid_substVar hv1 hw_u, Wire.valid_substVar hv2 hw_u⟩,
        ih hrest hdisj_rest⟩
      dsimp [GateNode.substVar]
      rw [Finset.mem_union, not_or]
      exact ⟨hnot, hg_not_ch⟩

lemma evalBase_map_substVar_append {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) {w : Wire n}
    {gs chain : List (GateNode n)}
    (hwf_gs : GatesWF gs)
    (hdisj : Disjoint (gateIds gs) (gateIds chain))
    (hw_val : w.Valid (gateIds chain))
    (hw_eval : w.evalEnv (B2Dag.evalBase x chain) = x i) :
    ∀ gid ∈ gateIds gs,
      B2Dag.evalBase x ((gs.map fun g => g.substVar i w) ++ chain) (.gate gid) =
        B2Dag.evalBase x gs (.gate gid) := by
  induction gs with
  | nil => intro _ h; simp at h
  | cons g rest ih =>
      obtain ⟨hnot, hval, hrest⟩ := hwf_gs
      rw [gateIds_cons] at hdisj
      have hdisj_rest : Disjoint (gateIds rest) (gateIds chain) :=
        hdisj.mono_left (Finset.subset_insert _ _)
      have hw_in_rest :
          w.evalEnv (B2Dag.evalBase x ((rest.map fun g' => g'.substVar i w) ++ chain)) = x i := by
        have hdisj_map : Disjoint (gateIds (rest.map fun g' => g'.substVar i w)) (gateIds chain) := by
          rwa [gateIds_map_substVar]
        rw [evalBase_append_right x hdisj_map hw_val, hw_eval]
      have hih := ih hrest hdisj_rest
      intro gid hgid
      rw [gateIds_cons] at hgid
      simp only [List.map_cons, List.cons_append]
      dsimp [B2Dag.evalBase]
      change (if BaseRef.gate gid = BaseRef.gate g.id then
          (g.substVar i w).evalEnv
            (B2Dag.evalBase x ((rest.map fun g' => g'.substVar i w) ++ chain))
        else B2Dag.evalBase x ((rest.map fun g' => g'.substVar i w) ++ chain) (.gate gid)) = _
      rcases Finset.mem_insert.mp hgid with rfl | hmem
      · rw [ite_pos_eq rfl, ite_pos_eq rfl]
        unfold GateNode.evalEnv
        change g.op
            ((g.in1.substVar i w).evalEnv
              (B2Dag.evalBase x ((rest.map fun g' => g'.substVar i w) ++ chain)))
            ((g.in2.substVar i w).evalEnv
              (B2Dag.evalBase x ((rest.map fun g' => g'.substVar i w) ++ chain))) = _
        have hw_in_rest' : w.evalEnv (B2Dag.evalBase x ((rest.map fun g' => g'.substVar i w) ++ chain)) = B2Dag.evalBase x rest (.var i) := by rw [B2Dag.evalBase_var]; exact hw_in_rest
        rw [Wire.evalEnv_substVar _ _ i w g.in1 hval.1 (fun _ _ => by simp) hih hw_in_rest',
          Wire.evalEnv_substVar _ _ i w g.in2 hval.2 (fun _ _ => by simp) hih hw_in_rest']
      · have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate g.id := by
          intro hc; injection hc with h'; exact hnot (h' ▸ hmem)
        rw [ite_neg_eq hne, ite_neg_eq hne]
        exact hih gid hmem

namespace B2Dag

/-- Strictly fresh gate ID larger than all gate IDs in `C.gates`. -/
def freshGateId {n : ℕ} (C : B2Dag n) : ℕ :=
  (gateIds C.gates).sup id + 1

lemma lt_freshGateId {n : ℕ} (C : B2Dag n) {gid : ℕ} (h : gid ∈ gateIds C.gates) :
    gid < C.freshGateId :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) h)

/-- Pure-affine variable substitution `x(eq.lhs) ← (∑_{j ∈ eq.rhs} x(j)) + eq.cst` on `B2Dag n`. -/
noncomputable def substAffine {n : ℕ} (C : B2Dag n) (eq : AffineEq n) : B2Dag n :=
  let vs := eq.rhs.toList
  let sub := buildXorChain C.freshGateId vs
  let wRep := sub.2.addConst eq.cst
  { gates := (C.gates.map fun g => g.substVar eq.lhs wRep) ++ sub.1
    out := C.out.substVar eq.lhs wRep }

lemma substAffine_wf {n : ℕ} {C : B2Dag n} (hWF : C.WF) (eq : AffineEq n) :
    (C.substAffine eq).WF := by
  let vs := eq.rhs.toList
  let sub := buildXorChain C.freshGateId vs
  let wRep := sub.2.addConst eq.cst
  obtain ⟨hwf_ch, hval_ch⟩ := buildXorChain_wf C.freshGateId vs
  have hwRep_val : wRep.Valid (gateIds sub.1) := Wire.valid_addConst eq.cst hval_ch
  have hdisj : Disjoint (gateIds C.gates) (gateIds sub.1) := by
    rw [Finset.disjoint_left]
    intro gid hgid1 hgid2
    have h1 := C.lt_freshGateId hgid1
    have h2 := (buildXorChain_gateIds_bounds C.freshGateId vs hgid2).1
    omega
  refine ⟨gatesWF_map_substVar_append eq.lhs hWF.1 hwf_ch hdisj hwRep_val, ?_⟩
  change (C.out.substVar eq.lhs wRep).Valid
    (gateIds ((C.gates.map fun g => g.substVar eq.lhs wRep) ++ sub.1))
  rw [gateIds_append, gateIds_map_substVar]
  exact Wire.valid_substVar
    (Wire.valid_mono Finset.subset_union_left hWF.2)
    (Wire.valid_mono Finset.subset_union_right hwRep_val)

lemma substAffine_eval {n : ℕ} {C : B2Dag n} (hWF : C.WF) (eq : AffineEq n)
    {x : Fin n → ZMod 2} (hsat : eq.Sat x) :
    (C.substAffine eq).eval x = C.eval x := by
  let vs := eq.rhs.toList
  let sub := buildXorChain C.freshGateId vs
  let wRep := sub.2.addConst eq.cst
  obtain ⟨_, hval_ch⟩ := buildXorChain_wf C.freshGateId vs
  have hwRep_val : wRep.Valid (gateIds sub.1) := Wire.valid_addConst eq.cst hval_ch
  have hdisj : Disjoint (gateIds C.gates) (gateIds sub.1) := by
    rw [Finset.disjoint_left]
    intro gid hgid1 hgid2
    have h1 := C.lt_freshGateId hgid1
    have h2 := (buildXorChain_gateIds_bounds C.freshGateId vs hgid2).1
    omega
  have hwRep_eval : wRep.evalEnv (evalBase x sub.1) = x eq.lhs := by
    dsimp [wRep, sub, vs]
    rw [Wire.evalEnv_addConst, buildXorChain_eval]
    have hsum : (eq.rhs.toList.map x).sum = ∑ j ∈ eq.rhs, x j := by
      rw [← Finset.sum_map_toList]
    rw [hsum, ← hsat]
  have hbase := evalBase_map_substVar_append x eq.lhs hWF.1 hdisj hwRep_val hwRep_eval
  have hwRep_full :
      wRep.evalEnv (evalBase x ((C.gates.map fun g => g.substVar eq.lhs wRep) ++ sub.1)) =
        x eq.lhs := by
    have hdisj_map : Disjoint (gateIds (C.gates.map fun g => g.substVar eq.lhs wRep))
        (gateIds sub.1) := by rwa [gateIds_map_substVar]
    rw [evalBase_append_right x hdisj_map hwRep_val, hwRep_eval]
  unfold eval substAffine
  dsimp
  have hwRep_full' :
      wRep.evalEnv (evalBase x ((C.gates.map fun g => g.substVar eq.lhs wRep) ++ sub.1)) =
        evalBase x C.gates (.var eq.lhs) := by
    rw [evalBase_var]
    exact hwRep_full
  exact Wire.evalEnv_substVar _ _ eq.lhs wRep C.out hWF.2
    (fun _ _ => by simp) hbase hwRep_full'

lemma substAffine_gates_length {n : ℕ} (C : B2Dag n) (eq : AffineEq n) :
    (C.substAffine eq).gates.length = C.gates.length + (eq.rhs.card - 1) := by
  unfold substAffine
  dsimp
  rw [List.length_append, List.length_map, buildXorChain_length, Finset.length_toList]

lemma substAffine_varDeg_lhs {n : ℕ} (C : B2Dag n) {eq : AffineEq n} (hself : eq.lhs ∉ eq.rhs) :
    (C.substAffine eq).varDeg eq.lhs = 0 ∧
    (C.substAffine eq).out.reads (.var eq.lhs) = 0 := by
  let vs := eq.rhs.toList
  let sub := buildXorChain C.freshGateId vs
  let wRep := sub.2.addConst eq.cst
  have hcnt0 : vs.count eq.lhs = 0 :=
    List.count_eq_zero_of_not_mem (by simpa [vs] using hself)
  have hch_reads := buildXorChain_reads_var C.freshGateId eq.lhs vs
  have hsub0 : (sub.1.map (GateNode.reads (.var eq.lhs))).sum = 0 ∧
      wRep.reads (.var eq.lhs) = 0 := by
    dsimp [wRep, sub]
    rw [Wire.reads_addConst]
    by_cases hle : vs.length ≤ 1
    · obtain ⟨h1, h2⟩ := hch_reads.1 hle
      exact ⟨h1, h2.trans hcnt0⟩
    · obtain ⟨h1, h2⟩ := hch_reads.2 (by omega)
      exact ⟨h1.trans hcnt0, h2⟩
  refine ⟨?_, ?_⟩
  · unfold varDeg outdeg substAffine
    dsimp
    rw [List.map_append, List.sum_append, hsub0.1, add_zero]
    have hmap0 : ∀ gs : List (GateNode n),
        ((gs.map fun g => g.substVar eq.lhs wRep).map (GateNode.reads (.var eq.lhs))).sum = 0 := by
      intro gs
      induction gs with
      | nil => rfl
      | cons g rest ih =>
          simp only [List.map_cons, List.sum_cons, ih, add_zero]
          exact GateNode.reads_substVar_self g eq.lhs hsub0.2
    exact hmap0 C.gates
  · unfold substAffine
    dsimp
    exact Wire.reads_substVar_self C.out eq.lhs hsub0.2

lemma substAffine_varDeg_other {n : ℕ} (C : B2Dag n) (eq : AffineEq n)
    {v : Fin n} (hv : v ≠ eq.lhs) :
    (C.substAffine eq).varDeg v =
      C.varDeg v +
        (if eq.rhs.card ≤ 1 then
          C.varDeg eq.lhs * (if v ∈ eq.rhs then 1 else 0)
        else
          if v ∈ eq.rhs then 1 else 0) := by
  let vs := eq.rhs.toList
  let sub := buildXorChain C.freshGateId vs
  let wRep := sub.2.addConst eq.cst
  have hne : (BaseRef.var v : BaseRef n) ≠ .var eq.lhs := fun hc => hv (by injection hc)
  have hmap_sum : ∀ gs : List (GateNode n),
      ((gs.map fun g => g.substVar eq.lhs wRep).map (GateNode.reads (.var v))).sum =
        (gs.map (GateNode.reads (.var v))).sum +
          (gs.map (GateNode.reads (.var eq.lhs))).sum * wRep.reads (.var v) := by
    intro gs
    induction gs with
    | nil => simp
    | cons g rest ih =>
        simp only [List.map_cons, List.sum_cons, ih, GateNode.reads_substVar g eq.lhs wRep hne]
        ring
  have hcnt : vs.count v = if v ∈ eq.rhs then 1 else 0 := by
    have hnodup : vs.Nodup := Finset.nodup_toList eq.rhs
    by_cases hmem : v ∈ eq.rhs
    · have hm' : v ∈ vs := Finset.mem_toList.mpr hmem
      rw [ite_pos_eq hmem]
      exact List.count_eq_one_of_mem hnodup hm'
    · have hm' : v ∉ vs := fun h => hmem (Finset.mem_toList.mp h)
      rw [ite_neg_eq hmem]
      exact List.count_eq_zero_of_not_mem hm'
  have hlen_vs : vs.length = eq.rhs.card := Finset.length_toList eq.rhs
  have hch_reads := buildXorChain_reads_var C.freshGateId v vs
  unfold varDeg outdeg substAffine
  dsimp
  rw [List.map_append, List.sum_append, hmap_sum C.gates]
  change C.varDeg v + C.varDeg eq.lhs * wRep.reads (.var v) +
      (sub.1.map (GateNode.reads (.var v))).sum = _
  have hwRep_reads : wRep.reads (.var v) = sub.2.reads (.var v) := Wire.reads_addConst _ _ _
  rw [hwRep_reads]
  by_cases hle : eq.rhs.card ≤ 1
  · rw [ite_pos_eq hle]
    obtain ⟨h1, h2⟩ := hch_reads.1 (by omega)
    change _ + _ * (buildXorChain C.freshGateId vs).2.reads (.var v) +
      ((buildXorChain C.freshGateId vs).1.map (GateNode.reads (.var v))).sum = _
    rw [h1, h2, hcnt, add_zero]
    rfl
  · rw [ite_neg_eq hle]
    obtain ⟨h1, h2⟩ := hch_reads.2 (by omega)
    change _ + _ * (buildXorChain C.freshGateId vs).2.reads (.var v) +
      ((buildXorChain C.freshGateId vs).1.map (GateNode.reads (.var v))).sum = _
    rw [h1, h2, hcnt, mul_zero, add_zero]
    rfl

lemma substAffine_usedVars_subset {n : ℕ} (C : B2Dag n) {eq : AffineEq n}
    (hself : eq.lhs ∉ eq.rhs) :
    (C.substAffine eq).usedVars ⊆ (C.usedVars \ {eq.lhs}) ∪ eq.rhs := by
  intro v hv
  simp only [usedVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  by_cases hvl : v = eq.lhs
  · subst hvl
    obtain ⟨h1, h2⟩ := C.substAffine_varDeg_lhs hself
    omega
  · by_cases hvr : v ∈ eq.rhs
    · exact Finset.mem_union_right _ hvr
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr hvl⟩)
      simp only [usedVars, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdeg := C.substAffine_varDeg_other eq hvl
      rw [ite_neg_eq hvr, mul_zero, ite_self, add_zero] at hdeg
      let vs := eq.rhs.toList
      let sub := buildXorChain C.freshGateId vs
      let wRep := sub.2.addConst eq.cst
      have hne : (BaseRef.var v : BaseRef n) ≠ .var eq.lhs := fun hc => hvl (by injection hc)
      have hout := Wire.reads_substVar C.out eq.lhs wRep hne
      have hw0 : wRep.reads (.var v) = 0 := by
        dsimp [wRep, sub]
        rw [Wire.reads_addConst]
        have hch := buildXorChain_reads_var C.freshGateId v vs
        have hcnt0 : vs.count v = 0 :=
          List.count_eq_zero_of_not_mem (fun hm => hvr (Finset.mem_toList.mp hm))
        by_cases hle : vs.length ≤ 1
        · exact (hch.1 hle).2.trans hcnt0
        · exact (hch.2 (by omega)).2
      have hout_eq : (C.substAffine eq).out = C.out.substVar eq.lhs wRep := rfl
      rw [hout_eq, hout, hw0, mul_zero, add_zero, hdeg] at hv
      exact hv

end B2Dag

/-! ## Section 5b: Exclusive `1-XOR` Trees, `(N4)`, Canonical Normalization, and `Lemma 3AN.1` -/

lemma evalBase_append_left {n : ℕ} (x : Fin n → ZMod 2) {gs₁ gs₂ : List (GateNode n)}
    (hwf₁ : GatesWF gs₁) :
    ∀ {w : Wire n}, w.Valid (gateIds gs₁) →
      w.evalEnv (B2Dag.evalBase x (gs₁ ++ gs₂)) = w.evalEnv (B2Dag.evalBase x gs₁) := by
  have hgid_eq : ∀ {gs : List (GateNode n)}, GatesWF gs →
      ∀ gid ∈ gateIds gs,
        B2Dag.evalBase x (gs ++ gs₂) (.gate gid) = B2Dag.evalBase x gs (.gate gid) := by
    intro gs hwf
    induction gs with
    | nil => intro _ h; simp at h
    | cons g rest ih =>
        obtain ⟨hnot, hval, hrest⟩ := hwf
        have hih := ih hrest
        intro gid hgid
        rw [gateIds_cons] at hgid
        simp only [List.cons_append, B2Dag.evalBase]
        rcases Finset.mem_insert.mp hgid with rfl | hmem
        · rw [ite_pos_eq rfl, ite_pos_eq rfl]
          unfold GateNode.evalEnv
          congr 1
          · exact Wire.evalEnv_congr hval.1 (fun _ => by simp) hih
          · exact Wire.evalEnv_congr hval.2 (fun _ => by simp) hih
        · have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate g.id := by
            intro hc; injection hc with h'; exact hnot (h' ▸ hmem)
          rw [ite_neg_eq hne, ite_neg_eq hne]
          exact hih gid hmem
  intro w hw
  exact Wire.evalEnv_congr hw (fun _ => by simp) (hgid_eq hwf₁)

lemma findGateSuffix_append_left {n : ℕ} {targetId : ℕ} {gs₁ : List (GateNode n)}
    (gs₂ : List (GateNode n)) {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId gs₁ = some (g₀, rest₀)) :
    findGateSuffix targetId (gs₁ ++ gs₂) = some (g₀, rest₀ ++ gs₂) := by
  induction gs₁ with
  | nil => simp [findGateSuffix] at hf
  | cons g rest ih =>
      dsimp [findGateSuffix] at hf ⊢
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h] at hf ⊢
        cases hf
        rfl
      · rw [ite_neg_eq h] at hf ⊢
        exact ih hf

lemma foldGateList_contains_rest₀ {n : ℕ} {targetId : ℕ} (w : Wire n)
    {gs : List (GateNode n)} {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId gs = some (g₀, rest₀)) :
    ∃ pref : List (GateNode n), foldGateList targetId w gs = pref ++ rest₀ := by
  induction gs with
  | nil => simp [findGateSuffix] at hf
  | cons g rest ih =>
      dsimp [findGateSuffix] at hf
      dsimp [foldGateList]
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h] at hf ⊢
        cases hf
        exact ⟨[], rfl⟩
      · rw [ite_neg_eq h] at hf ⊢
        obtain ⟨pref, hpref⟩ := ih hf
        exact ⟨g.substGate targetId w :: pref, by simp [hpref]⟩

/-- Odd-multiplicity variable support `{v | L.count v % 2 = 1}` of a leaf list `L`. -/
def oddSupp {n : ℕ} (L : List (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => L.count v % 2 = 1

lemma oddSupp_sum_eq {n : ℕ} (L : List (Fin n)) (x : Fin n → ZMod 2) :
    (∑ v ∈ oddSupp L, x v) = (L.map x).sum := by
  induction L with
  | nil => simp [oddSupp]
  | cons u rest ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      by_cases hmem : u ∈ oddSupp rest
      · have hex : oddSupp (u :: rest) = (oddSupp rest).erase u := by
          ext v
          simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            List.count_cons, beq_iff_eq]
          simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          by_cases hvu : v = u
          · subst hvu; simp; omega
          · have hne : u ≠ v := Ne.symm hvu
            simp [hvu, hne]
        rw [hex]
        have hadd := Finset.add_sum_erase (oddSupp rest) x hmem
        have h0 : x u + x u = 0 := zmod2_add_self (x u)
        calc
          (∑ v ∈ (oddSupp rest).erase u, x v)
            = (x u + x u) + ∑ v ∈ (oddSupp rest).erase u, x v := by rw [h0, zero_add]
          _ = x u + (x u + ∑ v ∈ (oddSupp rest).erase u, x v) := by ring
          _ = x u + ∑ v ∈ oddSupp rest, x v := by rw [hadd]
      · have hins : oddSupp (u :: rest) = insert u (oddSupp rest) := by
          ext v
          simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            List.count_cons, beq_iff_eq]
          simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          by_cases hvu : v = u
          · subst hvu; simp; omega
          · have hne : u ≠ v := Ne.symm hvu
            simp [hvu, hne]
        rw [hins, Finset.sum_insert hmem]

private lemma list_length_eq_sum_count {n : ℕ} (L : List (Fin n)) :
    L.length = ∑ v : Fin n, L.count v := by
  induction L with
  | nil => simp
  | cons u rest ih =>
      rw [List.length_cons, ih]
      have hcnt : ∀ v : Fin n, (u :: rest).count v = rest.count v + if u = v then 1 else 0 := by
        intro v
        simp [List.count_cons, beq_iff_eq]
      simp_rw [hcnt]
      rw [Finset.sum_add_distrib]
      simp

lemma oddSupp_card_add_two_le_of_not_nodup {n : ℕ} {L : List (Fin n)} (hnot : ¬ L.Nodup) :
    (oddSupp L).card + 2 ≤ L.length := by
  have hex_dup : ∃ w : Fin n, 2 ≤ L.count w := by
    by_contra hall
    apply hnot
    rw [List.nodup_iff_count_le_one]
    intro a
    by_contra hgt
    exact hall ⟨a, by omega⟩
  obtain ⟨w, hw2⟩ := hex_dup
  have hcard : (oddSupp L).card = ∑ v : Fin n, if v ∈ oddSupp L then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [list_length_eq_sum_count L, hcard]
  have hw_split1 :=
    Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun v => if v ∈ oddSupp L then 1 else 0) (Finset.mem_univ w)
  have hw_split2 :=
    Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun v => L.count v) (Finset.mem_univ w)
  rw [← hw_split1, ← hw_split2]
  have hw_extra : (if w ∈ oddSupp L then 1 else 0) + 2 ≤ L.count w := by
    by_cases hwm : w ∈ oddSupp L
    · rw [ite_pos_eq hwm]
      simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hwm
      omega
    · rw [ite_neg_eq hwm]
      omega
  have hrest_le :
      (∑ v ∈ Finset.univ.erase w, if v ∈ oddSupp L then 1 else 0) ≤
        ∑ v ∈ Finset.univ.erase w, L.count v := by
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hvm : v ∈ oddSupp L
    · rw [ite_pos_eq hvm]
      simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hvm
      omega
    · rw [ite_neg_eq hvm]
      exact Nat.zero_le _
  omega

/-- Extract `(treeGateIds, leafVars, parityConst)` of an exclusive `1-xor` subtree rooted at `r`
with respect to a boolean exclusivity predicate `isExcl : ℕ → Bool`. -/
def exclTreeOfRef {n : ℕ} (isExcl : ℕ → Bool) :
    List (GateNode n) → BaseRef n → Option (Finset ℕ × List (Fin n) × ZMod 2)
  | _, .var i => some (∅, [i], 0)
  | [], .gate _ => none
  | g :: rest, .gate gid =>
      if gid = g.id then
        if isExcl g.id then
          match classifyGate g with
          | .xor2 r₁ r₂ c =>
              match exclTreeOfRef isExcl rest r₁, exclTreeOfRef isExcl rest r₂ with
              | some (ids₁, lvs₁, c₁), some (ids₂, lvs₂, c₂) =>
                  if Disjoint ids₁ ids₂ then
                    some (insert g.id (ids₁ ∪ ids₂), lvs₁ ++ lvs₂, c₁ + c₂ + c)
                  else none
              | _, _ => none
          | _ => none
        else none
      else
        exclTreeOfRef isExcl rest (.gate gid)

private lemma filter_mem_disjoint_union_sum {n : ℕ} (gs : List (GateNode n))
    {s₁ s₂ : Finset ℕ} (hdisj : Disjoint s₁ s₂) (f : GateNode n → ℕ) :
    ((gs.filter fun g => decide (g.id ∈ s₁ ∪ s₂)).map f).sum =
      ((gs.filter fun g => decide (g.id ∈ s₁)).map f).sum +
        ((gs.filter fun g => decide (g.id ∈ s₂)).map f).sum := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      by_cases h1 : g.id ∈ s₁
      · have h2 : g.id ∉ s₂ := Finset.disjoint_left.mp hdisj h1
        have hu : g.id ∈ s₁ ∪ s₂ := Finset.mem_union_left _ h1
        rw [filter_cons_true _ g rest (decide_eq_true hu),
          filter_cons_true _ g rest (decide_eq_true h1),
          filter_cons_false _ g rest (decide_eq_false h2)]
        simp only [List.map_cons, List.sum_cons]
        omega
      · by_cases h2 : g.id ∈ s₂
        · have hu : g.id ∈ s₁ ∪ s₂ := Finset.mem_union_right _ h2
          rw [filter_cons_true _ g rest (decide_eq_true hu),
            filter_cons_false _ g rest (decide_eq_false h1),
            filter_cons_true _ g rest (decide_eq_true h2)]
          simp only [List.map_cons, List.sum_cons]
          omega
        · have hu : g.id ∉ s₁ ∪ s₂ := by rw [Finset.mem_union, not_or]; exact ⟨h1, h2⟩
          rw [filter_cons_false _ g rest (decide_eq_false hu),
            filter_cons_false _ g rest (decide_eq_false h1),
            filter_cons_false _ g rest (decide_eq_false h2)]
          exact ih

lemma exclTreeOfRef_props {n : ℕ} (isExcl : ℕ → Bool)
    {gs : List (GateNode n)} (hwf : GatesWF gs) {r : BaseRef n}
    (hr_val : (Wire.lit r 0).Valid (gateIds gs))
    {ids : Finset ℕ} {lvs : List (Fin n)} {c : ZMod 2}
    (ht : exclTreeOfRef isExcl gs r = some (ids, lvs, c)) :
    ids ⊆ gateIds gs ∧
    (∀ gid ∈ ids, isExcl gid = true) ∧
    lvs.length = ids.card + 1 ∧
    (∀ x : Fin n → ZMod 2, B2Dag.evalBase x gs r = (lvs.map x).sum + c) ∧
    (∀ v : Fin n,
      ((gs.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.var v))).sum +
        (Wire.lit r 0).reads (.var v) = lvs.count v) ∧
    (∀ gid ∈ ids,
      1 ≤ ((gs.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.gate gid))).sum +
        (Wire.lit r 0).reads (.gate gid)) := by
  induction gs generalizing r ids lvs c with
  | nil =>
      cases r with
      | gate gid => simp [exclTreeOfRef] at ht
      | var i =>
          simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl, rfl⟩
          refine ⟨by simp, by simp, by simp, fun x => by simp, fun v => ?_, by simp⟩
          dsimp [Wire.reads]
          simp only [List.map_nil, List.sum_nil, zero_add,
            List.count_cons, List.count_nil, beq_iff_eq]
          by_cases hiv : i = v
          · subst hiv; simp
          · have hne : (BaseRef.var i : BaseRef n) ≠ .var v := fun hc => hiv (by injection hc)
            simp [hne, hiv]
  | cons g rest ih =>
      obtain ⟨hnot, hval, hrest⟩ := hwf
      cases r with
      | var i =>
          simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl, rfl⟩
          refine ⟨by simp, by simp, by simp, fun x => by simp, fun v => ?_, by simp⟩
          have hf0 : ((g :: rest).filter fun g' => decide (g'.id ∈ (∅ : Finset ℕ))) = [] := by
            simp
          rw [hf0]
          dsimp [Wire.reads]
          simp only [List.map_nil, List.sum_nil, zero_add,
            List.count_cons, List.count_nil, beq_iff_eq]
          by_cases hiv : i = v
          · subst hiv; simp
          · have hne : (BaseRef.var i : BaseRef n) ≠ .var v := fun hc => hiv (by injection hc)
            simp [hne, hiv]
      | gate gid =>
          dsimp [exclTreeOfRef] at ht
          by_cases hgid : gid = g.id
          · rw [ite_pos_eq hgid] at ht
            subst hgid
            by_cases hex : isExcl g.id = true
            · rw [ite_pos_eq hex] at ht
              cases hcl : classifyGate g with
              | collapsible _ => rw [hcl] at ht; nomatch ht
              | and2 _ _ _ _ _ => rw [hcl] at ht; nomatch ht
              | xor2 r₁ r₂ cg =>
                  rw [hcl] at ht
                  dsimp only at ht
                  cases ht1 : exclTreeOfRef isExcl rest r₁ with
                  | none => rw [ht1] at ht; nomatch ht
                  | some t1 =>
                      rcases t1 with ⟨ids₁, lvs₁, c₁⟩
                      rw [ht1] at ht
                      cases ht2 : exclTreeOfRef isExcl rest r₂ with
                      | none => rw [ht2] at ht; nomatch ht
                      | some t2 =>
                          rcases t2 with ⟨ids₂, lvs₂, c₂⟩
                          rw [ht2] at ht
                          dsimp only at ht
                          by_cases hdisj : Disjoint ids₁ ids₂
                          · rw [ite_pos_eq hdisj] at ht
                            injection ht with hp
                            rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
                            rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                            obtain ⟨hr12, heval_g, hreads_g⟩ := classifyGate_xor2_spec hcl
                            have hr1_val : (Wire.lit r₁ 0).Valid (gateIds rest) := by
                              cases r₁ with
                              | var _ => trivial
                              | gate id1 =>
                                  have h1 : 1 ≤ g.reads (.gate id1) := by
                                    rw [hreads_g]; simp
                                  by_contra hni
                                  have h0 := GateNode.reads_gate_zero_of_valid hni hval
                                  omega
                            have hr2_val : (Wire.lit r₂ 0).Valid (gateIds rest) := by
                              cases r₂ with
                              | var _ => trivial
                              | gate id2 =>
                                  have h1 : 1 ≤ g.reads (.gate id2) := by
                                    rw [hreads_g]; simp
                                  by_contra hni
                                  have h0 := GateNode.reads_gate_zero_of_valid hni hval
                                  omega
                            obtain ⟨hsub1, hex1, hlen1, hev1, hv1, hg1⟩ :=
                              ih hrest hr1_val ht1
                            obtain ⟨hsub2, hex2, hlen2, hev2, hv2, hg2⟩ :=
                              ih hrest hr2_val ht2
                            have hg_not_u : g.id ∉ ids₁ ∪ ids₂ := by
                              rw [Finset.mem_union, not_or]
                              exact ⟨fun hm => hnot (hsub1 hm), fun hm => hnot (hsub2 hm)⟩
                            have hfilt_rest :
                                (rest.filter fun g' =>
                                  decide (g'.id ∈ insert g.id (ids₁ ∪ ids₂))) =
                                (rest.filter fun g' => decide (g'.id ∈ ids₁ ∪ ids₂)) := by
                              refine List.filter_congr fun g' hg' => ?_
                              have hne : g'.id ≠ g.id := fun hc =>
                                hnot (mem_gateIds_iff.mpr ⟨g', hg', hc⟩)
                              simp [hne]
                            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                            · rw [gateIds_cons]
                              refine Finset.insert_subset_insert g.id ?_
                              exact Finset.union_subset hsub1 hsub2
                            · intro d hd
                              rcases Finset.mem_insert.mp hd with rfl | hdu
                              · exact hex
                              · rcases Finset.mem_union.mp hdu with h1 | h2
                                · exact hex1 d h1
                                · exact hex2 d h2
                            · rw [List.length_append, hlen1, hlen2,
                                Finset.card_insert_of_notMem hg_not_u,
                                Finset.card_union_of_disjoint hdisj]
                              omega
                            · intro x
                              dsimp [B2Dag.evalBase]
                              rw [ite_pos_eq rfl, heval_g, hev1 x, hev2 x,
                                List.map_append, List.sum_append]
                              ring
                            · intro v
                              rw [filter_cons_true _ g rest
                                (decide_eq_true (Finset.mem_insert_self _ _)),
                                List.map_cons, List.sum_cons, hfilt_rest,
                                filter_mem_disjoint_union_sum rest hdisj,
                                hreads_g (.var v), List.count_append]
                              have hl1 : (Wire.lit r₁ 0).reads (.var v) =
                                  if r₁ = .var v then 1 else 0 := rfl
                              have hl2 : (Wire.lit r₂ 0).reads (.var v) =
                                  if r₂ = .var v then 1 else 0 := rfl
                              have hlg : (Wire.lit (.gate g.id) 0).reads (.var v) = 0 := rfl
                              rw [← hl1, ← hl2, hlg]
                              have e1 := hv1 v
                              have e2 := hv2 v
                              omega
                            · intro d hd
                              rw [filter_cons_true _ g rest
                                (decide_eq_true (Finset.mem_insert_self _ _)),
                                List.map_cons, List.sum_cons, hfilt_rest,
                                filter_mem_disjoint_union_sum rest hdisj,
                                hreads_g (.gate d)]
                              rcases Finset.mem_insert.mp hd with rfl | hdu
                              · have hlg : (Wire.lit (.gate g.id : BaseRef n) 0).reads (.gate g.id) = 1 := by
                                  simp [Wire.reads]
                                rw [hlg]
                                omega
                              · rcases Finset.mem_union.mp hdu with hd1 | hd2
                                · have e1 := hg1 d hd1
                                  have hl1 : (Wire.lit r₁ 0).reads (.gate d) =
                                      if r₁ = .gate d then 1 else 0 := rfl
                                  rw [← hl1]
                                  omega
                                · have e2 := hg2 d hd2
                                  have hl2 : (Wire.lit r₂ 0).reads (.gate d) =
                                      if r₂ = .gate d then 1 else 0 := rfl
                                  rw [← hl2]
                                  omega
                          · rw [ite_neg_eq hdisj] at ht; nomatch ht
            · have hf : isExcl g.id = false := Bool.eq_false_iff.mpr hex
              rw [hf] at ht; simp at ht
          · rw [ite_neg_eq hgid] at ht
            have hr_rest : (Wire.lit (.gate gid : BaseRef n) 0).Valid (gateIds rest) := by
              dsimp [Wire.Valid] at hr_val ⊢
              rw [gateIds_cons] at hr_val
              rcases Finset.mem_insert.mp hr_val with rfl | hm
              · exact False.elim (hgid rfl)
              · exact hm
            obtain ⟨hsub, hex, hlen, hev, hv, hg_in⟩ := ih hrest hr_rest ht
            have hg_not_ids : g.id ∉ ids := fun hm => hnot (hsub hm)
            have hne_g : (BaseRef.gate gid : BaseRef n) ≠ .gate g.id := fun hc =>
              hgid (by injection hc)
            refine ⟨Finset.Subset.trans hsub (by simp), hex, hlen,
              fun x => by simp [B2Dag.evalBase, hne_g, hev x], fun v => ?_, fun d hd => ?_⟩
            · rw [filter_cons_false _ g rest (decide_eq_false hg_not_ids)]
              exact hv v
            · rw [filter_cons_false _ g rest (decide_eq_false hg_not_ids)]
              exact hg_in d hd

namespace B2Dag

/-- Exclusivity predicate for internal `1-xor`-tree nodes (`out.reads = 0` and `outdeg = 1`). -/
def isExclGate {n : ℕ} (C : B2Dag n) (gid : ℕ) : Bool :=
  decide (C.out.reads (.gate gid) = 0 ∧ C.outdeg (.gate gid) = 1)

/-- **(N4) Exclusive `1-XOR` Tree Canonicalization Step**: scan for an `XOR`-gate `R` fed by two
disjoint exclusive `1-xor` subtrees whose combined leaf list `L_R = lvs₁ ++ lvs₂` has a duplicate
variable (`¬ L_R.Nodup`), replace `R` by a canonical chain of `(oddSupp L_R).card - 1` gates, and
prune the dead subtrees `ids₁ ∪ ids₂`. -/
noncomputable def stepN4 {n : ℕ} (C : B2Dag n) : Option (B2Dag n) :=
  let rec scan : List (GateNode n) → Option (B2Dag n)
    | [] => none
    | R :: restR =>
        match classifyGate R with
        | .xor2 r₁ r₂ cg =>
            match exclTreeOfRef C.isExclGate restR r₁, exclTreeOfRef C.isExclGate restR r₂ with
            | some (ids₁, lvs₁, c₁), some (ids₂, lvs₂, c₂) =>
                if Disjoint ids₁ ids₂ ∧ ¬ (lvs₁ ++ lvs₂).Nodup then
                  let L_R := lvs₁ ++ lvs₂
                  let c_R := c₁ + c₂ + cg
                  let S_R := oddSupp L_R
                  let sub := buildXorChain C.freshGateId S_R.toList
                  let wRep := sub.2.addConst c_R
                  let C₁ : B2Dag n := { gates := C.gates ++ sub.1, out := C.out }
                  let C₂ : B2Dag n := C₁.foldGate R.id wRep
                  some (C₂.pruneDeadSet (ids₁ ∪ ids₂))
                else
                  scan restR
            | _, _ => scan restR
        | _ => scan restR
  scan C.gates

lemma stepN4_spec {n : ℕ} {C C' : B2Dag n} (hWF : C.WF) (hs : C.stepN4 = some C') :
    C'.WF ∧
    C'.gates.length < C.gates.length ∧
    (∀ x : Fin n → ZMod 2, C'.eval x = C.eval x) ∧
    C'.usedVars ⊆ C.usedVars ∧
    C'.mu ≤ C.mu ∧
    (C'.isNontrivial = true → (4 : ℝ) / 5 ≤ C.mu - C'.mu) := by
  unfold stepN4 at hs
  have hscan : ∀ (subG : List (GateNode n)),
      GatesWF subG →
      (∀ R restR, findGateSuffix R.id subG = some (R, restR) →
        findGateSuffix R.id C.gates = some (R, restR)) →
      stepN4.scan C subG = some C' →
      ∃ (R : GateNode n) (restR : List (GateNode n))
        (r₁ r₂ : BaseRef n) (cg c₁ c₂ : ZMod 2)
        (ids₁ ids₂ : Finset ℕ) (lvs₁ lvs₂ : List (Fin n)),
        findGateSuffix R.id C.gates = some (R, restR) ∧
        classifyGate R = .xor2 r₁ r₂ cg ∧
        exclTreeOfRef C.isExclGate restR r₁ = some (ids₁, lvs₁, c₁) ∧
        exclTreeOfRef C.isExclGate restR r₂ = some (ids₂, lvs₂, c₂) ∧
        Disjoint ids₁ ids₂ ∧
        ¬ (lvs₁ ++ lvs₂).Nodup ∧
        C' =
          (let sub := buildXorChain C.freshGateId (oddSupp (lvs₁ ++ lvs₂)).toList
           let wRep := sub.2.addConst (c₁ + c₂ + cg)
           let C₁ : B2Dag n := { gates := C.gates ++ sub.1, out := C.out }
           (C₁.foldGate R.id wRep).pruneDeadSet (ids₁ ∪ ids₂)) := by
    intro subG hwfG hsuf hsc
    induction subG with
    | nil => simp [stepN4.scan] at hsc
    | cons R restR ih =>
        obtain ⟨hnotR, _, hwfRest⟩ := hwfG
        have hsuf' : ∀ R₁ r₁, findGateSuffix R₁.id restR = some (R₁, r₁) →
            findGateSuffix R₁.id C.gates = some (R₁, r₁) := by
          intro R₁ r₁ hf₁
          refine hsuf R₁ r₁ ?_
          dsimp [findGateSuffix]
          obtain ⟨hm₁, _, _, _, _, _, _⟩ := findGateSuffix_some_props hwfRest hf₁
          have hne : R.id ≠ R₁.id := fun hc => hnotR (mem_gateIds_iff.mpr ⟨R₁, hm₁, hc.symm⟩)
          rw [ite_neg_eq hne]
          exact hf₁
        dsimp [stepN4.scan] at hsc
        cases hcl : classifyGate R with
        | collapsible _ => rw [hcl] at hsc; exact ih hwfRest hsuf' hsc
        | and2 _ _ _ _ _ => rw [hcl] at hsc; exact ih hwfRest hsuf' hsc
        | xor2 r₁ r₂ cg =>
            rw [hcl] at hsc
            dsimp only at hsc
            cases ht1 : exclTreeOfRef C.isExclGate restR r₁ with
            | none => rw [ht1] at hsc; exact ih hwfRest hsuf' hsc
            | some t1 =>
                rcases t1 with ⟨ids₁, lvs₁, c₁⟩
                rw [ht1] at hsc
                cases ht2 : exclTreeOfRef C.isExclGate restR r₂ with
                | none => rw [ht2] at hsc; exact ih hwfRest hsuf' hsc
                | some t2 =>
                    rcases t2 with ⟨ids₂, lvs₂, c₂⟩
                    rw [ht2] at hsc
                    dsimp only at hsc
                    by_cases hcond : Disjoint ids₁ ids₂ ∧ ¬ (lvs₁ ++ lvs₂).Nodup
                    · rw [ite_pos_eq hcond] at hsc
                      injection hsc with hEq
                      have hfR : findGateSuffix R.id C.gates = some (R, restR) :=
                        hsuf R restR (by simp [findGateSuffix])
                      exact ⟨R, restR, r₁, r₂, cg, c₁, c₂, ids₁, ids₂, lvs₁, lvs₂,
                        hfR, hcl, ht1, ht2, hcond.1, hcond.2, hEq.symm⟩
                    · rw [ite_neg_eq hcond] at hsc
                      exact ih hwfRest hsuf' hsc
  obtain ⟨R, restR, r₁, r₂, cg, c₁, c₂, ids₁, ids₂, lvs₁, lvs₂,
    hfR, hcl, ht1, ht2, hdisj, hnot_nodup, hC'_eq⟩ :=
    hscan C.gates hWF.1 (fun _ _ h => h) hs
  obtain ⟨hR_mem, _, _, hR_val, hwfRestR, hR_not_restR, _⟩ :=
    findGateSuffix_some_props hWF.1 hfR
  obtain ⟨hr12, heval_R, hreads_R⟩ := classifyGate_xor2_spec hcl
  have hr1_val : (Wire.lit r₁ 0).Valid (gateIds restR) := by
    cases r₁ with
    | var _ => trivial
    | gate id1 =>
        have h1 : 1 ≤ R.reads (.gate id1) := by rw [hreads_R]; simp
        by_contra hni
        have h0 := GateNode.reads_gate_zero_of_valid hni hR_val
        omega
  have hr2_val : (Wire.lit r₂ 0).Valid (gateIds restR) := by
    cases r₂ with
    | var _ => trivial
    | gate id2 =>
        have h1 : 1 ≤ R.reads (.gate id2) := by rw [hreads_R]; simp
        by_contra hni
        have h0 := GateNode.reads_gate_zero_of_valid hni hR_val
        omega
  obtain ⟨hsub1, hex1, hlen1, hev1, hv1, hg1⟩ :=
    exclTreeOfRef_props C.isExclGate hwfRestR hr1_val ht1
  obtain ⟨hsub2, hex2, hlen2, hev2, hv2, hg2⟩ :=
    exclTreeOfRef_props C.isExclGate hwfRestR hr2_val ht2
  let L_R := lvs₁ ++ lvs₂
  let c_R := c₁ + c₂ + cg
  let S_R := oddSupp L_R
  let vs := S_R.toList
  let sub := buildXorChain C.freshGateId vs
  let wRep := sub.2.addConst c_R
  let C₁ : B2Dag n := { gates := C.gates ++ sub.1, out := C.out }
  let C₂ : B2Dag n := C₁.foldGate R.id wRep
  have hC'_def : C' = C₂.pruneDeadSet (ids₁ ∪ ids₂) := hC'_eq
  rw [hC'_def]
  obtain ⟨hwf_ch, hval_ch⟩ := buildXorChain_wf C.freshGateId vs
  have hwRep_val_ch : wRep.Valid (gateIds sub.1) := Wire.valid_addConst c_R hval_ch
  have hdisj_ch : Disjoint (gateIds C.gates) (gateIds sub.1) := by
    rw [Finset.disjoint_left]
    intro gid hgid1 hgid2
    have h1 := C.lt_freshGateId hgid1
    have h2 := (buildXorChain_gateIds_bounds C.freshGateId vs hgid2).1
    omega
  have hWF₁ : C₁.WF := by
    refine ⟨gatesWF_append hWF.1 hwf_ch hdisj_ch, ?_⟩
    change C.out.Valid (gateIds (C.gates ++ sub.1))
    rw [gateIds_append]
    exact Wire.valid_mono Finset.subset_union_left hWF.2
  have heval₁ : ∀ x : Fin n → ZMod 2, C₁.eval x = C.eval x := by
    intro x
    unfold eval
    exact evalBase_append_left x hWF.1 hWF.2
  have hfR₁ : findGateSuffix R.id C₁.gates = some (R, restR ++ sub.1) :=
    findGateSuffix_append_left sub.1 hfR
  have hwRep_val₁ : wRep.Valid (gateIds (restR ++ sub.1)) := by
    rw [gateIds_append]
    exact Wire.valid_mono Finset.subset_union_right hwRep_val_ch
  have hdisj_rest_ch : Disjoint (gateIds restR) (gateIds sub.1) :=
    hdisj_ch.mono_left fun x hx =>
      mem_gateIds_iff.mpr (let ⟨g, hg, hid⟩ := mem_gateIds_iff.mp hx;
        ⟨g, mem_of_findGateSuffix_rest hfR hg, hid⟩)
  have heqR₁ : ∀ x : Fin n → ZMod 2,
      wRep.evalEnv (evalBase x (restR ++ sub.1)) =
        R.evalEnv (evalBase x (restR ++ sub.1)) := by
    intro x
    rw [evalBase_append_right x hdisj_rest_ch hwRep_val_ch]
    dsimp [wRep, sub]
    rw [Wire.evalEnv_addConst, buildXorChain_eval]
    have hsum_vs : (vs.map x).sum = ∑ v ∈ S_R, x v := by
      dsimp [vs]
      rw [← Finset.sum_map_toList]
    rw [hsum_vs, oddSupp_sum_eq L_R x]
    dsimp [L_R]
    rw [List.map_append, List.sum_append, heval_R]
    have hr1_eq : evalBase x (restR ++ sub.1) r₁ = evalBase x restR r₁ := by
      have h := evalBase_append_left x (gs₂ := sub.1) hwfRestR hr1_val
      simpa [Wire.evalEnv] using h
    have hr2_eq : evalBase x (restR ++ sub.1) r₂ = evalBase x restR r₂ := by
      have h := evalBase_append_left x (gs₂ := sub.1) hwfRestR hr2_val
      simpa [Wire.evalEnv] using h
    rw [hr1_eq, hr2_eq, hev1 x, hev2 x]
    dsimp [c_R]
    ring
  have hWF₂ : C₂.WF := C₁.foldGate_wf hWF₁ hfR₁ hwRep_val₁
  have heval₂ : ∀ x : Fin n → ZMod 2, C₂.eval x = C.eval x :=
    fun x => (C₁.foldGate_eval hWF₁ hfR₁ hwRep_val₁ heqR₁ x).trans (heval₁ x)
  have hsub_restR_C : gateIds restR ⊆ gateIds C.gates := fun x hx =>
    let ⟨g, hg, hid⟩ := mem_gateIds_iff.mp hx
    mem_gateIds_iff.mpr ⟨g, mem_of_findGateSuffix_rest hfR hg, hid⟩
  have hclosed₂_out : ∀ gid ∈ ids₁ ∪ ids₂, C₂.out.reads (.gate gid) = 0 := by
    intro gid hgid
    have hex_gid : C.isExclGate gid = true := by
      rcases Finset.mem_union.mp hgid with h1 | h2
      · exact hex1 gid h1
      · exact hex2 gid h2
    obtain ⟨hout_gid, _⟩ := of_decide_eq_true hex_gid
    have hgid_in_restR : gid ∈ gateIds restR := by
      rcases Finset.mem_union.mp hgid with h1 | h2
      · exact hsub1 h1
      · exact hsub2 h2
    have hneR : (BaseRef.gate gid : BaseRef n) ≠ .gate R.id := by
      intro hc; injection hc with h'; exact hR_not_restR (h' ▸ hgid_in_restR)
    have hlt_fresh : gid < C.freshGateId := C.lt_freshGateId (hsub_restR_C hgid_in_restR)
    have hwRep_gid0 : wRep.reads (.gate gid) = 0 := by
      dsimp [wRep, sub]
      rw [Wire.reads_addConst]
      exact (buildXorChain_reads_lt_gate hlt_fresh vs).2
    change (C.out.substGate R.id wRep).reads (.gate gid) = 0
    rw [Wire.reads_substGate R.id wRep C.out hneR, hout_gid, hwRep_gid0, mul_zero, add_zero]
  obtain ⟨pref₂, hC₂_gates⟩ := foldGateList_contains_rest₀ wRep hfR₁
  have hclosed₂_gates :
      ∀ g ∈ C₂.gates, g.id ∉ ids₁ ∪ ids₂ →
        ∀ gid ∈ ids₁ ∪ ids₂, g.reads (.gate gid) = 0 := by
    intro g hg_mem hg_not gid hgid
    have hex_gid : C.isExclGate gid = true := by
      rcases Finset.mem_union.mp hgid with h1 | h2
      · exact hex1 gid h1
      · exact hex2 gid h2
    obtain ⟨_, hdeg_gid⟩ := of_decide_eq_true hex_gid
    have hgid_in_restR : gid ∈ gateIds restR := by
      rcases Finset.mem_union.mp hgid with h1 | h2
      · exact hsub1 h1
      · exact hsub2 h2
    have hneR : (BaseRef.gate gid : BaseRef n) ≠ .gate R.id := by
      intro hc; injection hc with h'; exact hR_not_restR (h' ▸ hgid_in_restR)
    have hlt_fresh : gid < C.freshGateId := C.lt_freshGateId (hsub_restR_C hgid_in_restR)
    obtain ⟨hch_gid0, hwRep_gid0⟩ := buildXorChain_reads_lt_gate hlt_fresh vs
    have hwRep_gid0' : wRep.reads (.gate gid) = 0 := by
      dsimp [wRep, sub]; rw [Wire.reads_addConst]; exact hwRep_gid0
    have hC₁_deg : C₁.outdeg (.gate gid) = 1 := by
      unfold outdeg
      dsimp [C₁]
      rw [List.map_append, List.sum_append, hch_gid0, add_zero]
      exact hdeg_gid
    have hC₂_deg : C₂.outdeg (.gate gid) + R.reads (.gate gid) = 1 := by
      have hd := C₁.foldGate_outdeg hWF₁ wRep hfR₁ hneR
      rw [hC₁_deg, hwRep_gid0', mul_zero, add_zero] at hd
      exact hd
    have hin_tree_ge :
        1 ≤ ((restR.filter fun g' => decide (g'.id ∈ ids₁ ∪ ids₂)).map
              (GateNode.reads (.gate gid))).sum + R.reads (.gate gid) := by
      rw [filter_mem_disjoint_union_sum restR hdisj, hreads_R (.gate gid)]
      rcases Finset.mem_union.mp hgid with h1 | h2
      · have e1 := hg1 gid h1
        have hl1 : (Wire.lit r₁ 0).reads (.gate gid) = if r₁ = .gate gid then 1 else 0 := rfl
        rw [← hl1]; omega
      · have e2 := hg2 gid h2
        have hl2 : (Wire.lit r₂ 0).reads (.gate gid) = if r₂ = .gate gid then 1 else 0 := rfl
        rw [← hl2]; omega
    have hrest_le_C₂ :
        ((restR.filter fun g' => decide (g'.id ∈ ids₁ ∪ ids₂)).map
          (GateNode.reads (.gate gid))).sum ≤
        ((C₂.gates.filter fun g' => decide (g'.id ∈ ids₁ ∪ ids₂)).map
          (GateNode.reads (.gate gid))).sum := by
      change _ ≤ (((foldGateList R.id wRep C₁.gates).filter _).map _).sum
      rw [hC₂_gates, List.filter_append, List.filter_append,
        List.map_append, List.map_append, List.sum_append, List.sum_append]
      omega
    have hsplit_C₂ :
        ((pruneGates (ids₁ ∪ ids₂) C₂.gates).map (GateNode.reads (.gate gid))).sum +
          ((C₂.gates.filter fun g => decide (g.id ∈ ids₁ ∪ ids₂)).map
            (GateNode.reads (.gate gid))).sum =
        C₂.outdeg (.gate gid) :=
      sum_reads_pruneGates (ids₁ ∪ ids₂) (.gate gid) C₂.gates
    have hout_sum0 :
        ((pruneGates (ids₁ ∪ ids₂) C₂.gates).map (GateNode.reads (.gate gid))).sum = 0 := by
      omega
    have hg_in_pr : g ∈ pruneGates (ids₁ ∪ ids₂) C₂.gates :=
      List.mem_filter.mpr ⟨hg_mem, decide_eq_true hg_not⟩
    have hle : g.reads (.gate gid) ≤
        ((pruneGates (ids₁ ∪ ids₂) C₂.gates).map (GateNode.reads (.gate gid))).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hg_in_pr)
    omega
  have hsub_u_C₂ : ids₁ ∪ ids₂ ⊆ gateIds C₂.gates := by
    intro gid hgid
    have hgid_restR : gid ∈ gateIds restR := by
      rcases Finset.mem_union.mp hgid with h1 | h2
      · exact hsub1 h1
      · exact hsub2 h2
    have hne : gid ≠ R.id := fun hc => hR_not_restR (hc ▸ hgid_restR)
    change gid ∈ gateIds (foldGateList R.id wRep C₁.gates)
    rw [gateIds_foldGateList R.id wRep hWF₁.1]
    refine Finset.mem_erase.mpr ⟨hne, ?_⟩
    dsimp [C₁]
    rw [gateIds_append]
    exact Finset.mem_union_left _ (hsub_restR_C hgid_restR)
  have hlen₂ : C₂.gates.length + 1 = C.gates.length + (S_R.card - 1) := by
    have h1 := C₁.foldGate_gates_length hWF₁ wRep hfR₁
    have h2 : C₁.gates.length = C.gates.length + (S_R.card - 1) := by
      dsimp [C₁, sub, vs]
      rw [List.length_append, buildXorChain_length, Finset.length_toList]
    rw [← h2]
    exact h1
  have hu_card : (ids₁ ∪ ids₂).card = ids₁.card + ids₂.card :=
    Finset.card_union_of_disjoint hdisj
  have hlen_pr :
      (C₂.pruneDeadSet (ids₁ ∪ ids₂)).gates.length + (ids₁.card + ids₂.card) =
        C₂.gates.length := by
    rw [← hu_card]
    exact C₂.pruneDeadSet_length hWF₂ hsub_u_C₂
  have hcard_u : L_R.length = ids₁.card + ids₂.card + 2 := by
    dsimp [L_R]
    rw [List.length_append, hlen1, hlen2]
    omega
  have hS_le_u : S_R.card ≤ ids₁.card + ids₂.card := by
    have hodd : S_R.card + 2 ≤ L_R.length :=
      oddSupp_card_add_two_le_of_not_nodup hnot_nodup
    omega
  have hC_pos : 1 ≤ C.gates.length := List.length_pos_of_mem hR_mem
  have hlen_strict : (C₂.pruneDeadSet (ids₁ ∪ ids₂)).gates.length < C.gates.length := by
    omega
  -- Exact variable degree bound for every `v : Fin n`
  have htree_var : ∀ v : Fin n,
      R.reads (.var v) +
        ((restR.filter fun g' => decide (g'.id ∈ ids₁ ∪ ids₂)).map
          (GateNode.reads (.var v))).sum = L_R.count v := by
    intro v
    rw [filter_mem_disjoint_union_sum restR hdisj, hreads_R (.var v)]
    dsimp [L_R]
    rw [List.count_append]
    have e1 := hv1 v
    have e2 := hv2 v
    have hl1 : (Wire.lit r₁ 0).reads (.var v) = if r₁ = .var v then 1 else 0 := rfl
    have hl2 : (Wire.lit r₂ 0).reads (.var v) = if r₂ = .var v then 1 else 0 := rfl
    rw [← hl1, ← hl2]
    omega
  have hrest_var_le_C₂ : ∀ v : Fin n,
      ((restR.filter fun g' => decide (g'.id ∈ ids₁ ∪ ids₂)).map
        (GateNode.reads (.var v))).sum ≤
      ((C₂.gates.filter fun g' => decide (g'.id ∈ ids₁ ∪ ids₂)).map
        (GateNode.reads (.var v))).sum := by
    intro v
    change _ ≤ (((foldGateList R.id wRep C₁.gates).filter _).map _).sum
    rw [hC₂_gates, List.filter_append, List.filter_append,
      List.map_append, List.map_append, List.sum_append, List.sum_append]
    omega
  have hC₁_outdegR : C₁.outdeg (.gate R.id) = C.outdeg (.gate R.id) := by
    unfold outdeg
    dsimp [C₁]
    rw [List.map_append, List.sum_append]
    have hlt_R : R.id < C.freshGateId := C.lt_freshGateId (mem_gateIds_iff.mpr ⟨R, hR_mem, rfl⟩)
    rw [(buildXorChain_reads_lt_gate hlt_R vs).1, add_zero]
  have hvar_accounting : ∀ v : Fin n,
      (C₂.pruneDeadSet (ids₁ ∪ ids₂)).varDeg v + L_R.count v ≤
        C.varDeg v + (sub.1.map (GateNode.reads (.var v))).sum +
          C.outdeg (.gate R.id) * wRep.reads (.var v) := by
    intro v
    have hpr : (C₂.pruneDeadSet (ids₁ ∪ ids₂)).varDeg v +
        ((C₂.gates.filter fun g => decide (g.id ∈ ids₁ ∪ ids₂)).map
          (GateNode.reads (.var v))).sum = C₂.outdeg (.var v) :=
      sum_reads_pruneGates (ids₁ ∪ ids₂) (.var v) C₂.gates
    have hfold : C₂.outdeg (.var v) + R.reads (.var v) =
        C₁.outdeg (.var v) + C₁.outdeg (.gate R.id) * wRep.reads (.var v) :=
      C₁.foldGate_outdeg hWF₁ wRep hfR₁ (r := .var v) (by simp)
    have hC₁_var : C₁.outdeg (.var v) =
        C.varDeg v + (sub.1.map (GateNode.reads (.var v))).sum := by
      unfold outdeg varDeg
      dsimp [C₁]
      rw [List.map_append, List.sum_append]
      rfl
    rw [hC₁_var, hC₁_outdegR] at hfold
    have htv := htree_var v
    have hle2 := hrest_var_le_C₂ v
    omega
  have hused_and_mu :
      (C₂.pruneDeadSet (ids₁ ∪ ids₂)).usedVars ⊆ C.usedVars ∧
      ((C₂.pruneDeadSet (ids₁ ∪ ids₂)).isNontrivial = true →
        (4 : ℝ) / 5 ≤ C.mu - (C₂.pruneDeadSet (ids₁ ∪ ids₂)).mu) := by
    let C_end := C₂.pruneDeadSet (ids₁ ∪ ids₂)
    have hlen_vs : vs.length = S_R.card := Finset.length_toList S_R
    have hcnt_vs : ∀ v : Fin n, vs.count v = if v ∈ S_R then 1 else 0 := by
      intro v
      have hnd : vs.Nodup := Finset.nodup_toList S_R
      by_cases hm : v ∈ S_R
      · rw [ite_pos_eq hm]; exact List.count_eq_one_of_mem hnd (Finset.mem_toList.mpr hm)
      · rw [ite_neg_eq hm]; exact List.count_eq_zero_of_not_mem (fun h => hm (Finset.mem_toList.mp h))
    have hS_le_cnt : ∀ v : Fin n, (if v ∈ S_R then 1 else 0) ≤ L_R.count v := by
      intro v
      by_cases hm : v ∈ S_R
      · rw [ite_pos_eq hm]
        simp only [S_R, oddSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        omega
      · rw [ite_neg_eq hm]; exact Nat.zero_le _
    by_cases hS1 : S_R.card = 1
    · obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hS1
      have hv₀_mem : v₀ ∈ S_R := by rw [hv₀_eq]; exact Finset.mem_singleton_self _
      have hv₀_cnt : 1 ≤ L_R.count v₀ := by
        have := hS_le_cnt v₀; rwa [ite_pos_eq hv₀_mem] at this
      have hv₀_deg : 1 ≤ C.varDeg v₀ := by
        have h1 : R.reads (.var v₀) +
            ((restR.filter fun g' => decide (g'.id ∈ ids₁ ∪ ids₂)).map
              (GateNode.reads (.var v₀))).sum ≤ C.varDeg v₀ := by
          -- R ∈ C.gates and restR ⊆ C.gates with R ∉ restR!
          clear hs hscan
          unfold varDeg outdeg
          have hsub_sum : ∀ {gs : List (GateNode n)}, GatesWF gs →
              ∀ {R₀ rest₀}, findGateSuffix R₀.id gs = some (R₀, rest₀) →
                R₀.reads (.var v₀) +
                  ((rest₀.filter fun g' => decide (g'.id ∈ ids₁ ∪ ids₂)).map
                    (GateNode.reads (.var v₀))).sum ≤
                (gs.map (GateNode.reads (.var v₀))).sum := by
            intro gs hwf R₀ rest₀ hf₀
            induction gs with
            | nil => simp [findGateSuffix] at hf₀
            | cons g rest ih =>
                obtain ⟨_, _, hrest⟩ := hwf
                dsimp [findGateSuffix] at hf₀
                simp only [List.map_cons, List.sum_cons]
                by_cases h : g.id = R₀.id
                · rw [ite_pos_eq h] at hf₀
                  cases hf₀
                  have hfl : ∀ l : List (GateNode n),
                      ((l.filter fun g' => decide (g'.id ∈ ids₁ ∪ ids₂)).map
                        (GateNode.reads (.var v₀))).sum ≤
                      (l.map (GateNode.reads (.var v₀))).sum := by
                    intro l
                    induction l with
                    | nil => simp
                    | cons a l' ihl =>
                        by_cases ha : decide (a.id ∈ ids₁ ∪ ids₂) = true
                        · rw [filter_cons_true _ a l' ha]
                          simp only [List.map_cons, List.sum_cons]; omega
                        · rw [filter_cons_false _ a l' (Bool.eq_false_iff.mpr ha)]
                          simp only [List.map_cons, List.sum_cons]; omega
                  have := hfl rest₀
                  omega
                · rw [ite_neg_eq h] at hf₀
                  have := ih hrest hf₀
                  omega
          exact hsub_sum hWF.1 hfR
        have htv0 := htree_var v₀
        omega
      have hother_le : ∀ v : Fin n, v ≠ v₀ →
          C_end.varDeg v ≤ C.varDeg v ∧ wRep.reads (.var v) = 0 := by
        intro v hne
        have hnotS : v ∉ S_R := by rw [hv₀_eq]; exact Finset.notMem_singleton.mpr hne
        have hch := (buildXorChain_reads_var C.freshGateId v vs).1 (by omega)
        have hw0 : wRep.reads (.var v) = 0 := by
          dsimp [wRep, sub]; rw [Wire.reads_addConst, hch.2, hcnt_vs v, ite_neg_eq hnotS]
        have hacc := hvar_accounting v
        have hch1 : (sub.1.map (GateNode.reads (.var v))).sum = 0 := hch.1
        rw [hch1, hw0, mul_zero, add_zero] at hacc
        exact ⟨by dsimp [C_end]; omega, hw0⟩
      refine ⟨?_, ?_⟩
      · intro v hv
        simp only [usedVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        by_cases hvv : v = v₀
        · subst hvv; omega
        · obtain ⟨hd_le, hw0⟩ := hother_le v hvv
          change 1 ≤ C_end.varDeg v + C_end.out.reads (.var v) at hv
          have hout := Wire.reads_substGate R.id wRep C.out (r := .var v) (by simp)
          have hout_eq : C_end.out = C.out.substGate R.id wRep := rfl
          rw [hout_eq, hout, hw0, mul_zero, add_zero] at hv
          omega
      · intro hnt'
        have hntC : C.isNontrivial = true := by
          rw [isNontrivial_iff]; intro hnil; rw [hnil] at hlen_strict; simp at hlen_strict
        change (4 : ℝ) / 5 ≤ C.mu - C_end.mu
        have hnt_end : C_end.isNontrivial = true := hnt'
        have hC_ge2 : 2 ≤ C.gates.length := by omega
        rw [mu_eq_of_nontrivial hntC, mu_eq_of_nontrivial hnt_end]
        have hlen2_ge : C_end.gates.length + 2 ≤ C.gates.length := by
          dsimp [C_end]; omega
        have hlen_real : (2 : ℝ) ≤ (C.gates.length : ℝ) - (C_end.gates.length : ℝ) := by
          have hc : (C_end.gates.length : ℝ) + 2 ≤ (C.gates.length : ℝ) := by
            exact_mod_cast hlen2_ge
          linarith
        have hmu_split :
            ((C.gates.length : ℝ) + ∑ v : Fin n, varWeight (C.varDeg v)) -
              ((C_end.gates.length : ℝ) + ∑ v : Fin n, varWeight (C_end.varDeg v)) =
            ((C.gates.length : ℝ) - (C_end.gates.length : ℝ)) +
              ∑ v : Fin n, (varWeight (C.varDeg v) - varWeight (C_end.varDeg v)) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [hmu_split]
        have hsplit :=
          Finset.add_sum_erase (Finset.univ : Finset (Fin n))
            (fun v => varWeight (C.varDeg v) - varWeight (C_end.varDeg v))
            (Finset.mem_univ v₀)
        rw [← hsplit]
        have hv0_ge : -(1 : ℝ) / 5 ≤ varWeight (C.varDeg v₀) - varWeight (C_end.varDeg v₀) :=
          varWeight_pos_drop_ge hv₀_deg
        have hrest_ge :
            0 ≤ ∑ v ∈ Finset.univ.erase v₀,
              (varWeight (C.varDeg v) - varWeight (C_end.varDeg v)) :=
          Finset.sum_nonneg fun v hv => by
            have hne := (Finset.mem_erase.mp hv).1
            linarith [varWeight_mono (hother_le v hne).1]
        linarith
    · -- Either `S_R.card = 0` or `2 ≤ S_R.card`: in BOTH cases `wRep.reads (.var v) = 0`
      -- and `C_end.varDeg v ≤ C.varDeg v` for ALL `v : Fin n`!
      have hall_le : ∀ v : Fin n, C_end.varDeg v ≤ C.varDeg v ∧ wRep.reads (.var v) = 0 := by
        intro v
        by_cases hS0 : S_R.card = 0
        · have hch := (buildXorChain_reads_var C.freshGateId v vs).1 (by omega)
          have hemp : S_R = ∅ := Finset.card_eq_zero.mp hS0
          have hnotS : v ∉ S_R := by simp [hemp]
          have hw0 : wRep.reads (.var v) = 0 := by
            dsimp [wRep, sub]; rw [Wire.reads_addConst, hch.2, hcnt_vs v, ite_neg_eq hnotS]
          have hacc := hvar_accounting v
          have hch1 : (sub.1.map (GateNode.reads (.var v))).sum = 0 := hch.1
          rw [hch1, hw0, mul_zero, add_zero] at hacc
          exact ⟨by dsimp [C_end]; omega, hw0⟩
        · have hS2 : 2 ≤ S_R.card := by omega
          have hch := (buildXorChain_reads_var C.freshGateId v vs).2 (by omega)
          have hw0 : wRep.reads (.var v) = 0 := by
            dsimp [wRep, sub]; rw [Wire.reads_addConst, hch.2]
          have hacc := hvar_accounting v
          have hch1 : (sub.1.map (GateNode.reads (.var v))).sum = if v ∈ S_R then 1 else 0 := by
            dsimp [sub]; rw [hch.1, hcnt_vs v]
          have hsc := hS_le_cnt v
          rw [hch1, hw0, mul_zero, add_zero] at hacc
          exact ⟨by dsimp [C_end]; omega, hw0⟩
      refine ⟨?_, ?_⟩
      · intro v hv
        simp only [usedVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        obtain ⟨hd_le, hw0⟩ := hall_le v
        change 1 ≤ C_end.varDeg v + C_end.out.reads (.var v) at hv
        have hout := Wire.reads_substGate R.id wRep C.out (r := .var v) (by simp)
        have hout_eq : C_end.out = C.out.substGate R.id wRep := rfl
        rw [hout_eq, hout, hw0, mul_zero, add_zero] at hv
        omega
      · intro hnt'
        have hntC : C.isNontrivial = true := by
          rw [isNontrivial_iff]; intro hnil; rw [hnil] at hlen_strict; simp at hlen_strict
        rw [mu_eq_of_nontrivial hntC, mu_eq_of_nontrivial hnt']
        have hlen_real : (1 : ℝ) ≤ (C.gates.length : ℝ) - (C_end.gates.length : ℝ) := by
          have hc : (C_end.gates.length : ℝ) + 1 ≤ (C.gates.length : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt hlen_strict)
          linarith
        have hsum_le :
            (∑ v : Fin n, varWeight (C_end.varDeg v)) ≤
              ∑ v : Fin n, varWeight (C.varDeg v) :=
          Finset.sum_le_sum fun v _ => varWeight_mono (hall_le v).1
        linarith
  refine ⟨C₂.pruneDeadSet_wf hWF₂ hclosed₂_gates hclosed₂_out, hlen_strict,
    fun x => (C₂.pruneDeadSet_eval hWF₂ hclosed₂_gates hclosed₂_out x).trans (heval₂ x),
    hused_and_mu.1, ?_, hused_and_mu.2⟩
  by_cases hnt' : (C₂.pruneDeadSet (ids₁ ∪ ids₂)).isNontrivial = true
  · linarith [hused_and_mu.2 hnt']
  · have hnil' : (C₂.pruneDeadSet (ids₁ ∪ ids₂)).gates = [] := by
      by_contra hne; exact hnt' ((isNontrivial_iff _).mpr hne)
    have h0 : (C₂.pruneDeadSet (ids₁ ∪ ids₂)).mu = 0 := by simp [mu, hnil']
    rw [h0]; exact C.mu_nonneg

/-- Combined atomic normalization step applying `(N1)`, `(N2)`, `(N3)`, `(N4)` in priority order. -/
noncomputable def normStep {n : ℕ} (C : B2Dag n) : Option (B2Dag n) :=
  match C.stepN1 with
  | some C' => some C'
  | none =>
      match C.stepN2 with
      | some C' => some C'
      | none =>
          match C.stepN3 with
          | some C' => some C'
          | none => C.stepN4

lemma normStep_spec {n : ℕ} {C C' : B2Dag n} (hWF : C.WF) (hs : C.normStep = some C') :
    C'.WF ∧
    C'.gates.length < C.gates.length ∧
    (∀ x : Fin n → ZMod 2, C'.eval x = C.eval x) ∧
    C'.usedVars ⊆ C.usedVars ∧
    C'.mu ≤ C.mu ∧
    (C'.isNontrivial = true → (4 : ℝ) / 5 ≤ C.mu - C'.mu) := by
  unfold normStep at hs
  cases h1 : C.stepN1 with
  | some C1 => rw [h1] at hs; injection hs with h; subst h; exact stepN1_spec hWF h1
  | none =>
      rw [h1] at hs
      cases h2 : C.stepN2 with
      | some C2 => rw [h2] at hs; injection hs with h; subst h; exact stepN2_spec hWF h2
      | none =>
          rw [h2] at hs
          cases h3 : C.stepN3 with
          | some C3 => rw [h3] at hs; injection hs with h; subst h; exact stepN3_spec hWF h3
          | none => rw [h3] at hs; exact stepN4_spec hWF hs

lemma normStep_none_iff {n : ℕ} (C : B2Dag n) :
    C.normStep = none ↔
      C.stepN1 = none ∧ C.stepN2 = none ∧ C.stepN3 = none ∧ C.stepN4 = none := by
  unfold normStep
  cases C.stepN1 <;> cases C.stepN2 <;> cases C.stepN3 <;> simp

/-- Fuel-driven canonical normalization loop. -/
noncomputable def normalizeAux {n : ℕ} : ℕ → B2Dag n → B2Dag n
  | 0, C => C
  | fuel + 1, C =>
      match C.normStep with
      | none => C
      | some C' => normalizeAux fuel C'

/-- Canonical normalization `Norm(C)` running `normStep` to fixed point (`≤ C.gates.length` steps). -/
noncomputable def normalize {n : ℕ} (C : B2Dag n) : B2Dag n :=
  normalizeAux C.gates.length C

lemma normalizeAux_spec {n : ℕ} :
    ∀ (fuel : ℕ) {C : B2Dag n}, C.WF → C.gates.length ≤ fuel →
      let N := normalizeAux fuel C
      N.WF ∧
      N.normStep = none ∧
      N.gates.length ≤ C.gates.length ∧
      (∀ x : Fin n → ZMod 2, N.eval x = C.eval x) ∧
      N.usedVars ⊆ C.usedVars ∧
      N.mu ≤ C.mu ∧
      (C.normStep ≠ none → N.isNontrivial = true → (4 : ℝ) / 5 ≤ C.mu - N.mu)
  | 0, C, hWF, hfuel => by
      have hnil : C.gates = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hnone : C.normStep = none := by
        rw [normStep_none_iff]
        simp [stepN1, stepN2, stepN2.go, stepN3, stepN3.scanE, stepN4, stepN4.scan, hnil]
      refine ⟨hWF, hnone, le_rfl, fun _ => rfl, Finset.Subset.refl _, le_rfl,
        fun h => False.elim (h hnone)⟩
  | fuel + 1, C, hWF, hfuel => by
      dsimp [normalizeAux]
      cases hs : C.normStep with
      | none =>
          refine ⟨hWF, hs, le_rfl, fun _ => rfl, Finset.Subset.refl _, le_rfl,
            fun h => False.elim (h rfl)⟩
      | some C₁ =>
          obtain ⟨hWF₁, hlt₁, hev₁, hused₁, hmu₁, hdrop₁⟩ := normStep_spec hWF hs
          obtain ⟨hWFN, hnoneN, hlenN, hevN, husedN, hmuN, _⟩ :=
            normalizeAux_spec fuel hWF₁ (by omega)
          refine ⟨hWFN, hnoneN, hlenN.trans (Nat.le_of_lt hlt₁),
            fun x => (hevN x).trans (hev₁ x),
            Finset.Subset.trans husedN hused₁,
            hmuN.trans hmu₁, fun _ hntN => ?_⟩
          have hnt₁ : C₁.isNontrivial = true := by
            rw [isNontrivial_iff] at hntN ⊢
            intro hnil₁
            rw [hnil₁] at hlenN
            exact hntN (List.eq_nil_of_length_eq_zero (by simpa using hlenN))
          have hd1 := hdrop₁ hnt₁
          linarith

/-- **`Lemma 3AN.1` (Canonical Normalization Soundness & Monotonicity)**: `C.normalize` is
well-formed, fixed under `(N1)`–`(N4)`, functionally equivalent to `C`, never introduces variables,
never increases `μ`, and decreases `μ` by at least `4/5` whenever at least one normalization step
fires and `(C.normalize).isNontrivial = true`. -/
theorem normalize_spec {n : ℕ} {C : B2Dag n} (hWF : C.WF) :
    (C.normalize).WF ∧
    (C.normalize).normStep = none ∧
    (C.normalize).gates.length ≤ C.gates.length ∧
    (∀ x : Fin n → ZMod 2, (C.normalize).eval x = C.eval x) ∧
    (C.normalize).usedVars ⊆ C.usedVars ∧
    (C.normalize).mu ≤ C.mu ∧
    (C.normStep ≠ none → (C.normalize).isNontrivial = true →
      (4 : ℝ) / 5 ≤ C.mu - (C.normalize).mu) :=
  normalizeAux_spec C.gates.length hWF le_rfl

/-- Contrapositive survival-rigidity corollary for `Case 5.2.2(d-ii)`: if `C.normalize` is
nontrivial and `C.mu - (C.normalize).mu < 4 / 5`, then zero normalization steps fired (`C.normalize = C`
and `C.normStep = none`). -/
theorem normalize_eq_self_of_mu_drop_lt {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    (hnt : (C.normalize).isNontrivial = true)
    (hlt : C.mu - (C.normalize).mu < (4 : ℝ) / 5) :
    C.normalize = C ∧ C.normStep = none := by
  have hsp := C.normalize_spec hWF
  have hnone : C.normStep = none := by
    by_contra hne
    have hge := hsp.2.2.2.2.2.2 hne hnt
    linarith
  refine ⟨?_, hnone⟩
  unfold normalize
  cases hlen : C.gates.length with
  | zero => rfl
  | succ k => simp [normalizeAux, hnone]

/-- If `C.normStep = none` and `C.out` reads no internal gate (i.e., `C.out` is a constant or a
primary-variable literal), then `C.gates = []`. -/
lemma gates_nil_of_normStep_none_of_out_no_gate {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    (hnone : C.normStep = none)
    (hout : ∀ gid : ℕ, C.out.reads (.gate gid) = 0) :
    C.gates = [] := by
  cases hgs : C.gates with
  | nil => rfl
  | cons g rest =>
      exfalso
      have hwf_gs := hWF.1
      rw [hgs] at hwf_gs
      obtain ⟨hnot, hval, hrest⟩ := hwf_gs
      have hg_deg0 : C.outdeg (.gate g.id) = 0 := by
        unfold outdeg
        rw [hgs, List.map_cons, List.sum_cons,
          GateNode.reads_gate_zero_of_valid hnot hval,
          sum_reads_gate_zero_of_not_mem hrest hnot]
      have h1_none : C.stepN1 = none := ((normStep_none_iff C).mp hnone).1
      unfold stepN1 at h1_none
      rw [hgs] at h1_none
      let p : GateNode n → Bool := fun x =>
        decide (C.out.reads (.gate x.id) = 0 ∧ C.outdeg (.gate x.id) = 0)
      have hpred : p g = true := decide_eq_true ⟨hout g.id, hg_deg0⟩
      change (match List.find? p (g :: rest) with | none => none | some g => _) = none at h1_none
      rw [List.find?_cons_of_pos hpred] at h1_none
      nomatch h1_none

/-- Whenever `C.out` reads no internal gate (constant or primary-variable literal), `C.normalize`
collapses completely to zero gates (`(C.normalize).isNontrivial = false`). -/
theorem normalize_isNontrivial_false_of_out_no_gate {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    (hout : ∀ gid : ℕ, C.out.reads (.gate gid) = 0) :
    (C.normalize).isNontrivial = false := by
  have hout_pres : ∀ (fuel : ℕ) {D : B2Dag n}, D.WF →
      (∀ gid : ℕ, D.out.reads (.gate gid) = 0) →
      ∀ gid : ℕ, (normalizeAux fuel D).out.reads (.gate gid) = 0 := by
    intro fuel
    induction fuel with
    | zero => intro D _ h; exact h
    | succ fuel ih =>
        intro D hDWF hDout
        dsimp [normalizeAux]
        cases hs : D.normStep with
        | none => exact hDout
        | some D' =>
            have hD'WF := (normStep_spec hDWF hs).1
            refine ih hD'WF fun gid => ?_
            -- Observe: if D.out reads NO `.gate`, then `substGate` / `pruneDeadSet` on D.out leaves D.out UNCHANGED!
            have hout_eq : D'.out = D.out := by
              have h_sub_id : ∀ (tid : ℕ) (w : Wire n), D.out.substGate tid w = D.out := by
                intro tid w
                cases ho : D.out with
                | const _ => rfl
                | lit src neg =>
                    cases src with
                    | var _ => rfl
                    | gate g0 =>
                        have h0 := hDout g0
                        rw [ho] at h0
                        simp [Wire.reads] at h0
              unfold normStep at hs
              cases h1 : D.stepN1 with
              | some C1 =>
                  rw [h1] at hs; injection hs with hEq; rw [← hEq]
                  unfold stepN1 at h1
                  let p1 : GateNode n → Bool := fun g =>
                    decide (D.out.reads (.gate g.id) = 0 ∧ D.outdeg (.gate g.id) = 0)
                  cases hf : D.gates.find? p1 with
                  | none =>
                      change (match D.gates.find? p1 with | none => none | some g => _) = _ at h1
                      rw [hf] at h1; nomatch h1
                  | some g0 =>
                      change (match D.gates.find? p1 with | none => none | some g => _) = _ at h1
                      rw [hf] at h1; injection h1 with h'; rw [← h']; rfl
              | none =>
                  rw [h1] at hs
                  cases h2 : D.stepN2 with
                  | some C2 =>
                      rw [h2] at hs; injection hs with hEq; rw [← hEq]
                      unfold stepN2 at h2
                      have hgo : ∀ l {X : B2Dag n}, stepN2.go D l = some X → X.out = D.out := by
                        intro l X hl
                        induction l with
                        | nil => simp [stepN2.go] at hl
                        | cons g r ihr =>
                            dsimp [stepN2.go] at hl
                            cases hc : classifyGate g with
                            | collapsible w =>
                                rw [hc] at hl; injection hl with h'; rw [← h']
                                exact h_sub_id g.id w
                            | xor2 _ _ _ => rw [hc] at hl; exact ihr hl
                            | and2 _ _ _ _ _ => rw [hc] at hl; exact ihr hl
                      exact hgo D.gates h2
                  | none =>
                      rw [h2] at hs
                      cases h3 : D.stepN3 with
                      | some C3 =>
                          rw [h3] at hs; injection hs with hEq; rw [← hEq]
                          unfold stepN3 at h3
                          have hfd : ∀ E l {X : B2Dag n},
                              stepN3.findD D E l = some X → X.out = D.out := by
                            intro E l X hl
                            induction l with
                            | nil => simp [stepN3.findD] at hl
                            | cons g r ihr =>
                                dsimp [stepN3.findD] at hl
                                by_cases hc : D.out.reads (.gate g.id) = 0 ∧ D.outdeg (.gate g.id) = 1
                                · rw [ite_pos_eq hc] at hl
                                  cases hrw : rewireUselessConsumer? g E with
                                  | none => rw [hrw] at hl; exact ihr hl
                                  | some E' =>
                                      rw [hrw] at hl; injection hl with h'; rw [← h']; rfl
                                · rw [ite_neg_eq hc] at hl; exact ihr hl
                          have hsc : ∀ l {X : B2Dag n},
                              stepN3.scanE D l = some X → X.out = D.out := by
                            intro l X hl
                            induction l with
                            | nil => simp [stepN3.scanE] at hl
                            | cons E r ihr =>
                                dsimp [stepN3.scanE] at hl
                                cases hf : stepN3.findD D E r with
                                | none => rw [hf] at hl; exact ihr hl
                                | some Y =>
                                    rw [hf] at hl; injection hl with h'; rw [← h']
                                    exact hfd E r hf
                          exact hsc D.gates h3
                      | none =>
                          rw [h3] at hs
                          unfold stepN4 at hs
                          have hsc4 : ∀ l {X : B2Dag n},
                              stepN4.scan D l = some X → X.out = D.out := by
                            intro l X hl
                            induction l with
                            | nil => simp [stepN4.scan] at hl
                            | cons R r ihr =>
                                dsimp [stepN4.scan] at hl
                                cases hc : classifyGate R with
                                | collapsible _ => rw [hc] at hl; exact ihr hl
                                | and2 _ _ _ _ _ => rw [hc] at hl; exact ihr hl
                                | xor2 r₁ r₂ cg =>
                                    rw [hc] at hl; dsimp only at hl
                                    cases ht1 : exclTreeOfRef D.isExclGate r r₁ with
                                    | none => rw [ht1] at hl; exact ihr hl
                                    | some t1 =>
                                        rcases t1 with ⟨ids₁, lvs₁, c₁⟩
                                        rw [ht1] at hl
                                        cases ht2 : exclTreeOfRef D.isExclGate r r₂ with
                                        | none => rw [ht2] at hl; exact ihr hl
                                        | some t2 =>
                                            rcases t2 with ⟨ids₂, lvs₂, c₂⟩
                                            rw [ht2] at hl
                                            dsimp only at hl
                                            by_cases hcd : Disjoint ids₁ ids₂ ∧ ¬ (lvs₁ ++ lvs₂).Nodup
                                            · rw [ite_pos_eq hcd] at hl
                                              injection hl with h'; rw [← h']
                                              exact h_sub_id R.id _
                                            · rw [ite_neg_eq hcd] at hl
                                              exact ihr hl
                          exact hsc4 D.gates hs
            rw [hout_eq]
            exact hDout gid
  have hsp := C.normalize_spec hWF
  have hnil := gates_nil_of_normStep_none_of_out_no_gate hsp.1 hsp.2.1
    (hout_pres C.gates.length hWF hout)
  simp [isNontrivial, hnil]

private lemma gatesWF_of_append_right {n : ℕ} {pref suf : List (GateNode n)}
    (hwf : GatesWF (pref ++ suf)) : GatesWF suf := by
  induction pref with
  | nil => exact hwf
  | cons _ _ ih => exact ih hwf.2.2

/-- Automatic disjointness of the gate-ID sets of the two exclusive `1-xor` input subtrees of any
non-collapsible gate `G ∈ C.gates`. -/
lemma disjoint_exclTreeOfRef {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {G : GateNode n} {restG : List (GateNode n)}
    (hfG : findGateSuffix G.id C.gates = some (G, restG))
    {r₁ r₂ : BaseRef n}
    (hreadsG : ∀ d : ℕ,
      G.reads (.gate d) = (if r₁ = .gate d then 1 else 0) + (if r₂ = .gate d then 1 else 0))
    {ids₁ ids₂ : Finset ℕ} {lvs₁ lvs₂ : List (Fin n)} {c₁ c₂ : ZMod 2}
    (ht1 : exclTreeOfRef C.isExclGate restG r₁ = some (ids₁, lvs₁, c₁))
    (ht2 : exclTreeOfRef C.isExclGate restG r₂ = some (ids₂, lvs₂, c₂)) :
    Disjoint ids₁ ids₂ := by
  obtain ⟨_, _, _, hG_val, hwfRestG, _, _⟩ := findGateSuffix_some_props hWF.1 hfG
  have hr1_val : (Wire.lit r₁ 0).Valid (gateIds restG) := by
    cases r₁ with
    | var _ => trivial
    | gate id1 =>
        have h1 : 1 ≤ G.reads (.gate id1) := by rw [hreadsG]; simp
        by_contra hni
        have h0 := GateNode.reads_gate_zero_of_valid hni hG_val
        omega
  have hr2_val : (Wire.lit r₂ 0).Valid (gateIds restG) := by
    cases r₂ with
    | var _ => trivial
    | gate id2 =>
        have h1 : 1 ≤ G.reads (.gate id2) := by rw [hreadsG]; simp
        by_contra hni
        have h0 := GateNode.reads_gate_zero_of_valid hni hG_val
        omega
  obtain ⟨hsub1, hex1, _, _, _, hg1⟩ :=
    exclTreeOfRef_props C.isExclGate hwfRestG hr1_val ht1
  obtain ⟨_, _, _, _, _, hg2⟩ :=
    exclTreeOfRef_props C.isExclGate hwfRestG hr2_val ht2
  rw [Finset.disjoint_left]
  intro d hd1 hd2
  let p : GateNode n → Bool := fun g => decide (g.id ∈ ids₁ ∧ g.id ∈ ids₂)
  have hex_in_rest : ∃ g ∈ restG, p g = true := by
    obtain ⟨g, hg, hid⟩ := mem_gateIds_iff.mp (hsub1 hd1)
    exact ⟨g, hg, decide_eq_true ⟨hid ▸ hd1, hid ▸ hd2⟩⟩
  cases hfind : restG.find? p with
  | none =>
      rcases hex_in_rest with ⟨g, hg, hp⟩
      exact (List.find?_eq_none.mp hfind g hg) hp
  | some gStar =>
      obtain ⟨hpStar, pref, suf, hsplit, hpref_none⟩ :=
        List.find?_eq_some_iff_append.mp hfind
      obtain ⟨hStar1, hStar2⟩ := of_decide_eq_true hpStar
      have hwf_tail : GatesWF (gStar :: suf) := by
        rw [hsplit] at hwfRestG
        exact gatesWF_of_append_right hwfRestG
      obtain ⟨hnot_suf, hval_Star, hwf_suf⟩ := hwf_tail
      have htail_zero : ∀ h ∈ gStar :: suf, h.reads (.gate gStar.id) = 0 := by
        intro h hh
        rcases List.mem_cons.mp hh with rfl | hms
        · exact GateNode.reads_gate_zero_of_valid hnot_suf hval_Star
        · have hle : h.reads (.gate gStar.id) ≤
              (suf.map (GateNode.reads (.gate gStar.id))).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hms)
          have h0 := sum_reads_gate_zero_of_not_mem hwf_suf hnot_suf
          omega
      have hfilt_tail_zero : ∀ (s : Finset ℕ),
          (((gStar :: suf).filter fun h => decide (h.id ∈ s)).map
            (GateNode.reads (.gate gStar.id))).sum = 0 := by
        intro s
        have h1 : ∀ l : List (GateNode n),
            (∀ h ∈ l, h.reads (.gate gStar.id) = 0) →
            ((l.filter fun h => decide (h.id ∈ s)).map
              (GateNode.reads (.gate gStar.id))).sum = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a l' ihl =>
              have ha0 := hl a (List.mem_cons_self ..)
              have hr0 := ihl fun b hb => hl b (List.mem_cons_of_mem _ hb)
              by_cases hs : decide (a.id ∈ s) = true
              · rw [filter_cons_true _ a l' hs]; simp [ha0, hr0]
              · rw [filter_cons_false _ a l' (Bool.eq_false_iff.mpr hs)]; exact hr0
        exact h1 (gStar :: suf) htail_zero
      have hpref_sum_le :
          ((pref.filter fun h => decide (h.id ∈ ids₁)).map
              (GateNode.reads (.gate gStar.id))).sum +
            ((pref.filter fun h => decide (h.id ∈ ids₂)).map
              (GateNode.reads (.gate gStar.id))).sum ≤
          (pref.map (GateNode.reads (.gate gStar.id))).sum := by
        have h1 : ∀ l : List (GateNode n),
            (∀ h ∈ l, ¬ (p h = true)) →
            ((l.filter fun h => decide (h.id ∈ ids₁)).map
                (GateNode.reads (.gate gStar.id))).sum +
              ((l.filter fun h => decide (h.id ∈ ids₂)).map
                (GateNode.reads (.gate gStar.id))).sum ≤
            (l.map (GateNode.reads (.gate gStar.id))).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a l' ihl =>
              have ha_not := hl a (List.mem_cons_self ..)
              have ihl' := ihl fun b hb => hl b (List.mem_cons_of_mem _ hb)
              simp only [List.map_cons, List.sum_cons]
              by_cases h1a : a.id ∈ ids₁
              · have h2a : a.id ∉ ids₂ := fun h2 => ha_not (decide_eq_true ⟨h1a, h2⟩)
                rw [filter_cons_true _ a l' (decide_eq_true h1a),
                  filter_cons_false _ a l' (decide_eq_false h2a)]
                simp only [List.map_cons, List.sum_cons]
                omega
              · rw [filter_cons_false _ a l' (decide_eq_false h1a)]
                by_cases h2a : a.id ∈ ids₂
                · rw [filter_cons_true _ a l' (decide_eq_true h2a)]
                  simp only [List.map_cons, List.sum_cons]
                  omega
                · rw [filter_cons_false _ a l' (decide_eq_false h2a)]
                  omega
        exact h1 pref fun a ha => by simpa using hpref_none a ha
      have he1 := hg1 gStar.id hStar1
      have he2 := hg2 gStar.id hStar2
      rw [hsplit, List.filter_append, List.map_append, List.sum_append,
        hfilt_tail_zero ids₁, add_zero] at he1
      rw [hsplit, List.filter_append, List.map_append, List.sum_append,
        hfilt_tail_zero ids₂, add_zero] at he2
      have hG_plus_rest_le :
          G.reads (.gate gStar.id) +
            (pref.map (GateNode.reads (.gate gStar.id))).sum ≤
          C.outdeg (.gate gStar.id) := by
        have hrest_le :
            (pref.map (GateNode.reads (.gate gStar.id))).sum ≤
              (restG.map (GateNode.reads (.gate gStar.id))).sum := by
          rw [hsplit, List.map_append, List.sum_append]
          omega
        have hG_rest_le : ∀ {gs : List (GateNode n)},
            findGateSuffix G.id gs = some (G, restG) →
            G.reads (.gate gStar.id) +
              (restG.map (GateNode.reads (.gate gStar.id))).sum ≤
            (gs.map (GateNode.reads (.gate gStar.id))).sum := by
          intro gs hf
          induction gs with
          | nil => simp [findGateSuffix] at hf
          | cons g r ihr =>
              dsimp [findGateSuffix] at hf
              simp only [List.map_cons, List.sum_cons]
              by_cases h : g.id = G.id
              · rw [ite_pos_eq h] at hf; cases hf; omega
              · rw [ite_neg_eq h] at hf; have := ihr hf; omega
        unfold outdeg
        have := hG_rest_le hfG
        omega
      have hex_Star := of_decide_eq_true (hex1 gStar.id hStar1)
      have hdeg1 : C.outdeg (.gate gStar.id) = 1 := hex_Star.2
      have hG_eq := hreadsG gStar.id
      have hl1 : (Wire.lit r₁ 0).reads (.gate gStar.id) =
          if r₁ = .gate gStar.id then 1 else 0 := rfl
      have hl2 : (Wire.lit r₂ 0).reads (.gate gStar.id) =
          if r₂ = .gate gStar.id then 1 else 0 := rfl
      rw [← hl1, ← hl2] at hG_eq
      omega

end B2Dag

end TruthMines.Results.B2AffineCorrelation26n
