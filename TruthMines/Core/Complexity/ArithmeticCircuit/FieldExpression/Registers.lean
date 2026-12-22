module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Target
public import TruthMines.Core.Complexity.ArithmeticCircuit.BrentProgram

/-!
# Compiling neutral coefficients on the actual shared gate DAG

This is the literal-permitting counterpart of the scalar-free evaluator's
ports: the underlying `ClockExt`, wire embeddings, earliest clock, and gate
append are the same. Only literal zero and one can be exposed directly.
Neutral operations connect an existing wire without allocating an operation.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

variable {K V : Type*} [CommRing K] {n : ℕ} {d : CircuitDag K V n}

/-- Additional invariant for the division-allowing language's two fixed literals. -/
structure SimpleExt (d : CircuitDag K V n) extends ClockExt d where
  liftSimple : ∀ w, simpleWire w → simpleWire (lift w)
  safe : simpleGates d → simpleGates dag

def SimpleExt.ident (d : CircuitDag K V n) : SimpleExt d where
  toClockExt := ClockExt.ident d
  liftSimple _ h := h
  safe := id

def SimpleExt.follow (E : SimpleExt d) (F : SimpleExt E.dag) : SimpleExt d where
  toClockExt := E.toClockExt.follow F.toClockExt
  liftSimple w h := F.liftSimple _ (E.liftSimple w h)
  safe h := F.safe (E.safe h)

def SimpleExt.emit (d : CircuitDag K V n) (op : GateOp) (h : op ≠ .sub) (x y : WireRef K V n)
    (hx : simpleWire x) (hy : simpleWire y) : SimpleExt d where
  toClockExt := ClockExt.append d op h x y
  liftSimple w hw := by rcases w with v | (k | i) <;> exact hw
  safe hd := ⟨hd,hx,hy⟩

/-- Source-known constants, never tests of actual input values. A generic port
may carry the constant polynomial accidentally without changing its static tag. -/
inductive Kind
  | zero
  | one
  | general
  deriving DecidableEq, Repr

/-- A tagged actual wire whose asserted constant class is sound. -/
structure Reg (d : CircuitDag K V n) where
  wire : WireRef K V n
  simple : simpleWire wire
  kind : Kind
  knownZero : kind = .zero → evalWire d wire = 0
  knownOne : kind = .one → evalWire d wire = 1

noncomputable def Reg.value (x : Reg d) := evalWire d x.wire

def Reg.time (x : Reg d) := arrival d x.wire

noncomputable def Reg.literal (d : CircuitDag K V n) (b : Bool) : Reg d := by
  cases b
  · exact ⟨.inr (.inl 0), Or.inl rfl, .zero, fun _ => by simp, by simp⟩
  · exact ⟨.inr (.inl 1), Or.inr rfl, .one, by simp, fun _ => by simp⟩

def Reg.atom (d : CircuitDag K V n) (v : V) : Reg d :=
  ⟨.inl v, trivial, .general, by simp, by simp⟩

/-- Forget a static constant without altering its location, mathematical value, or clock. -/
def Reg.unmark (x : Reg d) : Reg d := ⟨x.wire, x.simple, .general, by simp, by simp⟩

def Reg.keep (x : Reg d) (E : SimpleExt d) : Reg E.dag where
  wire := E.lift x.wire
  simple := E.liftSimple x.wire x.simple
  kind := x.kind
  knownZero h := (E.lift_eval _).trans (x.knownZero h)
  knownOne h := (E.lift_eval _).trans (x.knownOne h)

@[simp] theorem Reg.keep_value (x : Reg d) (E : SimpleExt d) : (x.keep E).value = x.value := E.lift_eval _
@[simp] theorem Reg.keep_time (x : Reg d) (E : SimpleExt d) : (x.keep E).time = x.time := E.liftTime _
@[simp] theorem Reg.keep_kind (x : Reg d) (E : SimpleExt d) : (x.keep E).kind = x.kind := rfl

@[simp] theorem Reg.literal_zero_value (d : CircuitDag K V n) : (Reg.literal d false).value = 0 := by
  simp [Reg.literal, Reg.value]

@[simp] theorem Reg.literal_one_value (d : CircuitDag K V n) : (Reg.literal d true).value = 1 := by
  simp [Reg.literal, Reg.value]

@[simp] theorem Reg.literal_time (d : CircuitDag K V n) (b : Bool) : (Reg.literal d b).time = 0 := by
  cases b <;> rfl

/-- A concrete, potentially empty suffix and its one output. -/
structure GateStep (d : CircuitDag K V n) where
  ext : SimpleExt d
  out : Reg ext.dag

def GateStep.existing (x : Reg d) : GateStep d := ⟨SimpleExt.ident d, x⟩

noncomputable def GateStep.zero (d : CircuitDag K V n) : GateStep d :=
  GateStep.existing (Reg.literal d false)

def binaryOp : Bool → GateOp
  | false => .add
  | true => .mul

def GateStep.emit (mul : Bool) (x y : Reg d) : GateStep d := by
  let E := SimpleExt.emit d (binaryOp mul) (by cases mul <;> decide)
    x.wire y.wire x.simple y.simple
  exact ⟨E, ⟨.inr (.inr (Fin.last n)), trivial, .general, by simp, by simp⟩⟩

@[simp] theorem GateStep.emit_value (b : Bool) (x y : Reg d) :
    (GateStep.emit b x y).out.value = (binaryOp b).applyPoly x.value y.value := evalWire_last _ _ _ _

@[simp] theorem GateStep.emit_time (b : Bool) (x y : Reg d) :
    (GateStep.emit b x y).out.time = max x.time y.time + 1 := arrival_last _ _ _ _

/-- Choices for one operation, determined solely from op and the static tags. -/
inductive Action
  | zero | left | right | gate
  deriving DecidableEq, Repr

def action (mul : Bool) (x y : Kind) : Action :=
  if mul then
    if x = .zero || y = .zero then .zero else
    if x = .one then .right else if y = .one then .left else .gate
  else if x = .zero then .right else if y = .zero then .left else .gate

def outputKind (op : Bool) (x y : Kind) : Kind :=
  match action op x y with
  | .zero => .zero
  | .left => x
  | .right => y
  | .gate => .general

def price (op : Bool) (x y : Kind) : ℕ := if action op x y = .gate then 1 else 0

/-- Neutral cases genuinely reuse an input (or the fixed zero); only `.gate`
creates a new member of the original array. -/
noncomputable def perform (a : Action) (b : Bool) (x y : Reg d) : GateStep d :=
  match a with
  | .zero => GateStep.zero d
  | .left => GateStep.existing x
  | .right => GateStep.existing y
  | .gate => GateStep.emit b x y

noncomputable def combine (b : Bool) (x y : Reg d) : GateStep d :=
  perform (action b x.kind y.kind) b x y

private theorem perform_value (a : Action) (b : Bool) (x y : Reg d) :
    (perform a b x y).out.value = match a with
      | .zero => 0 | .left => x.value | .right => y.value
      | .gate => (binaryOp b).applyPoly x.value y.value := by
  cases a
  · exact Reg.literal_zero_value d
  · rfl
  · rfl
  · exact GateStep.emit_value b x y

theorem combine_size (b : Bool) (x y : Reg d) :
    (combine b x y).ext.size = n + price b x.kind y.kind := by
  unfold combine price
  cases action b x.kind y.kind <;> rfl

theorem combine_kind (b : Bool) (x y : Reg d) :
    (combine b x y).out.kind = outputKind b x.kind y.kind := by
  unfold combine outputKind
  cases action b x.kind y.kind <;> rfl

theorem combine_value (b : Bool) (x y : Reg d) :
    (combine b x y).out.value = (binaryOp b).applyPoly x.value y.value := by
  have xz : x.kind = .zero → x.value = 0 := x.knownZero
  have xo : x.kind = .one → x.value = 1 := x.knownOne
  have yz : y.kind = .zero → y.value = 0 := y.knownZero
  have yo : y.kind = .one → y.value = 1 := y.knownOne
  unfold combine
  rw [perform_value]
  cases b <;> cases hx : x.kind <;> cases hy : y.kind <;>
    simp_all [action, binaryOp, GateOp.applyPoly]

/-- A neutral step never delays an input; a real gate costs exactly one layer.
The entire enlarged array, including any earlier independent work, is also bounded. -/
theorem combine_clock (b : Bool) (x y : Reg d) :
    (combine b x y).out.time ≤ max x.time y.time + price b x.kind y.kind ∧
    horizon (combine b x y).ext.dag ≤ max (horizon d) (max x.time y.time + price b x.kind y.kind) := by
  unfold combine price
  cases action b x.kind y.kind
  · change (Reg.literal d false).time ≤ _ ∧ horizon d ≤ _
    simp
  · change x.time ≤ _ ∧ horizon d ≤ _
    exact ⟨le_max_left _ _, le_max_left _ _⟩
  · change y.time ≤ _ ∧ horizon d ≤ _
    exact ⟨le_max_right _ _, le_max_left _ _⟩
  · change (GateStep.emit b x y).out.time ≤ _ ∧ horizon (GateStep.emit b x y).ext.dag ≤ _
    rw [GateStep.emit_time]
    exact ⟨le_rfl, le_rfl⟩

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
