module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BrentEvaluation
public import TruthMines.Core.Complexity.ArithmeticCircuit.Composition

/-!
# Building a shared evaluation circuit with checked arrival times

The underlying program and its value-preserving wire embeddings are the existing
`CircuitDag` and `DagExt`. Adding time tags does not serialize independent
subprograms: only an actual edge can postpone a gate. We track both the largest
time of every new gate and the time at which each requested output is available.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent

variable {K V : Type*} {n : ℕ}

/-- Earliest tick of each gate when there is no processor limit. -/
def starts : {n : ℕ} → CircuitDag K V n → Fin n → ℕ
  | 0, .nil, i => i.elim0
  | _ + 1, .snoc d _ l r, i => Fin.lastCases
      (max (l.readyAt (starts d)) (r.readyAt (starts d))) (starts d) i

/-- Availability of a wire in the earliest unlimited-processor schedule. -/
def arrival (d : CircuitDag K V n) (w : WireRef K V n) := w.readyAt (starts d)

/-- First tick after all gates have completed, including unused internal gates. -/
def horizon : {n : ℕ} → CircuitDag K V n → ℕ
  | 0, .nil => 0
  | _ + 1, .snoc d _ l r => max (horizon d) (max (arrival d l) (arrival d r) + 1)

@[simp] theorem starts_old (d : CircuitDag K V n) (op : GateOp) (l r : WireRef K V n)
    (i : Fin n) : starts (.snoc d op l r) i.castSucc = starts d i := by simp [starts]

@[simp] theorem starts_last (d : CircuitDag K V n) (op : GateOp) (l r : WireRef K V n) :
    starts (.snoc d op l r) (Fin.last n) = max (arrival d l) (arrival d r) := by
  simp [starts, arrival]

@[simp] theorem arrival_weaken (d : CircuitDag K V n) (op : GateOp) (l r w : WireRef K V n) :
    arrival (.snoc d op l r) w.weaken = arrival d w := by
  rcases w with v | (k | i) <;> simp [arrival, WireRef.weaken, WireRef.readyAt]

@[simp] theorem arrival_last (d : CircuitDag K V n) (op : GateOp) (l r : WireRef K V n) :
    arrival (.snoc d op l r) (.inr (.inr (Fin.last n))) = max (arrival d l) (arrival d r) + 1 := by
  simp [arrival, WireRef.readyAt]

theorem valid_starts (d : CircuitDag K V n) : d.RespectsWires (starts d) := by
  induction d with
  | nil => trivial
  | @snoc n prev op l r ih =>
    change prev.RespectsWires _ ∧ _ ≤ _ ∧ _ ≤ _
    simpa [starts_old, starts_last, arrival] using
      (show prev.RespectsWires (starts prev) ∧
        arrival prev l ≤ max (arrival prev l) (arrival prev r) ∧
        arrival prev r ≤ max (arrival prev l) (arrival prev r) from
        ⟨ih, le_max_left _ _, le_max_right _ _⟩)

theorem starts_lt_horizon (d : CircuitDag K V n) (i : Fin n) : starts d i < horizon d := by
  induction d with
  | nil => exact i.elim0
  | @snoc n prev op l r ih =>
    induction i using Fin.lastCases with
    | last => rw [starts_last, horizon]; omega
    | cast i => rw [starts_old, horizon]; exact (ih i).trans_le (le_max_left _ _)

/-- A usable wire, with no free scalar (primary atom or actual previous gate). -/
abbrev LiveWire (_d : CircuitDag K V n) := { w : WireRef K V n // atomOrGate w }

/-- Timing and instruction-set preservation are independent of the choice of
permitted constant wires. The scalar-free evaluator and the evaluator with
the two fixed homogeneous-coordinate literals share this exact extension. -/
structure ClockExt [CommRing K] (d : CircuitDag K V n) extends DagExt d where
  liftTime : ∀ w, arrival dag (lift w) = arrival d w
  permitted : d.AddMulOnly → dag.AddMulOnly

/-- A scalar-free specialization, preserving both the arithmetic instruction set
and the restriction that every operand is an actual atom or a gate. -/
structure Builder [CommRing K] (d : CircuitDag K V n) extends ClockExt d where
  liftAtomic : ∀ w, atomOrGate w → atomOrGate (lift w)
  atoms : atomicGates d → atomicGates dag

variable [CommRing K] {d : CircuitDag K V n}

/-- The identity clocked extension. -/
def ClockExt.ident (d : CircuitDag K V n) : ClockExt d where
  toDagExt := DagExt.refl d
  liftTime _ := rfl
  permitted := id

/-- Compose real extensions, preserving both the denotation and clock of old wires. -/
def ClockExt.follow (E : ClockExt d) (F : ClockExt E.dag) : ClockExt d where
  size := F.size
  dag := F.dag
  lift := fun w => F.lift (E.lift w)
  lift_eval w := (F.lift_eval (E.lift w)).trans (E.lift_eval w)
  liftTime w := (F.liftTime (E.lift w)).trans (E.liftTime w)
  permitted h := F.permitted (E.permitted h)

/-- The same physical binary arithmetic gate for every permitted choice of operand wires. -/
def ClockExt.append (d : CircuitDag K V n) (op : GateOp) (hop : op ≠ .sub)
    (l r : WireRef K V n) : ClockExt d where
  toDagExt := (DagExt.refl d).snocGate op l r
  liftTime _ := arrival_weaken _ _ _ _ _
  permitted h := ⟨h, hop⟩

/-- No new gate. -/
def Builder.ident (d : CircuitDag K V n) : Builder d where
  toClockExt := ClockExt.ident d
  liftAtomic _ h := h
  atoms := id

/-- Compose two real extensions. Reusing an earlier wire does not copy its gate. -/
def Builder.follow (E : Builder d) (F : Builder E.dag) : Builder d where
  toClockExt := E.toClockExt.follow F.toClockExt
  liftAtomic w h := F.liftAtomic _ (E.liftAtomic w h)
  atoms h := F.atoms (E.atoms h)

/-- Embed an existing primary atom or gate into an extension. -/
def Builder.keep (E : Builder d) (w : LiveWire d) : LiveWire E.dag :=
  ⟨E.lift w.val, E.liftAtomic _ w.property⟩

@[simp] theorem Builder.keep_time (E : Builder d) (w : LiveWire d) :
    arrival E.dag (E.keep w).val = arrival d w.val := E.liftTime _

@[simp] theorem Builder.keep_eval (E : Builder d) (w : LiveWire d) :
    evalWire E.dag (E.keep w).val = evalWire d w.val := E.lift_eval _

/-- Append one arithmetic instruction to the same gate array. -/
def Builder.append (d : CircuitDag K V n) (op : GateOp) (hop : op ≠ .sub)
    (l r : LiveWire d) : Builder d where
  toClockExt := ClockExt.append d op hop l.val r.val
  liftAtomic w hw := by rcases w with v | (k | i) <;> exact hw
  atoms h := ⟨h, l.property, r.property⟩

/-- A checked budget on an extension of an arbitrary existing gate array.
Independent branches may start at tick zero even when appended after a long prefix. -/
structure Expansion (d : CircuitDag K V n) (work ticks : ℕ) extends Builder d where
  cost : size ≤ n + work
  span : horizon dag ≤ max (horizon d) ticks

/-- An already available input or earlier gate with its formal value and deadline. -/
structure Port (d : CircuitDag K V n) (f : MvPolynomial V K) (ticks : ℕ) where
  wire : LiveWire d
  eval : evalWire d wire.val = f
  ready : arrival d wire.val ≤ ticks

variable {f g : MvPolynomial V K} {w t s u w' t' : ℕ}

/-- Starting with no new operation preserves all of the old program. -/
def Expansion.ident (d : CircuitDag K V n) : Expansion d 0 0 where
  toBuilder := Builder.ident d
  cost := Nat.le_refl _
  span := le_max_left _ _

/-- Sequential construction of two gate-list suffixes sums work but bounds actual
arrival times by the maximum of their certified deadlines, not their sum. -/
def Expansion.follow (E : Expansion d w t) (F : Expansion E.dag s u) :
    Expansion d (w + s) (max t u) where
  toBuilder := E.toBuilder.follow F.toBuilder
  cost := by have he := E.cost; have hf := F.cost; change F.size ≤ _; omega
  span := by have he := E.span; have hf := F.span; change horizon F.dag ≤ _; omega

/-- Relax a budget without changing the shared circuit. -/
def Expansion.relax (E : Expansion d w t) (hw : w ≤ w') (ht : t ≤ t') : Expansion d w' t' where
  toBuilder := E.toBuilder
  cost := E.cost.trans (Nat.add_le_add_left hw n)
  span := E.span.trans (max_le_max_left _ ht)

/-- Lift an available port along an extension without changing value or time. -/
def Port.keep (P : Port d f t) (E : Builder d) : Port E.dag f t where
  wire := E.keep P.wire
  eval := (E.keep_eval _).trans P.eval
  ready := (E.keep_time _).le.trans P.ready

/-- A port may be consumed at a later deadline. -/
def Port.later (P : Port d f t) (h : t ≤ u) : Port d f u :=
  ⟨P.wire, P.eval, P.ready.trans h⟩

/-- One output on an actual extended DAG with both size and depth bounds. -/
structure ValueBlock (d : CircuitDag K V n) (f : MvPolynomial V K) (work ticks : ℕ) where
  ext : Expansion d work ticks
  port : Port ext.dag f ticks

/-- Produce a primary atom on any input prefix with no gate. -/
def ValueBlock.atom (d : CircuitDag K V n) (v : V) :
    ValueBlock d (MvPolynomial.X v) 0 0 where
  ext := Expansion.ident d
  port := ⟨⟨.inl v, trivial⟩, rfl, Nat.le_refl 0⟩

/-- A previously computed port needs no new instruction. -/
def ValueBlock.existing (P : Port d f t) : ValueBlock d f 0 t where
  ext := (Expansion.ident d).relax le_rfl (Nat.zero_le _)
  port := P

/-- One binary instruction reads the two indicated real ports and returns its gate wire. -/
noncomputable def ValueBlock.gate (op : GateOp) (hop : op ≠ .sub)
    (P : Port d f t) (Q : Port d g u) : ValueBlock d (op.applyPoly f g) 1 (max t u + 1) := by
  let E := Builder.append d op hop P.wire Q.wire
  have hmax : max (arrival d P.wire.val) (arrival d Q.wire.val) + 1 ≤ max t u + 1 :=
    Nat.succ_le_succ (max_le_max P.ready Q.ready)
  let F : Expansion d 1 (max t u + 1) :=
    { toBuilder := E, cost := Nat.le_refl _, span := max_le_max_left _ hmax }
  refine ⟨F, ⟨⟨.inr (.inr (Fin.last n)), trivial⟩, ?_, (arrival_last _ _ _ _).le.trans hmax⟩⟩
  exact (evalWire_last _ _ _ _).trans (congrArg₂ op.applyPoly P.eval Q.eval)

/-- Relax the two bounds without changing any gate, operand or output. -/
def ValueBlock.relax (B : ValueBlock d f w t) (hw : w ≤ w') (ht : t ≤ t') :
    ValueBlock d f w' t' := ⟨B.ext.relax hw ht, B.port.later ht⟩

/-- Join two independent evaluator blocks and a final binary instruction.
Starting the second on the first block's real DAG does not serialize their clocks. -/
noncomputable def ValueBlock.join (P : ValueBlock d f w t) (Q : ValueBlock P.ext.dag g s u)
    (op : GateOp) (hop : op ≠ .sub) : ValueBlock d (op.applyPoly f g) (w+s+1) (max t u + 1) := by
  let Z := ValueBlock.gate op hop (P.port.keep Q.ext.toBuilder) Q.port
  let XYZ := (P.ext.follow Q.ext).follow Z.ext
  exact ⟨XYZ.relax le_rfl (by omega), Z.port⟩

end TruthMines.Core.Complexity.DivisionFree.Brent
