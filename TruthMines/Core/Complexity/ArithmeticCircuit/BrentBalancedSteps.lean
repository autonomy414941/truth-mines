module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BrentCoefficients
public import TruthMines.Core.Complexity.ArithmeticCircuit.BrentTimeBudget

/-!
# Base cases and balanced steps of the simultaneous recursion

The direct compilation is used as the base of the sharp construction at
most seven atom occurrences. It is proved for any prefix, so independent pieces
compose without serializing their execution. The identity-context branch is
explicit: the first sibling costs no combination gate.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent

variable {K : Type*} [CommRing K] {n : ℕ} {f a b : Poly K} {e : Expr}

/-- A single fresh continuation on any real gate array, computing one value. -/
def HasValue (K : Type*) [CommRing K] (f : Poly K) (w t : ℕ) : Prop :=
  ∀ k (d : CircuitDag K ℕ k), Nonempty (ValueBlock d f w t)

/-- The paired continuation on one common array, not two copies of a circuit. -/
def HasAffine (K : Type*) [CommRing K] (a b : Poly K) (w t : ℕ) : Prop :=
  ∀ k (d : CircuitDag K ℕ k), Nonempty (AffineBlock d a b w t)

/-- A context with only the hole has slope one and zero bias. -/
theorem AffineContext.single (C : AffineContext K n a b) (hn : n = 1) : a = 1 ∧ b = 0 := by
  cases C with
  | hole => exact ⟨rfl, rfl⟩
  | add inner side => have := inner.leaves_pos; have := side.leaves_pos; omega
  | mul inner side => have := inner.leaves_pos; have := side.leaves_pos; omega

/-- The source tree evaluated directly has precisely the usual linear-work upper
bound; this construction is needed for the small bases, not the final depth bound. -/
theorem Expression.direct (h : Expression K e n f) : HasValue K f (n - 1) (n - 1) := by
  induction h with
  | atom i => intro k d; exact ⟨ValueBlock.atom d i⟩
  | @add e g n m x y a b ha hb =>
    intro k d
    obtain ⟨L⟩ := ha _ d
    obtain ⟨R⟩ := hb _ L.ext.dag
    have := a.leaves_pos; have := b.leaves_pos
    exact ⟨(L.join R .add (by decide)).relax (by omega) (by omega)⟩
  | @mul e g n m x y a b ha hb =>
    intro k d
    obtain ⟨L⟩ := ha _ d
    obtain ⟨R⟩ := hb _ L.ext.dag
    have := a.leaves_pos; have := b.leaves_pos
    exact ⟨(L.join R .mul (by decide)).relax (by omega) (by omega)⟩

/-- Along a marked path, grow both coefficients on one DAG. The first
sibling only selects the live coefficient; subsequent multiplications of two
coefficients share the sibling and can run in one tick. -/
theorem AffineContext.direct (h : AffineContext K n a b) :
    HasAffine K a b (2 * (n - 2)) (n - 1) := by
  induction h with
  | hole => intro k d; exact ⟨AffineBlock.identity d⟩
  | @add c a b e m g inner side hi =>
    intro k d
    have hci := inner.leaves_pos; have hsi := side.leaves_pos
    by_cases hc : c = 1
    · obtain ⟨ha, hb⟩ := inner.single hc
      obtain ⟨R⟩ := side.direct _ d
      let L := (identityPairAdd R.port).prefixed R.ext
      simpa only [ha, hb, zero_add] using (⟨L.relax (w' := 2 * (c + m - 2))
        (t' := c + m - 1) (by omega) (by omega)⟩ : Nonempty _)
    · obtain ⟨I⟩ := hi _ d
      obtain ⟨R⟩ := side.direct _ I.ext.dag
      let both := I.ext.follow R.ext
      let C := innerAdd (I.slope.keep R.ext.toBuilder) (I.bias.keep R.ext.toBuilder) R.port
      exact ⟨(C.prefixed both).relax (by omega) (by omega)⟩
  | @mul c a b e m g inner side hi =>
    intro k d
    have hci := inner.leaves_pos; have hsi := side.leaves_pos
    by_cases hc : c = 1
    · obtain ⟨ha, hb⟩ := inner.single hc
      obtain ⟨R⟩ := side.direct _ d
      let L := (identityPairMul R.port).prefixed R.ext
      simpa only [ha, hb, one_mul, zero_mul] using (⟨L.relax (w' := 2 * (c + m - 2))
        (t' := c + m - 1) (by omega) (by omega)⟩ : Nonempty _)
    · obtain ⟨I⟩ := hi _ d
      obtain ⟨R⟩ := side.direct _ I.ext.dag
      let both := I.ext.follow R.ext
      let C := innerMul (I.slope.keep R.ext.toBuilder) (I.bias.keep R.ext.toBuilder) R.port
      exact ⟨(C.prefixed both).relax (by omega) (by omega)⟩

end TruthMines.Core.Complexity.DivisionFree.Brent

/-! ## The two balanced recursive steps -/

namespace TruthMines.Core.Complexity.DivisionFree.Brent

variable {K : Type*} [CommRing K] {n : ℕ} {f a b : Poly K}

/-- All recursive pieces used by the value step are strictly smaller. -/
theorem ValueCut.decreases (S : ValueCut K n f (valueThreshold n)) (hn : 8 ≤ n) :
    S.leftSize < n ∧ S.rightSize < n ∧ S.outside < n := by
  have hv := valueThreshold_valid hn
  have hcut := S.reaches; have h := S.leafCount
  have hl := S.smallLeft; have hr := S.smallRight
  omega

/-- All recursive pieces used by the marked-path step are strictly smaller. -/
theorem AffineCut.decreases (S : AffineCut K n a b (pathThreshold n)) (hn : 8 ≤ n) :
    S.sideSize < n ∧ S.innerSize < n ∧ S.outside < n := by
  have hv := pathThreshold_valid hn
  have hcut := S.reaches; have h := S.leafCount; have hi := S.smallInner
  have hou := S.outer.leaves_pos; have hin := S.inner.leaves_pos
  omega

/-- Given the two value realizations and the outer affine realization, compute
the represented full expression with all the required work and arrival bounds. -/
theorem ValueCut.realize (S : ValueCut K n f (valueThreshold n)) (hn : 8 ≤ n)
    (left : HasValue K S.leftValue (2 * (S.leftSize - 1)) (budget S.leftSize - 3))
    (right : HasValue K S.rightValue (2 * (S.rightSize - 1)) (budget S.rightSize - 3))
    (outer : HasAffine K S.slope S.bias (2 * (S.outside - 2)) (budget S.outside)) :
    HasValue K f (2 * (n - 1)) (budget n - 3) := by
  intro k d
  obtain ⟨hTo, tl, tr⟩ := S.deadlines hn
  have hl := S.leftTree.leaves_pos; have hr := S.rightTree.leaves_pos
  have ho := S.outer.leaves_pos; have htotal := S.leafCount; have hbig := budget_large hn
  obtain ⟨ll⟩ := left _ d
  let L := ll.relax (w' := 2 * (S.leftSize - 1)) (t' := budget n - 6) le_rfl (by omega)
  obtain ⟨rr⟩ := right _ L.ext.dag
  let R := rr.relax (w' := 2 * (S.rightSize - 1)) (t' := budget n - 6) le_rfl (by omega)
  let X := L.join R S.gate S.allowed
  by_cases hout : S.outside = 1
  · obtain ⟨ha, hb⟩ := S.outer.single hout
    have hf : f = S.gate.applyPoly S.leftValue S.rightValue := by
      simpa only [ha, hb, one_mul, add_zero] using S.value
    rw [hf]
    exact ⟨X.relax (by omega) (by omega)⟩
  · obtain ⟨oo⟩ := outer _ X.ext.dag
    let O := oo.relax (w' := 2 * (S.outside - 2)) (t' := budget n - 5) le_rfl (by omega)
    let inputs := X.ext.follow O.ext
    let Y := applyAffine O.slope O.bias (X.port.keep O.ext.toBuilder)
    rw [S.value]
    exact ⟨(Y.prefixed inputs).relax (by omega) (by omega)⟩

/-- The two affine coefficients are produced on a single extension. The shared
sibling is never compiled twice. A one-atom outer or inner context uses the
specialized two-gate program; if both are identity, no further gate is charged. -/
theorem AffineCut.realize (S : AffineCut K n a b (pathThreshold n)) (hn : 8 ≤ n)
    (side : HasValue K S.sideValue (2 * (S.sideSize - 1)) (budget S.sideSize - 3))
    (outer : HasAffine K S.outerSlope S.outerBias (2 * (S.outside - 2)) (budget S.outside))
    (inner : HasAffine K S.innerSlope S.innerBias (2 * (S.innerSize - 2)) (budget S.innerSize)) :
    HasAffine K a b (2 * (n - 2)) (budget n) := by
  intro k d
  obtain ⟨hTo, ti, tr⟩ := S.deadlines hn
  have hi := S.inner.leaves_pos; have ho := S.outer.leaves_pos
  have hr := S.sibling.leaves_pos; have ht := S.leafCount; have hbig := budget_large hn
  have sa := S.slope; have sb := S.bias
  obtain ⟨rr⟩ := side _ d
  let T := budget n - 4
  let R := rr.relax (w' := 2 * (S.sideSize - 1)) (t' := T+1) le_rfl (by dsimp [T]; omega)
  by_cases hO : S.outside = 1
  · obtain ⟨ha, hb⟩ := S.outer.single hO
    by_cases hI : S.innerSize = 1
    · obtain ⟨hc, hd⟩ := S.inner.single hI
      cases hg : S.gate with
      | sub => exact False.elim (S.allowed hg)
      | add =>
        simp only [hg, ha, hb, hc, hd, combineSlope, GateOp.applyPoly,
          one_mul, zero_add, add_zero] at sa sb
        apply (congrArg₂ (fun x y : Poly K =>
          Nonempty (AffineBlock d x y (2 * (n - 2)) (budget n))) sa sb).mpr
        exact ⟨((identityPairAdd R.port).prefixed R.ext).relax (by omega) (by dsimp [T]; omega)⟩
      | mul =>
        simp only [hg, ha, hb, hc, hd, combineSlope, GateOp.applyPoly,
          one_mul, zero_mul, add_zero] at sa sb
        apply (congrArg₂ (fun x y : Poly K =>
          Nonempty (AffineBlock d x y (2 * (n - 2)) (budget n))) sa sb).mpr
        exact ⟨((identityPairMul R.port).prefixed R.ext).relax (by omega) (by dsimp [T]; omega)⟩
    · obtain ⟨ii⟩ := inner _ R.ext.dag
      let I := ii.relax (w' := 2 * (S.innerSize-2)) (t' := T) le_rfl (by dsimp [T]; omega)
      let ri := R.ext.follow I.ext
      let X := R.port.keep I.ext.toBuilder
      cases hg : S.gate with
      | sub => exact False.elim (S.allowed hg)
      | add =>
        simp only [hg, ha, hb, combineSlope, GateOp.applyPoly, one_mul, add_zero] at sa sb
        apply (congrArg₂ (fun x y : Poly K =>
          Nonempty (AffineBlock d x y (2 * (n - 2)) (budget n))) sa sb).mpr
        exact ⟨((innerAdd I.slope I.bias X).prefixed ri).relax (by omega) (by dsimp [T]; omega)⟩
      | mul =>
        simp only [hg, ha, hb, combineSlope, GateOp.applyPoly, one_mul, add_zero] at sa sb
        apply (congrArg₂ (fun x y : Poly K =>
          Nonempty (AffineBlock d x y (2 * (n - 2)) (budget n))) sa sb).mpr
        exact ⟨((innerMul I.slope I.bias X).prefixed ri).relax (by omega) (by dsimp [T]; omega)⟩
  · obtain ⟨oo⟩ := outer _ R.ext.dag
    let O := oo.relax (w' := 2 * (S.outside-2)) (t' := T) le_rfl (by dsimp [T]; omega)
    let ro := R.ext.follow O.ext
    by_cases hI : S.innerSize = 1
    · obtain ⟨hc, hd⟩ := S.inner.single hI
      let X := R.port.keep O.ext.toBuilder
      cases hg : S.gate with
      | sub => exact False.elim (S.allowed hg)
      | add =>
        simp only [hg, hc, hd, combineSlope, GateOp.applyPoly, mul_one, zero_add] at sa sb
        apply (congrArg₂ (fun x y : Poly K =>
          Nonempty (AffineBlock d x y (2 * (n - 2)) (budget n))) sa sb).mpr
        exact ⟨((outerAdd O.slope O.bias X).prefixed ro).relax (by omega) (by dsimp [T]; omega)⟩
      | mul =>
        simp only [hg, hc, hd, combineSlope, GateOp.applyPoly, one_mul, zero_mul, mul_zero, zero_add] at sa sb
        apply (congrArg₂ (fun x y : Poly K =>
          Nonempty (AffineBlock d x y (2 * (n - 2)) (budget n))) sa sb).mpr
        exact ⟨((outerMul O.slope O.bias X).prefixed ro).relax (by omega) (by dsimp [T]; omega)⟩
    · obtain ⟨ii⟩ := inner _ ro.dag
      let I := ii.relax (w' := 2 * (S.innerSize-2)) (t' := T) le_rfl (by dsimp [T]; omega)
      let roi := ro.follow I.ext
      let A := O.slope.keep I.ext.toBuilder
      let B := O.bias.keep I.ext.toBuilder
      let X := R.port.keep (O.ext.follow I.ext).toBuilder
      cases hg : S.gate with
      | sub => exact False.elim (S.allowed hg)
      | add =>
        simp only [hg, combineSlope, GateOp.applyPoly] at sa sb
        apply (congrArg₂ (fun x y : Poly K =>
          Nonempty (AffineBlock d x y (2 * (n - 2)) (budget n))) sa sb).mpr
        exact ⟨((composeAdd A B I.slope I.bias X).prefixed roi).relax (by omega) (by dsimp [T]; omega)⟩
      | mul =>
        simp only [hg, combineSlope, GateOp.applyPoly] at sa sb
        apply (congrArg₂ (fun x y : Poly K =>
          Nonempty (AffineBlock d x y (2 * (n - 2)) (budget n))) sa sb).mpr
        exact ⟨((composeMul A B I.slope I.bias X).prefixed roi).relax (by omega) (by dsimp [T]; omega)⟩

end TruthMines.Core.Complexity.DivisionFree.Brent
