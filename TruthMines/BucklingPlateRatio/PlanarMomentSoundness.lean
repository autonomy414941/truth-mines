import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import TruthMines.BucklingPlateRatio.PlanarMomentSystem

/-!
# Real-valued soundness of the pure-integer planar SDP-Farkas certificate verifier

This module proves that whenever `checkAllCellsInt kind lam1 tNum tDen scaleBits certs = true`
holds (verified in the Lean kernel by `decide +kernel`), no normalized real moment source
`PlanarNormalFormMoments kind lam1 lam2` can have `lam2 ≥ (tNum / tDen) * lam1`.

Combined with `PlanarBucklingCertificates.lean` and `PlanarClampedPlateCertificates.lean`, this
establishes the exact real soundness of the SDP-Farkas certificate cover for Theorem 1.1 of
`papers/buckling-plate-eigenvalue-ratio-bounds/main.tex` (`Λ₂/Λ₁ < 991/500` and
`Γ₂/Γ₁ < 2501/500`), which `PlanarRatioBounds.lean` connects to the concrete planar Sobolev space
`H2Zero Ω` and norm-equivalence foundations in `PlanarSobolev.lean`.
-/

set_option autoImplicit false

namespace TruthMines.BucklingPlateRatio

/-! ### Elimination of strictness combinators -/

@[simp]
theorem forceInt_eq {α : Type} (v : Int) (k : Int → α) : forceInt v k = k v := by
  cases v <;> rfl

@[simp]
theorem forceCons_eq {α : Type} (x : α) (xs : List α) : forceCons x xs = x :: xs := by
  cases xs <;> rfl

@[simp]
theorem forceIntCons_eq (v : Int) (xs : List Int) : forceIntCons v xs = v :: xs := by
  simp [forceIntCons]

theorem isZeroInt_iff (v : Int) : isZeroInt v = true ↔ v = 0 := by
  cases v with
  | ofNat n =>
    cases n with
    | zero => decide
    | succ n => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | negSucc n => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

theorem isZeroInt_eq_false_iff (v : Int) : isZeroInt v = false ↔ v ≠ 0 := by
  cases h : isZeroInt v <;> simp [← isZeroInt_iff, h]

/-! ### Real evaluation of moment keys, linear forms, and `MomentAccum` -/

/-- Evaluate a `MomentKey` at a real moment table `mom a b β δ`. -/
def evalKey (mom : Nat → Nat → DerivOrder → DerivOrder → ℝ) : MomentKey → ℝ
  | .one => 1
  | .mom a b β δ => mom a b β δ

theorem evalKey_mkMomentKey {mom : Nat → Nat → DerivOrder → DerivOrder → ℝ}
    (hsym : ∀ a b β δ, mom a b β δ = mom a b δ β) (a b : Nat) (β δ : DerivOrder) :
    evalKey mom (mkMomentKey a b β δ) = mom a b β δ := by
  unfold mkMomentKey
  split_ifs
  · rfl
  · exact hsym a b δ β

/-- Evaluate a `MomentForm` at a key valuation `v : MomentKey → ℝ`. -/
def evalForm (v : MomentKey → ℝ) : MomentForm → ℝ
  | [] => 0
  | (k, c) :: rest => (c : ℝ) * v k + evalForm v rest

theorem evalForm_formInsert (v : MomentKey → ℝ) (k : MomentKey) (c : Int) (F : MomentForm) :
    evalForm v (formInsert k c F) = evalForm v F + (c : ℝ) * v k := by
  induction F with
  | nil =>
    unfold formInsert
    by_cases hc : c = 0
    · subst hc; simp [evalForm]
    · have hcb : (c == 0) = false := beq_false_of_ne hc
      simp [hcb, evalForm]
  | cons hd rest ih =>
    rcases hd with ⟨k', c'⟩
    unfold formInsert
    by_cases hkeq : k = k'
    · subst hkeq
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hseq : c' + c = 0
      · have hsb : (c' + c == 0) = true := beq_iff_eq.mpr hseq
        have hcast : (c' : ℝ) + (c : ℝ) = 0 := by exact_mod_cast hseq
        simp only [hsb, ↓reduceIte, evalForm]
        linear_combination -(v k) * hcast
      · have hsb : (c' + c == 0) = false := beq_false_of_ne hseq
        simp only [hsb, Bool.false_eq_true, ↓reduceIte, evalForm, Int.cast_add]
        ring
    · have hkb : (k == k') = false := beq_false_of_ne hkeq
      simp only [hkb, Bool.false_eq_true, ↓reduceIte, evalForm, ih]
      ring

theorem evalForm_formAdd (v : MomentKey → ℝ) (F G : MomentForm) (w : Int) :
    evalForm v (formAdd F G w) = evalForm v F + (w : ℝ) * evalForm v G := by
  induction G generalizing F with
  | nil => simp [formAdd, evalForm]
  | cons hd rest ih =>
    rcases hd with ⟨k, c⟩
    simp only [formAdd, ih, evalForm_formInsert, evalForm, Int.cast_mul]
    ring

theorem evalForm_formScale (v : MomentKey → ℝ) (w : Int) (F : MomentForm) :
    evalForm v (formScale w F) = (w : ℝ) * evalForm v F := by
  simp [formScale, evalForm_formAdd, evalForm]

/-- Real evaluation of a 1D `DegVec Int`. -/
def evalDegInt (f : Nat → ℝ) (g : DegVec Int) : ℝ :=
  (g.eZero : ℝ) * f 0 + (g.eOne : ℝ) * f 1 + (g.eTwo : ℝ) * f 2 +
    (g.eThree : ℝ) * f 3 + (g.eFour : ℝ) * f 4

/-- Real evaluation of a 2D `DegVec (DegVec Int)`. -/
def evalDegGrid (f : Nat → Nat → ℝ) (g : DegVec (DegVec Int)) : ℝ :=
  evalDegInt (f 0) g.eZero + evalDegInt (f 1) g.eOne + evalDegInt (f 2) g.eTwo +
    evalDegInt (f 3) g.eThree + evalDegInt (f 4) g.eFour

/-- Real evaluation of an optional 2D degree grid. -/
def evalOrderOpt (f : Nat → Nat → ℝ) : Option (DegVec (DegVec Int)) → ℝ
  | none => 0
  | some g => evalDegGrid f g

/-- Real evaluation of an `OrderVec` row of optional 2D degree grids. -/
def evalOrderRow (f : DerivOrder → Nat → Nat → ℝ)
    (row : OrderVec (Option (DegVec (DegVec Int)))) : ℝ :=
  evalOrderOpt (f .u) row.u + evalOrderOpt (f .ux) row.ux + evalOrderOpt (f .uy) row.uy +
    evalOrderOpt (f .uxx) row.uxx + evalOrderOpt (f .uxy) row.uxy + evalOrderOpt (f .uyy) row.uyy

/-- Real evaluation of the full `(β, δ, a, b)` moment table. -/
def evalMomentTable (v : MomentKey → ℝ)
    (tbl : OrderVec (OrderVec (Option (DegVec (DegVec Int))))) : ℝ :=
  evalOrderRow (fun δ a b => v (.mom a b .u δ)) tbl.u +
    evalOrderRow (fun δ a b => v (.mom a b .ux δ)) tbl.ux +
    evalOrderRow (fun δ a b => v (.mom a b .uy δ)) tbl.uy +
    evalOrderRow (fun δ a b => v (.mom a b .uxx δ)) tbl.uxx +
    evalOrderRow (fun δ a b => v (.mom a b .uxy δ)) tbl.uxy +
    evalOrderRow (fun δ a b => v (.mom a b .uyy δ)) tbl.uyy

/-- Real evaluation of a `MomentAccum`. -/
def evalAccum (v : MomentKey → ℝ) (acc : MomentAccum) : ℝ :=
  (acc.constVal : ℝ) * v .one + evalMomentTable v acc.table

theorem evalDegInt_zero (f : Nat → ℝ) : evalDegInt f (DegVec.pureVal (0 : Int)) = 0 := by
  dsimp [evalDegInt, DegVec.pureVal]
  ring

theorem evalDegGrid_zero (f : Nat → Nat → ℝ) :
    evalDegGrid f (DegVec.pureVal (DegVec.pureVal (0 : Int))) = 0 := by
  dsimp [evalDegGrid, DegVec.pureVal, evalDegInt]
  ring

theorem evalAccum_empty (v : MomentKey → ℝ) : evalAccum v MomentAccum.empty = 0 := by
  simp [evalAccum, MomentAccum.empty, evalMomentTable, evalOrderRow, OrderVec.pureVal, evalOrderOpt]

theorem evalDegInt_add (f : Nat → ℝ) (g : DegVec Int) (b : Nat) (hb : b < 5) (delta : Int) :
    evalDegInt f (addDegInt g b delta) = evalDegInt f g + (delta : ℝ) * f b := by
  rcases g with ⟨v0, v1, v2, v3, v4⟩
  rcases b with _ | _ | _ | _ | _ | b
  · simp [addDegInt, evalDegInt, Int.cast_add]; ring
  · simp [addDegInt, evalDegInt, Int.cast_add]; ring
  · simp [addDegInt, evalDegInt, Int.cast_add]; ring
  · simp [addDegInt, evalDegInt, Int.cast_add]; ring
  · simp [addDegInt, evalDegInt, Int.cast_add]; ring
  · omega

theorem evalDegGrid_add (f : Nat → Nat → ℝ) (g : DegVec (DegVec Int))
    (a b : Nat) (ha : a < 5) (hb : b < 5) (delta : Int) :
    evalDegGrid f (addDegGrid g a b delta) = evalDegGrid f g + (delta : ℝ) * f a b := by
  rcases g with ⟨r0, r1, r2, r3, r4⟩
  rcases a with _ | _ | _ | _ | _ | a
  · simp only [addDegGrid, evalDegGrid, evalDegInt_add _ _ b hb]; ring
  · simp only [addDegGrid, evalDegGrid, evalDegInt_add _ _ b hb]; ring
  · simp only [addDegGrid, evalDegGrid, evalDegInt_add _ _ b hb]; ring
  · simp only [addDegGrid, evalDegGrid, evalDegInt_add _ _ b hb]; ring
  · simp only [addDegGrid, evalDegGrid, evalDegInt_add _ _ b hb]; ring
  · omega

theorem evalOrderRow_addOrderOpt (f : DerivOrder → Nat → Nat → ℝ)
    (row : OrderVec (Option (DegVec (DegVec Int)))) (δ : DerivOrder)
    (a b : Nat) (ha : a < 5) (hb : b < 5) (delta : Int) :
    evalOrderRow f (addOrderOpt row δ a b delta) =
      evalOrderRow f row + (delta : ℝ) * f δ a b := by
  rcases row with ⟨o0, o1, o2, o3, o4, o5⟩
  have hopt_eq : ∀ (opt : Option (DegVec (DegVec Int))) (gF : Nat → Nat → ℝ),
      evalDegGrid gF (addDegGrid (match opt with
        | some g => g | none => DegVec.pureVal (DegVec.pureVal 0)) a b delta) =
        evalOrderOpt gF opt + (delta : ℝ) * gF a b := by
    intro opt gF
    cases opt with
    | none =>
      simp only [evalOrderOpt, evalDegGrid_add _ _ a b ha hb, evalDegGrid_zero, zero_add]
    | some g =>
      simp only [evalOrderOpt, evalDegGrid_add _ _ a b ha hb]
  have hstep : ∀ (opt : Option (DegVec (DegVec Int))) (gF : Nat → Nat → ℝ),
      evalOrderOpt gF (match addDegGrid (match opt with
          | some g => g | none => DegVec.pureVal (DegVec.pureVal 0)) a b delta with
        | ⟨g0, g1, g2, g3, g4⟩ => some ⟨g0, g1, g2, g3, g4⟩) =
      evalOrderOpt gF opt + (delta : ℝ) * gF a b := by
    intro opt gF
    exact hopt_eq opt gF
  cases δ
  · dsimp only [evalOrderRow, addOrderOpt]; linear_combination hstep o0 (f .u)
  · dsimp only [evalOrderRow, addOrderOpt]; linear_combination hstep o1 (f .ux)
  · dsimp only [evalOrderRow, addOrderOpt]; linear_combination hstep o2 (f .uy)
  · dsimp only [evalOrderRow, addOrderOpt]; linear_combination hstep o3 (f .uxx)
  · dsimp only [evalOrderRow, addOrderOpt]; linear_combination hstep o4 (f .uxy)
  · dsimp only [evalOrderRow, addOrderOpt]; linear_combination hstep o5 (f .uyy)

theorem evalAccum_add (v : MomentKey → ℝ) (acc : MomentAccum) (k : MomentKey)
    (hk : validKey k = true) (delta : Int) :
    evalAccum v (acc.add k delta) = evalAccum v acc + (delta : ℝ) * v k := by
  unfold MomentAccum.add
  by_cases hz : isZeroInt delta = true
  · simp only [hz, ↓reduceIte]
    have hd0 : delta = 0 := (isZeroInt_iff delta).mp hz
    simp [hd0]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    cases k with
    | one =>
      simp [evalAccum, Int.cast_add]
      ring
    | mom a b β δ =>
      simp only [validKey, Bool.and_eq_true, decide_eq_true_eq] at hk
      rcases acc with ⟨cv, ⟨t0, t1, t2, t3, t4, t5⟩⟩
      have hrow_eta : ∀ (f : DerivOrder → Nat → Nat → ℝ) (r : OrderVec (Option (DegVec (DegVec Int)))),
          evalOrderRow f (match r with | ⟨r0, r1, r2, r3, r4, r5⟩ => ⟨r0, r1, r2, r3, r4, r5⟩) =
            evalOrderRow f r := by
        intro f ⟨r0, r1, r2, r3, r4, r5⟩; rfl
      cases β <;>
        (dsimp only [evalAccum, evalMomentTable];
         rw [hrow_eta, evalOrderRow_addOrderOpt _ _ δ a b hk.1 hk.2 delta];
         ring)

private theorem evalDegInt_eq_zero_of_allBool (f : Nat → ℝ) (g : DegVec Int)
    (hg : g.allBool isZeroInt = true) : evalDegInt f g = 0 := by
  rcases g with ⟨z0, z1, z2, z3, z4⟩
  rw [show (DegVec.mk z0 z1 z2 z3 z4).allBool isZeroInt =
    (isZeroInt z0 && isZeroInt z1 && isZeroInt z2 && isZeroInt z3 && isZeroInt z4) from rfl] at hg
  simp only [Bool.and_eq_true, isZeroInt_iff] at hg
  rcases hg with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  simp [evalDegInt, h0, h1, h2, h3, h4]

private theorem evalDegGrid_eq_zero_of_allBool (f : Nat → Nat → ℝ) (g : DegVec (DegVec Int))
    (hg : g.allBool (fun r : DegVec Int => r.allBool isZeroInt) = true) : evalDegGrid f g = 0 := by
  rcases g with ⟨r0, r1, r2, r3, r4⟩
  rw [show (DegVec.mk r0 r1 r2 r3 r4).allBool (fun r : DegVec Int => r.allBool isZeroInt) =
    (r0.allBool isZeroInt && r1.allBool isZeroInt && r2.allBool isZeroInt &&
     r3.allBool isZeroInt && r4.allBool isZeroInt) from rfl] at hg
  simp only [Bool.and_eq_true] at hg
  rcases hg with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  simp [evalDegGrid, evalDegInt_eq_zero_of_allBool _ _ h0, evalDegInt_eq_zero_of_allBool _ _ h1,
    evalDegInt_eq_zero_of_allBool _ _ h2, evalDegInt_eq_zero_of_allBool _ _ h3,
    evalDegInt_eq_zero_of_allBool _ _ h4]

private def optGridZero (opt : Option (DegVec (DegVec Int))) : Bool :=
  match opt with
  | none => true
  | some g => g.allBool (fun r : DegVec Int => r.allBool isZeroInt)

private theorem evalOrderOpt_eq_zero (f : Nat → Nat → ℝ) (opt : Option (DegVec (DegVec Int)))
    (h : optGridZero opt = true) : evalOrderOpt f opt = 0 := by
  cases opt with
  | none => rfl
  | some g => exact evalDegGrid_eq_zero_of_allBool f g h

private theorem evalOrderRow_eq_zero (f : DerivOrder → Nat → Nat → ℝ)
    (row : OrderVec (Option (DegVec (DegVec Int))))
    (hr : row.allBool optGridZero = true) : evalOrderRow f row = 0 := by
  rcases row with ⟨o0, o1, o2, o3, o4, o5⟩
  rw [show (OrderVec.mk o0 o1 o2 o3 o4 o5).allBool optGridZero =
    (optGridZero o0 && optGridZero o1 && optGridZero o2 &&
     optGridZero o3 && optGridZero o4 && optGridZero o5) from rfl] at hr
  simp only [Bool.and_eq_true] at hr
  rcases hr with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  simp [evalOrderRow, evalOrderOpt_eq_zero _ _ h0, evalOrderOpt_eq_zero _ _ h1,
    evalOrderOpt_eq_zero _ _ h2, evalOrderOpt_eq_zero _ _ h3, evalOrderOpt_eq_zero _ _ h4,
    evalOrderOpt_eq_zero _ _ h5]

theorem evalAccum_of_allMomentsZero (v : MomentKey → ℝ) (hv1 : v .one = 1)
    (acc : MomentAccum) (hz : acc.allMomentsZero = true) :
    evalAccum v acc = (acc.constVal : ℝ) := by
  rcases acc with ⟨cv, ⟨t0, t1, t2, t3, t4, t5⟩⟩
  rw [show (MomentAccum.mk cv (OrderVec.mk t0 t1 t2 t3 t4 t5)).allMomentsZero =
    (t0.allBool optGridZero && t1.allBool optGridZero && t2.allBool optGridZero &&
     t3.allBool optGridZero && t4.allBool optGridZero && t5.allBool optGridZero) from rfl] at hz
  simp only [Bool.and_eq_true] at hz
  rcases hz with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  simp [evalAccum, hv1, evalMomentTable, evalOrderRow_eq_zero _ _ h0, evalOrderRow_eq_zero _ _ h1,
    evalOrderRow_eq_zero _ _ h2, evalOrderRow_eq_zero _ _ h3, evalOrderRow_eq_zero _ _ h4,
    evalOrderRow_eq_zero _ _ h5]

/-! ### Batch accumulation, outer-product matrices, and diagonal-dominance draining -/

/-- Dot product `∑_i (m_i : ℝ) * e_i`. -/
def dotRealInt : List ℝ → List Int → ℝ
  | e :: es, m :: ms => (m : ℝ) * e + dotRealInt es ms
  | _, _ => 0

/-- Matrix inner product `∑_{i,j} (M_{i,j} : ℝ) * E_{i,j}`. -/
def evalWeightMatrix : List (List ℝ) → List (List Int) → ℝ
  | erow :: erows, mrow :: mrows => dotRealInt erow mrow + evalWeightMatrix erows mrows
  | _, _ => 0

/-- Quadratic form `∑_{i,j} (c_i : ℝ) * (c_j : ℝ) * E_{i,j}` for an integer vector `col`. -/
def quadEvalInt (E : List (List ℝ)) (col : List Int) : ℝ :=
  dotRealInt (E.map (fun erow => dotRealInt erow col)) col

theorem addForm_nil (acc : MomentAccum) (w : Int) : acc.addForm w [] = acc := by
  cases w with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

theorem addForm_cons_ne_zero (acc : MomentAccum) {w : Int} (hw : w ≠ 0)
    (k : MomentKey) (c : Int) (rest : MomentForm) :
    acc.addForm w ((k, c) :: rest) = (acc.add k (w * c)).addForm w rest := by
  cases w with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hw
    | succ n =>
      conv_lhs => unfold MomentAccum.addForm
      simp only [forceInt_eq]
  | negSucc n =>
    conv_lhs => unfold MomentAccum.addForm
    simp only [forceInt_eq]

theorem evalAccum_addForm (v : MomentKey → ℝ) (acc : MomentAccum) (w : Int) (F : MomentForm)
    (hF : allFormKeysValid F = true) :
    evalAccum v (acc.addForm w F) = evalAccum v acc + (w : ℝ) * evalForm v F := by
  by_cases hw : w = 0
  · subst hw
    cases F <;> simp [MomentAccum.addForm]
  · induction F generalizing acc with
    | nil => rw [addForm_nil]; simp [evalForm]
    | cons hd rest ih =>
      rcases hd with ⟨k, c⟩
      simp only [allFormKeysValid, List.all_cons, Bool.and_eq_true] at hF
      rw [addForm_cons_ne_zero acc hw k c rest, ih _ hF.2,
        evalAccum_add v acc k hF.1 (w * c), evalForm, Int.cast_mul]
      ring

theorem evalAccum_addWeightedForms (v : MomentKey → ℝ) (acc : MomentAccum)
    (ws : List Int) (forms : List MomentForm) (hforms : forms.all allFormKeysValid = true) :
    evalAccum v (acc.addWeightedForms ws forms) =
      evalAccum v acc + dotRealInt (forms.map (evalForm v)) ws := by
  induction ws generalizing acc forms with
  | nil => cases forms <;> simp [MomentAccum.addWeightedForms, dotRealInt]
  | cons w ws ih =>
    cases forms with
    | nil => simp [MomentAccum.addWeightedForms, dotRealInt]
    | cons f fs =>
      simp only [List.all_cons, Bool.and_eq_true] at hforms
      dsimp only [MomentAccum.addWeightedForms]
      rw [ih _ _ hforms.2, evalAccum_addForm v acc w f hforms.1, List.map_cons, dotRealInt]
      ring

theorem evalAccum_addWeightedMatrix (v : MomentKey → ℝ) (acc : MomentAccum)
    (W : List (List Int)) (B : List (List MomentForm))
    (hB : B.all (fun r => r.all allFormKeysValid) = true) :
    evalAccum v (acc.addWeightedMatrix W B) =
      evalAccum v acc + evalWeightMatrix (B.map (fun r => r.map (evalForm v))) W := by
  induction W generalizing acc B with
  | nil => cases B <;> simp [MomentAccum.addWeightedMatrix, evalWeightMatrix]
  | cons wrow wrows ih =>
    cases B with
    | nil => simp [MomentAccum.addWeightedMatrix, evalWeightMatrix]
    | cons brow brows =>
      simp only [List.all_cons, Bool.and_eq_true] at hB
      dsimp only [MomentAccum.addWeightedMatrix]
      rw [ih _ _ hB.2, evalAccum_addWeightedForms v acc wrow brow hB.1, List.map_cons,
        evalWeightMatrix]
      ring

theorem evalAccum_addWeightedKeysRow (v : MomentKey → ℝ) (acc : MomentAccum)
    (ws : List Int) (ks : List MomentKey) (hks : ks.all validKey = true) :
    evalAccum v (acc.addWeightedKeysRow ws ks) =
      evalAccum v acc + dotRealInt (ks.map v) ws := by
  induction ws generalizing acc ks with
  | nil => cases ks <;> simp [MomentAccum.addWeightedKeysRow, dotRealInt]
  | cons w ws ih =>
    cases ks with
    | nil => simp [MomentAccum.addWeightedKeysRow, dotRealInt]
    | cons k ks =>
      simp only [List.all_cons, Bool.and_eq_true] at hks
      dsimp only [MomentAccum.addWeightedKeysRow]
      rw [ih _ _ hks.2, evalAccum_add v acc k hks.1 w, List.map_cons, dotRealInt]
      ring

theorem evalAccum_addWeightedKeysMatrix (v : MomentKey → ℝ) (acc : MomentAccum)
    (W : List (List Int)) (K : List (List MomentKey))
    (hK : K.all (fun r => r.all validKey) = true) :
    evalAccum v (acc.addWeightedKeysMatrix W K) =
      evalAccum v acc + evalWeightMatrix (K.map (fun r => r.map v)) W := by
  induction W generalizing acc K with
  | nil => cases K <;> simp [MomentAccum.addWeightedKeysMatrix, evalWeightMatrix]
  | cons wrow wrows ih =>
    cases K with
    | nil => simp [MomentAccum.addWeightedKeysMatrix, evalWeightMatrix]
    | cons krow krows =>
      simp only [List.all_cons, Bool.and_eq_true] at hK
      dsimp only [MomentAccum.addWeightedKeysMatrix]
      rw [ih _ _ hK.2, evalAccum_addWeightedKeysRow v acc wrow krow hK.1, List.map_cons,
        evalWeightMatrix]
      ring

/-! ### Soundness of `sumOuterCols`, `scaleAndShiftDiagAux`, and `drainTriples` -/

/-- Rectangular matrix shape predicate `rows.length = r ∧ ∀ row ∈ rows, row.length = c`. -/
def isMatrixShape {α : Type} (r c : Nat) (M : List (List α)) : Prop :=
  M.length = r ∧ ∀ row ∈ M, row.length = c

theorem listGetOpt_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat), listGetOpt (xs.map f) i = (listGetOpt xs i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGetOpt_map f xs i

theorem listGetOpt_some_of_lt {α : Type} :
    ∀ (xs : List α) (i : Nat), i < xs.length → ∃ x, listGetOpt xs i = some x
  | [], _, h => by simp at h
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, i + 1, h => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    exact listGetOpt_some_of_lt xs i h

theorem length_addAt : ∀ (xs : List Int) (i : Nat) (d : Int), (addAt xs i d).length = xs.length
  | [], _, _ => rfl
  | _ :: xs, 0, d => by simp [addAt]
  | x :: xs, i + 1, d => by simp [addAt, length_addAt xs i d]

theorem dotRealInt_addAt :
    ∀ (es : List ℝ) (ms : List Int) (i : Nat) (e : ℝ) (d : Int),
      es.length = ms.length → listGetOpt es i = some e →
      dotRealInt es (addAt ms i d) = dotRealInt es ms + (d : ℝ) * e
  | [], _, _, _, _, _, hget => by simp [listGetOpt] at hget
  | e0 :: es, [], _, _, _, hlen, _ => by simp at hlen
  | e0 :: es, m0 :: ms, 0, e, d, _, hget => by
    simp only [listGetOpt, Option.some.injEq] at hget
    subst hget
    simp [addAt, dotRealInt, Int.cast_add]
    ring
  | e0 :: es, m0 :: ms, i + 1, e, d, hlen, hget => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [listGetOpt] at hget
    simp only [addAt, forceCons_eq, dotRealInt, dotRealInt_addAt es ms i e d hlen hget]
    ring

theorem dotRealInt_nonneg :
    ∀ (es : List ℝ) (ms : List Int),
      (∀ e ∈ es, 0 ≤ e) → ms.all (fun b => decide (0 ≤ b)) = true → 0 ≤ dotRealInt es ms
  | [], _, _, _ => by simp [dotRealInt]
  | _ :: _, [], _, _ => by simp [dotRealInt]
  | e :: es, m :: ms, hes, hms => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hms
    have he0 : 0 ≤ e := hes e (by simp)
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hms.1
    have hrest : 0 ≤ dotRealInt es ms :=
      dotRealInt_nonneg es ms (fun x hx => hes x (List.mem_cons_of_mem e hx)) hms.2
    simp only [dotRealInt]
    nlinarith

theorem dotRealInt_scaleIntRow (s : Int) :
    ∀ (es : List ℝ) (ms : List Int),
      dotRealInt es (scaleIntRow s ms) = (s : ℝ) * dotRealInt es ms
  | [], ms => by cases ms <;> simp [dotRealInt]
  | _ :: _, [] => by simp [scaleIntRow, dotRealInt]
  | e :: es, m :: ms => by
    simp only [scaleIntRow, forceIntCons_eq, dotRealInt, dotRealInt_scaleIntRow s es ms,
      Int.cast_mul]
    ring

theorem length_scaleIntRow (s : Int) : ∀ (ms : List Int), (scaleIntRow s ms).length = ms.length
  | [] => rfl
  | _ :: ms => by simp [scaleIntRow, length_scaleIntRow s ms]

theorem dotRealInt_replicate_zero :
    ∀ (es : List ℝ) (n : Nat), dotRealInt es (List.replicate n 0) = 0
  | [], _ => by simp [dotRealInt]
  | _ :: _, 0 => by simp [dotRealInt]
  | e :: es, n + 1 => by simp [List.replicate_succ, dotRealInt, dotRealInt_replicate_zero es n]

theorem evalWeightMatrix_replicate_zero :
    ∀ (E : List (List ℝ)) (r c : Nat),
      evalWeightMatrix E (List.replicate r (List.replicate c 0)) = 0
  | [], _, _ => by simp [evalWeightMatrix]
  | _ :: _, 0, _ => by simp [evalWeightMatrix]
  | erow :: erows, r + 1, c => by
    simp [List.replicate_succ, evalWeightMatrix, dotRealInt_replicate_zero,
      evalWeightMatrix_replicate_zero erows r c]

theorem length_addScaledRow (c : Int) :
    ∀ (col mrow : List Int), col.length = mrow.length →
      (addScaledRow c col mrow).length = mrow.length
  | [], [], _ => rfl
  | _ :: as, _ :: ms, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [addScaledRow, length_addScaledRow c as ms h]

theorem dotRealInt_addScaledRow (c : Int) :
    ∀ (erow : List ℝ) (col mrow : List Int),
      erow.length = col.length → erow.length = mrow.length →
      dotRealInt erow (addScaledRow c col mrow) =
        dotRealInt erow mrow + (c : ℝ) * dotRealInt erow col
  | [], [], [], _, _ => by simp [dotRealInt]
  | e :: es, a :: as, m :: ms, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp only [addScaledRow, forceIntCons_eq, dotRealInt,
      dotRealInt_addScaledRow c es as ms h1 h2, Int.cast_add, Int.cast_mul]
    ring

theorem addOuterRows_shape_and_eval (fullCol : List Int) (n : Nat) (hcol : fullCol.length = n) :
    ∀ (cs : List Int) (E : List (List ℝ)) (M : List (List Int)) (r : Nat),
      cs.length = r → isMatrixShape r n E → isMatrixShape r n M →
      isMatrixShape r n (addOuterRows fullCol cs M) ∧
        evalWeightMatrix E (addOuterRows fullCol cs M) =
          evalWeightMatrix E M +
            dotRealInt (E.map (fun erow => dotRealInt erow fullCol)) cs
  | [], [], [], 0, _, _, _ => by
    simp [addOuterRows, isMatrixShape, evalWeightMatrix, dotRealInt]
  | c :: cs, erow :: erows, mrow :: mrows, r + 1, hcs, hE, hM => by
    rcases hE with ⟨hElen, hErows⟩
    rcases hM with ⟨hMlen, hMrows⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hcs hElen hMlen
    have herow : erow.length = n := hErows erow (by simp)
    have hmrow : mrow.length = n := hMrows mrow (by simp)
    have hE' : isMatrixShape r n erows :=
      ⟨hElen, fun row h => hErows row (List.mem_cons_of_mem erow h)⟩
    have hM' : isMatrixShape r n mrows :=
      ⟨hMlen, fun row h => hMrows row (List.mem_cons_of_mem mrow h)⟩
    obtain ⟨hShapeTail, hEvalTail⟩ := addOuterRows_shape_and_eval fullCol n hcol cs erows mrows r hcs hE' hM'
    let row' := if c == 0 then mrow else addScaledRow c fullCol mrow
    have hrow'_len : row'.length = n := by
      dsimp only [row']
      by_cases hc0 : (c == 0) = true
      · simp [hc0, hmrow]
      · simp [hc0, length_addScaledRow c fullCol mrow (hcol.trans hmrow.symm), hmrow]
    have hrow'_dot : dotRealInt erow row' = dotRealInt erow mrow + (c : ℝ) * dotRealInt erow fullCol := by
      dsimp only [row']
      by_cases hc0 : (c == 0) = true
      · have hceq : c = 0 := eq_of_beq hc0
        simp [hceq]
      · simp [hc0, dotRealInt_addScaledRow c erow fullCol mrow (herow.trans hcol.symm)
          (herow.trans hmrow.symm)]
    refine ⟨?_, ?_⟩
    · refine ⟨by simp [addOuterRows, hShapeTail.1], ?_⟩
      intro row hmem
      simp only [addOuterRows, forceCons_eq, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact hrow'_len
      · exact hShapeTail.2 row hmem
    · simp only [addOuterRows, forceCons_eq, evalWeightMatrix, List.map_cons, dotRealInt]
      rw [hrow'_dot, hEvalTail]
      ring

theorem sumOuterCols_shape_and_nonneg (n : Nat) (E : List (List ℝ)) (hE : isMatrixShape n n E)
    (cols : List (List Int))
    (hcols : ∀ col ∈ cols, col.length = n ∧ 0 ≤ quadEvalInt E col) :
    isMatrixShape n n (sumOuterCols n cols) ∧ 0 ≤ evalWeightMatrix E (sumOuterCols n cols) := by
  unfold sumOuterCols
  have hInitShape : isMatrixShape n n (List.replicate n (List.replicate n (0 : Int))) := by
    refine ⟨List.length_replicate, ?_⟩
    intro row hmem
    rw [List.mem_replicate] at hmem
    rw [hmem.2]
    exact List.length_replicate
  have hInitNonneg : 0 ≤ evalWeightMatrix E (List.replicate n (List.replicate n (0 : Int))) := by
    rw [evalWeightMatrix_replicate_zero]
  suffices ∀ (M : List (List Int)) (remCols : List (List Int)),
      isMatrixShape n n M → 0 ≤ evalWeightMatrix E M →
      (∀ col ∈ remCols, col.length = n ∧ 0 ≤ quadEvalInt E col) →
      isMatrixShape n n (sumOuterColsAux M remCols) ∧
        0 ≤ evalWeightMatrix E (sumOuterColsAux M remCols) from
    this _ cols hInitShape hInitNonneg hcols
  intro M remCols
  induction remCols generalizing M with
  | nil =>
    intro hM hval _
    exact ⟨hM, hval⟩
  | cons col rest ih =>
    intro hM hval hrem
    have hcol := hrem col (by simp)
    obtain ⟨hM', hEval'⟩ :=
      addOuterRows_shape_and_eval col n hcol.1 col E M n hcol.1 hE hM
    have hstep : sumOuterColsAux M (col :: rest) =
        sumOuterColsAux (addOuterRows col col M) rest := by
      dsimp only [sumOuterColsAux]
      cases addOuterRows col col M <;> rfl
    rw [hstep]
    apply ih _ hM'
    · rw [hEval']
      exact add_nonneg hval hcol.2
    · intro c hc
      exact hrem c (List.mem_cons_of_mem col hc)

/-- Extract diagonal entries `(E[i][i], E[i+1][i+1], ...)` starting at column `i`. -/
def diagEntriesFrom : Nat → List (List ℝ) → List ℝ
  | _, [] => []
  | i, erow :: erows =>
    let d := match listGetOpt erow i with | some x => x | none => 0
    d :: diagEntriesFrom (i + 1) erows

theorem evalWeightMatrix_scaleAndShiftDiagAux (S eta0 : Int) (n : Nat) :
    ∀ (i r : Nat) (E : List (List ℝ)) (M : List (List Int)),
      i + r = n → isMatrixShape r n E → isMatrixShape r n M →
      evalWeightMatrix E (scaleAndShiftDiagAux S eta0 i M) =
        (S : ℝ) * evalWeightMatrix E M +
          (1 / 2 : ℝ) * dotRealInt (diagEntriesFrom i E) (List.replicate r (2 * S * eta0))
  | _, 0, [], [], _, _, _ => by
    simp [evalWeightMatrix, diagEntriesFrom, dotRealInt]
  | i, r + 1, erow :: erows, mrow :: mrows, hir, hE, hM => by
    rcases hE with ⟨hElen, hErows⟩
    rcases hM with ⟨hMlen, hMrows⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hElen hMlen
    have herow : erow.length = n := hErows erow (by simp)
    have hmrow : mrow.length = n := hMrows mrow (by simp)
    have hi_lt : i < erow.length := by omega
    obtain ⟨d, hd⟩ := listGetOpt_some_of_lt erow i hi_lt
    have hE' : isMatrixShape r n erows :=
      ⟨hElen, fun row h => hErows row (List.mem_cons_of_mem erow h)⟩
    have hM' : isMatrixShape r n mrows :=
      ⟨hMlen, fun row h => hMrows row (List.mem_cons_of_mem mrow h)⟩
    have ih := evalWeightMatrix_scaleAndShiftDiagAux S eta0 n (i + 1) r erows mrows
      (by omega) hE' hM'
    simp only [scaleAndShiftDiagAux, forceCons_eq, evalWeightMatrix, diagEntriesFrom, hd,
      List.replicate_succ, dotRealInt, dotRealInt_scaleIntRow,
      dotRealInt_addAt erow mrow i d eta0 (herow.trans hmrow.symm) hd, ih, Int.cast_mul,
      Int.cast_ofNat]
    ring

/-! ### Normalized real moment source and `drainTriples` invariant -/

/-- Quadratic form of the Gram matrix of `vectors` evaluated at real coefficients `xi`. -/
def quadGram (mom : Nat → Nat → DerivOrder → DerivOrder → ℝ)
    (vectors : List ((Nat × Nat) × DerivOrder)) (xi : List ℝ) : ℝ :=
  let pairs := vectors.zip xi
  (pairs.map fun (((a1, b1), β1), c1) =>
    (pairs.map fun (((a2, b2), β2), c2) =>
      c1 * c2 * mom (a1 + a2) (b1 + b2) β1 β2).sum).sum

/-- Linear combination `∑_{(η, P) ∈ ws} η * evalForm v (B (timesPoly P uExpr) uExpr)`. -/
def evalPolyLinear (v : MomentKey → ℝ) (B : JetExpr → JetExpr → MomentForm)
    (ws : List (ℝ × BivarPoly)) : ℝ :=
  (ws.map fun (η, P) => η * evalForm v (B (timesPoly P uExpr) uExpr)).sum

/-- Bilinear combination `∑_{(η₁, P₁) ∈ ws₁} ∑_{(η₂, P₂) ∈ ws₂} η₁ * η₂ * evalForm v (B (P₁ u) (P₂ u))`. -/
def evalPolyBilin (v : MomentKey → ℝ) (B : JetExpr → JetExpr → MomentForm)
    (ws1 ws2 : List (ℝ × BivarPoly)) : ℝ :=
  (ws1.map fun (η1, P1) =>
    (ws2.map fun (η2, P2) =>
      η1 * η2 * evalForm v (B (timesPoly P1 uExpr) (timesPoly P2 uExpr))).sum).sum

/-- Normalized real moment properties satisfied by a weak first eigenfunction `u ∈ H²₀(Ω)` in
similarity normal form (Sections 3–5 of `main.tex`), packaged with the concrete `H2Zero Ω`
spectral formulation in `PlanarRatioBounds.lean`. -/
structure PlanarNormalFormMoments (kind : ProblemKind) (lam1 : Int) (lam2 : ℝ) where
  mom : Nat → Nat → DerivOrder → DerivOrder → ℝ
  mom_symm : ∀ a b β δ, mom a b β δ = mom a b δ β
  gram_Pair_nonneg : ∀ (a1 b1 : Nat) (β1 : DerivOrder) (c1 : ℝ)
      (a2 b2 : Nat) (β2 : DerivOrder) (c2 : ℝ),
      0 ≤ c1 * c1 * mom (a1 + a1) (b1 + b1) β1 β1 +
        2 * c1 * c2 * mom (a1 + a2) (b1 + b2) β1 β2 +
        c2 * c2 * mom (a2 + a2) (b2 + b2) β2 β2
  gram_quad_nonneg : ∀ (vectors : List ((Nat × Nat) × DerivOrder)) (xi : List ℝ),
      0 ≤ quadGram mom vectors xi
  divergence_zero : ∀ (P : BivarPoly) (β δ : DerivOrder) (dir : Bool),
      β.isLowOrder = true → δ.isLowOrder = true →
      evalForm (evalKey mom) (divergenceIdentity P β δ dir) = 0
  null_zero : ∀ (P : BivarPoly) (w : DerivOrder) (flipped : Bool),
      w.isLowOrder = true →
      evalForm (evalKey mom) (nullIdentity P w flipped) = 0
  aForm_symm : ∀ (P Q : BivarPoly),
      evalForm (evalKey mom) (aForm (timesPoly P uExpr) (timesPoly Q uExpr)) =
        evalForm (evalKey mom) (aForm (timesPoly Q uExpr) (timesPoly P uExpr))
  bForm_symm : ∀ (P Q : BivarPoly),
      evalForm (evalKey mom) (bForm kind (timesPoly P uExpr) (timesPoly Q uExpr)) =
        evalForm (evalKey mom) (bForm kind (timesPoly Q uExpr) (timesPoly P uExpr))
  eigen_poly : ∀ (P : BivarPoly),
      evalForm (evalKey mom) (aForm uExpr (timesPoly P uExpr)) =
        (lam1 : ℝ) * evalForm (evalKey mom) (bForm kind uExpr (timesPoly P uExpr))
  norm_unit : evalForm (evalKey mom) (bForm kind uExpr uExpr) = 1
  gauge_x : evalForm (evalKey mom) (bForm kind (timesPoly xPoly uExpr) uExpr) = 0
  gauge_y : evalForm (evalKey mom) (bForm kind (timesPoly yPoly uExpr) uExpr) = 0
  gauge_quad : evalForm (evalKey mom) (bForm kind (timesPoly x2MinusY2Poly uExpr) uExpr) = 0
  b_combo_nonneg : ∀ (ws : List (ℝ × BivarPoly)),
      0 ≤ evalPolyBilin (evalKey mom) (bForm kind) ws ws
  rayleigh_orthog : ∀ (ws : List (ℝ × BivarPoly)),
      evalPolyLinear (evalKey mom) (bForm kind) ws = 0 →
      lam2 * evalPolyBilin (evalKey mom) (bForm kind) ws ws ≤
        evalPolyBilin (evalKey mom) aForm ws ws

theorem drainTriples_sound {kind : ProblemKind} {lam1 : Int} {lam2 : ℝ}
    (hm : PlanarNormalFormMoments kind lam1 lam2)
    (vectors : List ((Nat × Nat) × DerivOrder)) :
    let gs := vectors.map fun ((a, b), β) => hm.mom (a + a) (b + b) β β
    ∀ (triples : List (Nat × Nat × MomentKey)) (rem : MomentAccum) (budget2 : List Int),
      (triples.all fun (i, j, k) =>
        match listGetOpt vectors i, listGetOpt vectors j with
        | some ((a1, b1), β1), some ((a2, b2), β2) =>
          validKey k && decide (k = mkMomentKey (a1 + a2) (b1 + b2) β1 β2)
        | _, _ => false) = true →
      gs.length = budget2.length →
      evalAccum (evalKey hm.mom) rem - (1 / 2 : ℝ) * dotRealInt gs budget2 ≤
        evalAccum (evalKey hm.mom) (drainTriples triples rem budget2).1 -
          (1 / 2 : ℝ) * dotRealInt gs (drainTriples triples rem budget2).2 := by
  intro gs triples
  induction triples with
  | nil =>
    intro rem budget2 _ _
    simp [drainTriples]
  | cons hd rest ih =>
    rcases hd with ⟨i, j, k⟩
    intro rem budget2 htr hlen
    simp only [List.all_cons, Bool.and_eq_true] at htr
    rcases htr with ⟨hcur, hrest⟩
    cases hvi : listGetOpt vectors i with
    | none => simp [hvi] at hcur
    | some v1 =>
      rcases v1 with ⟨⟨a1, b1⟩, β1⟩
      cases hvj : listGetOpt vectors j with
      | none => simp [hvi, hvj] at hcur
      | some v2 =>
        rcases v2 with ⟨⟨a2, b2⟩, β2⟩
        simp only [hvi, hvj, Bool.and_eq_true, decide_eq_true_eq] at hcur
        rcases hcur with ⟨hk_valid, hk_eq⟩
        have hgi : listGetOpt gs i = some (hm.mom (a1 + a1) (b1 + b1) β1 β1) := by
          dsimp only [gs]
          rw [listGetOpt_map, hvi]
          rfl
        have hgj : listGetOpt gs j = some (hm.mom (a2 + a2) (b2 + b2) β2 β2) := by
          dsimp only [gs]
          rw [listGetOpt_map, hvj]
          rfl
        obtain ⟨r, hr_def⟩ : ∃ r : Int, rem.get k = r := ⟨rem.get k, rfl⟩
        obtain ⟨rem', hrem'_def⟩ : ∃ rem' : MomentAccum, rem.add k (-r) = rem' :=
          ⟨rem.add k (-r), rfl⟩
        have hrem' : evalAccum (evalKey hm.mom) rem' =
            evalAccum (evalKey hm.mom) rem - (r : ℝ) * hm.mom (a1 + a2) (b1 + b2) β1 β2 := by
          rw [← hrem'_def, evalAccum_add _ rem k hk_valid (-r), hk_eq,
            evalKey_mkMomentKey hm.mom_symm, Int.cast_neg]
          ring
        by_cases hij : i = j
        · subst hij
          rw [hvi] at hvj
          simp only [Option.some.injEq, Prod.mk.injEq] at hvj
          rcases hvj with ⟨⟨rfl, rfl⟩, rfl⟩
          obtain ⟨budget2', hbud_def⟩ : ∃ b' : List Int, addAt budget2 i (-2 * r) = b' :=
            ⟨_, rfl⟩
          have hstep : drainTriples ((i, i, k) :: rest) rem budget2 =
              drainTriples rest rem' budget2' := by
            dsimp only [drainTriples]
            simp only [beq_self_eq_true, ↓reduceIte, hr_def, hrem'_def, hbud_def]
          rw [hstep]
          have hlen' : gs.length = budget2'.length := by
            rw [← hbud_def, length_addAt]
            exact hlen
          have hbud' : dotRealInt gs budget2' =
              dotRealInt gs budget2 + ((-2 * r : Int) : ℝ) * hm.mom (a1 + a1) (b1 + b1) β1 β1 := by
            rw [← hbud_def]
            exact dotRealInt_addAt gs budget2 i _ (-2 * r) hlen hgi
          have hlocal : evalAccum (evalKey hm.mom) rem - (1 / 2 : ℝ) * dotRealInt gs budget2 ≤
              evalAccum (evalKey hm.mom) rem' - (1 / 2 : ℝ) * dotRealInt gs budget2' := by
            rw [hrem', hbud']
            push_cast
            linarith
          exact le_trans hlocal (ih rem' budget2' hrest hlen')
        · have hij_b : (i == j) = false := beq_false_of_ne hij
          let a : Int := Int.ofNat r.natAbs
          obtain ⟨budget2', hbud_def⟩ :
              ∃ b' : List Int, addAt (addAt budget2 i (-a)) j (-a) = b' := ⟨_, rfl⟩
          have hstep : drainTriples ((i, j, k) :: rest) rem budget2 =
              drainTriples rest rem' budget2' := by
            dsimp only [drainTriples]
            simp only [hij_b, Bool.false_eq_true, ↓reduceIte, hr_def, hrem'_def]
            dsimp only [a] at hbud_def
            rw [hbud_def]
          rw [hstep]
          have hlen1 : gs.length = (addAt budget2 i (-a)).length := by
            rw [length_addAt]; exact hlen
          have hlen' : gs.length = budget2'.length := by
            rw [← hbud_def, length_addAt]; exact hlen1
          have hbud1 : dotRealInt gs (addAt budget2 i (-a)) =
              dotRealInt gs budget2 + ((-a : Int) : ℝ) * hm.mom (a1 + a1) (b1 + b1) β1 β1 :=
            dotRealInt_addAt gs budget2 i _ (-a) hlen hgi
          have hbud' : dotRealInt gs budget2' =
              dotRealInt gs (addAt budget2 i (-a)) +
                ((-a : Int) : ℝ) * hm.mom (a2 + a2) (b2 + b2) β2 β2 := by
            rw [← hbud_def]
            exact dotRealInt_addAt gs (addAt budget2 i (-a)) j _ (-a) hlen1 hgj
          have hbin : 0 ≤ (a : ℝ) * hm.mom (a1 + a1) (b1 + b1) β1 β1 +
              (a : ℝ) * hm.mom (a2 + a2) (b2 + b2) β2 β2 -
              2 * (r : ℝ) * hm.mom (a1 + a2) (b1 + b2) β1 β2 := by
            by_cases hr0 : 0 ≤ r
            · have ha_eq : (a : ℝ) = (r : ℝ) := by
                dsimp only [a]
                have hnat : Int.ofNat r.natAbs = r := Int.natAbs_of_nonneg hr0
                exact_mod_cast hnat
              rw [ha_eq]
              have hp := hm.gram_Pair_nonneg a1 b1 β1 1 a2 b2 β2 (-1)
              have hr_real : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
              nlinarith
            · push Not at hr0
              have ha_eq : (a : ℝ) = -(r : ℝ) := by
                dsimp only [a]
                have hnat : (Int.ofNat r.natAbs : Int) = -r :=
                  Int.ofNat_natAbs_of_nonpos (le_of_lt hr0)
                exact_mod_cast hnat
              rw [ha_eq]
              have hp := hm.gram_Pair_nonneg a1 b1 β1 1 a2 b2 β2 1
              have hr_real : (r : ℝ) < 0 := by exact_mod_cast hr0
              nlinarith
          have hlocal : evalAccum (evalKey hm.mom) rem - (1 / 2 : ℝ) * dotRealInt gs budget2 ≤
              evalAccum (evalKey hm.mom) rem' - (1 / 2 : ℝ) * dotRealInt gs budget2' := by
            rw [hrem', hbud', hbud1]
            push_cast
            linarith
          exact le_trans hlocal (ih rem' budget2' hrest hlen')

/-! ### Model equation vanishing, Gram positivity, and shifted Rayleigh–Ritz positivity -/

theorem model_equations_eval_zero {kind : ProblemKind} {lam1 : Int} {lam2 : ℝ}
    (hm : PlanarNormalFormMoments kind lam1 lam2) (gramDeg : Nat) :
    ∀ eqForm ∈ (buildModel kind lam1 gramDeg).equations,
      evalForm (evalKey hm.mom) eqForm = 0 := by
  intro eqForm hmem
  dsimp only [buildModel] at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with ((hkin | hpde) | hgauge) | rfl
  · dsimp only [kinematicIdentities] at hkin
    rw [List.mem_flatMap] at hkin
    rcases hkin with ⟨⟨a, b⟩, _, hrow⟩
    rw [List.mem_append] at hrow
    rcases hrow with hdiv | hnull
    · rw [List.mem_flatMap] at hdiv
      rcases hdiv with ⟨⟨β, δ⟩, hp, hdir⟩
      have hlow : β.isLowOrder = true ∧ δ.isLowOrder = true := by
        simp only [lowOrderPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdir
      rcases hdir with rfl | rfl
      · exact hm.divergence_zero _ β δ false hlow.1 hlow.2
      · exact hm.divergence_zero _ β δ true hlow.1 hlow.2
    · rw [List.mem_flatMap] at hnull
      rcases hnull with ⟨w, hw, hflip⟩
      have hlow : w.isLowOrder = true := by
        simp only [DerivOrder.lowOrders, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hflip
      rcases hflip with rfl | rfl
      · exact hm.null_zero _ w false hlow
      · exact hm.null_zero _ w true hlow
  · rw [List.mem_map] at hpde
    rcases hpde with ⟨⟨a, b⟩, _, rfl⟩
    rw [evalForm_formAdd, hm.eigen_poly]
    push_cast
    ring
  · rw [List.mem_map] at hgauge
    rcases hgauge with ⟨P, hP, rfl⟩
    by_cases hdeg : (gramDeg == 2) = true
    · simp only [hdeg, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl
      · exact hm.gauge_x
      · exact hm.gauge_y
      · exact hm.gauge_quad
    · simp only [hdeg, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hP
      rcases hP with rfl | rfl
      · exact hm.gauge_x
      · exact hm.gauge_y
  · rw [evalForm_formInsert, hm.norm_unit, evalKey]
    norm_num

theorem dotRealInt_all_zero :
    ∀ (es : List ℝ) (ws : List Int), (∀ e ∈ es, e = 0) → dotRealInt es ws = 0
  | [], _, _ => by simp [dotRealInt]
  | _, [], _ => by simp [dotRealInt]
  | e :: es, w :: ws, hz => by
    have he : e = 0 := hz e (by simp)
    simp [dotRealInt, he, dotRealInt_all_zero es ws (fun x hx => hz x (List.mem_cons_of_mem e hx))]

theorem list_mul_sum (c : ℝ) : ∀ (xs : List ℝ), c * xs.sum = (xs.map (c * ·)).sum
  | [] => by simp
  | x :: xs => by
    rw [List.sum_cons, List.map_cons, List.sum_cons, mul_add, list_mul_sum c xs]

theorem dotRealInt_zip_eq {α : Type} :
    ∀ (xs : List α) (cs : List Int) (f : α → ℝ),
      xs.length = cs.length →
      dotRealInt (xs.map f) cs = ((xs.zip cs).map fun (x, c) => (c : ℝ) * f x).sum
  | [], [], _, _ => by simp [dotRealInt]
  | x :: xs, c :: cs, f, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [dotRealInt, dotRealInt_zip_eq xs cs f h]

theorem zip_map_cast_eq {α : Type} :
    ∀ (xs : List α) (cs : List Int),
      xs.zip (cs.map fun z : Int => (z : ℝ)) = (xs.zip cs).map fun (x, c) => (x, (c : ℝ))
  | [], _ => by simp
  | _, [] => by simp
  | x :: xs, c :: cs => by simp [zip_map_cast_eq xs cs]

theorem gram_real_properties {kind : ProblemKind} {lam1 : Int} {lam2 : ℝ}
    (hm : PlanarNormalFormMoments kind lam1 lam2)
    (vectors : List ((Nat × Nat) × DerivOrder)) :
    let G := (vectors.map fun ((a1, b1), β1) =>
      vectors.map fun ((a2, b2), β2) =>
        evalKey hm.mom (mkMomentKey (a1 + a2) (b1 + b2) β1 β2))
    let gs := vectors.map fun ((a, b), β) => hm.mom (a + a) (b + b) β β
    isMatrixShape vectors.length vectors.length G ∧
      diagEntriesFrom 0 G = gs ∧
      (∀ g ∈ gs, 0 ≤ g) ∧
      (∀ col : List Int, col.length = vectors.length → 0 ≤ quadEvalInt G col) := by
  intro G gs
  have hGeq : G = vectors.map fun ((a1, b1), β1) =>
      vectors.map fun ((a2, b2), β2) => hm.mom (a1 + a2) (b1 + b2) β1 β2 := by
    dsimp only [G]
    apply List.map_congr_left
    intro ⟨⟨a1, b1⟩, β1⟩ _
    apply List.map_congr_left
    intro ⟨⟨a2, b2⟩, β2⟩ _
    exact evalKey_mkMomentKey hm.mom_symm _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [G], ?_⟩
    intro row hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨_, _, rfl⟩
    simp
  · rw [hGeq]
    suffices ∀ (i : Nat) (rem : List ((Nat × Nat) × DerivOrder)),
        (∀ j, listGetOpt rem j = listGetOpt vectors (i + j)) →
        diagEntriesFrom i (rem.map fun ((a1, b1), β1) =>
          vectors.map fun ((a2, b2), β2) => hm.mom (a1 + a2) (b1 + b2) β1 β2) =
          rem.map fun ((a, b), β) => hm.mom (a + a) (b + b) β β from
      this 0 vectors (fun j => by simp)
    intro i rem
    induction rem generalizing i with
    | nil => intro _; rfl
    | cons v vs ih =>
      rcases v with ⟨⟨a1, b1⟩, β1⟩
      intro hget
      have h0 : listGetOpt vectors i = some ((a1, b1), β1) := by
        have h := hget 0
        simp [listGetOpt] at h
        exact h.symm
      have hlookup : listGetOpt (vectors.map fun ((a2, b2), β2) =>
          hm.mom (a1 + a2) (b1 + b2) β1 β2) i =
          some (hm.mom (a1 + a1) (b1 + b1) β1 β1) := by
        rw [listGetOpt_map, h0]; rfl
      simp only [List.map_cons, diagEntriesFrom, hlookup]
      congr 1
      apply ih (i + 1)
      intro j
      have h := hget (j + 1)
      simp only [listGetOpt] at h
      rw [Nat.add_assoc, Nat.add_comm 1 j]
      exact h
  · intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨⟨⟨a, b⟩, β⟩, _, rfl⟩
    have hp := hm.gram_Pair_nonneg a b β 1 a b β 0
    linarith
  · intro col hlen
    rw [hGeq]
    have hquad : quadEvalInt (vectors.map fun ((a1, b1), β1) =>
        vectors.map fun ((a2, b2), β2) => hm.mom (a1 + a2) (b1 + b2) β1 β2) col =
        quadGram hm.mom vectors (col.map fun z : Int => (z : ℝ)) := by
      unfold quadEvalInt quadGram
      simp only [List.map_map]
      have hmap : List.map ((fun erow => dotRealInt erow col) ∘ fun ((a1, b1), β1) =>
          vectors.map fun ((a2, b2), β2) => hm.mom (a1 + a2) (b1 + b2) β1 β2) vectors =
          vectors.map (fun ((a1, b1), β1) =>
            ((vectors.zip col).map fun (((a2, b2), β2), c2) =>
              (c2 : ℝ) * hm.mom (a1 + a2) (b1 + b2) β1 β2).sum) := by
        apply List.map_congr_left
        intro ⟨⟨a1, b1⟩, β1⟩ _
        dsimp only [Function.comp]
        exact dotRealInt_zip_eq vectors col _ hlen.symm
      rw [hmap, dotRealInt_zip_eq vectors col _ hlen.symm, zip_map_cast_eq]
      simp only [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro ⟨⟨⟨a1, b1⟩, β1⟩, c1⟩ _
      dsimp only [Function.comp]
      rw [list_mul_sum, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro ⟨⟨⟨a2, b2⟩, β2⟩, c2⟩ _
      dsimp only [Function.comp]
      ring
    rw [hquad]
    exact hm.gram_quad_nonneg vectors _

theorem length_padCol (n : Nat) (suf : List Int) (hsuf : suf.length ≤ n) :
    (padCol n suf).length = n := by
  simp [padCol]
  omega

/-- End-cell (`2 × 2`) scaled Rayleigh–Ritz matrix positivity under `λ₂ ≥ (tNum / tDen) * λ₁`. -/
theorem scaledRitz_oneSided_shape_and_nonneg {kind : ProblemKind} {lam1 tNum tDen : Int} {lam2 : ℝ}
    (hm : PlanarNormalFormMoments kind lam1 lam2)
    (_hlam1 : 0 < lam1) (htDen : 0 < tDen)
    (hlam2 : ((tNum : ℝ) / (tDen : ℝ)) * (lam1 : ℝ) ≤ lam2)
    (loOpt hiOpt : Option Int)
    (hOneSided : (loOpt = none ∧ hiOpt.isSome) ∨ (loOpt.isSome ∧ hiOpt = none)) :
    let ritz := scaledRitzMatrix (buildModel kind lam1 1) lam1 tNum tDen loOpt hiOpt
    let R := ritz.map (fun r => r.map (evalForm (evalKey hm.mom)))
    isMatrixShape 2 2 R ∧ ∀ col : List Int, col.length = 2 → 0 ≤ quadEvalInt R col := by
  intro ritz R
  have hRitzEq : ritz =
      ([[400, 0], [0, 400]] : List (List Int)).map fun rI =>
        ([[400, 0], [0, 400]] : List (List Int)).map fun rJ =>
          formAdd (formScale tDen (bilinearComboForm rI rJ (buildModel kind lam1 1).aTrial))
            (bilinearComboForm rI rJ (buildModel kind lam1 1).bTrial) (-tNum * lam1) := by
    dsimp only [ritz]
    rcases hOneSided with ⟨rfl, hhi⟩ | ⟨hlo, rfl⟩
    · cases hiOpt <;> [simp at hhi; rfl]
    · cases loOpt <;> [simp at hlo; rfl]
  have haT : (buildModel kind lam1 1).aTrial =
      [[aForm (timesPoly xPoly uExpr) (timesPoly xPoly uExpr),
        aForm (timesPoly xPoly uExpr) (timesPoly yPoly uExpr)],
       [aForm (timesPoly yPoly uExpr) (timesPoly xPoly uExpr),
        aForm (timesPoly yPoly uExpr) (timesPoly yPoly uExpr)]] := rfl
  have hbT : (buildModel kind lam1 1).bTrial =
      [[bForm kind (timesPoly xPoly uExpr) (timesPoly xPoly uExpr),
        bForm kind (timesPoly xPoly uExpr) (timesPoly yPoly uExpr)],
       [bForm kind (timesPoly yPoly uExpr) (timesPoly xPoly uExpr),
        bForm kind (timesPoly yPoly uExpr) (timesPoly yPoly uExpr)]] := rfl
  have h400 : ((400 : Int) == 0) = false := by decide
  refine ⟨?_, ?_⟩
  · dsimp only [R]; rw [hRitzEq]
    refine ⟨by simp, ?_⟩
    intro row hmem
    simp at hmem
    rcases hmem with rfl | rfl <;> simp
  · intro col hlen
    rcases col with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> try simp at hlen
    let v := evalKey hm.mom
    let ws : List (ℝ × BivarPoly) := [(400 * (c0 : ℝ), xPoly), (400 * (c1 : ℝ), yPoly)]
    have horth : evalPolyLinear v (bForm kind) ws = 0 := by
      dsimp only [evalPolyLinear, ws, v]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hm.gauge_x, hm.gauge_y]
      ring
    have hray := hm.rayleigh_orthog ws horth
    have hbpos := hm.b_combo_nonneg ws
    have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
    have hlam2' : (tNum : ℝ) * (lam1 : ℝ) ≤ (tDen : ℝ) * lam2 := by
      have hmul := mul_le_mul_of_nonneg_left hlam2 (le_of_lt htDenR)
      have hne : (tDen : ℝ) ≠ 0 := ne_of_gt htDenR
      have hlhs : (tDen : ℝ) * ((tNum : ℝ) / (tDen : ℝ) * (lam1 : ℝ)) =
          (tNum : ℝ) * (lam1 : ℝ) := by field_simp
      linarith
    have hineq : 0 ≤ (tDen : ℝ) * evalPolyBilin v aForm ws ws -
        ((tNum * lam1 : Int) : ℝ) * evalPolyBilin v (bForm kind) ws ws := by
      push_cast
      nlinarith
    have hexpand : quadEvalInt R [c0, c1] =
        (tDen : ℝ) * evalPolyBilin v aForm ws ws -
          ((tNum * lam1 : Int) : ℝ) * evalPolyBilin v (bForm kind) ws ws := by
      dsimp only [R, quadEvalInt, ws, evalPolyBilin, v]
      rw [hRitzEq, haT, hbT]
      simp only [List.map_cons, List.map_nil, bilinearComboForm, linearComboForms,
        beq_self_eq_true, h400, Bool.false_eq_true, ↓reduceIte,
        evalForm_formAdd, evalForm_formScale, evalForm, dotRealInt,
        List.sum_cons, List.sum_nil, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
      ring
    rw [hexpand]
    exact hineq

/-- Two-sided cell (`4 × 4`) shifted Rayleigh–Ritz matrix positivity under `λ₂ ≥ (tNum / tDen) * λ₁`. -/
theorem scaledRitz_twoSided_shape_and_nonneg {kind : ProblemKind} {lam1 tNum tDen : Int} {lam2 : ℝ}
    (hm : PlanarNormalFormMoments kind lam1 lam2)
    (hlam1 : 0 < lam1) (htDen : 0 < tDen) (ht : tDen < tNum)
    (hlam2 : ((tNum : ℝ) / (tDen : ℝ)) * (lam1 : ℝ) ≤ lam2)
    (loN hiN : Int)
    (hlo : (loN : ℝ) / 200 ≤ evalForm (evalKey hm.mom) (bForm kind (timesPoly r2Poly uExpr) uExpr))
    (hhi : evalForm (evalKey hm.mom) (bForm kind (timesPoly r2Poly uExpr) uExpr) ≤ (hiN : ℝ) / 200) :
    let ritz := scaledRitzMatrix (buildModel kind lam1 2) lam1 tNum tDen (some loN) (some hiN)
    let R := ritz.map (fun r => r.map (evalForm (evalKey hm.mom)))
    isMatrixShape 4 4 R ∧ ∀ col : List Int, col.length = 4 → 0 ≤ quadEvalInt R col := by
  intro ritz R
  let polys : List BivarPoly := [xPoly, yPoly, x2MinusY2Poly, r2Poly, constPoly]
  have haT : (buildModel kind lam1 2).aTrial =
      polys.map (fun P => polys.map (fun Q => aForm (timesPoly P uExpr) (timesPoly Q uExpr))) := rfl
  have hbT : (buildModel kind lam1 2).bTrial =
      polys.map (fun P => polys.map (fun Q => bForm kind (timesPoly P uExpr) (timesPoly Q uExpr))) := rfl
  refine ⟨?_, ?_⟩
  · dsimp only [R, ritz, scaledRitzMatrix, scaledRitzRows, cellDenom]
    refine ⟨by simp [addBottomRightOne], ?_⟩
    intro row hmem
    simp only [List.map_cons, List.map_nil, addBottomRightOne, addBottomRightOne.addLast,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> rfl
  · intro col hlen
    rcases col with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> try simp at hlen
    let v := evalKey hm.mom
    let κ : ℝ := evalForm v (bForm kind (timesPoly r2Poly uExpr) uExpr)
    let δ : ℝ := 400 * κ - ((loN : ℝ) + (hiN : ℝ))
    have hδ_sq : δ ^ 2 ≤ ((hiN : ℝ) - (loN : ℝ)) ^ 2 := by
      have h1 : -((hiN : ℝ) - (loN : ℝ)) ≤ δ := by dsimp only [δ, κ] at *; linarith
      have h2 : δ ≤ (hiN : ℝ) - (loN : ℝ) := by dsimp only [δ, κ] at *; linarith
      nlinarith
    have hu_eq : timesPoly constPoly uExpr = uExpr := rfl
    let ws : List (ℝ × BivarPoly) :=
      [(400 * (c0 : ℝ), xPoly),
       (400 * (c1 : ℝ), yPoly),
       (400 * (c2 : ℝ), x2MinusY2Poly),
       (400 * (c3 : ℝ), r2Poly),
       ((-((loN : ℝ) + (hiN : ℝ)) - δ) * (c3 : ℝ), constPoly)]
    have horth : evalPolyLinear v (bForm kind) ws = 0 := by
      dsimp only [evalPolyLinear, ws, δ, κ, v]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hm.gauge_x, hm.gauge_y, hm.gauge_quad, hu_eq, hm.norm_unit]
      ring
    have hray := hm.rayleigh_orthog ws horth
    have hbpos := hm.b_combo_nonneg ws
    have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
    have hlam1R : (0 : ℝ) < (lam1 : ℝ) := by exact_mod_cast hlam1
    have htDiffR : (0 : ℝ) < (tNum : ℝ) - (tDen : ℝ) := by
      have hlt : (tDen : ℝ) < (tNum : ℝ) := by exact_mod_cast ht
      linarith
    have hlam2' : (tNum : ℝ) * (lam1 : ℝ) ≤ (tDen : ℝ) * lam2 := by
      have hmul := mul_le_mul_of_nonneg_left hlam2 (le_of_lt htDenR)
      have hne : (tDen : ℝ) ≠ 0 := ne_of_gt htDenR
      have hlhs : (tDen : ℝ) * ((tNum : ℝ) / (tDen : ℝ) * (lam1 : ℝ)) =
          (tNum : ℝ) * (lam1 : ℝ) := by field_simp
      linarith
    have hineq_ws : 0 ≤ (tDen : ℝ) * evalPolyBilin v aForm ws ws -
        (tNum : ℝ) * (lam1 : ℝ) * evalPolyBilin v (bForm kind) ws ws := by
      nlinarith
    -- Collect the eigenfunction identities needed for expanding the `constPoly` shift `-δ * c3`
    have ha_sym_x := hm.aForm_symm xPoly constPoly
    have ha_sym_y := hm.aForm_symm yPoly constPoly
    have ha_sym_q := hm.aForm_symm x2MinusY2Poly constPoly
    have ha_sym_r := hm.aForm_symm r2Poly constPoly
    have hb_sym_x := hm.bForm_symm xPoly constPoly
    have hb_sym_y := hm.bForm_symm yPoly constPoly
    have hb_sym_q := hm.bForm_symm x2MinusY2Poly constPoly
    have hb_sym_r := hm.bForm_symm r2Poly constPoly
    have heig_x := hm.eigen_poly xPoly
    have heig_y := hm.eigen_poly yPoly
    have heig_q := hm.eigen_poly x2MinusY2Poly
    have heig_r := hm.eigen_poly r2Poly
    have heig_c := hm.eigen_poly constPoly
    have hbx := hm.gauge_x
    have hby := hm.gauge_y
    have hbq := hm.gauge_quad
    have hbc := hm.norm_unit
    rw [hu_eq] at ha_sym_x ha_sym_y ha_sym_q ha_sym_r hb_sym_x hb_sym_y hb_sym_q hb_sym_r heig_c
    rw [← hb_sym_x, hbx] at heig_x
    rw [← hb_sym_y, hby] at heig_y
    rw [← hb_sym_q, hbq] at heig_q
    rw [← hb_sym_r] at heig_r
    rw [hbc] at heig_c
    have hdiff_eq :
        quadEvalInt R [c0, c1, c2, c3] -
          ((tDen : ℝ) * evalPolyBilin v aForm ws ws -
            (tNum : ℝ) * (lam1 : ℝ) * evalPolyBilin v (bForm kind) ws ws) =
        (lam1 : ℝ) * ((tNum : ℝ) - (tDen : ℝ)) *
          (((hiN : ℝ) - (loN : ℝ)) ^ 2 - δ ^ 2) * (c3 : ℝ) ^ 2 := by
      dsimp only [R, ritz, scaledRitzMatrix, scaledRitzRows, cellDenom, polys, quadEvalInt,
        ws, evalPolyBilin] at haT hbT ⊢
      rw [haT, hbT]
      have h200 : ((2 * 200 : Int) == 0) = false := by decide
      simp only [List.map_cons, List.map_nil, addBottomRightOne, addBottomRightOne.addLast,
        bilinearComboForm, linearComboForms, beq_self_eq_true, h200, Bool.false_eq_true, ↓reduceIte,
        evalForm_formInsert, evalForm_formAdd, evalForm_formScale, evalForm,
        dotRealInt, List.sum_cons, List.sum_nil, hu_eq, evalKey]
      by_cases hsum_eq : -(loN + hiN) = 0
      · have hsum0 : (-(loN + hiN) == 0) = true := beq_iff_eq.mpr hsum_eq
        have hsumR : (loN : ℝ) + (hiN : ℝ) = 0 := by
          have hc : ((-(loN + hiN) : Int) : ℝ) = 0 := by exact_mod_cast hsum_eq
          push_cast at hc; linarith
        simp only [hsum0, ↓reduceIte, evalForm]
        dsimp only [v, κ, δ] at *
        rw [ha_sym_x, ha_sym_y, ha_sym_q, ha_sym_r,
            heig_x, heig_y, heig_q, heig_r, heig_c,
            ← hb_sym_x, ← hb_sym_y, ← hb_sym_q, ← hb_sym_r,
            hbx, hby, hbq, hbc]
        have hhiR : (hiN : ℝ) = -(loN : ℝ) := by linarith
        push_cast
        rw [hhiR]
        ring
      · have hsum0 : (-(loN + hiN) == 0) = false := beq_false_of_ne hsum_eq
        simp only [hsum0, Bool.false_eq_true, ↓reduceIte, evalForm_formAdd, evalForm]
        dsimp only [v, κ, δ] at *
        rw [ha_sym_x, ha_sym_y, ha_sym_q, ha_sym_r,
            heig_x, heig_y, heig_q, heig_r, heig_c,
            ← hb_sym_x, ← hb_sym_y, ← hb_sym_q, ← hb_sym_r,
            hbx, hby, hbq, hbc]
        push_cast
        ring
    have hshift_nonneg :
        0 ≤ (lam1 : ℝ) * ((tNum : ℝ) - (tDen : ℝ)) *
          (((hiN : ℝ) - (loN : ℝ)) ^ 2 - δ ^ 2) * (c3 : ℝ) ^ 2 := by
      have hgap : 0 ≤ ((hiN : ℝ) - (loN : ℝ)) ^ 2 - δ ^ 2 := sub_nonneg.mpr hδ_sq
      positivity
    linarith

/-! ### Interval cell membership, line cover soundness, and main certificate theorem -/

/-- Real number `κ` belongs to the closed interval cell `(lowerEnd / 200, upperEnd / 200)`. -/
def inCell (κ : ℝ) (cert : CellCertificate) : Prop :=
  (∀ loN : Int, cert.lowerEnd = some loN → (loN : ℝ) / 200 ≤ κ) ∧
  (∀ hiN : Int, cert.upperEnd = some hiN → κ ≤ (hiN : ℝ) / 200)

theorem checkCoverFrom_sound (κ : ℝ) :
    ∀ (reach : Int) (certs : List CellCertificate),
      checkCoverFrom reach certs = true →
      (reach : ℝ) / 200 < κ →
      ∃ c ∈ certs, inCell κ c
  | _, [], h => by simp [checkCoverFrom] at h
  | reach, c :: rest, h => by
    intro hgt
    unfold checkCoverFrom at h
    cases hlo : c.lowerEnd with
    | none => simp [hlo] at h
    | some loN =>
      cases hhi : c.upperEnd with
      | none =>
        simp only [hlo, hhi, decide_eq_true_eq] at h
        have hloR : (loN : ℝ) ≤ (reach : ℝ) := by exact_mod_cast h
        refine ⟨c, by simp, ?_, ?_⟩
        · intro lo' heq; rw [hlo] at heq; injection heq with h_eq; subst h_eq; linarith
        · intro hi' heq; rw [hhi] at heq; simp at heq
      | some hiN =>
        simp only [hlo, hhi, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨hlo_le, _⟩, hcov⟩
        have hloR : (loN : ℝ) ≤ (reach : ℝ) := by exact_mod_cast hlo_le
        by_cases hκ : κ ≤ (hiN : ℝ) / 200
        · refine ⟨c, by simp, ?_, ?_⟩
          · intro lo' heq; rw [hlo] at heq; injection heq with h_eq; subst h_eq; linarith
          · intro hi' heq; rw [hhi] at heq; injection heq with h_eq; subst h_eq; exact hκ
        · push Not at hκ
          have hmax : ((max reach hiN : Int) : ℝ) / 200 < κ := by
            rw [Int.cast_max]
            rcases max_choice (reach : ℝ) (hiN : ℝ) with hmx | hmx <;> rw [hmx] <;> linarith
          obtain ⟨c', hc'_mem, hc'_in⟩ := checkCoverFrom_sound κ (max reach hiN) rest hcov hmax
          exact ⟨c', List.mem_cons_of_mem c hc'_mem, hc'_in⟩

theorem checkCoverInt_sound (κ : ℝ) (certs : List CellCertificate)
    (hcov : checkCoverInt certs = true) :
    ∃ c ∈ certs, inCell κ c := by
  cases certs with
  | nil => simp [checkCoverInt] at hcov
  | cons c0 rest =>
    unfold checkCoverInt at hcov
    cases hlo : c0.lowerEnd with
    | some _ => simp [hlo] at hcov
    | none =>
      cases hhi : c0.upperEnd with
      | none => simp [hlo, hhi] at hcov
      | some hiN =>
        simp only [hlo, hhi] at hcov
        by_cases hκ : κ ≤ (hiN : ℝ) / 200
        · refine ⟨c0, by simp, ?_, ?_⟩
          · intro lo' heq; rw [hlo] at heq; simp at heq
          · intro hi' heq; rw [hhi] at heq; injection heq with h_eq; subst h_eq; exact hκ
        · push Not at hκ
          obtain ⟨c', hc'_mem, hc'_in⟩ := checkCoverFrom_sound κ hiN rest hcov hκ
          exact ⟨c', List.mem_cons_of_mem c0 hc'_mem, hc'_in⟩

/-- Whether `cert` encodes a proper two-sided bounded interval `[loN / 200, hiN / 200]`. -/
def isTwoSidedCell (cert : CellCertificate) : Bool :=
  match cert.lowerEnd, cert.upperEnd with
  | some loN, some hiN => decide (loN < hiN)
  | none, some _ => false
  | some _, none => false
  | none, none => false

/-- Whether `cert` has valid interval endpoints (`(-∞, hi]`, `[lo, +∞)`, or `[lo, hi]` with `lo < hi`). -/
def shapeEndsOkCell (cert : CellCertificate) : Bool :=
  match cert.lowerEnd, cert.upperEnd with
  | some loN, some hiN => decide (loN < hiN)
  | none, some _ => true
  | some _, none => true
  | none, none => false

theorem checkCellInt_eq (m1 m2 : ModelSpec) (lam1 tNum tDen : Int) (scaleBits : Nat)
    (cert : CellCertificate) :
    checkCellInt m1 m2 lam1 tNum tDen scaleBits cert =
      (if !shapeEndsOkCell cert then
        false
      else
        let isTwoSided := isTwoSidedCell cert
        let m := if isTwoSided then m2 else m1
        let n0 := m.vectors.length
        let n1 := if isTwoSided then 4 else 2
        let cols0Ok := cert.gramFactorCols.all fun c => decide (c.length ≤ n0)
        let cols1Ok := cert.ritzFactorCols.all fun c => decide (c.length ≤ n1)
        let eqLenOk := decide (cert.eqMultipliers.length = m.equations.length)
        let nuOk := decide (0 ≤ cert.lowerMultiplier) && decide (0 ≤ cert.upperMultiplier)
        if !(cols0Ok && cols1Ok && eqLenOk && nuOk) then
          false
        else
          let D := cellDenom
          let S := 4 * D * D * tDen * lam1
          let scale : Int := Int.ofNat (1 <<< scaleBits)
          let ritz := scaledRitzMatrix m lam1 tNum tDen cert.lowerEnd cert.upperEnd
          let ritzValid := ritz.all (fun row => row.all allFormKeysValid)
          let cols0 := cert.gramFactorCols.map (padCol n0)
          let cols1 := cert.ritzFactorCols.map (padCol n1)
          let M0raw := sumOuterCols n0 cols0
          let M0scaled := scaleAndShiftDiagAux S cert.gramDiagShift 0 M0raw
          let M1 := sumOuterCols n1 cols1
          let t0 : MomentAccum := MomentAccum.empty
          let t1 := t0.addWeightedKeysMatrix M0scaled m.gramKeys
          let t2 := t1.addWeightedMatrix M1 ritz
          let t3 :=
            match cert.lowerEnd with
            | some loN =>
              let fLo := scaledLowerIneq m lam1 tDen loN
              if allFormKeysValid fLo then t2.addForm (scale * cert.lowerMultiplier) fLo else t2
            | none => t2
          let ineqLoValid :=
            match cert.lowerEnd with
            | some loN => allFormKeysValid (scaledLowerIneq m lam1 tDen loN)
            | none => true
          let t4 :=
            match cert.upperEnd with
            | some hiN =>
              let fHi := scaledUpperIneq m lam1 tDen hiN
              if allFormKeysValid fHi then t3.addForm (scale * cert.upperMultiplier) fHi else t3
            | none => t3
          let ineqHiValid :=
            match cert.upperEnd with
            | some hiN => allFormKeysValid (scaledUpperIneq m lam1 tDen hiN)
            | none => true
          let eqWeights := scaleIntRow (S * scale) cert.eqMultipliers
          let t5 := t4.addWeightedForms eqWeights m.equations
          let initBudget2 := List.replicate n0 (2 * S * cert.gramDiagShift)
          let (remFinal, budget2Final) := drainTriples m.upperTriples t5 initBudget2
          let diagDomOk := budget2Final.all (fun b => decide (0 ≤ b))
          let c0 := remFinal.constVal
          let constNeg := decide (c0 < 0)
          let restZero := remFinal.allMomentsZero
          ritzValid && ineqLoValid && ineqHiValid && diagDomOk && constNeg && restZero) := by
  rcases cert with ⟨lo, hi, _, _, _, _, _, _⟩
  cases lo <;> cases hi <;> rfl

/-- Soundness of a single cell certificate: `checkCellInt ... cert = true` refutes `κ ∈ cert` under
`λ₂ ≥ (tNum / tDen) * λ₁`. -/
theorem checkCellInt_sound {kind : ProblemKind} {lam1 tNum tDen : Int} {scaleBits : Nat} {lam2 : ℝ}
    (hm : PlanarNormalFormMoments kind lam1 lam2)
    (hlam1 : 0 < lam1) (htDen : 0 < tDen) (ht : tDen < tNum)
    (hlam2 : ((tNum : ℝ) / (tDen : ℝ)) * (lam1 : ℝ) ≤ lam2)
    (hm1 : checkModelValid (buildModel kind lam1 1) = true)
    (hm2 : checkModelValid (buildModel kind lam1 2) = true)
    (cert : CellCertificate)
    (hcert : checkCellInt (buildModel kind lam1 1) (buildModel kind lam1 2)
      lam1 tNum tDen scaleBits cert = true)
    (hin : inCell (evalForm (evalKey hm.mom) (bForm kind (timesPoly r2Poly uExpr) uExpr)) cert) :
    False := by
  set m1 := buildModel kind lam1 1
  set m2 := buildModel kind lam1 2
  rw [checkCellInt_eq] at hcert
  dsimp only at hcert
  set isTwoSided := isTwoSidedCell cert
  set shapeEndsOk := shapeEndsOkCell cert
  have hshape : shapeEndsOk = true := by
    cases h : shapeEndsOk
    · rw [h] at hcert; simp at hcert
    · rfl
  rw [hshape] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  set m := if isTwoSided = true then m2 else m1
  set n0 := m.vectors.length
  set n1 := if isTwoSided = true then 4 else 2
  set dimsCond :=
    (cert.gramFactorCols.all fun c => decide (c.length ≤ n0)) &&
    (cert.ritzFactorCols.all fun c => decide (c.length ≤ n1)) &&
    decide (cert.eqMultipliers.length = m.equations.length) &&
    (decide (0 ≤ cert.lowerMultiplier) && decide (0 ≤ cert.upperMultiplier))
  have hdims : dimsCond = true := by
    cases h : dimsCond
    · rw [h] at hcert; simp at hcert
    · rfl
  rw [hdims] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  dsimp only [dimsCond] at hdims
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdims hcert
  rcases hdims with ⟨⟨⟨hcols0, hcols1⟩, heqLen⟩, hnuLo, hnuHi⟩
  rcases hcert with ⟨⟨⟨⟨⟨hritzVal, hineqLoVal⟩, hineqHiVal⟩, hdiagDom⟩, hconstNeg⟩, hrestZero⟩
  have hmVal : checkModelValid m = true := by
    dsimp only [m]
    cases isTwoSided
    · exact hm1
    · exact hm2
  simp only [checkModelValid, Bool.and_eq_true, decide_eq_true_eq] at hmVal
  rcases hmVal with ⟨⟨⟨⟨⟨_, hgramAll⟩, htriplesVal⟩, heqVal⟩, _⟩, _⟩
  have hgramKeysVal : m.gramKeys.all (fun row => row.all validKey) = true := by
    rw [List.all_eq_true] at hgramAll ⊢
    intro row hmem
    have h := hgramAll row hmem
    simp only [Bool.and_eq_true] at h
    exact h.2
  let v := evalKey hm.mom

  let D := cellDenom
  let S : Int := 4 * D * D * tDen * lam1
  let scale : Int := Int.ofNat (1 <<< scaleBits)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by
    have : (0 : Int) < S := by dsimp only [S, D, cellDenom]; nlinarith
    exact_mod_cast this
  have hscale_nonneg : (0 : ℝ) ≤ (scale : ℝ) := by
    have : (0 : Int) ≤ scale := Int.natCast_nonneg (1 <<< scaleBits)
    exact_mod_cast this
  -- Gram matrix properties
  have hgramEq : m.gramKeys = (m.vectors.map fun ((a1, b1), β1) =>
      m.vectors.map fun ((a2, b2), β2) => mkMomentKey (a1 + a2) (b1 + b2) β1 β2) := by
    dsimp only [m]; split_ifs <;> rfl
  let G := m.gramKeys.map (fun r => r.map v)
  let gs := m.vectors.map fun ((a, b), β) => hm.mom (a + a) (b + b) β β
  have hGmap : G = (m.vectors.map fun ((a1, b1), β1) =>
      m.vectors.map fun ((a2, b2), β2) =>
        evalKey hm.mom (mkMomentKey (a1 + a2) (b1 + b2) β1 β2)) := by
    dsimp only [G, v]; rw [hgramEq]; simp [List.map_map]
  obtain ⟨hGshape, hGdiag, hgs_nonneg, hGquad⟩ := gram_real_properties hm m.vectors
  rw [← hGmap] at hGshape hGdiag hGquad
  let cols0 := cert.gramFactorCols.map (padCol n0)
  have hcols0_prop : ∀ col ∈ cols0, col.length = n0 ∧ 0 ≤ quadEvalInt G col := by
    intro col hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨suf, hsuf_mem, rfl⟩
    rw [List.all_eq_true] at hcols0
    have hlen_le : suf.length ≤ n0 := of_decide_eq_true (hcols0 suf hsuf_mem)
    have hlen_eq : (padCol n0 suf).length = n0 := length_padCol n0 suf hlen_le
    exact ⟨hlen_eq, hGquad _ hlen_eq⟩
  obtain ⟨hM0shape, hM0nonneg⟩ := sumOuterCols_shape_and_nonneg n0 G hGshape cols0 hcols0_prop
  let M0raw := sumOuterCols n0 cols0
  let M0scaled := scaleAndShiftDiagAux S cert.gramDiagShift 0 M0raw
  have hM0scaled_eval :
      evalWeightMatrix G M0scaled =
        (S : ℝ) * evalWeightMatrix G M0raw +
          (1 / 2 : ℝ) * dotRealInt gs (List.replicate n0 (2 * S * cert.gramDiagShift)) := by
    dsimp only [gs]
    rw [← hGdiag]
    exact evalWeightMatrix_scaleAndShiftDiagAux S cert.gramDiagShift n0 0 n0 G M0raw
      (Nat.zero_add n0) hGshape hM0shape
  -- Scaled Ritz matrix properties
  let ritz := scaledRitzMatrix m lam1 tNum tDen cert.lowerEnd cert.upperEnd
  let R := ritz.map (fun r => r.map (evalForm v))
  have hRprop : isMatrixShape n1 n1 R ∧ ∀ col : List Int, col.length = n1 → 0 ≤ quadEvalInt R col := by
    cases hlo : cert.lowerEnd with
    | none =>
      cases hhi : cert.upperEnd with
      | none => simp [shapeEndsOk, shapeEndsOkCell, hlo, hhi] at hshape
      | some hiN =>
        have htwoF : isTwoSided = false := by simp [isTwoSided, isTwoSidedCell, hlo, hhi]
        have hm_eq : m = m1 := by simp [m, htwoF]
        have hn1_eq : n1 = 2 := by simp [n1, htwoF]
        dsimp only [R, ritz]; rw [hm_eq, hn1_eq, hlo, hhi]
        exact scaledRitz_oneSided_shape_and_nonneg hm hlam1 htDen hlam2 none (some hiN)
          (Or.inl ⟨rfl, rfl⟩)
    | some loN =>
      cases hhi : cert.upperEnd with
      | none =>
        have htwoF : isTwoSided = false := by simp [isTwoSided, isTwoSidedCell, hlo, hhi]
        have hm_eq : m = m1 := by simp [m, htwoF]
        have hn1_eq : n1 = 2 := by simp [n1, htwoF]
        dsimp only [R, ritz]; rw [hm_eq, hn1_eq, hlo, hhi]
        exact scaledRitz_oneSided_shape_and_nonneg hm hlam1 htDen hlam2 (some loN) none
          (Or.inr ⟨rfl, rfl⟩)
      | some hiN =>
        simp only [shapeEndsOk, shapeEndsOkCell, hlo, hhi, decide_eq_true_eq] at hshape
        have htwoT : isTwoSided = true := by simp [isTwoSided, isTwoSidedCell, hlo, hhi, hshape]
        have hm_eq : m = m2 := by simp [m, htwoT]
        have hn1_eq : n1 = 4 := by simp [n1, htwoT]
        dsimp only [R, ritz]; rw [hm_eq, hn1_eq, hlo, hhi]
        exact scaledRitz_twoSided_shape_and_nonneg hm hlam1 htDen ht hlam2 loN hiN
          (hin.1 loN hlo) (hin.2 hiN hhi)
  let cols1 := cert.ritzFactorCols.map (padCol n1)
  have hcols1_prop : ∀ col ∈ cols1, col.length = n1 ∧ 0 ≤ quadEvalInt R col := by
    intro col hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨suf, hsuf_mem, rfl⟩
    rw [List.all_eq_true] at hcols1
    have hlen_le : suf.length ≤ n1 := of_decide_eq_true (hcols1 suf hsuf_mem)
    have hlen_eq : (padCol n1 suf).length = n1 := length_padCol n1 suf hlen_le
    exact ⟨hlen_eq, hRprop.2 _ hlen_eq⟩
  obtain ⟨_, hM1nonneg⟩ := sumOuterCols_shape_and_nonneg n1 R hRprop.1 cols1 hcols1_prop
  let M1 := sumOuterCols n1 cols1
  -- Accumulate t1..t5 and evaluate
  let t1 := MomentAccum.empty.addWeightedKeysMatrix M0scaled m.gramKeys
  have ht1 : evalAccum v t1 = evalWeightMatrix G M0scaled := by
    dsimp only [t1, G]
    rw [evalAccum_addWeightedKeysMatrix v MomentAccum.empty M0scaled m.gramKeys hgramKeysVal,
      evalAccum_empty, zero_add]
  let t2 := t1.addWeightedMatrix M1 ritz
  have ht2 : evalAccum v t2 = evalAccum v t1 + evalWeightMatrix R M1 := by
    dsimp only [t2, R]
    exact evalAccum_addWeightedMatrix v t1 M1 ritz hritzVal
  let t3 :=
    match cert.lowerEnd with
    | some loN =>
      let fLo := scaledLowerIneq m lam1 tDen loN
      if allFormKeysValid fLo then t2.addForm (scale * cert.lowerMultiplier) fLo else t2
    | none => t2
  have hkappa_eq : m.kappaForm = bForm kind (timesPoly r2Poly uExpr) uExpr := by
    dsimp only [m]; split_ifs <;> rfl
  have ht3 : evalAccum v t2 ≤ evalAccum v t3 := by
    dsimp only [t3]
    cases hlo : cert.lowerEnd with
    | none => exact le_refl _
    | some loN =>
      have hvLo : allFormKeysValid (scaledLowerIneq m lam1 tDen loN) = true := by
        simpa [hlo] using hineqLoVal
      simp only [hvLo, ↓reduceIte, evalAccum_addForm v t2 _ _ hvLo]
      have hfLo_nonneg : 0 ≤ evalForm v (scaledLowerIneq m lam1 tDen loN) := by
        dsimp only [scaledLowerIneq]
        rw [evalForm_formInsert, evalForm_formScale, hkappa_eq]
        have hκ_lo := hin.1 loN hlo
        have hv1 : v .one = 1 := rfl
        rw [hv1]
        have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
        have hlam1R : (0 : ℝ) < (lam1 : ℝ) := by exact_mod_cast hlam1
        have hfac : (0 : ℝ) ≤ 800 * (tDen : ℝ) * (lam1 : ℝ) := by positivity
        have hsub : (0 : ℝ) ≤
            200 * evalForm (evalKey hm.mom) (bForm kind (timesPoly r2Poly uExpr) uExpr) - (loN : ℝ) := by
          linarith [hκ_lo]
        dsimp only [cellDenom, v]
        push_cast
        calc (0 : ℝ)
            ≤ (800 * (tDen : ℝ) * (lam1 : ℝ)) *
                (200 * evalForm (evalKey hm.mom) (bForm kind (timesPoly r2Poly uExpr) uExpr) - (loN : ℝ)) :=
              mul_nonneg hfac hsub
          _ = _ := by ring
      have hmult_nonneg : (0 : ℝ) ≤ ((scale * cert.lowerMultiplier : Int) : ℝ) := by
        rw [Int.cast_mul]
        have hnu : (0 : ℝ) ≤ (cert.lowerMultiplier : ℝ) := by exact_mod_cast hnuLo
        exact mul_nonneg hscale_nonneg hnu
      exact le_add_of_nonneg_right (mul_nonneg hmult_nonneg hfLo_nonneg)
  let t4 :=
    match cert.upperEnd with
    | some hiN =>
      let fHi := scaledUpperIneq m lam1 tDen hiN
      if allFormKeysValid fHi then t3.addForm (scale * cert.upperMultiplier) fHi else t3
    | none => t3
  have ht4 : evalAccum v t3 ≤ evalAccum v t4 := by
    dsimp only [t4]
    cases hhi : cert.upperEnd with
    | none => exact le_refl _
    | some hiN =>
      have hvHi : allFormKeysValid (scaledUpperIneq m lam1 tDen hiN) = true := by
        simpa [hhi] using hineqHiVal
      simp only [hvHi, ↓reduceIte, evalAccum_addForm v t3 _ _ hvHi]
      have hfHi_nonneg : 0 ≤ evalForm v (scaledUpperIneq m lam1 tDen hiN) := by
        dsimp only [scaledUpperIneq]
        rw [evalForm_formInsert, evalForm_formScale, hkappa_eq]
        have hκ_hi := hin.2 hiN hhi
        have hv1 : v .one = 1 := rfl
        rw [hv1]
        have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
        have hlam1R : (0 : ℝ) < (lam1 : ℝ) := by exact_mod_cast hlam1
        have hfac : (0 : ℝ) ≤ 800 * (tDen : ℝ) * (lam1 : ℝ) := by positivity
        have hsub : (0 : ℝ) ≤
            (hiN : ℝ) - 200 * evalForm (evalKey hm.mom) (bForm kind (timesPoly r2Poly uExpr) uExpr) := by
          linarith [hκ_hi]
        dsimp only [cellDenom, v]
        push_cast
        calc (0 : ℝ)
            ≤ (800 * (tDen : ℝ) * (lam1 : ℝ)) *
                ((hiN : ℝ) - 200 * evalForm (evalKey hm.mom) (bForm kind (timesPoly r2Poly uExpr) uExpr)) :=
              mul_nonneg hfac hsub
          _ = _ := by ring
      have hmult_nonneg : (0 : ℝ) ≤ ((scale * cert.upperMultiplier : Int) : ℝ) := by
        rw [Int.cast_mul]
        have hnu : (0 : ℝ) ≤ (cert.upperMultiplier : ℝ) := by exact_mod_cast hnuHi
        exact mul_nonneg hscale_nonneg hnu
      exact le_add_of_nonneg_right (mul_nonneg hmult_nonneg hfHi_nonneg)
  let eqWeights := scaleIntRow (S * scale) cert.eqMultipliers
  let t5 := t4.addWeightedForms eqWeights m.equations
  have heq_zero : dotRealInt (m.equations.map (evalForm v)) eqWeights = 0 := by
    apply dotRealInt_all_zero
    intro e he
    rw [List.mem_map] at he
    rcases he with ⟨eqF, heqF, rfl⟩
    dsimp only [m] at heqF
    split_ifs at heqF
    · exact model_equations_eval_zero hm 2 eqF heqF
    · exact model_equations_eval_zero hm 1 eqF heqF
  have ht5 : evalAccum v t5 = evalAccum v t4 := by
    dsimp only [t5]
    rw [evalAccum_addWeightedForms v t4 eqWeights m.equations heqVal, heq_zero, add_zero]
  let initBudget2 := List.replicate n0 (2 * S * cert.gramDiagShift)
  have ht5_inv : 0 ≤ evalAccum v t5 - (1 / 2 : ℝ) * dotRealInt gs initBudget2 := by
    have hbase : evalAccum v t2 - (1 / 2 : ℝ) * dotRealInt gs initBudget2 =
        (S : ℝ) * evalWeightMatrix G M0raw + evalWeightMatrix R M1 := by
      rw [ht2, ht1, hM0scaled_eval]
      ring
    have hpos0 : 0 ≤ (S : ℝ) * evalWeightMatrix G M0raw :=
      mul_nonneg (le_of_lt hS_pos) hM0nonneg
    linarith
  have hbud_len : gs.length = initBudget2.length := by
    simp [gs, initBudget2, n0]
  have hdrain := drainTriples_sound hm m.vectors m.upperTriples t5 initBudget2 htriplesVal hbud_len
  let res := drainTriples m.upperTriples t5 initBudget2
  have hres_inv : 0 ≤ evalAccum v res.1 - (1 / 2 : ℝ) * dotRealInt gs res.2 :=
    le_trans ht5_inv hdrain
  have hdiag_nonneg : 0 ≤ dotRealInt gs res.2 :=
    dotRealInt_nonneg gs res.2 hgs_nonneg hdiagDom
  have hrem_nonneg : 0 ≤ evalAccum v res.1 := by linarith
  have hrem_eq : evalAccum v res.1 = (res.1.constVal : ℝ) :=
    evalAccum_of_allMomentsZero v rfl res.1 hrestZero
  have hrem_lt : (res.1.constVal : ℝ) < 0 := by exact_mod_cast hconstNeg
  linarith


/-- Complete soundness of `checkAllCellsInt`: if the pure-integer certificate suite passes, every
normalized real moment source satisfies `λ₂ < (tNum / tDen) * λ₁`. -/
theorem checkAllCellsInt_sound {kind : ProblemKind} {lam1 tNum tDen : Int} {scaleBits : Nat}
    {lam2 : ℝ} (hm : PlanarNormalFormMoments kind lam1 lam2)
    (hlam1 : 0 < lam1) (htDen : 0 < tDen) (ht : tDen < tNum)
    (certs : List CellCertificate)
    (hvalid : checkAllCellsInt kind lam1 tNum tDen scaleBits certs = true) :
    lam2 < ((tNum : ℝ) / (tDen : ℝ)) * (lam1 : ℝ) := by
  by_contra hge
  push Not at hge
  unfold checkAllCellsInt at hvalid
  simp only [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨hm1, hm2⟩, hcov⟩, hall⟩
  let κ := evalForm (evalKey hm.mom) (bForm kind (timesPoly r2Poly uExpr) uExpr)
  obtain ⟨cert, hmem, hin⟩ := checkCoverInt_sound κ certs hcov
  rw [List.all_eq_true] at hall
  have hcert := hall cert hmem
  exact checkCellInt_sound hm hlam1 htDen ht hge hm1 hm2 cert hcert hin

end TruthMines.BucklingPlateRatio
