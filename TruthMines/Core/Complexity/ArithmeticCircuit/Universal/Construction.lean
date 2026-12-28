module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Accumulation

/-!
# Universal polynomial circuits

The degree-by-degree construction uses one shared native circuit table.
Constant components are independent parameters, degree-one components are
linear forms, and a component of degree k > 1 is a linear combination of
products of components of strictly smaller positive complementary degrees.
The graph depends only on the size, degree and variable budgets.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Universal

open MvPolynomial
open scoped BigOperators Classical

universe u v
variable (K : Type*) [CommRing K]
variable (V : Type u) (J : Type v) [Fintype V] [Fintype J] (d : ℕ)

/-- Parameters for constant slices, linear slices, and weighted product slices. -/
abbrev Parameters (V : Type u) (J : Type v) (d : ℕ) :=
  J ⊕ ((J × V) ⊕ (Fin (d + 1) × J × Fin (d + 1) × J × J))

abbrev Vars (V : Type u) (J : Type v) (d : ℕ) := V ⊕ Parameters V J d

abbrev Slots (J : Type v) (d : ℕ) := J × Fin (d + 1)

abbrev Inputs (V : Type u) (J : Type v) (d : ℕ) :=
  Vars V J d ⊕ Slots J d

abbrev Terms (J : Type v) (d : ℕ) := Fin (d + 1) × J × J

def constVar (i : J) : Vars V J d := .inr (.inl i)

def linearVar (i : J) (x : V) : Vars V J d :=
  .inr (.inr (.inl (i, x)))

def productVar (k : Fin (d + 1)) (i : J) (t : Terms J d) : Vars V J d :=
  .inr (.inr (.inr (k, i, t)))

/-- The complement remains within the original degree budget even outside
the positive-split range. The summand is used only inside that range. -/
def complementDegree (k a : Fin (d + 1)) : Fin (d + 1) :=
  ⟨k.val - a.val, (Nat.sub_le _ _).trans_lt k.isLt⟩

def validSplit (k a : Fin (d + 1)) : Prop := 0 < a.val ∧ a.val < k.val

instance (k a : Fin (d + 1)) : Decidable (validSplit d k a) :=
  inferInstanceAs (Decidable (0 < a.val ∧ a.val < k.val))

private theorem eval_addFold {W : Type*} (n : ℕ) (f : Fin n → W) :
    (foldInputs (K := K) .add 0 n f).eval = ∑ j, X (f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [eval_foldInputs_succ, GateOp.applyPoly, ih, Fin.sum_univ_castSucc]

private theorem eval_mulFold {W : Type*} (n : ℕ) (f : Fin n → W) :
    (foldInputs (K := K) .mul 1 n f).eval = ∏ j, X (f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [eval_foldInputs_succ, GateOp.applyPoly, ih, Fin.prod_univ_castSucc]

namespace Internal

noncomputable def sumInputs (I : Type*) [Fintype I] :
    ArithmeticCircuit K I :=
  foldInputs .add 0 (Fintype.card I) (Fintype.equivFin I).symm

private theorem sumInputs_eval (I : Type*) [Fintype I] :
    (sumInputs K I).eval = ∑ i, (X i : MvPolynomial I K) := by
  rw [sumInputs, eval_addFold]
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun _ => rfl)

private theorem sumInputs_size (I : Type*) [Fintype I] :
    (sumInputs K I).size = Fintype.card I := by simp [sumInputs]

noncomputable def linearCircuit (i : J) :
    ArithmeticCircuit K (Inputs V J d) :=
  let e := Fintype.equivFin V
  mulAddInputs (Fintype.card V)
    (fun x => .inl (.inl (linearVar V J d i (e.symm x))))
    (fun x => .inl (.inl (e.symm x)))

omit [Fintype J] in
private theorem linearCircuit_eval (i : J) :
    (linearCircuit K V J d i).eval =
      ∑ x : V, X (.inl (linearVar V J d i x)) * X (.inl (.inl x)) := by
  rw [linearCircuit, eval_mulAddInputs]
  exact Fintype.sum_equiv (Fintype.equivFin V).symm _ _ (fun _ => rfl)

omit [Fintype J] in
private theorem linearCircuit_size (i : J) :
    (linearCircuit K V J d i).size = 2 * Fintype.card V := by
  simp [linearCircuit]

noncomputable def termCircuit (k : Fin (d + 1)) (i : J) (t : Terms J d) :
    ArithmeticCircuit K (Inputs V J d) :=
  if validSplit d k t.1 then
    foldInputs .mul 1 3
      ![Sum.inl (productVar V J d k i t), Sum.inr (t.2.1, t.1),
        Sum.inr (t.2.2, complementDegree d k t.1)]
  else ⟨0, .nil, .inr (.inl 0)⟩

omit [Fintype V] [Fintype J] in
private theorem termCircuit_eval (k : Fin (d + 1)) (i : J) (t : Terms J d) :
    (termCircuit K V J d k i t).eval =
      if validSplit d k t.1 then
        X (.inl (productVar V J d k i t)) * X (.inr (t.2.1, t.1)) *
          X (.inr (t.2.2, complementDegree d k t.1))
      else 0 := by
  unfold termCircuit
  split
  · rw [eval_mulFold, Fin.prod_univ_three]
    rfl
  · simp [ArithmeticCircuit.eval]

omit [Fintype V] [Fintype J] in
private theorem termCircuit_size (k : Fin (d + 1)) (i : J) (t : Terms J d) :
    (termCircuit K V J d k i t).size ≤ 3 := by
  unfold termCircuit
  split <;> simp

noncomputable def productCircuit (k : Fin (d + 1)) (i : J) :
    ArithmeticCircuit K (Inputs V J d) :=
  let parts := (MultiCircuit.piConst
    (fun t : Terms J d => (termCircuit K V J d k i t).toMulti)).reindexOut
      (fun t : Terms J d => (t, ()))
  (parts.splice (sumInputs K (Terms J d)).toMulti).toSingle ()

omit [Fintype V] in
private theorem productCircuit_eval (k : Fin (d + 1)) (i : J) :
    (productCircuit K V J d k i).eval = ∑ t : Terms J d,
      if validSplit d k t.1 then
        X (.inl (productVar V J d k i t)) * X (.inr (t.2.1, t.1)) *
          X (.inr (t.2.2, complementDegree d k t.1))
      else 0 := by
  simp only [productCircuit, MultiCircuit.eval_toSingle, MultiCircuit.eval_splice,
    ArithmeticCircuit.eval_toMulti, sumInputs_eval, map_sum, bind₁_X_right,
    MultiCircuit.eval_reindexOut, MultiCircuit.eval_piConst, termCircuit_eval]

omit [Fintype V] in
private theorem productCircuit_size (k : Fin (d + 1)) (i : J) :
    (productCircuit K V J d k i).size ≤ 4 * Fintype.card (Terms J d) := by
  simp only [productCircuit, MultiCircuit.size_toSingle, MultiCircuit.size_splice,
    MultiCircuit.size_reindexOut, MultiCircuit.size_piConst,
    ArithmeticCircuit.size_toMulti, sumInputs_size]
  have h : (∑ t : Terms J d, (termCircuit K V J d k i t).size) ≤
      ∑ _ : Terms J d, 3 := Finset.sum_le_sum fun t _ => termCircuit_size K V J d k i t
  rw [Finset.sum_const_nat (m := 3) (fun _ _ => rfl), Finset.card_univ] at h
  omega

noncomputable def slotCircuit (k : Fin (d + 1)) (o : Slots J d) :
    ArithmeticCircuit K (Inputs V J d) :=
  if o.2 = k then
    if k.val = 1 then linearCircuit K V J d o.1 else productCircuit K V J d k o.1
  else ⟨0, .nil, .inl (.inr o)⟩

noncomputable def stageKernel (k : Fin (d + 1)) :
    MultiCircuit K (Inputs V J d) (Slots J d) :=
  (MultiCircuit.piConst (fun o => (slotCircuit K V J d k o).toMulti)).reindexOut
    (fun o => (o, ()))

private theorem stageKernel_size (k : Fin (d + 1)) :
    (stageKernel K V J d k).size ≤ Fintype.card (Slots J d) *
      (2 * Fintype.card V + 4 * Fintype.card (Terms J d)) := by
  simp only [stageKernel, MultiCircuit.size_reindexOut, MultiCircuit.size_piConst,
    ArithmeticCircuit.size_toMulti]
  calc
    _ ≤ ∑ _ : Slots J d, (2 * Fintype.card V + 4 * Fintype.card (Terms J d)) := by
      apply Finset.sum_le_sum
      intro o _
      unfold slotCircuit
      split
      · split
        · rw [linearCircuit_size]; omega
        · exact (productCircuit_size K V J d k o.1).trans (Nat.le_add_left _ _)
      · simp
    _ = _ := by simp

end Internal

open Internal

/-- Zero-gate initial table with all constant slices present. -/
noncomputable def initialTable : MultiCircuit K (Vars V J d) (Slots J d) :=
  MultiCircuit.ofLeaves fun o =>
    if o.2.val = 0 then .inl (constVar V J d o.1) else .inr 0

omit [Fintype V] [Fintype J] in
@[simp] theorem initialTable_size :
    (initialTable K V J d).size = 0 := by simp [initialTable]

omit [Fintype V] [Fintype J] in
@[simp] theorem initialTable_eval (o : Slots J d) :
    (initialTable K V J d).eval o =
      if o.2.val = 0 then X (constVar V J d o.1) else 0 := by
  simp only [initialTable, MultiCircuit.eval_ofLeaves]
  split <;> simp

/-- Advance the common table without re-evaluating its existing gates. -/
noncomputable def stepTable (T : MultiCircuit K (Vars V J d) (Slots J d))
    (k : Fin (d + 1)) : MultiCircuit K (Vars V J d) (Slots J d) :=
  ((MultiCircuit.ofLeaves (fun x : Vars V J d => .inl x)).pair T).splice
    (stageKernel K V J d k)

theorem stepTable_size (T : MultiCircuit K (Vars V J d) (Slots J d)) (k : Fin (d + 1)) :
    (stepTable K V J d T k).size ≤ T.size + Fintype.card (Slots J d) *
      (2 * Fintype.card V + 4 * Fintype.card (Terms J d)) := by
  simp only [stepTable, MultiCircuit.size_splice, MultiCircuit.size_pair,
    MultiCircuit.size_ofLeaves, zero_add]
  exact Nat.add_le_add_left (stageKernel_size K V J d k) _

theorem stepTable_eval (T : MultiCircuit K (Vars V J d) (Slots J d))
    (k : Fin (d + 1)) (o : Slots J d) :
    (stepTable K V J d T k).eval o =
      if o.2 = k then
        if k.val = 1 then
          ∑ x : V, X (linearVar V J d o.1 x) * X (.inl x)
        else ∑ t : Terms J d,
          if validSplit d k t.1 then
            X (productVar V J d k o.1 t) * T.eval (t.2.1, t.1) *
              T.eval (t.2.2, complementDegree d k t.1)
          else 0
      else T.eval o := by
  simp only [stepTable, MultiCircuit.eval_splice, stageKernel, MultiCircuit.eval_reindexOut,
    MultiCircuit.eval_piConst, ArithmeticCircuit.eval_toMulti, slotCircuit]
  split
  · split
    · simp only [linearCircuit_eval, map_sum, map_mul, bind₁_X_right,
        MultiCircuit.eval_pair_inl, MultiCircuit.eval_ofLeaves, Sum.elim_inl]
    · rw [productCircuit_eval, map_sum]
      apply Finset.sum_congr rfl
      intro t _
      split <;> simp [MultiCircuit.eval_pair_inl, MultiCircuit.eval_pair_inr]
  · simp [ArithmeticCircuit.eval]

/-- The recursive table through level k, capped at the prescribed degree. -/
noncomputable def table : ℕ → MultiCircuit K (Vars V J d) (Slots J d)
  | 0 => initialTable K V J d
  | k + 1 =>
      if h : k + 1 ≤ d then
        stepTable K V J d (table k) ⟨k + 1, by omega⟩
      else table k

theorem table_size (k : ℕ) :
    (table K V J d k).size ≤ k * (Fintype.card (Slots J d) *
      (2 * Fintype.card V + 4 * Fintype.card (Terms J d))) := by
  induction k with
  | zero => simp [table]
  | succ k ih =>
      rw [table]
      split
      · let M := Fintype.card (Slots J d) *
            (2 * Fintype.card V + 4 * Fintype.card (Terms J d))
        calc
          _ ≤ (table K V J d k).size + M := stepTable_size K V J d _ _
          _ ≤ k * M + M := Nat.add_le_add_right ih _
          _ = (k+1) * M := (Nat.succ_mul _ _).symm
      · exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- Read the designated output's polynomial by adding its homogeneous slices. -/
noncomputable def circuit (i : J) : ArithmeticCircuit K (Vars V J d) :=
  let T := (table K V J d d).reindexOut (fun k : Fin (d + 1) => (i, k))
  (T.splice (sumInputs K (Fin (d + 1))).toMulti).toSingle ()

theorem circuit_eval (i : J) :
    (circuit K V J d i).eval = ∑ k : Fin (d + 1), (table K V J d d).eval (i, k) := by
  simp only [circuit, MultiCircuit.eval_toSingle, MultiCircuit.eval_splice,
    ArithmeticCircuit.eval_toMulti, sumInputs_eval, map_sum, bind₁_X_right,
    MultiCircuit.eval_reindexOut]

theorem circuit_size (i : J) :
    (circuit K V J d i).size ≤ d * (Fintype.card (Slots J d) *
      (2 * Fintype.card V + 4 * Fintype.card (Terms J d))) + (d + 1) := by
  simp only [circuit, MultiCircuit.size_toSingle, MultiCircuit.size_splice,
    MultiCircuit.size_reindexOut, ArithmeticCircuit.size_toMulti, sumInputs_size,
    Fintype.card_fin]
  exact Nat.add_le_add_right (table_size K V J d d) _

end TruthMines.Core.Complexity.DivisionFree.Universal
