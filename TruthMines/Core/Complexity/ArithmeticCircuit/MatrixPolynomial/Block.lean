module

public import TruthMines.Core.Complexity.ArithmeticCircuit.MatrixPolynomial.Grouped

/-!
# Matrix scale-and-add blocks on the existing arithmetic DAG

The scale-and-add gate template is exactly `mulAddInputs`. Its coefficient
and power inputs are spliced onto their existing numerical ports. The former
are literal scalars or already supplied scalar coefficient inputs, never
outputs of uncharged matrix computations.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer

open scoped BigOperators

variable {n k s : ℕ}

abbrev BlockInputs (n k : ℕ) := Fin n ⊕ Fin k

def blockEnv (pw : Fin k → WireRef ℝ (Inputs n) s)
    (x : BlockInputs n k) : WireRef ℝ (Inputs n) s :=
  x.elim (fun i => .inl (some i)) pw

def blockAtom (k : ℕ) (c : Fin n ⊕ ℝ) : BlockInputs n k ⊕ ℝ :=
  c.map Sum.inl id

private theorem splice_lift_source {D : CircuitDag ℝ (Inputs n) s}
    (e : BlockInputs n k → WireRef ℝ (Inputs n) s)
    {t : ℕ} (C : CircuitDag ℝ (BlockInputs n k) t) (i : Fin n) :
    (spliceDag D e C).ext.lift (.inl (some i)) = .inl (some i) := by
  induction C with
  | nil => rfl
  | snoc C op l r ih =>
    change WireRef.weaken ((spliceDag D e C).ext.lift (.inl (some i))) = _
    rw [ih]
    rfl

private theorem mapped_scalar (D : CircuitDag ℝ (Inputs n) s)
    (pw : Fin k → WireRef ℝ (Inputs n) s)
    {t : ℕ} (C : CircuitDag ℝ (BlockInputs n k) t)
    (a : Fin n ⊕ ℝ) :
    scalarOperand ((spliceDag D (blockEnv pw) C).mapWire (WireRef.ofAtom (blockAtom k a))) =
      true := by
  cases a with
  | inl i =>
    have h : (spliceDag D (blockEnv pw) C).mapWire (.inl (.inl i)) =
        (spliceDag D (blockEnv pw) C).ext.lift (.inl (some i)) := by
      cases C <;> rfl
    change scalarOperand ((spliceDag D (blockEnv pw) C).mapWire (.inl (.inl i))) = _
    rw [h, splice_lift_source]
    rfl
  | inr c => cases C <;> rfl

private theorem splice_mulAdd_products (D : CircuitDag ℝ (Inputs n) s)
    (pw : Fin k → WireRef ℝ (Inputs n) s) :
    ∀ (t : ℕ) (a : Fin t → Fin n ⊕ ℝ) (f : Fin t → Fin k),
    matrixProducts (spliceDag D (blockEnv pw)
      (mulAddInputs t (blockAtom k ∘ a) (Sum.inr ∘ f)).dag).ext.dag =
      matrixProducts D
  | 0, _, _ => rfl
  | t + 1, a, f => by
    let C := mulAddInputs t (blockAtom k ∘ a ∘ Fin.castSucc) (Sum.inr ∘ f ∘ Fin.castSucc)
    let S := spliceDag D (blockEnv pw) C.dag
    let x : WireRef ℝ (BlockInputs n k) C.size :=
      WireRef.ofAtom (blockAtom k (a (Fin.last t)))
    let y : WireRef ℝ (BlockInputs n k) C.size := .inl (.inr (f (Fin.last t)))
    have h : scalarOperand (S.mapWire x) = true := mapped_scalar D pw C.dag (a (Fin.last t))
    change matrixProducts (.snoc (.snoc S.ext.dag .mul (S.mapWire x) (S.mapWire y))
      .add _ _) = _
    simpa [matrixProducts, h] using
      splice_mulAdd_products D pw t (a ∘ Fin.castSucc) (f ∘ Fin.castSucc)

/-- A real extension of a DAG that outputs the specified formal value.
The work and matrix-product bounds are measured on the actual graph. -/
structure Added (D : CircuitDag ℝ (Inputs n) s)
    (target : MvPolynomial (Inputs n) ℝ) (work prod : ℕ) extends DagExt D where
  out : WireRef ℝ (Inputs n) toDagExt.size
  work_le : toDagExt.size ≤ s + work
  prod_le : matrixProducts toDagExt.dag ≤ matrixProducts D + prod
  value : evalWire toDagExt.dag out = target

/-- One block uses the existing scale-and-add program with its local variables
spliced onto the real coefficient and previously computed power wires. -/
noncomputable def appendBlock (D : CircuitDag ℝ (Inputs n) s)
    (pw : Fin k → WireRef ℝ (Inputs n) s)
    (hpw : ∀ i : Fin k, evalWire D (pw i) = matrixX n ^ (i : ℕ))
    (j : ℕ) : Added D (block n k j) (2 * k) 0 :=
  let a := fun r : Fin k => coefficientAtom n (j * k + r)
  let C := mulAddInputs k (blockAtom k ∘ a) (Sum.inr : Fin k → BlockInputs n k)
  let S := spliceDag D (blockEnv pw) C.dag
  { toDagExt := S.ext
    out := S.mapWire C.output
    work_le := by rw [S.size_eq, size_mulAddInputs]
    prod_le := by
      have h := splice_mulAdd_products D pw k a id
      exact (show matrixProducts S.ext.dag = _ from h).le
    value := by
      rw [S.mapWire_eval]
      change MvPolynomial.bind₁ (fun u => evalWire D (blockEnv pw u)) C.eval = _
      rw [eval_mulAddInputs, map_sum]
      unfold block
      apply Finset.sum_congr rfl
      intro i _
      have h : MvPolynomial.bind₁ (fun u => evalWire D (blockEnv pw u))
          (Sum.elim MvPolynomial.X MvPolynomial.C (blockAtom k (a i))) =
          coefficient n (j * k + i) := by
        unfold coefficient
        change _ = Sum.elim (fun v => MvPolynomial.X (some v)) MvPolynomial.C (a i)
        cases a i <;> simp [blockAtom, blockEnv]
      simp only [Function.comp_apply]
      rw [map_mul, h]
      simp [blockEnv, hpw] }

end TruthMines.Core.Complexity.DivisionFree.PatersonStockmeyer
