module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Composition

/-!
# Shared recurrences for the existing arithmetic-circuit accumulators

The original single-gate sum/monomial and two-gate linear/dot builders differ only
in the accumulator operation or the source of the first factor. This module keeps
the original gate and wire order while sharing their recursion and structural proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree
open scoped BigOperators Classical

/-- Append one variable to the running value through the designated arithmetic gate. -/
def foldInputs {K V : Type*} (op : GateOp) (c : K) :
    (n : ℕ) → (Fin n → V) → ArithmeticCircuit K V
  | 0, _ => ⟨0, .nil, .inr (.inl c)⟩
  | n + 1, f =>
      let prev := foldInputs op c n (fun j => f j.castSucc)
      ⟨prev.size + 1, .snoc prev.dag op prev.output (.inl (f (Fin.last n))),
       .inr (.inr (Fin.last prev.size))⟩

@[simp] lemma size_foldInputs {K V : Type*} (op : GateOp) (c : K) :
    (n : ℕ) → (f : Fin n → V) → (foldInputs op c n f).size = n
  | 0, _ => rfl
  | n + 1, f => congrArg (· + 1) (size_foldInputs op c n (fun j => f j.castSucc))

@[simp] lemma eval_foldInputs_zero {K V : Type*} [CommRing K] (op : GateOp)
    (c : K) (f : Fin 0 → V) : (foldInputs op c 0 f).eval = MvPolynomial.C c := rfl

lemma eval_foldInputs_succ {K V : Type*} [CommRing K] (op : GateOp)
    (c : K) (n : ℕ) (f : Fin (n+1) → V) :
    (foldInputs op c (n+1) f).eval =
      op.applyPoly ((foldInputs op c n (fun j => f j.castSucc)).eval)
        (MvPolynomial.X (f (Fin.last n))) := by
  simp [foldInputs, ArithmeticCircuit.eval]

/-- Regard an input variable or a scalar as a wire in any prefix. -/
def WireRef.ofAtom {K V : Type*} {m : ℕ} : V ⊕ K → WireRef K V m
  | .inl v => .inl v
  | .inr c => .inr (.inl c)

private lemma eval_atomWire {K V : Type*} [CommRing K] {m : ℕ}
    (d : CircuitDag K V m) (a : V ⊕ K) :
    evalWire d (WireRef.ofAtom a) = Sum.elim MvPolynomial.X MvPolynomial.C a := by
  cases a <;> rfl

/-- Accumulate products of a variable or scalar with a second input variable.
This is the shared multiply-then-add wiring of the pre-existing linear and dot circuits. -/
def mulAddInputs {K V : Type*} [Zero K] :
    (n : ℕ) → (Fin n → V ⊕ K) → (Fin n → V) → ArithmeticCircuit K V
  | 0, _, _ => ⟨0, .nil, .inr (.inl 0)⟩
  | n + 1, u, f =>
      let prev := mulAddInputs n (fun j => u j.castSucc) (fun j => f j.castSucc)
      let d₁ := CircuitDag.snoc prev.dag .mul
        (WireRef.ofAtom (u (Fin.last n))) (.inl (f (Fin.last n)))
      let d₂ := CircuitDag.snoc d₁ .add
        (WireRef.weaken prev.output) (.inr (.inr (Fin.last prev.size)))
      ⟨prev.size + 2, d₂, .inr (.inr (Fin.last (prev.size + 1)))⟩

@[simp] lemma size_mulAddInputs {K V : Type*} [Zero K] :
    (n : ℕ) → (u : Fin n → V ⊕ K) → (f : Fin n → V) →
      (mulAddInputs n u f).size = 2 * n
  | 0, _, _ => rfl
  | n + 1, u, f => by
      change (mulAddInputs n (fun j => u j.castSucc) (fun j => f j.castSucc)).size + 2 =
        2 * (n + 1)
      rw [size_mulAddInputs n]
      omega

@[simp] lemma eval_mulAddInputs {K V : Type*} [CommRing K] :
    (n : ℕ) → (u : Fin n → V ⊕ K) → (f : Fin n → V) →
      (mulAddInputs n u f).eval =
        ∑ i : Fin n, Sum.elim MvPolynomial.X MvPolynomial.C (u i) * MvPolynomial.X (f i)
  | 0, _, _ => by simp [mulAddInputs, ArithmeticCircuit.eval]
  | n + 1, u, f => by
      have ih := eval_mulAddInputs n (fun j => u j.castSucc) (fun j => f j.castSucc)
      dsimp [ArithmeticCircuit.eval] at ih
      simp [mulAddInputs, ArithmeticCircuit.eval, GateOp.applyPoly, ih, eval_atomWire,
        Fin.sum_univ_castSucc]

/-- Weighted combination of the supplied input variables in their original order. -/
def linearVarsCircuit {K V : Type*} [Zero K] (n : ℕ) (c : Fin n → K) (f : Fin n → V) :
    ArithmeticCircuit K V := mulAddInputs n (fun i => .inr (c i)) f

@[simp] lemma size_linearVarsCircuit {K V : Type*} [Zero K] (n : ℕ)
    (c : Fin n → K) (f : Fin n → V) : (linearVarsCircuit n c f).size = 2 * n :=
  size_mulAddInputs _ _ _

@[simp] lemma eval_linearVarsCircuit {K V : Type*} [CommRing K] (n : ℕ)
    (c : Fin n → K) (f : Fin n → V) : (linearVarsCircuit n c f).eval =
      ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X (f i) := by
  simp [linearVarsCircuit]

/-- Single linear form `∑ u : U, C (c u) * X u` using `2 * Fintype.card U` gates. -/
noncomputable def linearFormCircuit {K U : Type*} [CommRing K] [Fintype U]
    (c : U → K) : ArithmeticCircuit K U :=
  let e := Fintype.equivFin U
  linearVarsCircuit (Fintype.card U) (fun j => c (e.symm j)) e.symm

@[simp]
lemma size_linearFormCircuit {K U : Type*} [CommRing K] [Fintype U] (c : U → K) :
    (linearFormCircuit c).size = 2 * Fintype.card U :=
  size_linearVarsCircuit _ _ _

@[simp]
lemma eval_linearFormCircuit {K U : Type*} [CommRing K] [Fintype U] (c : U → K) :
    (linearFormCircuit c).eval = ∑ u : U, MvPolynomial.C (c u) * MvPolynomial.X u := by
  dsimp [linearFormCircuit]
  rw [eval_linearVarsCircuit]
  exact Fintype.sum_equiv (Fintype.equivFin U).symm _ _ (fun _ => rfl)

end TruthMines.Core.Complexity.DivisionFree
