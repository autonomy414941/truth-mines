module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Theorem
public import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Evaluation on a supplied, not necessarily commutative semigroup

The gate evaluator below reads the *actual* two operands and multiplies
them in order. It does not evaluate a free word. Its agreement with the
free-word certificate is a theorem. No identity is required of the input
semigroup: the first supplied element can totalize the unused scalar
branch, which is inaccessible from every output of the network.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.Prefix
open Brent

variable {K V A : Type*} {m : ℕ}

/-- Values at the product gates, evaluated forward in declaration order
using the supplied semigroup operation. It is used on product-only DAGs. -/
def productGateValues [Mul A] (fallback : A) (v : V → A) :
    {m : ℕ} → CircuitDag K V m → Fin m → A
  | 0, .nil, i => i.elim0
  | _+1,.snoc d _ x y,i => Fin.lastCases
      (Sum.elim v (Sum.elim (fun _ => fallback) (productGateValues fallback v d)) x *
       Sum.elim v (Sum.elim (fun _ => fallback) (productGateValues fallback v d)) y)
      (productGateValues fallback v d) i

/-- The supplied value on any output port of a product circuit. -/
def valueAt [Mul A] (fallback : A) (v : V → A) (d : CircuitDag K V m) :
    WireRef K V m → A := Sum.elim v (Sum.elim (fun _ => fallback) (productGateValues fallback v d))

@[simp] theorem value_weaken [Mul A] (a : A) (v : V → A) (d : CircuitDag K V m)
    (op : GateOp) (x y w : WireRef K V m) :
    valueAt a v (.snoc d op x y) w.weaken = valueAt a v d w := by
  rcases w with u | (k | i) <;> simp [valueAt,productGateValues,WireRef.weaken]

@[simp] theorem value_mul [Mul A] (a : A) (v : V → A) (d : CircuitDag K V m)
    (x y : WireRef K V m) :
    valueAt a v (.snoc d .mul x y) (.inr (.inr (Fin.last m))) =
      valueAt a v d x * valueAt a v d y := by simp [valueAt,productGateValues]

/-- `WithOne` on the right is just the faithful standard comparison
space for multiplying a list. All actual gate values lie in `A`. -/
theorem supplied_word [Semigroup A] (a : A) (v : V → A) (d : CircuitDag K V m)
    (h : ProductOnly d) (s : atomicGates d) (w : WireRef K V m) (hw : atomOrGate w) :
    (↑(valueAt a v d w) : WithOne A) = ((word d w).map (fun i => (v i : WithOne A))).prod := by
  induction d with
  | nil =>
    rcases w with u | (k | i)
    · simp [valueAt,word]
    · exact False.elim hw
    · exact i.elim0
  | @snoc n d op x y ih =>
    obtain ⟨h,rfl⟩ := h
    obtain ⟨s,hx,hy⟩ := s
    rcases w with u | (k | i)
    · simp [valueAt,word]
    · exact False.elim hw
    · induction i using Fin.lastCases with
      | cast j =>
        change (↑(valueAt a v (.snoc d .mul x y) (WireRef.weaken (.inr (.inr j)))) : WithOne A) =
          ((word (.snoc d .mul x y) (WireRef.weaken (.inr (.inr j)))).map
            (fun i => (v i : WithOne A))).prod
        simpa only [value_weaken,word_weaken] using ih h s (.inr (.inr j)) trivial
      | last =>
        simp only [value_mul,word_last,WithOne.coe_mul,List.map_append,List.prod_append]
        rw [ih h s x hx,ih h s y hy]

/-- The two semantics are certified for the very same physical graph:
the scalar-free and product-only conditions, ordered words, and resource
bounds are also part of this single exported witness. -/
theorem evaluate_together (K : Type*) [CommRing K] (n : ℕ) (hn : 0<n) :
    ∃ c : MultiCircuit K (Fin n) (Fin n), ProductOnly c.dag ∧ atomicGates c.dag ∧
      (∀ i, atomOrGate (c.outs i)) ∧
      (∀ i, word c.dag (c.outs i) = (List.finRange n).take (i.val+1)) ∧
      c.size < 4*n ∧ horizon c.dag=Nat.clog 2 n ∧
      (∀ (v : Fin n → K) (i : Fin n),
        MvPolynomial.eval v (c.eval i)=(((List.finRange n).take (i.val+1)).map v).prod) ∧
      ∀ {A : Type*} [Semigroup A] (v : Fin n → A) (i : Fin n),
        (↑(valueAt (v ⟨0,hn⟩) v c.dag (c.outs i)) : WithOne A) =
          (((List.finRange n).take (i.val+1)).map (fun j => (v j : WithOne A))).prod := by
  obtain ⟨c,hp,ha,ho,hw,hs,ht,ring⟩ := evaluate_supplied K n hn
  refine ⟨c,hp,ha,ho,hw,hs,ht,ring,?_⟩
  intro A inst v i
  rw [supplied_word _ _ _ hp ha _ (ho i),hw]

/-- The original graph on supplied semigroup elements, without a
commutativity or identity assumption on the operation at its gates. -/
theorem evaluate_semigroup (K : Type*) [CommRing K] (n : ℕ) (hn : 0<n) :
    ∃ c : MultiCircuit K (Fin n) (Fin n), ProductOnly c.dag ∧ atomicGates c.dag ∧
      (∀ i, atomOrGate (c.outs i)) ∧ c.size < 4*n ∧ horizon c.dag=Nat.clog 2 n ∧
      ∀ {A : Type*} [Semigroup A] (v : Fin n → A) (i : Fin n),
        (↑(valueAt (v ⟨0,hn⟩) v c.dag (c.outs i)) : WithOne A) =
          (((List.finRange n).take (i.val+1)).map (fun j => (v j : WithOne A))).prod := by
  obtain ⟨c,hp,ha,ho,_,hs,ht,_,semigroup⟩ := evaluate_together K n hn
  exact ⟨c,hp,ha,ho,hs,ht,semigroup⟩

end TruthMines.Core.Complexity.DivisionFree.Prefix
