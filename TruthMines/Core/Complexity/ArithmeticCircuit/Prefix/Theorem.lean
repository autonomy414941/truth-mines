module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Networks
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Ladner--Fischer parallel prefix evaluation (1980, §2)

One scalar-free product DAG outputs each ordered prefix, uses fewer than
four gates per input, and has physical depth exactly the rounded-up binary
logarithm. This is the classical forward construction, not a claim about
the optimal size of such graphs.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.Prefix
open Brent

private theorem scan_singletons {A : Type*} (xs : List A) (a : List A)
    (i : ℕ) (hi : i<xs.length) :
    (scanFrom a (xs.map (fun x => [x])))[i]'(by simpa using hi) = a++xs.take (i+1) := by
  induction xs generalizing a i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [scanFrom]
    | succ i =>
      have h : i<xs.length := by simpa using hi
      simpa [scanFrom,List.append_assoc] using ih (a++[x]) i h

/-- An input or existing gate is available by the physical horizon of the circuit. -/
theorem arrival_le_end {K V : Type*} {m} (D : CircuitDag K V m) (x : WireRef K V m) :
    arrival D x≤horizon D := by
  rcases x with x | (k | i)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact starts_lt_horizon D i

/-- Ladner--Fischer, *Parallel prefix computation*, JACM 27 (1980), §2.
The circuit is a single existing multi-output gate array, independent of
the supplied inputs. Words are ordered, and no scalar or implicit padding
input can enter a gate. -/
theorem parallelPrefixEvaluation (K : Type*) [CommRing K] : ParallelPrefixEvaluation K := by
  intro n hn
  let D : CircuitDag K (Fin n) 0 := .nil
  let atom : Fin n → LiveWire D := fun i => ⟨.inl i,trivial⟩
  let X := (List.finRange n).map atom
  have hx : X.length=n := by simp [X]
  have hw : X.map (wval D)=(List.finRange n).map (fun i => [i]) := by
    simp only [X,List.map_map]; rfl
  have ht : By (tick D) X 0 := by
    intro z hz; obtain ⟨i,_,rfl⟩ := List.mem_map.mp (show z∈(List.finRange n).map atom from hz)
    exact le_rfl
  obtain ⟨⟨r⟩,_⟩ := networks n hn D X 0 hx ht
  have outlen := r.length.trans hx
  let atIndex (i : Fin n) : LiveWire r.ext.dag := r.out[i.val]'(by rw [outlen]; exact i.isLt)
  let c : MultiCircuit K (Fin n) (Fin n) := ⟨r.ext.size,r.ext.dag,fun i => (atIndex i).val⟩
  have wordsOut : r.out.map (wval r.ext.dag)=
      scanFrom [] ((List.finRange n).map (fun i => [i])) := r.values.trans (congrArg (scanFrom []) hw)
  have outWord (i : Fin n) : word c.dag (c.outs i) = (List.finRange n).take (i.val+1) := by
    have hi : i.val<(List.finRange n).length := by simp
    have ho : i.val<(r.out.map (wval r.ext.dag)).length := by simp [outlen]
    have e := congrArg (fun l : List (List (Fin n)) => l[i.val]?) wordsOut
    rw [List.getElem?_eq_getElem ho,List.getElem?_eq_getElem (by simpa only [length_scanFrom,List.length_map] using hi)] at e
    have he := Option.some.inj e
    rw [List.getElem_map,scan_singletons _ _ _ hi] at he
    exact he
  have upper : horizon c.dag≤Nat.clog 2 n := by simpa [c,D,horizon] using r.ext.span
  have lower : Nat.clog 2 n≤horizon c.dag := by
    let i : Fin n := ⟨n-1,by omega⟩
    have k : i.val+1=n := by dsimp [i]; omega
    have len : (word c.dag (c.outs i)).length=n := by simp [outWord,k]
    have h := word_length c.dag (c.outs i)
    rw [len] at h
    exact (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr h |>.trans (arrival_le_end c.dag _)
  refine ⟨c,r.ext.products trivial,r.ext.atoms trivial,fun i => (atIndex i).property,outWord,?_,
    le_antisymm upper lower⟩
  have size : c.size≤(counts n).1 := by simpa [c] using r.ext.cost
  have lin := (counts_linear n hn).1
  omega

/-- The very same graph evaluated by the original `MultiCircuit.eval`
returns the corresponding prefix products of every supplied ring context. -/
theorem evaluate_supplied (K : Type*) [CommRing K] (n : ℕ) (hn : 0<n) :
    ∃ c : MultiCircuit K (Fin n) (Fin n), ProductOnly c.dag ∧ atomicGates c.dag ∧
      (∀ i, atomOrGate (c.outs i)) ∧
      (∀ i, word c.dag (c.outs i) = (List.finRange n).take (i.val+1)) ∧
      c.size < 4*n ∧ horizon c.dag=Nat.clog 2 n ∧
      ∀ (v : Fin n → K) (i : Fin n),
        MvPolynomial.eval v (c.eval i)=(((List.finRange n).take (i.val+1)).map v).prod := by
  obtain ⟨c,hp,ha,ho,hw,hs,ht⟩ := parallelPrefixEvaluation K n hn
  refine ⟨c,hp,ha,ho,hw,hs,ht,?_⟩
  intro v i
  change MvPolynomial.eval v (evalWire c.dag (c.outs i))=_
  rw [word_to_polynomial c.dag hp ha _ (ho i),hw]
  rw [map_list_prod]
  simp only [List.map_map,Function.comp_def,MvPolynomial.eval_X]

end TruthMines.Core.Complexity.DivisionFree.Prefix
