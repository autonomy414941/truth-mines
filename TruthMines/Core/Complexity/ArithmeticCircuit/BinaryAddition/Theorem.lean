module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Readout

/-!
# Ladner--Fischer's adder for two supplied binary words

Specializing the ordered-prefix construction in §4 of Ladner and Fischer
(1980) yields one actual bounded-depth XOR/AND gate array for each
positive width. Its n low bits are the bits of native BitVec addition,
and its additional output is the numerical carry out of the top digit.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.BinaryAddition
open Brent Prefix
open TruthMines.Core.Probability.ProbabilisticPolynomials (bit)

/-- Compiling an actual ordered prefix array saves at least one physical
operation at each marked source gate. The graph bound accounts for every
allocated intermediate gate, not only the gates visible from one output. -/
theorem assemble {K : Type*} {n : ℕ} (hn : 0<n) (c : MultiCircuit K (Fin n) (Fin n))
    (hp : ProductOnly c.dag) (ha : atomicGates c.dag) (ho : ∀ i, atomOrGate (c.outs i))
    (hw : ∀ i, word c.dag (c.outs i)=(List.finRange n).take (i.val+1)) :
    ∃ d : MultiCircuit B (Inputs n) (Option (Fin n)),
      d.dag.AddMulOnly ∧ atomicGates d.dag ∧ (∀ i, atomOrGate (d.outs i)) ∧
      d.size+(marked c.dag ⟨0,hn⟩).card≤2*n+3*c.size+(n-1) ∧
      horizon d.dag≤2*horizon c.dag+2 ∧
      ∀ (x y : BitVec n) i, MvPolynomial.eval (inputs x y) (d.eval i)=bit B (output x y i) := by
  let D : ADag n 0 := .nil
  let z : Fin n := ⟨0,hn⟩
  obtain ⟨P⟩ := prepare D hn n le_rfl
  let orig (i : Fin n) := P.packet i i.isLt
  obtain ⟨Q⟩ := compileGroups P.ext.dag hn orig c.dag hp ha
  let T := 2*horizon c.dag+1
  let carries (i : Fin n) : Signal Q.ext.dag (nextCarry i) T :=
    ((Q.get orig (c.outs i) (ho i)).gen.later (u:=T) (by
      have h := arrival_le_end c.dag (c.outs i); dsimp [T]; omega)).relabel (by
        intro x y; rw [hw,group_prefix x y _ (by have := i.isLt; omega)])
  let raw (i : Fin n) : Signal Q.ext.dag (parity i) 1 := (P.raw i i.isLt).keep Q.ext.toBuilder
  obtain ⟨R⟩ := readout Q.ext.dag (T:=T) (by dsimp [T]; omega) raw carries n le_rfl
  let last : Fin n := ⟨n-1,by omega⟩
  have lastval : last.val+1=n := by dsimp [last]; omega
  let high : Signal R.ext.dag (fun x y => BitVec.carry n x y false) (T+1) :=
    (((carries last).keep R.ext.toBuilder).later (by omega : T≤T+1)).relabel
      (by intro x y; simp only [nextCarry,lastval])
  let outs (v : Option (Fin n)) : Signal R.ext.dag (fun x y => output x y v) (T+1) :=
    match v with
    | none => high
    | some i => R.sums i i.isLt
  let E := (P.ext.follow Q.ext).follow R.ext
  let d : MultiCircuit B (Inputs n) (Option (Fin n)) := ⟨E.size,E.dag,fun v => (outs v).port.wire.val⟩
  refine ⟨d,E.permitted trivial,E.atoms trivial,fun v => (outs v).port.wire.property,?_,?_,?_⟩
  · have cost : d.size≤2*n+totalWork z c.dag+(n-1) := by simpa [d,E,z] using E.cost
    have saved := total_and_saved z c.dag
    change d.size+(marked c.dag z).card≤2*n+3*c.size+(n-1)
    omega
  · have time := E.span
    change horizon d.dag≤max (horizon D) (max (max 1 (2*horizon c.dag+1)) (T+1)) at time
    simpa [D,horizon,T] using time
  · intro x y v
    change MvPolynomial.eval (inputs x y) (evalWire R.ext.dag (outs v).port.wire.val)=_
    rw [(outs v).port.eval]
    exact (outs v).agrees x y

/-- Ladner and Fischer, *Parallel prefix computation*, JACM 27 (1980),
§4, observation 1: with zero incoming carry, at most 14n binary XOR/AND
gates and physical depth at most twice the rounded-up binary logarithm
plus two suffice for all outputs of the given binary sum. -/
theorem suppliedBinaryAdder : SuppliedBinaryAdder := by
  intro n hn
  obtain ⟨c,hp,ha,ho,hw,hs,ht⟩ := parallelPrefixEvaluation ℤ n hn
  obtain ⟨d,hd,ha',ho',hs',ht',hv⟩ := assemble hn c hp ha ho hw
  refine ⟨d,hd,ha',ho',?_,by simpa [ht] using ht',hv⟩
  have hm := many_marked c hn hw
  omega

end TruthMines.Core.Complexity.DivisionFree.BinaryAddition
