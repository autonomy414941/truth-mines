module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.FundamentalTraceGroupedCertificate

/-! # Computable exact evaluation of the native trace moment

For even valences, the verifier itself can construct the incident port
inventory, and choose a minimum-valence vertex before each contraction.
The recursive computation returns an exact rational and is checked
against the original Haar integral, not against a second computation.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

/-- Non-loop valence of an actual graph vertex. -/
def traceGraphValence {n : ℕ} (m : Fin n→Fin n→ℕ) (i : Fin n) : ℕ :=
  ∑ j,if i=j then 0 else m i j + m j i

def traceGraphFirstVertex {n : ℕ} (m : Fin (n+1)→Fin (n+1)→ℕ) :
    Equiv.Perm (Fin (n+1)) :=
  Equiv.swap 0 ((List.finRange (n+1)).foldl
    (fun i j => if traceGraphValence m j < traceGraphValence m i then j else i) 0)

/-- The exact ordered inventory of all non-loop ports at vertex zero. -/
def traceGraphPorts {n : ℕ} (m : Fin (n+1)→Fin (n+1)→ℕ) : List (Fin n) :=
  (List.finRange n).flatMap (fun i => List.replicate (zeroPortCount m i) i)

/-- Deterministic rational evaluation. Every recursive call lowers the
number of vertices, and every induced child is determined by the parent
and an actual pairing. In odd-valence cases it returns none. -/
def matrixTraceEvaluate : {n : ℕ}→(Fin n→Fin n→ℕ)→Option ℚ
  | 0,_ => some 1
  | n+1,m =>
      let perm := traceGraphFirstVertex m
      let a := relabelTraceGraph m perm
      let pts := traceGraphPorts a
      let k := pts.length/2
      if h : pts.length=k+k then
        let v : Fin (k+k)→Fin n := fun i => pts.get ⟨i.val,h.symm ▸ i.isLt⟩
        if ∀ i,portMultiplicity v i=zeroPortCount a i then
          let val := fun b => matrixTraceEvaluate b
          if ∀ b ∈ contractedGraphSupport a v,(val b).isSome then
            some ((2:ℚ)^(a 0 0)*(1/((2:ℚ)^k*(k.factorial:ℚ)*((k+1).factorial:ℚ)))*
              ∑ b ∈ contractedGraphSupport a v,
                (contractedGraphMultiplicity a v b:ℚ)*(val b).getD 0)
          else none
        else none
      else none

theorem matrixTraceEvaluate_sound {n : ℕ} (m : Fin n→Fin n→ℕ) (q : ℚ)
    (h : matrixTraceEvaluate m=some q) :
    matrixTraceGraphMoment m=(q:ℝ) := by
  classical
  induction n generalizing q with
  | zero =>
    simp [matrixTraceEvaluate] at h
    simp [h.symm]
  | succ n ih =>
    let perm := traceGraphFirstVertex m
    let a := relabelTraceGraph m perm
    let pts := traceGraphPorts a
    let k := pts.length/2
    unfold matrixTraceEvaluate at h
    dsimp only at h
    split at h
    next hLen =>
      let v : Fin (k+k)→Fin n := fun i => pts.get ⟨i.val,hLen.symm ▸ i.isLt⟩
      let val : (Fin n→Fin n→ℕ)→Option ℚ := fun b => matrixTraceEvaluate b
      change (if ∀ i,portMultiplicity v i=zeroPortCount a i then
        if ∀ b ∈ contractedGraphSupport a v,(val b).isSome then
          some ((2:ℚ)^(a 0 0)*(1/((2:ℚ)^k*(k.factorial:ℚ)*((k+1).factorial:ℚ)))*
            ∑ b ∈ contractedGraphSupport a v,
              (contractedGraphMultiplicity a v b:ℚ)*(val b).getD 0)
        else none else none)=some q at h
      split at h
      next hv =>
        split at h
        next hAll =>
          have he : ∀ b ∈ contractedGraphSupport a v,
              matrixTraceGraphMoment b=(((val b).getD 0:ℚ):ℝ) := by
            intro b hb
            cases hc : val b with
            | none =>
              have hh := hAll b hb
              simp [hc] at hh
            | some r =>
              have hh : matrixTraceEvaluate b=some r := hc
              simpa [hc] using ih b r hh
          have hq := Option.some.inj h
          rw [← matrixTraceGraphMoment_relabel m perm,matrixTraceGraphMoment_grouped a v hv,← hq]
          push_cast
          congr 1
          apply sum_congr rfl
          intro b hb
          rw [he b hb]
        next => contradiction
      next => contradiction
    next => contradiction

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
