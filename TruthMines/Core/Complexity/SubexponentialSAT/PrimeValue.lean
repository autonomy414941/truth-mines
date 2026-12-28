module

public import TruthMines.Core.Complexity.SubexponentialSAT.PrimeInit

/-! Actual finite-prime evaluation of the separated sparse-leaf
count. This combines the native jet table with native Hasse
interpolation, not a call to a semantic counting oracle. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Classical

theorem RawLeafData.frameScalars {d k Q g b R p J B : ℕ} {C : Context d k Q g b} {M N : Registers Scalar Buffer}
    (h : RawLeafData C R J B M) (hN : BaseData C R p J B N) :
    ∀ s∈rawScalars,N.scalar s=M.scalar s := by
  intro s hs
  simp only [rawScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hN.variables'.trans h.variables'.symm
  · exact hN.literals.trans h.literals.symm
  · exact hN.factors.trans h.factors.symm
  · exact hN.span.trans h.span.symm
  · exact hN.copies'.trans h.copies'.symm
  · exact hN.length.trans h.length.symm
  · exact hN.one'.trans h.one'.symm

theorem raw_jet_array (a : Buffer) (ha : a∈rawArrays) :
    a≠support ∧ a∉jetWritten ∧ a≠jets := by
  simp only [rawArrays,baseArrays,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem interp_jet_array (a : Buffer) (ha : a∈interpWork) :
    a≠support ∧ a∉jetWritten ∧ a≠jets := by
  simp only [interpWork,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> decide

def primeValueCompute (Q g R E D : ℕ) : Stmt Scalar Buffer :=
  .seq (primeInit Q D) (.seq (jetTable Q g R E) (interpolate Q))

noncomputable def primeValueCost {d k Q g b : ℕ} (C : Context d k Q g b) (R p J : ℕ) : ℕ :=
  primeInitCost Q (localScale (α:=Fin g) (Q:=Q) R) d J+jetTableCost C R J+interpolateCost p Q J

theorem primeValueCompute_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b)
    (M : Registers Scalar Buffer) (h : RawLeafData C R J B M) (hp : M.scalar modulus=p)
    (hB : (p+1)^2≤B) (hQ : Q<p) (hJ : 0<J) :
    let D := localScale (α:=Fin g) (Q:=Q) R
    let E := (exceptionalModes (Fin g) Q R).card
    ∃ N u,u≤primeValueCost C R p J ∧ Run B (primeValueCompute Q g R E D) M N u ∧
      RawLeafData C R J B N ∧ RawLeafFrame M N ∧ N.scalar modulus=p ∧
      N.scalar interpAcc=(finiteResidueCount (familyIncidences C.G) C.L p R J).val ∧
      (∀ s,135<s.val→N.scalar s=M.scalar s) := by
  obtain ⟨V,t,ht,hV,hVD,hVF,hVS⟩ := primeInit_run C M h hp hB
  obtain ⟨W,u,hu,hW,hWD,hWT,hWF⟩ := jetTable_run C V hVD.jet hVD.jetLength
  have hWFrame : RawLeafFrame V W :=
    ⟨hVD.raw.frameScalars hWD.base,fun a ha =>
      hWF.array a (raw_jet_array a ha).1 (raw_jet_array a ha).2.1 (raw_jet_array a ha).2.2⟩
  have hWR := hVD.raw.reframe hWD.base.bounded hWFrame
  have hWB : InterpBase p J B W :=
    ⟨hWD.base.bounded,hWD.base.prime,hWD.base.length,hWD.base.one',hWD.base.boundSquare,hWD.base.boundP⟩
  have hWW (a : Buffer) (ha : a∈interpWork) : ReadyBuffer p J W a :=
    (hVD.interp a ha).reframe (hWF.array a (interp_jet_array a ha).1 (interp_jet_array a ha).2.1 (interp_jet_array a ha).2.2)
  obtain ⟨N,v,hv,hN,hND,hNF⟩ := interpolate_run C hQ hJ W hWB hWT hWW
  have hNFrame : RawLeafFrame W N := by
    refine ⟨?_,?_⟩
    · intro s hs
      apply hNF.scalar
      left
      simp only [rawScalars,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · intro a ha
      exact hNF.array a (fun he => (raw_array_alloc a ha).2.2 (List.mem_append_right _ he))
  exact ⟨N,t+(u+v),by unfold primeValueCost; omega,Run.seq hV (Run.seq hW hN),
    hWR.reframe hND.base.bounded hNFrame,hVF.trans (hWFrame.trans hNFrame),hND.base.prime,hND.accum,
    fun s hs => (hNF.scalar s (Or.inr (by omega))).trans ((hWF.scalar s (by omega)).trans (hVS s hs))⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
