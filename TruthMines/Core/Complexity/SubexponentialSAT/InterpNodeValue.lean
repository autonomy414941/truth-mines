module

public import TruthMines.Core.Complexity.SubexponentialSAT.InterpEvaluate

/-! End-to-end finite modular interpolation at one node: build the
divisor, load actual jets, solve, evaluate, and add the contribution. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial
open scoped Polynomial BigOperators Classical

def interpAcc : Scalar := 125
def interpWork : List Buffer := [interpDivisor,interpLinear,interpScratch,interpTarget,interpSolution]

structure InterpRunning {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) (p J B : ℕ) (z : ZMod p)
    (M : Registers Scalar Buffer) : Prop where
  base : InterpBase p J B M
  table : ArraySpec (jetTableValue C R p J) (M.array jets)
  work : ∀ a∈interpWork,ReadyBuffer p J M a
  accum : M.scalar interpAcc=z.val

def nodeContribution (_t : ℕ) : Expr Scalar Buffer :=
  modAdd modulus (.reg interpAcc) (modMul modulus (.reg interpOutside) (.reg evalAcc))

def nodeValueCompute (Q t : ℕ) : Stmt Scalar Buffer :=
  .seq (divisorCompute Q t) (.seq (targetLoad t) (.seq inverseCompute (.seq solveCompute
    (.seq (interpEvaluate t) (.set interpAcc (nodeContribution t))))))

noncomputable def nodeValueCost (p Q J t : ℕ) : ℕ :=
  divisorCost Q t J+targetLoadCost t J+inverseCost p+solveCost J+interpEvaluateCost t J+(nodeContribution t).slots+1

structure NodeValueFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s.val<16 ∨ 125<s.val→N.scalar s=M.scalar s
  array : ∀ a,a∉interpWork→N.array a=M.array a

theorem targetPolynomial_coeff_all {d k Q g b R p J : ℕ} [Fact p.Prime] (C : Context d k Q g b) (t : Fin Q)
    (hJ : 0<J) (n : ℕ) :
    (targetPolynomial C R p J t).coeff n=if _h : n<J then ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t n else 0 := by
  by_cases hn : n<J
  · rw [dite_eq_left hn]
    exact jetPolynomial_coeff _ ⟨n,hn⟩
  · rw [dite_eq_right hn]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((jetPolynomial_natDegree_lt J hJ _).trans_le (Nat.le_of_not_gt hn))

theorem interpNodeValue_eq {d k Q g b R p J : ℕ} [Fact p.Prime] (C : Context d k Q g b) (t : Fin Q) (hJ : 0<J) :
    let P := Polynomial.taylor (modularNode p Q t) (otherNodes (modularNode p Q) J t)
    let D := targetPolynomial C R p J t
    (∏ k∈univ.erase t,(-modularNode p Q k)^J)*
      (∑ j : Fin J,(Triangular.partialPoly P D J J).coeff j.val*(-modularNode p Q t)^j.val)=
      finiteNodeValue (modularNode p Q) J t (fun j => ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j.val) := by
  dsimp only
  unfold finiteNodeValue
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Triangular.partialPoly_coeff _ _ j.isLt]
  have he : (targetPolynomial C R p J t).coeff=fun n => if h : n<J then ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t n else 0 :=
    funext (targetPolynomial_coeff_all C t hJ)
  rw [he]

theorem nodeValueCompute_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b) (t : Fin Q)
    (hQ : Q<p) (hJ : 0<J) (z : ZMod p) (M : Registers Scalar Buffer) (h : InterpRunning C R p J B z M) :
    ∃ N u,u≤nodeValueCost p Q J t.val ∧ Run B (nodeValueCompute Q t.val) M N u ∧
      InterpRunning C R p J B (z+finiteNodeValue (modularNode p Q) J t
        (fun j => ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j.val)) N ∧ NodeValueFrame M N := by
  let P := Polynomial.taylor (modularNode p Q t) (otherNodes (modularNode p Q) J t)
  let D := targetPolynomial C R p J t
  let outside : ZMod p := ∏ k∈univ.erase t,(-modularNode p Q k)^J
  obtain ⟨V,u,hu,hV,hVD,hVF⟩ := divisorCompute_run hQ t M h.base (h.work interpDivisor (by decide)).length
    (h.work interpScratch (by decide)) (h.work interpLinear (by decide))
  have hVT : ArraySpec (jetTableValue C R p J) (V.array jets) := by
    rw [hVF.array _ (by decide) (by decide) (by decide)]; exact h.table
  have hVTarget : (V.array interpTarget).length=J := by
    rw [hVF.array _ (by decide) (by decide) (by decide)]; exact (h.work interpTarget (by decide)).length
  have hQB : Q≤B := by have := h.base.boundTwice; omega
  obtain ⟨W,v,hv,hW,hWb,hWF,hWT⟩ := targetLoad_run C t V hVD.base hQB hVT hVTarget
  have hWB := hVD.base.reframe hWb (InterpFrame.ofFill hWF)
  have hWP : Coeffs J P (W.array interpDivisor) := by rw [hWF.array _ (by decide)]; exact hVD.acc
  have hP : P.coeff 0≠0 := by
    dsimp only [P]
    rw [Polynomial.taylor_coeff_zero]
    exact otherNodes_eval_nonzero (modularNode p Q) (modularNode_injective hQ.le) J t
  obtain ⟨X,a,ha,hX,hXb,hXF,hXInv⟩ := inverseCompute_run P W hWB hP hJ hWP
  have hXB := hWB.reframe hXb (InterpFrame.ofInverse hXF)
  have hXS : (X.array interpSolution).length=J := by
    rw [hXF.array,hWF.array _ (by decide),hVF.array _ (by decide) (by decide) (by decide)]
    exact (h.work interpSolution (by decide)).length
  obtain ⟨Y,b,hb,hY,hYB,hYF,hYS⟩ := solveCompute_run P D X hXB
    (by simpa [hXF.array] using hWP) (by simpa [hXF.array] using hWT) hXS hXInv
  obtain ⟨Z,c,hc,hZ,hZB,hZF,hZA⟩ := interpEvaluate_run hQ t _ Y hYB hYS
  have hSc125 : Z.scalar interpAcc=z.val := by
    rw [hZF.scalar interpAcc (by decide) (by decide) (by decide) (by decide) (by decide),
      hYF.scalar interpAcc (by decide) (by decide) (by decide) (by decide),
      hXF.scalar interpAcc (by decide) (by decide) (by decide) (by decide) (by decide),
      hWF.scalar interpAcc (by decide) (by decide),hVF.scalar interpAcc (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    exact h.accum
  have hOut : Z.scalar interpOutside=outside.val := by
    rw [hZF.scalar interpOutside (by decide) (by decide) (by decide) (by decide) (by decide),
      hYF.scalar interpOutside (by decide) (by decide) (by decide) (by decide),
      hXF.scalar interpOutside (by decide) (by decide) (by decide) (by decide) (by decide),
      hWF.scalar interpOutside (by decide) (by decide)]
    exact hVD.outside
  let w := ∑ j : Fin J,(Triangular.partialPoly P D J J).coeff j.val*(-modularNode p Q t)^j.val
  obtain ⟨hMG,hMV⟩ := modMul_correct modulus (.reg interpOutside) (.reg evalAcc) outside w Z B hZB.bounded hZB.prime
    (by have := hZB.boundSquare; nlinarith) (hZB.bounded.scalar _) (hZB.bounded.scalar _) hOut hZA
  obtain ⟨hAG,hAV⟩ := modAdd_correct modulus (.reg interpAcc) (modMul modulus (.reg interpOutside) (.reg evalAcc))
    z (outside*w) Z B hZB.bounded hZB.prime hZB.boundTwice (hZB.bounded.scalar _) hMG hSc125 hMV
  let N := Z.setScalar interpAcc (z+outside*w).val
  have hN : Run B (.set interpAcc (nodeContribution t.val)) Z N ((nodeContribution t.val).slots+1) := by
    simpa only [N,nodeContribution,hAV] using Run.set Z interpAcc _ hAG
  have hNB := hZB.reframe (hN.bounded hZB.bounded) (InterpFrame.set _ (by decide) (by decide) (by decide))
  have hPres (a : Buffer) (h1 : a≠interpDivisor) (h2 : a≠interpLinear) (h3 : a≠interpScratch)
      (h4 : a≠interpTarget) (h5 : a≠interpSolution) : N.array a=M.array a := by
    change Z.array a=M.array a
    rw [hZF.array,hYF.array a h5,hXF.array,hWF.array a h4,hVF.array a h1 h2 h3]
  have hInter : outside*w=finiteNodeValue (modularNode p Q) J t
      (fun j => ringSeparatedJet (S:=ZMod p) (familyIncidences C.G) C.L R t j.val) := interpNodeValue_eq C t hJ
  refine ⟨N,u+(v+(a+(b+(c+((nodeContribution t.val).slots+1))))),?_,
    Run.seq hV (Run.seq hW (Run.seq hX (Run.seq hY (Run.seq hZ hN)))),?_,?_⟩
  · unfold nodeValueCost; omega
  · refine ⟨hNB,?_,?_,?_⟩
    · simpa [hPres jets (by decide) (by decide) (by decide) (by decide) (by decide)] using h.table
    · intro a ha
      simp only [interpWork,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (ReadyBuffer.ofCoeffs hVD.acc).reframe (by change Z.array interpDivisor=V.array interpDivisor; rw [hZF.array,hYF.array _ (by decide),hXF.array,hWF.array _ (by decide)])
      · exact hVD.linear.reframe (by change Z.array interpLinear=V.array interpLinear; rw [hZF.array,hYF.array _ (by decide),hXF.array,hWF.array _ (by decide)])
      · exact hVD.scratch.reframe (by change Z.array interpScratch=V.array interpScratch; rw [hZF.array,hYF.array _ (by decide),hXF.array,hWF.array _ (by decide)])
      · exact (ReadyBuffer.ofCoeffs hWT).reframe (by change Z.array interpTarget=W.array interpTarget; rw [hZF.array,hYF.array _ (by decide),hXF.array])
      · exact (ReadyBuffer.ofCoeffs hYS).reframe (by change Z.array interpSolution=Y.array interpSolution; rw [hZF.array])
    · simp [N,hInter]
  · refine ⟨?_,?_⟩
    · intro s hs
      by_cases hMod : s=modulus
      · subst s
        exact hNB.prime.trans h.base.prime.symm
      by_cases hOne : s=one
      · subst s
        exact hNB.one'.trans h.base.one'.symm
      have hn (a : Scalar) (ha : a.val≤125) (hb : 16≤a.val) : s≠a := fun he => by rw [he] at hs; omega
      have hm : ∀ j : Fin 12,mulRoles j≠s := by
        intro j
        by_cases h3 : j=3
        · subst j
          rw [show mulRoles 3=one by decide]
          exact fun he => hOne he.symm
        by_cases h4 : j=4
        · subst j
          rw [show mulRoles 4=modulus by decide]
          exact fun he => hMod he.symm
        have hv : 16≤(mulRoles j).val := by simp [mulRoles,h3,h4]; omega
        exact (hn _ (by fin_cases j <;> decide) hv).symm
      rw [show N.scalar s=Z.scalar s from Registers.scalar_set_ne _ (hn _ (by decide : interpAcc.val≤125) (by decide)) _,
        hZF.scalar s (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)),
        hYF.scalar s (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) hm,
        hXF.scalar s (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)),
        hWF.scalar s (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)),
        hVF.scalar s (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide))
          (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide)) hm]
    · intro a ha
      have hn (b : Buffer) (hb : b∈interpWork) : a≠b := fun he => ha (he.symm ▸ hb)
      exact hPres a (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide)) (hn _ (by decide))

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
