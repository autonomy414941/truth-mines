module

public import TruthMines.Core.Complexity.SubexponentialSAT.WidthPair

/-! Evaluate the variable and factor schedules of one actual radix
word, without changing that word or the outer traversal cursor. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression LabelExpression

def colorSideSetup : Bool→List (Scalar×Expr Scalar Buffer)
  | true => [(schedN,.reg variableCount),(schedW,.reg vWidth),(schedOffset,.constant 0)]
  | false => [(schedN,.reg factorCount),(schedW,.reg eWidth),(schedOffset,.reg seedVLen)]

def colorPairCompute (Q s : ℕ) : Stmt Scalar Buffer :=
  .seq (setMany (colorSideSetup true)) (.seq (colorCompute Q s varColors)
    (.seq (setMany (colorSideSetup false)) (colorCompute Q s factorColors)))

def colorPairCost (Q s dv de d f : ℕ) : ℕ :=
  setManyCost (colorSideSetup true)+colorComputeCost Q s dv d+
    setManyCost (colorSideSetup false)+colorComputeCost Q s de f

structure ColorPairFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,(∀ j : Fin 26,schedRoles j≠x)→x≠allocRem→x≠allocZero→
    x≠schedN→x≠schedW→x≠schedOffset→N.scalar x=M.scalar x
  array : ∀ a,a≠varColors→a≠factorColors→N.array a=M.array a

theorem colorSide_frame (v : Bool) (M : Registers Scalar Buffer) (x : Scalar)
    (hN : x≠schedN) (hW : x≠schedW) (hO : x≠schedOffset) :
    (setManyState (colorSideSetup v) M).scalar x=M.scalar x := by
  cases v <;> simp [colorSideSetup,setManyState,Registers.scalar_set_ne _ hN,Registers.scalar_set_ne _ hW,Registers.scalar_set_ne _ hO]

theorem WidthPairData.reframeColor {Q s d f dv de B : ℕ} {M N : Registers Scalar Buffer}
    (h : WidthPairData Q s d f dv de B M) (hb : BoundedLanguage.Bounded B N) (hf : ColorPairFrame M N) :
    WidthPairData Q s d f dv de B N := by
  refine ⟨hb,?_,?_,?_,?_,?_,?_,h.vbound,h.ebound,h.vpow,h.epow⟩
  · exact (hf.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.variables'
  · exact (hf.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.factors
  · exact (hf.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.vwidth
  · exact (hf.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ewidth
  · exact (hf.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.firstLength
  · exact (hf.scalar _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.length

theorem colorPairCompute_run {Q s d f dv de B : ℕ} (hd : 0<d) (hf : 0<f)
    (M : Registers Scalar Buffer) (h : WidthPairData Q s d f dv de B M)
    (xs : List ℕ) (hx : M.array seedBuffer=xs) (hL : xs.length=seedPairLength Q s dv de)
    (hValid : radixValid 2 xs) (ho : M.scalar one=1) (hQ : 0<Q) (hQB : Q≤B) (hs : s≤B)
    (hg : 2^s≤B) (h2 : 2≤B) (hvd : Q*d≤B) (hfe : Q*f≤B) :
    let z := readSeedPair Q s dv de xs
    let vs := fun i => explicitColorSchedule z.1 (nativeCode d dv h.vbound.le i)
    let es := fun i => explicitColorSchedule z.2 (nativeCode f de h.ebound.le i)
    ∃ N u,u≤colorPairCost Q s dv de d f ∧ Run B (colorPairCompute Q s) M N u ∧
      BoundedLanguage.Bounded B N ∧ ColorPairFrame M N ∧
      ArraySpec (tableAt hd vs) (N.array varColors) ∧ ArraySpec (tableAt hf es) (N.array factorColors) := by
  let z := readSeedPair Q s dv de xs
  let V := setManyState (colorSideSetup true) M
  have hVG : setManyGood B (colorSideSetup true) M := by
    change M.scalar variableCount≤B ∧ (M.setScalar schedN (M.scalar variableCount)).scalar vWidth≤B ∧ 0≤B ∧ True
    rw [Registers.scalar_set_ne _ (by decide : vWidth≠schedN)]
    exact ⟨h.bounded.scalar _,h.bounded.scalar _,Nat.zero_le _,trivial⟩
  have hV : Run B (setMany (colorSideSetup true)) M V (setManyCost (colorSideSetup true)) := setMany_run _ _ _ hVG
  have hVb := hV.bounded h.bounded
  have hVn : V.scalar schedN=d := by simp [V,colorSideSetup,setManyState,Expr.eval,h.variables',
      Registers.scalar_set_ne _ (by decide : schedN≠schedW),Registers.scalar_set_ne _ (by decide : schedN≠schedOffset)]
  have hVw : V.scalar schedW=dv := by simp [V,colorSideSetup,setManyState,Expr.eval,h.vwidth,
      Registers.scalar_set_ne _ (by decide : vWidth≠schedN),Registers.scalar_set_ne _ (by decide : schedW≠schedOffset)]
  have hVo : V.scalar schedOffset=0 := by simp [V,colorSideSetup,setManyState,Expr.eval]
  have hSeedV : ∀ t : Fin Q,∀ j : Fin s,∀ l : Fin dv,
      (V.array seedBuffer)[0+t.val*(s*dv)+j.val*dv+l.val]?.getD 0=(z.1 t j l).val := by
    intro t j l
    change (M.array seedBuffer)[0+t.val*(s*dv)+j.val*dv+l.val]?.getD 0=_
    rw [hx]
    exact (readSeed_at (base:=0) (by rw [hL,seedPairLength]; omega) hValid t j l).symm
  have hLenB : seedPairLength Q s dv de≤B := h.length ▸ h.bounded.scalar seedTotalLen
  have hFirstB : Q*(s*dv)≤B := h.firstLength ▸ h.bounded.scalar seedVLen
  have hSecondB : Q*(s*de)≤B := by unfold seedPairLength at hLenB; omega
  have hDvB : s*dv≤B := (Nat.le_mul_of_pos_left _ hQ).trans hFirstB
  have hDeB : s*de≤B := (Nat.le_mul_of_pos_left _ hQ).trans hSecondB
  obtain ⟨W,t,ht,hW,hWb,hWF,hWV⟩ := colorCompute_run hd h.vbound.le z.1 varColors (by decide) V hVb
    ((colorSide_frame true M one (by decide) (by decide) (by decide)).trans ho) hVn hVw hVo
    (by change _≤(M.array seedBuffer).length; rw [hx,hL,seedPairLength]; omega) hSeedV hQB hs hg h2 hvd hDvB
  have hWS (x : Scalar) (hR : ∀ j : Fin 26,schedRoles j≠x) (h1 : x≠allocRem) (h2 : x≠allocZero)
      (h3 : x≠schedN) (h4 : x≠schedW) (h5 : x≠schedOffset) : W.scalar x=M.scalar x :=
    (hWF.scalar x hR h1 h2).trans (colorSide_frame true M x h3 h4 h5)
  have hWf : W.scalar factorCount=f := (hWS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.factors
  have hWe : W.scalar eWidth=de := (hWS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ewidth
  have hWL : W.scalar seedVLen=Q*(s*dv) := (hWS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.firstLength
  let X := setManyState (colorSideSetup false) W
  have hXG : setManyGood B (colorSideSetup false) W := by
    simp (disch := decide) only [colorSideSetup,setManyGood,Expr.Good,Expr.eval,Registers.scalar_set_ne]
    exact ⟨hWb.scalar _,hWb.scalar _,hWb.scalar _,trivial⟩
  have hX : Run B (setMany (colorSideSetup false)) W X (setManyCost (colorSideSetup false)) := setMany_run _ _ _ hXG
  have hXb := hX.bounded hWb
  have hXn : X.scalar schedN=f := by
    simp (disch := decide) only [X,colorSideSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hWf]
  have hXw : X.scalar schedW=de := by
    simp (disch := decide) only [X,colorSideSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hWe]
  have hXo : X.scalar schedOffset=Q*(s*dv) := by
    simp (disch := decide) only [X,colorSideSetup,setManyState,Expr.eval,Registers.scalar_set_ne,Registers.scalar_set_same,hWL]
  have hXArr : X.array seedBuffer=xs := by change W.array seedBuffer=xs; rw [hWF.array _ (by decide)]; exact hx
  have hSeedE : ∀ t : Fin Q,∀ j : Fin s,∀ l : Fin de,
      (X.array seedBuffer)[Q*(s*dv)+t.val*(s*de)+j.val*de+l.val]?.getD 0=(z.2 t j l).val := by
    intro t j l
    rw [hXArr]
    exact (readSeed_at (base:=Q*(s*dv)) (by rw [hL,seedPairLength]) hValid t j l).symm
  obtain ⟨N,u,hu,hN,hNb,hNF,hNE⟩ := colorCompute_run hf h.ebound.le z.2 factorColors (by decide) X hXb
    ((colorSide_frame false W one (by decide) (by decide) (by decide)).trans ((hWS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ho))
    hXn hXw hXo (by rw [hXArr,hL,seedPairLength]) hSeedE hQB hs hg h2 hfe hDeB
  refine ⟨N,setManyCost (colorSideSetup true)+(t+(setManyCost (colorSideSetup false)+u)),by unfold colorPairCost; omega,
    Run.seq hV (Run.seq hW (Run.seq hX hN)),hNb,?_,?_,hNE⟩
  · refine ⟨?_,?_⟩
    · intro x hR h1 h2 h3 h4 h5
      exact (hNF.scalar x hR h1 h2).trans ((colorSide_frame false W x h3 h4 h5).trans (hWS x hR h1 h2 h3 h4 h5))
    · intro a h1 h2
      exact (hNF.array a h2).trans (hWF.array a h1)
  · rw [hNF.array _ (by decide)]
    exact hWV

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
