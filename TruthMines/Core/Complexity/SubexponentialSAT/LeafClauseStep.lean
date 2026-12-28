module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafClauseGuard
public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomialInit

/-! The genuine clause accumulator: select a slot, compute its signed
literal, multiply that polynomial, and advance the scale power.
No inactive slot calls the mathematical incidence inverse. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary ModularPolynomial
open scoped Polynomial Classical BigOperators

structure ReadyBuffer (p J : ℕ) (M : Registers Scalar Buffer) (a : Buffer) : Prop where
  length : (M.array a).length=J
  residue : ∀ x∈M.array a,x<p

theorem ReadyBuffer.ofCoeffs {p J : ℕ} [Fact p.Prime] {M : Registers Scalar Buffer} {a : Buffer}
    {P : Polynomial (ZMod p)} (h : Coeffs J P (M.array a)) : ReadyBuffer p J M a :=
  ⟨h.length,h.residue⟩
theorem ReadyBuffer.prefix {p J : ℕ} [Fact p.Prime] {M : Registers Scalar Buffer} {a : Buffer}
    (h : ReadyBuffer p J M a) (P : Polynomial (ZMod p)) : Prefix J 0 P (M.array a) :=
  ⟨h.length,h.residue,by omega⟩
theorem ReadyBuffer.reframe {p J : ℕ} {M N : Registers Scalar Buffer} {a : Buffer}
    (h : ReadyBuffer p J M a) (he : N.array a=M.array a) : ReadyBuffer p J N a := by
  exact ⟨he ▸ h.length,fun x hx => h.residue x (he ▸ hx)⟩

theorem static_set {M : Registers Scalar Buffer} {s : Scalar} (v : ℕ) (hs : s∉sourceScalars) :
    StaticFrame M (M.setScalar s v) := by
  refine ⟨?_,fun a _ => rfl⟩
  intro a ha
  have hne : a≠s := by intro he; subst a; exact hs ha
  exact Registers.scalar_set_ne _ hne _

def scratchBuffers : List Buffer := [shifted,literal,polyScratch]
structure ClauseState {d k Q g b R : ℕ} (C : Context d k Q g b) (G : GroupContext C R)
    (p J B : ℕ) [Fact p.Prime] (c : Fin ((clauseBase (2*d))^k)) (P : Polynomial (ZMod p))
    (z : ZMod p) (M : Registers Scalar Buffer) : Prop where
  input : InputData C G p J B M
  clause' : M.scalar clause=c.val
  acc : Coeffs J P (M.array clauseProduct)
  power : M.scalar scalePower=z.val
  scratch : ∀ a∈scratchBuffers,ReadyBuffer p J M a

structure ClauseFrame (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ s,s≠selected→s≠scalePower→s∉LiteralPolynomialMachine.changed literalRoles→
    (∀ j : Fin 12,mulRoles j≠s)→N.scalar s=M.scalar s
  array : ∀ a,a≠shifted→a≠literal→a≠clauseProduct→a≠polyScratch→N.array a=M.array a

theorem ClauseFrame.trans {M N P : Registers Scalar Buffer} (h : ClauseFrame M N) (h' : ClauseFrame N P) :
    ClauseFrame M P :=
  ⟨fun s h1 h2 h3 h4 => (h'.scalar s h1 h2 h3 h4).trans (h.scalar s h1 h2 h3 h4),
    fun a h1 h2 h3 h4 => (h'.array a h1 h2 h3 h4).trans (h.array a h1 h2 h3 h4)⟩

def literalProgram (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  LiteralPolynomialMachine.compute literalRoles ((g*g)^Q) E g R t

def clauseActive (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (literalProgram Q g R t E) (.seq
    (ProductUpdate.update productRoles clauseProduct literal polyScratch)
    (.set scalePower (modMul modulus (.reg scalePower) (.reg scale))))

def clauseStep (Q g R t E : ℕ) : Stmt Scalar Buffer :=
  .seq (.set selected clauseGuard) (.ifNonzero selected (clauseActive Q g R t E) .skip)

def literalCost (Q g R t E K J : ℕ) : ℕ :=
  setManyCost (TargetLoad.setup localRoles slot t)+setManyCost (LiteralPolynomialMachine.shiftSetup literalRoles)+
    (ShiftCoefficientMachine.coeffCost shiftCoeffRoles ((g*g)^Q) E g R t K+12)*J+1+
    setManyCost (LiteralPolynomialMachine.affineSetup literalRoles)+((Affine.expr affineRoles shifted).slots+11)*J+1

def productCost (J : ℕ) : ℕ :=
  2*setManyCost (ProductUpdate.setup (A:=Buffer) productRoles)+(12*J+8)*J+1+13*J+1

def clauseStepCost (Q g R t E K J : ℕ) : ℕ :=
  clauseGuard.slots+2+literalCost Q g R t E K J+productCost J+
    (modMul modulus (.reg scalePower) (.reg scale) : Expr Scalar Buffer).slots+2

theorem clause_step_run {d k Q g b R p J B : ℕ} [Fact p.Prime] (C : Context d k Q g b)
    (G : GroupContext C R) (c : Fin ((clauseBase (2*d))^k)) (P : Polynomial (ZMod p))
    (z : ZMod p) (M : Registers Scalar Buffer)
    (w : Fin ((clauseBase (2*d))^k*(2*d))) (h : ClauseState C G p J B c P z M)
    (hw : M.scalar slot=w.val) :
    let S : ZMod p := (localScale (α:=Fin g) (Q:=Q) R : ℕ)
    let f := rectLiteralFactor C.hd C.G C.hw S (G.shift p) c w
    let z' := if inClause C.hd C.G c w then z*S else z
    ∃ N u,u≤clauseStepCost Q g R G.t.val (exceptionalModes (Fin g) Q R).card ((clauseBase (2*d))^k*(2*d)) J ∧
      Run B (clauseStep Q g R G.t.val (exceptionalModes (Fin g) Q R).card) M N u ∧
      ClauseState C G p J B c (P*f) z' N ∧ N.scalar slot=M.scalar slot ∧ N.scalar slotRem=M.scalar slotRem ∧ ClauseFrame M N := by
  dsimp only
  let S : ZMod p := (localScale (α:=Fin g) (Q:=Q) R : ℕ)
  let E := (exceptionalModes (Fin g) Q R).card
  obtain ⟨hg,hv⟩ := clauseGuard_eval h.input w c hw h.clause'
  let V := M.setScalar selected (clauseGuard.eval M)
  have hVrun : Run B (.set selected clauseGuard) M V (clauseGuard.slots+1) := Run.set M _ _ hg
  have hV := h.input.reframe (hVrun.bounded h.input.bounded) (static_set _ (by decide))
  have hVc : V.scalar clause=c.val := by simpa [V,Registers.scalar_set_ne _ (by decide : clause≠selected)] using h.clause'
  have hVw : V.scalar slot=w.val := by simpa [V,Registers.scalar_set_ne _ (by decide : slot≠selected)] using hw
  have hVr : V.scalar slotRem=M.scalar slotRem := Registers.scalar_set_ne _ (by decide) _
  have hVz : V.scalar scalePower=z.val := by simpa [V,Registers.scalar_set_ne _ (by decide : scalePower≠selected)] using h.power
  have hSel : V.scalar selected=(decide (inClause C.hd C.G c w)).toNat := by simp [V,hv]
  by_cases hHit : inClause C.hd C.G c w
  · have ha := hHit.1
    let i := rectIncidence C.hd C.G C.hw w ha
    let F := Affine.polynomial ((familyIncidences C.G).positive i) S (G.shift p i)
    have hF : rectLiteralFactor C.hd C.G C.hw S (G.shift p) c w=F := by
      have hZ := rectSign_incidence C.hd C.G C.hw i
      rw [rectIncidence_slot C.hd C.G C.hw w ha] at hZ
      have hB : decide (w.val%2=1)=(familyIncidences C.G).positive i := by
        rw [hZ]; cases (familyIncidences C.G).positive i <;> decide
      have hh : rectActive (k:=k) C.G w=true ∧ rectFactor C.hd w=c := hHit
      unfold rectLiteralFactor
      rw [dite_eq_left hh]
      rw [hB]
    have hShift := h.scratch shifted (by decide)
    have hLit := h.scratch literal (by decide)
    obtain ⟨W,t,ht,hW,hWI,hWF,hWShift,hWLit⟩ := literal_run C G V hV w ha hVw hShift.length hShift.residue hLit.length
    have hWP : W.scalar scalePower=z.val := (hWF.scalar _ (by decide)).trans hVz
    have hWC : W.scalar clause=c.val := (hWF.scalar _ (by decide)).trans hVc
    have hWS : W.scalar slot=w.val := (hWF.scalar _ (by decide)).trans hVw
    have hWR : W.scalar slotRem=M.scalar slotRem := (hWF.scalar _ (by decide)).trans hVr
    have hWA : Coeffs J P (W.array clauseProduct) := by rw [hWF.array _ (by decide) (by decide)]; exact h.acc
    have hTmp : ReadyBuffer p J W polyScratch := (h.scratch polyScratch (by decide)).reframe (hWF.array _ (by decide) (by decide))
    obtain ⟨Y,u,hu,hY,hYb,hYF,hYP,hYT⟩ := ProductUpdate.update_run productRoles clauseProduct literal polyScratch P F W B
      hWI.bounded hWI.boundSquare hWI.length hWI.one' hWI.prime hWA hWLit (hTmp.prefix _) (by decide) (by decide) (by decide) mul_length
    have hYI := hWI.reframe hYb (product_preserves_source hY (sourceArray_ne (by decide)) (sourceArray_ne (by decide)) hYF)
    have hYPow := (hYF.scalar scalePower (by decide)).trans hWP
    obtain ⟨hZG,hZV⟩ := modMul_correct (p:=p) modulus (.reg scalePower) (.reg scale) z S Y B hYb hYI.prime
      (by have := hYI.boundSquare; nlinarith) (hYb.scalar _) (hYb.scalar _) hYPow hYI.scale'
    let N := Y.setScalar scalePower (z*S).val
    have hN : Run B (.set scalePower (modMul modulus (.reg scalePower) (.reg scale))) Y N
        ((modMul modulus (.reg scalePower) (.reg scale) : Expr Scalar Buffer).slots+1) := by
      simpa only [N,hZV] using Run.set Y scalePower _ hZG
    have hNI := hYI.reframe (hN.bounded hYb) (static_set _ (by decide))
    have hAct : Run B (clauseActive Q g R G.t.val E) V N
        (t+(u+((modMul modulus (.reg scalePower) (.reg scale) : Expr Scalar Buffer).slots+1))) :=
      Run.seq hW (Run.seq hY hN)
    refine ⟨N,_,?_,Run.seq hVrun (Run.ifTrue (by simp [hSel,hHit]) hAct),?_,?_,?_,?_⟩
    · unfold clauseStepCost literalCost productCost at *
      omega
    · rw [show (if inClause C.hd C.G c w then z*S else z)=z*S by rw [ite_eq_left hHit],hF]
      refine ⟨hNI,?_,hYP,by simp [N],?_⟩
      · rw [show N.scalar clause=Y.scalar clause from Registers.scalar_set_ne _ (by decide) _,hYF.scalar clause (by decide),hWC]
      · intro a ha'
        simp only [scratchBuffers,List.mem_cons,List.not_mem_nil,or_false] at ha'
        rcases ha' with rfl|rfl|rfl
        · exact (ReadyBuffer.ofCoeffs hWShift).reframe (hYF.array _ (by decide) (by decide))
        · exact (ReadyBuffer.ofCoeffs hWLit).reframe (hYF.array _ (by decide) (by decide))
        · exact ReadyBuffer.ofCoeffs hYT
    · rw [show N.scalar slot=Y.scalar slot from Registers.scalar_set_ne _ (by decide) _,hYF.scalar slot (by decide),hWS,hw]
    · rw [show N.scalar slotRem=Y.scalar slotRem from Registers.scalar_set_ne _ (by decide) _,hYF.scalar slotRem (by decide),hWR]
    · refine ⟨?_,?_⟩
      · intro s h1 h2 h3 h4
        rw [show N.scalar s=Y.scalar s from Registers.scalar_set_ne _ h2 _,hYF.scalar s h4,hWF.scalar s h3]
        exact Registers.scalar_set_ne _ h1 _
      · intro a h1 h2 h3 h4
        change Y.array a=M.array a
        rw [hYF.array a h3 h4,hWF.array a h1 h2]
        rfl
  · have hn : ¬(rectActive (k:=k) C.G w=true ∧ rectFactor C.hd w=c) := hHit
    have hf : rectLiteralFactor C.hd C.G C.hw S (G.shift p) c w=1 := by simp [rectLiteralFactor,hn]
    refine ⟨V,clauseGuard.slots+1+2,?_,Run.seq hVrun (Run.ifFalse (by simp [hSel,hHit]) (Run.skip V)),?_,?_,hVr,?_⟩
    · unfold clauseStepCost
      omega
    · rw [ite_eq_right hHit,hf,mul_one]
      exact ⟨hV,hVc,h.acc,hVz,fun a ha => (h.scratch a ha).reframe rfl⟩
    · exact hVw.trans hw.symm
    · exact ⟨fun s h1 _ _ _ => Registers.scalar_set_ne _ h1 _,fun _ _ _ _ _ => rfl⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
