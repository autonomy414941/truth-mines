module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterReplayData
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.StraightExecution

/-! Actual next-branch consumption, using one indexed mask read and
the exact canonical child construction. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterReplay

open FiniteStackTM2.Structured Sparsification Finset RegisterFlower

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {x y : Reg} (h : x≠y) (v : ℕ) :
    (M.setScalar (r y) v).scalar (r x)=M.scalar (r x) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

omit [DecidableEq A] in
theorem reduction_setControl {r : Roles S} {M : Registers S A} {B m k : ℕ}
    (h : RegisterReduction.Data (reduceRoles r) M B m k) (i : Fin 5) (v : ℕ) :
    RegisterReduction.Data (reduceRoles r) (M.setScalar (r (.control i)) v) B m k := by
  constructor
  · intro x
    simpa [reduceRoles_apply,Registers.scalar_set_ne _ (ne r (by simp : Reg.reduce x≠Reg.control i))] using h.bound x
  · intro x w hx
    simpa [reduceRoles_apply,Registers.scalar_set_ne _ (ne r (by simp : Reg.reduce x≠Reg.control i))] using h.fixed x w hx

theorem takeBranch_exec (r : Roles S) (cur scratch mask : A) (hcs : cur≠scratch) (hcm : cur≠mask) (hsm : scratch≠mask)
    (k B m : ℕ) (threshold : ℕ→ℕ) (F : ClauseFamily (Fin m))
    (hw : ∀ c∈F, c.card≤k) (hpos : ∀ i, 0<threshold i)
    (M : Registers S A) (b : FlowerBranch) (bs : List FlowerBranch)
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : StateData r M cur scratch mask B m k F (b::bs))
    (j p z : ℕ) (hj : M.scalar (r (.reduce (.flower 23)))=j) (hz : M.scalar (r (.reduce (.flower 35)))=z)
    (hchosen : EncodedChosen k F threshold j p z) :
    let w := flowerOfCode k F threshold j p z hchosen.pair hchosen.valid
    ∃ N t, t≤RegisterReduction.childCost B m k+40*(B+3) ∧ RegExec (takeBranch r cur scratch mask k) M N t ∧
      StateData r N cur scratch mask B m k (w.child b) bs := by
  dsimp
  let w := flowerOfCode k F threshold j p z hchosen.pair hchosen.valid
  let i := M.scalar (r (.control 0))
  have hi : i<(M.array mask).length := by
    have he := congrArg List.length h.control.suffix
    simp only [List.length_drop,List.map_cons,List.length_cons,List.length_map] at he
    change (M.array mask).length-i=bs.length+1 at he
    omega
  have he := List.drop_eq_getElem_cons hi
  have he' : ((M.array mask)[i] :: (M.array mask).drop (i+1))=branchCode b::bs.map branchCode := by
    rw [← he]
    exact h.control.suffix
  have hbit : (M.array mask)[i]=branchCode b := (List.cons.inj he').1
  have htail : (M.array mask).drop (i+1)=bs.map branchCode := (List.cons.inj he').2
  let P := M.setScalar (r (.control 4)) (branchCode b)
  let t := (2*M.scalar (r (.control 4))+1)+(9*(encodeCells (M.array mask)).length+10*i+10)
  have h₁ : RegExec (.get mask (r (.control 0)) (r (.control 4)) (ne r (by decide))) M P t := by
    apply RegCmd.evalStraight_correct
    simp [RegCmd.evalStraight,P,t,i,hi,hbit]
  have hPR : RegisterReduction.Data (reduceRoles r) P B m k := reduction_setControl h.reduction 4 _
  have hPj : P.scalar (r (.reduce (.flower 23)))=j := by simp [P,hj]
  have hPz : P.scalar (r (.reduce (.flower 35)))=z := by simp [P,hz]
  obtain ⟨Q,u,hu,h₂,hQR,hQF,hQB⟩ := RegisterReduction.child_exec (reduceRoles r) cur scratch hcs k B m
    F hw threshold hpos P h.family h.buffer hB hmB hPR j p z hPj hPz hchosen b
  have hQcontrol (l : Fin 5) : Q.scalar (r (.control l))=P.scalar (r (.control l)) :=
    h₂.scalar_preserved _ (RegisterReduction.child_writesScalar _ cur scratch k b _
      (fun j => ne r (by change Reg.reduce j ≠ Reg.control l; simp)))
  have hQmask : Q.array mask=M.array mask :=
    h₂.array_preserved _ (RegisterReduction.child_writesArray _ cur scratch k b mask hcm hsm)
  have hif : RegExec (.ifNonzero (r (.control 4))
      (RegisterReduction.child (reduceRoles r) cur scratch k .petals)
      (RegisterReduction.child (reduceRoles r) cur scratch k .heart)) P Q (1+u) := by
    cases b
    · exact RegExec.ifFalse (by simp [P,branchCode]) h₂
    · exact RegExec.ifTrue (by simp [P,branchCode]) h₂
  have hQ0 : Q.scalar (r (.control 0))=i := by rw [hQcontrol]; simp [P,i]
  have hQ1 : Q.scalar (r (.control 1))=bs.length+1 := by
    rw [hQcontrol]
    simpa [P] using h.control.remaining
  have hQ2 : Q.scalar (r (.control 2))=1 := by rw [hQcontrol]; simp [P,h.control.running]
  let V := Q.setScalar (r (.control 0)) (i+1)
  let N := V.setScalar (r (.control 1)) bs.length
  have h₃ : RegExec (.inc (r (.control 0))) Q V 1 := by simpa [V,hQ0] using RegExec.inc Q (r (.control 0))
  have h₄ : RegExec (.dec (r (.control 1))) V N 1 := by
    simpa [N,V,hQ1] using RegExec.dec V (r (.control 1))
  have hh : RegExec (takeBranch r cur scratch mask k) M N (t+(1+u+(1+1))) :=
    RegExec.seq h₁ (RegExec.seq hif (RegExec.seq h₃ h₄))
  have hQb (l : Fin 5) : Q.scalar (r (.control l))≤B := by
    rw [hQcontrol]
    by_cases hl : l=4
    · subst l; cases b <;> simp [P,branchCode] ; omega
    · simpa [P,Registers.scalar_set_ne _ (ne r (fun he => hl (Reg.control.inj he)))] using h.control.bound l
  have hNdata : ControlData r N mask B bs := by
    constructor
    · intro l
      by_cases h0 : l=0
      · subst l; simp [N,V]; have := h.control.maskLength; omega
      by_cases h1 : l=1
      · subst l; simp [N]; have := h.control.bound 1; rw [h.control.remaining,List.length_cons] at this; omega
      simpa [N,V,Registers.scalar_set_ne _ (ne r (fun he => h0 (Reg.control.inj he))),
        Registers.scalar_set_ne _ (ne r (fun he => h1 (Reg.control.inj he)))] using hQb l
    · simpa [N,V,hQmask] using h.control.maskLength
    · simpa [N,V,hQmask] using h.control.maskBound
    · simp [N,V,hQmask]; omega
    · simpa [N,V,hQmask] using htail
    · simp [N]
    · simp [N,V,hQ2]
  refine ⟨N,t+(1+u+(1+1)),?_,hh,⟨reduction_setControl (reduction_setControl hQR 0 _) 1 _,
    hQF,hQB,hNdata⟩⟩
  have hsize : (encodeCells (M.array mask)).length≤2*B := by
    exact (encodeCells_length_le_of_all_le _ 1 h.control.maskBound).trans (by
      have := h.control.maskLength; omega)
  have hctrl := h.control.bound 4
  have hidx := h.control.bound 0
  have ht' : t≤40*(B+3)-3 := by dsimp [t,i]; omega
  omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterReplay
