module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterReplayLoop
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterVisit

/-! Reusable actual replay payload, with a read-only retained root.
The enumeration controls and the mask are outside the replay's write
set, so sparse enumeration visits every word without rebuilding a tree. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterReplay

open FiniteStackTM2.Structured Sparsification Finset

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq S] [DecidableEq A] in
theorem replay_writesScalar (r : Roles S) (cur scratch mask : A) (k : ℕ) (threshold : ℕ→ℕ) (x : S)
    (h : ∀ i : Reg, r i ≠ x) : ¬ (replay r cur scratch mask k threshold).writesScalar x := by
  have hf := RegisterReduction.findFlower_writesScalar (reduceRoles r) cur k threshold x
    (fun i => h (.reduce (.flower i)))
  have hh := RegisterReduction.child_writesScalar (reduceRoles r) cur scratch k .heart x (fun i => h (.reduce i))
  have hp := RegisterReduction.child_writesScalar (reduceRoles r) cur scratch k .petals x (fun i => h (.reduce i))
  simp [replay,body,handle,takeBranch,advance,stopTrue,stopFalse,RegCmd.writesScalar,hf,hh,hp,
    h (.control 0),h (.control 1),h (.control 2),h (.control 3),h (.control 4)]

omit [DecidableEq S] [DecidableEq A] in
theorem replay_writesArray (r : Roles S) (cur scratch mask x : A) (k : ℕ) (threshold : ℕ→ℕ)
    (hc : cur≠x) (hs : scratch≠x) : ¬(replay r cur scratch mask k threshold).writesArray x := by
  simp [replay,body,handle,takeBranch,advance,stopTrue,stopFalse,RegCmd.writesArray,
    RegisterReduction.findFlower_writesArray,RegisterReduction.child_writesArray _ _ _ _ _ _ hc hs]

def reset (r : Roles S) (len : S) (hne : len≠r (.control 1)) : RegCmd S A :=
  .seq (.clear (r (.control 0))) (.seq (.copy len (r (.control 1)) hne)
    (.seq (.clear (r (.control 2))) (.seq (.inc (r (.control 2)))
      (.seq (.clear (r (.control 3))) (.clear (r (.control 4)))))))

def wordOfBits (xs : List Bool) : List FlowerBranch :=
  xs.map fun b => if b then .petals else .heart

theorem branchCode_wordOfBits (xs : List Bool) : (wordOfBits xs).map branchCode=xs.map Bool.toNat := by
  induction xs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [wordOfBits,branchCode, List.map_map] at ih ⊢

omit [DecidableEq S] [DecidableEq A] in
theorem reset_writesScalar (r : Roles S) (len x : S) (hne : len≠r (.control 1))
    (h : ∀ i : Fin 5, r (.control i)≠x) : ¬(reset r len hne : RegCmd S A).writesScalar x := by
  simp [reset,RegCmd.writesScalar,h 0,h 1,h 2,h 3,h 4]

omit [DecidableEq S] [DecidableEq A] in
theorem reset_writesArray (r : Roles S) (len : S) (hne : len≠r (.control 1)) (x : A) :
    ¬(reset r len hne : RegCmd S A).writesArray x := by
  simp [reset,RegCmd.writesArray]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {x y : Reg} (h : x≠y) (v : ℕ) :
    (M.setScalar (r y) v).scalar (r x)=M.scalar (r x) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

def resetState (r : Roles S) (len : S) (M : Registers S A) : Registers S A :=
  ((((M.setScalar (r (.control 0)) 0).setScalar (r (.control 1)) (M.scalar len)).setScalar
    (r (.control 2)) 1).setScalar (r (.control 3)) 0).setScalar (r (.control 4)) 0

theorem reset_exec (r : Roles S) (len : S) (hne : ∀ i : Fin 5, r (.control i)≠len)
    (B : ℕ) (hb : 1≤B) (M : Registers S A) (mask : A) (xs : List Bool)
    (hL : M.scalar len=xs.length) (hLB : xs.length≤B) (hA : M.array mask=xs.map Bool.toNat)
    (hB : ∀ i : Fin 5, M.scalar (r (.control i))≤B) :
    ∃ t≤30*(B+3), RegExec (reset r len (Ne.symm (hne 1))) M (resetState r len M) t ∧
      ControlData r (resetState r len M) mask B (wordOfBits xs) := by
  let t := (2*M.scalar (r (.control 0))+1)+
    (((2*M.scalar (r (.control 1))+1)+(5*M.scalar len+2))+
    ((2*M.scalar (r (.control 2))+1)+(1+
    ((2*M.scalar (r (.control 3))+1)+(2*M.scalar (r (.control 4))+1)))))
  refine ⟨t,?_,?_,?_⟩
  · dsimp [t]; have := hB 0; have := hB 1; have := hB 2; have := hB 3; have := hB 4; omega
  · apply RegCmd.evalStraight_correct
    simp [reset,resetState,RegCmd.evalStraight,t,Registers.setScalar_idem,
      Registers.scalar_set_ne _ (Ne.symm (hne 0))]
  · constructor
    · intro i; fin_cases i <;> simp [resetState,hL] <;> omega
    · simpa [resetState,hA] using hLB
    · intro x hx
      rw [show (resetState r len M).array mask=M.array mask from rfl,hA] at hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
      cases b <;> decide
    · simp [resetState]
    · simp [resetState,hA,branchCode_wordOfBits]
    · simp [resetState,wordOfBits,hL]
    · simp [resetState]

def fromRoot (r : Roles S) (root cur scratch mask : A) (len : S) (hne : len≠r (.control 1))
    (k : ℕ) (threshold : ℕ→ℕ) : RegCmd S A :=
  .seq (RegisterFamilyCopy.copy (RegisterReduction.copyRoles (reduceRoles r)) root cur)
    (.seq (reset r len hne) (replay r cur scratch mask k threshold))

omit [DecidableEq S] [DecidableEq A] in
theorem fromRoot_writesScalar (r : Roles S) (root cur scratch mask : A) (len x : S)
    (hne : len≠r (.control 1)) (k : ℕ) (threshold : ℕ→ℕ) (h : ∀ i : Reg, r i≠x) :
    ¬ (fromRoot r root cur scratch mask len hne k threshold : RegCmd S A).writesScalar x := by
  have hc := RegisterFamilyCopy.copy_writesScalar (RegisterReduction.copyRoles (reduceRoles r)) root cur x
    (h (.reduce (.copy 0))) (h (.reduce (.copy 1))) (h (.reduce (.copy 2)))
  simp [fromRoot,RegCmd.writesScalar,hc,reset_writesScalar _ len x hne (fun i => h (.control i)),
    replay_writesScalar _ _ _ _ _ _ _ h]

omit [DecidableEq S] [DecidableEq A] in
theorem fromRoot_writesArray (r : Roles S) (root cur scratch mask x : A) (len : S)
    (hne : len≠r (.control 1)) (k : ℕ) (threshold : ℕ→ℕ) (hc : cur≠x) (hs : scratch≠x) :
    ¬(fromRoot r root cur scratch mask len hne k threshold : RegCmd S A).writesArray x := by
  simp [fromRoot,RegCmd.writesArray,RegisterFamilyCopy.copy_writesArray _ root cur x hc,
    reset_writesArray,replay_writesArray _ _ _ _ _ _ _ hc hs]

def fromRootCost (B m k D : ℕ) : ℕ :=
  20*(B+3)+(60*(B+3)+3)*B+1+30*(B+3)+replayCost B m k*(D+1)+1

theorem fromRoot_exec (r : Roles S) (root cur scratch mask : A) (len : S)
    (hne : ∀ i : Reg, r i≠len) (hrc : root≠cur) (hcs : cur≠scratch) (hcm : cur≠mask) (hsm : scratch≠mask)
    (k B m : ℕ) (threshold : ℕ→ℕ) (hpos : ∀ i, 0<threshold i)
    (hTB : ∀ i≤k, threshold i≤B) (hkB : k≤B)
    (F : ClauseFamily (Fin m)) (T : Tree threshold F) (hT : canonicalTree (k := k) T)
    (hw : ∀ c∈F, c.card≤k) (M : Registers S A) (xs : List Bool)
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B)
    (hR : RegisterReduction.Data (reduceRoles r) M B m k)
    (hC : ∀ i : Fin 5, M.scalar (r (.control i))≤B)
    (hF : FamilyBits k F (M.array root)) (hc : RegisterReduction.Buffer m k (M.array cur))
    (hs : RegisterReduction.Buffer m k (M.array scratch))
    (hL : M.scalar len=xs.length) (hLB : xs.length≤B) (hA : M.array mask=xs.map Bool.toNat) :
    ∃ N t, t≤fromRootCost B m k xs.length ∧
      RegExec (fromRoot r root cur scratch mask len (Ne.symm (hne (.control 1))) k threshold) M N t ∧
      Output r N cur scratch B m k (treeReplay T (wordOfBits xs)) := by
  obtain ⟨P,t,ht,h₁,hPR,_,hPF⟩ := RegisterReduction.copyFamily_exec (reduceRoles r) root cur hrc k B m
    F M hF (hc.prefix F) hB hmB hR
  have ha (a : A) (h : cur≠a) : P.array a=M.array a := h₁.array_preserved a
    (RegisterFamilyCopy.copy_writesArray _ root cur a h)
  have hsc (q : S) (hq : ∀ i : Reg, r i≠q) : P.scalar q=M.scalar q :=
    h₁.scalar_preserved q (RegisterFamilyCopy.copy_writesScalar _ root cur q
      (hq (.reduce (.copy 0))) (hq (.reduce (.copy 1))) (hq (.reduce (.copy 2))))
  have hPC (i : Fin 5) : P.scalar (r (.control i))≤B := by
    rw [h₁.scalar_preserved _ (RegisterFamilyCopy.copy_writesScalar _ root cur _
      (ne r (by change Reg.reduce (.copy 0) ≠ Reg.control i; simp))
      (ne r (by change Reg.reduce (.copy 1) ≠ Reg.control i; simp))
      (ne r (by change Reg.reduce (.copy 2) ≠ Reg.control i; simp)))]
    exact hC i
  obtain ⟨u,hu,h₂,hQC⟩ := reset_exec r len (fun i => hne (.control i)) B (by omega) P mask xs
    ((hsc len hne).trans hL) hLB ((ha mask hcm).trans hA) hPC
  let Q := resetState r len P
  have hQR : RegisterReduction.Data (reduceRoles r) Q B m k := by
    have h := reduction_setControl (reduction_setControl (reduction_setControl
      (reduction_setControl (reduction_setControl hPR 0 0) 1 (P.scalar len)) 2 1) 3 0) 4 0
    exact h
  have hQ : StateData r Q cur scratch mask B m k F (wordOfBits xs) :=
    ⟨hQR,hPF,by change RegisterReduction.Buffer m k (P.array scratch); rwa [ha scratch hcs],hQC⟩
  obtain ⟨N,v,hv,h₃,hN⟩ := replay_exec r cur scratch mask hcs hcm hsm k B m threshold hpos hTB hkB
    F T hT hw Q (wordOfBits xs) hB hmB hQ
  refine ⟨N,t+(u+v),?_,RegExec.seq h₁ (RegExec.seq h₂ h₃),hN⟩
  have ht' := ht.trans (show 20*(B+3)+(60*(B+3)+3)*clauseBase m^k+1≤20*(B+3)+(60*(B+3)+3)*B+1 from by
    gcongr)
  simp only [wordOfBits,List.length_map] at hv
  unfold fromRootCost
  omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterReplay
