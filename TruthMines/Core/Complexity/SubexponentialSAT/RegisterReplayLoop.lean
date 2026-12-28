module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterReplayStep

/-! Complete actual replay of a canonical IPZ reduction tree.
A leaf stops even with padded choices left; an exhausted word at an
internal node is rejected rather than counted as a leaf. -/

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

def stop (r : Roles S) (b : Bool) : RegCmd S A :=
  if b then stopTrue r else stopFalse r

def stoppedState (r : Roles S) (M : Registers S A) (b : Bool) : Registers S A :=
  (M.setScalar (r (.control 3)) b.toNat).setScalar (r (.control 2)) 0

theorem stop_exec (r : Roles S) (M : Registers S A) (B : ℕ) (b : Bool)
    (hb : ∀ i : Fin 5, M.scalar (r (.control i))≤B) :
    ∃ t≤10*(B+3), RegExec (stop r b) M (stoppedState r M b) t := by
  cases b
  · refine ⟨(2*M.scalar (r (.control 3))+1)+(2*M.scalar (r (.control 2))+1),?_,?_⟩
    · have := hb 3; have := hb 2; omega
    · apply RegCmd.evalStraight_correct
      simp [stop,stopFalse,stoppedState,RegCmd.evalStraight,Registers.scalar_set_ne _ (ne r (by decide : Reg.control 2≠Reg.control 3))]
  · refine ⟨(2*M.scalar (r (.control 3))+1)+(1+(2*M.scalar (r (.control 2))+1)),?_,?_⟩
    · have := hb 3; have := hb 2; omega
    · apply RegCmd.evalStraight_correct
      simp [stop,stopTrue,stoppedState,RegCmd.evalStraight,Registers.setScalar_idem,
        Registers.scalar_set_ne _ (ne r (by decide : Reg.control 2≠Reg.control 3))]

structure Output (r : Roles S) (M : Registers S A) (cur scratch : A) (B m k : ℕ)
    (expected : Option (ClauseFamily (Fin m))) : Prop where
  reduction : RegisterReduction.Data (reduceRoles r) M B m k
  buffer : RegisterReduction.Buffer m k (M.array scratch)
  controlBound : ∀ i : Fin 5, M.scalar (r (.control i))≤B
  stopped : M.scalar (r (.control 2))=0
  result : match expected with
    | some F => M.scalar (r (.control 3))=1 ∧ FamilyBits k F (M.array cur)
    | none => M.scalar (r (.control 3))=0 ∧ ∃ F : ClauseFamily (Fin m), FamilyBits k F (M.array cur)

omit [DecidableEq A] in
private theorem stopControlBound (r : Roles S) (M : Registers S A) (B : ℕ)
    (hb : 1≤B) (h : ∀ i : Fin 5, M.scalar (r (.control i))≤B) (b : Bool) :
    ∀ i : Fin 5, (stoppedState r M b).scalar (r (.control i))≤B := by
  intro i
  by_cases h2 : i=2
  · subst i; simp [stoppedState]
  by_cases h3 : i=3
  · subst i; simp [stoppedState,Registers.scalar_set_ne _ (ne r (by decide : Reg.control 3≠Reg.control 2))]
    cases b <;> simp ; omega
  simpa [stoppedState,Registers.scalar_set_ne _ (ne r (fun he => h2 (Reg.control.inj he))),
    Registers.scalar_set_ne _ (ne r (fun he => h3 (Reg.control.inj he)))] using h i

omit [DecidableEq A] in
theorem stopOutput_true (r : Roles S) (M : Registers S A) (cur scratch mask : A) (B m k : ℕ)
    (F : ClauseFamily (Fin m)) (word : List FlowerBranch)
    (h : StateData r M cur scratch mask B m k F word) (hb : 1≤B) :
    Output r (stoppedState r M true) cur scratch B m k (some F) :=
  ⟨reduction_setControl (reduction_setControl h.reduction 3 1) 2 0,
    h.buffer,stopControlBound r M B hb h.control.bound true,by simp [stoppedState],
    by exact ⟨by simp [stoppedState,Registers.scalar_set_ne _ (ne r (by decide : Reg.control 3≠Reg.control 2))],h.family⟩⟩

omit [DecidableEq A] in
theorem stopOutput_false (r : Roles S) (M : Registers S A) (cur scratch mask : A) (B m k : ℕ)
    (F : ClauseFamily (Fin m)) (word : List FlowerBranch)
    (h : StateData r M cur scratch mask B m k F word) (hb : 1≤B) :
    Output r (stoppedState r M false) cur scratch B m k none :=
  ⟨reduction_setControl (reduction_setControl h.reduction 3 0) 2 0,
    h.buffer,stopControlBound r M B hb h.control.bound false,by simp [stoppedState],
    by exact ⟨by simp [stoppedState,Registers.scalar_set_ne _ (ne r (by decide : Reg.control 3≠Reg.control 2))],F,h.family⟩⟩

/-- Actual complete branch-word replay, with a uniform polynomial
bound per word position. All selected flowers match the same
canonical mathematical tree. -/
theorem replay_exec (r : Roles S) (cur scratch mask : A) (hcs : cur≠scratch) (hcm : cur≠mask) (hsm : scratch≠mask)
    (k B m : ℕ) (threshold : ℕ→ℕ) (hpos : ∀ i, 0<threshold i)
    (hTB : ∀ i≤k, threshold i≤B) (hkB : k≤B)
    (F : ClauseFamily (Fin m)) (T : Tree threshold F) (hT : canonicalTree (k := k) T)
    (hw : ∀ c∈F, c.card≤k) (M : Registers S A) (word : List FlowerBranch)
    (hB : (clauseBase m)^k≤B) (hmB : m+2≤B) (h : StateData r M cur scratch mask B m k F word) :
    ∃ N t, t≤replayCost B m k*(word.length+1)+1 ∧ RegExec (replay r cur scratch mask k threshold) M N t ∧
      Output r N cur scratch B m k (treeReplay T word) := by
  induction T generalizing M word with
  | leaf F hnf =>
    obtain ⟨P,t,ht,h₁,hP,hsel⟩ := findState_exec r cur scratch mask k B m threshold F hw hpos hTB hkB M word hB hmB h
    have hf : P.scalar (r (.reduce (.flower 34)))=0 := by
      rcases hsel with ⟨hf,_⟩|⟨hf,hchosen⟩
      · exact hf
      · exact False.elim (hnf ⟨flowerOfCode k F threshold _ _ _ hchosen.pair hchosen.valid⟩)
    let N := stoppedState r P true
    obtain ⟨u,hu,h₂⟩ := stop_exec r P B true hP.control.bound
    have hbody : RegExec (body r cur scratch mask k threshold) M N (t+(1+u)) :=
      RegExec.seq h₁ (RegExec.ifFalse hf h₂)
    have hN := stopOutput_true r P cur scratch mask B m k F word hP (by omega)
    have hh : RegExec (replay r cur scratch mask k threshold) M N (1+(t+(1+u))+1) :=
      RegExec.whileTrue (by rw [h.control.running]; decide) hbody (RegExec.whileFalse hN.stopped)
    refine ⟨N,_,?_,hh,hN⟩
    have hc : 1+(t+(1+u))≤replayCost B m k := by unfold replayCost; omega
    have hh := Nat.le_mul_of_pos_right (replayCost B m k) (by omega : 0<word.length+1)
    omega
  | @branch F w hchosen H P ihH ihP =>
    obtain ⟨hcanon,hH,hP'⟩ := hT
    obtain ⟨z',henc,hheart⟩ := hcanon
    obtain ⟨Q,t,ht,h₁,hQ,hsel⟩ := findState_exec r cur scratch mask k B m threshold F hw hpos hTB hkB M word hB hmB h
    have hselected : Q.scalar (r (.reduce (.flower 34)))=1 ∧ EncodedChosen k F threshold
        (Q.scalar (r (.reduce (.flower 23)))) (Q.scalar (r (.reduce (.flower 36)))) (Q.scalar (r (.reduce (.flower 35)))) := by
      rcases hsel with ⟨_,hnf⟩|hs
      · exact False.elim (hnf ⟨w⟩)
      · exact hs
    obtain ⟨hf,henc'⟩ := hselected
    let j := Q.scalar (r (.reduce (.flower 23)))
    let p := Q.scalar (r (.reduce (.flower 36)))
    let z := Q.scalar (r (.reduce (.flower 35)))
    have heq := encodedFlower_matches henc' henc hheart
    have hwidth (b : FlowerBranch) : ∀ c∈w.child b, c.card≤k := by
      intro c hc
      rcases mem_union.mp (prune_subset _ hc) with hc|hc
      · exact hw c hc
      · obtain ⟨d,hd,hcd⟩ := w.added_proper_source (hpos _) b hc
        exact (card_le_card hcd.le).trans (hw d hd)
    cases word with
    | nil =>
      let N := stoppedState r Q false
      obtain ⟨u,hu,h₂⟩ := stop_exec r Q B false hQ.control.bound
      have hzero : Q.scalar (r (.control 1))=0 := hQ.control.remaining
      have hbody : RegExec (body r cur scratch mask k threshold) M N (t+(1+(1+u))) :=
        RegExec.seq h₁ (RegExec.ifTrue (by rw [hf]; decide) (RegExec.ifFalse hzero h₂))
      have hN := stopOutput_false r Q cur scratch mask B m k F [] hQ (by omega)
      have hh : RegExec (replay r cur scratch mask k threshold) M N (1+(t+(1+(1+u)))+1) :=
        RegExec.whileTrue (by rw [h.control.running]; decide) hbody (RegExec.whileFalse hN.stopped)
      refine ⟨N,_,?_,hh,hN⟩
      simp only [List.length_nil,zero_add,Nat.mul_one]
      unfold replayCost; omega
    | cons b bs =>
      obtain ⟨V,u,hu,h₂,hV⟩ := takeBranch_exec r cur scratch mask hcs hcm hsm k B m threshold F hw hpos
        Q b bs hB hmB hQ j p z rfl rfl henc'
      rw [heq] at hV
      have hr : 0<Q.scalar (r (.control 1)) := by rw [hQ.control.remaining]; simp
      have hbody : RegExec (body r cur scratch mask k threshold) M V (t+(1+(1+u))) :=
        RegExec.seq h₁ (RegExec.ifTrue (by rw [hf]; decide) (RegExec.ifTrue hr h₂))
      have hstep : 1+(t+(1+(1+u)))≤replayCost B m k := by unfold replayCost; omega
      have hcont : 0<M.scalar (r (.control 2)) := by rw [h.control.running]; decide
      cases b with
      | heart =>
        obtain ⟨N,v,hv,h₃,hN⟩ := ihH hH (hwidth .heart) V bs hV
        refine ⟨N,_,?_,RegExec.whileTrue hcont hbody h₃,hN⟩
        simp only [List.length_cons]
        rw [Nat.mul_succ]; omega
      | petals =>
        obtain ⟨N,v,hv,h₃,hN⟩ := ihP hP' (hwidth .petals) V bs hV
        refine ⟨N,_,?_,RegExec.whileTrue hcont hbody h₃,hN⟩
        simp only [List.length_cons]
        rw [Nat.mul_succ]; omega

end TruthMines.Core.Complexity.SubexponentialSAT.RegisterReplay
