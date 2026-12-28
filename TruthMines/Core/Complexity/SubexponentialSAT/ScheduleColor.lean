module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleColorPartial

/-! Actual binary color schedule at one interpolation node. Row
parities are computed on the bounded input index and packed into
the fixed number of group labels. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ScheduleColor

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 19 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 19} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

def rowRoles (r : Roles S) : ScheduleRow.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (fun i : Fin 19 => i.val) (r.injective h))⟩

omit [DecidableEq S] in
@[simp] theorem rowRoles_apply (r : Roles S) (i : Fin 11) : rowRoles r i=r ⟨i.val,by omega⟩ := rfl

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 19} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

-- row roles 0..10; color bit index 11, rem 12, index n 13, width 14,
-- row offset 15, binary weight 16, color accumulator 17, temp 18.
def prepareRow (r : Roles S) : BoundedLanguage.Cmd S A :=
  .seq (.const (r 0) 0) (.seq (.copy (r 14) (r 1) (ne r (by decide)))
    (.seq (.copy (r 13) (r 4) (ne r (by decide))) (.seq (.copy (r 15) (r 5) (ne r (by decide))) (.const (r 10) 0))))

def updateColor (r : Roles S) : BoundedLanguage.Cmd S A :=
  .seq (.assign .mul (r 18) (r 10) (r 16)) (.seq (.assign .add (r 17) (r 17) (r 18))
    (.seq (.assign .mul (r 16) (r 16) (r 3)) (.assign .add (r 15) (r 15) (r 14))))

def step (r : Roles S) (a : A) : BoundedLanguage.Cmd S A :=
  .seq (prepareRow r) (.seq (ScheduleRow.loop (rowRoles r) a) (updateColor r))

structure Data (r : Roles S) (a : A) (M : Registers S A) (B d s off i : ℕ)
    (seed : Fin s→Fin d→ZMod 2) (n : Fin (2^d)) : Prop where
  bounded : Bounded B M
  length : off+s*d≤(M.array a).length
  entries : ∀ j : Fin s,∀ k : Fin d,(M.array a)[off+j.val*d+k.val]?.getD 0=(seed j k).val
  one : M.scalar (r 2)=1
  two : M.scalar (r 3)=2
  input : M.scalar (r 13)=n.val
  width : M.scalar (r 14)=d
  offset : M.scalar (r 15)=off+i*d
  weight : M.scalar (r 16)=2^i
  color : M.scalar (r 17)=colorPartial (fun j => binaryDot (seed j) (binaryIndex d n)) i

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesScalar (r : Roles S) (a : A) (x : S)
    (hrow : ∀ i : Fin 11,r ⟨i.val,by omega⟩≠x)
    (h15 : r 15≠x) (h16 : r 16≠x) (h17 : r 17≠x) (h18 : r 18≠x) :
    ¬(step r a).writesScalar x := by
  have hh := ScheduleRowFrames.loop_writesScalar (rowRoles r) a x
    (hrow 0) (hrow 1) (hrow 4) (hrow 6) (hrow 7) (hrow 8) (hrow 9) (hrow 10)
  have h0 : r 0≠x := hrow 0
  have h1 : r 1≠x := hrow 1
  have h4 : r 4≠x := hrow 4
  have h5 : r 5≠x := hrow 5
  have h10 : r 10≠x := hrow 10
  simp [step,prepareRow,updateColor,BoundedLanguage.Cmd.writesScalar,h0,h1,h4,h5,h10,h15,h16,h17,h18,hh]

omit [DecidableEq S] [DecidableEq A] in
theorem step_writesArray (r : Roles S) (a b : A) : ¬(step r a).writesArray b := by
  simp [step,prepareRow,updateColor,BoundedLanguage.Cmd.writesArray,ScheduleRowFrames.loop_writesArray]

theorem prepareRow_exec (r : Roles S) (a : A) (M : Registers S A) (B d s off i : ℕ)
    (seed : Fin s→Fin d→ZMod 2) (n : Fin (2^d)) (hi : i < s) (h : Data r a M B d s off i seed n) :
    ∃ N, BoundedLanguage.Exec B (prepareRow r) M N 5 ∧ Data r a N B d s off i seed n ∧
      ScheduleRow.Data (rowRoles r) a N B d n.val 0 (off+i*d) (seed ⟨i,hi⟩) ∧
      N.scalar (r 0)=0 ∧ N.scalar (r 1)=d := by
  let U := M.setScalar (r 0) 0
  let V := U.setScalar (r 1) d
  let W := V.setScalar (r 4) n.val
  let X := W.setScalar (r 5) (off+i*d)
  let N := X.setScalar (r 10) 0
  have hU : Bounded B U := h.bounded.setScalar _ _ (by omega)
  have hV : Bounded B V := hU.setScalar _ _ (h.width ▸ h.bounded.scalar (r 14))
  have hW : Bounded B W := hV.setScalar _ _ (h.input ▸ h.bounded.scalar (r 13))
  have hX : Bounded B X := hW.setScalar _ _ (h.offset ▸ h.bounded.scalar (r 15))
  have hN : Bounded B N := hX.setScalar _ _ (by omega)
  have h₁ := BoundedLanguage.Exec.const M (r 0) 0 h.bounded (by omega)
  have h₂ : BoundedLanguage.Exec B (.copy (r 14) (r 1) (ne r (by decide))) U V 1 := by
    simpa [U,V,h.width] using BoundedLanguage.Exec.copy U (r 14) (r 1) (ne r (by decide)) hU
  have h₃ : BoundedLanguage.Exec B (.copy (r 13) (r 4) (ne r (by decide))) V W 1 := by
    simpa [U,V,W,h.input] using BoundedLanguage.Exec.copy V (r 13) (r 4) (ne r (by decide)) hV
  have h₄ : BoundedLanguage.Exec B (.copy (r 15) (r 5) (ne r (by decide))) W X 1 := by
    simpa [U,V,W,X,h.offset] using BoundedLanguage.Exec.copy W (r 15) (r 5) (ne r (by decide)) hW
  have h₅ := BoundedLanguage.Exec.const X (r 10) 0 hX (by omega)
  have hL : off+i*d+d≤(M.array a).length := by
    have hh := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hh
    have := h.length
    omega
  refine ⟨N,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ (BoundedLanguage.Exec.seq h₃
    (BoundedLanguage.Exec.seq h₄ h₅))),⟨hN,h.length,h.entries,?_,?_,?_,?_,?_,?_,?_⟩,
    ⟨hN,hL,h.entries ⟨i,hi⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp [N,X,W,V,U,h.one,h.two,h.input,h.width,h.offset,h.weight,h.color,ScheduleRow.rowPartial]

theorem step_exec (r : Roles S) (a : A) (M : Registers S A) (B d s off i : ℕ)
    (seed : Fin s→Fin d→ZMod 2) (n : Fin (2^d)) (hi : i < s) (hB : 2^s≤B)
    (h : Data r a M B d s off i seed n) :
    ∃ N t,t≤10*d+10 ∧ BoundedLanguage.Exec B (step r a) M N t ∧ Data r a N B d s off (i+1) seed n := by
  obtain ⟨P,h₁,hP,hRow,hP0,hP1⟩ := prepareRow_exec r a M B d s off i seed n hi h
  obtain ⟨Q,t,ht,h₂,hRow'⟩ := ScheduleRow.loop_exec (rowRoles r) a P B d n.val (off+i*d) (seed ⟨i,hi⟩)
    hP0 hP1 hRow
  let bits := fun j => binaryDot (seed j) (binaryIndex d n)
  let v := (bits ⟨i,hi⟩).val
  have hbit : Q.scalar (r 10)=v := by
    simpa [v,bits,ScheduleRow.rowPartial_full] using hRow'.accumulator
  have hframe (j : Fin 19) (hj : 11 ≤ j.val) : Q.scalar (r j)=P.scalar (r j) := by
    have hne (i : Fin 11) : rowRoles r i≠r j := by
      intro he
      have hh := congrArg (fun z : Fin 19 => z.val) (r.injective he)
      change i.val=j.val at hh
      have := i.isLt
      omega
    exact h₂.scalar_preserved _ (ScheduleRowFrames.loop_writesScalar (rowRoles r) a _
      (hne 0) (hne 1) (hne 4) (hne 6) (hne 7) (hne 8) (hne 9) (hne 10))
  have ha : Q.array a=M.array a := (h₂.array_preserved a (ScheduleRowFrames.loop_writesArray _ _ _)).trans
    (h₁.array_preserved a (by simp [prepareRow,BoundedLanguage.Cmd.writesArray]))
  have hQ13 : Q.scalar (r 13)=n.val := (hframe 13 (by decide)).trans hP.input
  have hQ14 : Q.scalar (r 14)=d := (hframe 14 (by decide)).trans hP.width
  have hQ15 : Q.scalar (r 15)=off+i*d := (hframe 15 (by decide)).trans hP.offset
  have hQ16 : Q.scalar (r 16)=2^i := (hframe 16 (by decide)).trans hP.weight
  have hQ17 : Q.scalar (r 17)=colorPartial bits i := (hframe 17 (by decide)).trans hP.color
  have hQ2 : Q.scalar (r 2)=1 := hRow'.one
  have hQ3 : Q.scalar (r 3)=2 := hRow'.two
  let U := Q.setScalar (r 18) (v*2^i)
  let V := U.setScalar (r 17) (colorPartial bits (i+1))
  let W := V.setScalar (r 16) (2^(i+1))
  let N := W.setScalar (r 15) (off+(i+1)*d)
  have hPow : 2^(i+1)≤B := (Nat.pow_le_pow_right (by decide) (by omega : i+1≤s)).trans hB
  have hv : v≤1 := by have := ZMod.val_lt (bits ⟨i,hi⟩); omega
  have hU : Bounded B U := hRow'.bounded.setScalar _ _ ((Nat.mul_le_mul_right _ hv).trans (by
    rw [one_mul]; exact (Nat.pow_le_pow_right (by decide) hi.le).trans hB))
  have hV : Bounded B V := hU.setScalar _ _ ((colorPartial_lt bits (i+1) (by omega)).le.trans hPow)
  have hW : Bounded B W := hV.setScalar _ _ hPow
  have hOff : off+(i+1)*d≤B := by
    have hh := Nat.mul_le_mul_right d (by omega : i+1≤s)
    have hl := h.length
    have hb := h.bounded.length a
    omega
  have hN : Bounded B N := hW.setScalar _ _ hOff
  have h₃ : BoundedLanguage.Exec B (.assign .mul (r 18) (r 10) (r 16)) Q U 1 := by
    simpa [U,Op.eval,hbit,hQ16] using BoundedLanguage.Exec.assign Q .mul (r 18) (r 10) (r 16) hRow'.bounded
  have h₄ : BoundedLanguage.Exec B (.assign .add (r 17) (r 17) (r 18)) U V 1 := by
    simpa [U,V,Op.eval,hQ17,colorPartial_succ bits i hi,v,Nat.add_comm] using
      BoundedLanguage.Exec.assign U .add (r 17) (r 17) (r 18) hU
  have h₅ : BoundedLanguage.Exec B (.assign .mul (r 16) (r 16) (r 3)) V W 1 := by
    simpa [U,V,W,Op.eval,hQ16,hQ3,pow_succ] using BoundedLanguage.Exec.assign V .mul (r 16) (r 16) (r 3) hV
  have h₆ : BoundedLanguage.Exec B (.assign .add (r 15) (r 15) (r 14)) W N 1 := by
    simpa [U,V,W,N,Op.eval,hQ15,hQ14,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      BoundedLanguage.Exec.assign W .add (r 15) (r 15) (r 14) hW
  refine ⟨N,5+(t+4),by omega,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂
    (BoundedLanguage.Exec.seq h₃ (BoundedLanguage.Exec.seq h₄ (BoundedLanguage.Exec.seq h₅ h₆)))),
    ⟨hN,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa [N,W,V,U,ha] using h.length
  · simpa [N,W,V,U,ha] using h.entries
  · simp [N,W,V,U,hQ2]
  · simp [N,W,V,U,hQ3]
  · simp [N,W,V,U,hQ13]
  · simp [N,W,V,U,hQ14]
  · simp [N]
  · simp [N,W]
  · simp [N,W,V,bits]

def loop (r : Roles S) (a : A) : BoundedLanguage.Cmd S A :=
  BoundedLanguage.forRange (r 11) (r 12) (r 2) (step r a)

omit [DecidableEq S] [DecidableEq A] in
theorem step_frame (r : Roles S) (a : A) (j : Fin 19)
    (hj : 11 ≤ j.val) (h15 : j ≠ 15) (h16 : j ≠ 16) (h17 : j ≠ 17) (h18 : j ≠ 18) :
    ¬(step r a).writesScalar (r j) :=
  step_writesScalar r a _ (fun i => ne r (by intro he; have hh := congrArg (fun z : Fin 19 => z.val) he; change i.val=j.val at hh; have := i.isLt; omega))
    (ne r h15.symm) (ne r h16.symm) (ne r h17.symm) (ne r h18.symm)


omit [DecidableEq S] [DecidableEq A] in
theorem step_writesOne (r : Roles S) (a : A) : ¬(step r a).writesScalar (r 2) := by
  have hf := ScheduleRowFrames.loop_writesScalar (rowRoles r) a (r 2)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
  simp [step,prepareRow,updateColor,BoundedLanguage.Cmd.writesScalar,hf,
    ne r (show (0 : Fin 19) ≠ 2 by decide),ne r (show (1 : Fin 19) ≠ 2 by decide),
    ne r (show (4 : Fin 19) ≠ 2 by decide),ne r (show (5 : Fin 19) ≠ 2 by decide),
    ne r (show (10 : Fin 19) ≠ 2 by decide),ne r (show (18 : Fin 19) ≠ 2 by decide),
    ne r (show (17 : Fin 19) ≠ 2 by decide),ne r (show (16 : Fin 19) ≠ 2 by decide),
    ne r (show (15 : Fin 19) ≠ 2 by decide)]

theorem loop_exec (r : Roles S) (a : A) (M : Registers S A) (B d s off : ℕ)
    (seed : Fin s→Fin d→ZMod 2) (n : Fin (2^d)) (hB : 2^s≤B)
    (hIdx : M.scalar (r 11)=0) (hRem : M.scalar (r 12)=s)
    (h : Data r a M B d s off 0 seed n) :
    ∃ N t,t≤(10*d+13)*s+1 ∧ BoundedLanguage.Exec B (loop r a) M N t ∧
      Data r a N B d s off s seed n := by
  have hs : s≤B := hRem ▸ h.bounded.scalar (r 12)
  let I (i : ℕ) (P : Registers S A) := Data r a P B d s off i seed n
  have hbody : ∀ i < s,∀ P : Registers S A,
      P.scalar (r 11)=i → P.scalar (r 12)=s-i → P.scalar (r 2)=1 →
      Bounded B P → I i P →
      ∃ Q t,t≤10*d+10 ∧ BoundedLanguage.Exec B (step r a) P Q t ∧
         Bounded B Q ∧ I (i+1) ((Q.setScalar (r 11) (i+1)).setScalar (r 12) (s-(i+1))) := by
    intro i hi P _ _ _ _ hP
    obtain ⟨Q,t,ht,he,hQ⟩ := step_exec r a P B d s off i seed n hi hB hP
    have hU := (hQ.bounded.setScalar (r 11) (i+1) (by omega)).setScalar (r 12) (s-(i+1)) (by omega)
    exact ⟨Q,t,ht,he,hQ.bounded,⟨hU,hQ.length,hQ.entries,by simp [hQ.one],by simp [hQ.two],
      by simp [hQ.input],by simp [hQ.width],by simp [hQ.offset],by simp [hQ.weight],by simp [hQ.color]⟩⟩
  obtain ⟨N,t,ht,hN,_,_,_,_,hD⟩ := BoundedLanguage.forRange_exec (r 11) (r 12) (r 2)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (step r a) B s (10*d+10) hs I
    (step_frame r a 11 (by decide) (by decide) (by decide) (by decide) (by decide))
    (step_frame r a 12 (by decide) (by decide) (by decide) (by decide) (by decide))
    (step_writesOne r a) hbody M 0 (by omega) hIdx (by simpa) h.one h.bounded h
  exact ⟨N,t,by simpa [Nat.add_assoc] using ht,hN,hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.ScheduleColor
