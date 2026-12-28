module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleColor
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionArraySpec

/-! Evaluate one complete schedule table by the actual row-parity
program, for all nodes and all dense numeric vertex or factor codes. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ScheduleTable

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 26 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 26} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

def colorRoles (r : Roles S) : ScheduleColor.Roles S :=
  ⟨fun i => r ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin 26 => z.val) (r.injective h))⟩

omit [DecidableEq S] in
@[simp] theorem colorRoles_apply (r : Roles S) (i : Fin 19) : colorRoles r i=r ⟨i.val,by omega⟩ := rfl

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 26} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

-- outer index 19, remaining 20, number of codes 21, rows 22,
-- stride s*w 23, starting seed offset 24, node number 25.

def prepare (r : Roles S) : BoundedLanguage.Cmd S A :=
  .seq (.assign .div (r 25) (r 19) (r 21))
    (.seq (.assign .mul (r 15) (r 25) (r 23))
      (.seq (.assign .add (r 15) (r 15) (r 24))
        (.seq (.assign .mod (r 13) (r 19) (r 21))
          (.seq (.const (r 11) 0) (.seq (.copy (r 22) (r 12) (ne r (by decide)))
            (.seq (.const (r 16) 1) (.const (r 17) 0)))))))

def step (r : Roles S) (seeds colors : A) : BoundedLanguage.Cmd S A :=
  .seq (prepare r) (.seq (ScheduleColor.loop (colorRoles r) seeds)
    (.put colors (r 19) (r 17) (ne r (by decide))))

noncomputable def tableColor {Q s w n : ℕ} (hn : 0 < n) (hN : n≤2^w)
    (seed : BinaryScheduleSeed Q s w) (i : Fin (Q*n)) : ℕ :=
  (explicitColorSchedule seed (nativeCode n w hN ⟨i.val%n,Nat.mod_lt _ hn⟩)
    ⟨i.val/n,Nat.div_lt_of_lt_mul (i.isLt.trans_eq (Nat.mul_comm Q n))⟩).val

structure Data {Q s w n : ℕ} (hn : 0 < n) (hN : n≤2^w) (r : Roles S) (seeds colors : A)
    (seed : BinaryScheduleSeed Q s w) (M : Registers S A) (B base i : ℕ) : Prop where
  bounded : Bounded B M
  seedLength : base+Q*(s*w)≤(M.array seeds).length
  seedValue : ∀ t : Fin Q,∀ j : Fin s,∀ l : Fin w,
    (M.array seeds)[base+t.val*(s*w)+j.val*w+l.val]?.getD 0=(seed t j l).val
  colorLength : (M.array colors).length=Q*n
  colorPrefix : ∀ j : Fin (Q*n),j.val < i → (M.array colors)[j.val]?.getD 0=tableColor hn hN seed j
  one : M.scalar (r 2)=1
  two : M.scalar (r 3)=2
  width : M.scalar (r 14)=w
  codes : M.scalar (r 21)=n
  rows : M.scalar (r 22)=s
  stride : M.scalar (r 23)=s*w
  offset : M.scalar (r 24)=base

omit [DecidableEq S] [DecidableEq A] in
theorem prepare_writesScalar (r : Roles S) (x : S) (h25 : r 25≠x) (h15 : r 15≠x) (h13 : r 13≠x)
    (h11 : r 11≠x) (h12 : r 12≠x) (h16 : r 16≠x) (h17 : r 17≠x) :
    ¬(prepare (A:=A) r).writesScalar x := by
  simp [prepare,BoundedLanguage.Cmd.writesScalar,h25,h15,h13,h11,h12,h16,h17]

omit [DecidableEq S] [DecidableEq A] in
theorem prepare_writesArray (r : Roles S) (a : A) : ¬(prepare (A:=A) r).writesArray a := by
  simp [prepare,BoundedLanguage.Cmd.writesArray]

theorem prepare_exec {Q s w n : ℕ} (hn : 0 < n) (hN : n≤2^w) (r : Roles S) (seeds colors : A)
    (seed : BinaryScheduleSeed Q s w) (M : Registers S A) (B base i : ℕ)
    (hi : i < Q*n) (hI : M.scalar (r 19)=i)
    (h : Data hn hN r seeds colors seed M B base i) :
    ∃ N,BoundedLanguage.Exec B (prepare r) M N 8 ∧ Data hn hN r seeds colors seed N B base i ∧
      ScheduleColor.Data (colorRoles r) seeds N B w s (base+(i/n)*(s*w)) 0
        (seed ⟨i/n,Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hi)⟩)
        ⟨i%n,(Nat.mod_lt _ hn).trans_le hN⟩ ∧ N.scalar (r 11)=0 ∧ N.scalar (r 12)=s := by
  let t : Fin Q := ⟨i/n,Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hi)⟩
  let x : Fin (2^w) := ⟨i%n,(Nat.mod_lt _ hn).trans_le hN⟩
  let off := base+t.val*(s*w)
  let P₁ := M.setScalar (r 25) t.val
  let P₂ := P₁.setScalar (r 15) (t.val*(s*w))
  let P₃ := P₂.setScalar (r 15) off
  let P₄ := P₃.setScalar (r 13) x.val
  let P₅ := P₄.setScalar (r 11) 0
  let P₆ := P₅.setScalar (r 12) s
  let P₇ := P₆.setScalar (r 16) 1
  let N := P₇.setScalar (r 17) 0
  have hOff : off+s*w≤(M.array seeds).length := by
    have hh := Nat.mul_le_mul_right (s*w) (Nat.succ_le_of_lt t.isLt)
    rw [Nat.succ_mul] at hh
    have := h.seedLength
    unfold off
    omega
  have hbOff := h.bounded.length seeds
  have h₁b : Bounded B P₁ := h.bounded.setScalar _ _ ((Nat.div_le_self _ _).trans (hI ▸ h.bounded.scalar _))
  have h₂b : Bounded B P₂ := h₁b.setScalar _ _ (by unfold off at hOff; omega)
  have h₃b : Bounded B P₃ := h₂b.setScalar _ _ (by omega)
  have h₄b : Bounded B P₄ := h₃b.setScalar _ _ ((Nat.mod_le _ _).trans (hI ▸ h.bounded.scalar _))
  have h₅b : Bounded B P₅ := h₄b.setScalar _ _ (by omega)
  have h₆b : Bounded B P₆ := h₅b.setScalar _ _ (h.rows ▸ h.bounded.scalar _)
  have h₇b : Bounded B P₇ := h₆b.setScalar _ _ (h.one ▸ h.bounded.scalar _)
  have hNb : Bounded B N := h₇b.setScalar _ _ (by omega)
  have he₁ : BoundedLanguage.Exec B (.assign .div (r 25) (r 19) (r 21)) M P₁ 1 := by
    simpa [P₁,t,Op.eval,hI,h.codes] using BoundedLanguage.Exec.assign M .div (r 25) (r 19) (r 21) h.bounded
  have he₂ : BoundedLanguage.Exec B (.assign .mul (r 15) (r 25) (r 23)) P₁ P₂ 1 := by
    simpa [P₁,P₂,Op.eval,h.stride] using BoundedLanguage.Exec.assign P₁ .mul (r 15) (r 25) (r 23) h₁b
  have he₃ : BoundedLanguage.Exec B (.assign .add (r 15) (r 15) (r 24)) P₂ P₃ 1 := by
    simpa [P₁,P₂,P₃,off,Op.eval,h.offset,Nat.add_comm] using BoundedLanguage.Exec.assign P₂ .add (r 15) (r 15) (r 24) h₂b
  have he₄ : BoundedLanguage.Exec B (.assign .mod (r 13) (r 19) (r 21)) P₃ P₄ 1 := by
    simpa [P₁,P₂,P₃,P₄,x,Op.eval,hI,h.codes] using BoundedLanguage.Exec.assign P₃ .mod (r 13) (r 19) (r 21) h₃b
  have he₅ := BoundedLanguage.Exec.const P₄ (r 11) 0 h₄b (by omega)
  have he₆ : BoundedLanguage.Exec B (.copy (r 22) (r 12) (ne r (by decide))) P₅ P₆ 1 := by
    simpa [P₁,P₂,P₃,P₄,P₅,P₆,h.rows] using BoundedLanguage.Exec.copy P₅ (r 22) (r 12) (ne r (by decide)) h₅b
  have he₇ := BoundedLanguage.Exec.const P₆ (r 16) 1 h₆b (h.one ▸ h.bounded.scalar _)
  have he₈ := BoundedLanguage.Exec.const P₇ (r 17) 0 h₇b (by omega)
  refine ⟨N,BoundedLanguage.Exec.seq he₁ (BoundedLanguage.Exec.seq he₂ (BoundedLanguage.Exec.seq he₃
    (BoundedLanguage.Exec.seq he₄ (BoundedLanguage.Exec.seq he₅ (BoundedLanguage.Exec.seq he₆
      (BoundedLanguage.Exec.seq he₇ he₈)))))),
    ⟨hNb,h.seedLength,h.seedValue,h.colorLength,h.colorPrefix,?_,?_,?_,?_,?_,?_,?_⟩,
    ⟨hNb,hOff,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try simp [N,P₇,P₆,P₅,P₄,P₃,P₂,P₁,h.one,h.two,h.width,h.codes,h.rows,h.stride,h.offset,off,t,x,
    ScheduleColor.colorPartial]
  intro j l
  exact h.seedValue t j l

omit [DecidableEq S] [DecidableEq A] in
theorem colorLoop_frame (r : Roles S) (seeds : A) (x : S) (hx : ∀ j : Fin 19,colorRoles r j≠x) :
    ¬(ScheduleColor.loop (colorRoles r) seeds).writesScalar x := by
  have h11 : r 11≠x := hx 11
  have h12 : r 12≠x := hx 12
  simp [ScheduleColor.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,h11,h12,
    ScheduleColor.step_writesScalar (colorRoles r) seeds x (fun j => hx ⟨j.val,by omega⟩)
      (hx 15) (hx 16) (hx 17) (hx 18)]

omit [DecidableEq S] [DecidableEq A] in
theorem colorLoop_writesArray (r : Roles S) (seeds a : A) :
    ¬(ScheduleColor.loop (colorRoles r) seeds).writesArray a := by
  simp [ScheduleColor.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesArray,ScheduleColor.step_writesArray]

omit [DecidableEq S] [DecidableEq A] in
theorem step_frame (r : Roles S) (seeds colors : A) (x : S)
    (hx : ∀ j : Fin 19,colorRoles r j≠x) (h25 : r 25≠x) :
    ¬(step r seeds colors).writesScalar x := by
  have h15 : r 15≠x := hx 15
  have h13 : r 13≠x := hx 13
  have h11 : r 11≠x := hx 11
  have h12 : r 12≠x := hx 12
  have h16 : r 16≠x := hx 16
  have h17 : r 17≠x := hx 17
  simp [step,BoundedLanguage.Cmd.writesScalar,prepare_writesScalar r x h25 h15 h13 h11 h12 h16 h17,
    colorLoop_frame r seeds x hx]

theorem step_exec {Q s w n : ℕ} (hn : 0 < n) (hN : n≤2^w) (r : Roles S) (seeds colors : A)
    (hne : colors≠seeds) (seed : BinaryScheduleSeed Q s w) (M : Registers S A) (B base i : ℕ)
    (hi : i < Q*n) (hI : M.scalar (r 19)=i) (hg : 2^s≤B)
    (h : Data hn hN r seeds colors seed M B base i) :
    ∃ N u,u≤(10*w+13)*s+10 ∧ BoundedLanguage.Exec B (step r seeds colors) M N u ∧
      Data hn hN r seeds colors seed N B base (i+1) := by
  let t : Fin Q := ⟨i/n,Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hi)⟩
  let x : Fin (2^w) := ⟨i%n,(Nat.mod_lt _ hn).trans_le hN⟩
  obtain ⟨P,h₁,hP,hDat,h0,hRem⟩ := prepare_exec hn hN r seeds colors seed M B base i hi hI h
  obtain ⟨V,u,hu,h₂,hV⟩ := ScheduleColor.loop_exec (colorRoles r) seeds P B w s (base+(i/n)*(s*w))
    (seed t) x hg h0 hRem hDat
  have hframe (j : Fin 26) (hj : 19 ≤ j.val) : V.scalar (r j)=P.scalar (r j) := by
    apply h₂.scalar_preserved
    apply colorLoop_frame
    intro i he
    have hh := congrArg (fun z : Fin 26 => z.val) (r.injective he)
    change i.val=j.val at hh
    have := i.isLt
    omega
  have hpI : P.scalar (r 19)=i := (h₁.scalar_preserved _ (prepare_writesScalar r _
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
    (ne r (by decide)) (ne r (by decide)))).trans hI
  have hVI : V.scalar (r 19)=i := (hframe 19 (by decide)).trans hpI
  have hVa (a : A) : V.array a=M.array a := (h₂.array_preserved a (colorLoop_writesArray r seeds a)).trans
    (h₁.array_preserved a (prepare_writesArray r a))
  let c := tableColor hn hN seed ⟨i,hi⟩
  have hvc : V.scalar (r 17)=c := by
    have hValue := hV.color
    change V.scalar (r 17)=ScheduleColor.colorPartial (fun j => binaryDot (seed t j) (binaryIndex w x)) s at hValue
    rw [ScheduleColor.colorPartial_full seed x t] at hValue
    exact hValue
  let N := V.setArray colors ((M.array colors).set i c)
  have hidx : V.scalar (r 19) < (V.array colors).length := by rw [hVI,hVa,h.colorLength]; exact hi
  have h₃ : BoundedLanguage.Exec B (.put colors (r 19) (r 17) (ne r (by decide))) V N 1 := by
    simpa [N,hVI,hVa,hvc] using BoundedLanguage.Exec.put V colors (r 19) (r 17) (ne r (by decide)) hV.bounded hidx
  have hNb : Bounded B N := by
    simpa [N,hVa,hvc] using hV.bounded.setCell colors i (V.scalar (r 17)) (hV.bounded.scalar _)
  refine ⟨N,8+(u+1),by omega,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃),
    ⟨hNb,?_,?_,?_,?_,hV.one,hV.two,hV.width,?_,?_,?_,?_⟩⟩
  · simpa [N,Registers.array_set_ne _ hne.symm,hVa] using h.seedLength
  · simpa [N,Registers.array_set_ne _ hne.symm,hVa] using h.seedValue
  · simp [N,h.colorLength]
  · intro j hj
    have hL : j.val < (M.array colors).length := by rw [h.colorLength]; exact j.isLt
    have hL' : j.val < ((M.array colors).set i c).length := by simpa using hL
    rw [show N.array colors=(M.array colors).set i c by simp [N]]
    rw [List.getElem?_eq_getElem hL',Option.getD_some,List.getElem_set]
    by_cases he : j.val=i
    · have he' : j=⟨i,hi⟩ := Fin.ext he
      subst j
      simp [c]
    · simp only [Ne.symm he,ite_false]
      simpa [List.getElem?_eq_getElem hL] using h.colorPrefix j (by omega)
  · exact (hframe 21 (by decide)).trans hP.codes
  · exact (hframe 22 (by decide)).trans hP.rows
  · exact (hframe 23 (by decide)).trans hP.stride
  · exact (hframe 24 (by decide)).trans hP.offset

def loop (r : Roles S) (seeds colors : A) : BoundedLanguage.Cmd S A :=
  BoundedLanguage.forRange (r 19) (r 20) (r 2) (step r seeds colors)

theorem loop_exec {Q s w n : ℕ} (hn : 0 < n) (hN : n≤2^w) (r : Roles S) (seeds colors : A)
    (hne : colors≠seeds) (seed : BinaryScheduleSeed Q s w) (M : Registers S A) (B base : ℕ)
    (hI : M.scalar (r 19)=0) (hR : M.scalar (r 20)=Q*n) (hg : 2^s≤B)
    (h : Data hn hN r seeds colors seed M B base 0) :
    ∃ N u,u≤((10*w+13)*s+13)*(Q*n)+1 ∧ BoundedLanguage.Exec B (loop r seeds colors) M N u ∧
      Data hn hN r seeds colors seed N B base (Q*n) := by
  let I (i : ℕ) (N : Registers S A) := Data hn hN r seeds colors seed N B base i
  have hB : Q*n≤B := hR ▸ h.bounded.scalar (r 20)
  have hbody : ∀ i < Q*n,∀ M : Registers S A,M.scalar (r 19)=i→M.scalar (r 20)=Q*n-i→M.scalar (r 2)=1→
      Bounded B M→I i M →
      ∃ N t,t≤(10*w+13)*s+10 ∧ BoundedLanguage.Exec B (step r seeds colors) M N t ∧ Bounded B N ∧
        I (i+1) ((N.setScalar (r 19) (i+1)).setScalar (r 20) (Q*n-(i+1))) := by
    intro i hi M hi' _ _ _ hDat
    obtain ⟨N,u,hu,hN,hD⟩ := step_exec hn hN r seeds colors hne seed M B base i hi hi' hg hDat
    have hU := (hD.bounded.setScalar (r 19) (i+1) (by omega)).setScalar (r 20) (Q*n-(i+1)) (by omega)
    exact ⟨N,u,hu,hN,hD.bounded,⟨hU,hD.seedLength,hD.seedValue,hD.colorLength,hD.colorPrefix,
      by simp [hD.one],by simp [hD.two],by simp [hD.width],by simp [hD.codes],by simp [hD.rows],
      by simp [hD.stride],by simp [hD.offset]⟩⟩
  have hf (j : Fin 26) (hj : 19 ≤ j.val) (h25 : j≠25) :
      ¬(step r seeds colors).writesScalar (r j) := by
    apply step_frame r seeds colors (r j) _ (ne r h25.symm)
    intro i he
    have hh := congrArg (fun z : Fin 26 => z.val) (r.injective he)
    change i.val=j.val at hh
    have := i.isLt
    omega
  have hone : ¬(step r seeds colors).writesScalar (r 2) := by
    have hcol : ¬(ScheduleColor.loop (colorRoles r) seeds).writesScalar (r 2) := by
      have hh : ¬(ScheduleColor.step (colorRoles r) seeds).writesScalar (r 2) := ScheduleColor.step_writesOne (colorRoles r) seeds
      simp [ScheduleColor.loop,BoundedLanguage.forRange,BoundedLanguage.Cmd.writesScalar,
        ne r (show (11:Fin 26)≠2 by decide),ne r (show (12:Fin 26)≠2 by decide),hh]
    simp [step,BoundedLanguage.Cmd.writesScalar,hcol,prepare_writesScalar r (r 2)
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (ne r (by decide))
      (ne r (by decide)) (ne r (by decide)) (ne r (by decide))]
  obtain ⟨N,u,hu,hN,_,_,_,_,hD⟩ := BoundedLanguage.forRange_exec (r 19) (r 20) (r 2)
    (ne r (by decide)) (ne r (by decide)) (ne r (by decide)) (step r seeds colors)
    B (Q*n) ((10*w+13)*s+10) hB I (hf 19 (by decide) (by decide)) (hf 20 (by decide) (by decide)) hone
    hbody M 0 (by omega) hI (by simpa) h.one h.bounded h
  exact ⟨N,u,by simpa [Nat.add_assoc] using hu,hN,hD⟩

end TruthMines.Core.Complexity.SubexponentialSAT.ScheduleTable
