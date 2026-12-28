module

public import TruthMines.Core.Complexity.SubexponentialSAT.RadixTick

/-! Actual constant-step bounded arithmetic implementation of one
radix carry position. The compiled cost is polynomial in the word
length and digit magnitude, not in its positional integer value. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 9} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

theorem readDigit_exec (r : Roles S) (a : A) (M : Registers S A) (B q : ℕ)
    (s : WordState) (i : ℕ) (hi : i<s.digits.length) (hI : M.scalar (r 0)=i) (h : Data r a M B q s) :
    ∃ N, BoundedLanguage.Exec B (readDigit r a) M N 3 ∧ Data r a N B q s ∧
      N.scalar (r 0)=i ∧ N.scalar (r 3)=s.digits[i] ∧ N.scalar (r 7)=s.digits[i]+1 ∧
      N.scalar (r 8)=(if q≤s.digits[i]+1 then 1 else 0) := by
  let x := s.digits[i]
  let P := M.setScalar (r 3) x
  let Q := P.setScalar (r 7) (x+1)
  let N := Q.setScalar (r 8) (if q≤x+1 then 1 else 0)
  have hx : x<q := h.valid _ (List.getElem_mem hi)
  have hq : q≤B := h.radix ▸ h.bounded.scalar (r 5)
  have hB : 1≤B := h.one ▸ h.bounded.scalar (r 6)
  have hP : Bounded B P := h.bounded.setScalar _ _ (by omega)
  have hQ : Bounded B Q := hP.setScalar _ _ (by omega)
  have hN : Bounded B N := hQ.setScalar _ _ (by split <;> omega)
  have hi' : M.scalar (r 0)<(M.array a).length := by rwa [hI,h.digits]
  have h₁ : BoundedLanguage.Exec B (.get a (r 0) (r 3) (ne r (by decide))) M P 1 := by
    simpa [P,x,hI,h.digits] using BoundedLanguage.Exec.get M a (r 0) (r 3) (ne r (by decide)) h.bounded hi'
  have h₂ : BoundedLanguage.Exec B (.assign .add (r 7) (r 3) (r 6)) P Q 1 := by
    simpa [P,Q,Op.eval,h.one] using BoundedLanguage.Exec.assign P .add (r 7) (r 3) (r 6) hP
  have h₃ : BoundedLanguage.Exec B (.assign .le (r 8) (r 5) (r 7)) Q N 1 := by
    simpa [P,Q,N,Op.eval,h.radix] using BoundedLanguage.Exec.assign Q .le (r 8) (r 5) (r 7) hQ
  refine ⟨N,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃),⟨hN,h.digits,?_,?_,?_,?_,h.valid,h.capacity⟩,
    ?_,?_,?_,?_⟩ <;> simp [N,Q,P,h.free,h.done,h.radix,h.one,hI,x]

theorem carry_exec (r : Roles S) (a : A) (M : Registers S A) (B q : ℕ) (hq : 1<q)
    (s : WordState) (i : ℕ) (hi : i<s.digits.length) (hI : M.scalar (r 0)=i)
    (hs : s.done=false) (hc : q≤s.digits[i]+1) (h : Data r a M B q s) :
    ∃ N, BoundedLanguage.Exec B (carry r a) M N 3 ∧ Data r a N B q (s.tick q i) := by
  have hx : s.digits[i]≠0 := by omega
  have hw := radixWeight_set hi 0
  simp [digitWeight,hx] at hw
  let P := M.setScalar (r 2) (s.free+1)
  let Q := P.setScalar (r 3) 0
  let N := Q.setArray a (s.digits.set i 0)
  have hP : Bounded B P := h.bounded.setScalar _ _ (by have := h.capacity; omega)
  have hQ : Bounded B Q := hP.setScalar _ _ (by omega)
  have hN : Bounded B N := by
    have hh := hQ.setCell a i 0 (by omega)
    simpa [N,Q,P,h.digits] using hh
  have h₁ : BoundedLanguage.Exec B (.assign .add (r 2) (r 2) (r 6)) M P 1 := by
    simpa [P,Op.eval,h.free,h.one] using BoundedLanguage.Exec.assign M .add (r 2) (r 2) (r 6) h.bounded
  have h₂ : BoundedLanguage.Exec B (.const (r 3) 0) P Q 1 := BoundedLanguage.Exec.const P (r 3) 0 hP (by omega)
  have hi' : Q.scalar (r 0)<(Q.array a).length := by simpa [P,Q,hI,h.digits] using hi
  have h₃ : BoundedLanguage.Exec B (.put a (r 0) (r 3) (ne r (by decide))) Q N 1 := by
    simpa [N,Q,P,hI,h.digits] using BoundedLanguage.Exec.put Q a (r 0) (r 3) (ne r (by decide)) hQ hi'
  have hv := s.tick_valid q i hq h.valid hi
  have he : s.tick q i=⟨s.digits.set i 0,s.free+1,false⟩ := by
    simp [WordState.tick,hs,List.getElem?_eq_getElem hi,hc]
  refine ⟨N,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃),⟨hN,?_,?_,?_,?_,?_,hv.1,by rw [hv.2.2]; exact h.capacity⟩⟩
  · simp [N,he]
  · simp [N,Q,P,he]
  · simp [N,Q,P,he,h.done,hs]
  · simp [N,Q,P,h.radix]
  · simp [N,Q,P,h.one]

theorem accept_exec (r : Roles S) (a : A) (M : Registers S A) (B q : ℕ) (hq : 1<q)
    (s : WordState) (i : ℕ) (hi : i<s.digits.length) (hI : M.scalar (r 0)=i)
    (hs : s.done=false) (hc : s.digits[i]+1<q) (hnext : M.scalar (r 7)=s.digits[i]+1)
    (zero : Bool) (hz : zero=true ↔ s.digits[i]=0)
    (hf : zero=true → 0<s.free) (h : Data r a M B q s) :
    ∃ N, BoundedLanguage.Exec B (accept r a zero) M N 3 ∧ Data r a N B q (s.tick q i) := by
  let x := s.digits[i]
  let f := if zero then s.free-1 else s.free
  let P := M.setScalar (r 2) f
  let Q := P.setArray a (s.digits.set i (x+1))
  let N := Q.setScalar (r 4) 1
  have hfree : s.free≤B := h.free ▸ h.bounded.scalar (r 2)
  have hqB : q≤B := h.radix ▸ h.bounded.scalar (r 5)
  have hB : 1≤B := by omega
  have hP : Bounded B P := h.bounded.setScalar _ _ (by dsimp [f]; split <;> omega)
  have hQ : Bounded B Q := by
    have hh := hP.setCell a i (x+1) (by dsimp [x]; omega)
    simpa [P,Q,h.digits] using hh
  have hN : Bounded B N := hQ.setScalar _ _ hB
  have h₁ : BoundedLanguage.Exec B (if zero then .assign .sub (r 2) (r 2) (r 6) else .skip) M P 1 := by
    cases zero
    · simpa [P,f,← h.free] using BoundedLanguage.Exec.skip (B := B) M
    · simpa [P,f,Op.eval,h.free,h.one] using BoundedLanguage.Exec.assign M .sub (r 2) (r 2) (r 6) h.bounded
  have hi' : P.scalar (r 0)<(P.array a).length := by simpa [P,hI,h.digits] using hi
  have h₂ : BoundedLanguage.Exec B (.put a (r 0) (r 7) (ne r (by decide))) P Q 1 := by
    simpa [P,Q,x,hI,h.digits,hnext] using BoundedLanguage.Exec.put P a (r 0) (r 7) (ne r (by decide)) hP hi'
  have h₃ : BoundedLanguage.Exec B (.const (r 4) 1) Q N 1 := BoundedLanguage.Exec.const Q (r 4) 1 hQ hB
  have hv := s.tick_valid q i hq h.valid hi
  have he : s.tick q i=⟨s.digits.set i (x+1),f,true⟩ := by
    cases hzero : zero
    · have hx : s.digits[i]≠0 := fun he => by simp [hzero] at hz; exact hz he
      simp [WordState.tick,hs,List.getElem?_eq_getElem hi,hc.not_ge,hx,f,x,hzero]
    · have hx := hz.mp hzero
      simp [WordState.tick,hs,List.getElem?_eq_getElem hi,hx,f,x,hzero,hf hzero,hq.not_ge]
  refine ⟨N,BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.seq h₂ h₃),⟨hN,?_,?_,?_,?_,?_,hv.1,by rw [hv.2.2]; exact h.capacity⟩⟩
  · simp [N,Q,he]
  · simp [N,Q,P,he]
  · simp [N,he]
  · simp [N,Q,P,h.radix]
  · simp [N,Q,P,h.one]

theorem tick_exec (r : Roles S) (a : A) (M : Registers S A) (B q : ℕ) (hq : 1<q)
    (s : WordState) (i : ℕ) (hi : i<s.digits.length) (hI : M.scalar (r 0)=i)
    (h : Data r a M B q s) :
    ∃ N t, t≤10 ∧ BoundedLanguage.Exec B (tick r a) M N t ∧ Data r a N B q (s.tick q i) := by
  cases hs : s.done
  · have hm : M.scalar (r 4)=0 := by simp [h.done,hs]
    obtain ⟨P,h₁,hP,hI',hd,hn,hf⟩ := readDigit_exec r a M B q s i hi hI h
    by_cases hc : q≤s.digits[i]+1
    · obtain ⟨N,h₂,hN⟩ := carry_exec r a P B q hq s i hi hI' hs hc hP
      exact ⟨N,8,by decide,BoundedLanguage.Exec.ifFalse hm (BoundedLanguage.Exec.seq h₁ (BoundedLanguage.Exec.ifTrue (by simp [hf,hc]) h₂)),hN⟩
    · have hz : P.scalar (r 8)=0 := by simp [hf,hc]
      by_cases hx : s.digits[i]=0
      · have hzero : P.scalar (r 3)=0 := hd.trans hx
        by_cases hfree : 0<s.free
        · obtain ⟨N,h₂,hN⟩ := accept_exec r a P B q hq s i hi hI' hs (by omega) hn true
            (by simp [hx]) (fun _ => hfree) hP
          exact ⟨N,10,by decide,BoundedLanguage.Exec.ifFalse hm (BoundedLanguage.Exec.seq h₁
            (BoundedLanguage.Exec.ifFalse hz (BoundedLanguage.Exec.ifFalse hzero (BoundedLanguage.Exec.ifTrue (by rw [hP.free]; exact hfree) h₂)))),hN⟩
        · have he : s.tick q i=s := by simp [WordState.tick,hs,List.getElem?_eq_getElem hi,hx,hfree,hq.not_ge]
          exact ⟨P,8,by decide,BoundedLanguage.Exec.ifFalse hm (BoundedLanguage.Exec.seq h₁
            (BoundedLanguage.Exec.ifFalse hz (BoundedLanguage.Exec.ifFalse hzero (BoundedLanguage.Exec.ifFalse (by rw [hP.free]; omega) (BoundedLanguage.Exec.skip P))))),he.symm ▸ hP⟩
      · obtain ⟨N,h₂,hN⟩ := accept_exec r a P B q hq s i hi hI' hs (by omega) hn false
          (by simp [hx]) (by simp) hP
        exact ⟨N,9,by decide,BoundedLanguage.Exec.ifFalse hm (BoundedLanguage.Exec.seq h₁
          (BoundedLanguage.Exec.ifFalse hz (BoundedLanguage.Exec.ifTrue (by rw [hd]; omega) h₂))),hN⟩
  · have hm : 0<M.scalar (r 4) := by simp [h.done,hs]
    exact ⟨M,2,by decide,BoundedLanguage.Exec.ifTrue hm (BoundedLanguage.Exec.skip M),by simpa [WordState.tick,hs] using h⟩

end TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine
