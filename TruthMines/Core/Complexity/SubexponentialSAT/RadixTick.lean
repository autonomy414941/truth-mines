module

public import TruthMines.Core.Complexity.SubexponentialSAT.RadixSupport
public import TruthMines.Core.Complexity.SubexponentialSAT.BoundedLoops

/-! A fixed-position radix carry step. It either increases the first
available digit, or clears a maximal digit and returns its unit of
weight budget. Once successful, later positions are passed unchanged. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine

open FiniteStackTM2.Structured BoundedLanguage RegisterBinary

structure WordState where
  digits : List ℕ
  free : ℕ
  done : Bool

def WordState.tick (q i : ℕ) (s : WordState) : WordState :=
  if s.done then s else
    let x := s.digits[i]?.getD 0
    if q≤x+1 then ⟨s.digits.set i 0,s.free+1,false⟩
    else if x≠0 then ⟨s.digits.set i (x+1),s.free,true⟩
    else if 0<s.free then ⟨s.digits.set i 1,s.free-1,true⟩ else s

theorem radixWeight_set {xs : List ℕ} {i : ℕ} (hi : i<xs.length) (v : ℕ) :
    radixWeight (xs.set i v)+digitWeight xs[i]=radixWeight xs+digitWeight v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [List.set,radixWeight,Nat.add_comm,Nat.add_left_comm]
    | succ i =>
      have hh : i<xs.length := by simpa using hi
      have h := ih hh
      simp only [List.set,radixWeight,List.getElem_cons_succ]
      omega

theorem radixValid_set {q : ℕ} {xs : List ℕ} (h : radixValid q xs) (i v : ℕ)
    (hv : v<q) : radixValid q (xs.set i v) := by
  induction xs generalizing i with
  | nil => simp [radixValid]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := radixValid_cons.mp h
    cases i with
    | zero => exact radixValid_cons.mpr ⟨hv,hxs⟩
    | succ i => exact radixValid_cons.mpr ⟨hx,ih hxs i⟩

theorem WordState.tick_valid (s : WordState) (q i : ℕ) (hq : 1<q)
    (hv : radixValid q s.digits) (hi : i<s.digits.length) :
    radixValid q (s.tick q i).digits ∧ (s.tick q i).digits.length=s.digits.length ∧
      radixWeight (s.tick q i).digits+(s.tick q i).free=radixWeight s.digits+s.free := by
  by_cases hd : s.done=true
  · simp [WordState.tick,hd,hv]
  have hx : s.digits[i]<q := hv _ (List.getElem_mem hi)
  by_cases hc : q≤s.digits[i]+1
  · have hne : s.digits[i]≠0 := by omega
    simp only [WordState.tick,hd,Bool.false_eq_true,ite_false,List.getElem?_eq_getElem hi,Option.getD_some,ite_eq_left hc]
    refine ⟨radixValid_set hv i 0 (by omega),by simp,?_⟩
    have hh := radixWeight_set hi 0
    simp [digitWeight,hne] at hh
    omega
  · by_cases hne : s.digits[i]≠0
    · simp only [WordState.tick,hd,Bool.false_eq_true,ite_false,List.getElem?_eq_getElem hi,Option.getD_some,ite_eq_right hc,ite_eq_left hne]
      refine ⟨radixValid_set hv i _ (by omega),by simp,?_⟩
      have hh := radixWeight_set hi (s.digits[i]+1)
      simp [digitWeight,hne] at hh
      omega
    · have hz : s.digits[i]=0 := by omega
      by_cases hf : 0<s.free
      · simp [WordState.tick,hd,List.getElem?_eq_getElem hi,hz,hq.not_ge,hf]
        refine ⟨radixValid_set hv i 1 hq,?_⟩
        have hh := radixWeight_set hi 1
        simp [digitWeight,hz] at hh
        omega
      · simp [WordState.tick,hd,List.getElem?_eq_getElem hi,hz,hq.not_ge,hf,hv]

variable {S A : Type} [DecidableEq S] [DecidableEq A]

abbrev Roles (S : Type) := Fin 9 ↪ S

omit [DecidableEq S] in
theorem ne (r : Roles S) {i j : Fin 9} (h : i≠j) : r i≠r j := fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem set_ne (r : Roles S) (M : Registers S A) {i j : Fin 9} (h : i≠j) (v : ℕ) :
    (M.setScalar (r j) v).scalar (r i)=M.scalar (r i) := Registers.scalar_set_ne _ (ne r h) _
attribute [local simp] set_ne

-- idx, remaining, free, digit, done, radix, one, incremented, carry flag
def readDigit (r : Roles S) (a : A) : BoundedLanguage.Cmd S A :=
  .seq (.get a (r 0) (r 3) (ne r (by decide)))
    (.seq (.assign .add (r 7) (r 3) (r 6)) (.assign .le (r 8) (r 5) (r 7)))

def carry (r : Roles S) (a : A) : BoundedLanguage.Cmd S A :=
  .seq (.assign .add (r 2) (r 2) (r 6))
    (.seq (.const (r 3) 0) (.put a (r 0) (r 3) (ne r (by decide))))

def accept (r : Roles S) (a : A) (zero : Bool) : BoundedLanguage.Cmd S A :=
  .seq (if zero then .assign .sub (r 2) (r 2) (r 6) else .skip)
    (.seq (.put a (r 0) (r 7) (ne r (by decide))) (.const (r 4) 1))

def handle (r : Roles S) (a : A) : BoundedLanguage.Cmd S A :=
  .ifNonzero (r 8) (carry r a)
    (.ifNonzero (r 3) (accept r a false) (.ifNonzero (r 2) (accept r a true) .skip))

def tick (r : Roles S) (a : A) : BoundedLanguage.Cmd S A :=
  .ifNonzero (r 4) .skip (.seq (readDigit r a) (handle r a))

structure Data (r : Roles S) (a : A) (M : Registers S A) (B q : ℕ) (s : WordState) : Prop where
  bounded : Bounded B M
  digits : M.array a=s.digits
  free : M.scalar (r 2)=s.free
  done : M.scalar (r 4)=s.done.toNat
  radix : M.scalar (r 5)=q
  one : M.scalar (r 6)=1
  valid : radixValid q s.digits
  capacity : radixWeight s.digits+s.free≤B

omit [DecidableEq S] [DecidableEq A] in
theorem tick_writesScalar (r : Roles S) (a : A) (x : S)
    (h2 : r 2≠x) (h3 : r 3≠x) (h4 : r 4≠x) (h7 : r 7≠x) (h8 : r 8≠x) :
    ¬(tick r a).writesScalar x := by
  simp [tick,readDigit,handle,carry,accept,BoundedLanguage.Cmd.writesScalar,h2,h3,h4,h7,h8]

omit [DecidableEq S] [DecidableEq A] in
theorem tick_writesArray (r : Roles S) (a b : A) (h : a≠b) :
    ¬(tick r a).writesArray b := by
  simp [tick,readDigit,handle,carry,accept,BoundedLanguage.Cmd.writesArray,h]

end TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine
