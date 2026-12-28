module

public import TruthMines.Core.Complexity.SubexponentialSAT.RadixTick

/-! The forward digit scan agrees with the mathematical bounded
radix carry exactly, including its exhausted state. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine

def ticks (q start : ℕ) (s : WordState) : ℕ→WordState
  | 0 => s
  | n+1 => (ticks q start s n).tick q (start+n)

theorem ticks_succ_first (q start : ℕ) (s : WordState) (n : ℕ) :
    ticks q start s (n+1)=ticks q (start+1) (s.tick q start) n := by
  induction n with
  | zero => simp [ticks]
  | succ n ih =>
    change (ticks q start s (n+1)).tick q (start+(n+1)) =
      (ticks q (start+1) (s.tick q start) n).tick q (start+1+n)
    rw [ih,show start+(n+1)=start+1+n by omega]

theorem ticks_done (q start : ℕ) (s : WordState) (hd : s.done=true) (n : ℕ) :
    ticks q start s n=s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ticks,ih,WordState.tick,hd]

theorem ticks_valid (q start : ℕ) (hq : 1<q) (s : WordState) (hv : radixValid q s.digits)
    (n : ℕ) (hn : start+n≤s.digits.length) :
    radixValid q (ticks q start s n).digits ∧ (ticks q start s n).digits.length=s.digits.length ∧
      radixWeight (ticks q start s n).digits+(ticks q start s n).free=radixWeight s.digits+s.free := by
  induction n with
  | zero => exact ⟨hv,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hV,hL,hW⟩ := ih (by omega)
    obtain ⟨hV',hL',hW'⟩ := (ticks q start s n).tick_valid q (start+n) hq hV (by rw [hL]; omega)
    exact ⟨hV',hL'.trans hL,hW'.trans hW⟩

private theorem get_at_pre (pre : List ℕ) (x : ℕ) (xs : List ℕ) :
    (pre++x::xs)[pre.length]?.getD 0=x := by
  induction pre with
  | nil => rfl
  | cons y ys ih => simp

private theorem set_at_pre (pre : List ℕ) (x v : ℕ) (xs : List ℕ) :
    (pre++x::xs).set pre.length v=pre++v::xs := by
  induction pre with
  | nil => rfl
  | cons y ys ih => simp [ih]

/-- At the first success, all more significant digits are passed
unchanged; if the carry is exhausted, every processed digit is zero. -/
theorem ticks_eq_successor (q : ℕ) (hq : 1<q) (pre xs : List ℕ)
    (hv : radixValid q xs) (free : ℕ) :
    ticks q pre.length ⟨pre++xs,free,false⟩ xs.length =
      match radixSuccessor q free xs with
      | none => ⟨pre++List.replicate xs.length 0,free+radixWeight xs,false⟩
      | some (ys,r) => ⟨pre++ys,r,true⟩ := by
  induction xs generalizing pre free with
  | nil => simp [ticks,radixSuccessor,radixWeight]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := radixValid_cons.mp hv
    rw [List.length_cons,ticks_succ_first]
    by_cases hc : q≤x+1
    · have hne : x≠0 := by omega
      have he : (WordState.mk (pre++x::xs) free false).tick q pre.length =
          ⟨(pre++[0])++xs,free+1,false⟩ := by
        simp [WordState.tick,hc,List.append_assoc]
      rw [he,show pre.length+1=(pre++[0]).length by simp]
      rw [ih (pre++[0]) hxs (free+1)]
      have hcarry : ¬(x+1<q ∧ (x≠0 ∨ 0<free)) := by omega
      simp only [radixSuccessor,ite_eq_right hcarry,digitWeight,hne,ite_false]
      cases hs : radixSuccessor q (free+1) xs with
      | none => simp [List.replicate_succ,List.append_assoc,radixWeight,digitWeight,hne,Nat.add_assoc]
      | some pair => rcases pair with ⟨ys,r⟩; simp [List.append_assoc]
    · by_cases hne : x≠0
      · have hcond : x+1<q ∧ (x≠0 ∨ 0<free) := ⟨by omega,Or.inl hne⟩
        simp only [WordState.tick,get_at_pre,set_at_pre,Bool.false_eq_true,ite_false,ite_eq_right hc,ite_eq_left hne]
        rw [ticks_done _ _ _ rfl]
        simp [radixSuccessor,hcond,digitWeight,hne]
      · have hx0 : x=0 := by omega
        subst x
        by_cases hf : 0<free
        · have hcond : 0+1<q ∧ ((0:ℕ)≠0 ∨ 0<free) := ⟨by omega,Or.inr hf⟩
          simp only [WordState.tick,get_at_pre,set_at_pre,Bool.false_eq_true,ite_false,ite_eq_right hc,
            ne_eq,not_true_eq_false,ite_eq_left hf]
          rw [ticks_done _ _ _ rfl]
          simp [radixSuccessor,hcond,digitWeight,hf]
        · have he : (WordState.mk (pre++0::xs) free false).tick q pre.length =
              ⟨(pre++[0])++xs,free,false⟩ := by
            simp [WordState.tick,hc,hf,List.append_assoc]
          rw [he,show pre.length+1=(pre++[0]).length by simp,ih (pre++[0]) hxs free]
          have hcarry : ¬(0+1<q ∧ ((0:ℕ)≠0 ∨ 0<free)) := by simp [hf]
          simp only [radixSuccessor,ite_eq_right hcarry,digitWeight,ite_true,Nat.add_zero]
          cases hs : radixSuccessor q free xs with
          | none => simp [List.replicate_succ,List.append_assoc,radixWeight,digitWeight]
          | some pair => rcases pair with ⟨ys,r⟩; simp [List.append_assoc]

end TruthMines.Core.Complexity.SubexponentialSAT.RadixMachine
