module

public import TruthMines.Results.EulerianBinary.Machine

/-!
# Lifting states and interval boundaries to the integers

An arc consists of the residues of a half-open interval. A decreasing
lift of each letter makes its inverse action on the two cuts explicit.
Only cuts at residue 1 are exceptional, and both letters take such a
cut to residue 0.
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.EulerianBinary

variable {n : ℕ} {l d i j : ℤ}

def arc (n : ℕ) (l d : ℤ) (x : ZMod n) : Prop :=
  ∃ y : ℤ, (y : ZMod n) = x ∧ l ≤ y ∧ y < l+d

def Fiber (z : ZMod n) (w : List Bool) (l d : ℤ) : Prop :=
  ∀ x, (machine n).eval x w = z ↔ arc n l d x

lemma arc_shift (h : (i : ZMod n) = j) (d : ℤ) (x : ZMod n) :
    arc n i d x → arc n j d x := by
  rintro ⟨y,rfl,hl,hr⟩
  exact ⟨y+j-i,by push_cast; rw [h,add_sub_cancel_right],by omega,by omega⟩

lemma start (z : ZMod n) : ∃ l, Fiber z [] l 1 := by
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective z
  refine ⟨u,fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨u,hx.symm,le_rfl,by omega⟩
  rintro ⟨v,rfl,hv,hv'⟩
  rw [show v=u by omega]
  rfl

lemma small_zero {x : ℤ} (ha : -(n:ℤ) < x) (hb : x < n) (he : (x : ZMod n) = 0) :
    x = 0 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
  rcases lt_trichotomy x 0 with h|h|h
  · have := Int.le_of_dvd (show 0 < -x by omega) (dvd_neg.mpr hd)
    omega
  · exact h
  have := Int.le_of_dvd h hd
  omega

lemma not_full (hd : d < n) : ¬ ∀ x, arc n l d x := by
  intro h
  obtain ⟨y,hy,hl,hr⟩ := h (↑(l-1) : ZMod n)
  have he : ((y-(l-1):ℤ) : ZMod n) = 0 := by rw [Int.cast_sub,hy,sub_self]
  have := small_zero (by omega) (by omega) he
  omega

lemma full [NeZero n] (l : ℤ) (x : ZMod n) : arc n l n x := by
  let z := x-l
  have hz : z.val < n := ZMod.val_lt _
  refine ⟨l+z.val,?_,by omega,by omega⟩
  rw [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
  unfold z
  ring

def lift (n : ℕ) (b : Bool) (x : ℤ) :=
  if b then -1-x+(if (x : ZMod n) = -1 then 1 else 0)
  else 1-x-(if (x : ZMod n) = 0 then 1 else 0)

def normal (b : Bool) (i : ℤ) := if b then -i else 2-i

def cut (n : ℕ) (b : Bool) (i : ℤ) :=
  normal b i + if (i : ZMod n) = 1 then (if b then 1 else -1) else 0

lemma lift_cast (b : Bool) (x : ℤ) :
    (↑(lift n b x) : ZMod n) = (machine n).step x b := by
  cases b
  · by_cases h : (x : ZMod n) = 0 <;> simp [lift,machine,h]
  by_cases h : (x : ZMod n) = -1 <;> simp [lift,machine,h]

lemma lift_lt (n : ℕ) (b : Bool) (x i : ℤ) :
    lift n b x < i ↔ cut n b i ≤ x := by
  cases b
  · have he : x = 1-i → ((x : ZMod n) = 0 ↔ (i : ZMod n) = 1) := by
      intro hx
      rw [hx,Int.cast_sub,Int.cast_one,sub_eq_zero,eq_comm (a := (1 : ZMod n))]
    simp only [lift,cut,normal,Bool.false_eq_true,ite_false]
    split_ifs <;> grind
  have he : x = -i → ((x : ZMod n) = -1 ↔ (i : ZMod n) = 1) := by
    intro hx
    rw [hx,Int.cast_neg,neg_inj]
  simp only [lift,cut,normal,ite_true]
  split_ifs <;> grind

private lemma representative (x : ZMod n) (b : Bool) (y : ℤ)
    (hy : (y : ZMod n) = (machine n).step x b) :
    ∃ t : ℤ, (t : ZMod n) = x ∧ lift n b t = y := by
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective x
  let t := u+lift n b u-y
  have ht : (t : ZMod n) = u := by
    unfold t
    rw [Int.cast_sub,Int.cast_add,lift_cast,hy,add_sub_cancel_right]
  refine ⟨t,ht,?_⟩
  have hu : t = u+lift n b u-y := rfl
  unfold lift at hu ⊢
  rw [ht]
  split_ifs at hu ⊢ <;> omega

lemma pull (n : ℕ) (b : Bool) (l d : ℤ) (x : ZMod n) :
    arc n l d ((machine n).step x b) ↔
      arc n (cut n b (l+d)) (cut n b l - cut n b (l+d)) x := by
  constructor
  · rintro ⟨y,hy,hl,hr⟩
    obtain ⟨t,rfl,rfl⟩ := representative _ _ _ hy
    refine ⟨t,rfl,(lift_lt ..).mp hr,?_⟩
    rw [add_sub_cancel,← not_le,← lift_lt]
    exact hl.not_gt
  rintro ⟨t,rfl,hl,hr⟩
  rw [add_sub_cancel] at hr
  exact ⟨lift n b t,lift_cast ..,not_lt.mp (fun h => hr.not_ge ((lift_lt ..).mp h)),
    (lift_lt ..).mpr hl⟩

lemma Fiber.next {z : ZMod n} {w : List Bool} (H : Fiber z w l d) (b : Bool)
    (h : (↑(cut n b (l+d)) : ZMod n) = i) (hd : cut n b l - cut n b (l+d) = j) :
    Fiber z (b::w) i j := by
  intro x
  rw [Automaton.eval_cons,H,pull,hd]
  exact ⟨arc_shift h j x,arc_shift h.symm j x⟩

end TruthMines.Results.EulerianBinary
