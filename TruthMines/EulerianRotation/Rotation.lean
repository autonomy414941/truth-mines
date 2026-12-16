import TruthMines.EulerianBinary.Track

/-!
# Changing the rotation of the two reflections

Precompose the second letter by a translation. This changes neither
the Eulerian condition nor the interval property. In scaled coordinates
the ordinary reflections differ by one unit, regardless of the choice
of rotation.
-/

open Finset TruthMines.CernyCubicResetBound
open TruthMines.EulerianBinary (machine arc pull cut normal)

namespace TruthMines.EulerianRotation

variable {n u d : ℕ} [NeZero n] {s t z : ZMod n} {w : List Bool}

def shift (s : ZMod n) (b : Bool) := if b then s+2 else 0

def rot (s : ZMod n) : Automaton (ZMod n) Bool :=
  ⟨fun x b => (machine n).step (x - shift s b) b⟩

lemma balance (s : ZMod n) (S : Finset (ZMod n)) :
    #((rot s).preimage S [false]) + #((rot s).preimage S [true]) = 2*#S := by
  let f (x : ZMod n) := if x ∈ S then 1 else 0
  have hh (b : Bool) : (∑ x, f ((rot s).step x b)) = ∑ x, f ((machine n).step x b) :=
    Equiv.sum_comp (Equiv.subRight (shift s b)) (fun x => f ((machine n).step x b))
  have hs : (∑ x, f ((rot s).step x false)) + (∑ x, f ((rot s).step x true)) =
      2 * ∑ x, f x := by rw [hh,hh,EulerianBinary.balanced]
  simpa only [f,Automaton.preimage,Automaton.eval_singleton,← card_filter,
    filter_mem_eq_inter,univ_inter] using! hs

structure Parameters (s : ZMod n) (u : ℕ) : Prop where
  inv : s * u = 1
  pos : 1 ≤ u
  size : 2*u+2 ≤ n

def residue (n : ℕ) [NeZero n] (u d : ℕ) : ℕ := ((u : ZMod n)*d).val

lemma cast_residue (n : ℕ) [NeZero n] (u d : ℕ) :
    (↑(residue n u d) : ZMod n) = u*(d : ZMod n) := ZMod.natCast_zmod_val _

lemma Parameters.scale (h : Parameters s u) (d : ℕ) :
    s * (residue n u d : ZMod n) = d := by rw [cast_residue,← mul_assoc,h.inv,one_mul]

omit [NeZero n] in
lemma Parameters.zero (h : Parameters s u) (t : ZMod n) : s*t = 0 ↔ t = 0 := by
  constructor
  · intro ht
    calc t = (s*u)*t := by rw [h.inv,one_mul]
         _ = (u:ZMod n)*(s*t) := by ring
         _ = 0 := by rw [ht,mul_zero]
  intro ht
  rw [ht,mul_zero]

/-- t is the scaled displacement of the left cut from 1. -/
def Fiber (s z : ZMod n) (w : List Bool) (t : ZMod n) (d : ℕ) : Prop :=
  ∀ x, (rot s).eval x w = z ↔ arc n 0 d (x-(1+s*t))

omit [NeZero n] in
lemma start (s t : ZMod n) : Fiber s (1+s*t) [] t 1 := by
  intro x
  change x = 1+s*t ↔ _
  constructor
  · rintro rfl
    exact ⟨0,by simp,le_rfl,by omega⟩
  rintro ⟨y,hy,hl,hr⟩
  rw [show y=0 by omega,Int.cast_zero] at hy
  exact sub_eq_zero.mp hy.symm

omit [NeZero n] in
lemma Parameters.start_any (h : Parameters s u) (z : ZMod n) : ∃ t, Fiber s z [] t 1 := by
  let t := (↑u : ZMod n)*(z-1)
  have he : 1+s*t = z := by unfold t; rw [← mul_assoc,h.inv]; ring
  exact ⟨t,he ▸ start s t⟩

omit [NeZero n] in
lemma Fiber.not_full (H : Fiber s z w t d) (hd : d < n) :
    ¬ ∀ x, (rot s).eval x w = z := by
  intro hw
  apply EulerianBinary.not_full (l := 0) (n := n) (d := d) (by omega)
  intro x
  simpa only [add_sub_cancel_right] using (H _).mp (hw (x+(1+s*t)))

lemma Fiber.full (H : Fiber s z w t n) : (rot s).IsResetWord w :=
  ⟨z,fun x => (H x).mpr (EulerianBinary.full _ _)⟩

omit [NeZero n] in
private lemma translate (l d : ℤ) (x : ZMod n) :
    arc n 0 d (x-l) ↔ arc n l d x := by
  constructor
  · rintro ⟨y,hy,hl,hr⟩
    exact ⟨y+l,by rw [Int.cast_add,hy,sub_add_cancel],by omega,by omega⟩
  rintro ⟨y,rfl,hl,hr⟩
  exact ⟨y-l,Int.cast_sub ..,by omega,by omega⟩

def turn (n : ℕ) (b : Bool) : ZMod n := if b then 1 else 0

def slip (b : Bool) (x : ZMod n) : ℤ :=
  if x = 0 then (if b then 1 else -1) else 0

omit [NeZero n] in
private lemma cut_cast (h : Parameters s u) (b : Bool) (l : ℤ)
    (hl : (l : ZMod n) = 1+s*t) :
    (↑(cut n b l) : ZMod n) + shift s b =
      1+s*(turn n b-t+u*(slip b t : ZMod n)) := by
  have he : (l : ZMod n) = 1 ↔ t = 0 := by rw [hl,add_eq_left,h.zero]
  have hw : cut n b l = normal b l + slip b t := by simp only [cut,slip,he]
  rw [hw,Int.cast_add,mul_add s (turn n b-t),← mul_assoc,h.inv]
  cases b <;> simp only [normal,shift,turn,Bool.false_eq_true,ite_true,ite_false]
    <;> push_cast <;> rw [hl] <;> ring

lemma Fiber.next (h : Parameters s u) (H : Fiber s z w t d) (b : Bool)
    {j : ℕ} {a : ZMod n}
    (ht : turn n b-(t+(residue n u d : ZMod n))+u*(slip b (t+(residue n u d : ZMod n)) : ZMod n) = a)
    (hd : (d:ℤ) + slip b t - slip b (t+(residue n u d : ZMod n)) = j) :
    Fiber s z (b::w) a j := by
  obtain ⟨l,hl⟩ := ZMod.intCast_surjective (1+s*t)
  have hr : (↑(l+d:ℤ) : ZMod n) = 1+s*(t+(residue n u d : ZMod n)) := by
    rw [Int.cast_add,Int.cast_natCast,hl,mul_add,h.scale,add_assoc]
  have hc := cut_cast h b _ hr
  rw [ht] at hc
  have hd' : cut n b l - cut n b (l+d) = j := by
    have hl' : (l : ZMod n) = 1 ↔ t = 0 := by rw [hl,add_eq_left,h.zero]
    have hr' : (↑(l+d:ℤ) : ZMod n) = 1 ↔ t+(residue n u d : ZMod n) = 0 := by
      rw [hr,add_eq_left,h.zero]
    rw [← hd]
    simp only [cut,hl',hr']
    cases b <;> simp only [normal,slip,Bool.false_eq_true,ite_true,ite_false] <;> ring
  intro x
  rw [Automaton.eval_cons,H,← hl,translate]
  change arc n l d ((machine n).step (x-shift s b) b) ↔ _
  rw [pull,hd',← translate,← hc]
  rw [add_comm _ (shift s b),← sub_sub]

end TruthMines.EulerianRotation
