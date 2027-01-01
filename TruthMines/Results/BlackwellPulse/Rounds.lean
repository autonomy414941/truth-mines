module

public import TruthMines.Results.BlackwellPulse.Signals
import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Exact

/-!
# Retries with one stop signal

Until the stop word is seen the first user sends zero at the
chosen position. A difference between the second input and
the output identifies the position. After this event the rest
of the stream and the displaced tag can be sent one way.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Feedback Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {L r t : ℕ}

def sees (i : Fin L) (w : Stream L r t) := ∃ j, (w j).1 i = true

private abbrev First (L : ℕ) := Fin L × Word Bool L
private abbrev Second (L r t : ℕ) := Stream L r (t+1) × Word Bool L

private def tail (w : Stream L r (t+1)) : Stream L r t :=
  Fin.tail (α := fun _ ↦ Packet L r) w

private def join (w : Word Bool L) (p : Letter r) (s : Stream L r t) : Stream L r (t+1) :=
  Fin.cons (α := fun _ ↦ Packet L r) (w,p) s

private theorem join_eq (w : Stream L r (t+1)) :
    join (w 0).1 (w 0).2 (tail w) = w := by simp [join,tail]

private def signal (b : Second L r t) : Word Bool r :=
  if b.2 = (b.1 0).1 then (b.1 0).2.val else stop r

private def received (s : Word Bool r) (a : First L) (b : Second L r t) :
    Stream L r (t+1) :=
  if h : s = stop r then join (Function.update a.2 a.1 true) (b.1 0).2 (tail b.1)
  else join a.2 ⟨s,h⟩ (tail b.1)

private def decoded [NeZero L] (g : Fin L → Stream L r t → Fin L)
    (s : Word Bool r) (a : First L) (b : Second L r t) : Fin L :=
  if s = stop r then locate b.2 (b.1 0).1 else g a.1 (tail b.1)

private theorem resume [NeZero L] [NeZero r] {g : Fin L → Stream L r t → Fin L}
    (h : Talk (duration L r t) (fun _ w ↦ w) g) (s : Word Bool r) :
    Talk (duration L r t) (received s) (decoded g s) := by
  unfold received decoded
  by_cases hs : s = stop r
  · have hh := (transmit (First L) (stream_bound L r t)).pre id
      (fun b : Second L r t ↦ (tail b.1,(b.1 0).2))
    simpa only [hs,ite_true,dite_true,id] using hh.post
      (fun a z ↦ join (Function.update a.2 a.1 true) z.2 z.1)
      (fun b _ ↦ locate b.2 (b.1 0).1)
  have hh := h.pre (Prod.fst : First L → Fin L) (fun b : Second L r t ↦ tail b.1)
  simpa only [hs,ite_false,dite_false] using
    hh.post (fun a w ↦ join a.2 ⟨s,hs⟩ w) (fun _ i ↦ i)

private def obs (i : Fin L) (w : Stream L r (t+1)) := output (mark i) (w 0).1

private theorem round_eq [NeZero L] (g : Fin L → Stream L r t → Fin L)
    (i : Fin L) (w : Stream L r (t+1)) :
    let p := obs i w
    let s := signal (w,p)
    received s (i,p) (w,p) = w ∧
      decoded g s (i,p) (w,p) = if (w 0).1 i then i else g i (tail w) := by
  dsimp only [obs,signal,received,decoded]
  cases h : (w 0).1 i
  · have hp := (missed i (w 0).1).mpr h
    simpa only [hp,ite_true,dite_eq_right (w 0).2.property,ite_eq_right (w 0).2.property,
      Bool.false_eq_true,ite_false,and_true] using join_eq w
  have hp : output (mark i) (w 0).1 ≠ (w 0).1 := by rw [Ne,missed,h]; decide
  simp only [hp,ite_false,dite_true,ite_true,(reveal i (w 0).1).mpr h,join_eq,found i _ h,
    and_self]

theorem play [NeZero L] [NeZero r] (t : ℕ) :
    ∃ g : Fin L → Stream L r t → Fin L,
      Talk (duration L r t) (fun _ w ↦ w) g ∧ ∀ i w, sees i w → g i w = i := by
  induction t with
  | zero =>
    have hh := Talk.extend (Talk.done (fun _ : Fin L ↦ (Fin.elim0 : Stream L r 0))
      (fun _ : Stream L r 0 ↦ (0 : Fin L))) (Nat.zero_le (duration L r 0))
    have he : (fun (_ : Fin L) (_ : Stream L r 0) ↦ (Fin.elim0 : Stream L r 0)) =
        fun _ w ↦ w := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim ..
    rw [he] at hh
    exact ⟨_,hh,fun _ _ ⟨j,_⟩ ↦ Fin.elim0 j⟩
  | succ t ih =>
    obtain ⟨g,ht,he⟩ := ih
    let f := fun (i : Fin L) (w : Stream L r (t+1)) ↦ if (w 0).1 i then i else g i (tail w)
    refine ⟨f,?_,?_⟩
    · have h₀ := (talk_word L mark (fun w : Stream L r (t+1) ↦ (w 0).1)).post Prod.mk Prod.mk
      have h₁ := announce signal received (decoded g) (resume ht)
      rw [show duration L r (t+1) = L+(r+duration L r t) by unfold duration; ring]
      convert h₀.thenDo h₁ using 1
      · exact funext fun i ↦ funext fun w ↦ (round_eq g i w).1.symm
      exact funext fun i ↦ funext fun w ↦ (round_eq g i w).2.symm
    intro i w hw
    unfold f
    split
    · rfl
    rename_i hn
    obtain ⟨j,hj⟩ := hw
    cases j using Fin.cases with
    | zero => contradiction
    | succ j => exact he i (tail w) ⟨j,hj⟩


end TruthMines.BMC.Pulse
