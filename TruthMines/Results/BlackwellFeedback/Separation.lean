module

public import TruthMines.Results.BlackwellFeedback.Statement
public import TruthMines.Results.BlackwellFeedback.Cancellative
public import TruthMines.Results.BlackwellFeedback.Achieve

/-!
# A strict advantage for noiseless feedback at zero error

A nonadaptive encoder chooses one whole input word from its
own message. Each terminal must recover the other message
from its own message and the common output, for every pair.
The achievable-rate conventions agree with ZeroErrorAchievable.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
variable {A B : Type} {n : ℕ}

theorem NoFeedback.protocol [Nonempty A] [Nonempty B]
    {u : A → Word Bool n} {v : B → Word Bool n} (h : NoFeedback u v) :
    Talk n (fun (_ : A) (b : B) ↦ b) (fun (a : A) (_ : B) ↦ a) := by
  let f := fun a ↦ Function.invFun (fun b ↦ output (u a) (v b))
  let g := fun b ↦ Function.invFun (fun a ↦ output (u a) (v b))
  have hf : ∀ a b, f a (output (u a) (v b)) = b :=
    fun a ↦ Function.leftInverse_invFun (h.1 a)
  have hg : ∀ a b, g b (output (u a) (v b)) = a :=
    fun a b ↦ Function.leftInverse_invFun (h.2 b) a
  simpa only [hf,hg] using (show Talk n (fun a b ↦ f a (output (u a) (v b)))
    (fun a b ↦ g b (output (u a) (v b))) from (talk_word n u v).post f g)

def silent (w : Word Bool n) := univ.filter (fun i ↦ w i = false)

theorem cancel {x y z : Word Bool n} (e : silent y \ silent x = silent z \ silent x) :
    output x y = output x z := by
  funext i
  have hh := Finset.ext_iff.mp e i
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;>
    simp [silent,output,hx,hy,hz] at hh ⊢

theorem no_feedback_bound [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {u : A → Word Bool n} {v : B → Word Bool n} (h : NoFeedback u v) :
    log (Fintype.card A) + log (Fintype.card B) ≤ 2 * n * log (3/2) := by
  rw [← Fintype.card_fin n]
  apply cancellative_bound (silent ∘ u) (silent ∘ v)
  · intro b a a' e
    apply h.2 b
    have h' := cancel (x := v b) (y := u a) (z := u a')
      (by ext i; simpa using Finset.ext_iff.mp e i)
    funext j
    simpa [output,Bool.and_comm] using congrFun h' j
  intro a b b' e
  apply h.1 a
  exact cancel (by ext i; simpa using Finset.ext_iff.mp e i)

private theorem zero : NoFeedbackAchievable 0 := by
  intro ε hε n
  let u := fun (_ : Fin 1) (_ : Fin n) ↦ false
  have hz : (0 - ε) * n * log 2 ≤ log (↑(1 : ℕ)) := by
    simp only [Nat.cast_one,log_one,zero_sub,neg_mul,neg_nonpos]
    exact mul_nonneg (by positivity) (log_pos (by norm_num)).le
  exact ⟨n,1,1,le_rfl,Nat.one_pos,Nat.one_pos,hz,hz,u,u,fun _ _ _ _ ↦ Subsingleton.elim ..,
    fun _ _ _ _ ↦ Subsingleton.elim ..⟩

theorem noFeedbackCapacity_le : noFeedbackCapacity ≤ log (3/2) / log 2 := by
  apply csSup_le ⟨0,zero⟩
  intro r h
  change NoFeedbackAchievable r at h
  by_contra! hr
  let ε := (r-log (3/2) / log 2)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨n,a,b,hn,ha,hb,h₁,h₂,u,v,huv⟩ := h ε hε 1
  let _ : NeZero a := ⟨ha.ne'⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  have hc := no_feedback_bound huv
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hlt : log (3/2) / log 2 < r-ε := by unfold ε; linarith
  have hl := (div_lt_iff₀ (log_pos (by norm_num))).mp hlt
  linarith only [mul_lt_mul_of_pos_left hl hp,h₁,h₂,hc]

open TruthMines.Core.InformationTheory.Grid

/-- Fixed-length zero-error capacity increases by more than
0.0122 bits per use in each direction with feedback. -/
theorem feedback_gain : noFeedbackCapacity + 0.0122 < zeroErrorCapacity := by
  have hh := log_upper (n := 3) (d := 2) (x := 405465120) (by decide +kernel)
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh
  have hu : log (3/2) / log 2 < 0.585 := by
    apply (div_lt_iff₀ (log_pos (by norm_num))).mpr
    linarith only [hh,lower_two]
  linarith only [hu,noFeedbackCapacity_le,feedback_lower]


end TruthMines.BMC.Feedback
