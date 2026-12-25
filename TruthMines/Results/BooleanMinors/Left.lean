module

public import TruthMines.Results.BooleanMinors.Family

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
open Filter

variable {d k : ℕ}

namespace Family

variable (R : Family d k)

def active (i : ℕ) (x : Space d) : Prop := ∀ᶠ n in U, ((R n).st i).inside (x n)

theorem activeA {i j : ℕ} (h : i ≤ j) : R.active i (R.A j) := by
  exact (large j).mono (fun n hn => (R n).shrink h hn.le _ ⟨_,rfl⟩)

theorem activeB {i j : ℕ} (h : i ≤ j) : R.active i (R.B j) := by
  exact (large j).mono (fun n hn => (R n).shrink h hn.le _ ((R n).nextStage j hn).pulse)

theorem active_add {i : ℕ} {x y : Space d} (hx : R.active i x) (hy : R.active i y) :
    R.active i (x+y) :=
  (Filter.Eventually.and hx hy).mono fun n h => ((R n).st i).add h.1 h.2

def Stable (m : Moves d) : Prop :=
  ∀ i x, R.active i x →
    (m R.topTest).val (x + R.A i) = (m R.topTest).val (x + 1)

theorem stable {m : Moves d} (hm : R.engine.W m) : R.Stable m := by
  apply R.cons hm R.Stable
  · intro i x hx
    apply lim_congr
    exact Filter.Eventually.mono hx (fun n hn => ((R n).st i).read _ hn)
  · intro w hw i x hx
    simp only [Equiv.Perm.mul_apply, a_eval]
    apply lim_congr
    refine (large i).mono fun j hj => ?_
    rw [add_right_comm, add_right_comm x 1]
    exact hw i _ (R.active_add hx (R.activeA hj.le))
  · intro w hw i x hx
    simp only [Equiv.Perm.mul_apply,b_eval]
    apply lim_congr
    refine (large i).mono fun j hj => ?_
    rw [add_right_comm, add_right_comm x 1]
    exact hw i _ (R.active_add hx (R.activeB hj.le))

theorem cancel_AA {m : Moves d} (hm : R.engine.W m) (i j : ℕ) (h : i < j) :
    (m R.topTest).val (R.A i + R.A j) = R.out m := by
  have hs := R.stable hm
  have hz : R.A j + R.A j = 0 := by ext n u; simp
  rw [add_comm (R.A i), hs i _ (R.activeA h.le), ← hs j _ (R.activeA le_rfl), hz]
  rfl

theorem leading (m : Moves d) (hm : R.engine.W m) :
    R.out (R.engine.a * R.engine.a * m) = R.out m := by
  unfold out
  simp only [Equiv.Perm.mul_apply,a_eval,zero_add]
  apply lim_eq
  exact Eventually.of_forall (fun i => lim_eq ((large i).mono (R.cancel_AA hm i)))

end Family

end TruthMines.Results.BooleanMinors
