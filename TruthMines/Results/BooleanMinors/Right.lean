module

public import TruthMines.Results.BooleanMinors.Left

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
open Filter

variable {d k : ℕ}

namespace Family

variable (R : Family d k)

def history (i : ℕ) (x : Space d) : Prop := ∀ᶠ n in U, x n ∈ ((R n).st i).past

theorem later {i j : ℕ} (h : i < j) {x : Space d} (hx : R.history i x) :
    R.history j x :=
  (Filter.Eventually.and hx (large j)).mono fun n hn =>
    (R n).enlarge h.le hn.2.le _ hn.1

theorem record {i j : ℕ} (h : i < j) {x : Space d} (hx : R.history i x) :
    R.history (j+1) (x+R.A j) ∧ R.history (j+1) (x+R.B j) := by
  unfold history
  rw [← Filter.eventually_and]
  refine (Filter.Eventually.and (R.later h hx) (large j)).mono fun n hn => ?_
  rw [((R n).nextStage j hn.2).history]
  exact ((R n).st j).extend_more _ _ hn.1

theorem agree (i : ℕ) (x : Space d) (hx : R.history i x) :
    (R.engine.a R.topTest).val x = (R.engine.b R.topTest).val x := by
  apply lim_congr
  refine (large i).mono fun j hj => ?_
  apply lim_congr
  refine (Filter.Eventually.and (R.later hj hx) (large j)).mono fun n hn => ?_
  exact ((R n).nextStage j hn.2).matchRead _ hn.1

theorem trailing (m : Moves d) (hm : R.engine.W m) :
    R.out (m * R.engine.b) = R.out (m * R.engine.a) := by
  let P (g : Moves d) := ∀ i x, R.history i x →
    (g (R.engine.a R.topTest)).val x = (g (R.engine.b R.topTest)).val x
  have hp : P m := by
    apply R.cons hm P R.agree
    · intro w hw i x hx
      simp only [Equiv.Perm.mul_apply, a_eval]
      exact lim_congr ((large i).mono (fun j hj => hw _ _ (R.record hj hx).1))
    · intro w hw i x hx
      simp only [Equiv.Perm.mul_apply, b_eval]
      exact lim_congr ((large i).mono (fun j hj => hw _ _ (R.record hj hx).2))
  exact (hp 0 0 (Eventually.of_forall (fun n => (R n).start))).symm

theorem reads : R.engine.Reads R.out := by
  refine ⟨R.leading,fun m hm => ?_⟩
  have hh := R.trailing _ (hm.mul (R.engine.winv .a))
  rw [mul_assoc,mul_assoc,inv_mul_cancel,mul_one] at hh
  unfold Alphabet.c
  exact hh

end Family

end TruthMines.Results.BooleanMinors
