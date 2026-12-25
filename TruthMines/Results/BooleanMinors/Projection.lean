module

public import TruthMines.Results.BooleanMinors.Right

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
open Filter

variable {d k : ℕ}

namespace Family

variable (R : Family d k)

abbrev Table (k d : ℕ) := Input k → Space d

/-- At every remaining live coordinate the assigned projection is the
reference index. All completed coordinates are also ordinary projections. -/
def Placed (i : Fin k) (v : Table k d) (j : ℕ) : Prop :=
  ∀ᶠ n in U, ∃ p : Domain d n → Fin k,
    (∀ x u, v x n u = x (p u)) ∧ ∀ u, R.A j n u = 1 → p u = i

def changeBit (i l : Fin k) (v : Table k d) (z : Space d) : Table k d :=
  fun x => v x + if x i + x l = 0 then 0 else z

theorem change_apply (i l : Fin k) (v : Table k d) (z : Space d)
    (x : Input k) (n) (u) :
    changeBit i l v z x n u = v x n u + (x i + x l) * z n u := by
  rcases bits (x i + x l) with e|e <;> simp [changeBit,e]

theorem nested {j a n : ℕ} (hj : j ≤ a) (hn : a ≤ n)
    (u : Domain d n) (hu : R.A a n u = 1) : R.A j n u = 1 :=
  ((R n).st j).mem ((R n).shrink hj hn _ (show ((R n).st a).inside (R.A a n) from
    ⟨_,rfl⟩)) u (by rw [hu]; exact one_ne_zero)

theorem transfer {i : Fin k} {v : Table k d} {j : ℕ} (hv : R.Placed i v j)
    (l : Fin k) {a : ℕ} (ha : j < a) :
    R.Placed l (changeBit i l v (R.A a)) (a+1) ∧
    R.Placed i (changeBit i l v (R.B a)) (a+1) := by
  unfold Placed
  rw [← eventually_and]
  refine (Filter.Eventually.and hv (large a)).mono fun n hn => ?_
  obtain ⟨⟨p,hp,hq⟩,hn⟩ := hn
  have tr := (R n).nextStage a hn
  have change_one (z : Space d) (hz : ((R n).st a).inside (z n)) :
      ∀ x u, changeBit i l v z x n u = x (if z n u = 0 then p u else l) := by
    intro x u
    rw [change_apply,hp]
    rcases bits (z n u) with e|e
    · simp [e]
    have hi : p u = i := hq u (((R n).st j).mem ((R n).shrink ha.le hn.le _ hz) u
      (by rw [e]; exact one_ne_zero))
    simp [e,hi,xorFlip]
  constructor
  · refine ⟨_,change_one (R.A a) ⟨_,rfl⟩,?_⟩
    intro u hu
    simp [R.nested (Nat.le_succ a) hn u hu]
  · refine ⟨_,change_one (R.B a) tr.pulse,?_⟩
    intro u hu
    have hz : R.B a n u = 0 :=
      tr.spare _ (show ((R n).st (a+1)).inside (R.A (a+1) n) from ⟨_,rfl⟩) u
        (by rw [hu]; exact one_ne_zero)
    simp [hz,hq u (R.nested (by omega) hn u hu)]

end Family

end TruthMines.Results.BooleanMinors
