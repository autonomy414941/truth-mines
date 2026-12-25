module

public import TruthMines.Results.BooleanMinors.Projection

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
open Filter

variable {d k : ℕ}

namespace Family

variable (R : Family d k)

theorem at_edge (v : Table k d) (i l : Fin k) (H : Input k → Test d)
    (z : ℕ → Space d) :
    ∀ᶠ j in U, ∀ x : Input k,
      ((edge ((shift z).perm (d+1)) i l x) (H x)).val (v x) =
        (H x).val (changeBit i l v (z j) x) := by
  apply eventually_all.mpr
  intro x
  rcases bits (x i + x l) with e|e
  · exact Eventually.of_forall (fun _ => by simp [edge,delta,changeBit,e])
  simp only [edge,delta,e,iv_one,zpow_one,changeBit,one_ne_zero,↓reduceIte]
  exact (lim_spec (fun j => (H x).val (v x + z j))).mono (fun _ h => h.symm)

/-- Fix the indices realizing a walk in order. Each limit may be specialized
simultaneously for all rows, with any remaining suffix as continuation. -/
theorem realize {i l : Fin k} {w : Input k → Moves d} (hw : Walk R.engine i l w)
    (v : Table k d) (j : ℕ) (hv : R.Placed i v j) (H : Input k → Test d) :
    ∃ y a, R.Placed l y a ∧ ∀ x, (w x (H x)).val (v x) = (H x).val (y x) := by
  induction hw generalizing v j H with
  | nil => exact ⟨v,j,hv,fun _ => rfl⟩
  | move i l =>
    obtain ⟨a,ha,he⟩ := ((large j).and (at_edge v i l H R.A)).exists
    exact ⟨_,_,(R.transfer hv l ha).1,he⟩
  | tap i l =>
    obtain ⟨a,ha,he⟩ := ((large j).and (at_edge v i l H R.B)).exists
    exact ⟨_,_,(R.transfer hv l ha).2,he⟩
  | @join i l u p q _ _ ih jh =>
    obtain ⟨z,a,hz,he⟩ := ih v j hv (fun x => q x (H x))
    obtain ⟨y,c,hy,hg⟩ := jh z a hz H
    exact ⟨y,c,hy,fun x => (he x).trans (hg x)⟩

def initial (i : Fin k) : Table k d := fun x _ _ => x i

theorem init_eval (i : Fin k) (m : Moves d) (hm : R.engine.W m) (x : Input k) :
    (m R.topTest).val (initial i x) = R.out (R.engine.a ^ iv (x i) * m) := by
  rcases bits (x i) with e|e
  · have h : initial (d := d) i x = 0 := by ext n u; exact e
    rw [h,e,iv_zero,zpow_zero,one_mul]; rfl
  have h : initial (d := d) i x = 1 := by ext n u; exact e
  rw [h,e,iv_one,zpow_one,out,Equiv.Perm.mul_apply,a_eval]
  symm
  apply lim_eq
  exact Eventually.of_forall (fun j => by
    have hz : R.active j (0 : Space d) := Eventually.of_forall (fun n => ((R n).st j).nil)
    simpa only [zero_add] using R.stable hm j _ hz)

include R in
theorem impossible (hk : Odd k) (i : Fin k) : False := by
  let w := fun x : Input k => R.engine.plan (R.engine.count i x)
  have hw : Walk R.engine i i w := R.engine.closed_walk hk i
  have hv : R.Placed i (initial i) 0 :=
    Eventually.of_forall (fun _ => ⟨fun _ => i,fun _ _ => rfl,fun _ _ => rfl⟩)
  obtain ⟨y,a,hy,he⟩ := R.realize hw (initial i) 0 hv (fun _ => R.topTest)
  have hrow (x : Input k) :
      R.topTest.val (y x) = R.out (R.engine.plan (R.engine.scale k * wt x)) :=
    (he x).symm.trans ((R.init_eval i _ (hw.word x) x).trans (R.reads.symmetric hk i x))
  have hs : ∀ᶠ n in U, ∀ x, (R n).f (y x n) = R.topTest.val (y x) :=
    eventually_all.mpr (fun x => lim_spec _)
  obtain ⟨n,⟨p,hp,_⟩,hn⟩ := (Filter.Eventually.and hy hs).exists
  apply (R n).miss
  refine ⟨p,fun x z h => ?_⟩
  have ha (u : Input k) : y u n = u ∘ p := funext (hp u)
  rw [← ha,← ha,hn,hn,hrow,hrow,h]

end Family

end TruthMines.Results.BooleanMinors
