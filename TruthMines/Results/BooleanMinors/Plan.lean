module

public import TruthMines.Results.BooleanMinors.Triangles

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
variable {G : Type} [Group G] {k : ℕ}

namespace Alphabet
variable (E : Alphabet G)

/-- Compute one correction on exactly the rows where the two inputs differ. -/
theorem conditional (hk : Odd k) (i l : Fin k) :
    Walk E i i (fun x => E.correction (E.count i x) ^ delta i l x) := by
  apply ((((E.outbound i l).join (E.pulse l)).join (E.inbound i l)).join (E.pulse i).inv).same
  intro x
  simp only [Pi.mul_apply,Pi.inv_apply,charge,delta]
  rcases bits (x i + x l) with e|e
  · rw [e, E.same_count i l x e]; simp
  rw [e, E.complement i l x e,zpow_sub E.b (E.scale k * k),E.scale_eq .b hk]
  simp [correction,zpow_sub]

theorem closed_walk (hk : Odd k) (i : Fin k) :
    Walk E i i (fun x => E.plan (E.count i x)) :=
  (Walk.weight (fun x => E.correction (E.count i x)) (E.scale k)
    (delta i) (E.conditional hk i)).join (E.pulse i)

theorem weight_ref (i : Fin k) (x : Input k) :
    E.count i x = if x i = 0 then E.scale k * wt x else E.scale k * k - E.scale k * wt x := by
  rcases bits (x i) with h|h
  · simp [h,count,wt,delta]
  have e (j) : delta i j x + iv (x j) = 1 := by
    rcases bits (x j) with q|q <;> simp [h,q,delta,show (1:Bit)+1=0 from cancelBit _]
  have h1 : E.count i x + E.scale k * wt x = E.scale k * k := by
    unfold count wt
    rw [← mul_add,← Finset.sum_add_distrib]; simp [e]
  rw [ite_eq_right (by simp [h])]; omega

end Alphabet

end TruthMines.Results.BooleanMinors
