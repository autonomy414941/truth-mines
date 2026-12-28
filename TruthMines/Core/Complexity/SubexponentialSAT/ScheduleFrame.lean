module

public import TruthMines.Core.Complexity.SubexponentialSAT.BalanceCompute

/-! Shared preservation invariant for the schedule-candidate evaluator.
All outer cursors, original family data, and runtime dimensions remain
unchanged while temporary color and bucket arrays are rebuilt. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open FiniteStackTM2.Structured BoundedLanguage.Expression

def prepStable (x : Scalar) : Prop := x.val<134 ∨ (135<x.val ∧ x.val<150) ∨ 220<x.val

instance (x : Scalar) : Decidable (prepStable x) := by unfold prepStable; infer_instance

theorem prepStable_ne {x y : Scalar} (hx : prepStable x)
    (hy : (134≤y.val ∧ y.val≤135) ∨ (150≤y.val ∧ y.val≤220)) : x≠y := by
  intro he
  rw [he] at hx
  unfold prepStable at hx
  omega

structure AuxFrame (written : List Buffer) (M N : Registers Scalar Buffer) : Prop where
  scalar : ∀ x,prepStable x→N.scalar x=M.scalar x
  array : ∀ a,a∉written→N.array a=M.array a

theorem AuxFrame.trans {a b : List Buffer} {M N P : Registers Scalar Buffer}
    (h : AuxFrame a M N) (h' : AuxFrame b N P) : AuxFrame (a++b) M P :=
  ⟨fun x hx => (h'.scalar x hx).trans (h.scalar x hx),fun x hx =>
    (h'.array x (fun hm => hx (List.mem_append_right _ hm))).trans (h.array x (fun hm => hx (List.mem_append_left _ hm)))⟩

theorem AuxFrame.mono {a b : List Buffer} {M N : Registers Scalar Buffer}
    (h : AuxFrame a M N) (hab : ∀ x∈a,x∈b) : AuxFrame b M N :=
  ⟨h.scalar,fun x hx => h.array x (fun he => hx (hab x he))⟩

theorem AuxFrame.set {M : Registers Scalar Buffer} {x : Scalar} (v : ℕ)
    (hx : ¬prepStable x) : AuxFrame [] M (M.setScalar x v) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro y hy
  have hn : y≠x := by intro he; subst y; exact hx hy
  exact Registers.scalar_set_ne _ hn _

theorem AuxFrame.ofColorPair {M N : Registers Scalar Buffer} (h : ColorPairFrame M N) : AuxFrame [varColors,factorColors] M N := by
  refine ⟨?_,?_⟩
  · intro x hx
    apply h.scalar x
    · intro j
      exact (prepStable_ne hx (Or.inr (by change 150≤150+j.val ∧ 150+j.val≤220; have := j.isLt; omega))).symm
    all_goals exact prepStable_ne hx (by decide)
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
    exact h.array a ha.1 ha.2

theorem AuxFrame.ofLabel {M N : Registers Scalar Buffer} {dst : Buffer} (h : LabelFrame dst M N) : AuxFrame [dst] M N :=
  ⟨fun x hx => h.scalar x (prepStable_ne hx (by decide)) (prepStable_ne hx (by decide))
    (prepStable_ne hx (by decide)) (prepStable_ne hx (by decide)),fun a ha => h.array a (by simpa using ha)⟩

theorem AuxFrame.ofBucket {M N : Registers Scalar Buffer} {cnt rnk : Buffer} (h : BucketFrame cnt rnk M N) : AuxFrame [cnt,rnk] M N := by
  refine ⟨?_,?_⟩
  · intro x hx
    exact h.scalar x (fun j => (prepStable_ne hx (by fin_cases j <;> decide)).symm) (prepStable_ne hx (by decide)) (prepStable_ne hx (by decide))
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
    exact h.array a ha.1 ha.2

theorem AuxFrame.ofBalance {M N : Registers Scalar Buffer} (h : BalanceFrame M N) : AuxFrame [] M N :=
  ⟨fun x hx => h.scalar x (fun j => (prepStable_ne hx (by fin_cases j <;> decide)).symm),fun a _ => congrFun h.array a⟩

theorem WidthPairData.reframeAux {Q s d f dv de B : ℕ} {M N : Registers Scalar Buffer} {as : List Buffer}
    (h : WidthPairData Q s d f dv de B M) (hb : BoundedLanguage.Bounded B N) (hf : AuxFrame as M N) :
    WidthPairData Q s d f dv de B N :=
  ⟨hb,(hf.scalar _ (by decide)).trans h.variables',(hf.scalar _ (by decide)).trans h.factors,
    (hf.scalar _ (by decide)).trans h.vwidth,(hf.scalar _ (by decide)).trans h.ewidth,
    (hf.scalar _ (by decide)).trans h.firstLength,(hf.scalar _ (by decide)).trans h.length,
    h.vbound,h.ebound,h.vpow,h.epow⟩

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
