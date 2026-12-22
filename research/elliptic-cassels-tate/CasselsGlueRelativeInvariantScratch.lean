import Mathlib.Algebra.Group.Hom.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsGlueRelativeInvariantScratch

variable {I B C : Type} {A : I → Type}
variable [∀ i, AddCommGroup (A i)] [AddCommGroup B] [AddCommGroup C]
variable (into : ∀ i, A i →+ B) (chart : ∀ i, A i →+ C)

variable (hInj : ∀ i, Function.Injective (into i))
variable (hCover : ∀ x : B, ∃ (i : I) (a : A i), into i a = x)
variable (hDir : ∀ i j, ∃ (k : I) (f : A i →+ A k) (g : A j →+ A k),
  (into k).comp f = into i ∧ (into k).comp g = into j ∧
    (chart k).comp f = chart i ∧ (chart k).comp g = chart j)

include hInj hDir in
private theorem localCoordinates_agree (i j : I) (a : A i) (b : A j)
    (h : into i a = into j b) : chart i a = chart j b := by
  obtain ⟨k,f,g,hfi,hgi,hfc,hgc⟩ := hDir i j
  have hf : into k (f a) = into i a := congrArg (fun m : A i →+ B => m a) hfi
  have hg : into k (g b) = into j b := congrArg (fun m : A j →+ B => m b) hgi
  have eq := hInj k (hf.trans (h.trans hg.symm))
  exact (congrArg (fun m : A i →+ C => m a) hfc).symm.trans
    ((congrArg (chart k) eq).trans (congrArg (fun m : A j →+ C => m b) hgc))

include hInj hCover hDir in
/-- Gluing on actual classes, using injection on each common stage and
the verified transition identities. -/
theorem exists_unique_glued_invariant :
    ∃! m : B →+ C, ∀ i a, m (into i a) = chart i a := by
  let value (x : B) : C := chart (hCover x).choose (hCover x).choose_spec.choose
  have onStage (i : I) (a : A i) : value (into i a) = chart i a :=
    localCoordinates_agree into chart hInj hDir _ _ _ _ (hCover (into i a)).choose_spec.choose_spec
  let m : B →+ C :=
    { toFun := value
      map_zero' := by
        let i := (hCover (0 : B)).choose
        have h := onStage i 0
        rwa [map_zero,map_zero] at h
      map_add' := fun x y => by
        obtain ⟨i,a,rfl⟩ := hCover x
        obtain ⟨j,b,rfl⟩ := hCover y
        obtain ⟨k,f,g,hfi,hgi,hfc,hgc⟩ := hDir i j
        have ha : into k (f a) = into i a := congrArg (fun m : A i →+ B => m a) hfi
        have hb : into k (g b) = into j b := congrArg (fun m : A j →+ B => m b) hgi
        rw [← ha,← hb,← map_add,onStage,onStage,onStage,map_add] }
  refine ⟨m,onStage,fun m' hm' => ?_⟩
  apply AddMonoidHom.ext
  intro x
  obtain ⟨i,a,rfl⟩ := hCover x
  exact (hm' i a).trans (onStage i a).symm

#print axioms exists_unique_glued_invariant

end CasselsGlueRelativeInvariantScratch
