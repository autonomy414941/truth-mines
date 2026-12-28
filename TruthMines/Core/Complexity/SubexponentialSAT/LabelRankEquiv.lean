module

public import TruthMines.Core.Complexity.SubexponentialSAT.LabelRank

/-! The physical scan rank is a bijective coordinate on each occupied
fiber. This identifies each enumerated group assignment with an
assignment of the original variables, without independent copies. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset

abbrev BucketFiber {n D : ℕ} (active : Fin n→Bool) (labels : Fin n→Fin D) (a : Fin D) :=
  {i : Fin n // active i=true ∧ labels i=a}

theorem bucketFiber_card {n D : ℕ} (active : Fin n→Bool) (labels : Fin n→Fin D) (a : Fin D) :
    Fintype.card (BucketFiber active labels a)=bucketPrefix active labels n a := by
  classical
  rw [Fintype.card_subtype]
  simp [bucketPrefix]

def bucketRank {n D : ℕ} (active : Fin n→Bool) (labels : Fin n→Fin D) (a : Fin D) :
    BucketFiber active labels a→Fin (bucketPrefix active labels n a) :=
  fun i => ⟨bucketPrefix active labels i.val.val a,by
    have h := bucketRank_lt active labels i.val i.prop.1
    rwa [i.prop.2] at h⟩

theorem bucketRank_fiber_injective {n D : ℕ} (active : Fin n→Bool) (labels : Fin n→Fin D) (a : Fin D) :
    Function.Injective (bucketRank active labels a) := by
  intro i j h
  have he := congrArg Fin.val h
  change bucketPrefix active labels i.val.val a=bucketPrefix active labels j.val.val a at he
  have h' : (bucketPrefix active labels i.val.val (labels i.val),labels i.val)=
      (bucketPrefix active labels j.val.val (labels j.val),labels j.val) := by
    simpa only [i.prop.2,j.prop.2,Prod.mk.injEq,and_true] using he
  have hh := bucketRank_injective active labels (a₁:=⟨i.val,i.prop.1⟩) (a₂:=⟨j.val,j.prop.1⟩) h'
  exact Subtype.ext (congrArg (fun x : {i : Fin n // active i=true} => x.val) hh)

noncomputable def bucketRankEquiv {n D : ℕ} (active : Fin n→Bool) (labels : Fin n→Fin D) (a : Fin D) :
    BucketFiber active labels a≃Fin (bucketPrefix active labels n a) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨bucketRank_fiber_injective active labels a,by rw [bucketFiber_card,Fintype.card_fin]⟩)

end TruthMines.Core.Complexity.SubexponentialSAT
