module

public import TruthMines.CycleLibrary.Incidence

/-!
# Names, an additional reader and three copies of each line
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

abbrev Keys := Pt → Bool

structure Name where
  x : Pt
  key : Keys

instance : Finite Name := Finite.of_injective (fun a : Name => (a.x,a.key))
  (by rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h)

instance : Fintype Name := Fintype.ofFinite _

abbrev Reader := Option Name

def markName (x : Pt) : Name := ⟨x,fun _ => false⟩

abbrev n := Fintype.card Name

theorem plenty : 300 < n := by
  let e : Pt × Pt → Name := fun p => ⟨p.1,fun j => decide (j = p.2)⟩
  have he : Injective e := by
    intro x y eq
    refine Prod.ext (congrArg Name.x eq) ?_
    have a := congrFun (congrArg Name.key eq) x.2
    simpa [e] using a
  refine lt_of_lt_of_le ?_ (Fintype.card_le_of_injective e he)
  rw [Fintype.card_prod,Fintype.card_fin]; decide

theorem readers : Fintype.card Reader = n+1 := Fintype.card_option

def bit (u : Hue) : Keys := fun r => decide (r.val = u.val)
def copy (a : Pt) (u : Hue) : Reader := some ⟨a,bit u⟩

theorem copy_eq {a b : Pt} {u v : Hue} (e : copy a u = copy b v) : a = b ∧ u = v := by
  unfold copy at e
  have he := Option.some.inj e
  refine ⟨congrArg Name.x he,Fin.ext ?_⟩
  let z : Pt := ⟨u.val,by have := u.isLt; omega⟩
  have h : bit u z = bit v z := congrFun (congrArg Name.key he) z
  simpa [bit,z] using h

def patch : Reader → Patch
  | none => none
  | some a => if ∃ u, a.key = bit u then some a.x else none

@[simp] theorem patch_copy (a : Pt) (u : Hue) : patch (copy a u) = some a :=
  ite_eq_left ⟨u,rfl⟩

theorem copy_of_patch {p : Reader} {r : Pt} (h : patch p = some r) :
    ∃ j, p = copy r j := by
  cases p with
  | none => contradiction
  | some p =>
    simp only [patch] at h
    split at h
    next he =>
      obtain ⟨j,hj⟩ := he
      cases p
      simp only [Option.some.injEq] at h
      exact ⟨j,by simp_all [copy]⟩
    · contradiction

@[simp] theorem plain (x : Pt) : patch (some (markName x)) = none := by
  apply ite_eq_right
  rintro ⟨j,h⟩
  have hj := congrFun h (⟨j.val,by have := j.isLt; omega⟩ : Pt)
  simp [bit,markName] at hj

theorem full_line {f : Reader → Reader} (hi : Injective f)
    {a b : Pt} (h : ∀ j, patch (f (copy a j)) = some b) {i : Reader}
    (hi' : patch (f i) = some b) : patch i = some a := by
  choose v hv using fun j => copy_of_patch (h j)
  have he : Injective v := fun j k e =>
    (copy_eq (hi ((hv j).trans (by rw [e,←hv])))).2
  obtain ⟨u,hu⟩ := copy_of_patch hi'
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective he u
  rw [hi (hu.trans (hv j).symm),patch_copy]

end TruthMines.CycleLibrary
