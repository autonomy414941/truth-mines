module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! The augmented cochain differential of an ordered finite simplex over two elements.
The integral representation below needs a Borsuk–Ulam zero without assuming an
external topological theorem. This is the parity calculation for its flag proof. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression
namespace Antipodal

abbrev Bit := ZMod 2
abbrev Form (α : Type*) := List α → Bit

/-- Sum over single-vertex deletions, including the empty augmented face. -/
def faces {α : Type*} (f : Form α) : List α → Bit
  | [] => 0
  | a :: t => f t + faces (fun u => f (a :: u)) t

@[simp] theorem faces_nil {α : Type*} (f : Form α) : faces f [] = 0 := rfl
@[simp] theorem faces_cons {α : Type*} (f : Form α) (a : α) (s : List α) :
    faces f (a :: s) = f s + faces (fun u => f (a :: u)) s := rfl

theorem faces_add {α : Type*} (f g : Form α) (s : List α) :
    faces (fun t => f t + g t) s = faces f s + faces g s := by
  induction s generalizing f g with
  | nil => simp
  | cons a t ih =>
    simp only [faces_cons]
    rw [ih (fun v => f (a :: v)) (fun v => g (a :: v))]
    abel

theorem faces_zero {α : Type*} (s : List α) : faces (fun _ => (0 : Bit)) s = 0 := by
  induction s with
  | nil => rfl
  | cons a t h => simpa only [faces_cons, zero_add] using h

theorem faces_faces {α : Type*} (f : Form α) (s : List α) : faces (faces f) s = 0 := by
  induction s generalizing f with
  | nil => rfl
  | cons a t ih =>
    change faces f t + faces (fun u => f u + faces (fun v => f (a :: v)) u) t = 0
    rw [faces_add, ih (fun v => f (a :: v)), add_zero, ZModModule.add_self]

theorem faces_map {α β : Type*} (f : Form β) (g : α → β) (s : List α) :
    faces f (s.map g) = faces (fun u => f (u.map g)) s := by
  induction s generalizing f with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, faces_cons]
    rw [ih (fun u => f (g a :: u))]
    rfl

/-- The value depends on the geometric (rather than ordered) simplex. -/
def SymmetricForm {α : Type*} (f : Form α) : Prop :=
  ∀ {s t : List α}, s.Perm t → f s = f t

theorem symmetric_faces {α : Type*} {f : Form α} (hf : SymmetricForm f) :
    SymmetricForm (faces f) := by
  intro s t h
  induction h generalizing f with
  | nil => rfl
  | cons a h ih =>
    simp only [faces_cons]
    rw [hf h, ih (f := fun u => f (a :: u)) (fun e => hf (.cons a e))]
  | swap a b t =>
    simp only [faces_cons]
    have e : (fun u : List α => f (b :: a :: u)) = (fun u => f (a :: b :: u)) :=
      funext fun u => hf (.swap a b u)
    rw [e]
    abel
  | trans h k ih ik => exact (ih hf).trans (ik hf)

/-- A symmetric cochain vanishing on a repeated vertex has the same property
after taking the face differential. -/
theorem faces_repeat {α : Type*} (f : Form α)
    (h : ∀ (x : α) (t : List α), f (x :: x :: t) = 0) (a : α) (s : List α) :
    faces f (a :: a :: s) = 0 := by
  have e : (fun t : List α => f (a :: a :: t)) = fun _ => (0 : Bit) := funext (h a)
  simp only [faces_cons, e, faces_zero, add_zero, ZModModule.add_self]

end Antipodal
end TruthMines.Results.ProjectiveChordalCompression
