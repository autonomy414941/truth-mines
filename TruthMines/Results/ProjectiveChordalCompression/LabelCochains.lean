module

public import TruthMines.Results.ProjectiveChordalCompression.FaceParity
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic

/-! Antipodal cochains on the signed-vertex model of the cross-polytope.
Choosing one member of each pair of oriented supports avoids any enumeration
of alternating sign patterns. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression.Antipodal

abbrev Label (m : ℕ) := Fin m × Bool

def flip {m : ℕ} (a : Label m) : Label m := (a.1, !a.2)

@[simp] theorem flip_flip {m : ℕ} (a : Label m) : flip (flip a) = a := by
  rcases a with ⟨i,b⟩
  cases b <;> rfl

@[simp] theorem map_flip_flip {m : ℕ} (s : List (Label m)) : (s.map flip).map flip = s := by
  induction s with
  | nil => rfl
  | cons a t ih => simp [ih]

def compatible {m : ℕ} (s : List (Label m)) : Prop :=
  ∀ a ∈ s, flip a ∉ s

theorem compatible_of_subset {m : ℕ} {s t : List (Label m)} (ht : compatible t)
    (h : ∀ a ∈ s, a ∈ t) : compatible s := by
  intro a ha hh
  exact ht a (h _ ha) (h _ hh)

theorem faces_congr_on {α : Type*} (f g : Form α) (s : List α)
    (h : ∀ t : List α, (∀ a ∈ t, a ∈ s) → f t = g t) :
    faces f s = faces g s := by
  induction s generalizing f g with
  | nil => rfl
  | cons a s ih =>
    simp only [faces_cons]
    congr 1
    · exact h _ (fun _ ha => List.mem_cons_of_mem _ ha)
    · apply ih
      intro t ht
      apply h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ht _ hb)

noncomputable def code {m : ℕ} (s : List (Label m)) : ℕ :=
  (Fintype.equivFin (Finset (Label m)) s.toFinset).val

noncomputable def positive {m : ℕ} (s : List (Label m)) : Prop := code s < code (s.map flip)

theorem code_ne_flip {m : ℕ} {s : List (Label m)} (hs : compatible s) (hne : s ≠ []) :
    code s ≠ code (s.map flip) := by
  intro he
  have he' : s.toFinset = (s.map flip).toFinset :=
    (Fintype.equivFin (Finset (Label m))).injective (Fin.ext he)
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil hne
  apply hs a List.mem_cons_self
  apply List.mem_toFinset.mp
  rw [he']
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, List.mem_cons_self,rfl⟩)

theorem positive_flip_iff {m : ℕ} {s : List (Label m)} (hs : compatible s) (hn : s ≠ []) :
    positive (s.map flip) ↔ ¬ positive s := by
  simp only [positive, map_flip_flip, not_lt]
  have := code_ne_flip hs hn
  omega

noncomputable def flag : (r : ℕ) → {m : ℕ} → Form (Label m)
  | 0, _, s => if s = [] then 1 else 0
  | r+1, _, s => by
    classical
    exact if positive s then faces (flag r) s else 0

/-- The sum of the two opposite half-cochains is the coboundary of the
preceding one; its coboundary consequently vanishes on compatible simplices. -/
theorem flag_identity (n : ℕ) {m : ℕ} :
    ∀ s : List (Label m), compatible s →
      flag (n+1) s + flag (n+1) (s.map flip) = faces (flag n) s := by
  induction n with
  | zero =>
    intro s hs
    cases s with
    | nil => simp [flag, positive, code]
    | cons a t =>
      have inv : faces (flag 0) ((a :: t).map flip) = faces (flag 0) (a :: t) := by
        rw [faces_map]
        apply faces_congr_on
        intro l _
        cases l <;> simp [flag]
      have hp := positive_flip_iff hs (by simp)
      by_cases h : positive (a :: t)
      · simp [flag, h, hp, inv]
      · simp [flag, h, hp, inv]
  | succ n ih =>
    intro s hs
    by_cases hn : s = []
    · subst s
      simp [flag, positive, code]
    have inv : faces (flag (n+1)) (s.map flip) = faces (flag (n+1)) s := by
      have eq : faces (fun t : List (Label m) => flag (n+1) t + flag (n+1) (t.map flip)) s =
          faces (faces (flag n)) s := by
        apply faces_congr_on
        intro t ht
        exact ih t (compatible_of_subset hs ht)
      rw [faces_add, ← faces_map, faces_faces] at eq
      calc
        _ = (faces (flag (n+1)) s + faces (flag (n+1)) s) +
              faces (flag (n+1)) (s.map flip) := by rw [ZModModule.add_self, zero_add]
        _ = _ := by rw [add_assoc, eq, add_zero]
    have hp := positive_flip_iff hs hn
    by_cases h : positive s <;> simp [flag, h, hp, inv]

end TruthMines.Results.ProjectiveChordalCompression.Antipodal
