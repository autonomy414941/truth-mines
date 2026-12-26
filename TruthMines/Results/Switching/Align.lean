module

public import TruthMines.Results.Switching.Binary

/-! A change of coordinates inside each active block. All top labels
go to axis 0. For a prescribed lower label, we may arrange that
entries 1, 2 and 3 coincide. Two additional vectors then give one
more row and column at a selected top vertex. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.Switching

def move (a : Space) (x : Space) := x + (x ⬝ᵥ a) • a

theorem move_dot (a : Space) (ha : a ⬝ᵥ a = 0) (x y : Space) :
    move a x ⬝ᵥ move a y = x ⬝ᵥ y := by
  simp [move, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    ha, dotProduct_comm a y, mul_comm (y ⬝ᵥ a), add_assoc]

theorem move_to (x y : Space) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (h : x ⬝ᵥ y = 0) :
    (x+y) ⬝ᵥ (x+y) = 0 ∧ move (x+y) x = y := by
  simp [add_dotProduct, dotProduct_add, hx, hy, dotProduct_comm y x, h,
    move, ← add_assoc]

theorem move_fixed (a x : Space) (h : x ⬝ᵥ a = 0) : move a x = x := by simp [move, h]

theorem to_axis (c : Point) :
    ∃ T : Space → Space, (∀ x y, T x ⬝ᵥ T y = x ⬝ᵥ y) ∧ T c.val = axis 0 := by
  by_cases h : c.val 0 = 0
  · have h' := move_to c.val (axis 0) c.property (by simp) (by simp [h])
    exact ⟨_,move_dot _ h'.1,h'.2⟩
  have b : ∃ i, c.val i = 0 := by
    by_contra! h'
    have hc : c.val = fun _ => 1 := funext fun i => (bit (c.val i)).resolve_left (h' i)
    have hh := c.property
    rw [hc] at hh
    revert hh
    decide
  obtain ⟨i,hi⟩ := b
  have ne : i ≠ 0 := fun e => h (e ▸ hi)
  have f := move_to c.val (axis i) c.property (by simp) (by simp [hi])
  have g := move_to (axis i) (axis 0) (by simp) (by simp) (by simp [Ne.symm ne])
  exact ⟨fun x => move _ (move _ x),fun x y =>
    (move_dot _ g.1 _ _).trans (move_dot _ f.1 x y), by dsimp only; rw [f.2,g.2]⟩

private theorem arrange (z : Space) (hz : z ⬝ᵥ z = 1) :
    ∃ T : Space → Space, (∀ x y, T x ⬝ᵥ T y = x ⬝ᵥ y) ∧ T (axis 0) = axis 0 ∧
      (z 0 = 0 → T z 1 = T z 2 ∧ T z 1 = T z 3) := by
  by_cases h0 : z 0 = 0
  · by_cases h : ∃ i, i ≠ 0 ∧ z i = 0
    · obtain ⟨i,hi,he⟩ := h
      have f := move_to z (axis i) hz (by simp) (by simp [he])
      have a : move (z + axis i) (axis 0) = axis 0 := move_fixed _ _ (by simp [hi,h0])
      by_cases h5 : i = 5
      · exact ⟨_,move_dot _ f.1,a,fun _ => by rw [f.2,h5]; decide⟩
      have g := move_to (axis i) (axis 5) (by simp) (by simp) (by simp [Ne.symm h5])
      exact ⟨fun x => move _ (move _ x),fun x y =>
        (move_dot _ g.1 _ _).trans (move_dot _ f.1 x y),
        by dsimp only; rw [a]; exact move_fixed _ _ (by simp [hi]),fun _ => by dsimp only; rw [f.2,g.2]; decide⟩
    push Not at h
    have hc (i : Fin 6) (hi : i ≠ 0) : z i = 1 := (bit _).resolve_left (h i hi)
    exact ⟨id,fun _ _ => rfl,rfl,fun _ => by
      simp only [id_eq,hc 1 (by decide),hc 2 (by decide),hc 3 (by decide),and_self]⟩
  exact ⟨id,fun _ _ => rfl,rfl,fun h => False.elim (h0 h)⟩

def rowExtra := axis 1 + axis 2
def colExtra := axis 1 + axis 3

theorem align (c p : Point) :
    ∃ T : Space → Space, (∀ x y, T x ⬝ᵥ T y = x ⬝ᵥ y) ∧ T c.val = axis 0 ∧
      (c.val ⬝ᵥ p.val = 0 → rowExtra ⬝ᵥ T p.val = 0 ∧ T p.val ⬝ᵥ colExtra = 0) := by
  obtain ⟨U,hu,hc⟩ := to_axis c
  obtain ⟨V,hv,hd,hp⟩ := arrange (U p.val) ((hu _ _).trans p.property)
  refine ⟨fun x => V (U x), fun _ _ => (hv _ _).trans (hu _ _), by dsimp only; rw [hc,hd], ?_⟩
  intro h
  have he := (hu c.val p.val).trans h
  rw [hc,axis_left] at he
  obtain ⟨a,b⟩ := hp he
  simp [rowExtra,colExtra, add_dotProduct, dotProduct_add, ← a, ← b]

end TruthMines.Results.Switching
