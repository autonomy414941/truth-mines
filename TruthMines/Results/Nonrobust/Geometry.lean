module

public import TruthMines.Results.Nonrobust.Squares

/-!
# Uniform choices separate two labels, while local choices connect the whole cycle
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

variable {d : Bool} {x y : Label}

theorem near_self (d : Bool) (x : Label) : Near d x x := .inl (sub_self x)

theorem Near.symm (h : Near d x y) : Near d y x := by
  unfold Near Step at *
  rw [← neg_sub]
  rcases h with h | h | h <;> simp [h]

theorem near_both (h : ∀ b, Near b x y) : x = y := by
  have t : ∀ z, Step false z → Step true z → z = 0 := by decide
  exact sub_eq_zero.mp (t _ (h false) (h true))

def Wide (b : Bool) (z : Label) : Prop :=
  let v := stride b
  z = 0 ∨ z = v ∨ z = -v ∨ z = v+v ∨ z = -(v+v) ∨ z = v+v+v ∨ z = -(v+v+v)

instance (b : Bool) (z : Label) : Decidable (Wide b z) := by unfold Wide; dsimp; infer_instance

theorem three (d : Bool) (x y z u : Label) (a : Near d x y) (b : Near d y z)
    (c : Near d z u) : Wide d (x-u) := by
  rw [← sub_add_sub_cancel x z u, ← sub_add_sub_cancel x y z]
  rcases a with h | h | h <;> rcases b with i | i | i <;> rcases c with j | j | j <;>
    rw [h,i,j] <;> cases d <;> decide

theorem separate (h : x ≠ y) : ∃ d, ¬Wide d (x-y) := by
  have t : ∀ z, Wide false z → Wide true z → z = 0 := by decide
  by_contra! p
  exact h (sub_eq_zero.mp (t _ (p false) (p true)))

theorem common_face (i j : Actor) (d : Bool) (x y : Label)
    (hi : block i x = block i y) (hj : face j d x = face j d y) :
    face i d x = face i d y :=
  (face_eq i d x y).mpr ⟨hi,((face_eq j d x y).mp hj).2⟩

def LocalChoice (f : Label → Bool) :=
  ∀ r : Label, ∃ d : Bool, ∀ x y : Label,
    block (special r) x = 0 → block (special r) y = 0 →
    face (special r) d x = face (special r) d y → f x = f y

theorem square_edges {f : Label → Bool} (h : LocalChoice f) (r : Label) :
    f r = f (r+1) ∨ (f r = f (r+4) ∧ f (r+1) = f (r+5)) := by
  obtain ⟨d,hd⟩ := h r
  simp only [block,face,square_special] at hd
  cases d
  · exact .inl (hd r (r+1) (by rw [sub_self]; decide) (by rw [add_sub_cancel_left]; decide)
      (by rw [sub_self,add_sub_cancel_left]; decide))
  · exact .inr ⟨hd r (r+4) (by rw [sub_self]; decide) (by rw [add_sub_cancel_left]; decide)
      (by rw [sub_self,add_sub_cancel_left]; decide),
      hd (r+1) (r+5) (by rw [add_sub_cancel_left]; decide)
        (by rw [add_sub_cancel_left]; decide) (by rw [add_sub_cancel_left,add_sub_cancel_left]; decide)⟩

theorem connected {f : Label → Bool} (h : LocalChoice f) (x y : Label) : f x = f y := by
  have adj (r : Label) : f r = f (r+1) := by
    by_contra ne
    have step (n : ℕ) : f r = f (r + n • (4 : Label)) ∧
        f (r+1) = f (r + n • (4 : Label) + 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul,← add_assoc,add_assoc _ (4 : Label) 1,show (4:Label)+1 = 1+4 by decide,
          ← add_assoc]
        have e := (square_edges h (r + n • (4 : Label))).resolve_left
          fun he => ne (ih.1.trans (he.trans ih.2.symm))
        rw [add_assoc _ (1:Label) 4, show (1:Label)+4 = 5 by decide]
        exact ⟨ih.1.trans e.1,ih.2.trans e.2⟩
    exact ne (by simpa only [show 13 • (4 : Label) = 1 by decide] using (step 13).1)
  have path (n : ℕ) : f 0 = f (n • (1 : Label)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul]; exact ih.trans (adj _)
  have gen : ∀ z : Label, z.val • (1 : Label) = z := by decide
  exact (show f 0 = f x by simpa only [gen] using path x.val).symm.trans
    (by simpa only [gen] using path y.val)

end TruthMines.Results.Nonrobust
