module

public import TruthMines.Results.ShortLaw.Ordinary

/-!
# A common initial segment of the two branches can be shared
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {P n i j x k q z l t : ℕ} {I J : Span} {w : Tape} {A : Finset Span} {a : Sym}

namespace Wheels
variable (D : Wheels w n P A)

theorem twig {b : Sym} {s : List Sym} (he : D.v i = .tree x (b::s)) :
    ∃ I ∈ A, i ∈ I.pts ∧ s.length < P ∧
      ((x = I.lo ∧ ph I (D.q I) i + (s.length+1) = D.q I ∧
        b = west w P x s.length ∧ s = ray (west w P x) s.length) ∨
       (x = I.hi ∧ ph I (D.q I) i = I.len % D.q I + (s.length+1) ∧
        b = east w P x s.length ∧ s = ray (east w P x) s.length)) := by
  by_cases ha : i ∈ bulk A
  · obtain ⟨I,h,hi⟩ := mem_biUnion.mp ha
    refine ⟨I,h,hi,?_⟩
    rw [D.agree h hi] at he
    have H := D.fits h
    have hu : ph I (D.q I) i < D.q I := Nat.mod_lt _ H.qpos
    unfold tag paint root at he
    dsimp only at he
    split at he
    · simp at he
    split at he
    · simp at he
    split at he
    · obtain ⟨rfl,hh⟩ := Pin.tree.inj he
      have hh' := congrArg List.length hh
      rw [ray_len,List.length_cons] at hh'
      rw [hh',ray] at hh
      exact ⟨by omega,.inl ⟨rfl,by omega,(List.cons.inj hh).1.symm,(List.cons.inj hh).2.symm⟩⟩
    split at he
    · obtain ⟨rfl,hh⟩ := Pin.tree.inj he
      have hh' := congrArg List.length hh
      rw [ray_len,List.length_cons] at hh'
      rw [hh',ray] at hh
      exact ⟨by omega,.inr ⟨rfl,by omega,(List.cons.inj hh).1.symm,(List.cons.inj hh).2.symm⟩⟩
    contradiction
  rw [D.clean ha, root] at he
  simp at he

def turn (x : ℕ) (b : Sym) (s : List Sym) (a : Sym) : Pin :=
  if a = bar b then .tree x s else .tree x (a::b::s)

theorem west_step (hw : Reduced w n) (h : I ∈ A) (hi : i ∈ I.pts) (hs : Step w n i a j)
    (ht : t+1 < P) (he : ph I (D.q I) i + (t+1) = D.q I) :
    D.v j = turn I.lo (west w P I.lo t) (ray (west w P I.lo) t) a := by
  have H := D.fits h
  have hr := H.right
  obtain ⟨hx,hy⟩ := D.interior h hi (by omega) (by omega)
  have hc := D.left_letter h hx.le hy (by omega : t < P) (by omega)
  unfold turn
  rcases hs.describe with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · have hh := H.step hx.le
    have hl : ph I (D.q I) (i+1) < D.q I := Nat.mod_lt _ H.qpos
    rw [ite_eq_left (by rw [← hc,bar_bar])]
    exact D.to_left h (by simp; omega) (by omega) (by omega)
  have hh := H.step (by omega : I.lo ≤ j)
  have hl := H.long
  have hd := D.left_letter h (by omega : I.lo ≤ j) (by omega) ht (by omega)
  have hn : bar (w j) ≠ bar (west w P I.lo t) := by
    rw [← hc,bar_bar]
    exact (hw j (by have := (D.good h).1; omega)).symm
  rw [ite_eq_right hn,hd]
  exact D.to_left h (by simp; omega) (t := t+2) (by omega) (by omega)

theorem east_step (hw : Reduced w n) (h : I ∈ A) (hi : i ∈ I.pts) (hs : Step w n i a j)
    (ht : t+1 < P) (he : ph I (D.q I) i = I.len%D.q I + (t+1)) :
    D.v j = turn I.hi (east w P I.hi t) (ray (east w P I.hi) t) a := by
  have H := D.fits h
  have hr := H.right
  obtain ⟨hx,hy⟩ := D.interior h hi (by omega) (by omega)
  have hh := H.step (by omega : I.lo ≤ i-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh
  have hc := D.right_letter h (by omega : I.lo ≤ i-1) (by omega)
    (by omega : t < P) (by omega)
  unfold turn
  rcases hs.describe with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · have hn := hw (i-1) (by have := (D.good h).1; omega)
    rw [Nat.sub_add_cancel (by omega),hc] at hn
    have ha := H.step hx.le
    have hd := D.right_letter h hx.le hy ht he
    rw [ite_eq_right hn,hd]
    exact D.to_right h (by simp; omega) (t := t+2) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hc hh
  rw [ite_eq_left (by rw [hc])]
  exact D.to_right h (by simp; omega) (by omega) (by omega)

theorem turn_eq {b : Sym} {s : List Sym} (hw : Reduced w n) (hs : Step w n i a j)
    (he : D.v i = .tree x (b::s)) (ht : s.length+1 < P) : D.v j = turn x b s a := by
  obtain ⟨I,h,hi,_,⟨rfl,h1,h2,h3⟩|⟨rfl,h1,h2,h3⟩⟩ := D.twig he
  · exact (D.west_step hw h hi hs ht h1).trans (by rw [← h2,← h3])
  exact (D.east_step hw h hi hs ht h1).trans (by rw [← h2,← h3])
end Wheels

end TruthMines.Results.ShortLaw
