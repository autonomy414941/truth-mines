module

public import TruthMines.Results.SquarefulTriples.Pythagoras

/-!
# Multiplicities in the Pythagorean parametrization
-/

@[expose] public section

namespace SquarefulTriples

variable {b c : Bool} {v w : Dir}

def dilate (d : ℤ) (w : Dir) : Dir := (d*w.1,d*w.2)

lemma dilate_inj {d : ℤ} (hd : d ≠ 0) : Function.Injective (dilate d) := by
  intro u v h
  exact Prod.ext (mul_left_cancel₀ hd (congrArg Prod.fst h))
    (mul_left_cancel₀ hd (congrArg Prod.snd h))

lemma py_dilate (b : Bool) (w : Dir) (d : ℤ) :
    py b (dilate d w) = (py b w).scale (d^2) := by
  cases b <;> ext <;> simp only [py,dilate,Coord.scale,Bool.false_eq_true,↓reduceIte] <;> ring

lemma py_neg (b : Bool) (w : Dir) : py b (-w) = py b w := by
  cases b <;> ext <;> simp [py]

lemma parity_dilate (d : ℤ) (w : Dir) :
    mixedParity (dilate d w) ↔ d % 2 = 1 ∧ mixedParity w := by
  simp only [mixedParity,dilate,Int.mul_emod d]
  have h : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> norm_num

lemma mixedParity.neg (h : mixedParity w) : mixedParity (-w) := by
  simp only [mixedParity,Prod.fst_neg,Prod.snd_neg] at *
  omega

lemma mixedParity.ne_neg (h : mixedParity w) : w ≠ -w := by
  intro he
  rw [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg] at he
  unfold mixedParity at h
  omega

lemma parity_square (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [sq,Int.mul_emod]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> norm_num

lemma mixedParity.first (h : mixedParity w) (b : Bool) :
    (py b w).x % 2 = if b then 0 else 1 := by
  cases b
  · have := parity_square w.1
    have := parity_square w.2
    unfold mixedParity at h
    change (w.1^2 - w.2^2) % 2 = 1
    omega
  · change 2*w.1*w.2 % 2 = 0
    rw [mul_assoc,Int.mul_emod_right]

lemma py_unique (hv : mixedParity v) (hw : mixedParity w) (he : py b v = py c w) :
    b = c ∧ (v = w ∨ v = -w) := by
  have hb : b = c := by
    have hp := congrArg (fun u : Coord => u.x % 2) he
    rw [hv.first,hw.first] at hp
    cases b <;> cases c <;> first | rfl | norm_num at hp
  subst c
  have hc : v.1^2-w.1^2 = v.2^2-w.2^2 ∧ v.1*v.2 = w.1*w.2 ∧
      v.1^2+v.2^2 = w.1^2+w.2^2 := by
    cases b <;> simp only [py,Coord.mk.injEq,Bool.false_eq_true,↓reduceIte] at he <;>
      refine ⟨?_,?_,?_⟩ <;> linarith
  refine ⟨rfl,?_⟩
  have h₁ : v.1^2 = w.1^2 := by linarith
  have h₂ : v.2^2 = w.2^2 := by linarith
  rw [Prod.ext_iff,Prod.ext_iff,Prod.fst_neg,Prod.snd_neg]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h₁ with hx|hx <;>
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h₂ with hy|hy
  · exact Or.inl ⟨hx,hy⟩
  · have hu : w.1*w.2 = 0 := by rw [hx,hy] at hc; linarith
    rcases mul_eq_zero.mp hu with hu|hu <;> omega
  · have hu : w.1*w.2 = 0 := by rw [hx,hy] at hc; linarith
    rcases mul_eq_zero.mp hu with hu|hu <;> omega
  · exact Or.inr ⟨hx,hy⟩

end SquarefulTriples
