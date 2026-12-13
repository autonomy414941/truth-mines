import TruthMines.CubicMoment.Moment

/-! # Rearranging six entries before applying Cauchy–Schwarz -/

open Finset Filter Real
open scoped Classical
noncomputable section
namespace CubicMoment

def form (a b c : ℤ) (x : Triple) := a * (x 0:ℤ)^3 - b * (x 1:ℤ)^3 + c * (x 2:ℤ)^3

def E (B : ℕ) (a b c : ℤ) := energy (form a b c) (triples B)

abbrev Pair := Triple × Triple

def front (p : Pair) : Pair :=
  (![p.1 0,p.2 0,p.1 2],![p.1 1,p.2 1,p.2 2])

def back (p : Pair) : Pair :=
  (![p.1 0,p.1 1,p.2 1],![p.2 0,p.1 2,p.2 2])

def flipMid (p : Pair) : Pair :=
  (![p.1 0,p.2 1,p.1 2],![p.2 0,p.1 1,p.2 2])

variable {B : ℕ} {a b c : ℤ}

private lemma preserve (f : Pair → Pair) (r : ∀ p, f (f p) = p)
    (u : Triple → ℤ) {γ : Type} [DecidableEq γ] (v w : Triple → γ)
    (hm : ∀ p ∈ triples B ×ˢ triples B, f p ∈ triples B ×ˢ triples B)
    (he : ∀ p, u p.1 = u p.2 → v (f p).1 = w (f p).2) :
    energy u (triples B) ≤ (#(pairSet v (triples B) w (triples B)):ℝ) := by
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn f ?_ (Function.LeftInverse.injective (g := f) r).injOn
  intro p hp
  exact mem_filter.mpr ⟨hm p (mem_filter.mp hp).1, he p (mem_filter.mp hp).2⟩

private lemma in_box {x y z : ℕ} (hx : 0 < x ∧ x ≤ B) (hy : 0 < y ∧ y ≤ B)
    (hz : 0 < z ∧ z ≤ B) : ![x,y,z] ∈ triples B := by
  rw [mem_triples]
  intro i
  fin_cases i
  · exact hx
  · exact hy
  exact hz

lemma mix_front (B : ℕ) (a b c : ℤ) :
    E B a b c ≤ √(E B a a c) * √(E B b b c) := by
  apply le_trans _ (cross (form a a c) (triples B) (form b b c) (triples B))
  refine preserve front ?_ _ _ _ ?_ ?_
  · intro p
    ext i <;> fin_cases i <;> rfl
  · intro p hp
    rw [mem_product,mem_triples,mem_triples] at hp
    exact mem_product.mpr ⟨in_box (hp.1 0) (hp.2 0) (hp.1 2),
      in_box (hp.1 1) (hp.2 1) (hp.2 2)⟩
  · intro p h
    simp [front,form] at h ⊢
    linarith only [h]

lemma mix_back (B : ℕ) (a b c : ℤ) :
    E B a b c ≤ √(E B a b b) * √(E B a c c) := by
  apply le_trans _ (cross (form a b b) (triples B) (form a c c) (triples B))
  refine preserve back ?_ _ _ _ ?_ ?_
  · intro p
    ext i <;> fin_cases i <;> rfl
  · intro p hp
    rw [mem_product,mem_triples,mem_triples] at hp
    exact mem_product.mpr ⟨in_box (hp.1 0) (hp.1 1) (hp.2 1),
      in_box (hp.2 0) (hp.1 2) (hp.2 2)⟩
  · intro p h
    simp [back,form] at h ⊢
    linarith only [h]

lemma mono_form (B : ℕ) (ha : a ≠ 0) : E B a a a ≤ energy cubes (triples B) := by
  refine preserve flipMid ?_ _ cubes cubes ?_ ?_
  · intro p
    ext i <;> fin_cases i <;> rfl
  · intro p hp
    rw [mem_product,mem_triples,mem_triples] at hp
    exact mem_product.mpr ⟨in_box (hp.1 0) (hp.2 1) (hp.1 2),
      in_box (hp.2 0) (hp.1 1) (hp.2 2)⟩
  · intro p h
    apply Nat.cast_injective (R := ℤ)
    apply mul_left_cancel₀ ha
    unfold form at h
    rw [cubes,cubes,Fin.sum_univ_three,Fin.sum_univ_three]
    push_cast
    change a * ((p.1 0:ℤ)^3 + (p.2 1:ℤ)^3 + (p.1 2:ℤ)^3) =
      a * ((p.2 0:ℤ)^3 + (p.1 1:ℤ)^3 + (p.2 2:ℤ)^3)
    linear_combination h

end CubicMoment
