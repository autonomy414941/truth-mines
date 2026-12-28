module

public import TruthMines.Results.SquarefulTriples.Period

/-!
# Signed, primitive integral points up to height `X⁴`
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable (f : Form) {p : Coord} {X : ℝ}

def height (f : Form) (p : Coord) : ℝ := f.c * (p.z : ℝ)^2

def Valid (f : Form) (p : Coord) : Prop :=
  f.value p = 0 ∧ 0 < p.z ∧ p.content = 1 ∧ f.divisible p

lemma coord_bound {z : ℤ} (h : (z : ℝ)^2 ≤ X^4) :
    z ∈ Icc (-⌊X^2⌋) ⌊X^2⌋ := by
  have he : |(z : ℝ)| ≤ X^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [sq_abs,← pow_mul]
    exact h
  have h₁ : |z| ≤ ⌊X^2⌋ := Int.le_floor.mpr (by simpa using he)
  rw [mem_Icc]
  exact ⟨neg_le.mp (neg_le_abs _ |>.trans h₁),le_abs_self _ |>.trans h₁⟩

def interval (X : ℝ) : Finset ℤ := Icc (-⌊X^2⌋) ⌊X^2⌋

def points (X : ℝ) : Finset Coord := by
  classical
  exact (((interval X ×ˢ interval X ×ˢ interval X).image
    (fun w => Coord.mk w.1 w.2.1 w.2.2)).filter (fun p => f.Valid p ∧ f.height p ≤ X^4))

lemma mem_points : p ∈ f.points X ↔ f.Valid p ∧ f.height p ≤ X^4 := by
  classical
  rw [points,mem_filter,and_iff_right_of_imp]
  rintro ⟨⟨he,_⟩,hh⟩
  have ha : (1 : ℝ) ≤ f.a := by exact_mod_cast f.ha
  have hb : (1 : ℝ) ≤ f.b := by exact_mod_cast f.hb
  have hc : (1 : ℝ) ≤ f.c := by exact_mod_cast f.hc
  have hr : (f.a : ℝ)*p.x^2 + f.b*(p.y : ℝ)^2 = f.height p := by
    unfold value at he
    unfold height
    exact_mod_cast sub_eq_zero.mp he
  have hx : (p.x : ℝ)^2 ≤ X^4 := calc
    _ ≤ (f.a : ℝ)*(p.x : ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _) ha
    _ ≤ _ := le_trans (le_add_of_nonneg_right (by positivity)) (hr.le.trans hh)
  have hy : (p.y : ℝ)^2 ≤ X^4 := calc
    _ ≤ (f.b : ℝ)*(p.y : ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _) hb
    _ ≤ _ := le_trans (le_add_of_nonneg_left (by positivity)) (hr.le.trans hh)
  have hz : (p.z : ℝ)^2 ≤ X^4 :=
    le_trans (le_mul_of_one_le_left (sq_nonneg _) hc) hh
  exact mem_image.mpr ⟨(p.x,p.y,p.z),
    mem_product.mpr ⟨coord_bound hx,mem_product.mpr ⟨coord_bound hy,coord_bound hz⟩⟩,rfl⟩

end SquarefulTriples.Form
