module

public import TruthMines.Results.JacobianF11.Corner
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.Order


/-!
# Descending to the first supporting line
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s r₀ s₀ A : ℤ} {N : ℕ} {P : LaurentPolyY K}

/-- A prescribed monomial is the lower end of a face. -/
structure Bottom (r s A : ℤ) (N : ℕ) (P : LaurentPolyY K) : Prop where
  tip : Tip A N P
  bound : Bound r s (r*A + s*N) P
  low : ∀ p ∈ P.coeff.support, weight r s p = r*A + s*N → N ≤ p.2

/-- The face reaches below height N. -/
def Below (r s d : ℤ) (N : ℕ) (P : LaurentPolyY K) : Prop :=
  ∃ p ∈ P.coeff.support, p.2 < N ∧ weight r s p = d

def tilt (A : ℤ) (N : ℕ) (p : ℤ × ℕ) : ℚ :=
  ((p.1 - A : ℤ) : ℚ) / (((N : ℤ) - p.2 : ℤ) : ℚ)

def slopes (P : LaurentPolyY K) (A : ℤ) (N : ℕ) : Finset ℚ :=
  (P.coeff.support.filter fun p => p.2 < N).image (tilt A N)

theorem has_slope {p : ℤ × ℕ} (hp : p ∈ P.coeff.support) (hy : p.2 < N) (A : ℤ) :
    (slopes P A N).Nonempty :=
  ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hy⟩)⟩

private theorem tilt_test {p : ℤ × ℕ} (hy : p.2 < N) (hr : 0 < r) (s A : ℤ) :
    (tilt A N p ≤ (s : ℚ) / r ↔ weight r s p ≤ r*A+s*N) ∧
    (tilt A N p = (s : ℚ) / r ↔ weight r s p = r*A+s*N) := by
  have hn : (0 : ℚ) < (((N : ℤ)-p.2 : ℤ) : ℚ) := by exact_mod_cast (by omega : 0 < (N : ℤ)-p.2)
  have hr' : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  unfold tilt weight
  rw [div_le_div_iff₀ hn hr',div_eq_div_iff hn.ne' hr'.ne']
  simp only [← Int.cast_mul, Int.cast_le, Int.cast_inj]
  constructor <;> constructor <;> intro h <;> linarith

theorem Bottom.before (h : Bottom r s A N P) (hr : 0 < r)
    {q : ℚ} (hq : q ∈ slopes P A N) : q < (s : ℚ)/r := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hp,hy⟩ := Finset.mem_filter.mp hp
  obtain ⟨hle,heq⟩ := tilt_test hy hr s A
  exact lt_of_le_of_ne (hle.mpr (h.bound p hp)) fun ht => hy.not_ge (h.low p hp (heq.mp ht))

theorem Bottom.supports (h : Bottom r₀ s₀ A N P) (hr₀ : 0 < r₀) (hr : 0 < r)
    (ht : r₀*s < s₀*r) (hmax : ∀ q ∈ slopes P A N, q ≤ (s : ℚ)/r) :
    Bound r s (r*A+s*N) P := by
  intro p hp
  rcases lt_or_ge p.2 N with hy|hy
  · exact (tilt_test hy hr s A).1.mp
      (hmax _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hy⟩)))
  have hle := h.bound p hp
  unfold weight at hle ⊢
  apply le_of_mul_le_mul_left _ hr₀
  linarith [mul_le_mul_of_nonneg_left hle hr.le,
    mul_le_mul_of_nonneg_right ht.le (show 0 ≤ (p.2 : ℤ) - N by omega)]

theorem reaches (hr : 0 < r) (h : (s : ℚ)/r ∈ slopes P A N) :
    Below r s (r*A+s*N) N P := by
  obtain ⟨p,hp,ht⟩ := Finset.mem_image.mp h
  obtain ⟨hp,hy⟩ := Finset.mem_filter.mp hp
  exact ⟨p,hp,hy,(tilt_test hy hr s A).2.mp ht⟩

end
end TruthMines.JacobianDegreeColumn
