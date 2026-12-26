module

public import TruthMines.Results.IntegerAdder.Endpoints
public import TruthMines.Results.IntegerAdder.Weights

/-!
# A score with positive gain on each rectangle
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.IntegerAdder

open Finset Function Real
open scoped Classical

private theorem gain {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hs : 4*x*y ≤ c^2) :
    ∃ d : ℝ, k*((x+y)-c) ≤ r*(c-(x+y)) + 2*d*(x-y) - d^2*(x+y+c) := by
  unfold k
  rcases (add_nonneg (add_nonneg hx hy) hc).eq_or_lt with he|hp
  · refine ⟨0, ?_⟩
    rw [show x = 0 by linarith, show y = 0 by linarith, show c = 0 by linarith]
    simp
  let d := (x-y)/(x+y+c)
  have he : d * (x+y+c) = x-y := div_mul_cancel₀ _ hp.ne'
  refine ⟨d, ?_⟩
  have hh : (x+y)-c ≤ d * (x-y) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [mul_right_comm d,he]
    nlinarith
  linear_combination hh + d * he

variable {m : ℕ} {A B : Type} [Fintype A] [Fintype B]

private theorem weighted_mul {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    ∑ a, p a * (c * f a) = c * ∑ a, p a * f a := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem choose_bias (X : A → Letter m) (Y : B → Letter m)
    (p : A × B → ℝ) (hp : ∀ z, 0 ≤ p z) (hind : Independent p) :
    ∃ d : ℝ, ∑ z, p z * (k * (edge (addLetter (X z.1) (Y z.2)) -
        center (addLetter (X z.1) (Y z.2)))) ≤
      ∑ z, p z * localScore d (addLetter (X z.1) (Y z.2)) := by
  have ha (j : Output m) : 0 ≤ ∑ z, p z * point j (addLetter (X z.1) (Y z.2)) :=
    sum_nonneg fun z _ ↦ mul_nonneg (hp z) (point_nonneg ..)
  obtain ⟨d,hd⟩ := gain (ha _) (ha _) (ha _) (center_square X Y p hp hind)
  refine ⟨d, ?_⟩
  simp only [localScore,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,
    weighted_mul,edge,skew,center]
  simpa only [mul_add,mul_sub] using hd

end TruthMines.Results.IntegerAdder
