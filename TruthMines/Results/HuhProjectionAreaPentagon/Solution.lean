/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HuhProjectionAreaPentagon.Statement
import TruthMines.Results.HuhProjectionAreaPentagon.BodyNormalization
import TruthMines.Results.HuhProjectionAreaPentagon.ExplicitCounterexample

/-! Both conjecture-level claims, with the five-coordinate cyclic argument. -/

open Set

namespace TruthMines.Results.HuhProjectionAreaPentagon

private theorem cycle_of_triangles (a b : Fin 5 → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ht : ∀ i : Fin 5, a i ≤ (13/10 : ℝ)*(b (i+1)+b (i+3))) :
    ∃ i : Fin 5, a i*b (i+2) ≤ (13/5 : ℝ)*(b i*b (i+4)) := by
  by_contra! h
  have H (i : Fin 5) := mul_le_mul_of_nonneg_right (ht i) (hb (i+2))
  have h0 : a 0*b 2 ≤ (13/10 : ℝ)*(b 1+b 3)*b 2 := H 0
  have h1 : a 1*b 3 ≤ (13/10 : ℝ)*(b 2+b 4)*b 3 := H 1
  have h2 : a 2*b 4 ≤ (13/10 : ℝ)*(b 3+b 0)*b 4 := H 2
  have h3 : a 3*b 0 ≤ (13/10 : ℝ)*(b 4+b 1)*b 0 := H 3
  have h4 : a 4*b 1 ≤ (13/10 : ℝ)*(b 0+b 2)*b 1 := H 4
  have k0 : (13/5 : ℝ)*(b 0*b 4) < a 0*b 2 := h 0
  have k1 : (13/5 : ℝ)*(b 1*b 0) < a 1*b 3 := h 1
  have k2 : (13/5 : ℝ)*(b 2*b 1) < a 2*b 4 := h 2
  have k3 : (13/5 : ℝ)*(b 3*b 2) < a 3*b 0 := h 3
  have k4 : (13/5 : ℝ)*(b 4*b 3) < a 4*b 1 := h 4
  nlinarith only [h0,h1,h2,h3,h4,k0,k1,k2,k3,k4]

private theorem normalized_pentagon {A : Set (Fin 5 → ℝ)} (hA : IsConvexBody5 A)
    (hw : ∀ i : Fin 5, (fun x => x i) '' A = Icc (0 : ℝ) 1) :
    ∃ i : Fin 5,
      projArea2 A i (i+1)*projArea2 A (i+2) (i+4) ≤
        (13/5 : ℝ)*(projArea2 A i (i+2)*projArea2 A (i+1) (i+4)) := by
  let a : Fin 5 → ℝ := fun i => projArea2 A i (i+1)
  let b : Fin 5 → ℝ := fun i => projArea2 A i (i+2)
  have hb (i) : 0 ≤ b i := ENNReal.toReal_nonneg
  have ht (i : Fin 5) : a i ≤ (13/10 : ℝ)*(b (i+1)+b (i+3)) := by
    have h := normalized_triangle_areas hA hw i (i+3) (i+1)
    have he1 : projArea2 A (i+3) i = b (i+3) := by
      dsimp only [b]
      rw [show i+3+2 = i by fin_cases i <;> decide]
    have he2 : projArea2 A (i+3) (i+1) = b (i+1) := by
      rw [projArea2_symm hA.2.1 (i+3) (i+1)]
      dsimp only [b]
      rw [show i+1+2 = i+3 by fin_cases i <;> decide]
    rw [he1,he2,add_comm (b (i+3)) (b (i+1))] at h
    exact h
  obtain ⟨i,hi⟩ := cycle_of_triangles a b hb ht
  refine ⟨i,?_⟩
  dsimp only [a,b] at hi
  rw [show i+2+2 = i+4 by fin_cases i <;> decide,
    show i+4+2 = i+1 by fin_cases i <;> decide,
    projArea2_symm hA.2.1 (i+4) (i+1)] at hi
  exact hi

public theorem pentagonal_projection_area_ratio_bound : Claim.pentagonal_projection_area_ratio_bound := by
  intro A hA hpos
  have hw := coordinateWidth_pos hA hpos
  obtain ⟨i,hi⟩ := normalized_pentagon (normalizedBody_convexBody hA hw)
    (normalizedBody_coordinate_image hA hw)
  refine ⟨i,?_⟩
  rw [normalizedBody_area hA hw i (i+1),normalizedBody_area hA hw (i+2) (i+4),
    normalizedBody_area hA hw i (i+2),normalizedBody_area hA hw (i+1) (i+4)]
  let D := coordinateWidth A i*coordinateWidth A (i+1)*
    coordinateWidth A (i+2)*coordinateWidth A (i+4)
  have hD : 0 ≤ D := mul_nonneg
    (mul_nonneg (mul_nonneg (hw i).le (hw (i+1)).le) (hw (i+2)).le) (hw (i+4)).le
  calc
    _ = D*(projArea2 (normalizedBody A) i (i+1)*projArea2 (normalizedBody A) (i+2) (i+4)) := by
      dsimp only [D]; ring
    _ ≤ D*((13/5 : ℝ)*(projArea2 (normalizedBody A) i (i+2)*
        projArea2 (normalizedBody A) (i+1) (i+4))) := mul_le_mul_of_nonneg_left hi hD
    _ = _ := by dsimp only [D]; ring

public theorem huh_conjecture_1_7_false : Claim.huh_conjecture_1_7_false :=
  disproof_of_pentagonal_bound pentagonal_projection_area_ratio_bound

end TruthMines.Results.HuhProjectionAreaPentagon
