import TruthMines.FanSubfieldObstruction.NrcSecantMixed
import TruthMines.FanSubfieldObstruction.PuncturedColumnBoundary

/-!
# The parent equation missing from the mixed secant pencil

The triple of affine labels 0,1,2 and the determinant pair 3,4 measure an
ordered second boundary of the punctured vector. On the quadratic mixed
solution this quartic factors as δ t (t − δ)³. It detects that solution at
every nonrational parameter in every extension of the nine-element field.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix GlynnBoundary TruthMines.ArcMatrixKernelRigidity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def triple : Finset (Fin 11) := {1,2,3}
private def site : Fin 7 → Fin 11 := ![4,5,6,7,8,9,10]
private def idx : Fin 7 → Fin 6 → Fin 252 :=
  ![![0,1,2,3,4,5],![0,6,7,8,9,10],![1,6,11,12,13,14],![2,7,11,15,16,17],
    ![3,8,12,15,18,19],![4,9,13,16,18,20],![5,10,14,17,19,20]]

private theorem outer : univ.image site = away 0 triple := by decide
private theorem inner : ∀ i : Fin 7, univ.image (fun j => site (i.succAbove j)) =
    away 0 (insert (site i) triple) := by decide
private theorem site_inj : Function.Injective site := by decide
private theorem row_eq : ∀ (i : Fin 7) (j : Fin 6),
    insert (site (i.succAbove j)) (insert (site i) triple) = (row (idx i j)).val := by decide +kernel

variable {K : Type*} [Field K]

private theorem link_sum (g : Finset (Fin 11) → K) :
    outsideBoundary 0 (outsideBoundary 0 g) triple =
      ∑ i, ∑ j, g (row (idx i j)).val := by
  simp only [outsideBoundary, ← outer, sum_image site_inj.injOn]
  apply sum_congr rfl
  intro i _
  have hi : Function.Injective (fun j : Fin 6 => site (i.succAbove j)) :=
    site_inj.comp i.succAbove_right_injective
  rw [← inner i, sum_image hi.injOn]
  simp only [row_eq]

private def value (φ : F9 →+* K) (t : K) (d : Fin 252) (p : Fin 10) :=
  φ (slope d p false) + t * φ (slope d p true)

/-- The second boundary for one triple and one pair in the height chart. -/
def residual (φ : F9 →+* K) (t : K) (x : Fin 252 → K) : K :=
  ∑ i : Fin 7, ∑ j : Fin 6, let d := idx i j
    x d * (value φ t d 3 * value φ t d 4)

theorem residual_zero_of_parent (φ : F9 →+* K) (t : K)
    {y : Finset (Fin 11) → K} (hy : InChowdhuryLeftKernel (lift φ t) 2 y) :
    residual φ t (fun d => puncturedWeight (lift φ t) 0 y (row d).val) = 0 := by
  let v := lift φ t
  have h := chowdhury_punctured_second_boundary hy 0 {4,5} (by decide) triple (by decide) (by decide)
  rw [link_sum] at h
  rw [← h]
  unfold residual
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let d := idx i j
  change puncturedWeight v 0 y (row d).val * (value φ t d 3 * value φ t d 4) =
    y (row d).val * ∏ u ∈ ({4,5} : Finset (Fin 11)), detRow v u (row d).val
  simp only [value, ← slope_eq, prod_pair (by decide : (4 : Fin 11) ≠ 5), puncturedWeight]
  change _ * (_ * _) = y _ * (detRow v (3 : Fin 10).succ _ * detRow v (4 : Fin 10).succ _)
  have hn : detRow v 0 (row d).val ≠ 0 := center_det_ne φ t d
  dsimp only [v] at *
  field_simp

private def a (d : Fin 252) := slope d 3 false * slope d 4 false
private def b (d : Fin 252) := slope d 3 false * slope d 4 true + slope d 3 true * slope d 4 false
private def c (d : Fin 252) := slope d 3 true * slope d 4 true

private def coef (k : Fin 5) (d : Fin 252) := (![c₀ d * a d,
    c₀ d * b d + c₁ d * a d, c₀ d * c d + c₁ d * b d + c₂ d * a d,
    c₁ d * c d + c₂ d * b d, c₂ d * c d] : Fin 5 → F9) k

private theorem coefficients : ∀ k : Fin 5, (∑ i, ∑ j, coef k (idx i j)) =
    (![0,1,0,0,delta] : Fin 5 → F9) k := by decide +kernel

theorem residual_mixedWeight (φ : F9 →+* K) (t : K) :
    residual φ t (mixedWeight φ t) = φ delta * t * (t - φ delta)^3 := by
  have expand (d : Fin 252) : mixedWeight φ t d * (value φ t d 3 * value φ t d 4) =
      ∑ k : Fin 5, t ^ k.val * φ (coef k d) := by
    simp [mixedWeight,value,Fin.sum_univ_succ,coef,a,b,c]
    ring
  have h3 : (3 : K) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg φ (show (3 : F9) = 0 by decide)
  have hd : φ delta * (φ delta)^3 = -1 := by
    simpa only [map_mul,map_pow,map_neg,map_one] using
      congrArg φ (show delta * delta^3 = -1 by decide)
  have cub : (t - φ delta)^3 = t^3 - (φ delta)^3 := by
    linear_combination (t * (φ delta)^2 - t^2 * φ delta) * h3
  calc
    _ = ∑ k : Fin 5, t ^ k.val * φ (∑ i, ∑ j, coef k (idx i j)) := by
      simp only [residual,expand,map_sum,mul_sum]
      calc
        _ = ∑ i : Fin 7, ∑ k : Fin 5, ∑ j : Fin 6, t ^ k.val * φ (coef k (idx i j)) :=
          sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    _ = t + t^4 * φ delta := by
      simp_rw [coefficients]
      simp [Fin.sum_univ_succ]
    _ = _ := by rw [cub]; linear_combination t * hd

theorem residual_mixedWeight_ne (φ : F9 →+* K) (t : K) (ht : ∀ z, t ≠ φ z) :
    residual φ t (mixedWeight φ t) ≠ 0 := by
  rw [residual_mixedWeight]
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero φ).mpr (by decide)) (by simpa using ht 0))
    (pow_ne_zero _ (sub_ne_zero.mpr (ht delta)))

theorem residual_smul (φ : F9 →+* K) (t z : K) (x : Fin 252 → K) :
    residual φ t (fun d => z * x d) = z * residual φ t x := by
  simp only [residual,mul_sum,mul_assoc]

end TruthMines.FanSubfieldObstruction.NrcSecant
