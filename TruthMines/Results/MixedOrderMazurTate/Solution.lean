module

public import TruthMines.Results.MixedOrderMazurTate.Statement
import TruthMines.Results.MixedOrderMazurTate.Inversion
import TruthMines.Results.MixedOrderMazurTate.Projection
import Mathlib.Tactic.Ring

namespace TruthMines.Results.MixedOrderMazurTate

open Finset

variable {R : Type*} [CommRing R] (π : R) (χ : ∀ q : ℕ, (ZMod q)ˣ →* Rˣ)

private theorem prodClose (u : Finset ℕ) (i k : ℕ)
    (h : ∀ q ∈ u, π ^ k ∣ (cross χ q i : R) - 1) :
    π ^ k ∣ (↑(∏ q ∈ u, cross χ q i) : R) - 1 := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih =>
    rw [prod_insert hj, Units.val_mul, show ∀ a b : R, a * b - 1 = a * (b - 1) + (a - 1) by intros; ring]
    simp only [forall_mem_insert] at h
    exact dvd_add (dvd_mul_of_dvd_right (ih h.2) _) h.1

private theorem eulerBound (a : ℕ → R) (u : Finset ℕ) (i k n : ℕ)
    (hn : n ≤ 2 * k) (ha : π ^ n ∣ a i - 2)
    (h : ∀ q ∈ u, π ^ k ∣ (cross χ q i : R) - 1) :
    π ^ n ∣ euler χ a i u := by
  let x := ∏ q ∈ u, cross χ q i
  have hx : π ^ k ∣ (x : R) - 1 := prodClose π χ u i k h
  have eq : euler χ a i u = a i - 2 - ((x : R) - 1)^2 * ↑(x⁻¹) := by
    change a i - (x : R) - ↑(x⁻¹) = _
    linear_combination ((x : R) - 2) * x.mul_inv
  rw [eq]
  apply dvd_sub ha
  apply dvd_mul_of_dvd_left
  exact dvd_trans (pow_dvd_pow π hn) (by rw [Nat.mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hx 2)

private theorem eulerDiff (a : ℕ → R) (u : Finset ℕ) (i j k : ℕ)
    (hj : j ∉ u) (hw : π ^ (k + 1) ∣ (cross χ j i : R) - 1)
    (h : ∀ q ∈ insert j u, π ^ k ∣ (cross χ q i : R) - 1) :
    π ^ (2 * k + 1) ∣ euler χ a i u - euler χ a i (insert j u) := by
  let x := ∏ q ∈ u, cross χ q i
  let y := cross χ j i
  have hx : π ^ k ∣ (x : R) - 1 :=
    prodClose π χ u i k fun q hq ↦ h q (mem_insert_of_mem hq)
  have hyx := prodClose π χ (insert j u) i k h
  rw [prod_insert hj] at hyx
  have hxy : π ^ k ∣ (x : R) - ↑((y*x)⁻¹) := by
    convert dvd_add hx (dvd_mul_of_dvd_left hyx (↑((y*x)⁻¹) : R)) using 1
    change (x : R) - ↑((y*x)⁻¹) = ↑x - 1 + (↑(y*x) - 1) * ↑((y*x)⁻¹)
    linear_combination -(y*x).mul_inv
  have eq : euler χ a i u - euler χ a i (insert j u) =
      ((y : R) - 1) * ((x : R) - ↑((y*x)⁻¹)) := by
    unfold euler
    rw [prod_insert hj]
    change a i - (x : R) - ↑(x⁻¹) - (a i - ↑(y*x) - ↑((y*x)⁻¹)) = _
    simp only [mul_inv_rev, Units.val_mul]
    linear_combination (↑(x⁻¹) : R) * y.mul_inv
  rw [eq, show 2*k+1 = k+1+k by omega, pow_add]
  exact mul_dvd_mul hw hxy

public theorem leadingTerm : Claim.leadingTerm := by
  intro R _ π N φ s a χ L w k hp hn he hw ha hl hc
  let d := fun i ↦ min (w i) (2 * k i)
  have h := invertEuler π d (euler χ a) (moment φ L) w
    (moment φ (fun q u ↦ (χ q u : R))) s (fun i _ ↦ min_le_left _ _)
    (fun u hu ↦ mixedDifference φ χ a u (fun i hi ↦ hp i (hu hi))
      (fun i hi ↦ hn i (hu hi)) (fun i hi ↦ he i (hu hi)) π L w
      (fun i hi ↦ hl i (hu hi)))
  have hA : s.filter (fun i ↦ w i = d i) = s.filter (fun i ↦ w i < 2 * k i) := by
    apply filter_congr
    intro i hi
    have := hw i hi
    unfold d
    omega
  simp only [hA] at h
  apply h
  · intro i hi u hu
    exact eulerBound π χ a u i (k i) (d i) (min_le_right _ _)
      (dvd_trans (pow_dvd_pow π (Nat.le_succ _)) (ha i hi)) (fun q hq ↦ hc i hi q (hu hq))
  · intro i hi hdi u hu
    have := hw i hi
    apply eulerBound π χ a u i (k i) (d i + 1) _ (ha i hi) (fun q hq ↦ hc i hi q (hu hq))
    unfold d at *
    omega
  · intro i hi hdi j hj hle u hu hju
    have eq : d i = 2 * k i := by unfold d at *; omega
    rw [eq]
    apply eulerDiff π χ a u i j (k i) hju
    · unfold cross
      split
      · rw [hl j hj]
        apply dvd_mul_of_dvd_left
        exact pow_dvd_pow π (by omega)
      · simp
    · exact fun q hq ↦ hc i hi q (insert_subset hj hu hq)

end TruthMines.Results.MixedOrderMazurTate
