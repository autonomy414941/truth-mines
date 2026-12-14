import TruthMines.TutteFiveFlowConjecture.FiveEdgeCutRays

/-!
# Exact Integer Farkas Positivity Cone Certificate for Degree-`5` Boundary Gluing

Proves `exists_common_ray5_of_tripod_pos`: any two `11`-parameter boundary weight distributions
`(a₀, a)` and `(b₀, b)` that are nonnegative on all `51` projective rays and strictly positive
(`≥ 1`) on all `10` tripod pair-sums (`tripodVal5`) share at least one common projective ray.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

private lemma farkas5_0 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 34 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 12 + 6 * rayVal5 c₀ c 29 + 6 * rayVal5 c₀ c 34 = 3 * rayVal5 c₀ c 9 + 1 * tripodVal5 c₀ c 7 := by rw [rayVal5_eq_12, rayVal5_eq_29, rayVal5_eq_34, rayVal5_eq_9, tripodVal5_eq_7]; ring
  linarith [hnn 9, htr 7]
private lemma farkas5_1 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 12 + 6 * rayVal5 c₀ c 32 + 3 * rayVal5 c₀ c 45 = 3 * rayVal5 c₀ c 36 + 1 * tripodVal5 c₀ c 4 := by rw [rayVal5_eq_12, rayVal5_eq_32, rayVal5_eq_36, rayVal5_eq_45, tripodVal5_eq_4]; ring
  linarith [hnn 36, htr 4]
private lemma farkas5_2 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 34 ≤ 0) (hz2 : rayVal5 c₀ c 41 ≤ 0) : False := by
  have hid : 9 * rayVal5 c₀ c 26 + 12 * rayVal5 c₀ c 34 + 12 * rayVal5 c₀ c 41 = 6 * rayVal5 c₀ c 18 + 6 * rayVal5 c₀ c 21 + 3 * rayVal5 c₀ c 39 + 6 * rayVal5 c₀ c 46 + 1 * tripodVal5 c₀ c 6 := by rw [rayVal5_eq_18, rayVal5_eq_21, rayVal5_eq_26, rayVal5_eq_34, rayVal5_eq_39, rayVal5_eq_41, rayVal5_eq_46, tripodVal5_eq_6]; ring
  linarith [hnn 18, hnn 21, hnn 39, hnn 46, htr 6]
private lemma farkas5_3 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 29 ≤ 0) (hz1 : rayVal5 c₀ c 33 ≤ 0) (hz2 : rayVal5 c₀ c 39 ≤ 0) : False := by
  have hid : 9 * rayVal5 c₀ c 29 + 12 * rayVal5 c₀ c 33 + 12 * rayVal5 c₀ c 39 = 6 * rayVal5 c₀ c 17 + 6 * rayVal5 c₀ c 21 + 3 * rayVal5 c₀ c 41 + 6 * rayVal5 c₀ c 47 + 1 * tripodVal5 c₀ c 5 := by rw [rayVal5_eq_17, rayVal5_eq_21, rayVal5_eq_29, rayVal5_eq_33, rayVal5_eq_39, rayVal5_eq_41, rayVal5_eq_47, tripodVal5_eq_5]; ring
  linarith [hnn 17, hnn 21, hnn 41, hnn 47, htr 5]
private lemma farkas5_4 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 26 ≤ 0) (hz2 : rayVal5 c₀ c 29 ≤ 0) (hz3 : rayVal5 c₀ c 33 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 12 + 6 * rayVal5 c₀ c 26 + 3 * rayVal5 c₀ c 29 + 9 * rayVal5 c₀ c 33 = 3 * rayVal5 c₀ c 1 + 3 * rayVal5 c₀ c 17 + 3 * rayVal5 c₀ c 19 + 1 * tripodVal5 c₀ c 8 := by rw [rayVal5_eq_1, rayVal5_eq_12, rayVal5_eq_17, rayVal5_eq_19, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_33, tripodVal5_eq_8]; ring
  linarith [hnn 1, hnn 17, hnn 19, htr 8]
private lemma farkas5_5 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 26 ≤ 0) (hz2 : rayVal5 c₀ c 32 ≤ 0) (hz3 : rayVal5 c₀ c 33 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 12 + 3 * rayVal5 c₀ c 26 + 3 * rayVal5 c₀ c 32 + 6 * rayVal5 c₀ c 33 = 3 * rayVal5 c₀ c 20 + 1 * tripodVal5 c₀ c 8 := by rw [rayVal5_eq_12, rayVal5_eq_20, rayVal5_eq_26, rayVal5_eq_32, rayVal5_eq_33, tripodVal5_eq_8]; ring
  linarith [hnn 20, htr 8]
private lemma farkas5_6 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 26 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 34 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 12 + 3 * rayVal5 c₀ c 26 + 6 * rayVal5 c₀ c 33 + 3 * rayVal5 c₀ c 34 = 3 * rayVal5 c₀ c 14 + 1 * tripodVal5 c₀ c 8 := by rw [rayVal5_eq_12, rayVal5_eq_14, rayVal5_eq_26, rayVal5_eq_33, rayVal5_eq_34, tripodVal5_eq_8]; ring
  linarith [hnn 14, htr 8]
private lemma farkas5_7 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 26 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 36 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 12 + 6 * rayVal5 c₀ c 26 + 9 * rayVal5 c₀ c 33 + 3 * rayVal5 c₀ c 36 = 3 * rayVal5 c₀ c 1 + 3 * rayVal5 c₀ c 17 + 3 * rayVal5 c₀ c 24 + 1 * tripodVal5 c₀ c 8 := by rw [rayVal5_eq_1, rayVal5_eq_12, rayVal5_eq_17, rayVal5_eq_24, rayVal5_eq_26, rayVal5_eq_33, rayVal5_eq_36, tripodVal5_eq_8]; ring
  linarith [hnn 1, hnn 17, hnn 24, htr 8]
private lemma farkas5_8 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 26 ≤ 0) (hz2 : rayVal5 c₀ c 34 ≤ 0) (hz3 : rayVal5 c₀ c 44 ≤ 0) : False := by
  have hid : 18 * rayVal5 c₀ c 12 + 3 * rayVal5 c₀ c 26 + 27 * rayVal5 c₀ c 34 + 18 * rayVal5 c₀ c 44 = 12 * rayVal5 c₀ c 2 + 15 * rayVal5 c₀ c 13 + 12 * rayVal5 c₀ c 39 + 3 * rayVal5 c₀ c 48 + 1 * tripodVal5 c₀ c 1 + 1 * tripodVal5 c₀ c 7 := by rw [rayVal5_eq_12, rayVal5_eq_13, rayVal5_eq_2, rayVal5_eq_26, rayVal5_eq_34, rayVal5_eq_39, rayVal5_eq_44, rayVal5_eq_48, tripodVal5_eq_1, tripodVal5_eq_7]; ring
  linarith [hnn 2, hnn 13, hnn 39, hnn 48, htr 1, htr 7]
private lemma farkas5_9 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 32 ≤ 0) (hz3 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 12 + 3 * rayVal5 c₀ c 29 + 12 * rayVal5 c₀ c 32 + 6 * rayVal5 c₀ c 45 = 3 * rayVal5 c₀ c 41 + 1 * tripodVal5 c₀ c 4 + 1 * tripodVal5 c₀ c 7 := by rw [rayVal5_eq_12, rayVal5_eq_29, rayVal5_eq_32, rayVal5_eq_41, rayVal5_eq_45, tripodVal5_eq_4, tripodVal5_eq_7]; ring
  linarith [hnn 41, htr 4, htr 7]
private lemma farkas5_10 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 18 * rayVal5 c₀ c 12 + 27 * rayVal5 c₀ c 29 + 12 * rayVal5 c₀ c 33 + 18 * rayVal5 c₀ c 45 = 12 * rayVal5 c₀ c 2 + 24 * rayVal5 c₀ c 17 + 3 * rayVal5 c₀ c 41 + 12 * rayVal5 c₀ c 50 + 1 * tripodVal5 c₀ c 4 + 1 * tripodVal5 c₀ c 7 := by rw [rayVal5_eq_12, rayVal5_eq_17, rayVal5_eq_2, rayVal5_eq_29, rayVal5_eq_33, rayVal5_eq_41, rayVal5_eq_45, rayVal5_eq_50, tripodVal5_eq_4, tripodVal5_eq_7]; ring
  linarith [hnn 2, hnn 17, hnn 41, hnn 50, htr 4, htr 7]
private lemma farkas5_11 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 37 ≤ 0) (hz3 : rayVal5 c₀ c 41 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 12 + 6 * rayVal5 c₀ c 29 + 18 * rayVal5 c₀ c 37 + 6 * rayVal5 c₀ c 41 = 3 * rayVal5 c₀ c 6 + 3 * rayVal5 c₀ c 10 + 6 * rayVal5 c₀ c 11 + 1 * tripodVal5 c₀ c 1 + 1 * tripodVal5 c₀ c 3 := by rw [rayVal5_eq_10, rayVal5_eq_11, rayVal5_eq_12, rayVal5_eq_29, rayVal5_eq_37, rayVal5_eq_41, rayVal5_eq_6, tripodVal5_eq_1, tripodVal5_eq_3]; ring
  linarith [hnn 6, hnn 10, hnn 11, htr 1, htr 3]
private lemma farkas5_12 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 37 ≤ 0) (hz3 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 12 + 3 * rayVal5 c₀ c 29 + 6 * rayVal5 c₀ c 37 + 3 * rayVal5 c₀ c 49 = 3 * rayVal5 c₀ c 16 + 1 * tripodVal5 c₀ c 1 := by rw [rayVal5_eq_12, rayVal5_eq_16, rayVal5_eq_29, rayVal5_eq_37, rayVal5_eq_49, tripodVal5_eq_1]; ring
  linarith [hnn 16, htr 1]
private lemma farkas5_13 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 44 ≤ 0) (hz3 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 12 * rayVal5 c₀ c 12 + 6 * rayVal5 c₀ c 29 + 9 * rayVal5 c₀ c 44 + 12 * rayVal5 c₀ c 49 = 3 * rayVal5 c₀ c 21 + 6 * rayVal5 c₀ c 26 + 6 * rayVal5 c₀ c 40 + 12 * rayVal5 c₀ c 50 + 1 * tripodVal5 c₀ c 1 := by rw [rayVal5_eq_12, rayVal5_eq_21, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_40, rayVal5_eq_44, rayVal5_eq_49, rayVal5_eq_50, tripodVal5_eq_1]; ring
  linarith [hnn 21, hnn 26, hnn 40, hnn 50, htr 1]
private lemma farkas5_14 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 34 ≤ 0) (hz3 : rayVal5 c₀ c 44 ≤ 0) : False := by
  have hid : 12 * rayVal5 c₀ c 12 + 6 * rayVal5 c₀ c 32 + 6 * rayVal5 c₀ c 34 + 3 * rayVal5 c₀ c 44 = 9 * rayVal5 c₀ c 21 + 6 * rayVal5 c₀ c 22 + 1 * tripodVal5 c₀ c 1 := by rw [rayVal5_eq_12, rayVal5_eq_21, rayVal5_eq_22, rayVal5_eq_32, rayVal5_eq_34, rayVal5_eq_44, tripodVal5_eq_1]; ring
  linarith [hnn 21, hnn 22, htr 1]
private lemma farkas5_15 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 39 ≤ 0) (hz3 : rayVal5 c₀ c 41 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 12 + 9 * rayVal5 c₀ c 32 + 3 * rayVal5 c₀ c 39 + 3 * rayVal5 c₀ c 41 = 3 * rayVal5 c₀ c 10 + 3 * rayVal5 c₀ c 21 + 3 * rayVal5 c₀ c 40 + 1 * tripodVal5 c₀ c 4 := by rw [rayVal5_eq_10, rayVal5_eq_12, rayVal5_eq_21, rayVal5_eq_32, rayVal5_eq_39, rayVal5_eq_40, rayVal5_eq_41, tripodVal5_eq_4]; ring
  linarith [hnn 10, hnn 21, hnn 40, htr 4]
private lemma farkas5_16 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 33 ≤ 0) (hz2 : rayVal5 c₀ c 34 ≤ 0) (hz3 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 12 * rayVal5 c₀ c 12 + 6 * rayVal5 c₀ c 33 + 6 * rayVal5 c₀ c 34 + 6 * rayVal5 c₀ c 49 = 12 * rayVal5 c₀ c 24 + 3 * rayVal5 c₀ c 36 + 3 * rayVal5 c₀ c 45 + 1 * tripodVal5 c₀ c 4 := by rw [rayVal5_eq_12, rayVal5_eq_24, rayVal5_eq_33, rayVal5_eq_34, rayVal5_eq_36, rayVal5_eq_45, rayVal5_eq_49, tripodVal5_eq_4]; ring
  linarith [hnn 24, hnn 36, hnn 45, htr 4]
private lemma farkas5_17 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 44 ≤ 0) (hz2 : rayVal5 c₀ c 45 ≤ 0) (hz3 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 12 + 6 * rayVal5 c₀ c 44 + 3 * rayVal5 c₀ c 45 + 9 * rayVal5 c₀ c 49 = 3 * rayVal5 c₀ c 24 + 3 * rayVal5 c₀ c 48 + 3 * rayVal5 c₀ c 50 + 1 * tripodVal5 c₀ c 0 := by rw [rayVal5_eq_12, rayVal5_eq_24, rayVal5_eq_44, rayVal5_eq_45, rayVal5_eq_48, rayVal5_eq_49, rayVal5_eq_50, tripodVal5_eq_0]; ring
  linarith [hnn 24, hnn 48, hnn 50, htr 0]
private lemma farkas5_18 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 32 ≤ 0) (hz3 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 18 * rayVal5 c₀ c 26 + 9 * rayVal5 c₀ c 29 + 18 * rayVal5 c₀ c 32 + 18 * rayVal5 c₀ c 45 = 12 * rayVal5 c₀ c 18 + 12 * rayVal5 c₀ c 21 + 3 * rayVal5 c₀ c 41 + 6 * rayVal5 c₀ c 44 + 6 * rayVal5 c₀ c 46 + 1 * tripodVal5 c₀ c 6 + 1 * tripodVal5 c₀ c 9 := by rw [rayVal5_eq_18, rayVal5_eq_21, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_32, rayVal5_eq_41, rayVal5_eq_44, rayVal5_eq_45, rayVal5_eq_46, tripodVal5_eq_6, tripodVal5_eq_9]; ring
  linarith [hnn 18, hnn 21, hnn 41, hnn 44, hnn 46, htr 6, htr 9]
private lemma farkas5_19 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 32 ≤ 0) (hz3 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 26 + 3 * rayVal5 c₀ c 29 + 12 * rayVal5 c₀ c 32 + 12 * rayVal5 c₀ c 49 = 9 * rayVal5 c₀ c 7 + 3 * rayVal5 c₀ c 21 + 6 * rayVal5 c₀ c 40 + 3 * rayVal5 c₀ c 46 + 1 * tripodVal5 c₀ c 1 := by rw [rayVal5_eq_21, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_32, rayVal5_eq_40, rayVal5_eq_46, rayVal5_eq_49, rayVal5_eq_7, tripodVal5_eq_1]; ring
  linarith [hnn 7, hnn 21, hnn 40, hnn 46, htr 1]
private lemma farkas5_20 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 12 * rayVal5 c₀ c 26 + 12 * rayVal5 c₀ c 29 + 12 * rayVal5 c₀ c 33 + 6 * rayVal5 c₀ c 45 = 3 * rayVal5 c₀ c 1 + 3 * rayVal5 c₀ c 2 + 6 * rayVal5 c₀ c 4 + 12 * rayVal5 c₀ c 17 + 6 * rayVal5 c₀ c 44 + 1 * tripodVal5 c₀ c 9 := by rw [rayVal5_eq_1, rayVal5_eq_17, rayVal5_eq_2, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_33, rayVal5_eq_4, rayVal5_eq_44, rayVal5_eq_45, tripodVal5_eq_9]; ring
  linarith [hnn 1, hnn 2, hnn 4, hnn 17, hnn 44, htr 9]
private lemma farkas5_21 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 34 ≤ 0) (hz3 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 12 * rayVal5 c₀ c 26 + 12 * rayVal5 c₀ c 29 + 12 * rayVal5 c₀ c 34 + 6 * rayVal5 c₀ c 45 = 3 * rayVal5 c₀ c 1 + 3 * rayVal5 c₀ c 2 + 6 * rayVal5 c₀ c 4 + 12 * rayVal5 c₀ c 18 + 6 * rayVal5 c₀ c 44 + 1 * tripodVal5 c₀ c 9 := by rw [rayVal5_eq_1, rayVal5_eq_18, rayVal5_eq_2, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_34, rayVal5_eq_4, rayVal5_eq_44, rayVal5_eq_45, tripodVal5_eq_9]; ring
  linarith [hnn 1, hnn 2, hnn 4, hnn 18, hnn 44, htr 9]
private lemma farkas5_22 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 37 ≤ 0) (hz3 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 9 * rayVal5 c₀ c 26 + 9 * rayVal5 c₀ c 29 + 12 * rayVal5 c₀ c 37 + 6 * rayVal5 c₀ c 45 = 3 * rayVal5 c₀ c 18 + 3 * rayVal5 c₀ c 25 + 3 * rayVal5 c₀ c 36 + 3 * rayVal5 c₀ c 48 + 1 * tripodVal5 c₀ c 3 + 1 * tripodVal5 c₀ c 9 := by rw [rayVal5_eq_18, rayVal5_eq_25, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_36, rayVal5_eq_37, rayVal5_eq_45, rayVal5_eq_48, tripodVal5_eq_3, tripodVal5_eq_9]; ring
  linarith [hnn 18, hnn 25, hnn 36, hnn 48, htr 3, htr 9]
private lemma farkas5_23 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 38 ≤ 0) (hz3 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 9 * rayVal5 c₀ c 26 + 9 * rayVal5 c₀ c 29 + 12 * rayVal5 c₀ c 38 + 6 * rayVal5 c₀ c 45 = 3 * rayVal5 c₀ c 17 + 3 * rayVal5 c₀ c 25 + 3 * rayVal5 c₀ c 36 + 3 * rayVal5 c₀ c 50 + 1 * tripodVal5 c₀ c 2 + 1 * tripodVal5 c₀ c 9 := by rw [rayVal5_eq_17, rayVal5_eq_25, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_36, rayVal5_eq_38, rayVal5_eq_45, rayVal5_eq_50, tripodVal5_eq_2, tripodVal5_eq_9]; ring
  linarith [hnn 17, hnn 25, hnn 36, hnn 50, htr 2, htr 9]
private lemma farkas5_24 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 37 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 26 + 3 * rayVal5 c₀ c 32 + 6 * rayVal5 c₀ c 33 + 3 * rayVal5 c₀ c 37 = 3 * rayVal5 c₀ c 3 + 3 * rayVal5 c₀ c 16 + 1 * tripodVal5 c₀ c 8 := by rw [rayVal5_eq_16, rayVal5_eq_26, rayVal5_eq_3, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_37, tripodVal5_eq_8]; ring
  linarith [hnn 3, hnn 16, htr 8]
private lemma farkas5_25 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 37 ≤ 0) (hz3 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 9 * rayVal5 c₀ c 26 + 15 * rayVal5 c₀ c 32 + 9 * rayVal5 c₀ c 37 + 18 * rayVal5 c₀ c 45 = 3 * rayVal5 c₀ c 1 + 6 * rayVal5 c₀ c 18 + 6 * rayVal5 c₀ c 34 + 6 * rayVal5 c₀ c 46 + 6 * rayVal5 c₀ c 48 + 1 * tripodVal5 c₀ c 4 + 1 * tripodVal5 c₀ c 6 := by rw [rayVal5_eq_1, rayVal5_eq_18, rayVal5_eq_26, rayVal5_eq_32, rayVal5_eq_34, rayVal5_eq_37, rayVal5_eq_45, rayVal5_eq_46, rayVal5_eq_48, tripodVal5_eq_4, tripodVal5_eq_6]; ring
  linarith [hnn 1, hnn 18, hnn 34, hnn 46, hnn 48, htr 4, htr 6]
private lemma farkas5_26 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 38 ≤ 0) (hz3 : rayVal5 c₀ c 39 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 26 + 6 * rayVal5 c₀ c 32 + 18 * rayVal5 c₀ c 38 + 6 * rayVal5 c₀ c 39 = 3 * rayVal5 c₀ c 11 + 3 * rayVal5 c₀ c 19 + 3 * rayVal5 c₀ c 22 + 3 * rayVal5 c₀ c 30 + 1 * tripodVal5 c₀ c 1 + 1 * tripodVal5 c₀ c 2 := by rw [rayVal5_eq_11, rayVal5_eq_19, rayVal5_eq_22, rayVal5_eq_26, rayVal5_eq_30, rayVal5_eq_32, rayVal5_eq_38, rayVal5_eq_39, tripodVal5_eq_1, tripodVal5_eq_2]; ring
  linarith [hnn 11, hnn 19, hnn 22, hnn 30, htr 1, htr 2]
private lemma farkas5_27 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 38 ≤ 0) (hz3 : rayVal5 c₀ c 44 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 26 + 6 * rayVal5 c₀ c 32 + 12 * rayVal5 c₀ c 38 + 3 * rayVal5 c₀ c 44 = 3 * rayVal5 c₀ c 19 + 3 * rayVal5 c₀ c 29 + 3 * rayVal5 c₀ c 30 + 6 * rayVal5 c₀ c 35 + 1 * tripodVal5 c₀ c 1 := by rw [rayVal5_eq_19, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_30, rayVal5_eq_32, rayVal5_eq_35, rayVal5_eq_38, rayVal5_eq_44, tripodVal5_eq_1]; ring
  linarith [hnn 19, hnn 29, hnn 30, hnn 35, htr 1]
private lemma farkas5_28 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 29 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 37 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 29 + 15 * rayVal5 c₀ c 32 + 24 * rayVal5 c₀ c 33 + 15 * rayVal5 c₀ c 37 = 3 * rayVal5 c₀ c 0 + 9 * rayVal5 c₀ c 3 + 6 * rayVal5 c₀ c 15 + 9 * rayVal5 c₀ c 20 + 9 * rayVal5 c₀ c 23 + 2 * tripodVal5 c₀ c 8 := by rw [rayVal5_eq_0, rayVal5_eq_15, rayVal5_eq_20, rayVal5_eq_23, rayVal5_eq_29, rayVal5_eq_3, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_37, tripodVal5_eq_8]; ring
  linarith [hnn 0, hnn 3, hnn 15, hnn 20, hnn 23, htr 8]
private lemma farkas5_29 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 29 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 39 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 29 + 6 * rayVal5 c₀ c 32 + 6 * rayVal5 c₀ c 33 + 12 * rayVal5 c₀ c 39 = 6 * rayVal5 c₀ c 21 + 6 * rayVal5 c₀ c 40 + 3 * rayVal5 c₀ c 41 + 1 * tripodVal5 c₀ c 5 := by rw [rayVal5_eq_21, rayVal5_eq_29, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_39, rayVal5_eq_40, rayVal5_eq_41, tripodVal5_eq_5]; ring
  linarith [hnn 21, hnn 40, hnn 41, htr 5]
private lemma farkas5_30 {c₀ : ℤ} {c : Fin 10 → ℤ} (_hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 29 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 34 ≤ 0) (hz3 : rayVal5 c₀ c 36 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 29 + 3 * rayVal5 c₀ c 32 + 3 * rayVal5 c₀ c 34 + 3 * rayVal5 c₀ c 36 = 1 * tripodVal5 c₀ c 7 := by rw [rayVal5_eq_29, rayVal5_eq_32, rayVal5_eq_34, rayVal5_eq_36, tripodVal5_eq_7]; ring
  linarith [htr 7]
private lemma farkas5_31 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 32 ≤ 0) (hz1 : rayVal5 c₀ c 33 ≤ 0) (hz2 : rayVal5 c₀ c 34 ≤ 0) (hz3 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 12 * rayVal5 c₀ c 32 + 9 * rayVal5 c₀ c 33 + 3 * rayVal5 c₀ c 34 + 9 * rayVal5 c₀ c 49 = 3 * rayVal5 c₀ c 0 + 6 * rayVal5 c₀ c 4 + 6 * rayVal5 c₀ c 23 + 6 * rayVal5 c₀ c 43 + 1 * tripodVal5 c₀ c 4 := by rw [rayVal5_eq_0, rayVal5_eq_23, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_34, rayVal5_eq_4, rayVal5_eq_43, rayVal5_eq_49, tripodVal5_eq_4]; ring
  linarith [hnn 0, hnn 4, hnn 23, hnn 43, htr 4]
private lemma farkas5_32 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 32 ≤ 0) (hz1 : rayVal5 c₀ c 33 ≤ 0) (hz2 : rayVal5 c₀ c 37 ≤ 0) (hz3 : rayVal5 c₀ c 44 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 32 + 15 * rayVal5 c₀ c 33 + 24 * rayVal5 c₀ c 37 + 6 * rayVal5 c₀ c 44 = 3 * rayVal5 c₀ c 0 + 15 * rayVal5 c₀ c 3 + 9 * rayVal5 c₀ c 13 + 2 * tripodVal5 c₀ c 1 := by rw [rayVal5_eq_0, rayVal5_eq_13, rayVal5_eq_3, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_37, rayVal5_eq_44, tripodVal5_eq_1]; ring
  linarith [hnn 0, hnn 3, hnn 13, htr 1]
private lemma farkas5_33 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 33 ≤ 0) (hz1 : rayVal5 c₀ c 34 ≤ 0) (hz2 : rayVal5 c₀ c 39 ≤ 0) (hz3 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 33 + 6 * rayVal5 c₀ c 34 + 12 * rayVal5 c₀ c 39 + 6 * rayVal5 c₀ c 49 = 3 * rayVal5 c₀ c 36 + 12 * rayVal5 c₀ c 42 + 3 * rayVal5 c₀ c 45 + 1 * tripodVal5 c₀ c 4 := by rw [rayVal5_eq_33, rayVal5_eq_34, rayVal5_eq_36, rayVal5_eq_39, rayVal5_eq_42, rayVal5_eq_45, rayVal5_eq_49, tripodVal5_eq_4]; ring
  linarith [hnn 36, hnn 42, hnn 45, htr 4]
private lemma farkas5_34 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 33 ≤ 0) (hz1 : rayVal5 c₀ c 34 ≤ 0) (hz2 : rayVal5 c₀ c 41 ≤ 0) (hz3 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 33 + 6 * rayVal5 c₀ c 34 + 12 * rayVal5 c₀ c 41 + 6 * rayVal5 c₀ c 49 = 3 * rayVal5 c₀ c 36 + 12 * rayVal5 c₀ c 43 + 3 * rayVal5 c₀ c 45 + 1 * tripodVal5 c₀ c 4 := by rw [rayVal5_eq_33, rayVal5_eq_34, rayVal5_eq_36, rayVal5_eq_41, rayVal5_eq_43, rayVal5_eq_45, rayVal5_eq_49, tripodVal5_eq_4]; ring
  linarith [hnn 36, hnn 43, hnn 45, htr 4]
private lemma farkas5_35 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 36 ≤ 0) (hz1 : rayVal5 c₀ c 37 ≤ 0) (hz2 : rayVal5 c₀ c 38 ≤ 0) (hz3 : rayVal5 c₀ c 39 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 36 + 3 * rayVal5 c₀ c 37 + 6 * rayVal5 c₀ c 38 + 3 * rayVal5 c₀ c 39 = 3 * rayVal5 c₀ c 5 + 1 * tripodVal5 c₀ c 1 := by rw [rayVal5_eq_36, rayVal5_eq_37, rayVal5_eq_38, rayVal5_eq_39, rayVal5_eq_5, tripodVal5_eq_1]; ring
  linarith [hnn 5, htr 1]
private lemma farkas5_36 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 26 ≤ 0) (hz2 : rayVal5 c₀ c 29 ≤ 0) (hz3 : rayVal5 c₀ c 32 ≤ 0) (hz4 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 12 + 3 * rayVal5 c₀ c 26 + 3 * rayVal5 c₀ c 29 + 9 * rayVal5 c₀ c 32 + 9 * rayVal5 c₀ c 49 = 6 * rayVal5 c₀ c 7 + 3 * rayVal5 c₀ c 21 + 6 * rayVal5 c₀ c 40 + 1 * tripodVal5 c₀ c 1 := by rw [rayVal5_eq_12, rayVal5_eq_21, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_32, rayVal5_eq_40, rayVal5_eq_49, rayVal5_eq_7, tripodVal5_eq_1]; ring
  linarith [hnn 7, hnn 21, hnn 40, htr 1]
private lemma farkas5_37 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 32 ≤ 0) (hz3 : rayVal5 c₀ c 33 ≤ 0) (hz4 : rayVal5 c₀ c 44 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 12 + 3 * rayVal5 c₀ c 29 + 6 * rayVal5 c₀ c 32 + 9 * rayVal5 c₀ c 33 + 3 * rayVal5 c₀ c 44 = 6 * rayVal5 c₀ c 15 + 3 * rayVal5 c₀ c 20 + 3 * rayVal5 c₀ c 41 + 1 * tripodVal5 c₀ c 8 := by rw [rayVal5_eq_12, rayVal5_eq_15, rayVal5_eq_20, rayVal5_eq_29, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_41, rayVal5_eq_44, tripodVal5_eq_8]; ring
  linarith [hnn 15, hnn 20, hnn 41, htr 8]
private lemma farkas5_38 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 34 ≤ 0) (hz2 : rayVal5 c₀ c 37 ≤ 0) (hz3 : rayVal5 c₀ c 38 ≤ 0) (hz4 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 12 + 3 * rayVal5 c₀ c 34 + 3 * rayVal5 c₀ c 37 + 6 * rayVal5 c₀ c 38 + 3 * rayVal5 c₀ c 45 = 3 * rayVal5 c₀ c 5 + 3 * rayVal5 c₀ c 14 + 1 * tripodVal5 c₀ c 1 := by rw [rayVal5_eq_12, rayVal5_eq_14, rayVal5_eq_34, rayVal5_eq_37, rayVal5_eq_38, rayVal5_eq_45, rayVal5_eq_5, tripodVal5_eq_1]; ring
  linarith [hnn 5, hnn 14, htr 1]
private lemma farkas5_39 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 36 ≤ 0) (hz2 : rayVal5 c₀ c 37 ≤ 0) (hz3 : rayVal5 c₀ c 38 ≤ 0) (hz4 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 12 + 3 * rayVal5 c₀ c 36 + 3 * rayVal5 c₀ c 37 + 3 * rayVal5 c₀ c 38 + 3 * rayVal5 c₀ c 49 = 3 * rayVal5 c₀ c 24 + 1 * tripodVal5 c₀ c 1 := by rw [rayVal5_eq_12, rayVal5_eq_24, rayVal5_eq_36, rayVal5_eq_37, rayVal5_eq_38, rayVal5_eq_49, tripodVal5_eq_1]; ring
  linarith [hnn 24, htr 1]
private lemma farkas5_40 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 32 ≤ 0) (hz3 : rayVal5 c₀ c 34 ≤ 0) (hz4 : rayVal5 c₀ c 37 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 26 + 6 * rayVal5 c₀ c 29 + 3 * rayVal5 c₀ c 32 + 6 * rayVal5 c₀ c 34 + 3 * rayVal5 c₀ c 37 = 3 * rayVal5 c₀ c 2 + 6 * rayVal5 c₀ c 16 + 1 * tripodVal5 c₀ c 7 := by rw [rayVal5_eq_16, rayVal5_eq_2, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_32, rayVal5_eq_34, rayVal5_eq_37, tripodVal5_eq_7]; ring
  linarith [hnn 2, hnn 16, htr 7]
private lemma farkas5_41 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 29 ≤ 0) (hz2 : rayVal5 c₀ c 39 ≤ 0) (hz3 : rayVal5 c₀ c 45 ≤ 0) (hz4 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 3 * rayVal5 c₀ c 26 + 6 * rayVal5 c₀ c 29 + 3 * rayVal5 c₀ c 39 + 6 * rayVal5 c₀ c 45 + 6 * rayVal5 c₀ c 49 = 3 * rayVal5 c₀ c 17 + 6 * rayVal5 c₀ c 18 + 3 * rayVal5 c₀ c 50 + 1 * tripodVal5 c₀ c 0 := by rw [rayVal5_eq_17, rayVal5_eq_18, rayVal5_eq_26, rayVal5_eq_29, rayVal5_eq_39, rayVal5_eq_45, rayVal5_eq_49, rayVal5_eq_50, tripodVal5_eq_0]; ring
  linarith [hnn 17, hnn 18, hnn 50, htr 0]
private lemma farkas5_42 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 37 ≤ 0) (hz4 : rayVal5 c₀ c 44 ≤ 0) : False := by
  have hid : 30 * rayVal5 c₀ c 26 + 12 * rayVal5 c₀ c 32 + 30 * rayVal5 c₀ c 33 + 42 * rayVal5 c₀ c 37 + 24 * rayVal5 c₀ c 44 = 6 * rayVal5 c₀ c 0 + 1 * tripodVal5 c₀ c 1 + 7 * tripodVal5 c₀ c 3 + 3 * tripodVal5 c₀ c 8 := by rw [rayVal5_eq_0, rayVal5_eq_26, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_37, rayVal5_eq_44, tripodVal5_eq_1, tripodVal5_eq_3, tripodVal5_eq_8]; ring
  linarith [hnn 0, htr 1, htr 3, htr 8]
private lemma farkas5_43 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 33 ≤ 0) (hz2 : rayVal5 c₀ c 34 ≤ 0) (hz3 : rayVal5 c₀ c 37 ≤ 0) (hz4 : rayVal5 c₀ c 39 ≤ 0) : False := by
  have hid : 9 * rayVal5 c₀ c 26 + 24 * rayVal5 c₀ c 33 + 6 * rayVal5 c₀ c 34 + 6 * rayVal5 c₀ c 37 + 9 * rayVal5 c₀ c 39 = 6 * rayVal5 c₀ c 13 + 6 * rayVal5 c₀ c 14 + 6 * rayVal5 c₀ c 42 + 1 * tripodVal5 c₀ c 6 + 2 * tripodVal5 c₀ c 8 := by rw [rayVal5_eq_13, rayVal5_eq_14, rayVal5_eq_26, rayVal5_eq_33, rayVal5_eq_34, rayVal5_eq_37, rayVal5_eq_39, rayVal5_eq_42, tripodVal5_eq_6, tripodVal5_eq_8]; ring
  linarith [hnn 13, hnn 14, hnn 42, htr 6, htr 8]
private lemma farkas5_44 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 34 ≤ 0) (hz2 : rayVal5 c₀ c 37 ≤ 0) (hz3 : rayVal5 c₀ c 38 ≤ 0) (hz4 : rayVal5 c₀ c 39 ≤ 0) : False := by
  have hid : 15 * rayVal5 c₀ c 26 + 21 * rayVal5 c₀ c 34 + 6 * rayVal5 c₀ c 37 + 60 * rayVal5 c₀ c 38 + 21 * rayVal5 c₀ c 39 = 3 * rayVal5 c₀ c 0 + 21 * rayVal5 c₀ c 5 + 6 * rayVal5 c₀ c 22 + 9 * rayVal5 c₀ c 27 + 5 * tripodVal5 c₀ c 1 + 2 * tripodVal5 c₀ c 2 := by rw [rayVal5_eq_0, rayVal5_eq_22, rayVal5_eq_26, rayVal5_eq_27, rayVal5_eq_34, rayVal5_eq_37, rayVal5_eq_38, rayVal5_eq_39, rayVal5_eq_5, tripodVal5_eq_1, tripodVal5_eq_2]; ring
  linarith [hnn 0, hnn 5, hnn 22, hnn 27, htr 1, htr 2]
private lemma farkas5_45 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 29 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 34 ≤ 0) (hz4 : rayVal5 c₀ c 38 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 29 + 6 * rayVal5 c₀ c 32 + 6 * rayVal5 c₀ c 33 + 15 * rayVal5 c₀ c 34 + 6 * rayVal5 c₀ c 38 = 3 * rayVal5 c₀ c 0 + 3 * rayVal5 c₀ c 5 + 6 * rayVal5 c₀ c 14 + 3 * rayVal5 c₀ c 15 + 2 * tripodVal5 c₀ c 7 := by rw [rayVal5_eq_0, rayVal5_eq_14, rayVal5_eq_15, rayVal5_eq_29, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_34, rayVal5_eq_38, rayVal5_eq_5, tripodVal5_eq_7]; ring
  linarith [hnn 0, hnn 5, hnn 14, hnn 15, htr 7]
private lemma farkas5_46 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 29 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 34 ≤ 0) (hz4 : rayVal5 c₀ c 44 ≤ 0) : False := by
  have hid : 9 * rayVal5 c₀ c 29 + 9 * rayVal5 c₀ c 32 + 27 * rayVal5 c₀ c 33 + 18 * rayVal5 c₀ c 34 + 9 * rayVal5 c₀ c 44 = 21 * rayVal5 c₀ c 4 + 12 * rayVal5 c₀ c 15 + 3 * rayVal5 c₀ c 35 + 1 * tripodVal5 c₀ c 5 + 2 * tripodVal5 c₀ c 6 := by rw [rayVal5_eq_15, rayVal5_eq_29, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_34, rayVal5_eq_35, rayVal5_eq_4, rayVal5_eq_44, tripodVal5_eq_5, tripodVal5_eq_6]; ring
  linarith [hnn 4, hnn 15, hnn 35, htr 5, htr 6]
private lemma farkas5_47 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 29 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 38 ≤ 0) (hz4 : rayVal5 c₀ c 44 ≤ 0) : False := by
  have hid : 18 * rayVal5 c₀ c 29 + 78 * rayVal5 c₀ c 32 + 72 * rayVal5 c₀ c 33 + 54 * rayVal5 c₀ c 38 + 36 * rayVal5 c₀ c 44 = 72 * rayVal5 c₀ c 15 + 54 * rayVal5 c₀ c 20 + 24 * rayVal5 c₀ c 47 + 3 * tripodVal5 c₀ c 1 + 1 * tripodVal5 c₀ c 3 + 5 * tripodVal5 c₀ c 8 := by rw [rayVal5_eq_15, rayVal5_eq_20, rayVal5_eq_29, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_38, rayVal5_eq_44, rayVal5_eq_47, tripodVal5_eq_1, tripodVal5_eq_3, tripodVal5_eq_8]; ring
  linarith [hnn 15, hnn 20, hnn 47, htr 1, htr 3, htr 8]
private lemma farkas5_48 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 29 ≤ 0) (hz1 : rayVal5 c₀ c 33 ≤ 0) (hz2 : rayVal5 c₀ c 34 ≤ 0) (hz3 : rayVal5 c₀ c 38 ≤ 0) (hz4 : rayVal5 c₀ c 41 ≤ 0) : False := by
  have hid : 9 * rayVal5 c₀ c 29 + 6 * rayVal5 c₀ c 33 + 24 * rayVal5 c₀ c 34 + 6 * rayVal5 c₀ c 38 + 9 * rayVal5 c₀ c 41 = 6 * rayVal5 c₀ c 14 + 6 * rayVal5 c₀ c 15 + 6 * rayVal5 c₀ c 43 + 1 * tripodVal5 c₀ c 5 + 2 * tripodVal5 c₀ c 7 := by rw [rayVal5_eq_14, rayVal5_eq_15, rayVal5_eq_29, rayVal5_eq_33, rayVal5_eq_34, rayVal5_eq_38, rayVal5_eq_41, rayVal5_eq_43, tripodVal5_eq_5, tripodVal5_eq_7]; ring
  linarith [hnn 14, hnn 15, hnn 43, htr 5, htr 7]
private lemma farkas5_49 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 29 ≤ 0) (hz1 : rayVal5 c₀ c 33 ≤ 0) (hz2 : rayVal5 c₀ c 37 ≤ 0) (hz3 : rayVal5 c₀ c 38 ≤ 0) (hz4 : rayVal5 c₀ c 41 ≤ 0) : False := by
  have hid : 15 * rayVal5 c₀ c 29 + 21 * rayVal5 c₀ c 33 + 60 * rayVal5 c₀ c 37 + 6 * rayVal5 c₀ c 38 + 21 * rayVal5 c₀ c 41 = 3 * rayVal5 c₀ c 0 + 21 * rayVal5 c₀ c 3 + 6 * rayVal5 c₀ c 20 + 9 * rayVal5 c₀ c 28 + 5 * tripodVal5 c₀ c 1 + 2 * tripodVal5 c₀ c 3 := by rw [rayVal5_eq_0, rayVal5_eq_20, rayVal5_eq_28, rayVal5_eq_29, rayVal5_eq_3, rayVal5_eq_33, rayVal5_eq_37, rayVal5_eq_38, rayVal5_eq_41, tripodVal5_eq_1, tripodVal5_eq_3]; ring
  linarith [hnn 0, hnn 3, hnn 20, hnn 28, htr 1, htr 3]
private lemma farkas5_50 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 37 ≤ 0) (hz4 : rayVal5 c₀ c 38 ≤ 0) (hz5 : rayVal5 c₀ c 39 ≤ 0) : False := by
  have hid : 15 * rayVal5 c₀ c 12 + 21 * rayVal5 c₀ c 32 + 12 * rayVal5 c₀ c 33 + 15 * rayVal5 c₀ c 37 + 18 * rayVal5 c₀ c 38 + 21 * rayVal5 c₀ c 39 = 3 * rayVal5 c₀ c 0 + 9 * rayVal5 c₀ c 5 + 6 * rayVal5 c₀ c 13 + 3 * tripodVal5 c₀ c 1 + 4 * tripodVal5 c₀ c 4 := by rw [rayVal5_eq_0, rayVal5_eq_12, rayVal5_eq_13, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_37, rayVal5_eq_38, rayVal5_eq_39, rayVal5_eq_5, tripodVal5_eq_1, tripodVal5_eq_4]; ring
  linarith [hnn 0, hnn 5, hnn 13, htr 1, htr 4]
private lemma farkas5_51 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 26 ≤ 0) (hz1 : rayVal5 c₀ c 34 ≤ 0) (hz2 : rayVal5 c₀ c 37 ≤ 0) (hz3 : rayVal5 c₀ c 39 ≤ 0) (hz4 : rayVal5 c₀ c 44 ≤ 0) (hz5 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 26 + 3 * rayVal5 c₀ c 34 + 12 * rayVal5 c₀ c 37 + 3 * rayVal5 c₀ c 39 + 6 * rayVal5 c₀ c 44 + 6 * rayVal5 c₀ c 45 = 3 * rayVal5 c₀ c 13 + 9 * rayVal5 c₀ c 48 + 1 * tripodVal5 c₀ c 3 + 1 * tripodVal5 c₀ c 5 := by rw [rayVal5_eq_13, rayVal5_eq_26, rayVal5_eq_34, rayVal5_eq_37, rayVal5_eq_39, rayVal5_eq_44, rayVal5_eq_45, rayVal5_eq_48, tripodVal5_eq_3, tripodVal5_eq_5]; ring
  linarith [hnn 13, hnn 48, htr 3, htr 5]
private lemma farkas5_52 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 29 ≤ 0) (hz1 : rayVal5 c₀ c 33 ≤ 0) (hz2 : rayVal5 c₀ c 38 ≤ 0) (hz3 : rayVal5 c₀ c 41 ≤ 0) (hz4 : rayVal5 c₀ c 44 ≤ 0) (hz5 : rayVal5 c₀ c 45 ≤ 0) : False := by
  have hid : 6 * rayVal5 c₀ c 29 + 3 * rayVal5 c₀ c 33 + 12 * rayVal5 c₀ c 38 + 3 * rayVal5 c₀ c 41 + 6 * rayVal5 c₀ c 44 + 6 * rayVal5 c₀ c 45 = 3 * rayVal5 c₀ c 15 + 9 * rayVal5 c₀ c 50 + 1 * tripodVal5 c₀ c 2 + 1 * tripodVal5 c₀ c 6 := by rw [rayVal5_eq_15, rayVal5_eq_29, rayVal5_eq_33, rayVal5_eq_38, rayVal5_eq_41, rayVal5_eq_44, rayVal5_eq_45, rayVal5_eq_50, tripodVal5_eq_2, tripodVal5_eq_6]; ring
  linarith [hnn 15, hnn 50, htr 2, htr 6]
private lemma farkas5_53 {c₀ : ℤ} {c : Fin 10 → ℤ} (hnn : ∀ r : Fin 51, 0 ≤ rayVal5 c₀ c r) (htr : ∀ p : Fin 10, 1 ≤ tripodVal5 c₀ c p) (hz0 : rayVal5 c₀ c 12 ≤ 0) (hz1 : rayVal5 c₀ c 32 ≤ 0) (hz2 : rayVal5 c₀ c 33 ≤ 0) (hz3 : rayVal5 c₀ c 34 ≤ 0) (hz4 : rayVal5 c₀ c 37 ≤ 0) (hz5 : rayVal5 c₀ c 38 ≤ 0) (hz6 : rayVal5 c₀ c 49 ≤ 0) : False := by
  have hid : 12 * rayVal5 c₀ c 12 + 12 * rayVal5 c₀ c 32 + 3 * rayVal5 c₀ c 33 + 3 * rayVal5 c₀ c 34 + 12 * rayVal5 c₀ c 37 + 12 * rayVal5 c₀ c 38 + 15 * rayVal5 c₀ c 49 = 9 * rayVal5 c₀ c 0 + 4 * tripodVal5 c₀ c 1 + 1 * tripodVal5 c₀ c 4 := by rw [rayVal5_eq_0, rayVal5_eq_12, rayVal5_eq_32, rayVal5_eq_33, rayVal5_eq_34, rayVal5_eq_37, rayVal5_eq_38, rayVal5_eq_49, tripodVal5_eq_1, tripodVal5_eq_4]; ring
  linarith [hnn 0, htr 1, htr 4]

/-- Any two `11`-parameter weight vectors `(a₀, a)` and `(b₀, b)` that are nonnegative on all `51`
projective rays and positive (`≥ 1`) on all `10` tripod pair-sums share at least one common ray. -/
theorem exists_common_ray5_of_tripod_pos
    {a₀ b₀ : ℤ} {a b : Fin 10 → ℤ}
    (ha_nn : ∀ r : Fin 51, 0 ≤ rayVal5 a₀ a r)
    (ha_tr : ∀ p : Fin 10, 1 ≤ tripodVal5 a₀ a p)
    (hb_nn : ∀ r : Fin 51, 0 ≤ rayVal5 b₀ b r)
    (hb_tr : ∀ p : Fin 10, 1 ≤ tripodVal5 b₀ b p) :
    ∃ r : Fin 51, 1 ≤ rayVal5 a₀ a r ∧ 1 ≤ rayVal5 b₀ b r := by
  by_contra hno
  have hdisj : ∀ r : Fin 51, rayVal5 a₀ a r ≤ 0 ∨ rayVal5 b₀ b r ≤ 0 := by
    intro r
    by_cases ha : 1 ≤ rayVal5 a₀ a r
    · by_cases hb : 1 ≤ rayVal5 b₀ b r
      · exact False.elim (hno ⟨r, ha, hb⟩)
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  rcases hdisj 12 with ha_12 | hb_12
  ·
    rcases hdisj 26 with ha_26 | hb_26
    ·
      rcases hdisj 29 with ha_29 | hb_29
      ·
        rcases hdisj 33 with ha_33 | hb_33
        ·
          exact farkas5_4 ha_nn ha_tr ha_12 ha_26 ha_29 ha_33
        ·
          rcases hdisj 34 with ha_34 | hb_34
          ·
            exact farkas5_0 ha_nn ha_tr ha_12 ha_29 ha_34
          ·
            rcases hdisj 32 with ha_32 | hb_32
            ·
              rcases hdisj 45 with ha_45 | hb_45
              ·
                exact farkas5_9 ha_nn ha_tr ha_12 ha_29 ha_32 ha_45
              ·
                rcases hdisj 49 with ha_49 | hb_49
                ·
                  exact farkas5_36 ha_nn ha_tr ha_12 ha_26 ha_29 ha_32 ha_49
                ·
                  rcases hdisj 39 with ha_39 | hb_39
                  ·
                    rcases hdisj 41 with ha_41 | hb_41
                    ·
                      exact farkas5_15 ha_nn ha_tr ha_12 ha_32 ha_39 ha_41
                    ·
                      exact farkas5_34 hb_nn hb_tr hb_33 hb_34 hb_41 hb_49
                  ·
                    exact farkas5_33 hb_nn hb_tr hb_33 hb_34 hb_39 hb_49
            ·
              rcases hdisj 49 with ha_49 | hb_49
              ·
                rcases hdisj 37 with ha_37 | hb_37
                ·
                  exact farkas5_12 ha_nn ha_tr ha_12 ha_29 ha_37 ha_49
                ·
                  rcases hdisj 44 with ha_44 | hb_44
                  ·
                    exact farkas5_13 ha_nn ha_tr ha_12 ha_29 ha_44 ha_49
                  ·
                    exact farkas5_32 hb_nn hb_tr hb_32 hb_33 hb_37 hb_44
              ·
                exact farkas5_31 hb_nn hb_tr hb_32 hb_33 hb_34 hb_49
      ·
        rcases hdisj 32 with ha_32 | hb_32
        ·
          rcases hdisj 33 with ha_33 | hb_33
          ·
            exact farkas5_5 ha_nn ha_tr ha_12 ha_26 ha_32 ha_33
          ·
            rcases hdisj 39 with ha_39 | hb_39
            ·
              rcases hdisj 38 with ha_38 | hb_38
              ·
                exact farkas5_26 ha_nn ha_tr ha_26 ha_32 ha_38 ha_39
              ·
                rcases hdisj 41 with ha_41 | hb_41
                ·
                  exact farkas5_15 ha_nn ha_tr ha_12 ha_32 ha_39 ha_41
                ·
                  rcases hdisj 34 with ha_34 | hb_34
                  ·
                    rcases hdisj 37 with ha_37 | hb_37
                    ·
                      rcases hdisj 44 with ha_44 | hb_44
                      ·
                        exact farkas5_14 ha_nn ha_tr ha_12 ha_32 ha_34 ha_44
                      ·
                        rcases hdisj 45 with ha_45 | hb_45
                        ·
                          exact farkas5_1 ha_nn ha_tr ha_12 ha_32 ha_45
                        ·
                          exact farkas5_52 hb_nn hb_tr hb_29 hb_33 hb_38 hb_41 hb_44 hb_45
                    ·
                      exact farkas5_49 hb_nn hb_tr hb_29 hb_33 hb_37 hb_38 hb_41
                  ·
                    exact farkas5_48 hb_nn hb_tr hb_29 hb_33 hb_34 hb_38 hb_41
            ·
              exact farkas5_3 hb_nn hb_tr hb_29 hb_33 hb_39
        ·
          rcases hdisj 33 with ha_33 | hb_33
          ·
            rcases hdisj 34 with ha_34 | hb_34
            ·
              exact farkas5_6 ha_nn ha_tr ha_12 ha_26 ha_33 ha_34
            ·
              rcases hdisj 36 with ha_36 | hb_36
              ·
                exact farkas5_7 ha_nn ha_tr ha_12 ha_26 ha_33 ha_36
              ·
                exact farkas5_30 hb_nn hb_tr hb_29 hb_32 hb_34 hb_36
          ·
            rcases hdisj 37 with ha_37 | hb_37
            ·
              rcases hdisj 39 with ha_39 | hb_39
              ·
                rcases hdisj 34 with ha_34 | hb_34
                ·
                  rcases hdisj 38 with ha_38 | hb_38
                  ·
                    exact farkas5_44 ha_nn ha_tr ha_26 ha_34 ha_37 ha_38 ha_39
                  ·
                    rcases hdisj 44 with ha_44 | hb_44
                    ·
                      exact farkas5_8 ha_nn ha_tr ha_12 ha_26 ha_34 ha_44
                    ·
                      exact farkas5_47 hb_nn hb_tr hb_29 hb_32 hb_33 hb_38 hb_44
                ·
                  rcases hdisj 36 with ha_36 | hb_36
                  ·
                    rcases hdisj 38 with ha_38 | hb_38
                    ·
                      exact farkas5_35 ha_nn ha_tr ha_36 ha_37 ha_38 ha_39
                    ·
                      exact farkas5_45 hb_nn hb_tr hb_29 hb_32 hb_33 hb_34 hb_38
                  ·
                    exact farkas5_30 hb_nn hb_tr hb_29 hb_32 hb_34 hb_36
              ·
                exact farkas5_29 hb_nn hb_tr hb_29 hb_32 hb_33 hb_39
            ·
              exact farkas5_28 hb_nn hb_tr hb_29 hb_32 hb_33 hb_37
    ·
      rcases hdisj 29 with ha_29 | hb_29
      ·
        rcases hdisj 34 with ha_34 | hb_34
        ·
          exact farkas5_0 ha_nn ha_tr ha_12 ha_29 ha_34
        ·
          rcases hdisj 41 with ha_41 | hb_41
          ·
            rcases hdisj 37 with ha_37 | hb_37
            ·
              exact farkas5_11 ha_nn ha_tr ha_12 ha_29 ha_37 ha_41
            ·
              rcases hdisj 32 with ha_32 | hb_32
              ·
                rcases hdisj 39 with ha_39 | hb_39
                ·
                  exact farkas5_15 ha_nn ha_tr ha_12 ha_32 ha_39 ha_41
                ·
                  rcases hdisj 33 with ha_33 | hb_33
                  ·
                    rcases hdisj 38 with ha_38 | hb_38
                    ·
                      rcases hdisj 44 with ha_44 | hb_44
                      ·
                        exact farkas5_37 ha_nn ha_tr ha_12 ha_29 ha_32 ha_33 ha_44
                      ·
                        rcases hdisj 45 with ha_45 | hb_45
                        ·
                          exact farkas5_9 ha_nn ha_tr ha_12 ha_29 ha_32 ha_45
                        ·
                          exact farkas5_51 hb_nn hb_tr hb_26 hb_34 hb_37 hb_39 hb_44 hb_45
                    ·
                      exact farkas5_44 hb_nn hb_tr hb_26 hb_34 hb_37 hb_38 hb_39
                  ·
                    exact farkas5_43 hb_nn hb_tr hb_26 hb_33 hb_34 hb_37 hb_39
              ·
                rcases hdisj 33 with ha_33 | hb_33
                ·
                  rcases hdisj 45 with ha_45 | hb_45
                  ·
                    exact farkas5_10 ha_nn ha_tr ha_12 ha_29 ha_33 ha_45
                  ·
                    exact farkas5_25 hb_nn hb_tr hb_26 hb_32 hb_37 hb_45
                ·
                  exact farkas5_24 hb_nn hb_tr hb_26 hb_32 hb_33 hb_37
          ·
            exact farkas5_2 hb_nn hb_tr hb_26 hb_34 hb_41
      ·
        rcases hdisj 32 with ha_32 | hb_32
        ·
          rcases hdisj 45 with ha_45 | hb_45
          ·
            exact farkas5_1 ha_nn ha_tr ha_12 ha_32 ha_45
          ·
            rcases hdisj 33 with ha_33 | hb_33
            ·
              rcases hdisj 34 with ha_34 | hb_34
              ·
                rcases hdisj 37 with ha_37 | hb_37
                ·
                  rcases hdisj 38 with ha_38 | hb_38
                  ·
                    rcases hdisj 39 with ha_39 | hb_39
                    ·
                      exact farkas5_50 ha_nn ha_tr ha_12 ha_32 ha_33 ha_37 ha_38 ha_39
                    ·
                      rcases hdisj 49 with ha_49 | hb_49
                      ·
                        exact farkas5_53 ha_nn ha_tr ha_12 ha_32 ha_33 ha_34 ha_37 ha_38 ha_49
                      ·
                        exact farkas5_41 hb_nn hb_tr hb_26 hb_29 hb_39 hb_45 hb_49
                  ·
                    exact farkas5_23 hb_nn hb_tr hb_26 hb_29 hb_38 hb_45
                ·
                  exact farkas5_22 hb_nn hb_tr hb_26 hb_29 hb_37 hb_45
              ·
                exact farkas5_21 hb_nn hb_tr hb_26 hb_29 hb_34 hb_45
            ·
              exact farkas5_20 hb_nn hb_tr hb_26 hb_29 hb_33 hb_45
        ·
          rcases hdisj 45 with ha_45 | hb_45
          ·
            rcases hdisj 49 with ha_49 | hb_49
            ·
              rcases hdisj 44 with ha_44 | hb_44
              ·
                exact farkas5_17 ha_nn ha_tr ha_12 ha_44 ha_45 ha_49
              ·
                rcases hdisj 38 with ha_38 | hb_38
                ·
                  rcases hdisj 33 with ha_33 | hb_33
                  ·
                    rcases hdisj 34 with ha_34 | hb_34
                    ·
                      exact farkas5_16 ha_nn ha_tr ha_12 ha_33 ha_34 ha_49
                    ·
                      rcases hdisj 36 with ha_36 | hb_36
                      ·
                        rcases hdisj 37 with ha_37 | hb_37
                        ·
                          exact farkas5_39 ha_nn ha_tr ha_12 ha_36 ha_37 ha_38 ha_49
                        ·
                          exact farkas5_40 hb_nn hb_tr hb_26 hb_29 hb_32 hb_34 hb_37
                      ·
                        exact farkas5_30 hb_nn hb_tr hb_29 hb_32 hb_34 hb_36
                  ·
                    rcases hdisj 34 with ha_34 | hb_34
                    ·
                      rcases hdisj 37 with ha_37 | hb_37
                      ·
                        exact farkas5_38 ha_nn ha_tr ha_12 ha_34 ha_37 ha_38 ha_45
                      ·
                        exact farkas5_42 hb_nn hb_tr hb_26 hb_32 hb_33 hb_37 hb_44
                    ·
                      exact farkas5_46 hb_nn hb_tr hb_29 hb_32 hb_33 hb_34 hb_44
                ·
                  exact farkas5_27 hb_nn hb_tr hb_26 hb_32 hb_38 hb_44
            ·
              exact farkas5_19 hb_nn hb_tr hb_26 hb_29 hb_32 hb_49
          ·
            exact farkas5_18 hb_nn hb_tr hb_26 hb_29 hb_32 hb_45
  ·
    rcases hdisj 26 with ha_26 | hb_26
    ·
      rcases hdisj 29 with ha_29 | hb_29
      ·
        rcases hdisj 32 with ha_32 | hb_32
        ·
          rcases hdisj 45 with ha_45 | hb_45
          ·
            exact farkas5_18 ha_nn ha_tr ha_26 ha_29 ha_32 ha_45
          ·
            rcases hdisj 49 with ha_49 | hb_49
            ·
              exact farkas5_19 ha_nn ha_tr ha_26 ha_29 ha_32 ha_49
            ·
              rcases hdisj 44 with ha_44 | hb_44
              ·
                rcases hdisj 38 with ha_38 | hb_38
                ·
                  exact farkas5_27 ha_nn ha_tr ha_26 ha_32 ha_38 ha_44
                ·
                  rcases hdisj 33 with ha_33 | hb_33
                  ·
                    rcases hdisj 34 with ha_34 | hb_34
                    ·
                      exact farkas5_46 ha_nn ha_tr ha_29 ha_32 ha_33 ha_34 ha_44
                    ·
                      rcases hdisj 37 with ha_37 | hb_37
                      ·
                        exact farkas5_42 ha_nn ha_tr ha_26 ha_32 ha_33 ha_37 ha_44
                      ·
                        exact farkas5_38 hb_nn hb_tr hb_12 hb_34 hb_37 hb_38 hb_45
                  ·
                    rcases hdisj 34 with ha_34 | hb_34
                    ·
                      rcases hdisj 36 with ha_36 | hb_36
                      ·
                        exact farkas5_30 ha_nn ha_tr ha_29 ha_32 ha_34 ha_36
                      ·
                        rcases hdisj 37 with ha_37 | hb_37
                        ·
                          exact farkas5_40 ha_nn ha_tr ha_26 ha_29 ha_32 ha_34 ha_37
                        ·
                          exact farkas5_39 hb_nn hb_tr hb_12 hb_36 hb_37 hb_38 hb_49
                    ·
                      exact farkas5_16 hb_nn hb_tr hb_12 hb_33 hb_34 hb_49
              ·
                exact farkas5_17 hb_nn hb_tr hb_12 hb_44 hb_45 hb_49
        ·
          rcases hdisj 45 with ha_45 | hb_45
          ·
            rcases hdisj 33 with ha_33 | hb_33
            ·
              exact farkas5_20 ha_nn ha_tr ha_26 ha_29 ha_33 ha_45
            ·
              rcases hdisj 34 with ha_34 | hb_34
              ·
                exact farkas5_21 ha_nn ha_tr ha_26 ha_29 ha_34 ha_45
              ·
                rcases hdisj 37 with ha_37 | hb_37
                ·
                  exact farkas5_22 ha_nn ha_tr ha_26 ha_29 ha_37 ha_45
                ·
                  rcases hdisj 38 with ha_38 | hb_38
                  ·
                    exact farkas5_23 ha_nn ha_tr ha_26 ha_29 ha_38 ha_45
                  ·
                    rcases hdisj 39 with ha_39 | hb_39
                    ·
                      rcases hdisj 49 with ha_49 | hb_49
                      ·
                        exact farkas5_41 ha_nn ha_tr ha_26 ha_29 ha_39 ha_45 ha_49
                      ·
                        exact farkas5_53 hb_nn hb_tr hb_12 hb_32 hb_33 hb_34 hb_37 hb_38 hb_49
                    ·
                      exact farkas5_50 hb_nn hb_tr hb_12 hb_32 hb_33 hb_37 hb_38 hb_39
          ·
            exact farkas5_1 hb_nn hb_tr hb_12 hb_32 hb_45
      ·
        rcases hdisj 34 with ha_34 | hb_34
        ·
          rcases hdisj 41 with ha_41 | hb_41
          ·
            exact farkas5_2 ha_nn ha_tr ha_26 ha_34 ha_41
          ·
            rcases hdisj 37 with ha_37 | hb_37
            ·
              rcases hdisj 32 with ha_32 | hb_32
              ·
                rcases hdisj 33 with ha_33 | hb_33
                ·
                  exact farkas5_24 ha_nn ha_tr ha_26 ha_32 ha_33 ha_37
                ·
                  rcases hdisj 45 with ha_45 | hb_45
                  ·
                    exact farkas5_25 ha_nn ha_tr ha_26 ha_32 ha_37 ha_45
                  ·
                    exact farkas5_10 hb_nn hb_tr hb_12 hb_29 hb_33 hb_45
              ·
                rcases hdisj 39 with ha_39 | hb_39
                ·
                  rcases hdisj 33 with ha_33 | hb_33
                  ·
                    exact farkas5_43 ha_nn ha_tr ha_26 ha_33 ha_34 ha_37 ha_39
                  ·
                    rcases hdisj 38 with ha_38 | hb_38
                    ·
                      exact farkas5_44 ha_nn ha_tr ha_26 ha_34 ha_37 ha_38 ha_39
                    ·
                      rcases hdisj 44 with ha_44 | hb_44
                      ·
                        rcases hdisj 45 with ha_45 | hb_45
                        ·
                          exact farkas5_51 ha_nn ha_tr ha_26 ha_34 ha_37 ha_39 ha_44 ha_45
                        ·
                          exact farkas5_9 hb_nn hb_tr hb_12 hb_29 hb_32 hb_45
                      ·
                        exact farkas5_37 hb_nn hb_tr hb_12 hb_29 hb_32 hb_33 hb_44
                ·
                  exact farkas5_15 hb_nn hb_tr hb_12 hb_32 hb_39 hb_41
            ·
              exact farkas5_11 hb_nn hb_tr hb_12 hb_29 hb_37 hb_41
        ·
          exact farkas5_0 hb_nn hb_tr hb_12 hb_29 hb_34
    ·
      rcases hdisj 29 with ha_29 | hb_29
      ·
        rcases hdisj 32 with ha_32 | hb_32
        ·
          rcases hdisj 33 with ha_33 | hb_33
          ·
            rcases hdisj 37 with ha_37 | hb_37
            ·
              exact farkas5_28 ha_nn ha_tr ha_29 ha_32 ha_33 ha_37
            ·
              rcases hdisj 39 with ha_39 | hb_39
              ·
                exact farkas5_29 ha_nn ha_tr ha_29 ha_32 ha_33 ha_39
              ·
                rcases hdisj 34 with ha_34 | hb_34
                ·
                  rcases hdisj 36 with ha_36 | hb_36
                  ·
                    exact farkas5_30 ha_nn ha_tr ha_29 ha_32 ha_34 ha_36
                  ·
                    rcases hdisj 38 with ha_38 | hb_38
                    ·
                      exact farkas5_45 ha_nn ha_tr ha_29 ha_32 ha_33 ha_34 ha_38
                    ·
                      exact farkas5_35 hb_nn hb_tr hb_36 hb_37 hb_38 hb_39
                ·
                  rcases hdisj 38 with ha_38 | hb_38
                  ·
                    rcases hdisj 44 with ha_44 | hb_44
                    ·
                      exact farkas5_47 ha_nn ha_tr ha_29 ha_32 ha_33 ha_38 ha_44
                    ·
                      exact farkas5_8 hb_nn hb_tr hb_12 hb_26 hb_34 hb_44
                  ·
                    exact farkas5_44 hb_nn hb_tr hb_26 hb_34 hb_37 hb_38 hb_39
          ·
            rcases hdisj 34 with ha_34 | hb_34
            ·
              rcases hdisj 36 with ha_36 | hb_36
              ·
                exact farkas5_30 ha_nn ha_tr ha_29 ha_32 ha_34 ha_36
              ·
                exact farkas5_7 hb_nn hb_tr hb_12 hb_26 hb_33 hb_36
            ·
              exact farkas5_6 hb_nn hb_tr hb_12 hb_26 hb_33 hb_34
        ·
          rcases hdisj 33 with ha_33 | hb_33
          ·
            rcases hdisj 39 with ha_39 | hb_39
            ·
              exact farkas5_3 ha_nn ha_tr ha_29 ha_33 ha_39
            ·
              rcases hdisj 38 with ha_38 | hb_38
              ·
                rcases hdisj 41 with ha_41 | hb_41
                ·
                  rcases hdisj 34 with ha_34 | hb_34
                  ·
                    exact farkas5_48 ha_nn ha_tr ha_29 ha_33 ha_34 ha_38 ha_41
                  ·
                    rcases hdisj 37 with ha_37 | hb_37
                    ·
                      exact farkas5_49 ha_nn ha_tr ha_29 ha_33 ha_37 ha_38 ha_41
                    ·
                      rcases hdisj 44 with ha_44 | hb_44
                      ·
                        rcases hdisj 45 with ha_45 | hb_45
                        ·
                          exact farkas5_52 ha_nn ha_tr ha_29 ha_33 ha_38 ha_41 ha_44 ha_45
                        ·
                          exact farkas5_1 hb_nn hb_tr hb_12 hb_32 hb_45
                      ·
                        exact farkas5_14 hb_nn hb_tr hb_12 hb_32 hb_34 hb_44
                ·
                  exact farkas5_15 hb_nn hb_tr hb_12 hb_32 hb_39 hb_41
              ·
                exact farkas5_26 hb_nn hb_tr hb_26 hb_32 hb_38 hb_39
          ·
            exact farkas5_5 hb_nn hb_tr hb_12 hb_26 hb_32 hb_33
      ·
        rcases hdisj 33 with ha_33 | hb_33
        ·
          rcases hdisj 34 with ha_34 | hb_34
          ·
            rcases hdisj 32 with ha_32 | hb_32
            ·
              rcases hdisj 49 with ha_49 | hb_49
              ·
                exact farkas5_31 ha_nn ha_tr ha_32 ha_33 ha_34 ha_49
              ·
                rcases hdisj 37 with ha_37 | hb_37
                ·
                  rcases hdisj 44 with ha_44 | hb_44
                  ·
                    exact farkas5_32 ha_nn ha_tr ha_32 ha_33 ha_37 ha_44
                  ·
                    exact farkas5_13 hb_nn hb_tr hb_12 hb_29 hb_44 hb_49
                ·
                  exact farkas5_12 hb_nn hb_tr hb_12 hb_29 hb_37 hb_49
            ·
              rcases hdisj 45 with ha_45 | hb_45
              ·
                rcases hdisj 49 with ha_49 | hb_49
                ·
                  rcases hdisj 39 with ha_39 | hb_39
                  ·
                    exact farkas5_33 ha_nn ha_tr ha_33 ha_34 ha_39 ha_49
                  ·
                    rcases hdisj 41 with ha_41 | hb_41
                    ·
                      exact farkas5_34 ha_nn ha_tr ha_33 ha_34 ha_41 ha_49
                    ·
                      exact farkas5_15 hb_nn hb_tr hb_12 hb_32 hb_39 hb_41
                ·
                  exact farkas5_36 hb_nn hb_tr hb_12 hb_26 hb_29 hb_32 hb_49
              ·
                exact farkas5_9 hb_nn hb_tr hb_12 hb_29 hb_32 hb_45
          ·
            exact farkas5_0 hb_nn hb_tr hb_12 hb_29 hb_34
        ·
          exact farkas5_4 hb_nn hb_tr hb_12 hb_26 hb_29 hb_33

end TruthMines.TutteFiveFlowConjecture
