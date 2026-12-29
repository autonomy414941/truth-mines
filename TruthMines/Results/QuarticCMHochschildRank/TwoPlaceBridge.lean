module

public import TruthMines.Results.QuarticCMHochschildRank.PlaceRelations

/-!
# Injectivity and Algebra Homomorphism Properties of `twoPlaceEmbed`

This module proves that for any `u ≠ 0` and `v ≠ 0` over a characteristic-zero field `K`,
`twoPlaceEmbed u v : TwoPlaceCoh K →ₗ[K] DolbeaultCohomology K 8` is an injective `K`-linear map
that intertwines `twoPlaceUnit`, `twoPlaceCup u v`, and `twoPlaceCh e k` with `1`, exterior
multiplication `*`, and `quarticCMCharDeg u v e k` in `DolbeaultCohomology K 8`.

Consequently, Newton's Chern-class recursion `IsChernSeriesThrough` and the codimension-two
regular-immersion Hankel identities `HasChernMinor` in `DolbeaultCohomology K 8` are equivalent to
their `36`-dimensional counterparts in `TwoPlaceCoh K`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

open scoped BigOperators

section PlaceThetaPowers

variable {K : Type*} [CommRing K]

/-- `r`-th `(1,1)` coordinate pair `(holGen (4*off + r)) * (antiGen (4*off + r))` at place `off`. -/
def placePair (off : Fin 2) (r : Fin 4) : DolbeaultCohomology K 8 :=
  holGen ⟨4 * off.val + r.val, by omega⟩ * antiGen ⟨4 * off.val + r.val, by omega⟩

lemma placePair_central (off : Fin 2) (r : Fin 4) (z : DolbeaultCohomology K 8) :
    placePair off r * z = z * placePair off r :=
  exterior_pair_central _ _ z

lemma placePair_sq_zero (off : Fin 2) (r : Fin 4) :
    placePair (K := K) off r * placePair off r = 0 := by
  dsimp [placePair, holGen, antiGen]
  rw [← mul_assoc, mul_assoc (ExteriorAlgebra.ι K _),
    exterior_ι_anticomm (K := K) (0, _) (_, 0),
    mul_neg, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero, zero_mul]

lemma placeThetaForm_eq_pairs (u : K) (off : Fin 2) :
    placeThetaForm u off =
      (3 * u) • placePair off 0 + placePair off 1 +
      (3 * u) • placePair off 2 + placePair off 3 := rfl

lemma placePair_prod_eq_placeTopForm (off : Fin 2) :
    placePair (K := K) off 0 * placePair off 1 * placePair off 2 * placePair off 3 =
      placeTopForm off := by
  dsimp [placePair, placeTopForm, holGen, antiGen]
  set x0 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val, by omega⟩ 1, 0)
  set x1 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 1, by omega⟩ 1, 0)
  set x2 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 2, by omega⟩ 1, 0)
  set x3 : CotangentSpace K 8 := (Pi.single ⟨4 * off.val + 3, by omega⟩ 1, 0)
  set y0 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val, by omega⟩ 1)
  set y1 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 1, by omega⟩ 1)
  set y2 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 2, by omega⟩ 1)
  set y3 : CotangentSpace K 8 := (0, Pi.single ⟨4 * off.val + 3, by omega⟩ 1)
  let g := ExteriorAlgebra.ι K (M := CotangentSpace K 8)
  change (g x0 * g y0) * (g x1 * g y1) * (g x2 * g y2) * (g x3 * g y3) =
    g x0 * g x1 * g x2 * g x3 * g y0 * g y1 * g y2 * g y3
  have h01 : (g x0 * g y0) * (g x1 * g y1) = -(g x0 * g x1 * (g y0 * g y1)) := by
    rw [mul_assoc (g x0), ← mul_assoc (g y0), exterior_ι_anticomm (K := K) y0 x1]
    dsimp only [g]
    simp only [neg_mul, mul_neg, mul_assoc]
  have h012 : (g x0 * g x1 * (g y0 * g y1)) * (g x2 * g y2) =
      g x0 * g x1 * g x2 * (g y0 * g y1 * g y2) := by
    rw [mul_assoc (g x0 * g x1), ← mul_assoc (g y0 * g y1),
      exterior_pair_central y0 y1 (g x2)]
    dsimp only [g]
    simp only [mul_assoc]
  have h0123 : (g x0 * g x1 * g x2 * (g y0 * g y1 * g y2)) * (g x3 * g y3) =
      -(g x0 * g x1 * g x2 * g x3 * g y0 * g y1 * g y2 * g y3) := by
    rw [mul_assoc (g x0 * g x1 * g x2), ← mul_assoc (g y0 * g y1 * g y2),
      mul_assoc (g y0 * g y1) (g y2) (g x3), exterior_ι_anticomm (K := K) y2 x3,
      mul_neg, ← mul_assoc (g y0 * g y1), exterior_pair_central y0 y1 (g x3)]
    dsimp only [g]
    simp only [neg_mul, mul_neg, mul_assoc]
  rw [h01, neg_mul, h012, neg_mul, h0123, neg_neg]

end PlaceThetaPowers

section CommutingSquareZeroExpansion

variable {K : Type*} [CommRing K] {A : Type*} [Ring A] [Algebra K A]

lemma sq_zero_four_sum_pow
    (p₀ p₁ p₂ p₃ : A)
    (h0 : p₀ * p₀ = 0) (h1 : p₁ * p₁ = 0) (h2 : p₂ * p₂ = 0) (h3 : p₃ * p₃ = 0)
    (hc0 : ∀ z, p₀ * z = z * p₀) (hc1 : ∀ z, p₁ * z = z * p₁)
    (hc2 : ∀ z, p₂ * z = z * p₂)
    (a₀ a₁ a₂ a₃ : K) :
    let S := a₀ • p₀ + a₁ • p₁ + a₂ • p₂ + a₃ • p₃
    S ^ 2 =
      (2 * a₀ * a₁) • (p₀ * p₁) + (2 * a₀ * a₂) • (p₀ * p₂) +
      (2 * a₀ * a₃) • (p₀ * p₃) + (2 * a₁ * a₂) • (p₁ * p₂) +
      (2 * a₁ * a₃) • (p₁ * p₃) + (2 * a₂ * a₃) • (p₂ * p₃) ∧
    S ^ 3 =
      (6 * a₀ * a₁ * a₂) • (p₀ * p₁ * p₂) +
      (6 * a₀ * a₁ * a₃) • (p₀ * p₁ * p₃) +
      (6 * a₀ * a₂ * a₃) • (p₀ * p₂ * p₃) +
      (6 * a₁ * a₂ * a₃) • (p₁ * p₂ * p₃) ∧
    S ^ 4 =
      (24 * a₀ * a₁ * a₂ * a₃) • (p₀ * p₁ * p₂ * p₃) ∧
    S ^ 5 = 0 := by
  intro S
  have h10 : p₁ * p₀ = p₀ * p₁ := (hc0 p₁).symm
  have h20 : p₂ * p₀ = p₀ * p₂ := (hc0 p₂).symm
  have h30 : p₃ * p₀ = p₀ * p₃ := (hc0 p₃).symm
  have h21 : p₂ * p₁ = p₁ * p₂ := (hc1 p₂).symm
  have h31 : p₃ * p₁ = p₁ * p₃ := (hc1 p₃).symm
  have h32 : p₃ * p₂ = p₂ * p₃ := (hc2 p₃).symm
  have hS2 : S ^ 2 =
      (2 * a₀ * a₁) • (p₀ * p₁) + (2 * a₀ * a₂) • (p₀ * p₂) +
      (2 * a₀ * a₃) • (p₀ * p₃) + (2 * a₁ * a₂) • (p₁ * p₂) +
      (2 * a₁ * a₃) • (p₁ * p₃) + (2 * a₂ * a₃) • (p₂ * p₃) := by
    rw [sq]
    dsimp only [S]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      h0, h1, h2, h3, h10, h20, h30, h21, h31, h32, smul_zero, add_zero, zero_add]
    trans ((a₀ * a₁ + a₁ * a₀) • (p₀ * p₁) + (a₀ * a₂ + a₂ * a₀) • (p₀ * p₂) +
      (a₀ * a₃ + a₃ * a₀) • (p₀ * p₃) + (a₁ * a₂ + a₂ * a₁) • (p₁ * p₂) +
      (a₁ * a₃ + a₃ * a₁) • (p₁ * p₃) + (a₂ * a₃ + a₃ * a₂) • (p₂ * p₃))
    · simp only [add_smul]; abel
    · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_ <;>
        (congr 1; ring)
  -- Helper simplifications for triple products
  have k0_01 : p₀ * (p₀ * p₁) = 0 := by rw [← mul_assoc, h0, zero_mul]
  have k0_02 : p₀ * (p₀ * p₂) = 0 := by rw [← mul_assoc, h0, zero_mul]
  have k0_03 : p₀ * (p₀ * p₃) = 0 := by rw [← mul_assoc, h0, zero_mul]
  have k1_01 : p₁ * (p₀ * p₁) = 0 := by rw [← mul_assoc, h10, mul_assoc, h1, mul_zero]
  have k1_12 : p₁ * (p₁ * p₂) = 0 := by rw [← mul_assoc, h1, zero_mul]
  have k1_13 : p₁ * (p₁ * p₃) = 0 := by rw [← mul_assoc, h1, zero_mul]
  have k2_02 : p₂ * (p₀ * p₂) = 0 := by rw [← mul_assoc, h20, mul_assoc, h2, mul_zero]
  have k2_12 : p₂ * (p₁ * p₂) = 0 := by rw [← mul_assoc, h21, mul_assoc, h2, mul_zero]
  have k2_23 : p₂ * (p₂ * p₃) = 0 := by rw [← mul_assoc, h2, zero_mul]
  have k3_03 : p₃ * (p₀ * p₃) = 0 := by rw [← mul_assoc, h30, mul_assoc, h3, mul_zero]
  have k3_13 : p₃ * (p₁ * p₃) = 0 := by rw [← mul_assoc, h31, mul_assoc, h3, mul_zero]
  have k3_23 : p₃ * (p₂ * p₃) = 0 := by rw [← mul_assoc, h32, mul_assoc, h3, mul_zero]
  have t0_12 : p₀ * (p₁ * p₂) = p₀ * p₁ * p₂ := (mul_assoc _ _ _).symm
  have t1_02 : p₁ * (p₀ * p₂) = p₀ * p₁ * p₂ := by rw [← mul_assoc, h10]
  have t2_01 : p₂ * (p₀ * p₁) = p₀ * p₁ * p₂ := by rw [← hc2 (p₀ * p₁)]
  have t0_13 : p₀ * (p₁ * p₃) = p₀ * p₁ * p₃ := (mul_assoc _ _ _).symm
  have t1_03 : p₁ * (p₀ * p₃) = p₀ * p₁ * p₃ := by rw [← mul_assoc, h10]
  have t3_01 : p₃ * (p₀ * p₁) = p₀ * p₁ * p₃ := by
    rw [← mul_assoc, h30, mul_assoc, h31, ← mul_assoc]
  have t0_23 : p₀ * (p₂ * p₃) = p₀ * p₂ * p₃ := (mul_assoc _ _ _).symm
  have t2_03 : p₂ * (p₀ * p₃) = p₀ * p₂ * p₃ := by rw [← mul_assoc, h20]
  have t3_02 : p₃ * (p₀ * p₂) = p₀ * p₂ * p₃ := by
    rw [← mul_assoc, h30, mul_assoc, h32, ← mul_assoc]
  have t1_23 : p₁ * (p₂ * p₃) = p₁ * p₂ * p₃ := (mul_assoc _ _ _).symm
  have t2_13 : p₂ * (p₁ * p₃) = p₁ * p₂ * p₃ := by rw [← mul_assoc, h21]
  have t3_12 : p₃ * (p₁ * p₂) = p₁ * p₂ * p₃ := by
    rw [← mul_assoc, h31, mul_assoc, h32, ← mul_assoc]
  have hS3 : S ^ 3 =
      (6 * a₀ * a₁ * a₂) • (p₀ * p₁ * p₂) +
      (6 * a₀ * a₁ * a₃) • (p₀ * p₁ * p₃) +
      (6 * a₀ * a₂ * a₃) • (p₀ * p₂ * p₃) +
      (6 * a₁ * a₂ * a₃) • (p₁ * p₂ * p₃) := by
    rw [pow_succ', hS2]
    dsimp only [S]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      k0_01, k0_02, k0_03, k1_01, k1_12, k1_13, k2_02, k2_12, k2_23, k3_03, k3_13, k3_23,
      t0_12, t1_02, t2_01, t0_13, t1_03, t3_01, t0_23, t2_03, t3_02, t1_23, t2_13, t3_12,
      smul_zero, add_zero, zero_add]
    trans ((2 * a₀ * a₁ * a₂ + 2 * a₀ * a₂ * a₁ + 2 * a₁ * a₂ * a₀) • (p₀ * p₁ * p₂) +
      (2 * a₀ * a₁ * a₃ + 2 * a₀ * a₃ * a₁ + 2 * a₁ * a₃ * a₀) • (p₀ * p₁ * p₃) +
      (2 * a₀ * a₂ * a₃ + 2 * a₀ * a₃ * a₂ + 2 * a₂ * a₃ * a₀) • (p₀ * p₂ * p₃) +
      (2 * a₁ * a₂ * a₃ + 2 * a₁ * a₃ * a₂ + 2 * a₂ * a₃ * a₁) • (p₁ * p₂ * p₃))
    · simp only [add_smul]; abel
    · refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
        (congr 1; ring)
  -- Quadruple products
  have q0_012 : p₀ * (p₀ * p₁ * p₂) = 0 := by rw [← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]
  have q0_013 : p₀ * (p₀ * p₁ * p₃) = 0 := by rw [← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]
  have q0_023 : p₀ * (p₀ * p₂ * p₃) = 0 := by rw [← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]
  have q1_012 : p₁ * (p₀ * p₁ * p₂) = 0 := by rw [← mul_assoc, k1_01, zero_mul]
  have q1_013 : p₁ * (p₀ * p₁ * p₃) = 0 := by rw [← mul_assoc, k1_01, zero_mul]
  have q1_123 : p₁ * (p₁ * p₂ * p₃) = 0 := by rw [← mul_assoc, ← mul_assoc, h1, zero_mul, zero_mul]
  have q2_012 : p₂ * (p₀ * p₁ * p₂) = 0 := by rw [hc2 (p₀ * p₁ * p₂), mul_assoc, h2, mul_zero]
  have q2_023 : p₂ * (p₀ * p₂ * p₃) = 0 := by rw [← mul_assoc, k2_02, zero_mul]
  have q2_123 : p₂ * (p₁ * p₂ * p₃) = 0 := by rw [← mul_assoc, k2_12, zero_mul]
  have q3_013 : p₃ * (p₀ * p₁ * p₃) = 0 := by
    rw [← mul_assoc, t3_01, mul_assoc (p₀ * p₁), h3, mul_zero]
  have q3_023 : p₃ * (p₀ * p₂ * p₃) = 0 := by
    rw [← mul_assoc, t3_02, mul_assoc (p₀ * p₂), h3, mul_zero]
  have q3_123 : p₃ * (p₁ * p₂ * p₃) = 0 := by
    rw [← mul_assoc, t3_12, mul_assoc (p₁ * p₂), h3, mul_zero]
  have f0 : p₀ * (p₁ * p₂ * p₃) = p₀ * p₁ * p₂ * p₃ := by simp only [mul_assoc]
  have f1 : p₁ * (p₀ * p₂ * p₃) = p₀ * p₁ * p₂ * p₃ := by rw [← mul_assoc, t1_02]
  have f2 : p₂ * (p₀ * p₁ * p₃) = p₀ * p₁ * p₂ * p₃ := by rw [← mul_assoc, t2_01]
  have f3 : p₃ * (p₀ * p₁ * p₂) = p₀ * p₁ * p₂ * p₃ := by
    rw [← mul_assoc, t3_01, mul_assoc (p₀ * p₁), h32, ← mul_assoc]
  have hS4 : S ^ 4 = (24 * a₀ * a₁ * a₂ * a₃) • (p₀ * p₁ * p₂ * p₃) := by
    rw [pow_succ', hS3]
    dsimp only [S]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      q0_012, q0_013, q0_023, q1_012, q1_013, q1_123, q2_012, q2_023, q2_123,
      q3_013, q3_023, q3_123, f0, f1, f2, f3, smul_zero, add_zero, zero_add]
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1; ring
  have hS5 : S ^ 5 = 0 := by
    rw [pow_succ', hS4, mul_smul_comm]
    dsimp only [S]
    have z0 : p₀ * (p₀ * p₁ * p₂ * p₃) = 0 := by rw [← mul_assoc, q0_012, zero_mul]
    have z1 : p₁ * (p₀ * p₁ * p₂ * p₃) = 0 := by rw [← mul_assoc, q1_012, zero_mul]
    have z2 : p₂ * (p₀ * p₁ * p₂ * p₃) = 0 := by rw [← mul_assoc, q2_012, zero_mul]
    have z3 : p₃ * (p₀ * p₁ * p₂ * p₃) = 0 := by
      rw [← mul_assoc, f3, mul_assoc (p₀ * p₁ * p₂), h3, mul_zero]
    simp only [add_mul, smul_mul_assoc, z0, z1, z2, z3, smul_zero, add_zero]
  exact ⟨hS2, hS3, hS4, hS5⟩

end CommutingSquareZeroExpansion

section TwoPlaceHomomorphism

variable {K : Type*} [Field K]

lemma placeThetaForm_pow_four (u : K) (off : Fin 2) :
    placeThetaForm u off ^ 4 = (216 * u ^ 2) • placeTopForm off := by
  have h := (sq_zero_four_sum_pow (placePair (K := K) off 0) (placePair off 1)
    (placePair off 2) (placePair off 3)
    (placePair_sq_zero off 0) (placePair_sq_zero off 1)
    (placePair_sq_zero off 2) (placePair_sq_zero off 3)
    (placePair_central off 0) (placePair_central off 1) (placePair_central off 2)
    (3 * u) 1 (3 * u) 1).2.2.1
  simp only [one_smul] at h
  rw [← placeThetaForm_eq_pairs, placePair_prod_eq_placeTopForm] at h
  rw [h]
  congr 1; ring

lemma placeThetaForm_pow_five (u : K) (off : Fin 2) :
    placeThetaForm u off ^ 5 = 0 := by
  have h := (sq_zero_four_sum_pow (placePair (K := K) off 0) (placePair off 1)
    (placePair off 2) (placePair off 3)
    (placePair_sq_zero off 0) (placePair_sq_zero off 1)
    (placePair_sq_zero off 2) (placePair_sq_zero off 3)
    (placePair_central off 0) (placePair_central off 1) (placePair_central off 2)
    (3 * u) 1 (3 * u) 1).2.2.2
  simp only [one_smul] at h
  rwa [← placeThetaForm_eq_pairs] at h

lemma placeWeilForm_sq_eq_smul_theta_pow_four (u : K) (off : Fin 2) :
    placeWeilForm u off * placeWeilForm u off = u • (placeThetaForm u off ^ 4) := by
  rw [placeWeilForm_sq, placeThetaForm_pow_four, smul_smul]
  congr 1; ring

lemma placeBasisForm_central (u : K) (off : Fin 2) (a : Place) (z : DolbeaultCohomology K 8) :
    placeBasisForm u off a * z = z * placeBasisForm u off a := by
  dsimp [placeBasisForm]
  split_ifs with ha
  · have hpow : ∀ n : ℕ, placeThetaForm u off ^ n * z = z * placeThetaForm u off ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, mul_assoc, placeThetaForm_central, ← mul_assoc, ih, mul_assoc]
    exact hpow a.val
  · exact placeWeilForm_central u off z

lemma placeBasisForm_mul (u : K) (off : Fin 2) (a c : Place) :
    placeBasisForm u off a * placeBasisForm u off c =
      ∑ i : Place, placeMulCoeff u a c i • placeBasisForm u off i := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [Finset.sum_eq_single c]
    · simp [placeBasisForm, placeMulCoeff]
    · intro i _ hic; simp [placeMulCoeff, Ne.symm hic]
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hc0 : c = 0
  · subst hc0
    rw [Finset.sum_eq_single a]
    · simp [placeBasisForm, placeMulCoeff, ha0]
    · intro i _ hia; simp [placeMulCoeff, ha0, Ne.symm hia]
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases ha5 : a = 5
  · subst ha5
    by_cases hc5 : c = 5
    · subst hc5
      rw [Finset.sum_eq_single 4]
      · dsimp [placeBasisForm, placeMulCoeff]
        exact placeWeilForm_sq_eq_smul_theta_pow_four u off
      · intro i _ hi4
        have hcoeff : placeMulCoeff u 5 5 i = 0 := by
          fin_cases i <;> first | contradiction | rfl
        rw [hcoeff, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hc_lt : c.val < 5 := by fin_cases c <;> first | contradiction | decide
      have hc_ne0 : c.val ≠ 0 := by fin_cases c <;> first | contradiction | decide
      have hlhs : placeBasisForm u off 5 * placeBasisForm u off c = 0 := by
        dsimp [placeBasisForm]
        rw [ite_eq_left hc_lt, placeWeilForm_central]
        rcases Nat.exists_eq_succ_of_ne_zero hc_ne0 with ⟨t, ht⟩
        rw [ht, pow_succ, mul_assoc, placeThetaForm_mul_placeWeilForm, mul_zero]
      rw [hlhs]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hcoeff : placeMulCoeff u 5 c i = 0 := by
        fin_cases c <;> fin_cases i <;> first | contradiction | rfl
      rw [hcoeff, zero_smul]
  · have ha_lt : a.val < 5 := by fin_cases a <;> first | contradiction | decide
    have ha_ne0 : a.val ≠ 0 := by fin_cases a <;> first | contradiction | decide
    by_cases hc5 : c = 5
    · subst hc5
      have hlhs : placeBasisForm u off a * placeBasisForm u off 5 = 0 := by
        dsimp [placeBasisForm]
        rw [ite_eq_left ha_lt]
        rcases Nat.exists_eq_succ_of_ne_zero ha_ne0 with ⟨t, ht⟩
        rw [ht, pow_succ, mul_assoc, placeThetaForm_mul_placeWeilForm, mul_zero]
      rw [hlhs]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hcoeff : placeMulCoeff u a 5 i = 0 := by
        fin_cases a <;> fin_cases i <;> first | contradiction | rfl
      rw [hcoeff, zero_smul]
    · have hc_lt : c.val < 5 := by fin_cases c <;> first | contradiction | decide
      by_cases hsum4 : a.val + c.val ≤ 4
      · let k : Place := ⟨a.val + c.val, by omega⟩
        rw [Finset.sum_eq_single k]
        · have hcoeff : placeMulCoeff u a c k = 1 := by
            dsimp [placeMulCoeff, k]
            rw [ite_eq_right ha0, ite_eq_right hc0,
              ite_eq_right (fun h => ha5 h.1),
              ite_eq_left ⟨hsum4, rfl⟩]
          rw [hcoeff, one_smul]
          dsimp [placeBasisForm, k]
          rw [ite_eq_left ha_lt, ite_eq_left hc_lt, ite_eq_left (by omega : a.val + c.val < 5),
            ← pow_add]
        · intro i _ hik
          have hcoeff : placeMulCoeff u a c i = 0 := by
            dsimp [placeMulCoeff]
            have hne : ¬ (i.val ≤ 4 ∧ a.val + c.val = i.val) := by
              rintro ⟨_, heq⟩
              exact hik (Fin.ext heq.symm)
            rw [ite_eq_right ha0, ite_eq_right hc0, ite_eq_right (fun h => ha5 h.1),
              ite_eq_right hne]
          rw [hcoeff, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hlhs : placeBasisForm u off a * placeBasisForm u off c = 0 := by
          dsimp [placeBasisForm]
          rw [ite_eq_left ha_lt, ite_eq_left hc_lt, ← pow_add]
          have hsplit : a.val + c.val = 5 + (a.val + c.val - 5) := by omega
          rw [hsplit, pow_add, placeThetaForm_pow_five, zero_mul]
        rw [hlhs]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        have hcoeff : placeMulCoeff u a c i = 0 := by
          dsimp [placeMulCoeff]
          have hne : ¬ (i.val ≤ 4 ∧ a.val + c.val = i.val) := by omega
          rw [ite_eq_right ha0, ite_eq_right hc0, ite_eq_right (fun h => ha5 h.1),
            ite_eq_right hne]
        rw [hcoeff, zero_smul]

theorem twoPlaceEmbed_unit (u v : K) :
    twoPlaceEmbed u v twoPlaceUnit = 1 := by
  dsimp [twoPlaceEmbed, twoPlaceUnit]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp [placeBasisForm]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem twoPlaceEmbed_cup (u v : K) (f g : TwoPlaceCoh K) :
    twoPlaceEmbed u v (twoPlaceCup u v f g) =
      twoPlaceEmbed u v f * twoPlaceEmbed u v g := by
  dsimp [twoPlaceEmbed, twoPlaceCup]
  have hterm : ∀ a b c d : Place,
      (f a b • (placeBasisForm u 0 a * placeBasisForm v 1 b)) *
        (g c d • (placeBasisForm u 0 c * placeBasisForm v 1 d)) =
      ∑ i : Place, ∑ j : Place,
        (f a b * g c d * placeMulCoeff u a c i * placeMulCoeff v b d j) •
          (placeBasisForm u 0 i * placeBasisForm v 1 j) := by
    intro a b c d
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hcomm : (placeBasisForm u 0 a * placeBasisForm v 1 b) *
        (placeBasisForm u 0 c * placeBasisForm v 1 d) =
      (placeBasisForm u 0 a * placeBasisForm u 0 c) *
        (placeBasisForm v 1 b * placeBasisForm v 1 d) := by
      rw [mul_assoc (placeBasisForm u 0 a), ← mul_assoc (placeBasisForm v 1 b),
        placeBasisForm_central v 1 b (placeBasisForm u 0 c)]
      simp only [mul_assoc]
    rw [hcomm, placeBasisForm_mul u 0 a c, placeBasisForm_mul v 1 b d, Finset.sum_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  calc (∑ i : Place, ∑ j : Place,
          (∑ a : Place, ∑ b : Place, ∑ c : Place, ∑ d : Place,
            f a b * g c d * placeMulCoeff u a c i * placeMulCoeff v b d j) •
          (placeBasisForm u 0 i * placeBasisForm v 1 j))
      = ∑ p : Place × Place, ∑ q : (Place × Place) × (Place × Place),
          (f q.1.1 q.1.2 * g q.2.1 q.2.2 *
            placeMulCoeff u q.1.1 q.2.1 p.1 * placeMulCoeff v q.1.2 q.2.2 p.2) •
          (placeBasisForm u 0 p.1 * placeBasisForm v 1 p.2) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp_rw [Finset.sum_smul]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Fintype.sum_prod_type]
    _ = ∑ q : (Place × Place) × (Place × Place), ∑ p : Place × Place,
          (f q.1.1 q.1.2 * g q.2.1 q.2.2 *
            placeMulCoeff u q.1.1 q.2.1 p.1 * placeMulCoeff v q.1.2 q.2.2 p.2) •
          (placeBasisForm u 0 p.1 * placeBasisForm v 1 p.2) := Finset.sum_comm
    _ = (∑ a : Place, ∑ b : Place, f a b • (placeBasisForm u 0 a * placeBasisForm v 1 b)) *
        (∑ c : Place, ∑ d : Place, g c d • (placeBasisForm u 0 c * placeBasisForm v 1 d)) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, ← hterm]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          exact (Finset.mul_sum _ _ _).symm

theorem twoPlaceEmbed_ch (u v : K) (e : Entry K) (k : ℕ) :
    twoPlaceEmbed u v (twoPlaceCh e k) = quarticCMCharDeg u v e k := by
  dsimp [twoPlaceEmbed, twoPlaceCh, quarticCMCharDeg, placeTheta₁, placeTheta₂,
    placeWeil₁, placeWeil₂]
  rw [Fin.sum_univ_castSucc (n := 5)]
  have hrow : ∀ i : Fin 5,
      (∑ b : Place,
        (if hi : i.castSucc.val < 5 then
          if hj : b.val < 5 then
            if i.castSucc.val + b.val = k then
              e ⟨i.castSucc.val, hi⟩ ⟨b.val, hj⟩ /
                ((i.castSucc.val.factorial : K) * (b.val.factorial : K))
            else 0
          else if i.castSucc = 0 ∧ k = 2 then 1 else 0
        else if b = 0 ∧ k = 2 then 1 else 0) •
        (placeBasisForm u 0 i.castSucc * placeBasisForm v 1 b)) =
      (∑ j : Fin 5,
        if i.val + j.val = k then
          (e i j / ((i.val.factorial : K) * (j.val.factorial : K))) •
            (placeThetaForm u 0 ^ i.val * placeThetaForm v 1 ^ j.val)
        else 0) +
      (if i = 0 ∧ k = 2 then placeWeilForm v 1 else 0) := by
    intro i
    rw [Fin.sum_univ_castSucc (n := 5)]
    have hi : i.castSucc.val < 5 := i.isLt
    have hlast : ¬ (Fin.last 5).val < 5 := by simp
    rw [dite_eq_left hi, dite_eq_right hlast]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.castSucc.val < 5 := j.isLt
      rw [dite_eq_left hi, dite_eq_left hj]
      dsimp [placeBasisForm]
      rw [ite_eq_left i.isLt, ite_eq_left j.isLt]
      by_cases hsum : i.val + j.val = k <;> simp [hsum]
    · simp only [Fin.castSucc_eq_zero_iff]
      by_cases hik : i = 0 ∧ k = 2
      · rw [ite_eq_left hik, ite_eq_left hik, hik.1]
        simp [placeBasisForm]
      · rw [ite_eq_right hik, ite_eq_right hik, zero_smul]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc (n := 5)]
  have h5_not : ¬ (Fin.last 5).val < 5 := by simp
  simp only [h5_not, ↓reduceDIte]
  have h55 : (if (Fin.last 5 : Place) = 0 ∧ k = 2 then (1 : K) else 0) •
      (placeBasisForm u 0 (Fin.last 5) * placeBasisForm v 1 (Fin.last 5)) = 0 := by
    simp
  rw [h55, add_zero]
  have hw1 : ∑ i : Fin 5,
      (if i = 0 ∧ k = 2 then placeWeilForm v 1 else (0 : DolbeaultCohomology K 8)) =
      if k = 2 then placeWeilForm v 1 else 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw0 : ∑ j : Fin 5,
      (if j.castSucc = (0 : Place) ∧ k = 2 then (1 : K) else 0) •
        (placeBasisForm u 0 (Fin.last 5) * placeBasisForm v 1 j.castSucc) =
      if k = 2 then placeWeilForm u 0 else 0 := by
    rw [Finset.sum_eq_single 0]
    · by_cases hk : k = 2 <;> simp [hk, placeBasisForm]
    · intro j _ hj
      simp [Fin.castSucc_eq_zero_iff, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hw1, hw0]
  by_cases hk : k = 2
  · simp [hk]; abel
  · simp [hk]

end TwoPlaceHomomorphism

section TwoPlaceInjectivity

private def placeLocalToGlobal (off : Fin 2) (l : Fin 8) : Fin 16 :=
  if l.val < 4 then ⟨4 * off.val + l.val, by omega⟩
  else ⟨8 + 4 * off.val + (l.val - 4), by omega⟩

private def isPlaceBit (off : Fin 2) (q : Fin 16) : Bool :=
  (decide (4 * off.val ≤ q.val) && decide (q.val < 4 * off.val + 4)) ||
  (decide (8 + 4 * off.val ≤ q.val) && decide (q.val < 8 + 4 * off.val + 4))

private lemma placeLocalToGlobal_inj (off : Fin 2) :
    Function.Injective (placeLocalToGlobal off) := by
  intro l₁ l₂ h
  revert h
  fin_cases off <;> fin_cases l₁ <;> fin_cases l₂ <;> decide

private lemma isPlaceBit_placeLocalToGlobal (off : Fin 2) (l : Fin 8) :
    isPlaceBit off (placeLocalToGlobal off l) = true := by
  fin_cases off <;> fin_cases l <;> decide

private lemma isPlaceBit_zero_place1 (l : Fin 8) :
    isPlaceBit 0 (placeLocalToGlobal 1 l) = false := by
  fin_cases l <;> decide

private lemma exists_placeLocalToGlobal_of_isPlaceBit (off : Fin 2) (q : Fin 16)
    (hq : isPlaceBit off q = true) : ∃ l : Fin 8, placeLocalToGlobal off l = q := by
  revert hq
  fin_cases off <;> fin_cases q <;> decide

private def clearPlace (off : Fin 2) (m : BitMask 16) : BitMask 16 :=
  fun q => if isPlaceBit off q then false else m q

private def placeMonomial {K : Type*} [CommRing K] (off : Fin 2) (L : List (Fin 8)) :
    DolbeaultCohomology K 8 :=
  (L.map fun l => stdExtGen K 8 (placeLocalToGlobal off l)).prod

private lemma eval_placeMonomial_mismatch {K : Type*} [CommRing K]
    (off : Fin 2) (g : GrassmannSpace K 16)
    (hg : ∀ m : BitMask 16, (∃ l : Fin 8, m (placeLocalToGlobal off l) = true) → g m = 0) :
    ∀ (L : List (Fin 8)) (m : BitMask 16),
      (∃ l : Fin 8, m (placeLocalToGlobal off l) ≠ decide (l ∈ L)) →
      dolbeaultToGrassmannEnd K 8 (placeMonomial off L) g m = 0
  | [], m, ⟨l, hl⟩ => by
      have hm : m (placeLocalToGlobal off l) = true := by
        cases h : m (placeLocalToGlobal off l)
        · simp [h] at hl
        · rfl
      simpa [placeMonomial] using hg m ⟨l, hm⟩
  | l₀ :: Ls, m, ⟨l, hl⟩ => by
      have hprod : placeMonomial (K := K) off (l₀ :: Ls) =
          stdExtGen K 8 (placeLocalToGlobal off l₀) * placeMonomial off Ls := rfl
      rw [hprod, map_mul, Module.End.mul_apply, stdExtGen, dolbeaultToGrassmannEnd_stdVec,
        grassCreate_apply]
      by_cases hm0 : m (placeLocalToGlobal off l₀) = true
      · rw [ite_eq_left hm0]
        let m' := Function.update m (placeLocalToGlobal off l₀) false
        have hmis' : ∃ l' : Fin 8, m' (placeLocalToGlobal off l') ≠ decide (l' ∈ Ls) := by
          by_cases hin : l₀ ∈ Ls
          · refine ⟨l₀, ?_⟩
            dsimp [m']
            rw [Function.update_self]
            simp [hin]
          · have hne : l ≠ l₀ := by
              intro heq; subst heq; simp [hm0] at hl
            refine ⟨l, ?_⟩
            dsimp [m']
            rw [Function.update_of_ne (fun h => hne (placeLocalToGlobal_inj off h))]
            simpa [List.mem_cons, hne] using hl
        rw [eval_placeMonomial_mismatch off g hg Ls m' hmis', mul_zero]
      · rw [ite_eq_right hm0]

private lemma neg_one_pow_unit {K : Type*} [CommRing K] (c : ℕ) :
    (-1 : K) ^ c = 1 ∨ (-1 : K) ^ c = -1 := by
  induction c with
  | zero => exact Or.inl (pow_zero (-1 : K))
  | succ t ih =>
      rcases ih with h | h
      · exact Or.inr (by rw [pow_succ, h]; ring)
      · exact Or.inl (by rw [pow_succ, h]; ring)

private lemma eval_placeMonomial_match {K : Type*} [CommRing K]
    (off : Fin 2) (g : GrassmannSpace K 16) :
    ∀ (L : List (Fin 8)), L.Nodup → ∀ (m : BitMask 16),
      (∀ l : Fin 8, m (placeLocalToGlobal off l) = decide (l ∈ L)) →
      ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
        dolbeaultToGrassmannEnd K 8 (placeMonomial off L) g m = ε * g (clearPlace off m)
  | [], _, m, hmatch => by
      refine ⟨1, Or.inl rfl, ?_⟩
      have hclr : clearPlace off m = m := by
        funext q
        dsimp [clearPlace]
        by_cases hq : isPlaceBit off q = true
        · rw [ite_eq_left hq]
          obtain ⟨l, rfl⟩ := exists_placeLocalToGlobal_of_isPlaceBit off q hq
          simpa using (hmatch l).symm
        · have hqf : isPlaceBit off q = false := Bool.eq_false_iff.mpr hq
          simp [hqf]
      simp [placeMonomial, hclr]
  | l₀ :: Ls, hL, m, hmatch => by
      rcases List.nodup_cons.mp hL with ⟨hl₀, hLs⟩
      have hprod : placeMonomial (K := K) off (l₀ :: Ls) =
          stdExtGen K 8 (placeLocalToGlobal off l₀) * placeMonomial off Ls := rfl
      have hm0 : m (placeLocalToGlobal off l₀) = true := by simpa using hmatch l₀
      let m' := Function.update m (placeLocalToGlobal off l₀) false
      have hmatch' : ∀ l : Fin 8, m' (placeLocalToGlobal off l) = decide (l ∈ Ls) := by
        intro l
        dsimp [m']
        by_cases hll : l = l₀
        · subst hll; rw [Function.update_self]; simp [hl₀]
        · rw [Function.update_of_ne (fun h => hll (placeLocalToGlobal_inj off h))]
          simpa [List.mem_cons, hll] using hmatch l
      have hclr : clearPlace off m' = clearPlace off m := by
        funext q
        dsimp [clearPlace, m']
        by_cases hq : q = placeLocalToGlobal off l₀
        · subst hq; simp [isPlaceBit_placeLocalToGlobal]
        · rw [Function.update_of_ne hq]
      obtain ⟨ε, hε, ih⟩ := eval_placeMonomial_match off g Ls hLs m' hmatch'
      let s : K := (-1 : K) ^ countBelow (placeLocalToGlobal off l₀) m
      have hs : s * ε = 1 ∨ s * ε = -1 := by
        rcases neg_one_pow_unit (K := K) (countBelow (placeLocalToGlobal off l₀) m) with h1 | h1 <;>
          rcases hε with h2 | h2 <;>
          simp only [s, h1, h2]
        · exact Or.inl (by ring)
        · exact Or.inr (by ring)
        · exact Or.inr (by ring)
        · exact Or.inl (by ring)
      refine ⟨s * ε, hs, ?_⟩
      rw [hprod, map_mul, Module.End.mul_apply, stdExtGen, dolbeaultToGrassmannEnd_stdVec,
        grassCreate_apply, ite_eq_left hm0]
      change s * dolbeaultToGrassmannEnd K 8 (placeMonomial off Ls) g m' = _
      rw [ih, hclr, mul_assoc]

private lemma stdExtGen_placeLocal_hol {K : Type*} [CommRing K]
    (off : Fin 2) (r : Fin 4) :
    holGen (K := K) (d := 8) ⟨4 * off.val + r.val, by omega⟩ =
      stdExtGen K 8 (placeLocalToGlobal off ⟨r.val, by omega⟩) := by
  dsimp [holGen, stdExtGen, cotangentStdVec, placeLocalToGlobal]
  have hr4 : r.val < 4 := r.isLt
  have hr8 : 4 * off.val + r.val < 8 := by omega
  simp [hr4, hr8]

private lemma stdExtGen_placeLocal_anti {K : Type*} [CommRing K]
    (off : Fin 2) (r : Fin 4) :
    antiGen (K := K) (d := 8) ⟨4 * off.val + r.val, by omega⟩ =
      stdExtGen K 8 (placeLocalToGlobal off ⟨4 + r.val, by omega⟩) := by
  dsimp [antiGen, stdExtGen, cotangentStdVec, placeLocalToGlobal]
  have hr4 : ¬ (4 + r.val < 4) := by omega
  have hr8 : ¬ (8 + 4 * off.val + r.val < 8) := by omega
  have hsub1 : 4 + r.val - 4 = r.val := by omega
  have hsub2 : 8 + 4 * off.val + r.val - 8 = 4 * off.val + r.val := by omega
  simp [hr4, hsub1, hr8, hsub2]

private lemma placePair_eq_monomial {K : Type*} [CommRing K] (off : Fin 2) (r : Fin 4) :
    placePair (K := K) off r =
      placeMonomial off [⟨r.val, by omega⟩, ⟨4 + r.val, by omega⟩] := by
  dsimp [placePair, placeMonomial]
  rw [stdExtGen_placeLocal_hol, stdExtGen_placeLocal_anti]
  simp [mul_one]

private lemma placeMonomial_append {K : Type*} [CommRing K]
    (off : Fin 2) (L₁ L₂ : List (Fin 8)) :
    placeMonomial (K := K) off L₁ * placeMonomial off L₂ = placeMonomial off (L₁ ++ L₂) := by
  dsimp [placeMonomial]
  rw [List.map_append, List.prod_append]

private lemma placeBasisForm_monomials {K : Type*} [Field K] (u : K) (off : Fin 2) :
    placeBasisForm u off 0 = placeMonomial off [] ∧
    placeBasisForm u off 1 =
      (3 * u) • placeMonomial off [0, 4] + (1 : K) • placeMonomial off [1, 5] +
      (3 * u) • placeMonomial off [2, 6] + (1 : K) • placeMonomial off [3, 7] ∧
    placeBasisForm u off 2 =
      (6 * u) • placeMonomial off [0, 4, 1, 5] +
      (18 * u ^ 2) • placeMonomial off [0, 4, 2, 6] +
      (6 * u) • placeMonomial off [0, 4, 3, 7] +
      (6 * u) • placeMonomial off [1, 5, 2, 6] +
      (2 : K) • placeMonomial off [1, 5, 3, 7] +
      (6 * u) • placeMonomial off [2, 6, 3, 7] ∧
    placeBasisForm u off 3 =
      (54 * u ^ 2) • placeMonomial off [0, 4, 1, 5, 2, 6] +
      (18 * u) • placeMonomial off [0, 4, 1, 5, 3, 7] +
      (54 * u ^ 2) • placeMonomial off [0, 4, 2, 6, 3, 7] +
      (18 * u) • placeMonomial off [1, 5, 2, 6, 3, 7] ∧
    placeBasisForm u off 4 =
      (216 * u ^ 2) • placeMonomial off [0, 1, 2, 3, 4, 5, 6, 7] ∧
    placeBasisForm u off 5 =
      (9 * u ^ 2) • placeMonomial off [1, 2, 4, 6] +
      (9 * u ^ 2) • placeMonomial off [0, 3, 4, 6] +
      (9 * u ^ 2) • placeMonomial off [0, 2, 5, 6] -
      (3 * u)     • placeMonomial off [1, 3, 5, 6] +
      (9 * u ^ 2) • placeMonomial off [0, 2, 4, 7] -
      (3 * u)     • placeMonomial off [1, 3, 4, 7] -
      (3 * u)     • placeMonomial off [1, 2, 5, 7] -
      (3 * u)     • placeMonomial off [0, 3, 5, 7] := by
  have hpow := sq_zero_four_sum_pow (placePair (K := K) off 0) (placePair off 1)
    (placePair off 2) (placePair off 3)
    (placePair_sq_zero off 0) (placePair_sq_zero off 1)
    (placePair_sq_zero off 2) (placePair_sq_zero off 3)
    (placePair_central off 0) (placePair_central off 1) (placePair_central off 2)
    (3 * u) 1 (3 * u) 1
  have hp0 : placePair (K := K) off 0 = placeMonomial off [0, 4] := placePair_eq_monomial off 0
  have hp1 : placePair (K := K) off 1 = placeMonomial off [1, 5] := placePair_eq_monomial off 1
  have hp2 : placePair (K := K) off 2 = placeMonomial off [2, 6] := placePair_eq_monomial off 2
  have hp3 : placePair (K := K) off 3 = placeMonomial off [3, 7] := placePair_eq_monomial off 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [placeBasisForm, placeMonomial]
  · dsimp [placeBasisForm]
    simp only [pow_one, placeThetaForm_eq_pairs, one_smul, hp0, hp1, hp2, hp3]
  · dsimp [placeBasisForm]
    have h2 := hpow.1
    simp only [one_smul] at h2
    rw [← placeThetaForm_eq_pairs] at h2
    rw [h2, hp0, hp1, hp2, hp3]
    simp only [placeMonomial_append, List.cons_append, List.nil_append]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_ <;>
      (congr 1; ring)
  · dsimp [placeBasisForm]
    have h3 := hpow.2.1
    simp only [one_smul] at h3
    rw [← placeThetaForm_eq_pairs] at h3
    rw [h3, hp0, hp1, hp2, hp3]
    simp only [placeMonomial_append, List.cons_append, List.nil_append]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
      (congr 1; ring)
  · dsimp [placeBasisForm]
    have h4 := hpow.2.2.1
    simp only [one_smul] at h4
    rw [← placeThetaForm_eq_pairs, placePair_prod_eq_placeTopForm] at h4
    rw [h4]
    have htop : placeTopForm (K := K) off = placeMonomial off [0, 1, 2, 3, 4, 5, 6, 7] := by
      dsimp [placeTopForm, placeMonomial]
      have ha0 := stdExtGen_placeLocal_hol (K := K) off 0
      have ha1 := stdExtGen_placeLocal_hol (K := K) off 1
      have ha2 := stdExtGen_placeLocal_hol (K := K) off 2
      have ha3 := stdExtGen_placeLocal_hol (K := K) off 3
      have hb0 := stdExtGen_placeLocal_anti (K := K) off 0
      have hb1 := stdExtGen_placeLocal_anti (K := K) off 1
      have hb2 := stdExtGen_placeLocal_anti (K := K) off 2
      have hb3 := stdExtGen_placeLocal_anti (K := K) off 3
      dsimp at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
      rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      simp only [List.map, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    rw [htop]
    congr 1; ring
  · dsimp [placeBasisForm, placeWeilForm]
    have ha0 := stdExtGen_placeLocal_hol (K := K) off 0
    have ha1 := stdExtGen_placeLocal_hol (K := K) off 1
    have ha2 := stdExtGen_placeLocal_hol (K := K) off 2
    have ha3 := stdExtGen_placeLocal_hol (K := K) off 3
    have hb0 := stdExtGen_placeLocal_anti (K := K) off 0
    have hb1 := stdExtGen_placeLocal_anti (K := K) off 1
    have hb2 := stdExtGen_placeLocal_anti (K := K) off 2
    have hb3 := stdExtGen_placeLocal_anti (K := K) off 3
    dsimp at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    dsimp [placeMonomial]
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

private def diagList : Place → List (Fin 8)
  | 0 => []
  | 1 => [1, 5]
  | 2 => [0, 4, 1, 5]
  | 3 => [0, 4, 1, 5, 3, 7]
  | 4 => [0, 1, 2, 3, 4, 5, 6, 7]
  | 5 => [1, 2, 4, 6]

private def diagScalar {K : Type*} [CommRing K] (u : K) : Place → K
  | 0 => 1
  | 1 => 1
  | 2 => 6 * u
  | 3 => 18 * u
  | 4 => 216 * u ^ 2
  | 5 => 9 * u ^ 2

private lemma diagScalar_ne_zero {K : Type*} [Field K] [CharZero K]
    {u : K} (hu : u ≠ 0) (a : Place) : diagScalar u a ≠ 0 := by
  fin_cases a <;> dsimp [diagScalar]
  · norm_num
  · norm_num
  · exact mul_ne_zero (by norm_num) hu
  · exact mul_ne_zero (by norm_num) hu
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)

private lemma eval_placeBasisForm_diag {K : Type*} [Field K]
    (u : K) (off : Fin 2) (g : GrassmannSpace K 16)
    (hg : ∀ m : BitMask 16, (∃ l : Fin 8, m (placeLocalToGlobal off l) = true) → g m = 0)
    (a a' : Place) (m : BitMask 16)
    (hm : ∀ l : Fin 8, m (placeLocalToGlobal off l) = decide (l ∈ diagList a')) :
    if a = a' then
      ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
        dolbeaultToGrassmannEnd K 8 (placeBasisForm u off a) g m =
          (ε * diagScalar u a) * g (clearPlace off m)
    else
      dolbeaultToGrassmannEnd K 8 (placeBasisForm u off a) g m = 0 := by
  have hB := placeBasisForm_monomials u off
  have hmis : ∀ L : List (Fin 8),
      (∃ l : Fin 8, decide (l ∈ diagList a') ≠ decide (l ∈ L)) →
      dolbeaultToGrassmannEnd K 8 (placeMonomial off L) g m = 0 := by
    intro L ⟨l, hl⟩
    apply eval_placeMonomial_mismatch off g hg L m
    exact ⟨l, by rw [hm l]; exact hl⟩
  have hhit : ∀ L : List (Fin 8), L.Nodup → L = diagList a' →
      ∃ ε : K, (ε = 1 ∨ ε = -1) ∧
        dolbeaultToGrassmannEnd K 8 (placeMonomial off L) g m =
          ε * g (clearPlace off m) := by
    intro L hnd hEq
    subst hEq
    exact eval_placeMonomial_match off g _ hnd m hm
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by fin_cases a <;> decide
  have ha'_cases : a' = 0 ∨ a' = 1 ∨ a' = 2 ∨ a' = 3 ∨ a' = 4 ∨ a' = 5 := by fin_cases a' <;> decide
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ha'_cases with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try
      rw [ite_eq_right (by decide)]
      simp only [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2,
        map_add, map_sub, AlgHom.map_smul_of_tower, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      first
      | exact hmis [] ⟨1, by decide⟩
      | ((repeat rw [hmis _ (by decide)]); ring)
  -- Now the 6 diagonal goals a = a':
  · rw [ite_eq_left rfl, hB.1]
    obtain ⟨ε, hε, hE⟩ := hhit [] (by decide) rfl
    exact ⟨ε, hε, by rw [hE]; dsimp [diagScalar]; ring⟩
  · rw [ite_eq_left rfl, hB.2.1]
    simp only [map_add, AlgHom.map_smul_of_tower, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hmis [0, 4] (by decide), hmis [2, 6] (by decide), hmis [3, 7] (by decide)]
    obtain ⟨ε, hε, hE⟩ := hhit [1, 5] (by decide) rfl
    exact ⟨ε, hε, by rw [hE]; dsimp [diagScalar]; ring⟩
  · rw [ite_eq_left rfl, hB.2.2.1]
    simp only [map_add, AlgHom.map_smul_of_tower, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hmis [0, 4, 2, 6] (by decide), hmis [0, 4, 3, 7] (by decide),
        hmis [1, 5, 2, 6] (by decide), hmis [1, 5, 3, 7] (by decide),
        hmis [2, 6, 3, 7] (by decide)]
    obtain ⟨ε, hε, hE⟩ := hhit [0, 4, 1, 5] (by decide) rfl
    exact ⟨ε, hε, by rw [hE]; dsimp [diagScalar]; ring⟩
  · rw [ite_eq_left rfl, hB.2.2.2.1]
    simp only [map_add, AlgHom.map_smul_of_tower, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hmis [0, 4, 1, 5, 2, 6] (by decide), hmis [0, 4, 2, 6, 3, 7] (by decide),
        hmis [1, 5, 2, 6, 3, 7] (by decide)]
    obtain ⟨ε, hε, hE⟩ := hhit [0, 4, 1, 5, 3, 7] (by decide) rfl
    exact ⟨ε, hε, by rw [hE]; dsimp [diagScalar]; ring⟩
  · rw [ite_eq_left rfl, hB.2.2.2.2.1]
    simp only [AlgHom.map_smul_of_tower, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨ε, hε, hE⟩ := hhit [0, 1, 2, 3, 4, 5, 6, 7] (by decide) rfl
    exact ⟨ε, hε, by rw [hE]; dsimp [diagScalar]; ring⟩
  · rw [ite_eq_left rfl, hB.2.2.2.2.2]
    simp only [map_add, map_sub, AlgHom.map_smul_of_tower, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [hmis [0, 3, 4, 6] (by decide), hmis [0, 2, 5, 6] (by decide),
        hmis [1, 3, 5, 6] (by decide), hmis [0, 2, 4, 7] (by decide),
        hmis [1, 3, 4, 7] (by decide), hmis [1, 2, 5, 7] (by decide),
        hmis [0, 3, 5, 7] (by decide)]
    obtain ⟨ε, hε, hE⟩ := hhit [1, 2, 4, 6] (by decide) rfl
    exact ⟨ε, hε, by rw [hE]; dsimp [diagScalar]; ring⟩

private lemma toGrassmann_place1_vanish_on_place0 {K : Type*} [Field K]
    (v : K) (b : Place) (m : BitMask 16)
    (hm : ∃ l : Fin 8, m (placeLocalToGlobal 0 l) = true) :
    toGrassmann K 8 (placeBasisForm v 1 b) m = 0 := by
  have hmono : ∀ (L : List (Fin 8)) (m' : BitMask 16),
      (∃ l : Fin 8, m' (placeLocalToGlobal 0 l) = true) →
      dolbeaultToGrassmannEnd K 8 (placeMonomial 1 L)
        (grassBasis K (emptyMask 16)) m' = 0 := by
    intro L
    induction L with
    | nil =>
        intro m' ⟨l, hl⟩
        have hne : m' ≠ emptyMask 16 := by
          intro h; rw [h] at hl; simp [emptyMask] at hl
        simp [placeMonomial, grassBasis, hne]
    | cons l₁ Ls ih =>
        intro m' ⟨l, hl⟩
        have hprod : placeMonomial (K := K) 1 (l₁ :: Ls) =
            stdExtGen K 8 (placeLocalToGlobal 1 l₁) * placeMonomial 1 Ls := rfl
        rw [hprod, map_mul, Module.End.mul_apply, stdExtGen, dolbeaultToGrassmannEnd_stdVec,
          grassCreate_apply]
        split_ifs with hm1
        · have hne : placeLocalToGlobal 0 l ≠ placeLocalToGlobal 1 l₁ := by
            intro h
            have h0 := isPlaceBit_placeLocalToGlobal 0 l
            rw [h, isPlaceBit_zero_place1] at h0
            contradiction
          have hl' : Function.update m' (placeLocalToGlobal 1 l₁) false
              (placeLocalToGlobal 0 l) = true := by
            rwa [Function.update_of_ne hne]
          rw [ih _ ⟨l, hl'⟩, mul_zero]
        · rfl
  have hB := placeBasisForm_monomials v 1
  change dolbeaultToGrassmannEnd K 8 (placeBasisForm v 1 b) (grassBasis K (emptyMask 16)) m = 0
  have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by fin_cases b <;> decide
  rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hB.1]; exact hmono _ m hm
  · rw [hB.2.1]
    simp only [map_add, AlgHom.map_smul_of_tower, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmono _ m hm, mul_zero, add_zero]
  · rw [hB.2.2.1]
    simp only [map_add, AlgHom.map_smul_of_tower, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmono _ m hm, mul_zero, add_zero]
  · rw [hB.2.2.2.1]
    simp only [map_add, AlgHom.map_smul_of_tower, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmono _ m hm, mul_zero, add_zero]
  · rw [hB.2.2.2.2.1]
    simp only [AlgHom.map_smul_of_tower, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      hmono _ m hm, mul_zero]
  · rw [hB.2.2.2.2.2]
    simp only [map_add, map_sub, AlgHom.map_smul_of_tower, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hmono _ m hm, mul_zero, add_zero, sub_zero]

private def twoPlaceTestMask (a' b' : Place) : BitMask 16 :=
  fun q =>
    if isPlaceBit 0 q then decide (q ∈ (diagList a').map (placeLocalToGlobal 0))
    else decide (q ∈ (diagList b').map (placeLocalToGlobal 1))

private lemma twoPlaceTestMask_place0 (a' b' : Place) (l : Fin 8) :
    twoPlaceTestMask a' b' (placeLocalToGlobal 0 l) = decide (l ∈ diagList a') := by
  revert l a' b'; decide

private lemma clearPlace0_twoPlaceTestMask (a' b' : Place) :
    clearPlace 0 (twoPlaceTestMask a' b') = twoPlaceTestMask 0 b' := by
  funext q; revert q a' b'; decide

private lemma twoPlaceTestMask_place1 (b' : Place) (l : Fin 8) :
    twoPlaceTestMask 0 b' (placeLocalToGlobal 1 l) = decide (l ∈ diagList b') := by
  revert l b'; decide

private lemma clearPlace1_twoPlaceTestMask (b' : Place) :
    clearPlace 1 (twoPlaceTestMask 0 b') = emptyMask 16 := by
  funext q; revert q b'; decide

/-- `twoPlaceEmbed u v` is injective over any characteristic-zero field whenever `u ≠ 0` and
`v ≠ 0`. -/
theorem twoPlaceEmbed_injective {K : Type*} [Field K] [CharZero K]
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    Function.Injective (twoPlaceEmbed u v) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  funext a' b'
  have heval := congrFun (congrArg (toGrassmann K 8) hf) (twoPlaceTestMask a' b')
  rw [map_zero, Pi.zero_apply] at heval
  dsimp [twoPlaceEmbed] at heval
  simp only [map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
  have hg1_empty : ∀ m : BitMask 16,
      (∃ l : Fin 8, m (placeLocalToGlobal 1 l) = true) →
      grassBasis K (emptyMask 16) m = 0 := by
    intro m ⟨l, hl⟩
    have hne : m ≠ emptyMask 16 := fun h => by rw [h] at hl; simp [emptyMask] at hl
    simp [grassBasis, hne]
  -- Evaluate each (a, b) term at twoPlaceTestMask a' b'
  have hterm0 : ∀ a b : Place, (a ≠ a' ∨ b ≠ b') →
      toGrassmann K 8 (placeBasisForm u 0 a * placeBasisForm v 1 b)
        (twoPlaceTestMask a' b') = 0 := by
    intro a b hab
    rw [toGrassmann_mul]
    have h0 := eval_placeBasisForm_diag u 0 (toGrassmann K 8 (placeBasisForm v 1 b))
      (toGrassmann_place1_vanish_on_place0 v b) a a' (twoPlaceTestMask a' b')
      (twoPlaceTestMask_place0 a' b')
    by_cases ha : a = a'
    · rw [ite_eq_left ha] at h0
      obtain ⟨ε₀, _, hE₀⟩ := h0
      have hb : b ≠ b' := hab.resolve_left (not_not.mpr ha)
      rw [hE₀, clearPlace0_twoPlaceTestMask]
      have h1 := eval_placeBasisForm_diag v 1 (grassBasis K (emptyMask 16))
        hg1_empty b b' (twoPlaceTestMask 0 b') (twoPlaceTestMask_place1 b')
      rw [ite_eq_right hb] at h1
      change (ε₀ * diagScalar u a) *
        dolbeaultToGrassmannEnd K 8 (placeBasisForm v 1 b)
          (grassBasis K (emptyMask 16)) (twoPlaceTestMask 0 b') = 0
      rw [h1, mul_zero]
    · rwa [ite_eq_right ha] at h0
  rw [Finset.sum_eq_single a'] at heval
  · rw [Finset.sum_eq_single b'] at heval
    · rw [toGrassmann_mul] at heval
      have h0 := eval_placeBasisForm_diag u 0 (toGrassmann K 8 (placeBasisForm v 1 b'))
        (toGrassmann_place1_vanish_on_place0 v b') a' a' (twoPlaceTestMask a' b')
        (twoPlaceTestMask_place0 a' b')
      rw [ite_eq_left rfl] at h0
      obtain ⟨ε₀, hε₀, hE₀⟩ := h0
      have h1 := eval_placeBasisForm_diag v 1 (grassBasis K (emptyMask 16))
        hg1_empty b' b' (twoPlaceTestMask 0 b') (twoPlaceTestMask_place1 b')
      rw [ite_eq_left rfl] at h1
      obtain ⟨ε₁, hε₁, hE₁⟩ := h1
      rw [hE₀, clearPlace0_twoPlaceTestMask] at heval
      change f a' b' * ((ε₀ * diagScalar u a') *
        dolbeaultToGrassmannEnd K 8 (placeBasisForm v 1 b')
          (grassBasis K (emptyMask 16)) (twoPlaceTestMask 0 b')) = 0 at heval
      rw [hE₁, clearPlace1_twoPlaceTestMask] at heval
      simp only [grassBasis, ↓reduceIte, mul_one] at heval
      have hε0_ne : ε₀ ≠ 0 := by rcases hε₀ with rfl | rfl <;> norm_num
      have hε1_ne : ε₁ ≠ 0 := by rcases hε₁ with rfl | rfl <;> norm_num
      have hc_ne : (ε₀ * diagScalar u a') * (ε₁ * diagScalar v b') ≠ 0 :=
        mul_ne_zero (mul_ne_zero hε0_ne (diagScalar_ne_zero hu a'))
          (mul_ne_zero hε1_ne (diagScalar_ne_zero hv b'))
      exact (mul_eq_zero.mp heval).resolve_right hc_ne
    · intro b _ hb
      rw [hterm0 a' b (Or.inr hb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hterm0 a b (Or.inl ha), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end TwoPlaceInjectivity

section TwoPlaceChernPullback

variable {K : Type*} [Field K] [CharZero K]

/-- Uniqueness of Newton's Chern-class recursion in any characteristic-zero `K`-algebra. -/
theorem isChernSeriesThrough_unique
    {A : Type*} [Ring A] [Algebra K A] {N : ℕ} {γ_deg c₁ c₂ : ℕ → A}
    (h₁ : IsChernSeriesThrough K N γ_deg c₁)
    (h₂ : IsChernSeriesThrough K N γ_deg c₂) :
    ∀ k ≤ N, c₁ k = c₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hkN
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [h₁.1, h₂.1]
      · have hEq1 := h₁.2 k hkpos hkN
        have hEq2 := h₂.2 k hkpos hkN
        have hsum : ∑ i ∈ Finset.range k,
              ((-1 : K) ^ i * ((i + 1).factorial : K)) • (γ_deg (i + 1) * c₁ (k - 1 - i)) =
            ∑ i ∈ Finset.range k,
              ((-1 : K) ^ i * ((i + 1).factorial : K)) • (γ_deg (i + 1) * c₂ (k - 1 - i)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [ih (k - 1 - i) (by omega) (by omega)]
        rw [hsum, ← hEq2] at hEq1
        have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h := congrArg ((k : K)⁻¹ • ·) hEq1
        simpa [smul_smul, inv_mul_cancel₀ hk_ne] using h

/-- Explicit recursive Newton Chern series in `TwoPlaceCoh K` determined by `twoPlaceCh e`. -/
def twoPlaceChernSeries (u v : K) (e : Entry K) : ℕ → TwoPlaceCoh K
  | 0 => twoPlaceUnit
  | k + 1 =>
      ((k + 1 : K)⁻¹) • ∑ i ∈ Finset.range (k + 1),
        ((-1 : K) ^ i * ((i + 1).factorial : K)) •
          twoPlaceCup u v (twoPlaceCh e (i + 1)) (twoPlaceChernSeries u v e (k - i))

theorem twoPlaceEmbed_twoPlaceChernSeries_isChern
    (u v : K) (e : Entry K) (N : ℕ) :
    IsChernSeriesThrough K N (quarticCMCharDeg u v e)
      (fun k => twoPlaceEmbed u v (twoPlaceChernSeries u v e k)) := by
  refine ⟨by dsimp only; rw [twoPlaceChernSeries.eq_def]; exact twoPlaceEmbed_unit u v, ?_⟩
  intro k hk1 _
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨t, rfl⟩
  dsimp only
  rw [twoPlaceChernSeries.eq_def]
  dsimp only
  rw [LinearMap.map_smul, smul_smul]
  have ht_ne : ((t + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((t : K) + 1) = ((t + 1 : ℕ) : K) := by push_cast; ring
  rw [hcast, mul_inv_cancel₀ ht_ne, one_smul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, twoPlaceEmbed_cup, twoPlaceEmbed_ch]
  have hsub : t + 1 - 1 - i = t - i := by omega
  rw [hsub]

theorem twoPlace_hasChernMinor_iff
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (e : Entry K)
    {N : ℕ} {c : ℕ → DolbeaultCohomology K 8}
    (hc : IsChernSeriesThrough K N (quarticCMCharDeg u v e) c)
    {i j : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) (hj1 : j + 1 ≤ N) :
    HasChernMinor c i j ↔
      twoPlaceCup u v (twoPlaceChernSeries u v e i) (twoPlaceChernSeries u v e j) =
        twoPlaceCup u v (twoPlaceChernSeries u v e (i - 1))
          (twoPlaceChernSeries u v e (j + 1)) := by
  have huniq := isChernSeriesThrough_unique hc
    (twoPlaceEmbed_twoPlaceChernSeries_isChern u v e N)
  dsimp [HasChernMinor]
  rw [huniq i hiN, huniq j (by omega), huniq (i - 1) (by omega), huniq (j + 1) hj1,
    ← twoPlaceEmbed_cup, ← twoPlaceEmbed_cup]
  exact (twoPlaceEmbed_injective hu hv).eq_iff

end TwoPlaceChernPullback

section FastTwoPlaceCup

/-- Sparse single-place convolution matching the nonzero entries of `placeMulCoeff u`. -/
def placeConvolve {K : Type*} [CommRing K] (u : K) (F : Place → Place → K) : Place → K
  | 0 => F 0 0
  | 1 => F 0 1 + F 1 0
  | 2 => F 0 2 + F 1 1 + F 2 0
  | 3 => F 0 3 + F 1 2 + F 2 1 + F 3 0
  | 4 => F 0 4 + F 1 3 + F 2 2 + F 3 1 + F 4 0 + F 5 5 * u
  | 5 => F 0 5 + F 5 0

/-- Factored sparse formula for `twoPlaceCup u v f g i j` (evaluating at most `36` nonzero
pairs instead of `1296`). -/
def twoPlaceCupFast {K : Type*} [CommRing K] (u v : K) (f g : TwoPlaceCoh K) : TwoPlaceCoh K :=
  fun i j => placeConvolve u (fun a c => placeConvolve v (fun b d => f a b * g c d) j) i

lemma placeConvolve_eq {K : Type*} [Field K] (u : K) (F : Place → Place → K) (i : Place) :
    (∑ a : Place, ∑ c : Place, F a c * placeMulCoeff u a c i) = placeConvolve u F i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    dsimp [placeMulCoeff, placeConvolve]
    ring

theorem twoPlaceCup_eq_fast {K : Type*} [Field K] (u v : K) (f g : TwoPlaceCoh K) :
    twoPlaceCup u v f g = twoPlaceCupFast u v f g := by
  funext i j
  dsimp [twoPlaceCup, twoPlaceCupFast]
  calc ∑ a : Place, ∑ b : Place, ∑ c : Place, ∑ d : Place,
          f a b * g c d * placeMulCoeff u a c i * placeMulCoeff v b d j
      = ∑ a : Place, ∑ c : Place,
          (∑ b : Place, ∑ d : Place, (f a b * g c d) * placeMulCoeff v b d j) *
            placeMulCoeff u a c i := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
    _ = placeConvolve u (fun a c => placeConvolve v (fun b d => f a b * g c d) j) i := by
        simp_rw [placeConvolve_eq v _ j]
        exact placeConvolve_eq u _ i

end FastTwoPlaceCup

end TruthMines.QuarticCMHochschildRank
