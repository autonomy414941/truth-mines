module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TruthMines.Results.QuinticDelPezzoManin.CuspTruncation

/-!
# Möbius Inversion, Sublattice Tile Homothety, and Local Sieve Completion

This module performs the fiberwise Möbius sieve and 3D congruence-sublattice volume approximation
for `goodChamberPoints d B k` (`CuspTruncation.lean`) fibered over the shaved outer exceptional
polytope `IsOuterPolytope B (shaveT3 B)`:

1. **Fiberwise parameterization (`card_goodChamberPoints_eq_sum_goodFiber`)**:
   Establishes redundancy of `gcd(|s₁|, w₁) = gcd(|s₂|, w₂) = 1` once `gcd(|s₀|, w₀) = 1` holds on
   the congruence fiber, together with automatic coprimality `gcd(u₀, |m₀|) = 1` once
   `gcd(|s₁|, u₀) = 1` holds, expressing `#(goodChamberPoints d B k)` as a sum over
   `outerPolytopeFinset B (shaveT3 B)` of `#(goodFiber d B k w₁ w₂ m₀)`.
2. **Primary and secondary Möbius truncations (`abs_goodFiber_sub_k0_sieve_le`,
   `abs_k0_sieve_sub_k0_a1_a2_sieve_le`)**:
   Truncates `k₀ ∣ gcd(|s₀|, w₀)` at `T₀ = sieveT0 B` using the `(d₁, d₂, g₀')` Plücker
   divide-down injection into `card_torsor_div_le`, and truncates `a₁ ∣ gcd(|s₁|, u₀)`,
   `a₂ ∣ gcd(|s₂|, u₀)` at `T₁ₐ = sieveT1a B`, `T₁ᵦ = sieveT1b B` with `O_d(B)` error.
3. **Iterated 1D `OrdConnected` lattice-to-cone comparison and local sieve completion**:
   Replaces the discrete `(u₀, s₁, s₂)` congruence count on `Cone3DGood` by
   `(1 / 3) · τ_∞(S_d) · baseSieveConst d · B · ∑ normSieveWeight d w₁ w₂ M₀ / (w₁ w₂ M₀)`.
-/

open Finset Real ArithmeticFunction MeasureTheory
open scoped Classical ArithmeticFunction.Moebius ENNReal

@[expose] public section

noncomputable section

namespace QuinticDelPezzoManin

/-! ### Secondary Sieve Cutoffs and Basic Cutoff Bounds -/

/-- Secondary Möbius cutoff `T₁ₐ(B) = T₁(B) · T₀(B)² ≈ (log B)^2800` for `gcd(|s₁|, u₀) = 1`. -/
def sieveT1a (B : ℝ) : ℕ := sieveT1 B * (sieveT0 B) ^ 2

/-- Secondary Möbius cutoff `T₁ᵦ(B) = T₁(B)² · T₀(B)^4 ≈ (log B)^5600` for `gcd(|s₂|, u₀) = 1`. -/
def sieveT1b (B : ℝ) : ℕ := (sieveT1 B) ^ 2 * (sieveT0 B) ^ 4

/-- Auxiliary Möbius cutoff `T₁c(B) = T₁(B)^4 · T₀(B) ≈ (log B)^8400` for `gcd(u₀, |m₀|) = 1`. -/
def sieveT1c (B : ℝ) : ℕ := (sieveT1 B) ^ 4 * sieveT0 B

lemma cutoff_bounds_of_ge_sixteen {B : ℝ} (hB : 16 ≤ B) :
    let L := Real.log B
    2 < L ∧
    1 ≤ cuspW B ∧ 1 ≤ sliverT2 B ∧ sliverT2 B < shaveT3 B ∧ 1 ≤ shaveT3 B ∧
    (shaveT3 B) ^ (1 / 3 : ℝ) = L ^ (20000 : ℕ) ∧
    1 ≤ sieveT0 B ∧ L ^ (400 : ℕ) / 2 ≤ (sieveT0 B : ℝ) ∧ (sieveT0 B : ℝ) ≤ L ^ (400 : ℕ) ∧
    1 ≤ sieveT1 B ∧ L ^ (2000 : ℕ) / 2 ≤ (sieveT1 B : ℝ) ∧ (sieveT1 B : ℝ) ≤ L ^ (2000 : ℕ) ∧
    1 ≤ sieveT1a B ∧ L ^ (2800 : ℕ) / 8 ≤ (sieveT1a B : ℝ) ∧ (sieveT1a B : ℝ) ≤ L ^ (2800 : ℕ) ∧
    1 ≤ sieveT1b B ∧ L ^ (5600 : ℕ) / 64 ≤ (sieveT1b B : ℝ) ∧ (sieveT1b B : ℝ) ≤ L ^ (5600 : ℕ) ∧
    1 ≤ sieveT1c B ∧ L ^ (8400 : ℕ) / 32 ≤ (sieveT1c B : ℝ) ∧ (sieveT1c B : ℝ) ≤ L ^ (8400 : ℕ) := by
  have hlog := log_bounds_of_ge_sixteen hB
  have hL2 : 2 < Real.log B := hlog.2.1
  have hL_pos : 0 < Real.log B := by linarith
  have h400_ge2 : (2 : ℝ) ≤ (Real.log B) ^ (400 : ℕ) :=
    le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      (pow_le_pow_left₀ zero_le_two hL2.le 400)
  have h2000_ge2 : (2 : ℝ) ≤ (Real.log B) ^ (2000 : ℕ) :=
    le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      (pow_le_pow_left₀ zero_le_two hL2.le 2000)
  have hW : 1 ≤ cuspW B := by unfold cuspW; linarith
  have hT2 : 1 ≤ sliverT2 B := by unfold sliverT2; linarith
  have hT2_lt_T3 : sliverT2 B < shaveT3 B := by
    unfold sliverT2 shaveT3
    exact pow_lt_pow_right₀ (by linarith : 1 < Real.log B) (by omega)
  have hT3 : 1 ≤ shaveT3 B := by linarith
  have hT3_rpow : (shaveT3 B) ^ (1 / 3 : ℝ) = (Real.log B) ^ (20000 : ℕ) := by
    unfold shaveT3
    rw [← Real.rpow_natCast (Real.log B) 60000, ← Real.rpow_mul hL_pos.le]
    have hexp : ((60000 : ℕ) : ℝ) * (1 / 3 : ℝ) = ((20000 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  have hT0_pos : 1 ≤ sieveT0 B := by
    unfold sieveT0
    exact Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Real.log B) ^ (400 : ℕ)))
  have hT0_hi : (sieveT0 B : ℝ) ≤ (Real.log B) ^ (400 : ℕ) :=
    Nat.floor_le (by positivity)
  have hT0_lo : (Real.log B) ^ (400 : ℕ) / 2 ≤ (sieveT0 B : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log B) ^ (400 : ℕ))
    change (Real.log B) ^ (400 : ℕ) / 2 ≤ (⌊(Real.log B) ^ (400 : ℕ)⌋₊ : ℝ)
    linarith
  have hT1_pos : 1 ≤ sieveT1 B := by
    unfold sieveT1
    exact Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Real.log B) ^ (2000 : ℕ)))
  have hT1_hi : (sieveT1 B : ℝ) ≤ (Real.log B) ^ (2000 : ℕ) :=
    Nat.floor_le (by positivity)
  have hT1_lo : (Real.log B) ^ (2000 : ℕ) / 2 ≤ (sieveT1 B : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log B) ^ (2000 : ℕ))
    change (Real.log B) ^ (2000 : ℕ) / 2 ≤ (⌊(Real.log B) ^ (2000 : ℕ)⌋₊ : ℝ)
    linarith
  have hT1a_pos : 1 ≤ sieveT1a B := by
    unfold sieveT1a; exact Nat.mul_pos hT1_pos (Nat.pow_pos hT0_pos)
  have hT1a_lo : (Real.log B) ^ (2800 : ℕ) / 8 ≤ (sieveT1a B : ℝ) := by
    unfold sieveT1a; push_cast
    calc (Real.log B) ^ (2800 : ℕ) / 8
        = ((Real.log B) ^ (2000 : ℕ) / 2) * ((Real.log B) ^ (400 : ℕ) / 2) ^ 2 := by ring
      _ ≤ (sieveT1 B : ℝ) * (sieveT0 B : ℝ) ^ 2 :=
          mul_le_mul hT1_lo (pow_le_pow_left₀ (by positivity) hT0_lo 2) (by positivity) (by positivity)
  have hT1a_hi : (sieveT1a B : ℝ) ≤ (Real.log B) ^ (2800 : ℕ) := by
    unfold sieveT1a; push_cast
    calc (sieveT1 B : ℝ) * (sieveT0 B : ℝ) ^ 2
        ≤ (Real.log B) ^ (2000 : ℕ) * ((Real.log B) ^ (400 : ℕ)) ^ 2 :=
          mul_le_mul hT1_hi (pow_le_pow_left₀ (by positivity) hT0_hi 2) (by positivity) (by positivity)
      _ = (Real.log B) ^ (2800 : ℕ) := by ring
  have hT1b_pos : 1 ≤ sieveT1b B := by
    unfold sieveT1b; exact Nat.mul_pos (Nat.pow_pos hT1_pos) (Nat.pow_pos hT0_pos)
  have hT1b_lo : (Real.log B) ^ (5600 : ℕ) / 64 ≤ (sieveT1b B : ℝ) := by
    unfold sieveT1b; push_cast
    calc (Real.log B) ^ (5600 : ℕ) / 64
        = ((Real.log B) ^ (2000 : ℕ) / 2) ^ 2 * ((Real.log B) ^ (400 : ℕ) / 2) ^ 4 := by ring
      _ ≤ (sieveT1 B : ℝ) ^ 2 * (sieveT0 B : ℝ) ^ 4 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hT1_lo 2)
            (pow_le_pow_left₀ (by positivity) hT0_lo 4) (by positivity) (by positivity)
  have hT1b_hi : (sieveT1b B : ℝ) ≤ (Real.log B) ^ (5600 : ℕ) := by
    unfold sieveT1b; push_cast
    calc (sieveT1 B : ℝ) ^ 2 * (sieveT0 B : ℝ) ^ 4
        ≤ ((Real.log B) ^ (2000 : ℕ)) ^ 2 * ((Real.log B) ^ (400 : ℕ)) ^ 4 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hT1_hi 2)
            (pow_le_pow_left₀ (by positivity) hT0_hi 4) (by positivity) (by positivity)
      _ = (Real.log B) ^ (5600 : ℕ) := by ring
  have hT1c_pos : 1 ≤ sieveT1c B := by
    unfold sieveT1c; exact Nat.mul_pos (Nat.pow_pos hT1_pos) hT0_pos
  have hT1c_lo : (Real.log B) ^ (8400 : ℕ) / 32 ≤ (sieveT1c B : ℝ) := by
    unfold sieveT1c; push_cast
    calc (Real.log B) ^ (8400 : ℕ) / 32
        = ((Real.log B) ^ (2000 : ℕ) / 2) ^ 4 * ((Real.log B) ^ (400 : ℕ) / 2) := by ring
      _ ≤ (sieveT1 B : ℝ) ^ 4 * (sieveT0 B : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hT1_lo 4) hT0_lo (by positivity) (by positivity)
  have hT1c_hi : (sieveT1c B : ℝ) ≤ (Real.log B) ^ (8400 : ℕ) := by
    unfold sieveT1c; push_cast
    calc (sieveT1 B : ℝ) ^ 4 * (sieveT0 B : ℝ)
        ≤ ((Real.log B) ^ (2000 : ℕ)) ^ 4 * (Real.log B) ^ (400 : ℕ) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hT1_hi 4) hT0_hi (by positivity) (by positivity)
      _ = (Real.log B) ^ (8400 : ℕ) := by ring
  exact ⟨hL2, hW, hT2, hT2_lt_T3, hT3, hT3_rpow,
    hT0_pos, hT0_lo, hT0_hi, hT1_pos, hT1_lo, hT1_hi,
    hT1a_pos, hT1a_lo, hT1a_hi, hT1b_pos, hT1b_lo, hT1b_hi,
    hT1c_pos, hT1c_lo, hT1c_hi⟩

/-! ### Finite Outer Polytope Enumeration and Scale Lower Bounds -/

/-- Finite outer-triple `Finset` realizing `IsOuterPolytope B T3`. -/
def outerPolytopeFinset (B T3 : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  let N : ℤ := ⌊B⌋
  (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc (-N) N)).filter
    fun o => IsOuterPolytope B T3 o.1 o.2.1 o.2.2

/-- Unsigned positive outer-triple polytope `Finset` for `(w₁, w₂, M₀) ∈ ℕ³`. -/
def outerNatPolytope (B T3 : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  let N : ℕ := ⌊B⌋₊
  (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter fun t =>
    T3 * (t.1 : ℝ) ^ 2 * (t.2.1 : ℝ) ^ 2 ≤ B * (t.2.2 : ℝ) ∧
    T3 * (t.1 : ℝ) ^ 2 * (t.2.2 : ℝ) ^ 2 ≤ B * (t.2.1 : ℝ) ∧
    T3 * (t.2.1 : ℝ) ^ 2 * (t.2.2 : ℝ) ^ 2 ≤ B * (t.1 : ℝ)

lemma outerPolytope_coord_bounds {B T3 : ℝ} (hB : 1 ≤ B) (hT3 : 1 ≤ T3)
    {w1 w2 m0 : ℤ} (ho : IsOuterPolytope B T3 w1 w2 m0) :
    1 ≤ w1 ∧ w1 ≤ ⌊B⌋ ∧ 1 ≤ w2 ∧ w2 ≤ ⌊B⌋ ∧ -⌊B⌋ ≤ m0 ∧ m0 ≤ ⌊B⌋ := by
  rcases ho with ⟨⟨hw1, hw2, hm0, _, _⟩, _, h2, h3⟩
  have hw1_r : (1 : ℝ) ≤ (w1 : ℝ) := by exact_mod_cast hw1
  have hw2_r : (1 : ℝ) ≤ (w2 : ℝ) := by exact_mod_cast hw2
  have hm0_ge1 : (1 : ℝ) ≤ |(m0 : ℝ)| := by
    have : 1 ≤ m0.natAbs := Int.natAbs_pos.mpr hm0
    have hcast : ((m0.natAbs : ℕ) : ℝ) = |(m0 : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← hcast]; exact_mod_cast this
  have hm0_sq_ge1 : (1 : ℝ) ≤ (m0 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith
  have hw_le_B : (w1 : ℝ) ≤ B ∧ (w2 : ℝ) ≤ B := by
    rcases le_total (w1 : ℝ) (w2 : ℝ) with hle | hle
    · have hw2_sq : (w2 : ℝ) ^ 2 ≤ B * (w2 : ℝ) := by
        calc (w2 : ℝ) ^ 2 = 1 * (w2 : ℝ) ^ 2 * 1 := by ring
          _ ≤ T3 * (w2 : ℝ) ^ 2 * (m0 : ℝ) ^ 2 := by
              have : 1 * (w2 : ℝ) ^ 2 ≤ T3 * (w2 : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hT3 (sq_nonneg _)
              exact mul_le_mul this hm0_sq_ge1 zero_le_one (by positivity)
          _ ≤ B * (w1 : ℝ) := h3
          _ ≤ B * (w2 : ℝ) := mul_le_mul_of_nonneg_left hle (by positivity)
      have hw2_B : (w2 : ℝ) ≤ B := by nlinarith
      exact ⟨le_trans hle hw2_B, hw2_B⟩
    · have hw1_sq : (w1 : ℝ) ^ 2 ≤ B * (w1 : ℝ) := by
        calc (w1 : ℝ) ^ 2 = 1 * (w1 : ℝ) ^ 2 * 1 := by ring
          _ ≤ T3 * (w1 : ℝ) ^ 2 * (m0 : ℝ) ^ 2 := by
              have : 1 * (w1 : ℝ) ^ 2 ≤ T3 * (w1 : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right hT3 (sq_nonneg _)
              exact mul_le_mul this hm0_sq_ge1 zero_le_one (by positivity)
          _ ≤ B * (w2 : ℝ) := h2
          _ ≤ B * (w1 : ℝ) := mul_le_mul_of_nonneg_left hle (by positivity)
      have hw1_B : (w1 : ℝ) ≤ B := by nlinarith
      exact ⟨hw1_B, le_trans hle hw1_B⟩
  have hm0_abs_B : |(m0 : ℝ)| ≤ B := by
    have hsq : |(m0 : ℝ)| ^ 2 ≤ B ^ 2 := by
      rw [sq_abs]
      calc (m0 : ℝ) ^ 2 = 1 * 1 * (m0 : ℝ) ^ 2 := by ring
        _ ≤ T3 * (w1 : ℝ) ^ 2 * (m0 : ℝ) ^ 2 := by
            have : 1 * 1 ≤ T3 * (w1 : ℝ) ^ 2 :=
              mul_le_mul hT3 (by nlinarith) zero_le_one (by positivity)
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ ≤ B * (w2 : ℝ) := h2
        _ ≤ B ^ 2 := by nlinarith [hw_le_B.2]
    nlinarith [abs_nonneg (m0 : ℝ)]
  have hw1_fl : w1 ≤ ⌊B⌋ := Int.le_floor.mpr hw_le_B.1
  have hw2_fl : w2 ≤ ⌊B⌋ := Int.le_floor.mpr hw_le_B.2
  have hm0_hi : m0 ≤ ⌊B⌋ := Int.le_floor.mpr ((abs_le.mp hm0_abs_B).2)
  have hm0_lo : -⌊B⌋ ≤ m0 := by
    have : -(m0 : ℝ) ≤ B := by linarith [(abs_le.mp hm0_abs_B).1]
    have : -m0 ≤ ⌊B⌋ := Int.le_floor.mpr (by exact_mod_cast this)
    omega
  exact ⟨hw1, hw1_fl, hw2, hw2_fl, hm0_lo, hm0_hi⟩

lemma mem_outerPolytopeFinset {B T3 : ℝ} (hB : 1 ≤ B) (hT3 : 1 ≤ T3)
    {o : ℤ × ℤ × ℤ} :
    o ∈ outerPolytopeFinset B T3 ↔ IsOuterPolytope B T3 o.1 o.2.1 o.2.2 := by
  unfold outerPolytopeFinset
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun ho => ⟨?_, ho⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := outerPolytope_coord_bounds hB hT3 ho
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩

lemma scaleA_bounds_of_isOuterPolytope {B T3 : ℝ} (hB : 0 < B) (hT3 : 0 < T3)
    {w1 w2 m0 : ℤ} (ho : IsOuterPolytope B T3 w1 w2 m0) :
    T3 ^ (1 / 3 : ℝ) ≤ scaleA B w1 w2 m0 ∧
    T3 ^ (1 / 3 : ℝ) * |(m0 : ℝ)| ≤ scaleA B w1 w2 m0 * (w1 : ℝ) ∧
    T3 ^ (1 / 3 : ℝ) * |(m0 : ℝ)| ≤ scaleA B w1 w2 m0 * (w2 : ℝ) := by
  rcases ho with ⟨⟨hw1, hw2, hm0, _, _⟩, h1, h2, h3⟩
  set A := scaleA B w1 w2 m0
  have hA_pos : 0 < A := scaleA_pos hB hw1 hw2 hm0
  have hA3 : A ^ 3 = B * |(m0 : ℝ)| / ((w1 : ℝ) ^ 2 * (w2 : ℝ) ^ 2) :=
    scaleA_cube hB.le hw1 hw2
  have hw1_r : (0 : ℝ) < (w1 : ℝ) := Int.cast_pos.mpr hw1
  have hw2_r : (0 : ℝ) < (w2 : ℝ) := Int.cast_pos.mpr hw2
  have hm0_r : (0 : ℝ) < |(m0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm0)
  have hT3_cube : (T3 ^ (1 / 3 : ℝ)) ^ 3 = T3 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hT3.le]; norm_num
  have hcube_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 3 ≤ y ^ 3 → x ≤ y := fun hx hy hxy =>
    (pow_le_pow_iff_left₀ hx hy (by norm_num : 3 ≠ 0)).mp hxy
  refine ⟨hcube_le (by positivity) hA_pos.le ?_,
    hcube_le (by positivity) (by positivity) ?_,
    hcube_le (by positivity) (by positivity) ?_⟩
  · rw [hT3_cube, hA3, le_div_iff₀ (by positivity)]
    linarith
  · rw [mul_pow, hT3_cube, mul_pow, hA3]
    have hrew : B * |(m0 : ℝ)| / ((w1 : ℝ) ^ 2 * (w2 : ℝ) ^ 2) * (w1 : ℝ) ^ 3 =
        (B * (w1 : ℝ)) * |(m0 : ℝ)| / (w2 : ℝ) ^ 2 := by
      field_simp [hw1_r.ne', hw2_r.ne']
    rw [hrew, le_div_iff₀ (by positivity)]
    have h3' : T3 * (w2 : ℝ) ^ 2 * |(m0 : ℝ)| ^ 2 ≤ B * (w1 : ℝ) := by rwa [sq_abs]
    calc T3 * |(m0 : ℝ)| ^ 3 * (w2 : ℝ) ^ 2
        = (T3 * (w2 : ℝ) ^ 2 * |(m0 : ℝ)| ^ 2) * |(m0 : ℝ)| := by ring
      _ ≤ (B * (w1 : ℝ)) * |(m0 : ℝ)| := mul_le_mul_of_nonneg_right h3' hm0_r.le
  · rw [mul_pow, hT3_cube, mul_pow, hA3]
    have hrew : B * |(m0 : ℝ)| / ((w1 : ℝ) ^ 2 * (w2 : ℝ) ^ 2) * (w2 : ℝ) ^ 3 =
        (B * (w2 : ℝ)) * |(m0 : ℝ)| / (w1 : ℝ) ^ 2 := by
      field_simp [hw1_r.ne', hw2_r.ne']
    rw [hrew, le_div_iff₀ (by positivity)]
    have h2' : T3 * (w1 : ℝ) ^ 2 * |(m0 : ℝ)| ^ 2 ≤ B * (w2 : ℝ) := by rwa [sq_abs]
    calc T3 * |(m0 : ℝ)| ^ 3 * (w1 : ℝ) ^ 2
        = (T3 * (w1 : ℝ) ^ 2 * |(m0 : ℝ)| ^ 2) * |(m0 : ℝ)| := by ring
      _ ≤ (B * (w2 : ℝ)) * |(m0 : ℝ)| := mul_le_mul_of_nonneg_right h2' hm0_r.le

/-! ### Elementary Harmonic and `ν_d` Dyadic Summation Estimates -/

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (t a) (s.biUnion t \ t a) := Finset.disjoint_sdiff
    have heq : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) :=
      (Finset.union_sdiff_self_eq_union).symm
    have hsub : ∑ x ∈ s.biUnion t \ t a, f x ≤ ∑ x ∈ s.biUnion t, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hf x)
    rw [heq, Finset.sum_union hdisj]
    linarith

private lemma two_pow_mul_rpow_neg (α : ℝ) (k : ℕ) :
    ((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ)) ^ (-α) = ((2 : ℝ) ^ (1 - α)) ^ k := by
  push_cast
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_add zero_lt_two,
    ← Real.rpow_natCast ((2 : ℝ) ^ (1 - α)) k, ← Real.rpow_mul zero_le_two]
  congr 1; ring

lemma sum_inv_Icc_le_log (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (max (N : ℝ) 1) + 1 := by
  induction N with
  | zero =>
    simp [Real.log_one]
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · norm_num [Real.log_one]
    · have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hmaxN : max (N : ℝ) 1 = (N : ℝ) := max_eq_left (by exact_mod_cast hN_pos)
      have hmaxN1 : max ((N + 1 : ℕ) : ℝ) 1 = ((N + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ N + 1))
      rw [hmaxN] at ih
      rw [hmaxN1]
      have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      have hN1_r : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hstep : 1 / ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hN1_r hN_r)
        rw [Real.log_div hN1_r.ne' hN_r.ne', inv_div] at hlog
        have halg : 1 - (N : ℝ) / ((N + 1 : ℕ) : ℝ) = 1 / ((N + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hN1_r.ne']; ring
        rwa [halg] at hlog
      linarith

lemma sum_inv_sq_Icc_tail_le {T N : ℕ} (hT : 1 ≤ T) :
    ∑ n ∈ Finset.Icc (T + 1) N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (T : ℝ) := by
  by_cases hTN : N ≤ T
  · have hemp : Finset.Icc (T + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = T + M := ⟨N - T, by omega⟩
    have htel : ∀ K : ℕ,
        ∑ n ∈ Finset.Icc (T + 1) (T + K), (1 : ℝ) / (n : ℝ) ^ 2 ≤
          1 / (T : ℝ) - 1 / ((T + K : ℕ) : ℝ) := by
      intro K
      induction K with
      | zero =>
        have hemp : Finset.Icc (T + 1) (T + 0) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty, add_zero, sub_self]
      | succ K ihK =>
        have hsp : Finset.Icc (T + 1) (T + (K + 1)) =
            insert (T + K + 1) (Finset.Icc (T + 1) (T + K)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have h1 : (0 : ℝ) < ((T + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < T + K)
        have h2 : (0 : ℝ) < ((T + K + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / ((T + K + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / ((T + K : ℕ) : ℝ) - 1 / ((T + K + 1 : ℕ) : ℝ) := by
          have hdiff : 1 / ((T + K : ℕ) : ℝ) - 1 / ((T + K + 1 : ℕ) : ℝ) =
              1 / (((T + K : ℕ) : ℝ) * ((T + K + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [h1.ne', h2.ne']; ring
          rw [hdiff]
          refine one_div_le_one_div_of_le (mul_pos h1 h2) ?_
          push_cast; nlinarith
        have hrew : ((T + (K + 1) : ℕ) : ℝ) = ((T + K + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hrew]; linarith
    have hfin := htel M
    have hnn : (0 : ℝ) ≤ 1 / ((T + M : ℕ) : ℝ) := by positivity
    linarith

lemma sum_rpow_neg_Icc_le {α : ℝ} (hα : 1 < α) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-α) ≤ 1 / (1 - (2 : ℝ) ^ (1 - α)) := by
  have hr_pos : 0 < (2 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt1 : (2 : ℝ) ^ (1 - α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - α) := sub_pos.mpr hr_lt1
  by_cases hN0 : N = 0
  · subst hN0
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg zero_le_one h1mr.le
  · set K : ℕ := Nat.log 2 N
    have hcov : Finset.Icc 1 N ⊆ (Finset.range (K + 1)).biUnion
        (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hn.2)),
        Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two n⟩⟩
    calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-α)
        ≤ ∑ k ∈ Finset.range (K + 1),
            ∑ n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ), (n : ℝ) ^ (-α) :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity))
            (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity))
      _ ≤ ∑ k ∈ Finset.range (K + 1), ((2 : ℝ) ^ (1 - α)) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hblock : ∀ n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ),
              (n : ℝ) ^ (-α) ≤ ((2 ^ k : ℕ) : ℝ) ^ (-α) := fun n hn => by
            have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) h1 (by linarith))
          have hcard : #(Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ) = 2 ^ k := by
            rw [Nat.card_Ico, pow_succ]; omega
          calc ∑ n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ), (n : ℝ) ^ (-α)
              ≤ ∑ _n ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ), ((2 ^ k : ℕ) : ℝ) ^ (-α) :=
                Finset.sum_le_sum hblock
            _ = ((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ)) ^ (-α) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul]
            _ = ((2 : ℝ) ^ (1 - α)) ^ k := two_pow_mul_rpow_neg α k
      _ ≤ 1 / (1 - (2 : ℝ) ^ (1 - α)) := by
          have hgeom := geom_sum_mul_neg ((2 : ℝ) ^ (1 - α)) (K + 1)
          rw [le_div_iff₀ h1mr]
          linarith [pow_pos hr_pos (K + 1)]

lemma sum_nuMod_rpow_neg_le {d : ℤ} (hd : ¬ IsSquare d) {α : ℝ} (hα : 1 < α) :
    ∃ C_rpow : ℝ, 0 < C_rpow ∧ ∀ N : ℕ,
      ∑ m ∈ Finset.Icc 1 N, (nuMod d m : ℝ) * (m : ℝ) ^ (-α) ≤ C_rpow := by
  obtain ⟨C_nu, hC_nu_pos, hsum_nu⟩ := sum_nuMod_le hd
  have hr_pos : 0 < (2 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt1 : (2 : ℝ) ^ (1 - α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - α) := sub_pos.mpr hr_lt1
  refine ⟨2 * C_nu / (1 - (2 : ℝ) ^ (1 - α)), by positivity, fun N => ?_⟩
  by_cases hN0 : N = 0
  · subst hN0; simp; exact div_nonneg (by positivity) h1mr.le
  · set K : ℕ := Nat.log 2 N
    have hcov : Finset.Icc 1 N ⊆ (Finset.range (K + 1)).biUnion
        (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 m, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hm.2)),
        Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self one_lt_two m⟩⟩
    calc ∑ m ∈ Finset.Icc 1 N, (nuMod d m : ℝ) * (m : ℝ) ^ (-α)
        ≤ ∑ k ∈ Finset.range (K + 1),
            ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ),
              (nuMod d m : ℝ) * (m : ℝ) ^ (-α) :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity))
            (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity))
      _ ≤ ∑ k ∈ Finset.range (K + 1), (2 * C_nu) * ((2 : ℝ) ^ (1 - α)) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hsub : (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ) ⊆ Finset.Icc 1 (2 ^ (k + 1)) := by
            intro m hm
            rw [Finset.mem_Ico] at hm; rw [Finset.mem_Icc]
            exact ⟨le_trans (Nat.one_le_pow k 2 zero_lt_two) hm.1, le_of_lt hm.2⟩
          calc ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ),
                  (nuMod d m : ℝ) * (m : ℝ) ^ (-α)
              ≤ ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ),
                  (nuMod d m : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-α) := by
                refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (by positivity)
                have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (m : ℝ) :=
                  by exact_mod_cast (Finset.mem_Ico.mp hm).1
                rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
                exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
                  (Real.rpow_le_rpow (by positivity) h1 (by linarith))
            _ = (∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ), (nuMod d m : ℝ)) *
                  ((2 ^ k : ℕ) : ℝ) ^ (-α) := (Finset.sum_mul _ _ _).symm
            _ ≤ (C_nu * ((2 ^ (k + 1) : ℕ) : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ (-α) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact le_trans
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
                  (hsum_nu (2 ^ (k + 1)))
            _ = (2 * C_nu) * ((2 : ℝ) ^ (1 - α)) ^ k := by
                have h21 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
                  rw [pow_succ]; push_cast; ring
                rw [h21]
                calc (C_nu * (2 * ((2 ^ k : ℕ) : ℝ))) * (((2 ^ k : ℕ) : ℝ)) ^ (-α)
                    = (2 * C_nu) * (((2 ^ k : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ)) ^ (-α)) := by ring
                  _ = (2 * C_nu) * ((2 : ℝ) ^ (1 - α)) ^ k := by rw [two_pow_mul_rpow_neg]
      _ ≤ 2 * C_nu / (1 - (2 : ℝ) ^ (1 - α)) := by
          rw [← Finset.mul_sum, le_div_iff₀ h1mr]
          have hgeom := geom_sum_mul_neg ((2 : ℝ) ^ (1 - α)) (K + 1)
          have hle1 : (∑ k ∈ Finset.range (K + 1), ((2 : ℝ) ^ (1 - α)) ^ k) *
              (1 - (2 : ℝ) ^ (1 - α)) ≤ 1 := by
            linarith [pow_pos hr_pos (K + 1)]
          calc (2 * C_nu) * (∑ k ∈ Finset.range (K + 1), ((2 : ℝ) ^ (1 - α)) ^ k) *
                  (1 - (2 : ℝ) ^ (1 - α))
              = (2 * C_nu) * ((∑ k ∈ Finset.range (K + 1), ((2 : ℝ) ^ (1 - α)) ^ k) *
                  (1 - (2 : ℝ) ^ (1 - α))) := by ring
            _ ≤ (2 * C_nu) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = 2 * C_nu := mul_one _
lemma sum_nuMod_div_le_log {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C_nulog : ℝ, 0 < C_nulog ∧ ∀ N : ℕ,
      ∑ m ∈ Finset.Icc 1 N, (nuMod d m : ℝ) / (m : ℝ) ≤
        C_nulog * (Real.log (max (N : ℝ) 1) + 1) := by
  obtain ⟨C_nu, hC_nu_pos, hsum_nu⟩ := sum_nuMod_le hd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 * C_nu * (1 / Real.log 2 + 1), by positivity, fun N => ?_⟩
  by_cases hN0 : N = 0
  · subst hN0; simp [Real.log_one]; positivity
  · set K : ℕ := Nat.log 2 N
    have hK_le : (K : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      have hpow : ((2 ^ K : ℕ) : ℝ) ≤ (N : ℝ) :=
        by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Nat.cast_pow, Real.log_pow] at hlog
      exact (le_div_iff₀ hlog2_pos).mpr (by simpa [mul_comm] using hlog)
    have hmaxN : max (N : ℝ) 1 = (N : ℝ) := max_eq_left (by exact_mod_cast (by omega : 1 ≤ N))
    rw [hmaxN]
    have hcov : Finset.Icc 1 N ⊆ (Finset.range (K + 1)).biUnion
        (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 m, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hm.2)),
        Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self one_lt_two m⟩⟩
    calc ∑ m ∈ Finset.Icc 1 N, (nuMod d m : ℝ) / (m : ℝ)
        ≤ ∑ k ∈ Finset.range (K + 1),
            ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ), (nuMod d m : ℝ) / (m : ℝ) :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity))
            (sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity))
      _ ≤ ∑ _k ∈ Finset.range (K + 1), 2 * C_nu := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hsub : (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ) ⊆
              Finset.Icc 1 (2 ^ (k + 1)) := by
            intro m hm
            rw [Finset.mem_Ico] at hm; rw [Finset.mem_Icc]
            exact ⟨le_trans (Nat.one_le_pow k 2 zero_lt_two) hm.1, le_of_lt hm.2⟩
          have hk_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
          calc ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ), (nuMod d m : ℝ) / (m : ℝ)
              ≤ ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ),
                  (nuMod d m : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
                refine Finset.sum_le_sum fun m hm =>
                  div_le_div_of_nonneg_left (by positivity) hk_pos
                    (by exact_mod_cast (Finset.mem_Ico.mp hm).1)
            _ = (∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ), (nuMod d m : ℝ)) /
                  ((2 ^ k : ℕ) : ℝ) := (Finset.sum_div _ _ _).symm
            _ ≤ (C_nu * ((2 ^ (k + 1) : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right
                  (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
                    (hsum_nu (2 ^ (k + 1)))) hk_pos.le
            _ = 2 * C_nu := by
                have h21 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
                  rw [pow_succ]; push_cast; ring
                rw [h21]; field_simp [hk_pos.ne']
      _ = ((K : ℝ) + 1) * (2 * C_nu) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * C_nu * (1 / Real.log 2 + 1) * (Real.log (N : ℝ) + 1) := by
          have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
          have h1 : (K : ℝ) + 1 ≤ (1 / Real.log 2 + 1) * (Real.log (N : ℝ) + 1) := by
            have : Real.log (N : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (N : ℝ) := by ring
            rw [this] at hK_le
            nlinarith [div_pos zero_lt_one hlog2_pos]
          nlinarith

/-! ### Fiberwise Coprimality Redundancy and Decomposition of `goodChamberPoints` -/

private lemma int_dvd_of_nat_coprime {a b c : ℤ}
    (hcop : Nat.Coprime a.natAbs b.natAbs) (hdvd : a ∣ b * c) : a ∣ c := by
  have hnat : a.natAbs ∣ b.natAbs * c.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr hdvd
  exact Int.natAbs_dvd.mp (Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_left hnat))

lemma pos_of_mul_eq_pos {a b c : ℕ} (h : a * b = c) (hc : 1 ≤ c) : 1 ≤ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero] at h; omega
  · exact hb

/-- Reconstructed `w₀ = (w₁ s₂ + w₂ s₁) / m₀`. -/
def innerW0 (w1 w2 m0 s1 s2 : ℤ) : ℤ := (w1 * s2 + w2 * s1) / m0

/-- Reconstructed `s₀ = -(s₁ s₂ + d u₀² w₁ w₂) / m₀`. -/
def innerS0 (d w1 w2 m0 u0 s1 s2 : ℤ) : ℤ := (-(s1 * s2 + d * u0 ^ 2 * w1 * w2)) / m0

lemma cross_dvd_of_lin_and_sq {d w1 w2 m0 u0 s1 s2 : ℤ}
    (hout : IsOuterTriple w1 w2 m0)
    (hlin : m0 ∣ (w1 * s2 + w2 * s1))
    (hsq1 : m0 ∣ (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2)) :
    m0 ∣ -(s1 * s2 + d * u0 ^ 2 * w1 * w2) ∧
    w1 * s2 + w2 * s1 = m0 * innerW0 w1 w2 m0 s1 s2 ∧
    s1 * s2 + d * u0 ^ 2 * w1 * w2 = -m0 * innerS0 d w1 w2 m0 u0 s1 s2 := by
  rcases hout with ⟨_, _, _, _, hm0_w12⟩
  have hm0_w1 : Nat.Coprime m0.natAbs w1.natAbs := by
    rw [Int.natAbs_mul] at hm0_w12
    exact hm0_w12.coprime_dvd_right (Nat.dvd_mul_right _ _)
  set w0 := innerW0 w1 w2 m0 s1 s2
  have hlin_eq : w1 * s2 + w2 * s1 = m0 * w0 := (Int.mul_ediv_cancel' hlin).symm
  obtain ⟨m2, hm2_eq⟩ := hsq1
  have hdvd_w1 : m0 ∣ w1 * (-(s1 * s2 + d * u0 ^ 2 * w1 * w2)) := by
    refine ⟨w2 * m2 - w0 * s1, ?_⟩
    calc w1 * (-(s1 * s2 + d * u0 ^ 2 * w1 * w2))
        = w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) - s1 * (w1 * s2 + w2 * s1) := by ring
      _ = w2 * (m0 * m2) - s1 * (m0 * w0) := by rw [hm2_eq, hlin_eq]
      _ = m0 * (w2 * m2 - w0 * s1) := by ring
  have hcross_dvd : m0 ∣ -(s1 * s2 + d * u0 ^ 2 * w1 * w2) :=
    int_dvd_of_nat_coprime hm0_w1 hdvd_w1
  have hcross_eq : s1 * s2 + d * u0 ^ 2 * w1 * w2 = -m0 * innerS0 d w1 w2 m0 u0 s1 s2 := by
    unfold innerS0
    have := Int.mul_ediv_cancel' hcross_dvd
    linarith
  exact ⟨hcross_dvd, hlin_eq, hcross_eq⟩

lemma pos_u0_and_w0_of_cone3D {k : Fin 3} {d : ℤ} {B : ℝ} (hB : 0 < B)
    {w1 w2 m0 u0 s1 s2 : ℤ} (hout : IsOuterTriple w1 w2 m0)
    (hlin : m0 ∣ (w1 * s2 + w2 * s1))
    (hcone : toCone3D B w1 w2 m0 u0 s1 s2 ∈ Cone3D k d (decide (0 < m0))) :
    0 < u0 ∧ 0 < innerW0 w1 w2 m0 s1 s2 := by
  rcases hout with ⟨hw1, hw2, hm0, _, _⟩
  have hA_pos : 0 < scaleA B w1 w2 m0 := scaleA_pos hB hw1 hw2 hm0
  have hw1_r : (0 : ℝ) < (w1 : ℝ) := Int.cast_pos.mpr hw1
  have hw2_r : (0 : ℝ) < (w2 : ℝ) := Int.cast_pos.mpr hw2
  have hz0_pos : 0 < (u0 : ℝ) / scaleA B w1 w2 m0 := hcone.1
  have hu0_pos : 0 < u0 := by
    have : (0 : ℝ) < (u0 : ℝ) := (div_pos_iff_of_pos_right hA_pos).mp hz0_pos
    exact_mod_cast this
  set w0 := innerW0 w1 w2 m0 s1 s2
  have hlin_eq : w1 * s2 + w2 * s1 = m0 * w0 := (Int.mul_ediv_cancel' hlin).symm
  have hlin_r : (w1 : ℝ) * (s2 : ℝ) + (w2 : ℝ) * (s1 : ℝ) = (m0 : ℝ) * (w0 : ℝ) :=
    by exact_mod_cast hlin_eq
  set z := toCone3D B w1 w2 m0 u0 s1 s2
  have hdiff : z.2.1 - z.2.2 = ((m0 : ℝ) * (w0 : ℝ)) / (scaleA B w1 w2 m0 * (w1 : ℝ) * (w2 : ℝ)) := by
    dsimp [z, toCone3D]
    have : (s1 : ℝ) / (scaleA B w1 w2 m0 * (w1 : ℝ)) -
        -(s2 : ℝ) / (scaleA B w1 w2 m0 * (w2 : ℝ)) =
        ((w1 : ℝ) * (s2 : ℝ) + (w2 : ℝ) * (s1 : ℝ)) /
          (scaleA B w1 w2 m0 * (w1 : ℝ) * (w2 : ℝ)) := by
      field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne']; ring
    rw [this, hlin_r]
  have hsign := hcone.2.1
  have hdenom_pos : 0 < scaleA B w1 w2 m0 * (w1 : ℝ) * (w2 : ℝ) := by positivity
  by_cases hm0_pos : 0 < m0
  · simp only [hm0_pos, decide_true, ↓reduceIte] at hsign
    have hpos_d : 0 < z.2.1 - z.2.2 := sub_pos.mpr hsign
    rw [hdiff, div_pos_iff_of_pos_right hdenom_pos] at hpos_d
    have hm0_r : (0 : ℝ) < (m0 : ℝ) := Int.cast_pos.mpr hm0_pos
    have hw0_r : (0 : ℝ) < (w0 : ℝ) := pos_of_mul_pos_right hpos_d hm0_r.le
    exact ⟨hu0_pos, by exact_mod_cast hw0_r⟩
  · simp only [hm0_pos, decide_false, Bool.false_eq_true, ↓reduceIte] at hsign
    have hneg_d : z.2.1 - z.2.2 < 0 := sub_neg.mpr hsign
    rw [hdiff] at hneg_d
    have hprod_neg : (m0 : ℝ) * (w0 : ℝ) < 0 := by
      have hmul := mul_lt_mul_of_pos_right hneg_d hdenom_pos
      rw [div_mul_cancel₀ _ hdenom_pos.ne', zero_mul] at hmul
      exact hmul
    have hm0_neg : m0 < 0 := lt_of_le_of_ne (not_lt.mp hm0_pos) hm0
    have hm0_r : (m0 : ℝ) < 0 := Int.cast_lt_zero.mpr hm0_neg
    have hw0_r : (0 : ℝ) < (w0 : ℝ) := by nlinarith
    exact ⟨hu0_pos, by exact_mod_cast hw0_r⟩

/-- Redundancy of `gcd(|s₁|, w₁) = gcd(|s₂|, w₂) = 1` once `gcd(|s₀|, w₀) = 1` holds. -/
lemma coprime_s1w1_s2w2_of_coprime_s0w0 {d w1 w2 m0 u0 s1 s2 : ℤ}
    (hout : IsOuterTriple w1 w2 m0)
    (hlin : m0 ∣ (w1 * s2 + w2 * s1))
    (hsq1 : m0 ∣ (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2))
    (hs0w0 : Nat.Coprime (innerS0 d w1 w2 m0 u0 s1 s2).natAbs
      (innerW0 w1 w2 m0 s1 s2).natAbs) :
    Nat.Coprime s1.natAbs w1.natAbs ∧ Nat.Coprime s2.natAbs w2.natAbs := by
  obtain ⟨_, hlin_eq, hcross_eq⟩ := cross_dvd_of_lin_and_sq hout hlin hsq1
  rcases hout with ⟨_, _, _, _, hm0_w12⟩
  have hm0_w1 : Nat.Coprime m0.natAbs w1.natAbs := by
    rw [Int.natAbs_mul] at hm0_w12
    exact hm0_w12.coprime_dvd_right (Nat.dvd_mul_right _ _)
  have hm0_w2 : Nat.Coprime m0.natAbs w2.natAbs := by
    rw [Int.natAbs_mul] at hm0_w12
    exact hm0_w12.coprime_dvd_right (Nat.dvd_mul_left _ _)
  set w0 := innerW0 w1 w2 m0 s1 s2
  set s0 := innerS0 d w1 w2 m0 u0 s1 s2
  constructor
  · refine Nat.coprime_of_dvd' fun q _ hqs1 hqw1 => ?_
    have hq_s1 : (q : ℤ) ∣ s1 := Int.ofNat_dvd_left.mpr hqs1
    have hq_w1 : (q : ℤ) ∣ w1 := Int.ofNat_dvd_left.mpr hqw1
    have hq_mw0 : (q : ℤ) ∣ m0 * w0 := by
      rw [← hlin_eq]
      exact dvd_add (dvd_mul_of_dvd_left hq_w1 _) (dvd_mul_of_dvd_right hq_s1 _)
    have hq_ms0 : (q : ℤ) ∣ m0 * s0 := by
      have : m0 * s0 = -(s1 * s2 + d * u0 ^ 2 * w1 * w2) := by linarith
      rw [this]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hq_s1 _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq_w1 _) _))
    have hcop_qm0 : Nat.Coprime q m0.natAbs :=
      (hm0_w1.coprime_dvd_right hqw1).symm
    have hqw0 : q ∣ w0.natAbs :=
      Int.ofNat_dvd_left.mp (int_dvd_of_nat_coprime (by simpa using hcop_qm0) hq_mw0)
    have hqs0 : q ∣ s0.natAbs :=
      Int.ofNat_dvd_left.mp (int_dvd_of_nat_coprime (by simpa using hcop_qm0) hq_ms0)
    exact hs0w0.gcd_eq_one ▸ Nat.dvd_gcd hqs0 hqw0
  · refine Nat.coprime_of_dvd' fun q _ hqs2 hqw2 => ?_
    have hq_s2 : (q : ℤ) ∣ s2 := Int.ofNat_dvd_left.mpr hqs2
    have hq_w2 : (q : ℤ) ∣ w2 := Int.ofNat_dvd_left.mpr hqw2
    have hq_mw0 : (q : ℤ) ∣ m0 * w0 := by
      rw [← hlin_eq]
      exact dvd_add (dvd_mul_of_dvd_right hq_s2 _) (dvd_mul_of_dvd_left hq_w2 _)
    have hq_ms0 : (q : ℤ) ∣ m0 * s0 := by
      have : m0 * s0 = -(s1 * s2 + d * u0 ^ 2 * w1 * w2) := by linarith
      rw [this]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hq_s2 _) (dvd_mul_of_dvd_right hq_w2 _))
    have hcop_qm0 : Nat.Coprime q m0.natAbs :=
      (hm0_w2.coprime_dvd_right hqw2).symm
    have hqw0 : q ∣ w0.natAbs :=
      Int.ofNat_dvd_left.mp (int_dvd_of_nat_coprime (by simpa using hcop_qm0) hq_mw0)
    have hqs0 : q ∣ s0.natAbs :=
      Int.ofNat_dvd_left.mp (int_dvd_of_nat_coprime (by simpa using hcop_qm0) hq_ms0)
    exact hs0w0.gcd_eq_one ▸ Nat.dvd_gcd hqs0 hqw0

/-- Automatic coprimality `gcd(u₀, |m₀|) = 1` whenever `m₀ ∣ s₁² - d u₀² w₁²` and `gcd(|s₁|, u₀) = 1`. -/
lemma coprime_u0_m0_of_coprime_s1_u0 {d w1 m0 u0 s1 : ℤ}
    (hsq1 : m0 ∣ (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2))
    (hs1u0 : Nat.Coprime s1.natAbs u0.natAbs) :
    Nat.Coprime u0.natAbs m0.natAbs := by
  refine Nat.coprime_of_dvd' fun q hq hqu0 hqm0 => ?_
  have hq_u0 : (q : ℤ) ∣ u0 := Int.ofNat_dvd_left.mpr hqu0
  have hq_m0 : (q : ℤ) ∣ m0 := Int.ofNat_dvd_left.mpr hqm0
  have hq_diff : (q : ℤ) ∣ (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := dvd_trans hq_m0 hsq1
  have hq_s1sq : (q : ℤ) ∣ s1 ^ 2 := by
    have : s1 ^ 2 = (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) + u0 * (d * u0 * w1 ^ 2) := by ring
    rw [this]
    exact dvd_add hq_diff (dvd_mul_of_dvd_left hq_u0 _)
  have hqs1 : q ∣ s1.natAbs :=
    hq.dvd_of_dvd_pow (by rw [← Int.natAbs_pow]; exact Int.ofNat_dvd_left.mp hq_s1sq)
  exact hs1u0.gcd_eq_one ▸ Nat.dvd_gcd hqs1 hqu0

/-- Finite 3D inner search box containing all points of `Cone3DGood` above `(w₁, w₂, m₀)`. -/
def innerSearchBox (B : ℝ) (w1 w2 m0 : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  let A := scaleA B w1 w2 m0
  let W := cuspW B
  let U : ℤ := ⌊A * W⌋
  let S1 : ℤ := ⌊A * (w1 : ℝ) * W ^ 2⌋
  let S2 : ℤ := ⌊A * (w2 : ℝ) * W ^ 2⌋
  Finset.Icc 1 U ×ˢ (Finset.Icc (-S1) S1 ×ˢ Finset.Icc (-S2) S2)

lemma mem_innerSearchBox_of_cone3DGood {k : Fin 3} {d : ℤ} {B : ℝ} (hB : 16 ≤ B)
    {w1 w2 m0 u0 s1 s2 : ℤ} (hout : IsOuterTriple w1 w2 m0)
    (hlin : m0 ∣ (w1 * s2 + w2 * s1))
    (hgood : toCone3D B w1 w2 m0 u0 s1 s2 ∈
      Cone3DGood k d (decide (0 < m0)) (cuspW B) (sliverT2 B)) :
    (u0, s1, s2) ∈ innerSearchBox B w1 w2 m0 := by
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hW1 : 1 ≤ cuspW B := hcut.2.1
  have ⟨hw1, hw2, hm0, _, _⟩ := hout
  have hA_pos : 0 < scaleA B w1 w2 m0 := scaleA_pos hB_pos hw1 hw2 hm0
  have hw1_r : (0 : ℝ) < (w1 : ℝ) := Int.cast_pos.mpr hw1
  have hw2_r : (0 : ℝ) < (w2 : ℝ) := Int.cast_pos.mpr hw2
  have hu0_pos : 0 < u0 := (pos_u0_and_w0_of_cone3D hB_pos hout hlin hgood.1).1
  have hnot_bad := hgood.2
  have hb := cone3D_good_bounds hW1 hgood.1
    (fun h => hnot_bad ⟨hgood.1, Or.inl h⟩)
    (fun h => hnot_bad ⟨hgood.1, Or.inr (Or.inl h)⟩)
    (fun h => hnot_bad ⟨hgood.1, Or.inr (Or.inr (Or.inl h))⟩)
  set A := scaleA B w1 w2 m0
  set W := cuspW B
  have hu0_hi : (u0 : ℝ) ≤ A * W := by
    have : (u0 : ℝ) / A ≤ W := hb.2.1
    linarith [(div_le_iff₀ hA_pos).mp this]
  have hs1_abs : |(s1 : ℝ)| ≤ A * (w1 : ℝ) * W ^ 2 := by
    have : |(s1 : ℝ) / (A * (w1 : ℝ))| ≤ W ^ 2 := hb.2.2.2.1
    rw [abs_div, abs_of_pos (mul_pos hA_pos hw1_r)] at this
    linarith [(div_le_iff₀ (mul_pos hA_pos hw1_r)).mp this]
  have hs2_abs : |(s2 : ℝ)| ≤ A * (w2 : ℝ) * W ^ 2 := by
    have : |-(s2 : ℝ) / (A * (w2 : ℝ))| ≤ W ^ 2 := hb.2.2.2.2
    rw [neg_div, abs_neg, abs_div, abs_of_pos (mul_pos hA_pos hw2_r)] at this
    linarith [(div_le_iff₀ (mul_pos hA_pos hw2_r)).mp this]
  unfold innerSearchBox
  simp only [Finset.mem_product, Finset.mem_Icc]
  have hfl_neg : ∀ {M : ℝ} {z : ℤ}, |(z : ℝ)| ≤ M → -⌊M⌋ ≤ z ∧ z ≤ ⌊M⌋ :=
    fun {M z} hz => by
      have hhi : z ≤ ⌊M⌋ := Int.le_floor.mpr (abs_le.mp hz).2
      have hlo : -z ≤ ⌊M⌋ := Int.le_floor.mpr
        (by exact_mod_cast (by linarith [(abs_le.mp hz).1] : -(z : ℝ) ≤ M))
      exact ⟨by omega, hhi⟩
  exact ⟨⟨hu0_pos, Int.le_floor.mpr hu0_hi⟩, hfl_neg hs1_abs, hfl_neg hs2_abs⟩

/-- Base inner congruence fiber (with `gcd(u₀, |m₀|) = 1`) inside `Cone3DGood`. -/
def baseFiber (d : ℤ) (B : ℝ) (k : Fin 3) (w1 w2 m0 : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (innerSearchBox B w1 w2 m0).filter fun p =>
    toCone3D B w1 w2 m0 p.1 p.2.1 p.2.2 ∈
      Cone3DGood k d (decide (0 < m0)) (cuspW B) (sliverT2 B) ∧
    m0 ∣ (w1 * p.2.2 + w2 * p.2.1) ∧
    m0 ∣ (p.2.1 ^ 2 - d * p.1 ^ 2 * w1 ^ 2) ∧
    Nat.Coprime p.1.natAbs m0.natAbs

/-- Semi-good inner fiber imposing `gcd(|s₁|, u₀) = gcd(|s₂|, u₀) = 1`. -/
def semiGoodFiber (d : ℤ) (B : ℝ) (k : Fin 3) (w1 w2 m0 : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (baseFiber d B k w1 w2 m0).filter fun p =>
    Nat.Coprime p.2.1.natAbs p.1.natAbs ∧
    Nat.Coprime p.2.2.natAbs p.1.natAbs

/-- Fully coprime inner fiber imposing `gcd(|s₀|, w₀) = 1` as well. -/
def goodFiber (d : ℤ) (B : ℝ) (k : Fin 3) (w1 w2 m0 : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (semiGoodFiber d B k w1 w2 m0).filter fun p =>
    Nat.Coprime (innerS0 d w1 w2 m0 p.1 p.2.1 p.2.2).natAbs
      (innerW0 w1 w2 m0 p.2.1 p.2.2).natAbs

theorem card_goodChamberPoints_eq_sum_goodFiber {d : ℤ} (hd : ¬ IsSquare d)
    (k : Fin 3) {B : ℝ} (hB : 16 ≤ B) :
    #(goodChamberPoints d B k) =
      ∑ o ∈ outerPolytopeFinset B (shaveT3 B), #(goodFiber d B k o.1 o.2.1 o.2.2) := by
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hT2_pos : 0 < sliverT2 B := lt_of_lt_of_le zero_lt_one hcut.2.2.1
  have hT2_lt_T3 : sliverT2 B < shaveT3 B := hcut.2.2.2.1
  have hT3_ge1 : 1 ≤ shaveT3 B := hcut.2.2.2.2.1
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun x _ => extendInner d x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2)
    ?_ ?_ ?_
  · rintro ⟨⟨w1, w2, m0⟩, ⟨u0, s1, s2⟩⟩ hx
    rw [Finset.mem_sigma] at hx
    rcases hx with ⟨ho_mem, hp_mem⟩
    have ho : IsOuterPolytope B (shaveT3 B) w1 w2 m0 :=
      (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
    unfold goodFiber semiGoodFiber baseFiber at hp_mem
    simp only [Finset.mem_filter] at hp_mem
    rcases hp_mem with ⟨⟨⟨_, hgood, hlin, hsq1, _⟩, hs1u0, hs2u0⟩, hs0w0⟩
    have ⟨hu0, hw0⟩ := pos_u0_and_w0_of_cone3D hB_pos ho.1 hlin hgood.1
    have ⟨hs1w1, hs2w2⟩ := coprime_s1w1_s2w2_of_coprime_s0w0 ho.1 hlin hsq1 hs0w0
    have hin : IsInnerTriple d w1 w2 m0 u0 s1 s2 := by
      refine ⟨hu0, hlin, hw0, hsq1, ?_, ?_, hs0w0⟩
      · rw [Int.natAbs_mul]; exact hs1u0.mul_right hs1w1
      · rw [Int.natAbs_mul]; exact hs2u0.mul_right hs2w2
    set t := extendInner d w1 w2 m0 u0 s1 s2
    have ht_tup : IsTorsorTuple d t := isTorsorTuple_extendInner hd ho.1 hin
    have ht_poly : IsOuterPolytope B (shaveT3 B) t.w1 t.w2 t.m0 := ho
    have ht_good : toCone3D B t.w1 t.w2 t.m0 t.u0 t.s1 t.s2 ∈
        Cone3DGood k d (decide (0 < t.m0)) (cuspW B) (sliverT2 B) := hgood
    have ht_ord : InChamberOrder k t :=
      inChamberOrder_of_cone3DGood hB_pos hT2_pos hT2_lt_T3 ht_tup ht_poly ht_good
    have ht_height : (t.chamberHeight k : ℝ) ≤ B := by
      have hch := coneHeight3D_toCone3D_eq k hB_pos ht_tup.1 ht_tup.2.1
        ht_tup.2.2.1 ht_tup.2.2.2.1 ht_tup.2.2.2.2.1
        ht_tup.2.2.2.2.2.2.2.2.2.2.1 ht_tup.cross_eq0
      have hle1 : (t.chamberHeight k : ℝ) / B ≤ 1 := hch ▸ ht_good.1.2.2
      exact (div_le_one hB_pos).mp hle1
    unfold goodChamberPoints
    rw [Finset.mem_filter, mem_chamberPoints]
    exact ⟨⟨ht_tup, ht_ord, ht_height⟩, ht_poly, ht_good⟩
  · rintro ⟨⟨w1, w2, m0⟩, ⟨u0, s1, s2⟩⟩ _ ⟨⟨w1', w2', m0'⟩, ⟨u0', s1', s2'⟩⟩ _ heq
    unfold extendInner at heq
    injection heq with h_u0 _ h_w1 h_w2 h_m0 _ _ _ h_s1 h_s2
    subst h_u0; subst h_w1; subst h_w2; subst h_m0; subst h_s1; subst h_s2
    rfl
  · intro t ht
    unfold goodChamberPoints at ht
    rw [Finset.mem_filter, mem_chamberPoints] at ht
    rcases ht with ⟨⟨ht_tup, _, _⟩, ht_poly, ht_good⟩
    obtain ⟨hout, hin, hext⟩ := ht_tup.outer_and_inner
    refine ⟨⟨(t.w1, t.w2, t.m0), (t.u0, t.s1, t.s2)⟩, ?_, hext⟩
    rw [Finset.mem_sigma]
    refine ⟨(mem_outerPolytopeFinset hB1 hT3_ge1).mpr ht_poly, ?_⟩
    rcases hin with ⟨_, hlin, _, hsq1, hs1_uw, hs2_uw, hs0w0⟩
    have hs1u0 : Nat.Coprime t.s1.natAbs t.u0.natAbs := by
      rw [Int.natAbs_mul] at hs1_uw
      exact hs1_uw.coprime_dvd_right (Nat.dvd_mul_right _ _)
    have hs2u0 : Nat.Coprime t.s2.natAbs t.u0.natAbs := by
      rw [Int.natAbs_mul] at hs2_uw
      exact hs2_uw.coprime_dvd_right (Nat.dvd_mul_right _ _)
    have hu0m0 : Nat.Coprime t.u0.natAbs t.m0.natAbs :=
      coprime_u0_m0_of_coprime_s1_u0 hsq1 hs1u0
    unfold goodFiber semiGoodFiber baseFiber
    simp only [Finset.mem_filter]
    exact ⟨⟨⟨mem_innerSearchBox_of_cone3DGood hB hout hlin ht_good,
      ht_good, hlin, hsq1, hu0m0⟩, hs1u0, hs2u0⟩, hs0w0⟩

/-! ### Primary (`k₀ ≤ T₀`) and Secondary (`a₁ ≤ T₁ₐ`, `a₂ ≤ T₁ᵦ`) Möbius Truncations -/

lemma moebius_sum_divisors_eq {G : ℕ} (_hG : 1 ≤ G) :
    ∑ a ∈ G.divisors, (μ a : ℝ) = if G = 1 then 1 else 0 := by
  have h1 : (μ * (zeta : ArithmeticFunction ℤ)) G = (1 : ArithmeticFunction ℤ) G := by
    rw [moebius_mul_coe_zeta]
  rw [coe_mul_zeta_apply, one_apply] at h1
  have hcast : (((∑ i ∈ G.divisors, μ i : ℤ)) : ℝ) = ((if G = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) :=
    congr_arg Int.cast h1
  push_cast at hcast
  simpa using hcast

lemma abs_moebius_trunc_sub_le {G T : ℕ} (hG : 1 ≤ G) :
    |(if G = 1 then (1 : ℝ) else 0) -
      ∑ a ∈ (Finset.Icc 1 T).filter (fun a => a ∣ G), (μ a : ℝ)| ≤
      ∑ _a ∈ G.divisors.filter (fun a => T < a), (1 : ℝ) := by
  rw [← moebius_sum_divisors_eq hG]
  have hG_ne : G ≠ 0 := by omega
  have hfilt_eq : (Finset.Icc 1 T).filter (fun a => a ∣ G) =
      G.divisors.filter (fun a => a ≤ T) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨⟨_, haT⟩, hdvd⟩ => ⟨⟨hdvd, hG_ne⟩, haT⟩,
      fun ⟨⟨hdvd, _⟩, haT⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdvd hG, haT⟩, hdvd⟩⟩
  rw [hfilt_eq]
  have hsplit : ∑ a ∈ G.divisors, (μ a : ℝ) -
      ∑ a ∈ G.divisors.filter (fun a => a ≤ T), (μ a : ℝ) =
      ∑ a ∈ G.divisors.filter (fun a => T < a), (μ a : ℝ) := by
    have hdisj : Disjoint (G.divisors.filter (fun a => a ≤ T))
        (G.divisors.filter (fun a => T < a)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hunion : G.divisors.filter (fun a => a ≤ T) ∪ G.divisors.filter (fun a => T < a) =
        G.divisors := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun ha => (le_or_gt a T).imp (fun h => ⟨ha, h⟩) (fun h => ⟨ha, h⟩)⟩
    have hsum_u := Finset.sum_union hdisj (f := fun a => (μ a : ℝ))
    rw [hunion] at hsum_u
    linarith
  rw [hsplit]
  calc |∑ a ∈ G.divisors.filter (fun a => T < a), (μ a : ℝ)|
      ≤ ∑ a ∈ G.divisors.filter (fun a => T < a), |(μ a : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ G.divisors.filter (fun a => T < a), (1 : ℝ) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have := abs_moebius_le_one (n := b)
        exact_mod_cast this

/-- Filtered `semiGoodFiber` points with `k₀ ∣ gcd(|s₀|, w₀)`. -/
def semiGoodFiberDivK0 (d : ℤ) (B : ℝ) (k : Fin 3) (w1 w2 m0 : ℤ) (k0 : ℕ) :
    Finset (ℤ × ℤ × ℤ) :=
  (semiGoodFiber d B k w1 w2 m0).filter fun p =>
    k0 ∣ Nat.gcd (innerS0 d w1 w2 m0 p.1 p.2.1 p.2.2).natAbs
      (innerW0 w1 w2 m0 p.2.1 p.2.2).natAbs

/-- Filtered `baseFiber` points with `k₀ ∣ gcd(|s₀|, w₀)`, `a₁ ∣ gcd(|s₁|, u₀)`, `a₂ ∣ gcd(|s₂|, u₀)`. -/
def baseFiberDiv (d : ℤ) (B : ℝ) (k : Fin 3) (w1 w2 m0 : ℤ) (k0 a1 a2 : ℕ) :
    Finset (ℤ × ℤ × ℤ) :=
  (baseFiber d B k w1 w2 m0).filter fun p =>
    k0 ∣ Nat.gcd (innerS0 d w1 w2 m0 p.1 p.2.1 p.2.2).natAbs
      (innerW0 w1 w2 m0 p.2.1 p.2.2).natAbs ∧
    a1 ∣ Nat.gcd p.2.1.natAbs p.1.natAbs ∧
    a2 ∣ Nat.gcd p.2.2.natAbs p.1.natAbs
private lemma six_factor_rpow_ident {k1 k2 k3 m1 m2 m3 : ℕ}
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hk3 : 1 ≤ k3)
    (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2) (hm3 : 1 ≤ m3) :
    ((k1 * k2 * k3 : ℕ) : ℝ) ^ (1 / 12 : ℝ) /
      ((((k1 * m1) ^ 2 * (k2 * m2) ^ 2 * (k3 * m3) : ℕ) : ℝ) *
        ((k3 * m3 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) =
      (k1 : ℝ) ^ (-(23 / 12 : ℝ)) * (k2 : ℝ) ^ (-(23 / 12 : ℝ)) *
        (k3 : ℝ) ^ (-(13 / 12 : ℝ)) * (m1 : ℝ) ^ (-(2 : ℝ)) *
        (m2 : ℝ) ^ (-(2 : ℝ)) * (m3 : ℝ) ^ (-(7 / 6 : ℝ)) := by
  have hk1_r : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast hk1
  have hk2_r : (0 : ℝ) < (k2 : ℝ) := by exact_mod_cast hk2
  have hk3_r : (0 : ℝ) < (k3 : ℝ) := by exact_mod_cast hk3
  have hm1_r : (0 : ℝ) < (m1 : ℝ) := by exact_mod_cast hm1
  have hm2_r : (0 : ℝ) < (m2 : ℝ) := by exact_mod_cast hm2
  have hm3_r : (0 : ℝ) < (m3 : ℝ) := by exact_mod_cast hm3
  push_cast
  rw [Real.mul_rpow (mul_nonneg hk1_r.le hk2_r.le) hk3_r.le,
    Real.mul_rpow hk1_r.le hk2_r.le,
    Real.mul_rpow hk3_r.le hm3_r.le]
  have h1_k1 : (k1 : ℝ) ^ (-(23 / 12 : ℝ)) = (k1 : ℝ) ^ (1 / 12 : ℝ) / (k1 : ℝ) ^ 2 := by
    have hrhs : (k1 : ℝ) ^ (1 / 12 : ℝ) / (k1 : ℝ) ^ 2 =
        (k1 : ℝ) ^ (1 / 12 : ℝ) * ((k1 : ℝ) ^ ((2 : ℕ) : ℝ))⁻¹ := by
      rw [Real.rpow_natCast, div_eq_mul_inv]
    rw [hrhs, ← Real.rpow_neg hk1_r.le, ← Real.rpow_add hk1_r]; norm_num
  have h1_k2 : (k2 : ℝ) ^ (-(23 / 12 : ℝ)) = (k2 : ℝ) ^ (1 / 12 : ℝ) / (k2 : ℝ) ^ 2 := by
    have hrhs : (k2 : ℝ) ^ (1 / 12 : ℝ) / (k2 : ℝ) ^ 2 =
        (k2 : ℝ) ^ (1 / 12 : ℝ) * ((k2 : ℝ) ^ ((2 : ℕ) : ℝ))⁻¹ := by
      rw [Real.rpow_natCast, div_eq_mul_inv]
    rw [hrhs, ← Real.rpow_neg hk2_r.le, ← Real.rpow_add hk2_r]; norm_num
  have h1_k3 : (k3 : ℝ) ^ (-(13 / 12 : ℝ)) =
      (k3 : ℝ) ^ (1 / 12 : ℝ) / ((k3 : ℝ) * (k3 : ℝ) ^ (1 / 6 : ℝ)) := by
    have hden : (k3 : ℝ) * (k3 : ℝ) ^ (1 / 6 : ℝ) = (k3 : ℝ) ^ (7 / 6 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (k3 : ℝ)]
      rw [← Real.rpow_add hk3_r]; norm_num
    have hrhs : (k3 : ℝ) ^ (1 / 12 : ℝ) / (k3 : ℝ) ^ (7 / 6 : ℝ) =
        (k3 : ℝ) ^ (1 / 12 : ℝ) * ((k3 : ℝ) ^ (7 / 6 : ℝ))⁻¹ := div_eq_mul_inv _ _
    rw [hden, hrhs, ← Real.rpow_neg hk3_r.le, ← Real.rpow_add hk3_r]; norm_num
  have h1_m1 : (m1 : ℝ) ^ (-(2 : ℝ)) = 1 / (m1 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (m1 : ℝ) 2, one_div, ← Real.rpow_neg hm1_r.le]; norm_num
  have h1_m2 : (m2 : ℝ) ^ (-(2 : ℝ)) = 1 / (m2 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (m2 : ℝ) 2, one_div, ← Real.rpow_neg hm2_r.le]; norm_num
  have h1_m3 : (m3 : ℝ) ^ (-(7 / 6 : ℝ)) = 1 / ((m3 : ℝ) * (m3 : ℝ) ^ (1 / 6 : ℝ)) := by
    have hden : (m3 : ℝ) * (m3 : ℝ) ^ (1 / 6 : ℝ) = (m3 : ℝ) ^ (7 / 6 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (m3 : ℝ)]
      rw [← Real.rpow_add hm3_r]; norm_num
    rw [hden, one_div, ← Real.rpow_neg hm3_r.le]
  rw [h1_k1, h1_k2, h1_k3, h1_m1, h1_m2, h1_m3]
  ring

/-- Plücker divide-down map sending a `semiGoodFiber` tuple with `g₀ = gcd(|s₀|, w₀)`
(`d₁ = gcd(g₀, w₁)`, `d₂ = gcd(g₀, w₂)`, `g₀' = g₀ / (d₁ d₂)`) to a genuine torsor tuple
of chamber height `chamberHeight k / (d₁² d₂² g₀')` and `g₀' ∣ |m₀'|`. -/
private lemma divideDown_semiGood_spec {d : ℤ} (hd : ¬ IsSquare d)
    {k : Fin 3} {B : ℝ} (hB : 16 ≤ B)
    {w1 w2 m0 u0 s1 s2 : ℤ}
    (ho : IsOuterPolytope B (shaveT3 B) w1 w2 m0)
    (hp : (u0, s1, s2) ∈ semiGoodFiber d B k w1 w2 m0) :
    let g0 := Nat.gcd (innerS0 d w1 w2 m0 u0 s1 s2).natAbs (innerW0 w1 w2 m0 s1 s2).natAbs
    let d1 := Nat.gcd g0 w1.natAbs
    let d2 := Nat.gcd g0 w2.natAbs
    let g0' := g0 / (d1 * d2)
    let t' := extendInner d (w1 / (d1 : ℤ)) (w2 / (d2 : ℤ)) (m0 * (g0' : ℤ))
      u0 (s1 / (d1 : ℤ)) (s2 / (d2 : ℤ))
    1 ≤ g0 ∧ 1 ≤ d1 ∧ 1 ≤ d2 ∧ 1 ≤ g0' ∧ d1 * d2 * g0' = g0 ∧
    (d1 : ℤ) ∣ w1 ∧ (d2 : ℤ) ∣ w2 ∧ (d1 : ℤ) ∣ s1 ∧ (d2 : ℤ) ∣ s2 ∧
    IsTorsorTuple d t' ∧
    g0' ∣ t'.m0.natAbs ∧
    1 ≤ d1 ^ 2 * d2 ^ 2 * g0' ∧ d1 ^ 2 * d2 ^ 2 * g0' ≤ ⌊B⌋₊ ∧
    (t'.chamberHeight k : ℝ) ≤ B / ((d1 ^ 2 * d2 ^ 2 * g0' : ℕ) : ℝ) := by
  have hB_pos : 0 < B := by linarith
  unfold semiGoodFiber baseFiber at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨⟨_, hgood, hlin, hsq1, _⟩, hs1u0, hs2u0⟩
  obtain ⟨hu0, hw0⟩ := pos_u0_and_w0_of_cone3D hB_pos ho.1 hlin hgood.1
  obtain ⟨_, hlin_eq, hcross_eq⟩ := cross_dvd_of_lin_and_sq ho.1 hlin hsq1
  rcases ho.1 with ⟨hw1, hw2, hm0, hw12, hm0_w12⟩
  set w0 := innerW0 w1 w2 m0 s1 s2
  set s0 := innerS0 d w1 w2 m0 u0 s1 s2
  set g0 := Nat.gcd s0.natAbs w0.natAbs
  have hw0_nat_pos : 1 ≤ w0.natAbs := Int.natAbs_pos.mpr hw0.ne'
  have hg0_pos : 1 ≤ g0 := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hw0_nat_pos
  set d1 := Nat.gcd g0 w1.natAbs
  set d2 := Nat.gcd g0 w2.natAbs
  have hd1_pos : 1 ≤ d1 := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hg0_pos
  have hd2_pos : 1 ≤ d2 := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hg0_pos
  have hd12_cop : Nat.Coprime d1 d2 :=
    (hw12.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
  have hd12_dvd_g0 : d1 * d2 ∣ g0 :=
    hd12_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  set g0' := g0 / (d1 * d2)
  have hd12g0_eq : d1 * d2 * g0' = g0 := Nat.mul_div_cancel' hd12_dvd_g0
  have hg0'_pos : 1 ≤ g0' := pos_of_mul_eq_pos hd12g0_eq hg0_pos
  have hd1_w1 : (d1 : ℤ) ∣ w1 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hd2_w2 : (d2 : ℤ) ∣ w2 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hg0_w0 : (g0 : ℤ) ∣ w0 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hg0_s0 : (g0 : ℤ) ∣ s0 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hd1_s1 : (d1 : ℤ) ∣ s1 := by
    have hd1_w0 : (d1 : ℤ) ∣ w0 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) hg0_w0
    have hd1_w2s1 : (d1 : ℤ) ∣ w2 * s1 := by
      have : w2 * s1 = m0 * w0 - w1 * s2 := by linarith only [hlin_eq]
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hd1_w0 _) (dvd_mul_of_dvd_left hd1_w1 _)
    have hcop_d1_w2 : Nat.Coprime (d1 : ℤ).natAbs w2.natAbs := by
      simpa using hw12.coprime_dvd_left (Nat.gcd_dvd_right g0 w1.natAbs)
    exact int_dvd_of_nat_coprime hcop_d1_w2 hd1_w2s1
  have hd2_s2 : (d2 : ℤ) ∣ s2 := by
    have hd2_w0 : (d2 : ℤ) ∣ w0 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) hg0_w0
    have hd2_w1s2 : (d2 : ℤ) ∣ w1 * s2 := by
      have : w1 * s2 = m0 * w0 - w2 * s1 := by linarith only [hlin_eq]
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hd2_w0 _) (dvd_mul_of_dvd_left hd2_w2 _)
    have hcop_d2_w1 : Nat.Coprime (d2 : ℤ).natAbs w1.natAbs := by
      simpa using hw12.symm.coprime_dvd_left (Nat.gcd_dvd_right g0 w2.natAbs)
    exact int_dvd_of_nat_coprime hcop_d2_w1 hd2_w1s2
  set w1' : ℤ := w1 / (d1 : ℤ)
  set w2' : ℤ := w2 / (d2 : ℤ)
  set m0' : ℤ := m0 * (g0' : ℤ)
  set s1' : ℤ := s1 / (d1 : ℤ)
  set s2' : ℤ := s2 / (d2 : ℤ)
  set w0'' : ℤ := w0 / (g0 : ℤ)
  set s0'' : ℤ := s0 / (g0 : ℤ)
  have hw1_eq : (d1 : ℤ) * w1' = w1 := Int.mul_ediv_cancel' hd1_w1
  have hw2_eq : (d2 : ℤ) * w2' = w2 := Int.mul_ediv_cancel' hd2_w2
  have hs1_eq : (d1 : ℤ) * s1' = s1 := Int.mul_ediv_cancel' hd1_s1
  have hs2_eq : (d2 : ℤ) * s2' = s2 := Int.mul_ediv_cancel' hd2_s2
  have hw0_eq : (g0 : ℤ) * w0'' = w0 := Int.mul_ediv_cancel' hg0_w0
  have hs0_eq : (g0 : ℤ) * s0'' = s0 := Int.mul_ediv_cancel' hg0_s0
  have hw1'_pos : 0 < w1' :=
    pos_of_mul_pos_right (by rwa [hw1_eq]) (by exact_mod_cast (Nat.zero_le d1))
  have hw2'_pos : 0 < w2' :=
    pos_of_mul_pos_right (by rwa [hw2_eq]) (by exact_mod_cast (Nat.zero_le d2))
  have hw0''_pos : 0 < w0'' :=
    pos_of_mul_pos_right (by rwa [hw0_eq]) (by exact_mod_cast (Nat.zero_le g0))
  have hm0'_ne : m0' ≠ 0 := mul_ne_zero hm0 (by exact_mod_cast (by omega : g0' ≠ 0))
  have hw1_abs : d1 * w1'.natAbs = w1.natAbs := by
    have := congr_arg Int.natAbs hw1_eq
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  have hw2_abs : d2 * w2'.natAbs = w2.natAbs := by
    have := congr_arg Int.natAbs hw2_eq
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  have hs1_abs : d1 * s1'.natAbs = s1.natAbs := by
    have := congr_arg Int.natAbs hs1_eq
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  have hs2_abs : d2 * s2'.natAbs = s2.natAbs := by
    have := congr_arg Int.natAbs hs2_eq
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  have hw12'_cop : Nat.Coprime w1'.natAbs w2'.natAbs := by
    have hdvd1 : w1'.natAbs ∣ w1.natAbs := ⟨d1, by rw [mul_comm]; exact hw1_abs.symm⟩
    have hdvd2 : w2'.natAbs ∣ w2.natAbs := ⟨d2, by rw [mul_comm]; exact hw2_abs.symm⟩
    exact (hw12.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2
  have hg0'_cop_w1' : Nat.Coprime g0' w1'.natAbs := by
    refine Nat.coprime_of_dvd' fun p hp hpg hpw1' => ?_
    have hp_d1_g0 : p * d1 ∣ g0 := by
      obtain ⟨c, hc⟩ := hpg
      rw [← hd12g0_eq, hc]
      exact ⟨d2 * c, by ring⟩
    have hp_d1_w1 : p * d1 ∣ w1.natAbs := by
      obtain ⟨c, hc⟩ := hpw1'
      rw [← hw1_abs, hc]
      exact ⟨c, by ring⟩
    have hle : p * d1 ≤ d1 := Nat.le_of_dvd hd1_pos (Nat.dvd_gcd hp_d1_g0 hp_d1_w1)
    have h2 : 2 * d1 ≤ p * d1 := Nat.mul_le_mul_right d1 hp.two_le
    omega
  have hg0'_cop_w2' : Nat.Coprime g0' w2'.natAbs := by
    refine Nat.coprime_of_dvd' fun p hp hpg hpw2' => ?_
    have hp_d2_g0 : p * d2 ∣ g0 := by
      obtain ⟨c, hc⟩ := hpg
      rw [← hd12g0_eq, hc]
      exact ⟨d1 * c, by ring⟩
    have hp_d2_w2 : p * d2 ∣ w2.natAbs := by
      obtain ⟨c, hc⟩ := hpw2'
      rw [← hw2_abs, hc]
      exact ⟨c, by ring⟩
    have hle : p * d2 ≤ d2 := Nat.le_of_dvd hd2_pos (Nat.dvd_gcd hp_d2_g0 hp_d2_w2)
    have h2 : 2 * d2 ≤ p * d2 := Nat.mul_le_mul_right d2 hp.two_le
    omega
  have hout' : IsOuterTriple w1' w2' m0' := by
    refine ⟨hw1'_pos, hw2'_pos, hm0'_ne, hw12'_cop, ?_⟩
    have hdvd12 : (w1' * w2').natAbs ∣ (w1 * w2).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      exact Nat.mul_dvd_mul ⟨d1, by rw [mul_comm]; exact hw1_abs.symm⟩
        ⟨d2, by rw [mul_comm]; exact hw2_abs.symm⟩
    have hm0_cop' : Nat.Coprime m0.natAbs (w1' * w2').natAbs :=
      hm0_w12.coprime_dvd_right hdvd12
    have hg0'_cop' : Nat.Coprime g0' (w1' * w2').natAbs := by
      rw [Int.natAbs_mul]; exact hg0'_cop_w1'.mul_right hg0'_cop_w2'
    dsimp [m0']; rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact hm0_cop'.mul_left hg0'_cop'
  have hlin'_eq : w1' * s2' + w2' * s1' = m0' * w0'' := by
    have hd12_ne : ((d1 * d2 : ℕ) : ℤ) ≠ 0 :=
      by exact_mod_cast (Nat.mul_pos hd1_pos hd2_pos).ne'
    apply mul_left_cancel₀ hd12_ne
    have hg0_cast : ((d1 * d2 : ℕ) : ℤ) * (g0' : ℤ) = (g0 : ℤ) := by exact_mod_cast hd12g0_eq
    calc ((d1 * d2 : ℕ) : ℤ) * (w1' * s2' + w2' * s1')
        = ((d1 : ℤ) * w1') * ((d2 : ℤ) * s2') + ((d2 : ℤ) * w2') * ((d1 : ℤ) * s1') := by
            push_cast; ring
      _ = w1 * s2 + w2 * s1 := by rw [hw1_eq, hs2_eq, hw2_eq, hs1_eq]
      _ = m0 * w0 := hlin_eq
      _ = m0 * ((g0 : ℤ) * w0'') := by rw [← hw0_eq]
      _ = m0 * ((((d1 * d2 : ℕ) : ℤ) * (g0' : ℤ)) * w0'') := by rw [← hg0_cast]
      _ = ((d1 * d2 : ℕ) : ℤ) * (m0' * w0'') := by dsimp [m0']; ring
  have hcross'_eq : s1' * s2' + d * u0 ^ 2 * w1' * w2' = -m0' * s0'' := by
    have hd12_ne : ((d1 * d2 : ℕ) : ℤ) ≠ 0 :=
      by exact_mod_cast (Nat.mul_pos hd1_pos hd2_pos).ne'
    apply mul_left_cancel₀ hd12_ne
    have hg0_cast : ((d1 * d2 : ℕ) : ℤ) * (g0' : ℤ) = (g0 : ℤ) := by exact_mod_cast hd12g0_eq
    calc ((d1 * d2 : ℕ) : ℤ) * (s1' * s2' + d * u0 ^ 2 * w1' * w2')
        = ((d1 : ℤ) * s1') * ((d2 : ℤ) * s2') +
            d * u0 ^ 2 * ((d1 : ℤ) * w1') * ((d2 : ℤ) * w2') := by push_cast; ring
      _ = s1 * s2 + d * u0 ^ 2 * w1 * w2 := by rw [hs1_eq, hs2_eq, hw1_eq, hw2_eq]
      _ = -m0 * s0 := hcross_eq
      _ = -m0 * ((g0 : ℤ) * s0'') := by rw [← hs0_eq]
      _ = -m0 * ((((d1 * d2 : ℕ) : ℤ) * (g0' : ℤ)) * s0'') := by rw [← hg0_cast]
      _ = ((d1 * d2 : ℕ) : ℤ) * (-m0' * s0'') := by dsimp [m0']; ring
  have hsq1' : m0' ∣ (s1' ^ 2 - d * u0 ^ 2 * w1' ^ 2) := by
    have hdvd_w2' : m0' ∣ w2' * (s1' ^ 2 - d * u0 ^ 2 * w1' ^ 2) := by
      refine ⟨s1' * w0'' + w1' * s0'', ?_⟩
      calc w2' * (s1' ^ 2 - d * u0 ^ 2 * w1' ^ 2)
          = s1' * (w1' * s2' + w2' * s1') - w1' * (s1' * s2' + d * u0 ^ 2 * w1' * w2') := by ring
        _ = s1' * (m0' * w0'') - w1' * (-m0' * s0'') := by rw [hlin'_eq, hcross'_eq]
        _ = m0' * (s1' * w0'' + w1' * s0'') := by ring
    have hm0'_w2' : Nat.Coprime m0'.natAbs w2'.natAbs := by
      have hc := hout'.2.2.2.2; rw [Int.natAbs_mul w1' w2'] at hc
      exact hc.coprime_dvd_right (Nat.dvd_mul_left _ _)
    exact int_dvd_of_nat_coprime hm0'_w2' hdvd_w2'
  have hs0w0'' : Nat.Coprime s0''.natAbs w0''.natAbs := by
    have hs0_abs : g0 * s0''.natAbs = s0.natAbs := by
      have := congr_arg Int.natAbs hs0_eq
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have hw0_abs : g0 * w0''.natAbs = w0.natAbs := by
      have := congr_arg Int.natAbs hw0_eq
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have hgcd_eq : g0 * Nat.gcd s0''.natAbs w0''.natAbs = g0 * 1 := by
      rw [← Nat.gcd_mul_left, hs0_abs, hw0_abs, mul_one]
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hg0_pos hgcd_eq)
  have hw0'_div : innerW0 w1' w2' m0' s1' s2' = w0'' := by
    unfold innerW0; rw [hlin'_eq, mul_comm]; exact Int.mul_ediv_cancel _ hm0'_ne
  have hs0'_div : innerS0 d w1' w2' m0' u0 s1' s2' = s0'' := by
    unfold innerS0
    have : -(s1' * s2' + d * u0 ^ 2 * w1' * w2') = s0'' * m0' := by
      linarith only [hcross'_eq]
    rw [this]; exact Int.mul_ediv_cancel _ hm0'_ne
  have hs0w0'_cop : Nat.Coprime (innerS0 d w1' w2' m0' u0 s1' s2').natAbs
      (innerW0 w1' w2' m0' s1' s2').natAbs := by
    rwa [hw0'_div, hs0'_div]
  have ⟨hs1'w1', hs2'w2'⟩ := coprime_s1w1_s2w2_of_coprime_s0w0 hout'
    ⟨w0'', hlin'_eq⟩ hsq1' hs0w0'_cop
  have hs1'u0 : Nat.Coprime s1'.natAbs u0.natAbs :=
    hs1u0.coprime_dvd_left ⟨d1, by rw [mul_comm]; exact hs1_abs.symm⟩
  have hs2'u0 : Nat.Coprime s2'.natAbs u0.natAbs :=
    hs2u0.coprime_dvd_left ⟨d2, by rw [mul_comm]; exact hs2_abs.symm⟩
  have hin' : IsInnerTriple d w1' w2' m0' u0 s1' s2' := by
    refine ⟨hu0, ⟨w0'', hlin'_eq⟩, ?_, hsq1', ?_, ?_, hs0w0'_cop⟩
    · change 0 < innerW0 w1' w2' m0' s1' s2'; rwa [hw0'_div]
    · rw [Int.natAbs_mul]; exact hs1'u0.mul_right hs1'w1'
    · rw [Int.natAbs_mul]; exact hs2'u0.mul_right hs2'w2'
  set t' := extendInner d w1' w2' m0' u0 s1' s2'
  have ht'_tup : IsTorsorTuple d t' := isTorsorTuple_extendInner hd hout' hin'
  have hg0'_dvd : g0' ∣ t'.m0.natAbs := by
    change g0' ∣ (m0 * (g0' : ℤ)).natAbs
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_left _ _
  set S_scale : ℕ := d1 ^ 2 * d2 ^ 2 * g0'
  have hS_pos : 1 ≤ S_scale :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hd1_pos) (Nat.pow_pos hd2_pos)) hg0'_pos
  set t0 := extendInner d w1 w2 m0 u0 s1 s2
  have ht0_w0 : t0.w0 = w0 := rfl
  have ht0_s0 : t0.s0 = s0 := rfl
  have ht'_w0 : t'.w0 = w0'' := hw0'_div
  have ht'_s0 : t'.s0 = s0'' := hs0'_div
  have hg0_z : (g0 : ℤ) = (d1 : ℤ) * (d2 : ℤ) * (g0' : ℤ) := by exact_mod_cast hd12g0_eq.symm
  have hS_z : (S_scale : ℤ) = (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2 * (g0' : ℤ) := by
    dsimp [S_scale]
  have hphi_s : t0.phi.natAbs = S_scale * t'.phi.natAbs := by
    have : t0.phi = (S_scale : ℤ) * t'.phi := by
      unfold RawTorsor.phi
      change u0 ^ 2 * t0.w0 * w1 * w2 = (S_scale : ℤ) * (u0 ^ 2 * t'.w0 * w1' * w2')
      rw [ht0_w0, ht'_w0, ← hw0_eq, ← hw1_eq, ← hw2_eq, hg0_z, hS_z]; ring
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
  have hpsi0_s : t0.psi0.natAbs = S_scale * t'.psi0.natAbs := by
    have : t0.psi0 = (S_scale : ℤ) * t'.psi0 := by
      unfold RawTorsor.psi0
      change u0 * w1 * w2 * t0.s0 = (S_scale : ℤ) * (u0 * w1' * w2' * t'.s0)
      rw [ht0_s0, ht'_s0, ← hs0_eq, ← hw1_eq, ← hw2_eq, hg0_z, hS_z]; ring
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
  have hpsi1_s : t0.psi1.natAbs = S_scale * t'.psi1.natAbs := by
    have : t0.psi1 = (S_scale : ℤ) * t'.psi1 := by
      unfold RawTorsor.psi1
      change u0 * t0.w0 * w2 * s1 = (S_scale : ℤ) * (u0 * t'.w0 * w2' * s1')
      rw [ht0_w0, ht'_w0, ← hw0_eq, ← hw2_eq, ← hs1_eq, hg0_z, hS_z]; ring
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
  have hpsi2_s : t0.psi2.natAbs = S_scale * t'.psi2.natAbs := by
    have : t0.psi2 = (S_scale : ℤ) * t'.psi2 := by
      unfold RawTorsor.psi2
      change u0 * t0.w0 * w1 * s2 = (S_scale : ℤ) * (u0 * t'.w0 * w1' * s2')
      rw [ht0_w0, ht'_w0, ← hw0_eq, ← hw1_eq, ← hs2_eq, hg0_z, hS_z]; ring
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
  have hth0_s : t0.theta0.natAbs = S_scale * t'.theta0.natAbs := by
    have : t0.theta0 = (S_scale : ℤ) * t'.theta0 := by
      unfold RawTorsor.theta0
      change t0.w0 * s1 * s2 = (S_scale : ℤ) * (t'.w0 * s1' * s2')
      rw [ht0_w0, ht'_w0, ← hw0_eq, ← hs1_eq, ← hs2_eq, hg0_z, hS_z]; ring
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
  have hth1_s : t0.theta1.natAbs = S_scale * t'.theta1.natAbs := by
    have : t0.theta1 = (S_scale : ℤ) * t'.theta1 := by
      unfold RawTorsor.theta1
      change w1 * t0.s0 * s2 = (S_scale : ℤ) * (w1' * t'.s0 * s2')
      rw [ht0_s0, ht'_s0, ← hs0_eq, ← hw1_eq, ← hs2_eq, hg0_z, hS_z]; ring
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
  have hth2_s : t0.theta2.natAbs = S_scale * t'.theta2.natAbs := by
    have : t0.theta2 = (S_scale : ℤ) * t'.theta2 := by
      unfold RawTorsor.theta2
      change w2 * t0.s0 * s1 = (S_scale : ℤ) * (w2' * t'.s0 * s1')
      rw [ht0_s0, ht'_s0, ← hs0_eq, ← hw2_eq, ← hs1_eq, hg0_z, hS_z]; ring
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]
  have hch_scale : t0.chamberHeight k = S_scale * t'.chamberHeight k := by
    fin_cases k <;> {
      unfold RawTorsor.chamberHeight; dsimp only
      rw [hphi_s, hpsi0_s, hpsi1_s, hpsi2_s]
      try rw [hth0_s]
      try rw [hth1_s]
      try rw [hth2_s]
      simp only [← Nat.mul_max_mul_left]
    }
  have ht0_height_le : (t0.chamberHeight k : ℝ) ≤ B := by
    have hch := coneHeight3D_toCone3D_eq (t := t0) k hB_pos hu0 hw0 hw1 hw2 hm0 hlin_eq hcross_eq
    have hle1 : (t0.chamberHeight k : ℝ) / B ≤ 1 := hch ▸ hgood.1.2.2
    exact (div_le_one hB_pos).mp hle1
  have ht'_ge1 : 1 ≤ t'.chamberHeight k := torsor_chamberHeight_ge_one ht'_tup k
  have hS_le_t0 : S_scale ≤ t0.chamberHeight k := by
    rw [hch_scale]; exact Nat.le_mul_of_pos_right S_scale ht'_ge1
  have hS_le_B_r : (S_scale : ℝ) ≤ B :=
    le_trans (by exact_mod_cast hS_le_t0) ht0_height_le
  have hS_le_fl : S_scale ≤ ⌊B⌋₊ := Nat.le_floor hS_le_B_r
  have ht'_le_div : (t'.chamberHeight k : ℝ) ≤ B / (S_scale : ℝ) := by
    have hS_pos_r : (0 : ℝ) < (S_scale : ℝ) := by exact_mod_cast hS_pos
    rw [le_div_iff₀ hS_pos_r, mul_comm]
    rw [hch_scale, Nat.cast_mul] at ht0_height_le
    exact ht0_height_le
  exact ⟨hg0_pos, hd1_pos, hd2_pos, hg0'_pos, hd12g0_eq,
    hd1_w1, hd2_w2, hd1_s1, hd2_s2, ht'_tup, hg0'_dvd,
    hS_pos, hS_le_fl, ht'_le_div⟩

/-- Primary Möbius truncation (`k₀ ≤ sieveT0 B`) on `goodFiber` with `O_d(B)` error. -/
theorem abs_goodFiber_sub_k0_sieve_le {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C_k0 : ℝ, 0 < C_k0 ∧ ∀ (k : Fin 3) (B : ℝ), 16 ≤ B →
      |∑ o ∈ outerPolytopeFinset B (shaveT3 B),
        ((#(goodFiber d B k o.1 o.2.1 o.2.2) : ℝ) -
          ∑ k0 ∈ Finset.Icc 1 (sieveT0 B),
            (μ k0 : ℝ) * (#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ))| ≤
        C_k0 * B := by
  have hd_ne : d ≠ 0 := fun h0 => hd ⟨0, by rw [h0]; ring⟩
  obtain ⟨C_div, hC_div_pos, hdiv_bound⟩ := card_torsor_div_le hd
  obtain ⟨C_r1, hC_r1_pos, hsum_r1⟩ := sum_nuMod_rpow_neg_le hd (α := 7 / 6) (by norm_num)
  obtain ⟨C_r2, hC_r2_pos, hsum_r2⟩ := sum_nuMod_rpow_neg_le hd (α := 13 / 12) (by norm_num)
  set C_sub : ℝ := (((4 * d.natAbs) ^ (4 * d.natAbs) : ℕ) : ℝ)
  set S_k : ℝ := 1 / (1 - (2 : ℝ) ^ (1 - (23 / 12 : ℝ)))
  set S_m : ℝ := 1 / (1 - (2 : ℝ) ^ (1 - (2 : ℝ)))
  have hSk_pos : 0 < S_k := by
    dsimp [S_k]
    have : (2 : ℝ) ^ (1 - (23 / 12 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    exact div_pos zero_lt_one (by linarith)
  have hSm_pos : 0 < S_m := by
    dsimp [S_m]
    have : (2 : ℝ) ^ (1 - (2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    exact div_pos zero_lt_one (by linarith)
  refine ⟨512 * C_div * (C_sub + 1) * S_k ^ 2 * S_m ^ 2 * C_r1 * C_r2, by positivity, ?_⟩
  intro k B hB
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hL2 : 2 < Real.log B := hcut.1
  have hT3_ge1 : 1 ≤ shaveT3 B := hcut.2.2.2.2.1
  set T0 : ℕ := sieveT0 B
  have hT0_pos : 1 ≤ T0 := hcut.2.2.2.2.2.2.1
  have hT0_lo : (Real.log B) ^ (400 : ℕ) / 2 ≤ (T0 : ℝ) := hcut.2.2.2.2.2.2.2.1
  set OSet := outerPolytopeFinset B (shaveT3 B)
  let tailSet : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × ℕ) :=
    (OSet.sigma (fun o => semiGoodFiber d B k o.1 o.2.1 o.2.2)).biUnion fun op =>
      (((Nat.gcd (innerS0 d op.1.1 op.1.2.1 op.1.2.2 op.2.1 op.2.2.1 op.2.2.2).natAbs
        (innerW0 op.1.1 op.1.2.1 op.1.2.2 op.2.2.1 op.2.2.2).natAbs).divisors.filter
          (fun k0 => T0 < k0)).image (fun k0 => (op.1, op.2, k0)))
  have hdiff_le_tail :
      |∑ o ∈ OSet,
        ((#(goodFiber d B k o.1 o.2.1 o.2.2) : ℝ) -
          ∑ k0 ∈ Finset.Icc 1 T0,
            (μ k0 : ℝ) * (#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ))| ≤
        (#tailSet : ℝ) := by
    have hper_o : ∀ o ∈ OSet,
        |(#(goodFiber d B k o.1 o.2.1 o.2.2) : ℝ) -
          ∑ k0 ∈ Finset.Icc 1 T0,
            (μ k0 : ℝ) * (#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ)| ≤
        ∑ p ∈ semiGoodFiber d B k o.1 o.2.1 o.2.2,
          ∑ _k0 ∈ (Nat.gcd (innerS0 d o.1 o.2.1 o.2.2 p.1 p.2.1 p.2.2).natAbs
            (innerW0 o.1 o.2.1 o.2.2 p.2.1 p.2.2).natAbs).divisors.filter (fun k0 => T0 < k0),
            (1 : ℝ) := by
      intro o ho_mem
      have ho : IsOuterPolytope B (shaveT3 B) o.1 o.2.1 o.2.2 :=
        (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
      set SF := semiGoodFiber d B k o.1 o.2.1 o.2.2
      let g0_fn : ℤ × ℤ × ℤ → ℕ := fun p =>
        Nat.gcd (innerS0 d o.1 o.2.1 o.2.2 p.1 p.2.1 p.2.2).natAbs
          (innerW0 o.1 o.2.1 o.2.2 p.2.1 p.2.2).natAbs
      have hgf_eq : (#(goodFiber d B k o.1 o.2.1 o.2.2) : ℝ) =
          ∑ p ∈ SF, (if g0_fn p = 1 then (1 : ℝ) else 0) := by
        unfold goodFiber
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [g0_fn]
        by_cases hc : Nat.Coprime (innerS0 d o.1 o.2.1 o.2.2 p.1 p.2.1 p.2.2).natAbs
            (innerW0 o.1 o.2.1 o.2.2 p.2.1 p.2.2).natAbs
        · rw [if_pos hc, if_pos (Nat.coprime_iff_gcd_eq_one.mp hc)]; norm_num
        · rw [if_neg hc, if_neg (fun h => hc (Nat.coprime_iff_gcd_eq_one.mpr h))]; norm_num
      have hsieve_eq : ∑ k0 ∈ Finset.Icc 1 T0,
            (μ k0 : ℝ) * (#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ) =
          ∑ p ∈ SF, ∑ k0 ∈ (Finset.Icc 1 T0).filter (fun k0 => k0 ∣ g0_fn p), (μ k0 : ℝ) := by
        have h1 : ∀ k0, (μ k0 : ℝ) * (#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ) =
            ∑ p ∈ SF, if k0 ∣ g0_fn p then (μ k0 : ℝ) else 0 := fun k0 => by
          unfold semiGoodFiberDivK0
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp [g0_fn]; split_ifs <;> simp
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_filter]
      rw [hgf_eq, hsieve_eq, ← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p hp => ?_)
      have hp_base := (Finset.mem_filter.mp hp).1
      unfold baseFiber at hp_base
      have hp_cond := (Finset.mem_filter.mp hp_base).2
      have hw0_pos := (pos_u0_and_w0_of_cone3D hB_pos ho.1 hp_cond.2.1 hp_cond.1.1).2
      have hg0_pos : 1 ≤ g0_fn p :=
        Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) (Int.natAbs_pos.mpr hw0_pos.ne')
      exact abs_moebius_trunc_sub_le hg0_pos
    calc |∑ o ∈ OSet,
            ((#(goodFiber d B k o.1 o.2.1 o.2.2) : ℝ) -
              ∑ k0 ∈ Finset.Icc 1 T0,
                (μ k0 : ℝ) * (#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ))|
        ≤ ∑ o ∈ OSet,
            |(#(goodFiber d B k o.1 o.2.1 o.2.2) : ℝ) -
              ∑ k0 ∈ Finset.Icc 1 T0,
                (μ k0 : ℝ) * (#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ o ∈ OSet, ∑ p ∈ semiGoodFiber d B k o.1 o.2.1 o.2.2,
            ∑ _k0 ∈ (Nat.gcd (innerS0 d o.1 o.2.1 o.2.2 p.1 p.2.1 p.2.2).natAbs
              (innerW0 o.1 o.2.1 o.2.2 p.2.1 p.2.2).natAbs).divisors.filter (fun k0 => T0 < k0),
              (1 : ℝ) := Finset.sum_le_sum hper_o
      _ = (#tailSet : ℝ) := by
          dsimp [tailSet]
          rw [Finset.card_biUnion]
          · rw [Nat.cast_sum, Finset.sum_sigma]
            refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun p _ => ?_
            dsimp only
            have hinj_img : Function.Injective (fun k0 : ℕ => (o, p, k0)) :=
              fun a b h => by injection h with _ h2; injection h2
            rw [Finset.card_image_of_injective _ hinj_img, Finset.sum_const, nsmul_eq_mul, mul_one]
          · intro x _ y _ hxy
            refine Finset.disjoint_left.mpr fun z hz1 hz2 => hxy ?_
            rw [Finset.mem_image] at hz1 hz2
            rcases hz1 with ⟨k1, _, rfl⟩
            rcases hz2 with ⟨k2, _, heq⟩
            injection heq with h1 h2
            injection h2 with h2a _
            cases x; cases y; dsimp at h1 h2a; subst h1; subst h2a; rfl
  set NB : ℕ := ⌊B⌋₊
  let Idx6 : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    ((Finset.Icc 1 NB ×ˢ (Finset.Icc 1 NB ×ˢ Finset.Icc 1 NB)) ×ˢ
      (Finset.Icc 1 NB ×ˢ (Finset.Icc 1 NB ×ˢ Finset.Icc 1 NB))).filter fun idx =>
        T0 < idx.1.1 * idx.1.2.1 * idx.1.2.2 ∧
        (idx.1.1 * idx.2.1) ^ 2 * (idx.1.2.1 * idx.2.2.1) ^ 2 * (idx.1.2.2 * idx.2.2.2) ≤ NB
  let torsorFib : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Finset RawTorsor := fun idx =>
    let d1 := idx.1.1 * idx.2.1
    let d2 := idx.1.2.1 * idx.2.2.1
    let g0' := idx.1.2.2 * idx.2.2.2
    let X := B / ((d1 ^ 2 * d2 ^ 2 * g0' : ℕ) : ℝ)
    (torsorSearchBox X).filter fun t' =>
      IsTorsorTuple d t' ∧ (t'.chamberHeight k : ℝ) ≤ X ∧ g0' ∣ t'.m0.natAbs
  have hinj_tail : #tailSet ≤ #(Idx6.sigma torsorFib) := by
    let fwd : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × ℕ →
        Sigma (fun _ : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => RawTorsor) := fun z =>
      let w1 := z.1.1; let w2 := z.1.2.1; let m0 := z.1.2.2
      let u0 := z.2.1.1; let s1 := z.2.1.2.1; let s2 := z.2.1.2.2
      let k0 := z.2.2
      let g0 := Nat.gcd (innerS0 d w1 w2 m0 u0 s1 s2).natAbs (innerW0 w1 w2 m0 s1 s2).natAbs
      let d1 := Nat.gcd g0 w1.natAbs
      let d2 := Nat.gcd g0 w2.natAbs
      let g0' := g0 / (d1 * d2)
      let k1 := Nat.gcd k0 d1
      let k2 := Nat.gcd (k0 / k1) d2
      let k3 := (k0 / k1) / k2
      let m1 := d1 / k1
      let m2 := d2 / k2
      let m3 := g0' / k3
      let t' := extendInner d (w1 / (d1 : ℤ)) (w2 / (d2 : ℤ)) (m0 * (g0' : ℤ))
        u0 (s1 / (d1 : ℤ)) (s2 / (d2 : ℤ))
      ⟨((k1, k2, k3), (m1, m2, m3)), t'⟩
    refine Finset.card_le_card_of_injOn fwd ?_ ?_
    · intro z hz
      dsimp [tailSet] at hz
      rw [Finset.mem_coe, Finset.mem_biUnion] at hz
      rcases hz with ⟨⟨o, p⟩, hop_mem, hz_img⟩
      rw [Finset.mem_sigma] at hop_mem
      rw [Finset.mem_image] at hz_img
      rcases hz_img with ⟨k0, hk0_filt, rfl⟩
      dsimp only at hop_mem hk0_filt ⊢
      rw [Finset.mem_filter, Nat.mem_divisors] at hk0_filt
      rcases hk0_filt with ⟨⟨hk0_dvd, _⟩, hk0_gt⟩
      have ho : IsOuterPolytope B (shaveT3 B) o.1 o.2.1 o.2.2 :=
        (mem_outerPolytopeFinset hB1 hT3_ge1).mp hop_mem.1
      obtain ⟨hg0_pos, hd1_pos, hd2_pos, hg0'_pos, hd12g0_eq,
        _, _, _, _, ht'_tup, hg0'_dvd,
        hS_pos, hS_le_fl, ht'_le_div⟩ := divideDown_semiGood_spec hd hB ho hop_mem.2
      set g0 := Nat.gcd (innerS0 d o.1 o.2.1 o.2.2 p.1 p.2.1 p.2.2).natAbs
        (innerW0 o.1 o.2.1 o.2.2 p.2.1 p.2.2).natAbs
      set d1 := Nat.gcd g0 o.1.natAbs
      set d2 := Nat.gcd g0 o.2.1.natAbs
      set g0' := g0 / (d1 * d2)
      set k1 := Nat.gcd k0 d1
      have hk1_pos : 1 ≤ k1 := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hd1_pos
      have hk0_pos : 1 ≤ k0 := le_trans hT0_pos hk0_gt.le
      have hk1_k0 : k1 ∣ k0 := Nat.gcd_dvd_left _ _
      have hk1_d1 : k1 ∣ d1 := Nat.gcd_dvd_right _ _
      set q1 := k0 / k1
      have hq1_eq : k1 * q1 = k0 := Nat.mul_div_cancel' hk1_k0
      have hq1_pos : 1 ≤ q1 := pos_of_mul_eq_pos hq1_eq hk0_pos
      set m1 := d1 / k1
      have hm1_eq : k1 * m1 = d1 := Nat.mul_div_cancel' hk1_d1
      have hm1_pos : 1 ≤ m1 := pos_of_mul_eq_pos hm1_eq hd1_pos
      have hcop_q1_m1 : Nat.Coprime q1 m1 := by
        have hgcd_eq : k1 * Nat.gcd q1 m1 = k1 * 1 := by
          rw [← Nat.gcd_mul_left, hq1_eq, hm1_eq, mul_one]
        exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hk1_pos hgcd_eq)
      have hq1_dvd_d2g0' : q1 ∣ d2 * g0' := by
        have hmul : k1 * q1 ∣ k1 * (m1 * (d2 * g0')) := by
          rw [hq1_eq, ← mul_assoc, hm1_eq, ← mul_assoc, hd12g0_eq]; exact hk0_dvd
        exact hcop_q1_m1.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hk1_pos).mp hmul)
      set k2 := Nat.gcd q1 d2
      have hk2_pos : 1 ≤ k2 := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hd2_pos
      set k3 := q1 / k2
      have hk3_eq : k2 * k3 = q1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hk3_pos : 1 ≤ k3 := pos_of_mul_eq_pos hk3_eq hq1_pos
      set m2 := d2 / k2
      have hm2_eq : k2 * m2 = d2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hm2_pos : 1 ≤ m2 := pos_of_mul_eq_pos hm2_eq hd2_pos
      have hcop_k3_m2 : Nat.Coprime k3 m2 := by
        have hgcd_eq : k2 * Nat.gcd k3 m2 = k2 * 1 := by
          rw [← Nat.gcd_mul_left, hk3_eq, hm2_eq, mul_one]
        exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hk2_pos hgcd_eq)
      have hk3_dvd_g0' : k3 ∣ g0' := by
        have hmul : k2 * k3 ∣ k2 * (m2 * g0') := by
          rw [hk3_eq, ← mul_assoc, hm2_eq]; exact hq1_dvd_d2g0'
        exact hcop_k3_m2.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hk2_pos).mp hmul)
      set m3 := g0' / k3
      have hm3_eq : k3 * m3 = g0' := Nat.mul_div_cancel' hk3_dvd_g0'
      have hm3_pos : 1 ≤ m3 := pos_of_mul_eq_pos hm3_eq hg0'_pos
      have hk123 : k1 * k2 * k3 = k0 := by rw [mul_assoc, hk3_eq, hq1_eq]
      have hd1_le : d1 ≤ NB :=
        le_trans (Nat.le_of_dvd hS_pos ⟨d1 * d2 ^ 2 * g0', by ring⟩) hS_le_fl
      have hd2_le : d2 ≤ NB :=
        le_trans (Nat.le_of_dvd hS_pos ⟨d1 ^ 2 * d2 * g0', by ring⟩) hS_le_fl
      have hg0'_le : g0' ≤ NB :=
        le_trans (Nat.le_of_dvd hS_pos ⟨d1 ^ 2 * d2 ^ 2, by ring⟩) hS_le_fl
      have hk1_le : k1 ≤ NB := le_trans (Nat.le_of_dvd hd1_pos hk1_d1) hd1_le
      have hm1_le : m1 ≤ NB := le_trans (Nat.le_of_dvd hd1_pos ⟨k1, by rw [mul_comm]; exact hm1_eq.symm⟩) hd1_le
      have hk2_le : k2 ≤ NB := le_trans (Nat.le_of_dvd hd2_pos (Nat.gcd_dvd_right _ _)) hd2_le
      have hm2_le : m2 ≤ NB := le_trans (Nat.le_of_dvd hd2_pos ⟨k2, by rw [mul_comm]; exact hm2_eq.symm⟩) hd2_le
      have hk3_le : k3 ≤ NB := le_trans (Nat.le_of_dvd hg0'_pos hk3_dvd_g0') hg0'_le
      have hm3_le : m3 ≤ NB := le_trans (Nat.le_of_dvd hg0'_pos ⟨k3, by rw [mul_comm]; exact hm3_eq.symm⟩) hg0'_le
      rw [Finset.mem_coe, Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · dsimp only [Idx6, fwd]
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨⟨hk1_pos, hk1_le⟩, ⟨hk2_pos, hk2_le⟩, ⟨hk3_pos, hk3_le⟩⟩,
          ⟨⟨hm1_pos, hm1_le⟩, ⟨hm2_pos, hm2_le⟩, ⟨hm3_pos, hm3_le⟩⟩⟩, ?_, ?_⟩
        · change T0 < k1 * k2 * k3; rwa [hk123]
        · change (k1 * m1) ^ 2 * (k2 * m2) ^ 2 * (k3 * m3) ≤ NB
          rwa [hm1_eq, hm2_eq, hm3_eq]
      · dsimp only [torsorFib, fwd]
        change extendInner d (o.1 / (d1 : ℤ)) (o.2.1 / (d2 : ℤ)) (o.2.2 * (g0' : ℤ))
            p.1 (p.2.1 / (d1 : ℤ)) (p.2.2 / (d2 : ℤ)) ∈
          (torsorSearchBox (B / (((k1 * m1) ^ 2 * (k2 * m2) ^ 2 * (k3 * m3) : ℕ) : ℝ))).filter _
        rw [hm1_eq, hm2_eq, hm3_eq, Finset.mem_filter]
        exact ⟨mem_torsorSearchBox ht'_tup ht'_le_div, ht'_tup, ht'_le_div, hg0'_dvd⟩
    · intro za hza zb hzb heq
      rw [Finset.mem_coe] at hza hzb
      dsimp [tailSet] at hza hzb
      rw [Finset.mem_biUnion] at hza hzb
      rcases hza with ⟨⟨oa, pa⟩, hopa, hza_img⟩
      rcases hzb with ⟨⟨ob, pb⟩, hopb, hzb_img⟩
      rw [Finset.mem_sigma] at hopa hopb
      rw [Finset.mem_image] at hza_img hzb_img
      rcases hza_img with ⟨k0a, hk0a_f, rfl⟩
      rcases hzb_img with ⟨k0b, hk0b_f, rfl⟩
      dsimp only at hopa hopb hk0a_f hk0b_f heq ⊢
      rw [Finset.mem_filter, Nat.mem_divisors] at hk0a_f hk0b_f
      have hoa := (mem_outerPolytopeFinset hB1 hT3_ge1).mp hopa.1
      have hob := (mem_outerPolytopeFinset hB1 hT3_ge1).mp hopb.1
      have hspeca := divideDown_semiGood_spec hd hB hoa hopa.2
      have hspecb := divideDown_semiGood_spec hd hB hob hopb.2
      dsimp [fwd] at heq
      injection heq with hidx ht_eq
      injection hidx with hk_eq hm_eq
      injection hk_eq with hk1_eq hk23_eq
      injection hk23_eq with hk2_eq hk3_eq
      injection hm_eq with hm1_eq hm23_eq
      injection hm23_eq with hm2_eq hm3_eq
      have hrec : ∀ {k0 g0 w1N w2N : ℕ},
          1 ≤ g0 → k0 ∣ g0 →
          let d1 := Nat.gcd g0 w1N
          let d2 := Nat.gcd g0 w2N
          Nat.Coprime w1N w2N →
          let g0' := g0 / (d1 * d2)
          let k1 := Nat.gcd k0 d1
          let k2 := Nat.gcd (k0 / k1) d2
          let k3 := (k0 / k1) / k2
          let m1 := d1 / k1
          let m2 := d2 / k2
          let m3 := g0' / k3
          k1 * k2 * k3 = k0 ∧ k1 * m1 = d1 ∧ k2 * m2 = d2 ∧ k3 * m3 = g0' := by
        intro k0 g0 w1N w2N hg0 hk0_dvd d1 d2 hw12 g0' k1 k2 k3 m1 m2 m3
        have hd1_pos : 1 ≤ d1 := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hg0
        have hk1_pos : 1 ≤ k1 := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hd1_pos
        have hq1 : k1 * (k0 / k1) = k0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have hm1 : k1 * m1 = d1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have hk3 : k2 * k3 = k0 / k1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have hm2 : k2 * m2 = d2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have hd12_cop : Nat.Coprime d1 d2 :=
          (hw12.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
        have hd12_eq : d1 * d2 * g0' = g0 :=
          Nat.mul_div_cancel' (hd12_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        have hcop1 : Nat.Coprime (k0 / k1) m1 := by
          have hgcd_eq : k1 * Nat.gcd (k0 / k1) m1 = k1 * 1 := by
            rw [← Nat.gcd_mul_left, hq1, hm1, mul_one]
          exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hk1_pos hgcd_eq)
        have hq1_dvd : k0 / k1 ∣ d2 * g0' := by
          have hmul : k1 * (k0 / k1) ∣ k1 * (m1 * (d2 * g0')) := by
            rw [hq1, ← mul_assoc, hm1, ← mul_assoc, hd12_eq]; exact hk0_dvd
          exact hcop1.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hk1_pos).mp hmul)
        have hd2_pos : 1 ≤ d2 := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hg0
        have hk2_pos : 1 ≤ k2 := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hd2_pos
        have hcop2 : Nat.Coprime k3 m2 := by
          have hgcd_eq : k2 * Nat.gcd k3 m2 = k2 * 1 := by
            rw [← Nat.gcd_mul_left, hk3, hm2, mul_one]
          exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hk2_pos hgcd_eq)
        have hk3_dvd : k3 ∣ g0' := by
          have hmul : k2 * k3 ∣ k2 * (m2 * g0') := by
            rw [hk3, ← mul_assoc, hm2]; exact hq1_dvd
          exact hcop2.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hk2_pos).mp hmul)
        exact ⟨by rw [mul_assoc, hk3, hq1], hm1, hm2, Nat.mul_div_cancel' hk3_dvd⟩
      obtain ⟨hka_eq, hd1a_eq, hd2a_eq, hg0'a_eq⟩ :=
        hrec hspeca.1 hk0a_f.1.1 hoa.1.2.2.2.1
      obtain ⟨hkb_eq, hd1b_eq, hd2b_eq, hg0'b_eq⟩ :=
        hrec hspecb.1 hk0b_f.1.1 hob.1.2.2.2.1
      have hk0_same : k0a = k0b :=
        hka_eq.symm.trans ((congr_arg₂ (· * ·) (congr_arg₂ (· * ·) hk1_eq hk2_eq) hk3_eq).trans hkb_eq)
      have hd1_same : Nat.gcd (Nat.gcd (innerS0 d oa.1 oa.2.1 oa.2.2 pa.1 pa.2.1 pa.2.2).natAbs
          (innerW0 oa.1 oa.2.1 oa.2.2 pa.2.1 pa.2.2).natAbs) oa.1.natAbs =
        Nat.gcd (Nat.gcd (innerS0 d ob.1 ob.2.1 ob.2.2 pb.1 pb.2.1 pb.2.2).natAbs
          (innerW0 ob.1 ob.2.1 ob.2.2 pb.2.1 pb.2.2).natAbs) ob.1.natAbs :=
        hd1a_eq.symm.trans ((congr_arg₂ (· * ·) hk1_eq hm1_eq).trans hd1b_eq)
      have hd2_same : Nat.gcd (Nat.gcd (innerS0 d oa.1 oa.2.1 oa.2.2 pa.1 pa.2.1 pa.2.2).natAbs
          (innerW0 oa.1 oa.2.1 oa.2.2 pa.2.1 pa.2.2).natAbs) oa.2.1.natAbs =
        Nat.gcd (Nat.gcd (innerS0 d ob.1 ob.2.1 ob.2.2 pb.1 pb.2.1 pb.2.2).natAbs
          (innerW0 ob.1 ob.2.1 ob.2.2 pb.2.1 pb.2.2).natAbs) ob.2.1.natAbs :=
        hd2a_eq.symm.trans ((congr_arg₂ (· * ·) hk2_eq hm2_eq).trans hd2b_eq)
      have hg0'_same : (Nat.gcd (innerS0 d oa.1 oa.2.1 oa.2.2 pa.1 pa.2.1 pa.2.2).natAbs
          (innerW0 oa.1 oa.2.1 oa.2.2 pa.2.1 pa.2.2).natAbs) /
          (Nat.gcd (Nat.gcd (innerS0 d oa.1 oa.2.1 oa.2.2 pa.1 pa.2.1 pa.2.2).natAbs
            (innerW0 oa.1 oa.2.1 oa.2.2 pa.2.1 pa.2.2).natAbs) oa.1.natAbs *
          Nat.gcd (Nat.gcd (innerS0 d oa.1 oa.2.1 oa.2.2 pa.1 pa.2.1 pa.2.2).natAbs
            (innerW0 oa.1 oa.2.1 oa.2.2 pa.2.1 pa.2.2).natAbs) oa.2.1.natAbs) =
        (Nat.gcd (innerS0 d ob.1 ob.2.1 ob.2.2 pb.1 pb.2.1 pb.2.2).natAbs
          (innerW0 ob.1 ob.2.1 ob.2.2 pb.2.1 pb.2.2).natAbs) /
          (Nat.gcd (Nat.gcd (innerS0 d ob.1 ob.2.1 ob.2.2 pb.1 pb.2.1 pb.2.2).natAbs
            (innerW0 ob.1 ob.2.1 ob.2.2 pb.2.1 pb.2.2).natAbs) ob.1.natAbs *
          Nat.gcd (Nat.gcd (innerS0 d ob.1 ob.2.1 ob.2.2 pb.1 pb.2.1 pb.2.2).natAbs
            (innerW0 ob.1 ob.2.1 ob.2.2 pb.2.1 pb.2.2).natAbs) ob.2.1.natAbs) :=
        hg0'a_eq.symm.trans ((congr_arg₂ (· * ·) hk3_eq hm3_eq).trans hg0'b_eq)
      unfold extendInner at ht_eq
      injection ht_eq with hu0_eq _ hw1_q hw2_q hm0_q _ _ _ hs1_q hs2_q
      have hw1_same : oa.1 = ob.1 :=
        (Int.mul_ediv_cancel' hspeca.2.2.2.2.2.1).symm.trans
          ((congr_arg₂ (· * ·) (congr_arg Nat.cast hd1_same) hw1_q).trans
            (Int.mul_ediv_cancel' hspecb.2.2.2.2.2.1))
      have hw2_same : oa.2.1 = ob.2.1 :=
        (Int.mul_ediv_cancel' hspeca.2.2.2.2.2.2.1).symm.trans
          ((congr_arg₂ (· * ·) (congr_arg Nat.cast hd2_same) hw2_q).trans
            (Int.mul_ediv_cancel' hspecb.2.2.2.2.2.2.1))
      have hs1_same : pa.2.1 = pb.2.1 :=
        (Int.mul_ediv_cancel' hspeca.2.2.2.2.2.2.2.1).symm.trans
          ((congr_arg₂ (· * ·) (congr_arg Nat.cast hd1_same) hs1_q).trans
            (Int.mul_ediv_cancel' hspecb.2.2.2.2.2.2.2.1))
      have hs2_same : pa.2.2 = pb.2.2 :=
        (Int.mul_ediv_cancel' hspeca.2.2.2.2.2.2.2.2.1).symm.trans
          ((congr_arg₂ (· * ·) (congr_arg Nat.cast hd2_same) hs2_q).trans
            (Int.mul_ediv_cancel' hspecb.2.2.2.2.2.2.2.2.1))
      set g0'b := Nat.gcd (innerS0 d ob.1 ob.2.1 ob.2.2 pb.1 pb.2.1 pb.2.2).natAbs
          (innerW0 ob.1 ob.2.1 ob.2.2 pb.2.1 pb.2.2).natAbs /
          (Nat.gcd (Nat.gcd (innerS0 d ob.1 ob.2.1 ob.2.2 pb.1 pb.2.1 pb.2.2).natAbs
            (innerW0 ob.1 ob.2.1 ob.2.2 pb.2.1 pb.2.2).natAbs) ob.1.natAbs *
          Nat.gcd (Nat.gcd (innerS0 d ob.1 ob.2.1 ob.2.2 pb.1 pb.2.1 pb.2.2).natAbs
            (innerW0 ob.1 ob.2.1 ob.2.2 pb.2.1 pb.2.2).natAbs) ob.2.1.natAbs)
      have hg0'b_pos : 1 ≤ g0'b := hspecb.2.2.2.1
      have hg0'_ne : (g0'b : ℤ) ≠ 0 := by exact_mod_cast (by omega : g0'b ≠ 0)
      have hm0_same : oa.2.2 = ob.2.2 := by
        have hm0_q' : oa.2.2 * (g0'b : ℤ) = ob.2.2 * (g0'b : ℤ) := by
          have h1 : oa.2.2 * (g0'b : ℤ) = oa.2.2 * ((Nat.gcd (innerS0 d oa.1 oa.2.1 oa.2.2 pa.1 pa.2.1 pa.2.2).natAbs
              (innerW0 oa.1 oa.2.1 oa.2.2 pa.2.1 pa.2.2).natAbs /
              (Nat.gcd (Nat.gcd (innerS0 d oa.1 oa.2.1 oa.2.2 pa.1 pa.2.1 pa.2.2).natAbs
                (innerW0 oa.1 oa.2.1 oa.2.2 pa.2.1 pa.2.2).natAbs) oa.1.natAbs *
              Nat.gcd (Nat.gcd (innerS0 d oa.1 oa.2.1 oa.2.2 pa.1 pa.2.1 pa.2.2).natAbs
                (innerW0 oa.1 oa.2.1 oa.2.2 pa.2.1 pa.2.2).natAbs) oa.2.1.natAbs) : ℕ) : ℤ) :=
            congr_arg (fun n : ℕ => oa.2.2 * (n : ℤ)) hg0'_same.symm
          exact h1.trans hm0_q
        exact mul_right_cancel₀ hg0'_ne hm0_q'
      rcases oa with ⟨oa1, oa2, oa3⟩; rcases ob with ⟨ob1, ob2, ob3⟩
      rcases pa with ⟨pa1, pa2, pa3⟩; rcases pb with ⟨pb1, pb2, pb3⟩
      dsimp at hw1_same hw2_same hm0_same hu0_eq hs1_same hs2_same
      subst hw1_same; subst hw2_same; subst hm0_same
      subst hu0_eq; subst hs1_same; subst hs2_same; subst hk0_same
      rfl
  have hcard_6 : (#(Idx6.sigma torsorFib) : ℝ) ≤
      512 * C_div * (C_sub + 1) * S_k ^ 2 * S_m ^ 2 * C_r1 * C_r2 * B := by
    rw [Finset.card_sigma, Nat.cast_sum]
    have hT0_rpow_pos : 0 < (T0 : ℝ) ^ (1 / 12 : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hT0_pos) _
    have hfib_le : ∀ idx ∈ Idx6,
        (#(torsorFib idx) : ℝ) ≤
          (C_div * (C_sub + 1) * B * (Real.log B + 2) ^ 7 * (T0 : ℝ) ^ (-(1 / 12 : ℝ))) *
            ((idx.1.1 : ℝ) ^ (-(23 / 12 : ℝ)) *
              (idx.1.2.1 : ℝ) ^ (-(23 / 12 : ℝ)) *
              ((nuMod d idx.1.2.2 : ℝ) * (idx.1.2.2 : ℝ) ^ (-(13 / 12 : ℝ))) *
              (idx.2.1 : ℝ) ^ (-(2 : ℝ)) *
              (idx.2.2.1 : ℝ) ^ (-(2 : ℝ)) *
              ((nuMod d idx.2.2.2 : ℝ) * (idx.2.2.2 : ℝ) ^ (-(7 / 6 : ℝ)))) := by
      intro idx hidx
      dsimp [Idx6] at hidx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hidx
      rcases hidx with ⟨⟨⟨⟨hk1, _⟩, ⟨hk2, _⟩, ⟨hk3, _⟩⟩, ⟨⟨hm1, _⟩, ⟨hm2, _⟩, ⟨hm3, _⟩⟩⟩, hgt, hle_NB⟩
      set k1 := idx.1.1; set k2 := idx.1.2.1; set k3 := idx.1.2.2
      set m1 := idx.2.1; set m2 := idx.2.2.1; set m3 := idx.2.2.2
      set S_sc := (k1 * m1) ^ 2 * (k2 * m2) ^ 2 * (k3 * m3)
      have hg0'_pos : 1 ≤ k3 * m3 := Nat.mul_pos hk3 hm3
      have hS_pos : 1 ≤ S_sc :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hk1 hm1))
          (Nat.pow_pos (Nat.mul_pos hk2 hm2))) hg0'_pos
      have hS_le_B : (S_sc : ℝ) ≤ B :=
        le_trans (by exact_mod_cast hle_NB) (Nat.floor_le hB_pos.le)
      set X := B / (S_sc : ℝ)
      have hX_ge1 : 1 ≤ X := (one_le_div (by exact_mod_cast hS_pos)).mpr hS_le_B
      have hX_le_B : X ≤ B := div_le_self hB_pos.le (by exact_mod_cast hS_pos)
      have hcard_div := hdiv_bound k X (k3 * m3) (torsorFib idx) hX_ge1 hg0'_pos
        (fun t' ht' => (Finset.mem_filter.mp ht').2)
      have hlogX : Real.log X + 2 ≤ Real.log B + 2 := by
        linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one hX_ge1) hX_le_B]
      have hnu_sub : (nuMod d (k3 * m3) : ℝ) ≤ (C_sub + 1) * (nuMod d k3 : ℝ) * (nuMod d m3 : ℝ) := by
        have h1 : (nuMod d (k3 * m3) : ℝ) ≤ C_sub * (nuMod d k3 : ℝ) * (nuMod d m3 : ℝ) := by
          dsimp [C_sub]; exact_mod_cast nuMod_mul_le hd_ne hk3 hm3
        have : 0 ≤ (nuMod d k3 : ℝ) * (nuMod d m3 : ℝ) := by positivity
        nlinarith
      have h1_le_ratio : 1 ≤ ((k1 * k2 * k3 : ℕ) : ℝ) ^ (1 / 12 : ℝ) * (T0 : ℝ) ^ (-(1 / 12 : ℝ)) := by
        have hk_gt_r : (T0 : ℝ) ≤ ((k1 * k2 * k3 : ℕ) : ℝ) := by exact_mod_cast hgt.le
        have hrpow := Real.rpow_le_rpow (by positivity) hk_gt_r (by norm_num : (0 : ℝ) ≤ 1 / 12)
        rw [Real.rpow_neg (by positivity)]
        exact (le_mul_inv_iff₀ hT0_rpow_pos).mpr (by linarith)
      have hC_sub_nn : 0 ≤ C_sub := by dsimp [C_sub]; positivity
      have hX_nn : 0 ≤ B / (S_sc : ℝ) := le_trans zero_le_one hX_ge1
      have hlogB_nn : 0 ≤ Real.log B + 2 := by linarith
      have halg_pow := six_factor_rpow_ident hk1 hk2 hk3 hm1 hm2 hm3
      calc (#(torsorFib idx) : ℝ)
          ≤ C_div * (nuMod d (k3 * m3) : ℝ) * X * (Real.log X + 2) ^ 7 /
              ((k3 * m3 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := hcard_div
        _ ≤ C_div * ((C_sub + 1) * (nuMod d k3 : ℝ) * (nuMod d m3 : ℝ)) *
              (B / (S_sc : ℝ)) * (Real.log B + 2) ^ 7 /
              ((k3 * m3 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by
            have hpow7 : (Real.log X + 2) ^ 7 ≤ (Real.log B + 2) ^ 7 :=
              pow_le_pow_left₀ (by linarith [Real.log_nonneg hX_ge1]) hlogX 7
            refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            exact mul_le_mul
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnu_sub hC_div_pos.le) hX_nn)
              hpow7 (pow_nonneg (by linarith [Real.log_nonneg hX_ge1]) 7) (by positivity)
        _ ≤ C_div * ((C_sub + 1) * (nuMod d k3 : ℝ) * (nuMod d m3 : ℝ)) *
              (B / (S_sc : ℝ)) * (Real.log B + 2) ^ 7 /
              ((k3 * m3 : ℕ) : ℝ) ^ (1 / 6 : ℝ) *
              (((k1 * k2 * k3 : ℕ) : ℝ) ^ (1 / 12 : ℝ) * (T0 : ℝ) ^ (-(1 / 12 : ℝ))) :=
            le_mul_of_one_le_right
              (div_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h1_le_ratio
        _ = (C_div * (C_sub + 1) * B * (Real.log B + 2) ^ 7 * (T0 : ℝ) ^ (-(1 / 12 : ℝ))) *
              ((nuMod d k3 : ℝ) * (nuMod d m3 : ℝ) *
                (((k1 * k2 * k3 : ℕ) : ℝ) ^ (1 / 12 : ℝ) /
                  ((S_sc : ℝ) * ((k3 * m3 : ℕ) : ℝ) ^ (1 / 6 : ℝ)))) := by ring
        _ = (C_div * (C_sub + 1) * B * (Real.log B + 2) ^ 7 * (T0 : ℝ) ^ (-(1 / 12 : ℝ))) *
              ((k1 : ℝ) ^ (-(23 / 12 : ℝ)) * (k2 : ℝ) ^ (-(23 / 12 : ℝ)) *
                ((nuMod d k3 : ℝ) * (k3 : ℝ) ^ (-(13 / 12 : ℝ))) *
                (m1 : ℝ) ^ (-(2 : ℝ)) * (m2 : ℝ) ^ (-(2 : ℝ)) *
                ((nuMod d m3 : ℝ) * (m3 : ℝ) ^ (-(7 / 6 : ℝ)))) := by
            dsimp only [S_sc]; rw [halg_pow]; ring
    set Box6 := (Finset.Icc 1 NB ×ˢ (Finset.Icc 1 NB ×ˢ Finset.Icc 1 NB)) ×ˢ
      (Finset.Icc 1 NB ×ˢ (Finset.Icc 1 NB ×ˢ Finset.Icc 1 NB))
    have hsub6 : Idx6 ⊆ Box6 := Finset.filter_subset _ _
    have hT0_log_decay : (Real.log B + 2) ^ 7 * (T0 : ℝ) ^ (-(1 / 12 : ℝ)) ≤ 512 := by
      have hL_add : Real.log B + 2 ≤ 2 * Real.log B := by linarith
      have h1 : (Real.log B + 2) ^ 7 ≤ 128 * (Real.log B) ^ 7 := by
        calc (Real.log B + 2) ^ 7 ≤ (2 * Real.log B) ^ 7 :=
              pow_le_pow_left₀ (by linarith) hL_add 7
          _ = 128 * (Real.log B) ^ 7 := by ring
      have h2 : (Real.log B) ^ 7 ≤ 4 * (T0 : ℝ) ^ (1 / 12 : ℝ) := by
        have hpow12 : ((Real.log B) ^ 7) ^ (12 : ℕ) ≤ (4 * (T0 : ℝ) ^ (1 / 12 : ℝ)) ^ (12 : ℕ) := by
          have hrhs : (4 * (T0 : ℝ) ^ (1 / 12 : ℝ)) ^ (12 : ℕ) = (4 : ℝ) ^ (12 : ℕ) * (T0 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((T0 : ℝ) ^ (1 / 12 : ℝ)) 12,
              ← Real.rpow_mul (by positivity)]
            norm_num
          rw [hrhs, ← pow_mul]
          calc (Real.log B) ^ (7 * 12) = (Real.log B) ^ 84 := by norm_num
            _ ≤ (Real.log B) ^ 400 := pow_le_pow_right₀ (by linarith) (by omega)
            _ ≤ 2 * (T0 : ℝ) := by linarith
            _ ≤ (4 : ℝ) ^ (12 : ℕ) * (T0 : ℝ) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 12 ≠ 0)).mp hpow12
      rw [Real.rpow_neg (by positivity)]
      calc (Real.log B + 2) ^ 7 * ((T0 : ℝ) ^ (1 / 12 : ℝ))⁻¹
          ≤ (128 * (4 * (T0 : ℝ) ^ (1 / 12 : ℝ))) * ((T0 : ℝ) ^ (1 / 12 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right
              (le_trans h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))) (by positivity)
        _ = 512 * ((T0 : ℝ) ^ (1 / 12 : ℝ) * ((T0 : ℝ) ^ (1 / 12 : ℝ))⁻¹) := by ring
        _ = 512 := by rw [mul_inv_cancel₀ hT0_rpow_pos.ne', mul_one]
    set K_pre : ℝ := C_div * (C_sub + 1) * B * (Real.log B + 2) ^ 7 * (T0 : ℝ) ^ (-(1 / 12 : ℝ))
    have hfact6 : ∑ idx ∈ Box6,
        ((idx.1.1 : ℝ) ^ (-(23 / 12 : ℝ)) * (idx.1.2.1 : ℝ) ^ (-(23 / 12 : ℝ)) *
          ((nuMod d idx.1.2.2 : ℝ) * (idx.1.2.2 : ℝ) ^ (-(13 / 12 : ℝ))) *
          (idx.2.1 : ℝ) ^ (-(2 : ℝ)) * (idx.2.2.1 : ℝ) ^ (-(2 : ℝ)) *
          ((nuMod d idx.2.2.2 : ℝ) * (idx.2.2.2 : ℝ) ^ (-(7 / 6 : ℝ)))) =
        (∑ k1 ∈ Finset.Icc 1 NB, (k1 : ℝ) ^ (-(23 / 12 : ℝ))) *
          (∑ k2 ∈ Finset.Icc 1 NB, (k2 : ℝ) ^ (-(23 / 12 : ℝ))) *
          (∑ k3 ∈ Finset.Icc 1 NB, (nuMod d k3 : ℝ) * (k3 : ℝ) ^ (-(13 / 12 : ℝ))) *
          (∑ m1 ∈ Finset.Icc 1 NB, (m1 : ℝ) ^ (-(2 : ℝ))) *
          (∑ m2 ∈ Finset.Icc 1 NB, (m2 : ℝ) ^ (-(2 : ℝ))) *
          (∑ m3 ∈ Finset.Icc 1 NB, (nuMod d m3 : ℝ) * (m3 : ℝ) ^ (-(7 / 6 : ℝ))) := by
      dsimp [Box6]
      have hrew_in : ∀ idx : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ),
          (idx.1.1 : ℝ) ^ (-(23 / 12 : ℝ)) * (idx.1.2.1 : ℝ) ^ (-(23 / 12 : ℝ)) *
            ((nuMod d idx.1.2.2 : ℝ) * (idx.1.2.2 : ℝ) ^ (-(13 / 12 : ℝ))) *
            (idx.2.1 : ℝ) ^ (-(2 : ℝ)) * (idx.2.2.1 : ℝ) ^ (-(2 : ℝ)) *
            ((nuMod d idx.2.2.2 : ℝ) * (idx.2.2.2 : ℝ) ^ (-(7 / 6 : ℝ))) =
          ((idx.1.1 : ℝ) ^ (-(23 / 12 : ℝ)) *
            ((idx.1.2.1 : ℝ) ^ (-(23 / 12 : ℝ)) *
              ((nuMod d idx.1.2.2 : ℝ) * (idx.1.2.2 : ℝ) ^ (-(13 / 12 : ℝ))))) *
          ((idx.2.1 : ℝ) ^ (-(2 : ℝ)) *
            ((idx.2.2.1 : ℝ) ^ (-(2 : ℝ)) *
              ((nuMod d idx.2.2.2 : ℝ) * (idx.2.2.2 : ℝ) ^ (-(7 / 6 : ℝ))))) := fun _ => by ring
      simp_rw [hrew_in]
      simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    calc ∑ idx ∈ Idx6, (#(torsorFib idx) : ℝ)
        ≤ ∑ idx ∈ Box6, K_pre *
            ((idx.1.1 : ℝ) ^ (-(23 / 12 : ℝ)) * (idx.1.2.1 : ℝ) ^ (-(23 / 12 : ℝ)) *
              ((nuMod d idx.1.2.2 : ℝ) * (idx.1.2.2 : ℝ) ^ (-(13 / 12 : ℝ))) *
              (idx.2.1 : ℝ) ^ (-(2 : ℝ)) * (idx.2.2.1 : ℝ) ^ (-(2 : ℝ)) *
              ((nuMod d idx.2.2.2 : ℝ) * (idx.2.2.2 : ℝ) ^ (-(7 / 6 : ℝ)))) :=
          le_trans (Finset.sum_le_sum hfib_le)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub6 (fun _ _ _ => by dsimp [K_pre]; positivity))
      _ = K_pre *
            ((∑ k1 ∈ Finset.Icc 1 NB, (k1 : ℝ) ^ (-(23 / 12 : ℝ))) *
              (∑ k2 ∈ Finset.Icc 1 NB, (k2 : ℝ) ^ (-(23 / 12 : ℝ))) *
              (∑ k3 ∈ Finset.Icc 1 NB, (nuMod d k3 : ℝ) * (k3 : ℝ) ^ (-(13 / 12 : ℝ))) *
              (∑ m1 ∈ Finset.Icc 1 NB, (m1 : ℝ) ^ (-(2 : ℝ))) *
              (∑ m2 ∈ Finset.Icc 1 NB, (m2 : ℝ) ^ (-(2 : ℝ))) *
              (∑ m3 ∈ Finset.Icc 1 NB, (nuMod d m3 : ℝ) * (m3 : ℝ) ^ (-(7 / 6 : ℝ)))) := by
          rw [← Finset.mul_sum, hfact6]
      _ ≤ 512 * C_div * (C_sub + 1) * S_k ^ 2 * S_m ^ 2 * C_r1 * C_r2 * B := by
          have hk1_s := sum_rpow_neg_Icc_le (α := 23 / 12) (by norm_num) NB
          have hm1_s := sum_rpow_neg_Icc_le (α := 2) (by norm_num) NB
          have hk3_s := hsum_r2 NB
          have hm3_s := hsum_r1 NB
          have h6prod :
              (∑ k1 ∈ Finset.Icc 1 NB, (k1 : ℝ) ^ (-(23 / 12 : ℝ))) *
                (∑ k2 ∈ Finset.Icc 1 NB, (k2 : ℝ) ^ (-(23 / 12 : ℝ))) *
                (∑ k3 ∈ Finset.Icc 1 NB, (nuMod d k3 : ℝ) * (k3 : ℝ) ^ (-(13 / 12 : ℝ))) *
                (∑ m1 ∈ Finset.Icc 1 NB, (m1 : ℝ) ^ (-(2 : ℝ))) *
                (∑ m2 ∈ Finset.Icc 1 NB, (m2 : ℝ) ^ (-(2 : ℝ))) *
                (∑ m3 ∈ Finset.Icc 1 NB, (nuMod d m3 : ℝ) * (m3 : ℝ) ^ (-(7 / 6 : ℝ))) ≤
              S_k * S_k * C_r2 * S_m * S_m * C_r1 := by
            have p1 := mul_le_mul hk1_s hk1_s (Finset.sum_nonneg fun _ _ => by positivity) hSk_pos.le
            have p2 := mul_le_mul p1 hk3_s (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            have p3 := mul_le_mul p2 hm1_s (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            have p4 := mul_le_mul p3 hm1_s (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            exact mul_le_mul p4 hm3_s (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          have hK_le : K_pre ≤ C_div * (C_sub + 1) * B * 512 := by
            calc K_pre = C_div * (C_sub + 1) * B *
                  ((Real.log B + 2) ^ 7 * (T0 : ℝ) ^ (-(1 / 12 : ℝ))) := by dsimp [K_pre]; ring
              _ ≤ C_div * (C_sub + 1) * B * 512 :=
                  mul_le_mul_of_nonneg_left hT0_log_decay (by positivity)
          calc K_pre * _
              ≤ (C_div * (C_sub + 1) * B * 512) * (S_k * S_k * C_r2 * S_m * S_m * C_r1) :=
                mul_le_mul hK_le h6prod (by positivity) (by positivity)
            _ = 512 * C_div * (C_sub + 1) * S_k ^ 2 * S_m ^ 2 * C_r1 * C_r2 * B := by ring
  exact le_trans hdiff_le_tail (le_trans (by exact_mod_cast hinj_tail) hcard_6)
/-! ### Congruence Box Bounds and Secondary Möbius Truncation (`a₁ ≤ T₁ₐ`, `a₂ ≤ T₁ᵦ`) -/

private lemma zmod_bezout_inv {c : ℤ} {M : ℕ} (hcop : Nat.Coprime c.natAbs M) :
    (c : ZMod M) * (Int.gcdA c (M : ℤ) : ZMod M) = 1 := by
  have hbez : c * Int.gcdA c (M : ℤ) + (M : ℤ) * Int.gcdB c (M : ℤ) = 1 := by
    have h1 := Int.gcd_eq_gcd_ab c (M : ℤ)
    have h2 : Int.gcd c (M : ℤ) = 1 := by
      rw [Int.gcd, Int.natAbs_natCast]; exact hcop.gcd_eq_one
    rw [h2, Nat.cast_one] at h1; exact h1.symm
  have hcast := congr_arg (Int.cast : ℤ → ZMod M) hbez
  push_cast at hcast
  simpa using hcast

private lemma card_quad_crt_Icc_le {d c : ℤ} {M a : ℕ} (hM : 1 ≤ M) (ha : 1 ≤ a)
    (hcop_Ma : Nat.Coprime M a) (hcop_cM : Nat.Coprime c.natAbs M)
    {S : ℤ} (hS : 0 ≤ S) :
    ((#((Finset.Icc (-S) S).filter fun s : ℤ =>
        (M : ℤ) ∣ (s ^ 2 - d * c ^ 2) ∧ (a : ℤ) ∣ s) : ℕ) : ℝ) ≤
      (nuMod d M : ℝ) * (2 * (S : ℝ) / ((M * a : ℕ) : ℝ) + 1) := by
  have hM_ne : M ≠ 0 := by omega
  let _inst : NeZero M := ⟨hM_ne⟩
  set R_quad : Finset (ZMod M) := Finset.univ.filter fun y : ZMod M => y ^ 2 = (d : ZMod M)
  have hcard_R : #R_quad = nuMod d M := by
    unfold nuMod; rw [dif_neg hM_ne]
  let e := ZMod.chineseRemainder hcop_Ma
  let cinv : ZMod M := (Int.gcdA c (M : ℤ) : ZMod M)
  have hcinv : (c : ZMod M) * cinv = 1 := zmod_bezout_inv hcop_cM
  set F := (Finset.Icc (-S) S).filter fun s : ℤ =>
    (M : ℤ) ∣ (s ^ 2 - d * c ^ 2) ∧ (a : ℤ) ∣ s
  have hcov : F ⊆ R_quad.biUnion (fun y =>
      (Finset.Icc (-S) S).filter fun s : ℤ =>
        (s : ZMod (M * a)) = e.symm ((c : ZMod M) * y, 0)) := by
    intro s hs
    obtain ⟨hs_box, hdvd_M, hdvd_a⟩ := Finset.mem_filter.mp hs
    rw [Finset.mem_biUnion]
    refine ⟨(s : ZMod M) * cinv, ?_, Finset.mem_filter.mpr ⟨hs_box, ?_⟩⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsq0 : ((s ^ 2 - d * c ^ 2 : ℤ) : ZMod M) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_M
      push_cast at hsq0
      have hsq_eq : (s : ZMod M) ^ 2 = (d : ZMod M) * (c : ZMod M) ^ 2 := sub_eq_zero.mp hsq0
      calc ((s : ZMod M) * cinv) ^ 2
          = (s : ZMod M) ^ 2 * cinv ^ 2 := by ring
        _ = (d : ZMod M) * ((c : ZMod M) * cinv) ^ 2 := by rw [hsq_eq]; ring
        _ = (d : ZMod M) := by rw [hcinv]; ring
    · apply e.injective
      rw [RingEquiv.apply_symm_apply]
      have he_s : e (s : ZMod (M * a)) = ((s : ZMod M), (s : ZMod a)) := map_intCast e s
      rw [he_s]
      ext
      · dsimp
        calc (s : ZMod M) = (s : ZMod M) * ((c : ZMod M) * cinv) := by rw [hcinv, mul_one]
          _ = (c : ZMod M) * ((s : ZMod M) * cinv) := by ring
      · dsimp
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_a
  have hMa_pos : 1 ≤ M * a := Nat.mul_pos hM ha
  have hneg_le : -S ≤ S := by omega
  calc (#F : ℝ)
      ≤ ∑ y ∈ R_quad,
          ((#((Finset.Icc (-S) S).filter fun s : ℤ =>
            (s : ZMod (M * a)) = e.symm ((c : ZMod M) * y, 0)) : ℕ) : ℝ) := by
        have h1 : (#F : ℝ) ≤
            ∑ _s ∈ R_quad.biUnion (fun y =>
              (Finset.Icc (-S) S).filter fun s : ℤ =>
                (s : ZMod (M * a)) = e.symm ((c : ZMod M) * y, 0)), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card hcov
        refine le_trans h1 ?_
        refine le_trans (sum_biUnion_le_of_nonneg _ _ _ (fun _ => zero_le_one)) ?_
        refine le_of_eq (Finset.sum_congr rfl fun _ _ => ?_)
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ _y ∈ R_quad, (2 * (S : ℝ) / ((M * a : ℕ) : ℝ) + 1) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hap := card_ap_Icc_le hMa_pos (e.symm ((c : ZMod M) * y, 0)) hneg_le
        have hlen : ((S - -S : ℤ) : ℝ) = 2 * (S : ℝ) := by push_cast; ring
        rwa [hlen] at hap
    _ = (nuMod d M : ℝ) * (2 * (S : ℝ) / ((M * a : ℕ) : ℝ) + 1) := by
        rw [Finset.sum_const, hcard_R, nsmul_eq_mul]

private lemma card_lin_crt_Icc_le {w1 w2 s1 : ℤ} {M a : ℕ} (hM : 1 ≤ M) (ha : 1 ≤ a)
    (hcop_Ma : Nat.Coprime M a) (hcop_w1M : Nat.Coprime w1.natAbs M)
    {S : ℤ} (hS : 0 ≤ S) :
    ((#((Finset.Icc (-S) S).filter fun s2 : ℤ =>
        (M : ℤ) ∣ (w1 * s2 + w2 * s1) ∧ (a : ℤ) ∣ s2) : ℕ) : ℝ) ≤
      2 * (S : ℝ) / ((M * a : ℕ) : ℝ) + 1 := by
  let e := ZMod.chineseRemainder hcop_Ma
  let w1inv : ZMod M := (Int.gcdA w1 (M : ℤ) : ZMod M)
  have hw1inv : (w1 : ZMod M) * w1inv = 1 := zmod_bezout_inv hcop_w1M
  let r0 : ZMod (M * a) := e.symm (-(w1inv * (w2 : ZMod M) * (s1 : ZMod M)), 0)
  have hsub : ((Finset.Icc (-S) S).filter fun s2 : ℤ =>
      (M : ℤ) ∣ (w1 * s2 + w2 * s1) ∧ (a : ℤ) ∣ s2) ⊆
      (Finset.Icc (-S) S).filter (fun s2 : ℤ => (s2 : ZMod (M * a)) = r0) := by
    intro s2 hs2
    obtain ⟨hs2_box, hdvd_M, hdvd_a⟩ := Finset.mem_filter.mp hs2
    refine Finset.mem_filter.mpr ⟨hs2_box, ?_⟩
    apply e.injective
    dsimp [r0]; rw [RingEquiv.apply_symm_apply]
    have he_s2 : e (s2 : ZMod (M * a)) = ((s2 : ZMod M), (s2 : ZMod a)) := map_intCast e s2
    rw [he_s2]
    ext
    · dsimp
      have hlin0 : ((w1 * s2 + w2 * s1 : ℤ) : ZMod M) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_M
      push_cast at hlin0
      have hmul : w1inv * ((w1 : ZMod M) * (s2 : ZMod M) + (w2 : ZMod M) * (s1 : ZMod M)) =
          w1inv * 0 := congr_arg (fun x : ZMod M => w1inv * x) hlin0
      have hrew : w1inv * ((w1 : ZMod M) * (s2 : ZMod M) + (w2 : ZMod M) * (s1 : ZMod M)) =
          ((w1 : ZMod M) * w1inv) * (s2 : ZMod M) + w1inv * (w2 : ZMod M) * (s1 : ZMod M) := by ring
      rw [hrew, hw1inv, one_mul, mul_zero] at hmul
      exact eq_neg_of_add_eq_zero_left hmul
    · dsimp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_a
  have hMa_pos : 1 ≤ M * a := Nat.mul_pos hM ha
  have hneg_le : -S ≤ S := by omega
  have hap := card_ap_Icc_le hMa_pos r0 hneg_le
  have hlen : ((S - -S : ℤ) : ℝ) = 2 * (S : ℝ) := by push_cast; ring
  rw [hlen] at hap
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hap

private lemma card_pos_mult_Icc_le {L : ℕ} (hL : 1 ≤ L) {U : ℤ} (hU : 0 ≤ U) :
    ((#((Finset.Icc 1 U).filter fun u : ℤ => (L : ℤ) ∣ u) : ℕ) : ℝ) ≤ (U : ℝ) / (L : ℝ) := by
  set F := (Finset.Icc 1 U).filter fun u : ℤ => (L : ℤ) ∣ u
  have hinj : #F ≤ #(Finset.Icc 1 (U.toNat / L)) := by
    refine Finset.card_le_card_of_injOn (fun u => u.toNat / L) ?_ ?_
    · intro u hu
      obtain ⟨hu_box, hdvd⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1, huU⟩ := Finset.mem_Icc.mp hu_box
      have hnat_pos : 1 ≤ u.toNat := by omega
      have hnat_le : u.toNat ≤ U.toNat := by omega
      have hdvd_nat : L ∣ u.toNat := by
        rw [← Int.ofNat_dvd, Int.toNat_of_nonneg (by omega)]; exact hdvd
      have hL_le : L ≤ u.toNat := Nat.le_of_dvd hnat_pos hdvd_nat
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨(Nat.le_div_iff_mul_le hL).mpr (by omega), Nat.div_le_div_right hnat_le⟩
    · intro u1 hu1 u2 hu2 heq
      obtain ⟨hu1_box, hd1⟩ := Finset.mem_filter.mp hu1
      obtain ⟨hu2_box, hd2⟩ := Finset.mem_filter.mp hu2
      have hu1_nn : 0 ≤ u1 := by linarith [(Finset.mem_Icc.mp hu1_box).1]
      have hu2_nn : 0 ≤ u2 := by linarith [(Finset.mem_Icc.mp hu2_box).1]
      have hnd1 : L ∣ u1.toNat := by rw [← Int.ofNat_dvd, Int.toNat_of_nonneg hu1_nn]; exact hd1
      have hnd2 : L ∣ u2.toNat := by rw [← Int.ofNat_dvd, Int.toNat_of_nonneg hu2_nn]; exact hd2
      dsimp only at heq
      have hto : u1.toNat = u2.toNat := by
        rw [← Nat.mul_div_cancel' hnd1, heq, Nat.mul_div_cancel' hnd2]
      have hz : (u1.toNat : ℤ) = (u2.toNat : ℤ) := congr_arg Nat.cast hto
      rwa [Int.toNat_of_nonneg hu1_nn, Int.toNat_of_nonneg hu2_nn] at hz
  rw [Nat.card_Icc] at hinj
  have hcard_le : #F ≤ U.toNat / L := le_trans hinj (by simp)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [le_div_iff₀ hL_pos]
  calc (#F : ℝ) * (L : ℝ) ≤ ((U.toNat / L : ℕ) : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hL_pos.le
    _ = (((U.toNat / L) * L : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (U.toNat : ℝ) := by exact_mod_cast Nat.div_mul_le_self U.toNat L
    _ = (U : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hU

/-- Pointwise congruence-box upper bound for `#(baseFiberDiv d B k w₁ w₂ m₀ k₀ a₁ a₂)` on
`IsOuterPolytope B (shaveT3 B)`. -/
lemma card_baseFiberDiv_le {d : ℤ} {k : Fin 3} {B : ℝ} (hB : 16 ≤ B)
    {w1 w2 m0 : ℤ} (ho : IsOuterPolytope B (shaveT3 B) w1 w2 m0)
    (k0 : ℕ) {a1 a2 : ℕ} (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) :
    ((#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℕ) : ℝ) ≤
      if Nat.lcm a1 a2 ≤ ⌊scaleA B w1 w2 m0 * cuspW B⌋₊ ∧
          Nat.Coprime a1 m0.natAbs ∧ Nat.Coprime a2 m0.natAbs then
        (B * (nuMod d m0.natAbs : ℝ) / ((w1 : ℝ) * (w2 : ℝ) * (m0.natAbs : ℝ))) *
          (4 * (cuspW B) ^ 5 / ((Nat.lcm a1 a2 : ℝ) * (a1 : ℝ) * (a2 : ℝ)) +
            5 * (cuspW B) ^ 3 * ((Real.log B) ^ (20000 : ℕ))⁻¹ / (Nat.lcm a1 a2 : ℝ))
      else 0 := by
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hW1 : 1 ≤ cuspW B := hcut.2.1
  have hW_pos : 0 < cuspW B := lt_of_lt_of_le zero_lt_one hW1
  have hT3_pos : 0 < shaveT3 B := lt_of_lt_of_le zero_lt_one hcut.2.2.2.2.1
  have hT3_rpow : (shaveT3 B) ^ (1 / 3 : ℝ) = (Real.log B) ^ (20000 : ℕ) := hcut.2.2.2.2.2.1
  have hLu_pos : 1 ≤ Nat.lcm a1 a2 :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  rcases ho.1 with ⟨hw1, hw2, hm0, _, hm0_w12⟩
  have hM0_pos : 1 ≤ m0.natAbs := Int.natAbs_pos.mpr hm0
  have hA_pos : 0 < scaleA B w1 w2 m0 := scaleA_pos hB_pos hw1 hw2 hm0
  have hw1_r : (0 : ℝ) < (w1 : ℝ) := Int.cast_pos.mpr hw1
  have hw2_r : (0 : ℝ) < (w2 : ℝ) := Int.cast_pos.mpr hw2
  have hM0_r : (0 : ℝ) < (m0.natAbs : ℝ) := by exact_mod_cast hM0_pos
  have hM0_eq_abs : (m0.natAbs : ℝ) = |(m0 : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  set A := scaleA B w1 w2 m0
  set W := cuspW B
  set M0 : ℕ := m0.natAbs
  set Lu : ℕ := Nat.lcm a1 a2
  set U : ℤ := ⌊A * W⌋
  set S1 : ℤ := ⌊A * (w1 : ℝ) * W ^ 2⌋
  set S2 : ℤ := ⌊A * (w2 : ℝ) * W ^ 2⌋
  have hU_nn : 0 ≤ U := Int.floor_nonneg.mpr (by positivity)
  have hS1_nn : 0 ≤ S1 := Int.floor_nonneg.mpr (by positivity)
  have hS2_nn : 0 ≤ S2 := Int.floor_nonneg.mpr (by positivity)
  have hU_toNat : U.toNat = ⌊A * W⌋₊ := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hU_nn, Int.natCast_floor_eq_floor (by positivity)]
  by_cases hcond : Nat.lcm a1 a2 ≤ ⌊scaleA B w1 w2 m0 * cuspW B⌋₊ ∧
      Nat.Coprime a1 m0.natAbs ∧ Nat.Coprime a2 m0.natAbs
  · rw [if_pos hcond]
    rcases hcond with ⟨_, hcop_a1, hcop_a2⟩
    have hm0_w1 : Nat.Coprime w1.natAbs M0 := by
      rw [Int.natAbs_mul] at hm0_w12
      exact (hm0_w12.coprime_dvd_right (Nat.dvd_mul_right _ _)).symm
    set U_set := (Finset.Icc 1 U).filter fun u : ℤ =>
      (Lu : ℤ) ∣ u ∧ Nat.Coprime u.natAbs M0
    let S1_set : ℤ → Finset ℤ := fun u =>
      (Finset.Icc (-S1) S1).filter fun s1 : ℤ =>
        (M0 : ℤ) ∣ (s1 ^ 2 - d * (u * w1) ^ 2) ∧ (a1 : ℤ) ∣ s1
    let S2_set : ℤ → Finset ℤ := fun s1 =>
      (Finset.Icc (-S2) S2).filter fun s2 : ℤ =>
        (M0 : ℤ) ∣ (w1 * s2 + w2 * s1) ∧ (a2 : ℤ) ∣ s2
    have hsub_fib : baseFiberDiv d B k w1 w2 m0 k0 a1 a2 ⊆
        U_set.biUnion (fun u => (S1_set u).biUnion (fun s1 => (S2_set s1).image (fun s2 => (u, s1, s2)))) := by
      rintro ⟨u, s1, s2⟩ hp
      unfold baseFiberDiv baseFiber innerSearchBox at hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨hu_box, hs1_box, hs2_box⟩, _, hlin, hsq1, hu_cop⟩, _, ha1_gcd, ha2_gcd⟩
      have ha1_s1 : (a1 : ℤ) ∣ s1 :=
        Int.ofNat_dvd_left.mpr (dvd_trans ha1_gcd (Nat.gcd_dvd_left _ _))
      have ha1_u : a1 ∣ u.natAbs := dvd_trans ha1_gcd (Nat.gcd_dvd_right _ _)
      have ha2_s2 : (a2 : ℤ) ∣ s2 :=
        Int.ofNat_dvd_left.mpr (dvd_trans ha2_gcd (Nat.gcd_dvd_left _ _))
      have ha2_u : a2 ∣ u.natAbs := dvd_trans ha2_gcd (Nat.gcd_dvd_right _ _)
      have hLu_u : (Lu : ℤ) ∣ u := Int.ofNat_dvd_left.mpr (Nat.lcm_dvd ha1_u ha2_u)
      have hM0_dvd_iff : ∀ z : ℤ, (M0 : ℤ) ∣ z ↔ m0 ∣ z := fun z => by
        dsimp [M0]; rw [Int.natCast_natAbs]; exact abs_dvd m0 z
      rw [Finset.mem_biUnion]
      refine ⟨u, Finset.mem_filter.mpr ⟨hu_box, hLu_u, hu_cop⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨s1, Finset.mem_filter.mpr ⟨hs1_box, ?_, ha1_s1⟩, ?_⟩
      · rw [hM0_dvd_iff]; convert hsq1 using 1; ring
      · rw [Finset.mem_image]
        exact ⟨s2, Finset.mem_filter.mpr ⟨hs2_box, (hM0_dvd_iff _).mpr hlin, ha2_s2⟩, rfl⟩
    have hU_card : (#U_set : ℝ) ≤ A * W / (Lu : ℝ) := by
      have hsubU : U_set ⊆ (Finset.Icc 1 U).filter (fun u : ℤ => (Lu : ℤ) ∣ u) :=
        fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
      calc (#U_set : ℝ)
          ≤ ((#((Finset.Icc 1 U).filter (fun u : ℤ => (Lu : ℤ) ∣ u)) : ℕ) : ℝ) :=
            by exact_mod_cast Finset.card_le_card hsubU
        _ ≤ (U : ℝ) / (Lu : ℝ) := card_pos_mult_Icc_le hLu_pos hU_nn
        _ ≤ A * W / (Lu : ℝ) :=
            div_le_div_of_nonneg_right (Int.floor_le (A * W)) (by positivity)
    have hS1_card : ∀ u ∈ U_set,
        (#(S1_set u) : ℝ) ≤ (nuMod d M0 : ℝ) * (2 * A * (w1 : ℝ) * W ^ 2 / ((M0 * a1 : ℕ) : ℝ) + 1) := by
      intro u hu
      have hu_cop : Nat.Coprime u.natAbs M0 := (Finset.mem_filter.mp hu).2.2
      have hcu_cop : Nat.Coprime (u * w1).natAbs M0 := by
        rw [Int.natAbs_mul]; exact hu_cop.mul_left hm0_w1
      have hdiv_le : 2 * (S1 : ℝ) / ((M0 * a1 : ℕ) : ℝ) + 1 ≤
          2 * A * (w1 : ℝ) * W ^ 2 / ((M0 * a1 : ℕ) : ℝ) + 1 := by
        have hfl : 2 * (S1 : ℝ) ≤ 2 * A * (w1 : ℝ) * W ^ 2 := by
          linarith [Int.floor_le (A * (w1 : ℝ) * W ^ 2)]
        have := div_le_div_of_nonneg_right hfl (by positivity : (0 : ℝ) ≤ ((M0 * a1 : ℕ) : ℝ))
        linarith
      exact le_trans (card_quad_crt_Icc_le hM0_pos ha1 hcop_a1.symm hcu_cop hS1_nn)
        (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
    have hS2_card : ∀ s1 : ℤ,
        (#(S2_set s1) : ℝ) ≤ 2 * A * (w2 : ℝ) * W ^ 2 / ((M0 * a2 : ℕ) : ℝ) + 1 := fun s1 => by
      have hfl : 2 * (S2 : ℝ) ≤ 2 * A * (w2 : ℝ) * W ^ 2 := by
        linarith [Int.floor_le (A * (w2 : ℝ) * W ^ 2)]
      have hdiv_le := div_le_div_of_nonneg_right hfl (by positivity : (0 : ℝ) ≤ ((M0 * a2 : ℕ) : ℝ))
      have h1 := card_lin_crt_Icc_le (w2 := w2) (s1 := s1) hM0_pos ha2 hcop_a2.symm hm0_w1 hS2_nn
      linarith
    have hfib_prod : ((#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℕ) : ℝ) ≤
        (A * W / (Lu : ℝ)) * (nuMod d M0 : ℝ) *
          (2 * A * (w1 : ℝ) * W ^ 2 / ((M0 * a1 : ℕ) : ℝ) + 1) *
          (2 * A * (w2 : ℝ) * W ^ 2 / ((M0 * a2 : ℕ) : ℝ) + 1) := by
      have h1 : ((#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℕ) : ℝ) ≤
          ∑ u ∈ U_set, ∑ s1 ∈ S1_set u, (#(S2_set s1) : ℝ) := by
        have hc1 : ((#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℕ) : ℝ) ≤
            ∑ _x ∈ U_set.biUnion (fun u => (S1_set u).biUnion
              (fun s1 => (S2_set s1).image (fun s2 => (u, s1, s2)))), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card hsub_fib
        refine le_trans hc1 ?_
        refine le_trans (sum_biUnion_le_of_nonneg _ _ _ (fun _ => zero_le_one)) ?_
        refine Finset.sum_le_sum fun u _ => ?_
        refine le_trans (sum_biUnion_le_of_nonneg _ _ _ (fun _ => zero_le_one)) ?_
        refine Finset.sum_le_sum fun s1 _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_image_le
      set K2 : ℝ := 2 * A * (w2 : ℝ) * W ^ 2 / ((M0 * a2 : ℕ) : ℝ) + 1
      set K1 : ℝ := (nuMod d M0 : ℝ) * (2 * A * (w1 : ℝ) * W ^ 2 / ((M0 * a1 : ℕ) : ℝ) + 1)
      have hK2_nn : 0 ≤ K2 := by dsimp [K2]; positivity
      have hK1_nn : 0 ≤ K1 := by dsimp [K1]; positivity
      calc ((#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℕ) : ℝ)
          ≤ ∑ u ∈ U_set, ∑ _s1 ∈ S1_set u, K2 :=
            le_trans h1 (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun s1 _ => hS2_card s1)
        _ ≤ ∑ _u ∈ U_set, K1 * K2 := by
            refine Finset.sum_le_sum fun u hu => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hS1_card u hu) hK2_nn
        _ = (#U_set : ℝ) * (K1 * K2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A * W / (Lu : ℝ)) * (K1 * K2) :=
            mul_le_mul_of_nonneg_right hU_card (mul_nonneg hK1_nn hK2_nn)
        _ = _ := by dsimp [K1, K2]; ring
    obtain ⟨hA_lo, hAw1_lo, hAw2_lo⟩ := scaleA_bounds_of_isOuterPolytope hB_pos hT3_pos ho
    rw [hT3_rpow] at hA_lo hAw1_lo hAw2_lo
    rw [← hM0_eq_abs] at hAw1_lo hAw2_lo
    set L20k : ℝ := (Real.log B) ^ (20000 : ℕ)
    have hL_gt2 : 2 < Real.log B := hcut.1
    have hL20k_pos : 0 < L20k := pow_pos (lt_trans zero_lt_two hL_gt2) 20000
    have hL20k_ge1 : 1 ≤ L20k := one_le_pow₀ (by linarith)
    have hL20k_inv_le1 : L20k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL20k_ge1
    have hA3_vol : A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2 =
        B / ((w1 : ℝ) * (w2 : ℝ) * (M0 : ℝ)) := by
      have hcube := scaleA_cube (m0 := m0) hB_pos.le hw1 hw2
      rw [← hM0_eq_abs] at hcube
      change A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2 = _
      rw [hcube]
      field_simp [hw1_r.ne', hw2_r.ne', hM0_r.ne']
    have h_ratio1 : (M0 : ℝ) / (A * (w1 : ℝ)) ≤ L20k⁻¹ := by
      rw [div_le_iff₀ (mul_pos hA_pos hw1_r), le_inv_mul_iff₀ hL20k_pos]
      exact hAw1_lo
    have h_ratio2 : (M0 : ℝ) / (A * (w2 : ℝ)) ≤ L20k⁻¹ := by
      rw [div_le_iff₀ (mul_pos hA_pos hw2_r), le_inv_mul_iff₀ hL20k_pos]
      exact hAw2_lo
    set V : ℝ := B / ((w1 : ℝ) * (w2 : ℝ) * (M0 : ℝ))
    have hV_pos : 0 < V := by dsimp [V]; positivity
    have h_termB : 2 * A ^ 2 * (w2 : ℝ) * W ^ 3 / ((M0 : ℝ) * (a2 : ℝ)) ≤
        2 * V * W ^ 3 * L20k⁻¹ := by
      have ha2_ge1 : (1 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast ha2
      calc 2 * A ^ 2 * (w2 : ℝ) * W ^ 3 / ((M0 : ℝ) * (a2 : ℝ))
          ≤ 2 * A ^ 2 * (w2 : ℝ) * W ^ 3 / ((M0 : ℝ) * 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left ha2_ge1 hM0_r.le)
        _ = 2 * (A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2) * W ^ 3 *
              ((M0 : ℝ) / (A * (w1 : ℝ))) := by
            field_simp [hA_pos.ne', hw1_r.ne', hM0_r.ne']
        _ = 2 * V * W ^ 3 * ((M0 : ℝ) / (A * (w1 : ℝ))) := by rw [hA3_vol]
        _ ≤ 2 * V * W ^ 3 * L20k⁻¹ :=
            mul_le_mul_of_nonneg_left h_ratio1 (by positivity)
    have h_termC : 2 * A ^ 2 * (w1 : ℝ) * W ^ 3 / ((M0 : ℝ) * (a1 : ℝ)) ≤
        2 * V * W ^ 3 * L20k⁻¹ := by
      have ha1_ge1 : (1 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast ha1
      calc 2 * A ^ 2 * (w1 : ℝ) * W ^ 3 / ((M0 : ℝ) * (a1 : ℝ))
          ≤ 2 * A ^ 2 * (w1 : ℝ) * W ^ 3 / ((M0 : ℝ) * 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left ha1_ge1 hM0_r.le)
        _ = 2 * (A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2) * W ^ 3 *
              ((M0 : ℝ) / (A * (w2 : ℝ))) := by
            field_simp [hA_pos.ne', hw2_r.ne', hM0_r.ne']
        _ = 2 * V * W ^ 3 * ((M0 : ℝ) / (A * (w2 : ℝ))) := by rw [hA3_vol]
        _ ≤ 2 * V * W ^ 3 * L20k⁻¹ :=
            mul_le_mul_of_nonneg_left h_ratio2 (by positivity)
    have h_termD : A * W ≤ V * W ^ 3 * L20k⁻¹ := by
      have hW_le_W3 : W ≤ W ^ 3 := by nlinarith
      calc A * W
          = (A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2) * W *
              ((M0 : ℝ) / (A * (w1 : ℝ))) * ((M0 : ℝ) / (A * (w2 : ℝ))) := by
            field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne', hM0_r.ne']
        _ = V * W * ((M0 : ℝ) / (A * (w1 : ℝ))) * ((M0 : ℝ) / (A * (w2 : ℝ))) := by
            rw [hA3_vol]
        _ ≤ V * W ^ 3 * L20k⁻¹ * 1 := by
            refine mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hW_le_W3 hV_pos.le)
                h_ratio1 (by positivity) (by positivity))
              (le_trans h_ratio2 hL20k_inv_le1) (by positivity) (by positivity)
        _ = V * W ^ 3 * L20k⁻¹ := mul_one _
    have hLu_r_pos : (0 : ℝ) < (Lu : ℝ) := by exact_mod_cast hLu_pos
    have ha1_r_pos : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast ha1
    have ha2_r_pos : (0 : ℝ) < (a2 : ℝ) := by exact_mod_cast ha2
    have h_termA : 4 * A ^ 3 * (w1 : ℝ) * (w2 : ℝ) * W ^ 5 /
        ((M0 : ℝ) ^ 2 * (a1 : ℝ) * (a2 : ℝ)) =
        4 * V * W ^ 5 / ((a1 : ℝ) * (a2 : ℝ)) := by
      have : 4 * A ^ 3 * (w1 : ℝ) * (w2 : ℝ) * W ^ 5 / ((M0 : ℝ) ^ 2 * (a1 : ℝ) * (a2 : ℝ)) =
          4 * (A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2) * W ^ 5 / ((a1 : ℝ) * (a2 : ℝ)) := by
        field_simp [hM0_r.ne', ha1_r_pos.ne', ha2_r_pos.ne']
      rw [this, hA3_vol]
    have hexpand :
        (A * W / (Lu : ℝ)) * (nuMod d M0 : ℝ) *
          (2 * A * (w1 : ℝ) * W ^ 2 / ((M0 * a1 : ℕ) : ℝ) + 1) *
          (2 * A * (w2 : ℝ) * W ^ 2 / ((M0 * a2 : ℕ) : ℝ) + 1) =
        ((nuMod d M0 : ℝ) / (Lu : ℝ)) *
          (4 * A ^ 3 * (w1 : ℝ) * (w2 : ℝ) * W ^ 5 / ((M0 : ℝ) ^ 2 * (a1 : ℝ) * (a2 : ℝ)) +
            2 * A ^ 2 * (w1 : ℝ) * W ^ 3 / ((M0 : ℝ) * (a1 : ℝ)) +
            2 * A ^ 2 * (w2 : ℝ) * W ^ 3 / ((M0 : ℝ) * (a2 : ℝ)) +
            A * W) := by
      push_cast
      field_simp [hLu_r_pos.ne', hM0_r.ne', ha1_r_pos.ne', ha2_r_pos.ne']
      ring
    rw [hexpand, h_termA] at hfib_prod
    have hsum_terms :
        4 * V * W ^ 5 / ((a1 : ℝ) * (a2 : ℝ)) +
          2 * A ^ 2 * (w1 : ℝ) * W ^ 3 / ((M0 : ℝ) * (a1 : ℝ)) +
          2 * A ^ 2 * (w2 : ℝ) * W ^ 3 / ((M0 : ℝ) * (a2 : ℝ)) +
          A * W ≤
        V * (4 * W ^ 5 / ((a1 : ℝ) * (a2 : ℝ)) + 5 * W ^ 3 * L20k⁻¹) := by
      have : 4 * V * W ^ 5 / ((a1 : ℝ) * (a2 : ℝ)) =
          V * (4 * W ^ 5 / ((a1 : ℝ) * (a2 : ℝ))) := by ring
      linarith only [this, h_termB, h_termC, h_termD]
    calc ((#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℕ) : ℝ)
        ≤ ((nuMod d M0 : ℝ) / (Lu : ℝ)) *
            (V * (4 * W ^ 5 / ((a1 : ℝ) * (a2 : ℝ)) + 5 * W ^ 3 * L20k⁻¹)) :=
          le_trans hfib_prod (mul_le_mul_of_nonneg_left hsum_terms (by positivity))
      _ = (B * (nuMod d M0 : ℝ) / ((w1 : ℝ) * (w2 : ℝ) * (M0 : ℝ))) *
            (4 * W ^ 5 / ((Lu : ℝ) * (a1 : ℝ) * (a2 : ℝ)) + 5 * W ^ 3 * L20k⁻¹ / (Lu : ℝ)) := by
          dsimp [V]
          field_simp [hw1_r.ne', hw2_r.ne', hM0_r.ne', hLu_r_pos.ne', ha1_r_pos.ne', ha2_r_pos.ne']
  · rw [if_neg hcond]
    have hemp : baseFiberDiv d B k w1 w2 m0 k0 a1 a2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨u, s1, s2⟩ hp
      unfold baseFiberDiv baseFiber innerSearchBox at hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨hu_box, _, _⟩, _, _, _, hu_cop⟩, _, ha1_gcd, ha2_gcd⟩
      have ha1_u : a1 ∣ u.natAbs := dvd_trans ha1_gcd (Nat.gcd_dvd_right _ _)
      have ha2_u : a2 ∣ u.natAbs := dvd_trans ha2_gcd (Nat.gcd_dvd_right _ _)
      have hcop1 : Nat.Coprime a1 M0 := hu_cop.coprime_dvd_left ha1_u
      have hcop2 : Nat.Coprime a2 M0 := hu_cop.coprime_dvd_left ha2_u
      obtain ⟨hu1, huU⟩ := Finset.mem_Icc.mp hu_box
      have hu_nat_pos : 1 ≤ u.natAbs := Int.natAbs_pos.mpr (by omega)
      have hLu_dvd : Lu ∣ u.natAbs := Nat.lcm_dvd ha1_u ha2_u
      have hLu_le_u : Lu ≤ u.natAbs := Nat.le_of_dvd hu_nat_pos hLu_dvd
      have hu_le_U : u.natAbs ≤ ⌊A * W⌋₊ := by
        rw [← hU_toNat]
        have h1 : (u.natAbs : ℤ) = (u.toNat : ℤ) := by
          rw [Int.natCast_natAbs, abs_of_pos (by omega), Int.toNat_of_nonneg (by omega)]
        rw [Int.ofNat_inj.mp h1]
        exact Int.toNat_le_toNat huU
      exact hcond ⟨le_trans hLu_le_u hu_le_U, hcop1, hcop2⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero]

lemma sum_outerPolytope_nuMod_div_le {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C_opoly : ℝ, 0 < C_opoly ∧ ∀ B : ℝ, 16 ≤ B →
      ∑ o ∈ outerPolytopeFinset B (shaveT3 B),
        (nuMod d o.2.2.natAbs : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ)) ≤
        C_opoly * (Real.log B) ^ 3 := by
  obtain ⟨C_nulog, hC_nulog_pos, hsum_nulog⟩ := sum_nuMod_div_le_log hd
  refine ⟨16 * C_nulog, by positivity, fun B hB => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hL2 : 2 < Real.log B := hcut.1
  have hT3_ge1 : 1 ≤ shaveT3 B := hcut.2.2.2.2.1
  set NB : ℕ := ⌊B⌋₊
  have hNB_pos : 1 ≤ NB := Nat.le_floor (by exact_mod_cast hB1)
  have hmax_NB : max (NB : ℝ) 1 = (NB : ℝ) := max_eq_left (by exact_mod_cast hNB_pos)
  have hlog_NB : Real.log (max (NB : ℝ) 1) + 1 ≤ 2 * Real.log B := by
    rw [hmax_NB]
    have hle : Real.log (NB : ℝ) ≤ Real.log B :=
      Real.log_le_log (by exact_mod_cast hNB_pos) (Nat.floor_le hB_pos.le)
    linarith
  let signedBox : Finset (ℕ × ℕ × ℕ × Fin 2) :=
    Finset.Icc 1 NB ×ˢ (Finset.Icc 1 NB ×ˢ (Finset.Icc 1 NB ×ˢ Finset.univ))
  let toSigned : ℤ × ℤ × ℤ → ℕ × ℕ × ℕ × Fin 2 := fun o =>
    (o.1.natAbs, o.2.1.natAbs, o.2.2.natAbs, if 0 < o.2.2 then 0 else 1)
  have hinj : Set.InjOn toSigned (outerPolytopeFinset B (shaveT3 B) : Set (ℤ × ℤ × ℤ)) := by
    rintro ⟨w1a, w2a, m0a⟩ ha ⟨w1b, w2b, m0b⟩ hb heq
    rw [Finset.mem_coe, mem_outerPolytopeFinset hB1 hT3_ge1] at ha hb
    dsimp [toSigned] at heq
    injection heq with h1 h23
    injection h23 with h2 h34
    injection h34 with h3 h4
    have hw1_eq : w1a = w1b := by
      have : (w1a.natAbs : ℤ) = (w1b.natAbs : ℤ) := congr_arg Nat.cast h1
      rwa [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos ha.1.1, abs_of_pos hb.1.1] at this
    have hw2_eq : w2a = w2b := by
      have : (w2a.natAbs : ℤ) = (w2b.natAbs : ℤ) := congr_arg Nat.cast h2
      rwa [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos ha.1.2.1, abs_of_pos hb.1.2.1] at this
    have hm0_eq : m0a = m0b := by
      have habs : |m0a| = |m0b| := by
        have : (m0a.natAbs : ℤ) = (m0b.natAbs : ℤ) := congr_arg Nat.cast h3
        rwa [Int.natCast_natAbs, Int.natCast_natAbs] at this
      by_cases hpa : 0 < m0a
      · rw [if_pos hpa] at h4
        have hpb : 0 < m0b := by
          by_contra hnb; rw [if_neg hnb] at h4; exact Fin.zero_ne_one h4
        rw [abs_of_pos hpa, abs_of_pos hpb] at habs; exact habs
      · rw [if_neg hpa] at h4
        have hnb : ¬ 0 < m0b := by
          intro hpb; rw [if_pos hpb] at h4; exact Fin.zero_ne_one h4.symm
        have hna : m0a < 0 := lt_of_le_of_ne (not_lt.mp hpa) ha.1.2.2.1
        have hnb' : m0b < 0 := lt_of_le_of_ne (not_lt.mp hnb) hb.1.2.2.1
        rw [abs_of_neg hna, abs_of_neg hnb'] at habs; linarith
    subst hw1_eq; subst hw2_eq; subst hm0_eq; rfl
  have hmaps : ∀ o ∈ outerPolytopeFinset B (shaveT3 B), toSigned o ∈ signedBox := by
    intro o ho_mem
    have ho := (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
    obtain ⟨hw1, hw1_hi, hw2, hw2_hi, hm0_lo, hm0_hi⟩ := outerPolytope_coord_bounds hB1 hT3_ge1 ho
    have hfl_eq : (⌊B⌋ : ℤ) = (NB : ℤ) := (Int.natCast_floor_eq_floor hB_pos.le).symm
    rw [hfl_eq] at hw1_hi hw2_hi hm0_lo hm0_hi
    dsimp [signedBox, toSigned]
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
    refine ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (by omega), ?_⟩,
      Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (by omega), ?_⟩,
      Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr ho.1.2.2.1, ?_⟩,
      Finset.mem_univ _⟩
    · have : (o.1.natAbs : ℤ) ≤ (NB : ℤ) := by rw [Int.natCast_natAbs, abs_of_pos hw1]; exact hw1_hi
      exact_mod_cast this
    · have : (o.2.1.natAbs : ℤ) ≤ (NB : ℤ) := by rw [Int.natCast_natAbs, abs_of_pos hw2]; exact hw2_hi
      exact_mod_cast this
    · have : (o.2.2.natAbs : ℤ) ≤ (NB : ℤ) := by
        rw [Int.natCast_natAbs, abs_le]; exact ⟨by omega, hm0_hi⟩
      exact_mod_cast this
  let g : ℕ × ℕ × ℕ × Fin 2 → ℝ := fun q =>
    (1 / (q.1 : ℝ)) * (1 / (q.2.1 : ℝ)) * ((nuMod d q.2.2.1 : ℝ) / (q.2.2.1 : ℝ))
  have hrew_sum : ∑ o ∈ outerPolytopeFinset B (shaveT3 B),
      (nuMod d o.2.2.natAbs : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ)) =
      ∑ o ∈ outerPolytopeFinset B (shaveT3 B), g (toSigned o) := by
    refine Finset.sum_congr rfl fun o ho_mem => ?_
    have ho := (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
    dsimp [g, toSigned]
    have hw1_cast : ((o.1.natAbs : ℕ) : ℝ) = (o.1 : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos ho.1.1]
    have hw2_cast : ((o.2.1.natAbs : ℕ) : ℝ) = (o.2.1 : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos ho.1.2.1]
    rw [hw1_cast, hw2_cast]; ring
  rw [hrew_sum, ← Finset.sum_image hinj]
  have hsub_img : (outerPolytopeFinset B (shaveT3 B)).image toSigned ⊆ signedBox := by
    intro q hq; obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hq; exact hmaps o ho
  have hbox_eval : ∑ q ∈ signedBox, g q =
      2 * (∑ w1 ∈ Finset.Icc 1 NB, (1 : ℝ) / (w1 : ℝ)) *
        (∑ w2 ∈ Finset.Icc 1 NB, (1 : ℝ) / (w2 : ℝ)) *
        (∑ M0 ∈ Finset.Icc 1 NB, (nuMod d M0 : ℝ) / (M0 : ℝ)) := by
    dsimp [signedBox, g]
    simp only [Finset.sum_product, Fin.sum_univ_two]
    have h2 : ∀ (w1 w2 M0 : ℕ),
        1 / (w1 : ℝ) * (1 / (w2 : ℝ)) * ((nuMod d M0 : ℝ) / (M0 : ℝ)) +
          1 / (w1 : ℝ) * (1 / (w2 : ℝ)) * ((nuMod d M0 : ℝ) / (M0 : ℝ)) =
        (2 * (1 / (w1 : ℝ))) * (1 / (w2 : ℝ)) * ((nuMod d M0 : ℝ) / (M0 : ℝ)) :=
      fun _ _ _ => by ring
    simp_rw [h2]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  calc ∑ q ∈ (outerPolytopeFinset B (shaveT3 B)).image toSigned, g q
      ≤ ∑ q ∈ signedBox, g q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by dsimp [g]; positivity)
    _ = 2 * (∑ w1 ∈ Finset.Icc 1 NB, (1 : ℝ) / (w1 : ℝ)) *
          (∑ w2 ∈ Finset.Icc 1 NB, (1 : ℝ) / (w2 : ℝ)) *
          (∑ M0 ∈ Finset.Icc 1 NB, (nuMod d M0 : ℝ) / (M0 : ℝ)) := hbox_eval
    _ ≤ 2 * (2 * Real.log B) * (2 * Real.log B) * (C_nulog * (2 * Real.log B)) := by
        have hs1 : ∑ w1 ∈ Finset.Icc 1 NB, (1 : ℝ) / (w1 : ℝ) ≤ 2 * Real.log B :=
          le_trans (sum_inv_Icc_le_log NB) hlog_NB
        have hs3 : ∑ M0 ∈ Finset.Icc 1 NB, (nuMod d M0 : ℝ) / (M0 : ℝ) ≤
            C_nulog * (2 * Real.log B) :=
          le_trans (hsum_nulog NB) (mul_le_mul_of_nonneg_left hlog_NB hC_nulog_pos.le)
        have p1 := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 2)
        have p2 := mul_le_mul p1 hs1 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        exact mul_le_mul p2 hs3 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 16 * C_nulog * (Real.log B) ^ 3 := by ring

private lemma umax_log_le {B : ℝ} (hB : 16 ≤ B) {w1 w2 m0 : ℤ}
    (ho : IsOuterPolytope B (shaveT3 B) w1 w2 m0) :
    Real.log (max (⌊scaleA B w1 w2 m0 * cuspW B⌋₊ : ℝ) 1) + 1 ≤ 402 * Real.log B := by
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hL2 : 2 < Real.log B := hcut.1
  have hW_pos : 0 < cuspW B := lt_of_lt_of_le zero_lt_one hcut.2.1
  have hT3_ge1 : 1 ≤ shaveT3 B := hcut.2.2.2.2.1
  obtain ⟨hw1, _, hw2, _, hm0_lo, hm0_hi⟩ := outerPolytope_coord_bounds hB1 hT3_ge1 ho
  have hw1_r : (1 : ℝ) ≤ (w1 : ℝ) := by exact_mod_cast hw1
  have hw2_r : (1 : ℝ) ≤ (w2 : ℝ) := by exact_mod_cast hw2
  have hm0_abs_B : |(m0 : ℝ)| ≤ B := by
    rw [abs_le]
    have hfl : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
    have h1 : (m0 : ℝ) ≤ (⌊B⌋ : ℝ) := by exact_mod_cast hm0_hi
    have h2 : -(⌊B⌋ : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0_lo
    exact ⟨by linarith, by linarith⟩
  have hA_pos : 0 < scaleA B w1 w2 m0 := scaleA_pos hB_pos hw1 hw2 ho.1.2.2.1
  have hA_le_B : scaleA B w1 w2 m0 ≤ B := by
    have hcube := scaleA_cube (m0 := m0) hB_pos.le hw1 hw2
    have hdenom_ge1 : (1 : ℝ) ≤ (w1 : ℝ) ^ 2 * (w2 : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hw1_r) (one_le_pow₀ hw2_r)
    have hA3_le : (scaleA B w1 w2 m0) ^ 3 ≤ B ^ 3 := by
      rw [hcube]
      calc B * |(m0 : ℝ)| / ((w1 : ℝ) ^ 2 * (w2 : ℝ) ^ 2)
          ≤ B * |(m0 : ℝ)| / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hdenom_ge1
        _ ≤ B * B := by linarith [mul_le_mul_of_nonneg_left hm0_abs_B hB_pos.le]
        _ ≤ B ^ 3 := by
            have : B ^ 2 * 1 ≤ B ^ 2 * B := mul_le_mul_of_nonneg_left hB1 (sq_nonneg B)
            linarith
    exact (pow_le_pow_iff_left₀ hA_pos.le hB_pos.le (by norm_num : 3 ≠ 0)).mp hA3_le
  have hlog_le_B : Real.log B ≤ B := by
    have := Real.log_le_sub_one_of_pos hB_pos
    linarith
  have hW_le : cuspW B ≤ B ^ (400 : ℕ) := by
    unfold cuspW; exact pow_le_pow_left₀ (by linarith) hlog_le_B 400
  have hU_le : (⌊scaleA B w1 w2 m0 * cuspW B⌋₊ : ℝ) ≤ B ^ (401 : ℕ) := by
    calc (⌊scaleA B w1 w2 m0 * cuspW B⌋₊ : ℝ)
        ≤ scaleA B w1 w2 m0 * cuspW B := Nat.floor_le (mul_nonneg hA_pos.le hW_pos.le)
      _ ≤ B * B ^ (400 : ℕ) := mul_le_mul hA_le_B hW_le hW_pos.le hB_pos.le
      _ = B ^ (401 : ℕ) := by ring
  have h1_le_B401 : (1 : ℝ) ≤ B ^ (401 : ℕ) := one_le_pow₀ hB1
  have hmax_le : max (⌊scaleA B w1 w2 m0 * cuspW B⌋₊ : ℝ) 1 ≤ B ^ (401 : ℕ) :=
    max_le hU_le h1_le_B401
  have hlog_max : Real.log (max (⌊scaleA B w1 w2 m0 * cuspW B⌋₊ : ℝ) 1) ≤ 401 * Real.log B := by
    calc Real.log (max (⌊scaleA B w1 w2 m0 * cuspW B⌋₊ : ℝ) 1)
        ≤ Real.log (B ^ (401 : ℕ)) := Real.log_le_log (by positivity) hmax_le
      _ = 401 * Real.log B := by rw [Real.log_pow]; norm_num
  linarith

/-- Secondary Möbius truncation (`a₁ ≤ sieveT1a B`, `a₂ ≤ sieveT1b B`) with `O_d(B)` error. -/
theorem abs_k0_sieve_sub_k0_a1_a2_sieve_le {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C_a12 : ℝ, 0 < C_a12 ∧ ∀ (k : Fin 3) (B : ℝ), 16 ≤ B →
      |∑ o ∈ outerPolytopeFinset B (shaveT3 B),
        ∑ k0 ∈ Finset.Icc 1 (sieveT0 B), (μ k0 : ℝ) *
          ((#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ) -
            ∑ a1 ∈ Finset.Icc 1 (sieveT1a B), ∑ a2 ∈ Finset.Icc 1 (sieveT1b B),
              (μ a1 : ℝ) * (μ a2 : ℝ) *
                (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ))| ≤
        C_a12 * B := by
  obtain ⟨C_opoly, hC_opoly_pos, hopoly_le⟩ := sum_outerPolytope_nuMod_div_le hd
  refine ⟨5000 * C_opoly, by positivity, fun k B hB => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hL2 : 2 < Real.log B := hcut.1
  have hL1 : 1 ≤ Real.log B := by linarith
  have hW_pos : 0 < cuspW B := lt_of_lt_of_le zero_lt_one hcut.2.1
  have hT3_ge1 : 1 ≤ shaveT3 B := hcut.2.2.2.2.1
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  set T0 : ℕ := sieveT0 B
  set T1a : ℕ := sieveT1a B
  set T1b : ℕ := sieveT1b B
  have hT0_hi : (T0 : ℝ) ≤ L ^ (400 : ℕ) := hcut.2.2.2.2.2.2.2.2.1
  have hT1a_pos : 1 ≤ T1a := hcut.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT1a_lo : L ^ (2800 : ℕ) / 8 ≤ (T1a : ℝ) := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT1a_hi : (T1a : ℝ) ≤ L ^ (2800 : ℕ) := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT1b_pos : 1 ≤ T1b := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT1b_lo : L ^ (5600 : ℕ) / 64 ≤ (T1b : ℝ) := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set OSet := outerPolytopeFinset B (shaveT3 B)
  have hper_ok : ∀ o ∈ OSet, ∀ k0 ∈ Finset.Icc 1 T0,
      |(μ k0 : ℝ) *
        ((#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ) -
          ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
            (μ a1 : ℝ) * (μ a2 : ℝ) *
              (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ))| ≤
      (B * (nuMod d o.2.2.natAbs : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
        (4 * (cuspW B) ^ 5 / (T1a : ℝ) +
          (T1a : ℝ) * (4 * (cuspW B) ^ 5 / (T1b : ℝ)) +
          (1 + (T1a : ℝ)) * (5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * (402 * L))) := by
    intro o ho_mem k0 _
    have ho : IsOuterPolytope B (shaveT3 B) o.1 o.2.1 o.2.2 :=
      (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
    have hA_pos : 0 < scaleA B o.1 o.2.1 o.2.2 :=
      scaleA_pos hB_pos ho.1.1 ho.1.2.1 ho.1.2.2.1
    set U_max : ℕ := ⌊scaleA B o.1 o.2.1 o.2.2 * cuspW B⌋₊
    set BF0 : Finset (ℤ × ℤ × ℤ) :=
      (baseFiber d B k o.1 o.2.1 o.2.2).filter fun p =>
        k0 ∣ Nat.gcd (innerS0 d o.1 o.2.1 o.2.2 p.1 p.2.1 p.2.2).natAbs
          (innerW0 o.1 o.2.1 o.2.2 p.2.1 p.2.2).natAbs
    let g1 : ℤ × ℤ × ℤ → ℕ := fun p => Nat.gcd p.2.1.natAbs p.1.natAbs
    let g2 : ℤ × ℤ × ℤ → ℕ := fun p => Nat.gcd p.2.2.natAbs p.1.natAbs
    have hg_bounds : ∀ p ∈ BF0, 1 ≤ g1 p ∧ g1 p ≤ U_max ∧ 1 ≤ g2 p ∧ g2 p ≤ U_max := by
      intro p hp
      have hp_base := (Finset.mem_filter.mp hp).1
      unfold baseFiber innerSearchBox at hp_base
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp_base
      obtain ⟨hu1, huU⟩ := hp_base.1.1
      have hu_pos : 1 ≤ p.1.natAbs := Int.natAbs_pos.mpr (by omega)
      have hu_le : p.1.natAbs ≤ U_max := by
        have hfl_eq : (⌊scaleA B o.1 o.2.1 o.2.2 * cuspW B⌋ : ℤ) = (U_max : ℤ) :=
          (Int.natCast_floor_eq_floor (mul_nonneg hA_pos.le hW_pos.le)).symm
        rw [hfl_eq] at huU
        have : (p.1.natAbs : ℤ) ≤ (U_max : ℤ) := by
          rw [Int.natCast_natAbs, abs_of_pos hu1]; exact huU
        exact_mod_cast this
      exact ⟨Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hu_pos,
        le_trans (Nat.le_of_dvd hu_pos (Nat.gcd_dvd_right _ _)) hu_le,
        Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hu_pos,
        le_trans (Nat.le_of_dvd hu_pos (Nat.gcd_dvd_right _ _)) hu_le⟩
    have hsemi_eq : (#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ) =
        ∑ p ∈ BF0, (if g1 p = 1 then (1 : ℝ) else 0) * (if g2 p = 1 then (1 : ℝ) else 0) := by
      have hfilt : semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0 =
          BF0.filter (fun p => g1 p = 1 ∧ g2 p = 1) := by
        ext p
        unfold semiGoodFiberDivK0 semiGoodFiber
        dsimp [BF0, g1, g2]
        simp only [Finset.mem_filter, Nat.coprime_iff_gcd_eq_one]
        tauto
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h1 : g1 p = 1 <;> by_cases h2 : g2 p = 1 <;> simp [h1, h2]
    have hsieve12_eq :
        ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
          (μ a1 : ℝ) * (μ a2 : ℝ) * (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ) =
        ∑ p ∈ BF0,
          (∑ a1 ∈ (Finset.Icc 1 T1a).filter (fun a1 => a1 ∣ g1 p), (μ a1 : ℝ)) *
          (∑ a2 ∈ (Finset.Icc 1 T1b).filter (fun a2 => a2 ∣ g2 p), (μ a2 : ℝ)) := by
      have hbf_eq : ∀ a1 a2, baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2 =
          BF0.filter (fun p => a1 ∣ g1 p ∧ a2 ∣ g2 p) := fun a1 a2 => by
        ext p; unfold baseFiberDiv; dsimp [BF0, g1, g2]
        simp only [Finset.mem_filter]; tauto
      have hterm : ∀ a1 a2,
          (μ a1 : ℝ) * (μ a2 : ℝ) * (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ) =
          ∑ p ∈ BF0, (if a1 ∣ g1 p then (μ a1 : ℝ) else 0) *
            (if a2 ∣ g2 p then (μ a2 : ℝ) else 0) := fun a1 a2 => by
        rw [hbf_eq, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : a1 ∣ g1 p <;> by_cases h2 : a2 ∣ g2 p <;> simp [h1, h2]
      simp_rw [hterm]
      conv_lhs => arg 2; ext a1; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
    have hmu_k0 : |(μ k0 : ℝ)| ≤ 1 := by
      have := abs_moebius_le_one (n := k0); exact_mod_cast this
    have hdiff_le_sums :
        |(#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ) -
          ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
            (μ a1 : ℝ) * (μ a2 : ℝ) *
              (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ)| ≤
        (∑ a1 ∈ Finset.Icc (T1a + 1) U_max,
          (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 1) : ℝ)) +
        (∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc (T1b + 1) U_max,
          (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ)) := by
      rw [hsemi_eq, hsieve12_eq, ← Finset.sum_sub_distrib]
      have hpt : ∀ p ∈ BF0,
          |(if g1 p = 1 then (1 : ℝ) else 0) * (if g2 p = 1 then (1 : ℝ) else 0) -
            (∑ a1 ∈ (Finset.Icc 1 T1a).filter (fun a1 => a1 ∣ g1 p), (μ a1 : ℝ)) *
            (∑ a2 ∈ (Finset.Icc 1 T1b).filter (fun a2 => a2 ∣ g2 p), (μ a2 : ℝ))| ≤
          (∑ a1 ∈ Finset.Icc (T1a + 1) U_max, if a1 ∣ g1 p ∧ 1 ∣ g2 p then (1 : ℝ) else 0) +
          (∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc (T1b + 1) U_max,
            if a1 ∣ g1 p ∧ a2 ∣ g2 p then (1 : ℝ) else 0) := by
        intro p hp
        obtain ⟨hg1_pos, hg1_hi, hg2_pos, hg2_hi⟩ := hg_bounds p hp
        set I1 : ℝ := if g1 p = 1 then 1 else 0
        set I2 : ℝ := if g2 p = 1 then 1 else 0
        set S1a : ℝ := ∑ a1 ∈ (Finset.Icc 1 T1a).filter (fun a1 => a1 ∣ g1 p), (μ a1 : ℝ)
        set S2b : ℝ := ∑ a2 ∈ (Finset.Icc 1 T1b).filter (fun a2 => a2 ∣ g2 p), (μ a2 : ℝ)
        have hsplit_alg : I1 * I2 - S1a * S2b = (I1 - S1a) * I2 + S1a * (I2 - S2b) := by ring
        have hI2_le1 : |I2| ≤ 1 := by dsimp [I2]; split_ifs <;> norm_num
        have hrem1 : |I1 - S1a| ≤
            ∑ a1 ∈ Finset.Icc (T1a + 1) U_max, if a1 ∣ g1 p ∧ 1 ∣ g2 p then (1 : ℝ) else 0 := by
          refine le_trans (abs_moebius_trunc_sub_le hg1_pos) ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one)
          intro a1 ha1
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, one_dvd, and_true] at ha1 ⊢
          exact ⟨⟨by omega, le_trans (Nat.le_of_dvd hg1_pos ha1.1.1) hg1_hi⟩, ha1.1.1⟩
        have hrem2 : |I2 - S2b| ≤
            ∑ a2 ∈ Finset.Icc (T1b + 1) U_max, if a2 ∣ g2 p then (1 : ℝ) else 0 := by
          refine le_trans (abs_moebius_trunc_sub_le hg2_pos) ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one)
          intro a2 ha2
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha2 ⊢
          exact ⟨⟨by omega, le_trans (Nat.le_of_dvd hg2_pos ha2.1.1) hg2_hi⟩, ha2.1.1⟩
        have hS1a_abs : |S1a| ≤ ∑ a1 ∈ Finset.Icc 1 T1a, if a1 ∣ g1 p then (1 : ℝ) else 0 := by
          dsimp [S1a]
          rw [← Finset.sum_filter]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a1 _ => ?_)
          have := abs_moebius_le_one (n := a1); exact_mod_cast this
        calc |I1 * I2 - S1a * S2b|
            = |(I1 - S1a) * I2 + S1a * (I2 - S2b)| := by rw [hsplit_alg]
          _ ≤ |(I1 - S1a) * I2| + |S1a * (I2 - S2b)| := abs_add_le _ _
          _ = |I1 - S1a| * |I2| + |S1a| * |I2 - S2b| := by rw [abs_mul, abs_mul]
          _ ≤ |I1 - S1a| * 1 +
                (∑ a1 ∈ Finset.Icc 1 T1a, if a1 ∣ g1 p then (1 : ℝ) else 0) *
                (∑ a2 ∈ Finset.Icc (T1b + 1) U_max, if a2 ∣ g2 p then (1 : ℝ) else 0) :=
              add_le_add (mul_le_mul_of_nonneg_left hI2_le1 (abs_nonneg _))
                (mul_le_mul hS1a_abs hrem2 (abs_nonneg _)
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
          _ ≤ (∑ a1 ∈ Finset.Icc (T1a + 1) U_max, if a1 ∣ g1 p ∧ 1 ∣ g2 p then (1 : ℝ) else 0) +
                (∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc (T1b + 1) U_max,
                  if a1 ∣ g1 p ∧ a2 ∣ g2 p then (1 : ℝ) else 0) := by
              rw [mul_one, Finset.sum_mul_sum]
              refine add_le_add hrem1 (le_of_eq (Finset.sum_congr rfl fun a1 _ =>
                Finset.sum_congr rfl fun a2 _ => ?_))
              by_cases h1 : a1 ∣ g1 p <;> by_cases h2 : a2 ∣ g2 p <;> simp [h1, h2]
      have hbf_card : ∀ a1 a2, (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ) =
          ∑ p ∈ BF0, if a1 ∣ g1 p ∧ a2 ∣ g2 p then (1 : ℝ) else 0 := fun a1 a2 => by
        have hbf_eq : baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2 =
            BF0.filter (fun p => a1 ∣ g1 p ∧ a2 ∣ g2 p) := by
          ext p; unfold baseFiberDiv; dsimp [BF0, g1, g2]
          simp only [Finset.mem_filter]; tauto
        rw [hbf_eq, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      calc |∑ p ∈ BF0,
              ((if g1 p = 1 then (1 : ℝ) else 0) * (if g2 p = 1 then (1 : ℝ) else 0) -
                (∑ a1 ∈ (Finset.Icc 1 T1a).filter (fun a1 => a1 ∣ g1 p), (μ a1 : ℝ)) *
                (∑ a2 ∈ (Finset.Icc 1 T1b).filter (fun a2 => a2 ∣ g2 p), (μ a2 : ℝ)))|
          ≤ ∑ p ∈ BF0,
              ((∑ a1 ∈ Finset.Icc (T1a + 1) U_max, if a1 ∣ g1 p ∧ 1 ∣ g2 p then (1 : ℝ) else 0) +
                (∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc (T1b + 1) U_max,
                  if a1 ∣ g1 p ∧ a2 ∣ g2 p then (1 : ℝ) else 0)) :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpt)
        _ = (∑ a1 ∈ Finset.Icc (T1a + 1) U_max,
              (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 1) : ℝ)) +
            (∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc (T1b + 1) U_max,
              (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ)) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_comm]; simp_rw [hbf_card]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              rw [Finset.sum_comm]; simp_rw [hbf_card]
    set V_nu : ℝ := B * (nuMod d o.2.2.natAbs : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))
    have hV_nu_nn : 0 ≤ V_nu := by
      dsimp [V_nu]
      have hw1_nn : (0 : ℝ) ≤ (o.1 : ℝ) := by exact_mod_cast ho.1.1.le
      have hw2_nn : (0 : ℝ) ≤ (o.2.1 : ℝ) := by exact_mod_cast ho.1.2.1.le
      positivity
    have hlogU : Real.log (max (U_max : ℝ) 1) + 1 ≤ 402 * L := umax_log_le hB ho
    have htail_sq_1 : ∑ a1 ∈ Finset.Icc (T1a + 1) U_max, (1 : ℝ) / (a1 : ℝ) ^ 2 ≤ 1 / (T1a : ℝ) :=
      sum_inv_sq_Icc_tail_le hT1a_pos
    have htail_sq_2 : ∑ a2 ∈ Finset.Icc (T1b + 1) U_max, (1 : ℝ) / (a2 : ℝ) ^ 2 ≤ 1 / (T1b : ℝ) :=
      sum_inv_sq_Icc_tail_le hT1b_pos
    have hinv_U : ∑ n ∈ Finset.Icc (T1a + 1) U_max, (1 : ℝ) / (n : ℝ) ≤ 402 * L := by
      have hsub : Finset.Icc (T1a + 1) U_max ⊆ Finset.Icc 1 U_max :=
        Finset.Icc_subset_Icc_left (by omega)
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        (le_trans (sum_inv_Icc_le_log U_max) hlogU)
    have hinv_U2 : ∑ n ∈ Finset.Icc (T1b + 1) U_max, (1 : ℝ) / (n : ℝ) ≤ 402 * L := by
      have hsub : Finset.Icc (T1b + 1) U_max ⊆ Finset.Icc 1 U_max :=
        Finset.Icc_subset_Icc_left (by omega)
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        (le_trans (sum_inv_Icc_le_log U_max) hlogU)
    have hsum1_bound :
        ∑ a1 ∈ Finset.Icc (T1a + 1) U_max,
          (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 1) : ℝ) ≤
        V_nu * (4 * (cuspW B) ^ 5 / (T1a : ℝ) +
          5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * (402 * L)) := by
      have hterm1 : ∀ a1 ∈ Finset.Icc (T1a + 1) U_max,
          (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 1) : ℝ) ≤
          V_nu * (4 * (cuspW B) ^ 5 * ((1 : ℝ) / (a1 : ℝ) ^ 2) +
            5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * ((1 : ℝ) / (a1 : ℝ))) := by
        intro a1 ha1
        have ha1_pos : 1 ≤ a1 := le_trans (by omega : 1 ≤ T1a + 1) (Finset.mem_Icc.mp ha1).1
        have hc := card_baseFiberDiv_le (d := d) (k := k) hB ho k0 ha1_pos le_rfl
        split_ifs at hc with hif
        · refine le_trans hc (le_of_eq ?_)
          dsimp only [V_nu, L]
          rw [Nat.lcm_one_right, Nat.cast_one, mul_one]
          ring
        · refine le_trans hc ?_; positivity
      calc ∑ a1 ∈ Finset.Icc (T1a + 1) U_max, (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 1) : ℝ)
          ≤ ∑ a1 ∈ Finset.Icc (T1a + 1) U_max,
              V_nu * (4 * (cuspW B) ^ 5 * ((1 : ℝ) / (a1 : ℝ) ^ 2) +
                5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * ((1 : ℝ) / (a1 : ℝ))) :=
            Finset.sum_le_sum hterm1
        _ = V_nu * (4 * (cuspW B) ^ 5 * (∑ a1 ∈ Finset.Icc (T1a + 1) U_max, (1 : ℝ) / (a1 : ℝ) ^ 2) +
              5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ *
                (∑ a1 ∈ Finset.Icc (T1a + 1) U_max, (1 : ℝ) / (a1 : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ V_nu * (4 * (cuspW B) ^ 5 * (1 / (T1a : ℝ)) +
              5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * (402 * L)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left htail_sq_1 (by positivity))
              (mul_le_mul_of_nonneg_left hinv_U (by positivity))) hV_nu_nn
        _ = _ := by ring
    have hsum2_bound :
        ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc (T1b + 1) U_max,
          (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ) ≤
        V_nu * ((T1a : ℝ) * (4 * (cuspW B) ^ 5 / (T1b : ℝ)) +
          (T1a : ℝ) * (5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * (402 * L))) := by
      have hterm2 : ∀ a1 ∈ Finset.Icc 1 T1a, ∀ a2 ∈ Finset.Icc (T1b + 1) U_max,
          (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ) ≤
          V_nu * (4 * (cuspW B) ^ 5 * ((1 : ℝ) / (a2 : ℝ) ^ 2) +
            5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * ((1 : ℝ) / (a2 : ℝ))) := by
        intro a1 ha1 a2 ha2
        have ha1_pos : 1 ≤ a1 := (Finset.mem_Icc.mp ha1).1
        have ha2_pos : 1 ≤ a2 := le_trans (by omega : 1 ≤ T1b + 1) (Finset.mem_Icc.mp ha2).1
        have hc := card_baseFiberDiv_le (d := d) (k := k) hB ho k0 ha1_pos ha2_pos
        split_ifs at hc with hif
        · refine le_trans hc (mul_le_mul_of_nonneg_left ?_ hV_nu_nn)
          have hLu_pos : 1 ≤ Nat.lcm a1 a2 :=
            Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
          have ha2_le_Lu : (a2 : ℝ) ≤ (Nat.lcm a1 a2 : ℝ) :=
            by exact_mod_cast Nat.le_of_dvd hLu_pos (Nat.dvd_lcm_right a1 a2)
          have ha1_ge1 : (1 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast ha1_pos
          have ha2_pos_r : (0 : ℝ) < (a2 : ℝ) := by exact_mod_cast ha2_pos
          have hden1 : (a2 : ℝ) ^ 2 ≤ (Nat.lcm a1 a2 : ℝ) * (a1 : ℝ) * (a2 : ℝ) := by
            calc (a2 : ℝ) ^ 2 = (a2 : ℝ) * 1 * (a2 : ℝ) := by ring
              _ ≤ (Nat.lcm a1 a2 : ℝ) * (a1 : ℝ) * (a2 : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul ha2_le_Lu ha1_ge1 zero_le_one (by positivity)) ha2_pos_r.le
          have hp1 : 4 * (cuspW B) ^ 5 / ((Nat.lcm a1 a2 : ℝ) * (a1 : ℝ) * (a2 : ℝ)) ≤
              4 * (cuspW B) ^ 5 * ((1 : ℝ) / (a2 : ℝ) ^ 2) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha2_pos_r) hden1
          have hp2 : 5 * (cuspW B) ^ 3 * ((Real.log B) ^ (20000 : ℕ))⁻¹ / (Nat.lcm a1 a2 : ℝ) ≤
              5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * ((1 : ℝ) / (a2 : ℝ)) := by
            dsimp only [L]; rw [mul_one_div]
            exact div_le_div_of_nonneg_left (by positivity) ha2_pos_r ha2_le_Lu
          exact add_le_add hp1 hp2
        · refine le_trans hc ?_; positivity
      have hcard_a1 : #(Finset.Icc 1 T1a) = T1a := by rw [Nat.card_Icc]; omega
      calc ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc (T1b + 1) U_max,
              (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ)
          ≤ ∑ _a1 ∈ Finset.Icc 1 T1a,
              V_nu * (4 * (cuspW B) ^ 5 * (1 / (T1b : ℝ)) +
                5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * (402 * L)) := by
            refine Finset.sum_le_sum fun a1 ha1 => ?_
            calc ∑ a2 ∈ Finset.Icc (T1b + 1) U_max,
                    (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ)
                ≤ ∑ a2 ∈ Finset.Icc (T1b + 1) U_max,
                    V_nu * (4 * (cuspW B) ^ 5 * ((1 : ℝ) / (a2 : ℝ) ^ 2) +
                      5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * ((1 : ℝ) / (a2 : ℝ))) :=
                  Finset.sum_le_sum (hterm2 a1 ha1)
              _ = V_nu * (4 * (cuspW B) ^ 5 * (∑ a2 ∈ Finset.Icc (T1b + 1) U_max, (1 : ℝ) / (a2 : ℝ) ^ 2) +
                    5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ *
                      (∑ a2 ∈ Finset.Icc (T1b + 1) U_max, (1 : ℝ) / (a2 : ℝ))) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              _ ≤ V_nu * (4 * (cuspW B) ^ 5 * (1 / (T1b : ℝ)) +
                    5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * (402 * L)) :=
                  mul_le_mul_of_nonneg_left (add_le_add
                    (mul_le_mul_of_nonneg_left htail_sq_2 (by positivity))
                    (mul_le_mul_of_nonneg_left hinv_U2 (by positivity))) hV_nu_nn
        _ = _ := by rw [Finset.sum_const, hcard_a1, nsmul_eq_mul]; ring
    rw [abs_mul]
    calc |(μ k0 : ℝ)| * |(#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ) - _|
        ≤ 1 * ((∑ a1 ∈ Finset.Icc (T1a + 1) U_max,
              (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 1) : ℝ)) +
            (∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc (T1b + 1) U_max,
              (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ))) :=
          mul_le_mul hmu_k0 hdiff_le_sums (abs_nonneg _) zero_le_one
      _ ≤ V_nu * (4 * (cuspW B) ^ 5 / (T1a : ℝ) +
            (T1a : ℝ) * (4 * (cuspW B) ^ 5 / (T1b : ℝ)) +
            (1 + (T1a : ℝ)) * (5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * (402 * L))) := by
          linarith only [hsum1_bound, hsum2_bound]
  have hcard_T0 : #(Finset.Icc 1 T0) = T0 := by rw [Nat.card_Icc]; omega
  set K_err : ℝ := 4 * (cuspW B) ^ 5 / (T1a : ℝ) +
    (T1a : ℝ) * (4 * (cuspW B) ^ 5 / (T1b : ℝ)) +
    (1 + (T1a : ℝ)) * (5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * (402 * L))
  have hK_err_nn : 0 ≤ K_err := by
    dsimp [K_err]
    have : (0 : ℝ) < (T1a : ℝ) := by exact_mod_cast hT1a_pos
    have : (0 : ℝ) < (T1b : ℝ) := by exact_mod_cast hT1b_pos
    positivity
  have hK_decay : (T0 : ℝ) * K_err * L ^ 3 ≤ 5000 := by
    have hW5 : (cuspW B) ^ 5 = L ^ (2000 : ℕ) := by unfold cuspW; dsimp [L]; ring
    have hW3 : (cuspW B) ^ 3 = L ^ (1200 : ℕ) := by unfold cuspW; dsimp [L]; ring
    have hT1a_pos_r : (0 : ℝ) < (T1a : ℝ) := by exact_mod_cast hT1a_pos
    have hT1b_pos_r : (0 : ℝ) < (T1b : ℝ) := by exact_mod_cast hT1b_pos
    have hp1 : (T0 : ℝ) * (4 * (cuspW B) ^ 5 / (T1a : ℝ)) * L ^ 3 ≤ 32 := by
      rw [hW5]
      calc (T0 : ℝ) * (4 * L ^ (2000 : ℕ) / (T1a : ℝ)) * L ^ 3
          ≤ L ^ (400 : ℕ) * (4 * L ^ (2000 : ℕ) / (L ^ (2800 : ℕ) / 8)) * L ^ 3 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hT0_hi
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hT1a_lo)
                (by positivity) (by positivity))
              (by positivity)
        _ = 32 * (L ^ (2403 : ℕ) / L ^ (2800 : ℕ)) := by
            have hL2800 : L ^ (2800 : ℕ) ≠ 0 := by positivity
            field_simp [hL2800]; ring
        _ ≤ 32 * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hL1 (by omega))) (by norm_num)
        _ = 32 := mul_one _
    have hp2 : (T0 : ℝ) * ((T1a : ℝ) * (4 * (cuspW B) ^ 5 / (T1b : ℝ))) * L ^ 3 ≤ 256 := by
      rw [hW5]
      calc (T0 : ℝ) * ((T1a : ℝ) * (4 * L ^ (2000 : ℕ) / (T1b : ℝ))) * L ^ 3
          ≤ L ^ (400 : ℕ) * (L ^ (2800 : ℕ) * (4 * L ^ (2000 : ℕ) / (L ^ (5600 : ℕ) / 64))) * L ^ 3 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hT0_hi
                (mul_le_mul hT1a_hi
                  (div_le_div_of_nonneg_left (by positivity) (by positivity) hT1b_lo)
                  (by positivity) (by positivity))
                (by positivity) (by positivity))
              (by positivity)
        _ = 256 * (L ^ (5203 : ℕ) / L ^ (5600 : ℕ)) := by
            have hL5600 : L ^ (5600 : ℕ) ≠ 0 := by positivity
            field_simp [hL5600]; ring
        _ ≤ 256 * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hL1 (by omega))) (by norm_num)
        _ = 256 := mul_one _
    have hp3 : (T0 : ℝ) * ((1 + (T1a : ℝ)) * (5 * (cuspW B) ^ 3 * (L ^ (20000 : ℕ))⁻¹ * (402 * L))) * L ^ 3 ≤
        4020 := by
      rw [hW3]
      have h1_T1a : 1 + (T1a : ℝ) ≤ 2 * L ^ (2800 : ℕ) := by
        have : (1 : ℝ) ≤ L ^ (2800 : ℕ) := one_le_pow₀ hL1
        linarith
      calc (T0 : ℝ) * ((1 + (T1a : ℝ)) * (5 * L ^ (1200 : ℕ) * (L ^ (20000 : ℕ))⁻¹ * (402 * L))) * L ^ 3
          ≤ L ^ (400 : ℕ) * ((2 * L ^ (2800 : ℕ)) *
              (5 * L ^ (1200 : ℕ) * (L ^ (20000 : ℕ))⁻¹ * (402 * L))) * L ^ 3 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hT0_hi
                (mul_le_mul_of_nonneg_right h1_T1a (by positivity))
                (by positivity) (by positivity))
              (by positivity)
        _ = 4020 * (L ^ (4404 : ℕ) / L ^ (20000 : ℕ)) := by
            have hL20k : L ^ (20000 : ℕ) ≠ 0 := by positivity
            field_simp [hL20k]; ring
        _ ≤ 4020 * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ hL1 (by omega))) (by norm_num)
        _ = 4020 := mul_one _
    dsimp [K_err]
    linarith only [hp1, hp2, hp3]
  calc |∑ o ∈ OSet, ∑ k0 ∈ Finset.Icc 1 T0, (μ k0 : ℝ) *
          ((#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ) -
            ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
              (μ a1 : ℝ) * (μ a2 : ℝ) *
                (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ))|
      ≤ ∑ o ∈ OSet, ∑ k0 ∈ Finset.Icc 1 T0,
          |(μ k0 : ℝ) *
            ((#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ) -
              ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
                (μ a1 : ℝ) * (μ a2 : ℝ) *
                  (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ))| :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ o ∈ OSet, ∑ _k0 ∈ Finset.Icc 1 T0,
          (B * (nuMod d o.2.2.natAbs : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) * K_err :=
        Finset.sum_le_sum fun o ho => Finset.sum_le_sum (hper_ok o ho)
    _ = B * (T0 : ℝ) * K_err *
          (∑ o ∈ OSet,
            (nuMod d o.2.2.natAbs : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) := by
        simp only [Finset.sum_const, hcard_T0, nsmul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ B * (T0 : ℝ) * K_err * (C_opoly * L ^ 3) :=
        mul_le_mul_of_nonneg_left (hopoly_le B hB) (by positivity)
    _ = C_opoly * ((T0 : ℝ) * K_err * L ^ 3) * B := by ring
    _ ≤ C_opoly * 5000 * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK_decay hC_opoly_pos.le) hB_pos.le
    _ = 5000 * C_opoly * B := by ring

/-! ### Milestone 3A: 1D `OrdConnected` Decompositions and Cubic Slice Structure of `Cone3DGood` -/

/-- A subset `S ⊆ ℝ` admits an `m`-piece order-connected partition if it is the union of `m`
pairwise disjoint `OrdConnected` intervals. -/
def DecompOrdConnected (m : ℕ) (S : Set ℝ) : Prop :=
  ∃ I : Fin m → Set ℝ,
    (∀ i, (I i).OrdConnected) ∧
    Pairwise (fun i j => Disjoint (I i) (I j)) ∧
    S = ⋃ i, I i

private lemma ordConnected_inter {A B : Set ℝ} (hA : A.OrdConnected) (hB : B.OrdConnected) :
    (A ∩ B).OrdConnected :=
  ⟨fun _ hx _ hy _ hz => ⟨hA.out hx.1 hy.1 hz, hB.out hx.2 hy.2 hz⟩⟩

private lemma decompOrdConnected_of_ordConnected {S : Set ℝ} (hS : S.OrdConnected) :
    DecompOrdConnected 1 S := by
  refine ⟨fun _ => S, fun _ => hS, fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
  ext x; simp

private lemma decompOrdConnected_const (P : Prop) :
    DecompOrdConnected 1 {t : ℝ | P} := by
  by_cases hP : P
  · have : {t : ℝ | P} = Set.univ := by ext t; simp [hP]
    rw [this]; exact decompOrdConnected_of_ordConnected Set.ordConnected_univ
  · have : {t : ℝ | P} = ∅ := by ext t; simp [hP]
    rw [this]; exact decompOrdConnected_of_ordConnected Set.ordConnected_empty

private lemma DecompOrdConnected.mono {m1 m2 : ℕ} (hle : m1 ≤ m2) {S : Set ℝ}
    (hS : DecompOrdConnected m1 S) : DecompOrdConnected m2 S := by
  rcases hS with ⟨I, hord, hdisj, hEq⟩
  let J : Fin m2 → Set ℝ := fun j => if h : j.1 < m1 then I ⟨j.1, h⟩ else ∅
  refine ⟨J, ?_, ?_, ?_⟩
  · intro j; dsimp only [J]
    by_cases h : j.1 < m1
    · rw [dif_pos h]; exact hord ⟨j.1, h⟩
    · rw [dif_neg h]; exact Set.ordConnected_empty
  · intro j1 j2 hj
    dsimp only [J]
    split_ifs with h1 h2 h2
    · exact hdisj (fun heq => hj (Fin.ext (congr_arg (fun x : Fin m1 => x.1) heq)))
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.disjoint_empty _
  · ext x
    rw [hEq, Set.mem_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      refine ⟨⟨i.1, lt_of_lt_of_le i.2 hle⟩, ?_⟩
      dsimp only [J]; rw [dif_pos i.2]; exact hx
    · rintro ⟨j, hx⟩
      dsimp only [J] at hx
      by_cases h : j.1 < m1
      · rw [dif_pos h] at hx; exact ⟨⟨j.1, h⟩, hx⟩
      · rw [dif_neg h] at hx; exact hx.elim

private lemma DecompOrdConnected.union_disjoint {m1 m2 : ℕ} {S1 S2 : Set ℝ}
    (h1 : DecompOrdConnected m1 S1) (h2 : DecompOrdConnected m2 S2)
    (hdisj12 : Disjoint S1 S2) :
    DecompOrdConnected (m1 + m2) (S1 ∪ S2) := by
  rcases h1 with ⟨I1, hord1, hd1, hEq1⟩
  rcases h2 with ⟨I2, hord2, hd2, hEq2⟩
  let I : Fin (m1 + m2) → Set ℝ := fun k =>
    if h : k.1 < m1 then I1 ⟨k.1, h⟩ else I2 ⟨k.1 - m1, by omega⟩
  refine ⟨I, ?_, ?_, ?_⟩
  · intro k; dsimp only [I]
    by_cases h : k.1 < m1
    · rw [dif_pos h]; exact hord1 _
    · rw [dif_neg h]; exact hord2 _
  · intro k1 k2 hk
    dsimp only [I]
    split_ifs with h1 h2 h2
    · exact hd1 (fun heq => hk (Fin.ext (congr_arg (fun x : Fin m1 => x.1) heq)))
    · have hs1 : I1 ⟨k1.1, h1⟩ ⊆ S1 := by rw [hEq1]; exact Set.subset_iUnion I1 _
      have hs2 : I2 ⟨k2.1 - m1, by omega⟩ ⊆ S2 := by rw [hEq2]; exact Set.subset_iUnion I2 _
      exact hdisj12.mono hs1 hs2
    · have hs1 : I2 ⟨k1.1 - m1, by omega⟩ ⊆ S2 := by rw [hEq2]; exact Set.subset_iUnion I2 _
      have hs2 : I1 ⟨k2.1, h2⟩ ⊆ S1 := by rw [hEq1]; exact Set.subset_iUnion I1 _
      exact hdisj12.symm.mono hs1 hs2
    · refine hd2 (fun heq => hk (Fin.ext ?_))
      have hv := congr_arg (fun x : Fin m2 => x.1) heq
      dsimp only at hv; omega
  · ext x
    simp only [Set.mem_union, hEq1, hEq2, Set.mem_iUnion, I]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · refine ⟨⟨i.1, by omega⟩, ?_⟩
        rw [dif_pos i.2]; exact hi
      · refine ⟨⟨m1 + j.1, by omega⟩, ?_⟩
        have hnot : ¬ (m1 + j.1 < m1) := by omega
        rw [dif_neg hnot]
        have hsub : m1 + j.1 - m1 = j.1 := by omega
        simpa [hsub] using hj
    · rintro ⟨k, hk⟩
      split_ifs at hk with h
      · exact Or.inl ⟨⟨k.1, h⟩, hk⟩
      · exact Or.inr ⟨⟨k.1 - m1, by omega⟩, hk⟩

private lemma DecompOrdConnected.inter {m1 m2 : ℕ} {S1 S2 : Set ℝ}
    (h1 : DecompOrdConnected m1 S1) (h2 : DecompOrdConnected m2 S2) :
    DecompOrdConnected (m1 * m2) (S1 ∩ S2) := by
  rcases h1 with ⟨I1, hord1, hd1, hEq1⟩
  rcases h2 with ⟨I2, hord2, hd2, hEq2⟩
  let e : Fin m1 × Fin m2 ≃ Fin (m1 * m2) := finProdFinEquiv
  refine ⟨fun k => I1 (e.symm k).1 ∩ I2 (e.symm k).2, ?_, ?_, ?_⟩
  · intro k; exact ordConnected_inter (hord1 _) (hord2 _)
  · intro k1 k2 hk
    have hne : e.symm k1 ≠ e.symm k2 := fun h => hk (e.symm.injective h)
    by_cases hfst : (e.symm k1).1 = (e.symm k2).1
    · have hsnd : (e.symm k1).2 ≠ (e.symm k2).2 :=
        fun hs => hne (Prod.ext hfst hs)
      exact (hd2 hsnd).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hd1 hfst).mono Set.inter_subset_left Set.inter_subset_left
  · ext x
    simp only [Set.mem_inter_iff, hEq1, hEq2, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      refine ⟨e (i, j), ?_⟩
      rw [e.symm_apply_apply]; exact ⟨hi, hj⟩
    · rintro ⟨k, hi, hj⟩
      exact ⟨⟨(e.symm k).1, hi⟩, ⟨(e.symm k).2, hj⟩⟩

private lemma ordConnected_inter_preimage_of_mono_or_anti {I T : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hT : T.OrdConnected)
    (hf : MonotoneOn f I ∨ AntitoneOn f I) :
    (I ∩ (f ⁻¹' T)).OrdConnected := by
  refine ⟨fun x hx z hz y hy => ?_⟩
  have hyI : y ∈ I := hI.out hx.1 hz.1 hy
  refine ⟨hyI, ?_⟩
  rcases hf with hmono | hanti
  · exact hT.out hx.2 hz.2 ⟨hmono hx.1 hyI hy.1, hmono hyI hz.1 hy.2⟩
  · exact hT.out hz.2 hx.2 ⟨hanti hyI hz.1 hy.2, hanti hx.1 hyI hy.1⟩

private lemma ordConnected_linear_preimage (a b : ℝ) {T : Set ℝ} (hT : T.OrdConnected) :
    ((fun t : ℝ => a * t + b) ⁻¹' T).OrdConnected := by
  have hmono_or_anti :
      MonotoneOn (fun t : ℝ => a * t + b) Set.univ ∨
      AntitoneOn (fun t : ℝ => a * t + b) Set.univ := by
    rcases le_or_gt 0 a with ha | ha
    · exact Or.inl fun u _ v _ huv => by nlinarith
    · exact Or.inr fun u _ v _ huv => by nlinarith
  simpa [Set.univ_inter] using
    ordConnected_inter_preimage_of_mono_or_anti Set.ordConnected_univ hT hmono_or_anti

private lemma decompOrdConnected_linear_preimage (c1 c0 : ℝ) {T : Set ℝ} (hT : T.OrdConnected) :
    DecompOrdConnected 1 {t : ℝ | c1 * t + c0 ∈ T} :=
  decompOrdConnected_of_ordConnected (ordConnected_linear_preimage c1 c0 hT)

private lemma decompOrdConnected_abs_linear_le (c1 c0 C : ℝ) :
    DecompOrdConnected 1 {t : ℝ | |c1 * t + c0| ≤ C} := by
  have hEq : {t : ℝ | |c1 * t + c0| ≤ C} = {t : ℝ | c1 * t + c0 ∈ Set.Icc (-C) C} := by
    ext t; simp [abs_le]
  rw [hEq]
  exact decompOrdConnected_linear_preimage c1 c0 Set.ordConnected_Icc

private lemma decompOrdConnected_le_abs_linear (c1 c0 : ℝ) {C : ℝ} (hC : 0 < C) :
    DecompOrdConnected 2 {t : ℝ | C ≤ |c1 * t + c0|} := by
  have hEq : {t : ℝ | C ≤ |c1 * t + c0|} =
      {t : ℝ | c1 * t + c0 ∈ Set.Iic (-C)} ∪ {t : ℝ | c1 * t + c0 ∈ Set.Ici C} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint {t : ℝ | c1 * t + c0 ∈ Set.Iic (-C)}
      {t : ℝ | c1 * t + c0 ∈ Set.Ici C} := by
    rw [Set.disjoint_left]
    intro t h1 h2
    simp only [Set.mem_setOf_eq, Set.mem_Iic, Set.mem_Ici] at h1 h2
    linarith
  rw [hEq]
  exact (decompOrdConnected_linear_preimage c1 c0 Set.ordConnected_Iic).union_disjoint
    (decompOrdConnected_linear_preimage c1 c0 Set.ordConnected_Ici) hdisj

/-- Real polynomial of degree at most 3. -/
def cubicFn (c3 c2 c1 c0 t : ℝ) : ℝ :=
  c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0

private lemma cubicFn_partition (c3 c2 c1 c0 : ℝ) :
    ∃ I : Fin 3 → Set ℝ,
      (∀ i, (I i).OrdConnected) ∧
      Pairwise (fun i j => Disjoint (I i) (I j)) ∧
      (⋃ i, I i) = Set.univ ∧
      ∀ i, MonotoneOn (cubicFn c3 c2 c1 c0) (I i) ∨
        AntitoneOn (cubicFn c3 c2 c1 c0) (I i) := by
  by_cases hc3 : c3 = 0
  · by_cases hc2 : c2 = 0
    · refine ⟨![Set.univ, ∅, ∅], ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact Set.ordConnected_univ
        · exact Set.ordConnected_empty
        · exact Set.ordConnected_empty
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨0, trivial⟩
      · intro i; fin_cases i
        · rcases le_or_gt 0 c1 with hc1 | hc1
          · exact Or.inl fun u _ v _ huv => by unfold cubicFn; rw [hc3, hc2]; nlinarith
          · exact Or.inr fun u _ v _ huv => by unfold cubicFn; rw [hc3, hc2]; nlinarith
        · exact Or.inl (fun _ h => h.elim)
        · exact Or.inl (fun _ h => h.elim)
    · let L : ℝ → ℝ := fun t => 2 * c2 * t + c1
      refine ⟨![L ⁻¹' Set.Iic 0, L ⁻¹' Set.Ioi 0, ∅], ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact ordConnected_linear_preimage (2 * c2) c1 Set.ordConnected_Iic
        · exact ordConnected_linear_preimage (2 * c2) c1 Set.ordConnected_Ioi
        · exact Set.ordConnected_empty
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij
        · rw [Set.disjoint_left]; intro t h1 h2
          have h1' : L t ≤ 0 := h1
          have h2' : 0 < L t := h2
          linarith
        · exact Set.disjoint_empty _
        · rw [Set.disjoint_left]; intro t h1 h2
          have h1' : 0 < L t := h1
          have h2' : L t ≤ 0 := h2
          linarith
        · exact Set.disjoint_empty _
        · exact Set.empty_disjoint _
        · exact Set.empty_disjoint _
      · ext t
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases le_or_gt (L t) 0 with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      · have hdiff : ∀ u v : ℝ,
            2 * (cubicFn 0 c2 c1 c0 v - cubicFn 0 c2 c1 c0 u) =
              (v - u) * (L u + L v) := fun u v => by
          unfold cubicFn; dsimp only [L]; ring
        rw [hc3]
        intro i; fin_cases i
        · refine Or.inr fun u hu v hv huv => ?_
          have hu' : L u ≤ 0 := hu
          have hv' : L v ≤ 0 := hv
          have := hdiff u v; nlinarith
        · refine Or.inl fun u hu v hv huv => ?_
          have hu' : 0 < L u := hu
          have hv' : 0 < L v := hv
          have := hdiff u v; nlinarith
        · exact Or.inl (fun _ h => h.elim)
  · set Δ : ℝ := c2 ^ 2 - 3 * c3 * c1
    let L : ℝ → ℝ := fun t => 3 * c3 * t + c2
    have hdiff3 : ∀ u v : ℝ,
        9 * c3 * (cubicFn c3 c2 c1 c0 v - cubicFn c3 c2 c1 c0 u) =
          (v - u) * ((L u) ^ 2 + L u * L v + (L v) ^ 2 - 3 * Δ) := fun u v => by
      unfold cubicFn; dsimp only [L, Δ]; ring
    rcases le_or_gt Δ 0 with hΔ | hΔ
    · refine ⟨![Set.univ, ∅, ∅], ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact Set.ordConnected_univ
        · exact Set.ordConnected_empty
        · exact Set.ordConnected_empty
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨0, trivial⟩
      · intro i; fin_cases i
        · have hQ_nn : ∀ u v : ℝ, 0 ≤ (L u) ^ 2 + L u * L v + (L v) ^ 2 - 3 * Δ := fun u v => by
            have : (L u) ^ 2 + L u * L v + (L v) ^ 2 =
                (L u + L v / 2) ^ 2 + (3 / 4 : ℝ) * (L v) ^ 2 := by ring
            nlinarith [sq_nonneg (L u + L v / 2), sq_nonneg (L v)]
          rcases lt_or_gt_of_ne hc3 with hc3_neg | hc3_pos
          · refine Or.inr fun u _ v _ huv => ?_
            have hd := hdiff3 u v
            have hq := hQ_nn u v
            have hprod : 0 ≤ (v - u) * ((L u) ^ 2 + L u * L v + (L v) ^ 2 - 3 * Δ) :=
              mul_nonneg (sub_nonneg.mpr huv) hq
            nlinarith
          · refine Or.inl fun u _ v _ huv => ?_
            have hd := hdiff3 u v
            have hq := hQ_nn u v
            have hprod : 0 ≤ (v - u) * ((L u) ^ 2 + L u * L v + (L v) ^ 2 - 3 * Δ) :=
              mul_nonneg (sub_nonneg.mpr huv) hq
            nlinarith
        · exact Or.inl (fun _ h => h.elim)
        · exact Or.inl (fun _ h => h.elim)
    · set r : ℝ := Real.sqrt Δ
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hΔ
      have hr_sq : r ^ 2 = Δ := Real.sq_sqrt hΔ.le
      refine ⟨![L ⁻¹' Set.Iic (-r), L ⁻¹' Set.Ioc (-r) r, L ⁻¹' Set.Ioi r], ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        · exact ordConnected_linear_preimage (3 * c3) c2 Set.ordConnected_Iic
        · exact ordConnected_linear_preimage (3 * c3) c2 Set.ordConnected_Ioc
        · exact ordConnected_linear_preimage (3 * c3) c2 Set.ordConnected_Ioi
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij
        · rw [Set.disjoint_left]; intro t h1 h2
          have h1' : L t ≤ -r := h1
          have h2' : -r < L t ∧ L t ≤ r := h2
          linarith
        · rw [Set.disjoint_left]; intro t h1 h2
          have h1' : L t ≤ -r := h1
          have h2' : r < L t := h2
          linarith
        · rw [Set.disjoint_left]; intro t h1 h2
          have h1' : -r < L t ∧ L t ≤ r := h1
          have h2' : L t ≤ -r := h2
          linarith
        · rw [Set.disjoint_left]; intro t h1 h2
          have h1' : -r < L t ∧ L t ≤ r := h1
          have h2' : r < L t := h2
          linarith
        · rw [Set.disjoint_left]; intro t h1 h2
          have h1' : r < L t := h1
          have h2' : L t ≤ -r := h2
          linarith
        · rw [Set.disjoint_left]; intro t h1 h2
          have h1' : r < L t := h1
          have h2' : -r < L t ∧ L t ≤ r := h2
          linarith
      · ext t
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases le_or_gt (L t) (-r) with h1 | h1
        · exact ⟨0, h1⟩
        · rcases le_or_gt (L t) r with h2 | h2
          · exact ⟨1, ⟨h1, h2⟩⟩
          · exact ⟨2, h2⟩
      · intro i; fin_cases i
        · have hQ_ge : ∀ u v : ℝ, L u ≤ -r → L v ≤ -r →
              0 ≤ (L u) ^ 2 + L u * L v + (L v) ^ 2 - 3 * Δ := fun u v hu hv => by
            rw [← hr_sq]; nlinarith
          rcases lt_or_gt_of_ne hc3 with hc3_neg | hc3_pos
          · refine Or.inr fun u hu v hv huv => ?_
            dsimp only [Matrix.cons_val_zero] at hu hv
            have hprod := mul_nonneg (sub_nonneg.mpr huv) (hQ_ge u v hu hv)
            have hd := hdiff3 u v; nlinarith
          · refine Or.inl fun u hu v hv huv => ?_
            dsimp only [Matrix.cons_val_zero] at hu hv
            have hprod := mul_nonneg (sub_nonneg.mpr huv) (hQ_ge u v hu hv)
            have hd := hdiff3 u v; nlinarith
        · have hQ_le : ∀ u v : ℝ, -r < L u → L u ≤ r → -r < L v → L v ≤ r →
              (L u) ^ 2 + L u * L v + (L v) ^ 2 - 3 * Δ ≤ 0 := fun u v hu1 hu2 hv1 hv2 => by
            rw [← hr_sq]
            have h1 : (L u) ^ 2 ≤ r ^ 2 := by nlinarith
            have h2 : (L v) ^ 2 ≤ r ^ 2 := by nlinarith
            have h3 : L u * L v ≤ r ^ 2 := by nlinarith
            linarith
          rcases lt_or_gt_of_ne hc3 with hc3_neg | hc3_pos
          · refine Or.inl fun u hu v hv huv => ?_
            dsimp only [Matrix.cons_val_one, Matrix.head_cons] at hu hv
            have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv)
              (hQ_le u v hu.1 hu.2 hv.1 hv.2)
            have hd := hdiff3 u v; nlinarith
          · refine Or.inr fun u hu v hv huv => ?_
            dsimp only [Matrix.cons_val_one, Matrix.head_cons] at hu hv
            have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv)
              (hQ_le u v hu.1 hu.2 hv.1 hv.2)
            have hd := hdiff3 u v; nlinarith
        · have hQ_ge : ∀ u v : ℝ, r < L u → r < L v →
              0 ≤ (L u) ^ 2 + L u * L v + (L v) ^ 2 - 3 * Δ := fun u v hu hv => by
            rw [← hr_sq]; nlinarith
          rcases lt_or_gt_of_ne hc3 with hc3_neg | hc3_pos
          · refine Or.inr fun u hu v hv huv => ?_
            have hu' : r < L u := hu
            have hv' : r < L v := hv
            have hprod := mul_nonneg (sub_nonneg.mpr huv) (hQ_ge u v hu' hv')
            have hd := hdiff3 u v; nlinarith
          · refine Or.inl fun u hu v hv huv => ?_
            have hu' : r < L u := hu
            have hv' : r < L v := hv
            have hprod := mul_nonneg (sub_nonneg.mpr huv) (hQ_ge u v hu' hv')
            have hd := hdiff3 u v; nlinarith

private lemma decompOrdConnected_cubic_preimage (c3 c2 c1 c0 : ℝ) {T : Set ℝ}
    (hT : T.OrdConnected) :
    DecompOrdConnected 3 {t : ℝ | cubicFn c3 c2 c1 c0 t ∈ T} := by
  obtain ⟨I, hord, hdisj, hunion, hmono⟩ := cubicFn_partition c3 c2 c1 c0
  refine ⟨fun i => I i ∩ (cubicFn c3 c2 c1 c0 ⁻¹' T), ?_, ?_, ?_⟩
  · intro i
    exact ordConnected_inter_preimage_of_mono_or_anti (hord i) hT (hmono i)
  · intro i j hij
    exact (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
  · ext t
    have ht_univ : t ∈ ⋃ i, I i := by rw [hunion]; trivial
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage] at ht_univ ⊢
    constructor
    · intro hT_mem
      obtain ⟨i, hi⟩ := ht_univ
      exact ⟨i, hi, hT_mem⟩
    · rintro ⟨_, _, hT_mem⟩
      exact hT_mem

private lemma decompOrdConnected_abs_cubic_le (c3 c2 c1 c0 C : ℝ) :
    DecompOrdConnected 3 {t : ℝ | |cubicFn c3 c2 c1 c0 t| ≤ C} := by
  have hEq : {t : ℝ | |cubicFn c3 c2 c1 c0 t| ≤ C} =
      {t : ℝ | cubicFn c3 c2 c1 c0 t ∈ Set.Icc (-C) C} := by
    ext t; simp [abs_le]
  rw [hEq]
  exact decompOrdConnected_cubic_preimage c3 c2 c1 c0 Set.ordConnected_Icc

private lemma decompOrdConnected_lt_abs_cubic (c3 c2 c1 c0 : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    DecompOrdConnected 6 {t : ℝ | C < |cubicFn c3 c2 c1 c0 t|} := by
  have hEq : {t : ℝ | C < |cubicFn c3 c2 c1 c0 t|} =
      {t : ℝ | cubicFn c3 c2 c1 c0 t ∈ Set.Iio (-C)} ∪
        {t : ℝ | cubicFn c3 c2 c1 c0 t ∈ Set.Ioi C} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint {t : ℝ | cubicFn c3 c2 c1 c0 t ∈ Set.Iio (-C)}
      {t : ℝ | cubicFn c3 c2 c1 c0 t ∈ Set.Ioi C} := by
    rw [Set.disjoint_left]
    intro t h1 h2
    simp only [Set.mem_setOf_eq, Set.mem_Iio, Set.mem_Ioi] at h1 h2
    linarith
  rw [hEq]
  exact (decompOrdConnected_cubic_preimage c3 c2 c1 c0 Set.ordConnected_Iio).union_disjoint
    (decompOrdConnected_cubic_preimage c3 c2 c1 c0 Set.ordConnected_Ioi) hdisj
private lemma mem_cone3DGood_iff_flat {k : Fin 3} {d : ℤ} {posSign : Bool} {W T2 : ℝ}
    (hW : 1 ≤ W) (z0 z1 z2 : ℝ) :
    (z0, (z1, z2)) ∈ Cone3DGood k d posSign W T2 ↔
      z0 ∈ Set.Icc W⁻¹ W ∧
      (if posSign then z2 < z1 else z1 < z2) ∧
      W⁻¹ ≤ |z1 - z2| ∧
      T2⁻¹ < |(z1 - z2) * (z2 ^ 2 - (d : ℝ) * z0 ^ 2)| ∧
      T2⁻¹ < |(z1 - z2) * (z1 ^ 2 - (d : ℝ) * z0 ^ 2)| ∧
      |z0 ^ 2 * (z1 - z2)| ≤ 1 ∧
      |z0 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1 ∧
      |z0 * z1 * (z1 - z2)| ≤ 1 ∧
      |z0 * z2 * (z1 - z2)| ≤ 1 ∧
      match k with
      | ⟨0, _⟩ =>
          |z2 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1 ∧
          |z1 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1
      | ⟨1, _⟩ =>
          |(z1 - z2) * (z1 * z2)| ≤ 1 ∧
          |z1 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1
      | ⟨2, _⟩ =>
          |(z1 - z2) * (z1 * z2)| ≤ 1 ∧
          |z2 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1 := by
  have hW_inv_pos : 0 < W⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hW)
  unfold Cone3DGood Cone3D Cone3DBad
  simp only [Set.mem_diff, Set.mem_setOf_eq, not_and, not_or, not_lt, not_le, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hz0, hsign, hch⟩, hnbad⟩
    have hnb := hnbad ⟨hz0, hsign, hch⟩
    rcases hnb with ⟨hz0_lo, hz0_hi, hdiff_lo, hsliv2, hsliv1⟩
    have hz0_abs : |z0| = z0 := abs_of_pos hz0
    have hz02_abs : |z0 ^ 2| = z0 ^ 2 := abs_of_pos (sq_pos_of_pos hz0)
    rw [← abs_mul] at hsliv2 hsliv1
    refine ⟨⟨hz0_lo, hz0_hi⟩, hsign, hdiff_lo, hsliv2, hsliv1, ?_⟩
    fin_cases k <;> {
      unfold coneHeight3D at hch
      dsimp only at hch
      simp only [max_le_iff] at hch
      rcases hch with ⟨⟨hphi, hpsi0, hpsi1, hpsi2⟩, hk1, hk2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rwa [abs_mul, hz02_abs]
      · rwa [abs_mul, hz0_abs]
      · rw [show z0 * z1 * (z1 - z2) = z0 * (z1 - z2) * z1 by ring, abs_mul, abs_mul, hz0_abs]
        exact hpsi1
      · rw [show z0 * z2 * (z1 - z2) = z0 * (z1 - z2) * z2 by ring, abs_mul, abs_mul, hz0_abs]
        exact hpsi2
      · rwa [abs_mul]
      · rwa [abs_mul]
    }
  · rintro ⟨⟨hz0_lo, hz0_hi⟩, hsign, hdiff_lo, hsliv2, hsliv1,
      hphi, hpsi0, hpsi1, hpsi2, htail⟩
    have hz0 : 0 < z0 := lt_of_lt_of_le hW_inv_pos hz0_lo
    have hz0_abs : |z0| = z0 := abs_of_pos hz0
    have hz02_abs : |z0 ^ 2| = z0 ^ 2 := abs_of_pos (sq_pos_of_pos hz0)
    rw [abs_mul] at hsliv2 hsliv1
    rw [abs_mul, hz02_abs] at hphi
    rw [abs_mul, hz0_abs] at hpsi0
    rw [show z0 * z1 * (z1 - z2) = z0 * (z1 - z2) * z1 by ring, abs_mul, abs_mul, hz0_abs] at hpsi1
    rw [show z0 * z2 * (z1 - z2) = z0 * (z1 - z2) * z2 by ring, abs_mul, abs_mul, hz0_abs] at hpsi2
    have hch : coneHeight3D k d (z0, (z1, z2)) ≤ 1 := by
      fin_cases k <;> {
        dsimp only at htail
        rcases htail with ⟨hk1, hk2⟩
        rw [abs_mul] at hk1 hk2
        unfold coneHeight3D; dsimp only
        simp only [max_le_iff]
        exact ⟨⟨hphi, hpsi0, hpsi1, hpsi2⟩, hk1, hk2⟩
      }
    exact ⟨⟨hz0, hsign, hch⟩, fun _ => ⟨hz0_lo, hz0_hi, hdiff_lo, hsliv2, hsliv1⟩⟩

/-- Every 1D `z₂`-slice of `Cone3DGood` splits into at most `3000` disjoint `OrdConnected` intervals
and lies inside `[-W², W²]`. -/
lemma decompOrdConnected_cone3DGood_z2 (k : Fin 3) (d : ℤ) (posSign : Bool)
    {W T2 : ℝ} (hW : 1 ≤ W) (hT2 : 1 ≤ T2) (z0 z1 : ℝ) :
    let S := {z2 : ℝ | (z0, (z1, z2)) ∈ Cone3DGood k d posSign W T2}
    S ⊆ Set.Icc (-(W ^ 2)) (W ^ 2) ∧ DecompOrdConnected 3000 S := by
  have hW_inv_pos : 0 < W⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hW)
  have hT2_inv_nn : 0 ≤ T2⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hT2)
  refine ⟨fun z2 hz2 => ?_, ?_⟩
  · have hb := cone3D_good_bounds hW hz2.1
      (fun h => hz2.2 ⟨hz2.1, Or.inl h⟩)
      (fun h => hz2.2 ⟨hz2.1, Or.inr (Or.inl h)⟩)
      (fun h => hz2.2 ⟨hz2.1, Or.inr (Or.inr (Or.inl h))⟩)
    exact abs_le.mp hb.2.2.2.2
  · have h1 : DecompOrdConnected 1 {z2 : ℝ | z0 ∈ Set.Icc W⁻¹ W} :=
      decompOrdConnected_const _
    have h2 : DecompOrdConnected 1 {z2 : ℝ | if posSign then z2 < z1 else z1 < z2} := by
      cases posSign
      · simpa using decompOrdConnected_linear_preimage 1 0 (T := Set.Ioi z1) Set.ordConnected_Ioi
      · simpa using decompOrdConnected_linear_preimage 1 0 (T := Set.Iio z1) Set.ordConnected_Iio
    have h3 : DecompOrdConnected 2 {z2 : ℝ | W⁻¹ ≤ |z1 - z2|} := by
      simpa [show ∀ z2 : ℝ, z1 - z2 = (-1 : ℝ) * z2 + z1 from fun _ => by ring] using
        decompOrdConnected_le_abs_linear (-1) z1 hW_inv_pos
    have h4 : DecompOrdConnected 6
        {z2 : ℝ | T2⁻¹ < |(z1 - z2) * (z2 ^ 2 - (d : ℝ) * z0 ^ 2)|} := by
      have hrw : ∀ z2 : ℝ, (z1 - z2) * (z2 ^ 2 - (d : ℝ) * z0 ^ 2) =
          cubicFn (-1) z1 ((d : ℝ) * z0 ^ 2) (-(d : ℝ) * z0 ^ 2 * z1) z2 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using
        decompOrdConnected_lt_abs_cubic (-1) z1 ((d : ℝ) * z0 ^ 2)
          (-(d : ℝ) * z0 ^ 2 * z1) hT2_inv_nn
    have h5 : DecompOrdConnected 6
        {z2 : ℝ | T2⁻¹ < |(z1 - z2) * (z1 ^ 2 - (d : ℝ) * z0 ^ 2)|} := by
      have hrw : ∀ z2 : ℝ, (z1 - z2) * (z1 ^ 2 - (d : ℝ) * z0 ^ 2) =
          cubicFn 0 0 (-(z1 ^ 2 - (d : ℝ) * z0 ^ 2))
            (z1 * (z1 ^ 2 - (d : ℝ) * z0 ^ 2)) z2 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using
        decompOrdConnected_lt_abs_cubic 0 0 (-(z1 ^ 2 - (d : ℝ) * z0 ^ 2))
          (z1 * (z1 ^ 2 - (d : ℝ) * z0 ^ 2)) hT2_inv_nn
    have h6 : DecompOrdConnected 1 {z2 : ℝ | |z0 ^ 2 * (z1 - z2)| ≤ 1} := by
      simpa [show ∀ z2 : ℝ, z0 ^ 2 * (z1 - z2) = (-z0 ^ 2) * z2 + z0 ^ 2 * z1 from fun _ => by ring]
        using decompOrdConnected_abs_linear_le (-z0 ^ 2) (z0 ^ 2 * z1) 1
    have h7 : DecompOrdConnected 1 {z2 : ℝ | |z0 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1} := by
      have hrw : ∀ z2 : ℝ, z0 * (z1 * z2 - (d : ℝ) * z0 ^ 2) =
          (z0 * z1) * z2 + (-(d : ℝ) * z0 ^ 3) := fun _ => by ring
      simpa only [hrw] using decompOrdConnected_abs_linear_le (z0 * z1) (-(d : ℝ) * z0 ^ 3) 1
    have h8 : DecompOrdConnected 1 {z2 : ℝ | |z0 * z1 * (z1 - z2)| ≤ 1} := by
      have hrw : ∀ z2 : ℝ, z0 * z1 * (z1 - z2) = (-z0 * z1) * z2 + z0 * z1 ^ 2 := fun _ => by ring
      simpa only [hrw] using decompOrdConnected_abs_linear_le (-z0 * z1) (z0 * z1 ^ 2) 1
    have h9 : DecompOrdConnected 3 {z2 : ℝ | |z0 * z2 * (z1 - z2)| ≤ 1} := by
      have hrw : ∀ z2 : ℝ, z0 * z2 * (z1 - z2) = cubicFn 0 (-z0) (z0 * z1) 0 z2 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using decompOrdConnected_abs_cubic_le 0 (-z0) (z0 * z1) 0 1
    have hth0 : DecompOrdConnected 3 {z2 : ℝ | |(z1 - z2) * (z1 * z2)| ≤ 1} := by
      have hrw : ∀ z2 : ℝ, (z1 - z2) * (z1 * z2) = cubicFn 0 (-z1) (z1 ^ 2) 0 z2 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using decompOrdConnected_abs_cubic_le 0 (-z1) (z1 ^ 2) 0 1
    have hth1 : DecompOrdConnected 3 {z2 : ℝ | |z2 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1} := by
      have hrw : ∀ z2 : ℝ, z2 * (z1 * z2 - (d : ℝ) * z0 ^ 2) =
          cubicFn 0 z1 (-(d : ℝ) * z0 ^ 2) 0 z2 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using decompOrdConnected_abs_cubic_le 0 z1 (-(d : ℝ) * z0 ^ 2) 0 1
    have hth2 : DecompOrdConnected 3 {z2 : ℝ | |z1 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1} := by
      have hrw : ∀ z2 : ℝ, z1 * (z1 * z2 - (d : ℝ) * z0 ^ 2) =
          cubicFn 0 0 (z1 ^ 2) (-(d : ℝ) * z0 ^ 2 * z1) z2 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using
        decompOrdConnected_abs_cubic_le 0 0 (z1 ^ 2) (-(d : ℝ) * z0 ^ 2 * z1) 1
    have hbase := ((((((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7).inter h8).inter h9)
    fin_cases k
    · have hk := (hbase.inter (hth1.inter hth2)).mono (by norm_num : _ ≤ 3000)
      convert hk using 1
      ext z2; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, mem_cone3DGood_iff_flat hW]; tauto
    · have hk := (hbase.inter (hth0.inter hth2)).mono (by norm_num : _ ≤ 3000)
      convert hk using 1
      ext z2; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, mem_cone3DGood_iff_flat hW]; tauto
    · have hk := (hbase.inter (hth0.inter hth1)).mono (by norm_num : _ ≤ 3000)
      convert hk using 1
      ext z2; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, mem_cone3DGood_iff_flat hW]; tauto

/-- Every 1D `z₁`-slice of `Cone3DGood` splits into at most `3000` disjoint `OrdConnected` intervals
and lies inside `[-W², W²]`. -/
lemma decompOrdConnected_cone3DGood_z1 (k : Fin 3) (d : ℤ) (posSign : Bool)
    {W T2 : ℝ} (hW : 1 ≤ W) (hT2 : 1 ≤ T2) (z0 z2 : ℝ) :
    let S := {z1 : ℝ | (z0, (z1, z2)) ∈ Cone3DGood k d posSign W T2}
    S ⊆ Set.Icc (-(W ^ 2)) (W ^ 2) ∧ DecompOrdConnected 3000 S := by
  have hW_inv_pos : 0 < W⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hW)
  have hT2_inv_nn : 0 ≤ T2⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hT2)
  refine ⟨fun z1 hz1 => ?_, ?_⟩
  · have hb := cone3D_good_bounds hW hz1.1
      (fun h => hz1.2 ⟨hz1.1, Or.inl h⟩)
      (fun h => hz1.2 ⟨hz1.1, Or.inr (Or.inl h)⟩)
      (fun h => hz1.2 ⟨hz1.1, Or.inr (Or.inr (Or.inl h))⟩)
    exact abs_le.mp hb.2.2.2.1
  · have h1 : DecompOrdConnected 1 {z1 : ℝ | z0 ∈ Set.Icc W⁻¹ W} :=
      decompOrdConnected_const _
    have h2 : DecompOrdConnected 1 {z1 : ℝ | if posSign then z2 < z1 else z1 < z2} := by
      cases posSign
      · simpa using decompOrdConnected_linear_preimage 1 0 (T := Set.Iio z2) Set.ordConnected_Iio
      · simpa using decompOrdConnected_linear_preimage 1 0 (T := Set.Ioi z2) Set.ordConnected_Ioi
    have h3 : DecompOrdConnected 2 {z1 : ℝ | W⁻¹ ≤ |z1 - z2|} := by
      simpa [show ∀ z1 : ℝ, z1 - z2 = (1 : ℝ) * z1 + (-z2) from fun _ => by ring] using
        decompOrdConnected_le_abs_linear 1 (-z2) hW_inv_pos
    have h4 : DecompOrdConnected 6
        {z1 : ℝ | T2⁻¹ < |(z1 - z2) * (z2 ^ 2 - (d : ℝ) * z0 ^ 2)|} := by
      have hrw : ∀ z1 : ℝ, (z1 - z2) * (z2 ^ 2 - (d : ℝ) * z0 ^ 2) =
          cubicFn 0 0 (z2 ^ 2 - (d : ℝ) * z0 ^ 2)
            (-z2 * (z2 ^ 2 - (d : ℝ) * z0 ^ 2)) z1 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using
        decompOrdConnected_lt_abs_cubic 0 0 (z2 ^ 2 - (d : ℝ) * z0 ^ 2)
          (-z2 * (z2 ^ 2 - (d : ℝ) * z0 ^ 2)) hT2_inv_nn
    have h5 : DecompOrdConnected 6
        {z1 : ℝ | T2⁻¹ < |(z1 - z2) * (z1 ^ 2 - (d : ℝ) * z0 ^ 2)|} := by
      have hrw : ∀ z1 : ℝ, (z1 - z2) * (z1 ^ 2 - (d : ℝ) * z0 ^ 2) =
          cubicFn 1 (-z2) (-(d : ℝ) * z0 ^ 2) ((d : ℝ) * z0 ^ 2 * z2) z1 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using
        decompOrdConnected_lt_abs_cubic 1 (-z2) (-(d : ℝ) * z0 ^ 2)
          ((d : ℝ) * z0 ^ 2 * z2) hT2_inv_nn
    have h6 : DecompOrdConnected 1 {z1 : ℝ | |z0 ^ 2 * (z1 - z2)| ≤ 1} := by
      have hrw : ∀ z1 : ℝ, z0 ^ 2 * (z1 - z2) = (z0 ^ 2) * z1 + (-z0 ^ 2 * z2) := fun _ => by ring
      simpa only [hrw] using decompOrdConnected_abs_linear_le (z0 ^ 2) (-z0 ^ 2 * z2) 1
    have h7 : DecompOrdConnected 1 {z1 : ℝ | |z0 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1} := by
      have hrw : ∀ z1 : ℝ, z0 * (z1 * z2 - (d : ℝ) * z0 ^ 2) =
          (z0 * z2) * z1 + (-(d : ℝ) * z0 ^ 3) := fun _ => by ring
      simpa only [hrw] using decompOrdConnected_abs_linear_le (z0 * z2) (-(d : ℝ) * z0 ^ 3) 1
    have h8 : DecompOrdConnected 3 {z1 : ℝ | |z0 * z1 * (z1 - z2)| ≤ 1} := by
      have hrw : ∀ z1 : ℝ, z0 * z1 * (z1 - z2) = cubicFn 0 z0 (-z0 * z2) 0 z1 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using decompOrdConnected_abs_cubic_le 0 z0 (-z0 * z2) 0 1
    have h9 : DecompOrdConnected 1 {z1 : ℝ | |z0 * z2 * (z1 - z2)| ≤ 1} := by
      have hrw : ∀ z1 : ℝ, z0 * z2 * (z1 - z2) = (z0 * z2) * z1 + (-z0 * z2 ^ 2) := fun _ => by ring
      simpa only [hrw] using decompOrdConnected_abs_linear_le (z0 * z2) (-z0 * z2 ^ 2) 1
    have hth0 : DecompOrdConnected 3 {z1 : ℝ | |(z1 - z2) * (z1 * z2)| ≤ 1} := by
      have hrw : ∀ z1 : ℝ, (z1 - z2) * (z1 * z2) = cubicFn 0 z2 (-(z2 ^ 2)) 0 z1 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using decompOrdConnected_abs_cubic_le 0 z2 (-(z2 ^ 2)) 0 1
    have hth1 : DecompOrdConnected 3 {z1 : ℝ | |z2 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1} := by
      have hrw : ∀ z1 : ℝ, z2 * (z1 * z2 - (d : ℝ) * z0 ^ 2) =
          cubicFn 0 0 (z2 ^ 2) (-(d : ℝ) * z0 ^ 2 * z2) z1 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using
        decompOrdConnected_abs_cubic_le 0 0 (z2 ^ 2) (-(d : ℝ) * z0 ^ 2 * z2) 1
    have hth2 : DecompOrdConnected 3 {z1 : ℝ | |z1 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1} := by
      have hrw : ∀ z1 : ℝ, z1 * (z1 * z2 - (d : ℝ) * z0 ^ 2) =
          cubicFn 0 z2 (-(d : ℝ) * z0 ^ 2) 0 z1 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using decompOrdConnected_abs_cubic_le 0 z2 (-(d : ℝ) * z0 ^ 2) 0 1
    have hbase := ((((((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7).inter h8).inter h9)
    fin_cases k
    · have hk := (hbase.inter (hth1.inter hth2)).mono (by norm_num : _ ≤ 3000)
      convert hk using 1
      ext z1; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, mem_cone3DGood_iff_flat hW]; tauto
    · have hk := (hbase.inter (hth0.inter hth2)).mono (by norm_num : _ ≤ 3000)
      convert hk using 1
      ext z1; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, mem_cone3DGood_iff_flat hW]; tauto
    · have hk := (hbase.inter (hth0.inter hth1)).mono (by norm_num : _ ≤ 3000)
      convert hk using 1
      ext z1; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, mem_cone3DGood_iff_flat hW]; tauto

/-- Every 1D `z₀`-slice of `Cone3DGood` splits into at most `3000` disjoint `OrdConnected` intervals
and lies inside `[-W, W]`. -/
lemma decompOrdConnected_cone3DGood_z0 (k : Fin 3) (d : ℤ) (posSign : Bool)
    {W T2 : ℝ} (hW : 1 ≤ W) (hT2 : 1 ≤ T2) (z1 z2 : ℝ) :
    let S := {z0 : ℝ | (z0, (z1, z2)) ∈ Cone3DGood k d posSign W T2}
    S ⊆ Set.Icc (-W) W ∧ DecompOrdConnected 3000 S := by
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hT2_inv_nn : 0 ≤ T2⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hT2)
  refine ⟨fun z0 hz0 => ?_, ?_⟩
  · have hb := cone3D_good_bounds hW hz0.1
      (fun h => hz0.2 ⟨hz0.1, Or.inl h⟩)
      (fun h => hz0.2 ⟨hz0.1, Or.inr (Or.inl h)⟩)
      (fun h => hz0.2 ⟨hz0.1, Or.inr (Or.inr (Or.inl h))⟩)
    exact ⟨by linarith [inv_pos.mpr hW_pos, hb.1], hb.2.1⟩
  · have h1 : DecompOrdConnected 1 {z0 : ℝ | z0 ∈ Set.Icc W⁻¹ W} :=
      decompOrdConnected_of_ordConnected Set.ordConnected_Icc
    have h2 : DecompOrdConnected 1 {z0 : ℝ | if posSign then z2 < z1 else z1 < z2} :=
      decompOrdConnected_const _
    have h3 : DecompOrdConnected 1 {z0 : ℝ | W⁻¹ ≤ |z1 - z2|} :=
      decompOrdConnected_const _
    have h4 : DecompOrdConnected 6
        {z0 : ℝ | T2⁻¹ < |(z1 - z2) * (z2 ^ 2 - (d : ℝ) * z0 ^ 2)|} := by
      have hrw : ∀ z0 : ℝ, (z1 - z2) * (z2 ^ 2 - (d : ℝ) * z0 ^ 2) =
          cubicFn 0 (-(d : ℝ) * (z1 - z2)) 0 ((z1 - z2) * z2 ^ 2) z0 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using
        decompOrdConnected_lt_abs_cubic 0 (-(d : ℝ) * (z1 - z2)) 0
          ((z1 - z2) * z2 ^ 2) hT2_inv_nn
    have h5 : DecompOrdConnected 6
        {z0 : ℝ | T2⁻¹ < |(z1 - z2) * (z1 ^ 2 - (d : ℝ) * z0 ^ 2)|} := by
      have hrw : ∀ z0 : ℝ, (z1 - z2) * (z1 ^ 2 - (d : ℝ) * z0 ^ 2) =
          cubicFn 0 (-(d : ℝ) * (z1 - z2)) 0 ((z1 - z2) * z1 ^ 2) z0 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using
        decompOrdConnected_lt_abs_cubic 0 (-(d : ℝ) * (z1 - z2)) 0
          ((z1 - z2) * z1 ^ 2) hT2_inv_nn
    have h6 : DecompOrdConnected 3 {z0 : ℝ | |z0 ^ 2 * (z1 - z2)| ≤ 1} := by
      have hrw : ∀ z0 : ℝ, z0 ^ 2 * (z1 - z2) = cubicFn 0 (z1 - z2) 0 0 z0 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using decompOrdConnected_abs_cubic_le 0 (z1 - z2) 0 0 1
    have h7 : DecompOrdConnected 3 {z0 : ℝ | |z0 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1} := by
      have hrw : ∀ z0 : ℝ, z0 * (z1 * z2 - (d : ℝ) * z0 ^ 2) =
          cubicFn (-(d : ℝ)) 0 (z1 * z2) 0 z0 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using decompOrdConnected_abs_cubic_le (-(d : ℝ)) 0 (z1 * z2) 0 1
    have h8 : DecompOrdConnected 1 {z0 : ℝ | |z0 * z1 * (z1 - z2)| ≤ 1} := by
      simpa [show ∀ z0 : ℝ, z0 * z1 * (z1 - z2) = (z1 * (z1 - z2)) * z0 + 0 from fun _ => by ring]
        using decompOrdConnected_abs_linear_le (z1 * (z1 - z2)) 0 1
    have h9 : DecompOrdConnected 1 {z0 : ℝ | |z0 * z2 * (z1 - z2)| ≤ 1} := by
      simpa [show ∀ z0 : ℝ, z0 * z2 * (z1 - z2) = (z2 * (z1 - z2)) * z0 + 0 from fun _ => by ring]
        using decompOrdConnected_abs_linear_le (z2 * (z1 - z2)) 0 1
    have hth0 : DecompOrdConnected 3 {z0 : ℝ | |(z1 - z2) * (z1 * z2)| ≤ 1} :=
      (decompOrdConnected_const _).mono (by norm_num)
    have hth1 : DecompOrdConnected 3 {z0 : ℝ | |z2 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1} := by
      have hrw : ∀ z0 : ℝ, z2 * (z1 * z2 - (d : ℝ) * z0 ^ 2) =
          cubicFn 0 (-(d : ℝ) * z2) 0 (z1 * z2 ^ 2) z0 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using decompOrdConnected_abs_cubic_le 0 (-(d : ℝ) * z2) 0 (z1 * z2 ^ 2) 1
    have hth2 : DecompOrdConnected 3 {z0 : ℝ | |z1 * (z1 * z2 - (d : ℝ) * z0 ^ 2)| ≤ 1} := by
      have hrw : ∀ z0 : ℝ, z1 * (z1 * z2 - (d : ℝ) * z0 ^ 2) =
          cubicFn 0 (-(d : ℝ) * z1) 0 (z1 ^ 2 * z2) z0 := fun _ => by
        unfold cubicFn; ring
      simpa only [hrw] using decompOrdConnected_abs_cubic_le 0 (-(d : ℝ) * z1) 0 (z1 ^ 2 * z2) 1
    have hbase := ((((((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7).inter h8).inter h9)
    fin_cases k
    · have hk := (hbase.inter (hth1.inter hth2)).mono (by norm_num : _ ≤ 3000)
      convert hk using 1
      ext z0; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, mem_cone3DGood_iff_flat hW]; tauto
    · have hk := (hbase.inter (hth0.inter hth2)).mono (by norm_num : _ ≤ 3000)
      convert hk using 1
      ext z0; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, mem_cone3DGood_iff_flat hW]; tauto
    · have hk := (hbase.inter (hth0.inter hth1)).mono (by norm_num : _ ≤ 3000)
      convert hk using 1
      ext z0; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, mem_cone3DGood_iff_flat hW]; tauto
/-! ### Milestone 3B: 1D `OrdConnected` Lattice-vs-Lebesgue Approximation and 3-Axis Fubini -/

private lemma ordConnected_measurable_and_lattice_approx {J : Set ℝ} {R : ℝ}
    (_hR : 0 ≤ R) (hJ_ord : J.OrdConnected) (hJ_sub : J ⊆ Set.Icc (-R) R) :
    MeasurableSet J ∧
      ∀ {δ : ℝ} (_hδ : 0 < δ) (θ : ℝ) (B_int : Finset ℤ),
        (∀ n : ℤ, θ + (n : ℝ) * δ ∈ J → n ∈ B_int) →
          |δ * (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ J)) : ℝ) - volume.real J| ≤ δ := by
  by_cases hJ_ne : J.Nonempty
  · have hJ_bddB : BddBelow J := ⟨-R, fun x hx => (hJ_sub hx).1⟩
    have hJ_bddA : BddAbove J := ⟨R, fun x hx => (hJ_sub hx).2⟩
    set a : ℝ := sInf J
    set b : ℝ := sSup J
    have hab : a ≤ b :=
      le_trans (csInf_le hJ_bddB hJ_ne.some_mem) (le_csSup hJ_bddA hJ_ne.some_mem)
    have hJ_le_Icc : J ⊆ Set.Icc a b := fun x hx => ⟨csInf_le hJ_bddB hx, le_csSup hJ_bddA hx⟩
    have hIoo_sub : Set.Ioo a b ⊆ J := by
      intro y hy
      obtain ⟨x, hxJ, hxy⟩ := (csInf_lt_iff hJ_bddB hJ_ne).mp hy.1
      obtain ⟨z, hzJ, hyz⟩ := (lt_csSup_iff hJ_bddA hJ_ne).mp hy.2
      exact hJ_ord.out hxJ hzJ ⟨hxy.le, hyz.le⟩
    have hJ_decomp : J = Set.Ioo a b ∪ (J ∩ ({a} ∪ {b})) := by
      ext y
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hy
        have ⟨hay, hyb⟩ := hJ_le_Icc hy
        rcases eq_or_lt_of_le hay with rfl | hlt1
        · exact Or.inr ⟨hy, Or.inl rfl⟩
        · rcases eq_or_lt_of_le hyb with rfl | hlt2
          · exact Or.inr ⟨hy, Or.inr rfl⟩
          · exact Or.inl ⟨hlt1, hlt2⟩
      · rintro (hy | ⟨hy, _⟩)
        · exact hIoo_sub hy
        · exact hy
    have hJa_meas : MeasurableSet (J ∩ {a}) := by
      by_cases ha : a ∈ J
      · have : J ∩ {a} = {a} := by ext y; simp [ha]
        rw [this]; exact measurableSet_singleton a
      · have : J ∩ {a} = ∅ := by ext y; simp; rintro hy rfl; exact ha hy
        rw [this]; exact MeasurableSet.empty
    have hJb_meas : MeasurableSet (J ∩ {b}) := by
      by_cases hb : b ∈ J
      · have : J ∩ {b} = {b} := by ext y; simp [hb]
        rw [this]; exact measurableSet_singleton b
      · have : J ∩ {b} = ∅ := by ext y; simp; rintro hy rfl; exact hb hy
        rw [this]; exact MeasurableSet.empty
    have hJ_meas : MeasurableSet J := by
      rw [hJ_decomp, Set.inter_union_distrib_left]
      exact measurableSet_Ioo.union (hJa_meas.union hJb_meas)
    have hJ_vol : volume J = ENNReal.ofReal (b - a) := by
      have h1 : ENNReal.ofReal (b - a) ≤ volume J := by
        rw [← Real.volume_Ioo]; exact measure_mono hIoo_sub
      have h2 : volume J ≤ ENNReal.ofReal (b - a) := by
        rw [← Real.volume_Icc]; exact measure_mono hJ_le_Icc
      exact le_antisymm h2 h1
    have hJ_vol_real : volume.real J = b - a := by
      rw [Measure.real, hJ_vol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    refine ⟨hJ_meas, fun {δ} hδ θ B_int hB_cov => ?_⟩
    rw [hJ_vol_real]
    set S_Z := B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ J)
    have hhi : δ * (#S_Z : ℝ) ≤ (b - a) + δ := by
      by_cases hS_ne : S_Z.Nonempty
      · set nmin := S_Z.min' hS_ne
        set nmax := S_Z.max' hS_ne
        have hnmin_J : θ + (nmin : ℝ) * δ ∈ J :=
          (Finset.mem_filter.mp (Finset.min'_mem S_Z hS_ne)).2
        have hnmax_J : θ + (nmax : ℝ) * δ ∈ J :=
          (Finset.mem_filter.mp (Finset.max'_mem S_Z hS_ne)).2
        have ha_le : a ≤ θ + (nmin : ℝ) * δ := (hJ_le_Icc hnmin_J).1
        have hle_b : θ + (nmax : ℝ) * δ ≤ b := (hJ_le_Icc hnmax_J).2
        have hmin_le_max : nmin ≤ nmax := Finset.min'_le S_Z nmax (Finset.max'_mem S_Z hS_ne)
        have hsub_Icc : S_Z ⊆ Finset.Icc nmin nmax := fun n hn =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le S_Z n hn, Finset.le_max' S_Z n hn⟩
        have hcard_Icc : (#(Finset.Icc nmin nmax) : ℝ) = (nmax : ℝ) - (nmin : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ nmax + 1 - nmin := by omega
          have hcast : ((nmax + 1 - nmin).toNat : ℤ) = nmax + 1 - nmin := Int.toNat_of_nonneg hnn
          have hr : (((nmax + 1 - nmin).toNat : ℕ) : ℝ) = ((nmax + 1 - nmin : ℤ) : ℝ) := by
            exact_mod_cast hcast
          rw [hr]; push_cast; ring
        have hcard_le : (#S_Z : ℝ) ≤ (nmax : ℝ) - (nmin : ℝ) + 1 :=
          le_trans (by exact_mod_cast Finset.card_le_card hsub_Icc) (le_of_eq hcard_Icc)
        calc δ * (#S_Z : ℝ) ≤ δ * ((nmax : ℝ) - (nmin : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hcard_le hδ.le
          _ = (θ + (nmax : ℝ) * δ) - (θ + (nmin : ℝ) * δ) + δ := by ring
          _ ≤ (b - a) + δ := by linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.card_empty, Nat.cast_zero, mul_zero]
        linarith
    have hlo : (b - a) - δ ≤ δ * (#S_Z : ℝ) := by
      rcases le_or_gt (b - a) δ with hsmall | hlarge
      · have : 0 ≤ δ * (#S_Z : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg _)
        linarith
      · set n1 : ℤ := ⌊(a - θ) / δ⌋ + 1
        set n2 : ℤ := ⌈(b - θ) / δ⌉ - 1
        have hn1_gt : (a - θ) / δ < (n1 : ℝ) := by
          dsimp [n1]; push_cast; exact Int.lt_floor_add_one _
        have hn1_le : (n1 : ℝ) ≤ (a - θ) / δ + 1 := by
          dsimp [n1]; push_cast; linarith [Int.floor_le ((a - θ) / δ)]
        have hn2_lt : (n2 : ℝ) < (b - θ) / δ := by
          dsimp [n2]; push_cast; linarith [Int.ceil_lt_add_one ((b - θ) / δ)]
        have hn2_ge : (b - θ) / δ - 1 ≤ (n2 : ℝ) := by
          dsimp [n2]; push_cast; linarith [Int.le_ceil ((b - θ) / δ)]
        have hn1_lt_n2 : (n1 : ℝ) - 1 < (n2 : ℝ) := by
          have hdiff_div : 1 < (b - θ) / δ - (a - θ) / δ := by
            rw [← sub_div, show (b - θ) - (a - θ) = b - a by ring]
            exact (one_lt_div hδ).mpr hlarge
          linarith
        have hn12 : n1 ≤ n2 := by
          have : n1 - 1 < n2 := by exact_mod_cast hn1_lt_n2
          omega
        have hIcc_sub : Finset.Icc n1 n2 ⊆ S_Z := by
          intro n hn
          rw [Finset.mem_Icc] at hn
          have hn_ge : (n1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hn_le : (n : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hn.2
          have ha_lt : a < θ + (n : ℝ) * δ := by
            have := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hn1_gt hn_ge)
            linarith
          have hlt_b : θ + (n : ℝ) * δ < b := by
            have := (lt_div_iff₀ hδ).mp (lt_of_le_of_lt hn_le hn2_lt)
            linarith
          have hmemJ : θ + (n : ℝ) * δ ∈ J := hIoo_sub ⟨ha_lt, hlt_b⟩
          exact Finset.mem_filter.mpr ⟨hB_cov n hmemJ, hmemJ⟩
        have hcard_ge : (n2 : ℝ) - (n1 : ℝ) + 1 ≤ (#S_Z : ℝ) := by
          have hcard_Icc : (#(Finset.Icc n1 n2) : ℝ) = (n2 : ℝ) - (n1 : ℝ) + 1 := by
            rw [Int.card_Icc]
            have hnn : 0 ≤ n2 + 1 - n1 := by omega
            have hcast : ((n2 + 1 - n1).toNat : ℤ) = n2 + 1 - n1 := Int.toNat_of_nonneg hnn
            have hr : (((n2 + 1 - n1).toNat : ℕ) : ℝ) = ((n2 + 1 - n1 : ℤ) : ℝ) := by
              exact_mod_cast hcast
            rw [hr]; push_cast; ring
          exact le_trans (le_of_eq hcard_Icc.symm) (by exact_mod_cast Finset.card_le_card hIcc_sub)
        have hspan : (b - a) / δ - 1 ≤ (n2 : ℝ) - (n1 : ℝ) + 1 := by
          have : (b - θ) / δ - (a - θ) / δ = (b - a) / δ := by
            rw [← sub_div, show (b - θ) - (a - θ) = b - a by ring]
          linarith
        calc (b - a) - δ = δ * ((b - a) / δ - 1) := by
              rw [mul_sub, mul_div_cancel₀ _ hδ.ne', mul_one]
          _ ≤ δ * ((n2 : ℝ) - (n1 : ℝ) + 1) := mul_le_mul_of_nonneg_left hspan hδ.le
          _ ≤ δ * (#S_Z : ℝ) := mul_le_mul_of_nonneg_left hcard_ge hδ.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hJ_emp : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hJ_ne
    subst hJ_emp
    refine ⟨MeasurableSet.empty, fun {δ} hδ θ B_int _ => ?_⟩
    simp only [Set.notMem_empty, Finset.filter_false, Finset.card_empty,
      Nat.cast_zero, mul_zero, Measure.real, measure_empty, ENNReal.toReal_zero, sub_zero, abs_zero]
    exact hδ.le

private lemma decompOrdConnected_lattice_approx {m : ℕ} {S : Set ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hS_dec : DecompOrdConnected m S) (hS_sub : S ⊆ Set.Icc (-R) R) :
    MeasurableSet S ∧
      ∀ {δ : ℝ} (_hδ : 0 < δ) (θ : ℝ) (B_int : Finset ℤ),
        (∀ n : ℤ, θ + (n : ℝ) * δ ∈ S → n ∈ B_int) →
          |δ * (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ S)) : ℝ) - volume.real S| ≤
            (m : ℝ) * δ := by
  rcases hS_dec with ⟨I, hord, hdisj, hEq⟩
  have hI_sub : ∀ i, I i ⊆ Set.Icc (-R) R := fun i =>
    Set.Subset.trans (by rw [hEq]; exact Set.subset_iUnion I i) hS_sub
  have hI_spec := fun i => ordConnected_measurable_and_lattice_approx hR (hord i) (hI_sub i)
  have hI_meas : ∀ i, MeasurableSet (I i) := fun i => (hI_spec i).1
  have hS_meas : MeasurableSet S := by
    rw [hEq]; exact MeasurableSet.iUnion hI_meas
  have hBox_fin : volume (Set.Icc (-R) R) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hI_fin : ∀ i, volume (I i) < ⊤ := fun i =>
    lt_of_le_of_lt (measure_mono (hI_sub i)) hBox_fin
  have hvol_sum : volume.real S = ∑ i : Fin m, volume.real (I i) := by
    rw [hEq, Measure.real, measure_iUnion hdisj hI_meas,
      tsum_fintype, ENNReal.toReal_sum (fun i _ => (hI_fin i).ne)]
    rfl
  refine ⟨hS_meas, fun {δ} hδ θ B_int hB_cov => ?_⟩
  have hcard_sum :
      (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ S)) : ℝ) =
        ∑ i : Fin m, (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) : ℝ) := by
    have hunion_fin :
        B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ S) =
          Finset.univ.biUnion (fun i : Fin m => B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, hEq, Set.mem_iUnion]
      exact ⟨fun ⟨hb, i, hi⟩ => ⟨i, hb, hi⟩, fun ⟨i, hb, hi⟩ => ⟨hb, i, hi⟩⟩
    have hpdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun i => B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact Set.disjoint_left.mp (hdisj hij)
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hunion_fin, Finset.card_biUnion hpdisj, Nat.cast_sum]
  rw [hcard_sum, hvol_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin m, (δ * (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) : ℝ) -
          volume.real (I i))|
      ≤ ∑ i : Fin m, |δ * (#(B_int.filter (fun n : ℤ => θ + (n : ℝ) * δ ∈ I i)) : ℝ) -
          volume.real (I i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, δ := by
        refine Finset.sum_le_sum fun i _ => (hI_spec i).2 hδ θ B_int fun n hn =>
          hB_cov n (by rw [hEq]; exact Set.mem_iUnion.mpr ⟨i, hn⟩)
    _ = (m : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Arithmetic-progression version (`(n : ZMod P) = r`, positive sign `(n : ℝ) / scale ∈ S`). -/
private lemma decompOrdConnected_ap_pos_approx {m P : ℕ} (hP : 1 ≤ P) (r : ZMod P)
    {scale R : ℝ} (hscale : 0 < scale) (hR : 0 ≤ R)
    {S : Set ℝ} (hS_dec : DecompOrdConnected m S) (hS_sub : S ⊆ Set.Icc (-R) R)
    (B_int : Finset ℤ) (hB_cov : ∀ n : ℤ, (n : ℝ) / scale ∈ S → n ∈ B_int) :
    |(#(B_int.filter (fun n : ℤ => (n : ZMod P) = r ∧ (n : ℝ) / scale ∈ S)) : ℝ) -
        (scale / (P : ℝ)) * volume.real S| ≤ (m : ℝ) := by
  let _ : NeZero P := ⟨by omega⟩
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  set δ : ℝ := (P : ℝ) / scale
  have hδ : 0 < δ := div_pos hP_pos hscale
  set θ : ℝ := (r.val : ℝ) / scale
  let Q_box : Finset ℤ := B_int.image (fun n : ℤ => (n - (r.val : ℤ)) / (P : ℤ))
  have hbij : #(B_int.filter (fun n : ℤ => (n : ZMod P) = r ∧ (n : ℝ) / scale ∈ S)) =
      #(Q_box.filter (fun q : ℤ => θ + (q : ℝ) * δ ∈ S)) := by
    refine Finset.card_bij (fun n _ => (n - (r.val : ℤ)) / (P : ℤ)) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnB, hmod, hnS⟩
      have hdvd : (P : ℤ) ∣ (n - (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hmod, ZMod.natCast_zmod_val, sub_self]
      set q := (n - (r.val : ℤ)) / (P : ℤ)
      have hnq : n = (r.val : ℤ) + (P : ℤ) * q := by
        linarith [Int.mul_ediv_cancel' hdvd]
      have hcoord : θ + (q : ℝ) * δ = (n : ℝ) / scale := by
        dsimp [θ, δ]; rw [hnq]; push_cast; field_simp [hscale.ne']
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hnB, hcoord.symm ▸ hnS⟩
    · intro n1 hn1 n2 hn2 heq
      have hmod1 := (Finset.mem_filter.mp hn1).2.1
      have hmod2 := (Finset.mem_filter.mp hn2).2.1
      have hdvd1 : (P : ℤ) ∣ (n1 - (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hmod1, ZMod.natCast_zmod_val, sub_self]
      have hdvd2 : (P : ℤ) ∣ (n2 - (r.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [hmod2, ZMod.natCast_zmod_val, sub_self]
      have h1 := Int.mul_ediv_cancel' hdvd1
      have h2 := Int.mul_ediv_cancel' hdvd2
      have : (P : ℤ) * ((n1 - (r.val : ℤ)) / (P : ℤ)) =
          (P : ℤ) * ((n2 - (r.val : ℤ)) / (P : ℤ)) := congr_arg ((P : ℤ) * ·) heq
      omega
    · intro q hq
      have hqS : θ + (q : ℝ) * δ ∈ S := (Finset.mem_filter.mp hq).2
      set n : ℤ := (r.val : ℤ) + (P : ℤ) * q
      have hcoord : (n : ℝ) / scale = θ + (q : ℝ) * δ := by
        dsimp [n, θ, δ]; push_cast; field_simp [hscale.ne']
      have hnS : (n : ℝ) / scale ∈ S := hcoord ▸ hqS
      have hnB : n ∈ B_int := hB_cov n hnS
      have hmod : (n : ZMod P) = r := by
        dsimp [n]; push_cast; rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      have hq_recover : (n - (r.val : ℤ)) / (P : ℤ) = q := by
        have : n - (r.val : ℤ) = (P : ℤ) * q := by dsimp [n]; ring
        rw [this, Int.mul_ediv_cancel_left _ (by exact_mod_cast (by omega : P ≠ 0))]
      exact ⟨n, Finset.mem_filter.mpr ⟨hnB, hmod, hnS⟩, hq_recover⟩
  have hQ_cov : ∀ q : ℤ, θ + (q : ℝ) * δ ∈ S → q ∈ Q_box := by
    intro q hqS
    set n : ℤ := (r.val : ℤ) + (P : ℤ) * q
    have hcoord : (n : ℝ) / scale = θ + (q : ℝ) * δ := by
      dsimp [n, θ, δ]; push_cast; field_simp [hscale.ne']
    have hnB : n ∈ B_int := hB_cov n (hcoord ▸ hqS)
    have hq_recover : (n - (r.val : ℤ)) / (P : ℤ) = q := by
      have : n - (r.val : ℤ) = (P : ℤ) * q := by dsimp [n]; ring
      rw [this, Int.mul_ediv_cancel_left _ (by exact_mod_cast (by omega : P ≠ 0))]
    rw [← hq_recover]
    exact Finset.mem_image_of_mem _ hnB
  have happrox := (decompOrdConnected_lattice_approx hR hS_dec hS_sub).2 hδ θ Q_box hQ_cov
  rw [hbij]
  have hmul : δ * |(#(Q_box.filter (fun q : ℤ => θ + (q : ℝ) * δ ∈ S)) : ℝ) -
      (scale / (P : ℝ)) * volume.real S| ≤ (m : ℝ) * δ := by
    calc δ * |(#(Q_box.filter (fun q : ℤ => θ + (q : ℝ) * δ ∈ S)) : ℝ) -
            (scale / (P : ℝ)) * volume.real S|
        = |δ * ((#(Q_box.filter (fun q : ℤ => θ + (q : ℝ) * δ ∈ S)) : ℝ) -
            (scale / (P : ℝ)) * volume.real S)| := by
          rw [abs_mul, abs_of_pos hδ]
      _ = |δ * (#(Q_box.filter (fun q : ℤ => θ + (q : ℝ) * δ ∈ S)) : ℝ) - volume.real S| := by
          congr 1; dsimp [δ]; field_simp [hP_pos.ne', hscale.ne']
      _ ≤ (m : ℝ) * δ := happrox
  exact le_of_mul_le_mul_right (by simpa [mul_comm δ] using hmul) hδ

/-- Arithmetic-progression version with negated coordinate `-(n : ℝ) / scale ∈ S` (for `s₂`). -/
private lemma decompOrdConnected_ap_neg_approx {m P : ℕ} (hP : 1 ≤ P) (r : ZMod P)
    {scale R : ℝ} (hscale : 0 < scale) (hR : 0 ≤ R)
    {S : Set ℝ} (hS_dec : DecompOrdConnected m S) (hS_sub : S ⊆ Set.Icc (-R) R)
    (B_int : Finset ℤ) (hB_cov : ∀ n : ℤ, -(n : ℝ) / scale ∈ S → n ∈ B_int) :
    |(#(B_int.filter (fun n : ℤ => (n : ZMod P) = r ∧ -(n : ℝ) / scale ∈ S)) : ℝ) -
        (scale / (P : ℝ)) * volume.real S| ≤ (m : ℝ) := by
  have hbij : #(B_int.filter (fun n : ℤ => (n : ZMod P) = r ∧ -(n : ℝ) / scale ∈ S)) =
      #((B_int.image Neg.neg).filter (fun n' : ℤ => (n' : ZMod P) = -r ∧ (n' : ℝ) / scale ∈ S)) := by
    refine Finset.card_bij (fun n _ => -n) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnB, hmod, hnS⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hnB, ?_, ?_⟩
      · push_cast; rw [hmod]
      · simpa using hnS
    · intro n1 _ n2 _ heq; exact neg_inj.mp heq
    · intro n' hn'
      rcases Finset.mem_filter.mp hn' with ⟨hn'B, hmod', hn'S⟩
      obtain ⟨n, hnB, rfl⟩ := Finset.mem_image.mp hn'B
      refine ⟨n, Finset.mem_filter.mpr ⟨hnB, ?_, ?_⟩, rfl⟩
      · have : -(n : ZMod P) = -r := by simpa using hmod'
        exact neg_inj.mp this
      · simpa using hn'S
  rw [hbij]
  refine decompOrdConnected_ap_pos_approx hP (-r) hscale hR hS_dec hS_sub (B_int.image Neg.neg)
    fun n' hn'S => Finset.mem_image.mpr ⟨-n', hB_cov (-n') (by simpa using hn'S), neg_neg n'⟩
lemma measurableSet_Cone3DGood (k : Fin 3) (d : ℤ) (posSign : Bool) (W T2 : ℝ) :
    MeasurableSet (Cone3DGood k d posSign W T2) :=
  (measurableSet_Cone3D k d posSign).diff (measurableSet_Cone3DBad k d posSign W T2)

private lemma cone3DGood_subset_box (k : Fin 3) (d : ℤ) (posSign : Bool)
    {W T2 : ℝ} (hW : 1 ≤ W) :
    Cone3DGood k d posSign W T2 ⊆
      Set.Icc (0 : ℝ) W ×ˢ (Set.Icc (-(W ^ 2)) (W ^ 2) ×ˢ Set.Icc (-(W ^ 2)) (W ^ 2)) := by
  intro z hz
  have hb := cone3D_good_bounds hW hz.1
    (fun h => hz.2 ⟨hz.1, Or.inl h⟩)
    (fun h => hz.2 ⟨hz.1, Or.inr (Or.inl h)⟩)
    (fun h => hz.2 ⟨hz.1, Or.inr (Or.inr (Or.inl h))⟩)
  exact ⟨⟨hz.1.1.le, hb.2.1⟩, abs_le.mp hb.2.2.2.1, abs_le.mp hb.2.2.2.2⟩

private lemma integrable_indicator_one_of_lt_top {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {E : Set α} (hE : MeasurableSet E) (hfin : ν E < ⊤) :
    Integrable (E.indicator (fun _ : α => (1 : ℝ))) ν ∧
      (∫ x, E.indicator (fun _ : α => (1 : ℝ)) x ∂ν) = ν.real E := by
  have hintOn : IntegrableOn (fun _ : α => (1 : ℝ)) E ν :=
    integrableOn_const (hs := hfin.ne)
  have hint : Integrable (E.indicator (fun _ : α => (1 : ℝ))) ν :=
    (integrable_indicator_iff hE).mpr hintOn
  have hval : (∫ x, E.indicator (fun _ : α => (1 : ℝ)) x ∂ν) = ν.real E := by
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  exact ⟨hint, hval⟩

private lemma abs_integral_le_of_support_subset {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {Box : Set α} (hBox : MeasurableSet Box) (hfin : ν Box < ⊤)
    {f : α → ℝ} (hf : Integrable f ν) {ε : ℝ} (hε : 0 ≤ ε)
    (hsupp : ∀ x, x ∉ Box → f x = 0)
    (hbound : ∀ x ∈ Box, |f x| ≤ ε) :
    |∫ x, f x ∂ν| ≤ ν.real Box * ε := by
  have hBox_int : Integrable (Box.indicator (fun _ : α => ε)) ν :=
    (integrable_indicator_iff hBox).mpr (integrableOn_const (hs := hfin.ne))
  have hpt : ∀ x, |f x| ≤ Box.indicator (fun _ : α => ε) x := fun x => by
    by_cases hx : x ∈ Box
    · rw [Set.indicator_of_mem hx]; exact hbound x hx
    · rw [Set.indicator_of_notMem hx, hsupp x hx, abs_zero]
  calc |∫ x, f x ∂ν| = ‖∫ x, f x ∂ν‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖f x‖ ∂ν := norm_integral_le_integral_norm f
    _ = ∫ x, |f x| ∂ν := by simp_rw [Real.norm_eq_abs]
    _ ≤ ∫ x, Box.indicator (fun _ : α => ε) x ∂ν :=
        integral_mono hf.abs hBox_int hpt
    _ = ν.real Box * ε := by
        rw [integral_indicator hBox, setIntegral_const, smul_eq_mul]

/-- **Stage A (2D `(s₁, s₂)` Lattice-to-Slice-Area Comparison on `Cone3DGood`)**:
For any outer triple `(w₁, w₂, m₀)`, fixed `u₀ : ℤ`, modulus `P ≥ 1`, and residue pair
`(R₁, R₂) ∈ (ZMod P)²`, the number of `(s₁, s₂)` in the search box congruent to `(R₁, R₂)` mod `P`
whose normalized point `toCone3D B w₁ w₂ m₀ u₀ s₁ s₂` lies in `Cone3DGood` differs from
`(A² w₁ w₂ / P²) · vol_{ℝ²}{(z₁, z₂) | (u₀ / A, (z₁, z₂)) ∈ Cone3DGood}` by at most
`6000 · W² · (A (w₁ + w₂) / P) + 3000`. -/
lemma card_ap2D_cone3DGood_approx {k : Fin 3} {d : ℤ} {B : ℝ} (hB : 16 ≤ B)
    {w1 w2 m0 : ℤ} (hout : IsOuterTriple w1 w2 m0)
    (u0 : ℤ) {P : ℕ} (hP : 1 ≤ P) (R1 R2 : ZMod P) :
    let A := scaleA B w1 w2 m0
    let W := cuspW B
    let S1 : ℤ := ⌊A * (w1 : ℝ) * W ^ 2⌋
    let S2 : ℤ := ⌊A * (w2 : ℝ) * W ^ 2⌋
    let G := Cone3DGood k d (decide (0 < m0)) W (sliverT2 B)
    let G_z0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G}
    let F2 := (Finset.Icc (-S1) S1 ×ˢ Finset.Icc (-S2) S2).filter fun p : ℤ × ℤ =>
      (p.1 : ZMod P) = R1 ∧ (p.2 : ZMod P) = R2 ∧
      toCone3D B w1 w2 m0 u0 p.1 p.2 ∈ G
    |(#F2 : ℝ) - (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (P : ℝ) ^ 2) * volume.real G_z0| ≤
      6000 * W ^ 2 * (A * ((w1 : ℝ) + (w2 : ℝ)) / (P : ℝ)) + 3000 := by
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hW1 : 1 ≤ cuspW B := hcut.2.1
  have hT2_1 : 1 ≤ sliverT2 B := hcut.2.2.1
  rcases hout with ⟨hw1, hw2, hm0, _, _⟩
  set A := scaleA B w1 w2 m0
  set W := cuspW B
  set T2 := sliverT2 B
  set posSign := decide (0 < m0)
  set G := Cone3DGood k d posSign W T2
  have hA_pos : 0 < A := scaleA_pos hB_pos hw1 hw2 hm0
  have hw1_r : (0 : ℝ) < (w1 : ℝ) := Int.cast_pos.mpr hw1
  have hw2_r : (0 : ℝ) < (w2 : ℝ) := Int.cast_pos.mpr hw2
  have hP_r : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW1
  set sc1 : ℝ := A * (w1 : ℝ)
  set sc2 : ℝ := A * (w2 : ℝ)
  have hsc1 : 0 < sc1 := mul_pos hA_pos hw1_r
  have hsc2 : 0 < sc2 := mul_pos hA_pos hw2_r
  set z0 : ℝ := (u0 : ℝ) / A
  set S1 : ℤ := ⌊sc1 * W ^ 2⌋
  set S2 : ℤ := ⌊sc2 * W ^ 2⌋
  have hS1_nn : 0 ≤ S1 := Int.floor_nonneg.mpr (by positivity)
  have hS2_nn : 0 ≤ S2 := Int.floor_nonneg.mpr (by positivity)
  have hfl_cov : ∀ {M : ℝ} {z : ℤ}, |(z : ℝ)| ≤ M → z ∈ Finset.Icc (-⌊M⌋) ⌊M⌋ :=
    fun {M z} hz => Finset.mem_Icc.mpr
      ⟨by have := Int.le_floor.mpr (by exact_mod_cast (by linarith [(abs_le.mp hz).1] : -(z : ℝ) ≤ M)); omega,
       Int.le_floor.mpr (abs_le.mp hz).2⟩
  set S1_AP := (Finset.Icc (-S1) S1).filter fun s1 : ℤ => (s1 : ZMod P) = R1
  have hS1_AP_card : (#S1_AP : ℝ) ≤ 2 * sc1 * W ^ 2 / (P : ℝ) + 1 := by
    have hle := card_ap_Icc_le hP R1 (A := -S1) (B := S1) (by omega)
    have h2S1 : ((S1 - -S1 : ℤ) : ℝ) ≤ 2 * sc1 * W ^ 2 := by
      push_cast; linarith [Int.floor_le (sc1 * W ^ 2)]
    exact le_trans hle (by linarith [div_le_div_of_nonneg_right h2S1 hP_r.le])
  set F2 := (Finset.Icc (-S1) S1 ×ˢ Finset.Icc (-S2) S2).filter fun p : ℤ × ℤ =>
    (p.1 : ZMod P) = R1 ∧ (p.2 : ZMod P) = R2 ∧ toCone3D B w1 w2 m0 u0 p.1 p.2 ∈ G
  -- Decompose #F2 as a sum over s1 ∈ S1_AP of the 1D s2-count
  let fib_s2 : ℤ → Finset ℤ := fun s1 =>
    (Finset.Icc (-S2) S2).filter fun s2 : ℤ =>
      (s2 : ZMod P) = R2 ∧ -(s2 : ℝ) / sc2 ∈ {z2 : ℝ | (z0, ((s1 : ℝ) / sc1, z2)) ∈ G}
  have hF2_sum : (#F2 : ℝ) = ∑ s1 ∈ S1_AP, (#(fib_s2 s1) : ℝ) := by
    have hbij : F2 = S1_AP.biUnion (fun s1 => (fib_s2 s1).image (fun s2 => (s1, s2))) := by
      ext ⟨s1, s2⟩
      simp only [F2, S1_AP, fib_s2, Finset.mem_filter, Finset.mem_product,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hs1, hs2⟩, hr1, hr2, hG⟩
        exact ⟨s1, ⟨hs1, hr1⟩, s2, ⟨hs2, hr2, hG⟩, rfl, rfl⟩
      · rintro ⟨s1', ⟨hs1, hr1⟩, s2', ⟨hs2, hr2, hG⟩, rfl, rfl⟩
        exact ⟨⟨hs1, hs2⟩, hr1, hr2, hG⟩
    have hpdisj : (S1_AP : Set ℤ).PairwiseDisjoint
        (fun s1 => (fib_s2 s1).image (fun s2 => (s1, s2))) := by
      intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hab (Prod.mk.injEq _ _ _ _ |>.mp heq).1.symm
    rw [hbij, Finset.card_biUnion hpdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.injEq _ _ _ _ |>.mp h).2)]
  -- Step 1: 1D s2-approximation for each s1 ∈ S1_AP
  have hstep1_pt : ∀ s1 : ℤ,
      |(#(fib_s2 s1) : ℝ) - (sc2 / (P : ℝ)) *
        volume.real {z2 : ℝ | (z0, ((s1 : ℝ) / sc1, z2)) ∈ G}| ≤ 3000 := fun s1 => by
    obtain ⟨hsub2, hdec2⟩ :=
      decompOrdConnected_cone3DGood_z2 k d posSign hW1 hT2_1 z0 ((s1 : ℝ) / sc1)
    refine decompOrdConnected_ap_neg_approx hP R2 hsc2 (sq_nonneg W) hdec2 hsub2
      (Finset.Icc (-S2) S2) fun s2 hs2 => ?_
    have hz2_le : |-(s2 : ℝ) / sc2| ≤ W ^ 2 := abs_le.mpr (hsub2 hs2)
    rw [neg_div, abs_neg, abs_div, abs_of_pos hsc2] at hz2_le
    exact hfl_cov (by linarith [(div_le_iff₀ hsc2).mp hz2_le])
  have hstep1 :
      |(#F2 : ℝ) - (sc2 / (P : ℝ)) *
        ∑ s1 ∈ S1_AP, volume.real {z2 : ℝ | (z0, ((s1 : ℝ) / sc1, z2)) ∈ G}| ≤
        6000 * sc1 * W ^ 2 / (P : ℝ) + 3000 := by
    rw [hF2_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ s1 ∈ S1_AP, ((#(fib_s2 s1) : ℝ) - (sc2 / (P : ℝ)) *
            volume.real {z2 : ℝ | (z0, ((s1 : ℝ) / sc1, z2)) ∈ G})|
        ≤ ∑ s1 ∈ S1_AP, |(#(fib_s2 s1) : ℝ) - (sc2 / (P : ℝ)) *
            volume.real {z2 : ℝ | (z0, ((s1 : ℝ) / sc1, z2)) ∈ G}| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s1 ∈ S1_AP, (3000 : ℝ) := Finset.sum_le_sum fun s1 _ => hstep1_pt s1
      _ = (#S1_AP : ℝ) * 3000 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * sc1 * W ^ 2 / (P : ℝ) + 1) * 3000 :=
          mul_le_mul_of_nonneg_right hS1_AP_card (by norm_num)
      _ = 6000 * sc1 * W ^ 2 / (P : ℝ) + 3000 := by ring
  -- Step 2: Swap ∑ s1 ∈ S1_AP with ∫ z2 via Fubini on G_z0 ⊆ [-W², W²]²
  set G_z0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | (z0, p) ∈ G}
  have hG_meas : MeasurableSet G := measurableSet_Cone3DGood k d posSign W T2
  have hGz0_meas : MeasurableSet G_z0 :=
    hG_meas.preimage (measurable_const.prodMk measurable_id)
  set Box1D : Set ℝ := Set.Icc (-(W ^ 2)) (W ^ 2)
  set Box2D : Set (ℝ × ℝ) := Box1D ×ˢ Box1D
  have hBox1D_meas : MeasurableSet Box1D := measurableSet_Icc
  have hBox1D_fin : volume Box1D < ⊤ := by
    dsimp [Box1D]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hBox1D_real : volume.real Box1D = 2 * W ^ 2 := by
    dsimp [Box1D]
    rw [Measure.real, Real.volume_Icc,
      show W ^ 2 - -(W ^ 2) = 2 * W ^ 2 by ring,
      ENNReal.toReal_ofReal (by positivity)]
  have hGz0_sub : G_z0 ⊆ Box2D := fun p hp => (cone3DGood_subset_box k d posSign hW1 hp).2
  have hBox2D_fin : volume Box2D < ⊤ := by
    change (volume.prod volume) (Box1D ×ˢ Box1D) < ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hBox1D_fin hBox1D_fin
  have hGz0_fin : volume G_z0 < ⊤ := lt_of_le_of_lt (measure_mono hGz0_sub) hBox2D_fin
  obtain ⟨hGz0_int, hGz0_vol⟩ := integrable_indicator_one_of_lt_top hGz0_meas hGz0_fin
  -- For each s1, volume.real {z2 | (z0, (s1/sc1, z2)) ∈ G} = ∫ z2, G_z0.indicator 1 (s1/sc1, z2)
  let ind2D : ℝ × ℝ → ℝ := G_z0.indicator (fun _ => (1 : ℝ))
  have hslice_z2_int : ∀ z1 : ℝ,
      Integrable (fun z2 : ℝ => ind2D (z1, z2)) ∧
        (∫ z2 : ℝ, ind2D (z1, z2)) = volume.real {z2 : ℝ | (z0, (z1, z2)) ∈ G} := fun z1 => by
    set S_z2 : Set ℝ := {z2 : ℝ | (z0, (z1, z2)) ∈ G}
    have hSz2_meas : MeasurableSet S_z2 :=
      hGz0_meas.preimage (measurable_const.prodMk measurable_id)
    have hSz2_sub : S_z2 ⊆ Box1D :=
      (decompOrdConnected_cone3DGood_z2 k d posSign hW1 hT2_1 z0 z1).1
    have hSz2_fin : volume S_z2 < ⊤ := lt_of_le_of_lt (measure_mono hSz2_sub) hBox1D_fin
    obtain ⟨hi, hv⟩ := integrable_indicator_one_of_lt_top hSz2_meas hSz2_fin
    have hfn : (fun z2 : ℝ => ind2D (z1, z2)) = S_z2.indicator (fun _ => (1 : ℝ)) := by
      ext z2; dsimp [ind2D, S_z2, G_z0]; by_cases h : (z0, (z1, z2)) ∈ G <;> simp [h]
    rw [hfn]; exact ⟨hi, hv⟩
  have hslice_z1_val : ∀ z2 : ℝ,
      (∫ z1 : ℝ, ind2D (z1, z2)) = volume.real {z1 : ℝ | (z0, (z1, z2)) ∈ G} := fun z2 => by
    set S_z1 : Set ℝ := {z1 : ℝ | (z0, (z1, z2)) ∈ G}
    have hSz1_meas : MeasurableSet S_z1 :=
      hGz0_meas.preimage (measurable_id.prodMk measurable_const)
    have hSz1_sub : S_z1 ⊆ Box1D :=
      (decompOrdConnected_cone3DGood_z1 k d posSign hW1 hT2_1 z0 z2).1
    have hSz1_fin : volume S_z1 < ⊤ := lt_of_le_of_lt (measure_mono hSz1_sub) hBox1D_fin
    obtain ⟨_, hv⟩ := integrable_indicator_one_of_lt_top hSz1_meas hSz1_fin
    have hfn : (fun z1 : ℝ => ind2D (z1, z2)) = S_z1.indicator (fun _ => (1 : ℝ)) := by
      ext z1; dsimp [ind2D, S_z1, G_z0]; by_cases h : (z0, (z1, z2)) ∈ G <;> simp [h]
    rw [hfn]; exact hv
  have hGz0_fubini : volume.real G_z0 =
      ∫ z2 : ℝ, volume.real {z1 : ℝ | (z0, (z1, z2)) ∈ G} := by
    rw [← hGz0_vol]
    change (∫ p : ℝ × ℝ, ind2D p ∂(volume.prod volume)) = _
    rw [MeasureTheory.integral_prod_symm ind2D hGz0_int]
    refine integral_congr_ae (Filter.Eventually.of_forall hslice_z1_val)
  have hGz0_right_int : Integrable (fun z2 : ℝ => volume.real {z1 : ℝ | (z0, (z1, z2)) ∈ G}) := by
    have h1 : Integrable (fun z2 : ℝ => ∫ z1 : ℝ, ind2D (z1, z2)) :=
      hGz0_int.swap.integral_prod_left
    exact h1.congr (Filter.Eventually.of_forall hslice_z1_val)
  let diff_fn : ℝ → ℝ := fun z2 =>
    (∑ s1 ∈ S1_AP, ind2D ((s1 : ℝ) / sc1, z2)) -
      (sc1 / (P : ℝ)) * volume.real {z1 : ℝ | (z0, (z1, z2)) ∈ G}
  have hdiff_int : Integrable diff_fn :=
    (integrable_finset_sum S1_AP (fun s1 _ => (hslice_z2_int ((s1 : ℝ) / sc1)).1)).sub
      (hGz0_right_int.const_mul _)
  have hdiff_integral : (∫ z2 : ℝ, diff_fn z2) =
      (∑ s1 ∈ S1_AP, volume.real {z2 : ℝ | (z0, ((s1 : ℝ) / sc1, z2)) ∈ G}) -
        (sc1 / (P : ℝ)) * volume.real G_z0 := by
    dsimp [diff_fn]
    rw [integral_sub
        (integrable_finset_sum S1_AP (fun s1 _ => (hslice_z2_int ((s1 : ℝ) / sc1)).1))
        (hGz0_right_int.const_mul _),
      integral_finset_sum S1_AP (fun s1 _ => (hslice_z2_int ((s1 : ℝ) / sc1)).1),
      integral_const_mul, hGz0_fubini]
    congr 1
    exact Finset.sum_congr rfl fun s1 _ => (hslice_z2_int ((s1 : ℝ) / sc1)).2
  have hdiff_supp : ∀ z2 : ℝ, z2 ∉ Box1D → diff_fn z2 = 0 := fun z2 hz2 => by
    dsimp [diff_fn]
    have hsum0 : ∑ s1 ∈ S1_AP, ind2D ((s1 : ℝ) / sc1, z2) = 0 :=
      Finset.sum_eq_zero fun s1 _ => Set.indicator_of_notMem
        (fun hmem => hz2 (hGz0_sub hmem).2) _
    have hempty : {z1 : ℝ | (z0, (z1, z2)) ∈ G} = ∅ := by
      ext z1; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hmem; exact hz2 (hGz0_sub hmem).2
    rw [hsum0, hempty]; simp [Measure.real]
  have hdiff_bound : ∀ z2 ∈ Box1D, |diff_fn z2| ≤ 3000 := fun z2 _ => by
    dsimp [diff_fn]
    set S_z1 : Set ℝ := {z1 : ℝ | (z0, (z1, z2)) ∈ G}
    obtain ⟨hsub1, hdec1⟩ :=
      decompOrdConnected_cone3DGood_z1 k d posSign hW1 hT2_1 z0 z2
    have hsum_card : ∑ s1 ∈ S1_AP, ind2D ((s1 : ℝ) / sc1, z2) =
        (#((Finset.Icc (-S1) S1).filter
          (fun s1 : ℤ => (s1 : ZMod P) = R1 ∧ (s1 : ℝ) / sc1 ∈ S_z1)) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      dsimp [S1_AP]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      dsimp [ind2D, G_z0, S_z1]
      by_cases h1 : (s1 : ZMod P) = R1 <;> by_cases h2 : (z0, ((s1 : ℝ) / sc1, z2)) ∈ G <;>
        simp [h1, h2]
    rw [hsum_card]
    refine decompOrdConnected_ap_pos_approx hP R1 hsc1 (sq_nonneg W) hdec1 hsub1
      (Finset.Icc (-S1) S1) fun s1 hs1 => ?_
    have hz1_le : |(s1 : ℝ) / sc1| ≤ W ^ 2 := abs_le.mpr (hsub1 hs1)
    rw [abs_div, abs_of_pos hsc1] at hz1_le
    exact hfl_cov (by linarith [(div_le_iff₀ hsc1).mp hz1_le])
  have hstep2_raw : |∫ z2 : ℝ, diff_fn z2| ≤ 6000 * W ^ 2 := by
    have h1 := abs_integral_le_of_support_subset hBox1D_meas hBox1D_fin hdiff_int
      (by norm_num : (0 : ℝ) ≤ 3000) hdiff_supp hdiff_bound
    rw [hBox1D_real] at h1
    linarith
  rw [hdiff_integral] at hstep2_raw
  have hstep2 :
      |(sc2 / (P : ℝ)) * (∑ s1 ∈ S1_AP, volume.real {z2 : ℝ | (z0, ((s1 : ℝ) / sc1, z2)) ∈ G}) -
        (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (P : ℝ) ^ 2) * volume.real G_z0| ≤
        6000 * sc2 * W ^ 2 / (P : ℝ) := by
    have hsc2P_pos : 0 < sc2 / (P : ℝ) := div_pos hsc2 hP_r
    have hrw : (sc2 / (P : ℝ)) *
          (∑ s1 ∈ S1_AP, volume.real {z2 : ℝ | (z0, ((s1 : ℝ) / sc1, z2)) ∈ G}) -
          (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (P : ℝ) ^ 2) * volume.real G_z0 =
        (sc2 / (P : ℝ)) *
          ((∑ s1 ∈ S1_AP, volume.real {z2 : ℝ | (z0, ((s1 : ℝ) / sc1, z2)) ∈ G}) -
            (sc1 / (P : ℝ)) * volume.real G_z0) := by
      dsimp [sc1, sc2]; field_simp [hP_r.ne']
    rw [hrw, abs_mul, abs_of_pos hsc2P_pos]
    have := mul_le_mul_of_nonneg_left hstep2_raw hsc2P_pos.le
    linarith [show (sc2 / (P : ℝ)) * (6000 * W ^ 2) = 6000 * sc2 * W ^ 2 / (P : ℝ) by ring]
  -- Combine Step 1 and Step 2
  calc |(#F2 : ℝ) - (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (P : ℝ) ^ 2) * volume.real G_z0|
      ≤ |(#F2 : ℝ) - (sc2 / (P : ℝ)) *
          ∑ s1 ∈ S1_AP, volume.real {z2 : ℝ | (z0, ((s1 : ℝ) / sc1, z2)) ∈ G}| +
        |(sc2 / (P : ℝ)) *
          (∑ s1 ∈ S1_AP, volume.real {z2 : ℝ | (z0, ((s1 : ℝ) / sc1, z2)) ∈ G}) -
          (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (P : ℝ) ^ 2) * volume.real G_z0| :=
        abs_sub_le _ _ _
    _ ≤ (6000 * sc1 * W ^ 2 / (P : ℝ) + 3000) + 6000 * sc2 * W ^ 2 / (P : ℝ) :=
        add_le_add hstep1 hstep2
    _ = 6000 * W ^ 2 * (A * ((w1 : ℝ) + (w2 : ℝ)) / (P : ℝ)) + 3000 := by
        dsimp [sc1, sc2]; ring

/-- **Stage B (1D `u₀` Slice-Area-to-3D-Volume Comparison on `Cone3DGood`)**:
For any outer triple `(w₁, w₂, m₀)`, modulus `P₀ ≥ 1`, and residue class `R₀ ∈ ZMod P₀`,
the sum of 2D slice volumes `vol_{ℝ²}{(z₁, z₂) | (u₀ / A, (z₁, z₂)) ∈ Cone3DGood}` over
`u₀ ∈ [1, ⌊A W⌋]` with `(u₀ : ZMod P₀) = R₀` differs from `(A / P₀) · vol_{ℝ³}(Cone3DGood)`
by at most `12000 · W⁴`. -/
lemma sum_ap1D_sliceVol_cone3DGood_approx {k : Fin 3} {d : ℤ} {B : ℝ} (hB : 16 ≤ B)
    {w1 w2 m0 : ℤ} (hout : IsOuterTriple w1 w2 m0)
    {P0 : ℕ} (hP0 : 1 ≤ P0) (R0 : ZMod P0) :
    let A := scaleA B w1 w2 m0
    let W := cuspW B
    let U : ℤ := ⌊A * W⌋
    let G := Cone3DGood k d (decide (0 < m0)) W (sliverT2 B)
    let U_AP := (Finset.Icc 1 U).filter fun u0 : ℤ => (u0 : ZMod P0) = R0
    |(∑ u0 ∈ U_AP, volume.real {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G}) -
        (A / (P0 : ℝ)) * volume.real G| ≤ 12000 * W ^ 4 := by
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hW1 : 1 ≤ cuspW B := hcut.2.1
  have hT2_1 : 1 ≤ sliverT2 B := hcut.2.2.1
  rcases hout with ⟨hw1, hw2, hm0, _, _⟩
  set A := scaleA B w1 w2 m0
  set W := cuspW B
  set T2 := sliverT2 B
  set posSign := decide (0 < m0)
  set G := Cone3DGood k d posSign W T2
  have hA_pos : 0 < A := scaleA_pos hB_pos hw1 hw2 hm0
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW1
  set U : ℤ := ⌊A * W⌋
  set U_AP := (Finset.Icc 1 U).filter fun u0 : ℤ => (u0 : ZMod P0) = R0
  have hG_meas : MeasurableSet G := measurableSet_Cone3DGood k d posSign W T2
  set Box0 : Set ℝ := Set.Icc (0 : ℝ) W
  set Box1D : Set ℝ := Set.Icc (-(W ^ 2)) (W ^ 2)
  set Box2D : Set (ℝ × ℝ) := Box1D ×ˢ Box1D
  set Box3D : Set (ℝ × (ℝ × ℝ)) := Box0 ×ˢ Box2D
  have hBox0_fin : volume Box0 < ⊤ := by
    dsimp [Box0]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hBox1D_fin : volume Box1D < ⊤ := by
    dsimp [Box1D]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hBox2D_meas : MeasurableSet Box2D := measurableSet_Icc.prod measurableSet_Icc
  have hBox2D_fin : volume Box2D < ⊤ := by
    change (volume.prod volume) (Box1D ×ˢ Box1D) < ⊤
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hBox1D_fin hBox1D_fin
  have hBox2D_real : volume.real Box2D = 4 * W ^ 4 := by
    dsimp [Box2D, Box1D]
    rw [Measure.real]
    change ((volume.prod volume) (Set.Icc (-(W ^ 2)) (W ^ 2) ×ˢ Set.Icc (-(W ^ 2)) (W ^ 2))).toReal = _
    rw [Measure.prod_prod, Real.volume_Icc,
      show W ^ 2 - -(W ^ 2) = 2 * W ^ 2 by ring,
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hBox3D_fin : volume Box3D < ⊤ := by
    change (volume.prod (volume : Measure (ℝ × ℝ))) (Box0 ×ˢ Box2D) < ⊤
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hBox0_fin hBox2D_fin
  have hG_sub : G ⊆ Box3D := cone3DGood_subset_box k d posSign hW1
  have hG_fin : volume G < ⊤ := lt_of_le_of_lt (measure_mono hG_sub) hBox3D_fin
  obtain ⟨hG_int, hG_vol⟩ := integrable_indicator_one_of_lt_top hG_meas hG_fin
  let ind3D : ℝ × (ℝ × ℝ) → ℝ := G.indicator (fun _ => (1 : ℝ))
  have hslice2D : ∀ z0 : ℝ,
      Integrable (fun p : ℝ × ℝ => ind3D (z0, p)) ∧
        (∫ p : ℝ × ℝ, ind3D (z0, p)) = volume.real {p : ℝ × ℝ | (z0, p) ∈ G} := fun z0 => by
    set S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | (z0, p) ∈ G}
    have hS2_meas : MeasurableSet S2 := hG_meas.preimage (measurable_const.prodMk measurable_id)
    have hS2_fin : volume S2 < ⊤ :=
      lt_of_le_of_lt (measure_mono (fun p hp => (hG_sub hp).2)) hBox2D_fin
    obtain ⟨hi, hv⟩ := integrable_indicator_one_of_lt_top hS2_meas hS2_fin
    have hfn : (fun p : ℝ × ℝ => ind3D (z0, p)) = S2.indicator (fun _ => (1 : ℝ)) := by
      ext p; dsimp [ind3D, S2]; by_cases h : (z0, p) ∈ G <;> simp [h]
    rw [hfn]; exact ⟨hi, hv⟩
  have hslice1D_val : ∀ p : ℝ × ℝ,
      (∫ z0 : ℝ, ind3D (z0, p)) = volume.real {z0 : ℝ | (z0, p) ∈ G} := fun p => by
    set S0 : Set ℝ := {z0 : ℝ | (z0, p) ∈ G}
    have hS0_meas : MeasurableSet S0 := hG_meas.preimage (measurable_id.prodMk measurable_const)
    have hS0_fin : volume S0 < ⊤ :=
      lt_of_le_of_lt (measure_mono (fun z0 hz0 => (hG_sub hz0).1)) hBox0_fin
    obtain ⟨_, hv⟩ := integrable_indicator_one_of_lt_top hS0_meas hS0_fin
    have hfn : (fun z0 : ℝ => ind3D (z0, p)) = S0.indicator (fun _ => (1 : ℝ)) := by
      ext z0; dsimp [ind3D, S0]; by_cases h : (z0, p) ∈ G <;> simp [h]
    rw [hfn]; exact hv
  have hG_fubini : volume.real G = ∫ p : ℝ × ℝ, volume.real {z0 : ℝ | (z0, p) ∈ G} := by
    rw [← hG_vol]
    change (∫ x : ℝ × (ℝ × ℝ), ind3D x ∂(volume.prod (volume : Measure (ℝ × ℝ)))) = _
    rw [MeasureTheory.integral_prod_symm ind3D hG_int]
    exact integral_congr_ae (Filter.Eventually.of_forall hslice1D_val)
  have hG_right_int : Integrable (fun p : ℝ × ℝ => volume.real {z0 : ℝ | (z0, p) ∈ G}) := by
    have h1 : Integrable (fun p : ℝ × ℝ => ∫ z0 : ℝ, ind3D (z0, p)) :=
      hG_int.swap.integral_prod_left
    exact h1.congr (Filter.Eventually.of_forall hslice1D_val)
  let diff2D : ℝ × ℝ → ℝ := fun p =>
    (∑ u0 ∈ U_AP, ind3D ((u0 : ℝ) / A, p)) -
      (A / (P0 : ℝ)) * volume.real {z0 : ℝ | (z0, p) ∈ G}
  have hdiff2D_int : Integrable diff2D :=
    (integrable_finset_sum U_AP (fun u0 _ => (hslice2D ((u0 : ℝ) / A)).1)).sub
      (hG_right_int.const_mul _)
  have hdiff2D_integral : (∫ p : ℝ × ℝ, diff2D p) =
      (∑ u0 ∈ U_AP, volume.real {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G}) -
        (A / (P0 : ℝ)) * volume.real G := by
    dsimp [diff2D]
    rw [integral_sub
        (integrable_finset_sum U_AP (fun u0 _ => (hslice2D ((u0 : ℝ) / A)).1))
        (hG_right_int.const_mul _),
      integral_finset_sum U_AP (fun u0 _ => (hslice2D ((u0 : ℝ) / A)).1),
      integral_const_mul, hG_fubini]
    congr 1
    exact Finset.sum_congr rfl fun u0 _ => (hslice2D ((u0 : ℝ) / A)).2
  have hdiff2D_supp : ∀ p : ℝ × ℝ, p ∉ Box2D → diff2D p = 0 := fun p hp => by
    dsimp [diff2D]
    have hsum0 : ∑ u0 ∈ U_AP, ind3D ((u0 : ℝ) / A, p) = 0 :=
      Finset.sum_eq_zero fun u0 _ => Set.indicator_of_notMem
        (fun hmem => hp (hG_sub hmem).2) _
    have hempty : {z0 : ℝ | (z0, p) ∈ G} = ∅ := by
      ext z0; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hmem; exact hp (hG_sub hmem).2
    rw [hsum0, hempty]; simp [Measure.real]
  have hdiff2D_bound : ∀ p ∈ Box2D, |diff2D p| ≤ 3000 := fun ⟨z1, z2⟩ _ => by
    dsimp [diff2D]
    set S_z0 : Set ℝ := {z0 : ℝ | (z0, (z1, z2)) ∈ G}
    obtain ⟨hsub0, hdec0⟩ :=
      decompOrdConnected_cone3DGood_z0 k d posSign hW1 hT2_1 z1 z2
    have hsum_card : ∑ u0 ∈ U_AP, ind3D ((u0 : ℝ) / A, (z1, z2)) =
        (#((Finset.Icc 1 U).filter
          (fun u0 : ℤ => (u0 : ZMod P0) = R0 ∧ (u0 : ℝ) / A ∈ S_z0)) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      dsimp [U_AP]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u0 _ => ?_
      dsimp [ind3D, S_z0]
      by_cases h1 : (u0 : ZMod P0) = R0 <;> by_cases h2 : ((u0 : ℝ) / A, (z1, z2)) ∈ G <;>
        simp [h1, h2]
    rw [hsum_card]
    refine decompOrdConnected_ap_pos_approx hP0 R0 hA_pos hW_pos.le hdec0 hsub0
      (Finset.Icc 1 U) fun u0 hu0 => ?_
    have hz0_pos : 0 < (u0 : ℝ) / A := hu0.1.1
    have hu0_pos : 1 ≤ u0 := by
      have : (0 : ℝ) < (u0 : ℝ) := (div_pos_iff_of_pos_right hA_pos).mp hz0_pos
      have hz : (0 : ℤ) < u0 := by exact_mod_cast this
      omega
    have hu0_hi : u0 ≤ U :=
      Int.le_floor.mpr (by linarith [(div_le_iff₀ hA_pos).mp (hsub0 hu0).2])
    exact Finset.mem_Icc.mpr ⟨hu0_pos, hu0_hi⟩
  have hraw := abs_integral_le_of_support_subset hBox2D_meas hBox2D_fin hdiff2D_int
    (by norm_num : (0 : ℝ) ≤ 3000) hdiff2D_supp hdiff2D_bound
  rw [hdiff2D_integral, hBox2D_real] at hraw
  linarith

/-! ### Milestone 3C: Congruence Factorization (`M₀'` & `Q_rad`), Local Counts, and 3-Axis Sieve -/

private lemma zmod_ringHom_eq {N : ℕ} [NeZero N] {R : Type*} [NonAssocSemiring R]
    (f g : ZMod N →+* R) (x : ZMod N) : f x = g x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]

/-- Mod-`Q` congruence predicate encoding `Lu ∣ u₀`, `L₁ ∣ s₁`, `L₂ ∣ s₂`,
`K₀ ∣ w₁ s₂ + w₂ s₁`, and `K₀ ∣ s₁² - d u₀² w₁²` without dependent divisibility parameters. -/
def isSmallTripleMod (d w1 w2 : ℤ) (Lu L1 L2 K0 Q : ℕ)
    (t : ZMod Q × ZMod Q × ZMod Q) : Prop :=
  let πu := ZMod.castHom (Nat.gcd_dvd_right Lu Q) (ZMod (Nat.gcd Lu Q))
  let π1 := ZMod.castHom (Nat.gcd_dvd_right L1 Q) (ZMod (Nat.gcd L1 Q))
  let π2 := ZMod.castHom (Nat.gcd_dvd_right L2 Q) (ZMod (Nat.gcd L2 Q))
  let πK := ZMod.castHom (Nat.gcd_dvd_right K0 Q) (ZMod (Nat.gcd K0 Q))
  πu t.1 = 0 ∧
  π1 t.2.1 = 0 ∧
  π2 t.2.2 = 0 ∧
  (w1 : ZMod (Nat.gcd K0 Q)) * πK t.2.2 + (w2 : ZMod (Nat.gcd K0 Q)) * πK t.2.1 = 0 ∧
  (πK t.2.1) ^ 2 - (d : ZMod (Nat.gcd K0 Q)) * (πK t.1) ^ 2 * (w1 : ZMod (Nat.gcd K0 Q)) ^ 2 = 0

/-- Finite set of admissible residue triples in `(ZMod Q)³` when `Q ≥ 1`. -/
def smallTripleFinset (d w1 w2 : ℤ) (Lu L1 L2 K0 Q : ℕ) :
    Finset (ZMod Q × ZMod Q × ZMod Q) :=
  if hQ : Q = 0 then ∅ else
    let _ : NeZero Q := ⟨hQ⟩
    Finset.univ.filter (isSmallTripleMod d w1 w2 Lu L1 L2 K0 Q)

/-- Fiber of admissible `(r₁, r₂) ∈ (ZMod Q)²` above a fixed `ru ∈ ZMod Q`. -/
def smallPairFinset (d w1 w2 : ℤ) (Lu L1 L2 K0 Q : ℕ) (ru : ZMod Q) :
    Finset (ZMod Q × ZMod Q) :=
  if hQ : Q = 0 then ∅ else
    let _ : NeZero Q := ⟨hQ⟩
    Finset.univ.filter fun p : ZMod Q × ZMod Q =>
      isSmallTripleMod d w1 w2 Lu L1 L2 K0 Q (ru, p.1, p.2)

private def zmodCongr {a b : ℕ} (h : a = b) : ZMod a ≃+* ZMod b := by
  subst h; exact RingEquiv.refl _

private lemma card_filter_prod3_ringEquiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [NonAssocSemiring α] [NonAssocSemiring β] [NonAssocSemiring γ]
    (e : α ≃+* β × γ) (Pα : α × α × α → Prop) (Pβ : β × β × β → Prop) (Pγ : γ × γ × γ → Prop)
    {dpα : DecidablePred Pα} {dpβ : DecidablePred Pβ} {dpγ : DecidablePred Pγ}
    (hiff : ∀ t : α × α × α,
      Pα t ↔ Pβ ((e t.1).1, (e t.2.1).1, (e t.2.2).1) ∧
             Pγ ((e t.1).2, (e t.2.1).2, (e t.2.2).2)) :
    #(@Finset.filter _ Pα dpα Finset.univ) =
      #(@Finset.filter _ Pβ dpβ Finset.univ) * #(@Finset.filter _ Pγ dpγ Finset.univ) := by
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun t _ => (((e t.1).1, (e t.2.1).1, (e t.2.2).1),
                 ((e t.1).2, (e t.2.1).2, (e t.2.2).2))) ?_ ?_ ?_
  · intro t ht
    have hcond := (hiff t).mp (@Finset.mem_filter _ Pα dpα Finset.univ t |>.mp ht).2
    exact Finset.mem_product.mpr
      ⟨(@Finset.mem_filter _ Pβ dpβ Finset.univ _).mpr ⟨Finset.mem_univ _, hcond.1⟩,
       (@Finset.mem_filter _ Pγ dpγ Finset.univ _).mpr ⟨Finset.mem_univ _, hcond.2⟩⟩
  · intro ⟨u, s1, s2⟩ _ ⟨u', s1', s2'⟩ _ heq
    rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨hm_eq, hn_eq⟩
    injection hm_eq with hu1 h12_1
    injection h12_1 with hs1_1 hs2_1
    injection hn_eq with hu2 h12_2
    injection h12_2 with hs1_2 hs2_2
    have hu_eq : u = u' := e.injective (Prod.ext hu1 hu2)
    have hs1_eq : s1 = s1' := e.injective (Prod.ext hs1_1 hs1_2)
    have hs2_eq : s2 = s2' := e.injective (Prod.ext hs2_1 hs2_2)
    subst hu_eq; subst hs1_eq; subst hs2_eq; rfl
  · rintro ⟨⟨um, s1m, s2m⟩, ⟨un, s1n, s2n⟩⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hpm, hpn⟩
    set u := e.symm (um, un)
    set s1 := e.symm (s1m, s1n)
    set s2 := e.symm (s2m, s2n)
    have heu : e u = (um, un) := e.apply_symm_apply _
    have hes1 : e s1 = (s1m, s1n) := e.apply_symm_apply _
    have hes2 : e s2 = (s2m, s2n) := e.apply_symm_apply _
    refine ⟨(u, s1, s2), (@Finset.mem_filter _ Pα dpα Finset.univ _).mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · apply (hiff (u, s1, s2)).mpr
      dsimp only; rw [heu, hes1, hes2]
      exact ⟨(@Finset.mem_filter _ Pβ dpβ Finset.univ _ |>.mp hpm).2,
             (@Finset.mem_filter _ Pγ dpγ Finset.univ _ |>.mp hpn).2⟩
    · dsimp only; rw [heu, hes1, hes2]

private lemma sum_card_smallPairFinset (d w1 w2 : ℤ) (Lu L1 L2 K0 : ℕ)
    {Q : ℕ} [NeZero Q] :
    ∑ ru : ZMod Q, #(smallPairFinset d w1 w2 Lu L1 L2 K0 Q ru) =
      #(smallTripleFinset d w1 w2 Lu L1 L2 K0 Q) := by
  have hQ0 : Q ≠ 0 := NeZero.ne Q
  rw [← Finset.card_sigma]
  unfold smallTripleFinset smallPairFinset
  simp only [dif_neg hQ0]
  refine Finset.card_bij (fun x _ => (x.1, x.2.1, x.2.2)) ?_ ?_ ?_
  · rintro ⟨ru, r1, r2⟩ hx
    rw [Finset.mem_sigma] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx.2).2⟩
  · rintro ⟨ru, r1, r2⟩ _ ⟨ru', r1', r2'⟩ _ heq
    injection heq with h1 h23
    injection h23 with h2 h3
    subst h1; subst h2; subst h3; rfl
  · rintro ⟨ru, r1, r2⟩ ht
    refine ⟨⟨ru, (r1, r2)⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩⟩

private lemma gcd_mul_of_coprime_right (L : ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    Nat.gcd L (m * n) = Nat.gcd L m * Nat.gcd L n ∧
      Nat.Coprime (Nat.gcd L m) (Nat.gcd L n) := by
  have hcop_g : Nat.Coprime (Nat.gcd L m) (Nat.gcd L n) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right L m)).coprime_dvd_right (Nat.gcd_dvd_right L n)
  refine ⟨Nat.dvd_antisymm ?_ ?_, hcop_g⟩
  · set g := Nat.gcd L (m * n)
    have h1 : g ∣ Nat.gcd g m * n := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_right g n) (Nat.gcd_dvd_right L (m * n))
    have h2 : g ∣ Nat.gcd g m * Nat.gcd g n := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (dvd_mul_left g (Nat.gcd g m)) h1
    exact dvd_trans h2 (mul_dvd_mul
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left g m) (Nat.gcd_dvd_left L (m * n))) (Nat.gcd_dvd_right g m))
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left g n) (Nat.gcd_dvd_left L (m * n))) (Nat.gcd_dvd_right g n)))
  · exact hcop_g.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) n))
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) m))

private lemma card_smallTripleFinset_one (d w1 w2 : ℤ) (Lu L1 L2 K0 : ℕ) :
    #(smallTripleFinset d w1 w2 Lu L1 L2 K0 1) = 1 := by
  unfold smallTripleFinset
  rw [dif_neg one_ne_zero]
  have hall : ∀ t : ZMod 1 × ZMod 1 × ZMod 1,
      isSmallTripleMod d w1 w2 Lu L1 L2 K0 1 t := fun t => by
    unfold isSmallTripleMod
    have h1 : ∀ L : ℕ, Nat.gcd L 1 = 1 := Nat.gcd_one_right
    have : Subsingleton (ZMod (Nat.gcd Lu 1)) := by rw [h1]; infer_instance
    have : Subsingleton (ZMod (Nat.gcd L1 1)) := by rw [h1]; infer_instance
    have : Subsingleton (ZMod (Nat.gcd L2 1)) := by rw [h1]; infer_instance
    have : Subsingleton (ZMod (Nat.gcd K0 1)) := by rw [h1]; infer_instance
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hfilt : (Finset.univ.filter (isSmallTripleMod d w1 w2 Lu L1 L2 K0 1)) = Finset.univ :=
    Finset.filter_true_of_mem (fun t _ => hall t)
  rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card 1]

private lemma castHom_gcd_crt (L : ℕ) {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : Nat.Coprime m n) :
    ∃ eG : ZMod (Nat.gcd L (m * n)) ≃+* ZMod (Nat.gcd L m) × ZMod (Nat.gcd L n),
      ∀ x : ZMod (m * n),
        eG (ZMod.castHom (Nat.gcd_dvd_right L (m * n)) (ZMod (Nat.gcd L (m * n))) x) =
          (ZMod.castHom (Nat.gcd_dvd_right L m) (ZMod (Nat.gcd L m))
              ((ZMod.chineseRemainder hcop x).1),
           ZMod.castHom (Nat.gcd_dvd_right L n) (ZMod (Nat.gcd L n))
              ((ZMod.chineseRemainder hcop x).2)) := by
  obtain ⟨hEq, hcop_g⟩ := gcd_mul_of_coprime_right L hcop
  let eG : ZMod (Nat.gcd L (m * n)) ≃+* ZMod (Nat.gcd L m) × ZMod (Nat.gcd L n) :=
    (zmodCongr hEq).trans (ZMod.chineseRemainder hcop_g)
  refine ⟨eG, fun x => ?_⟩
  let f1 : ZMod (m * n) →+* ZMod (Nat.gcd L m) × ZMod (Nat.gcd L n) :=
    eG.toRingHom.comp (ZMod.castHom (Nat.gcd_dvd_right L (m * n)) _)
  let πm : ZMod (m * n) →+* ZMod (Nat.gcd L m) :=
    (ZMod.castHom (Nat.gcd_dvd_right L m) _).comp
      ((RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom)
  let πn : ZMod (m * n) →+* ZMod (Nat.gcd L n) :=
    (ZMod.castHom (Nat.gcd_dvd_right L n) _).comp
      ((RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom)
  exact zmod_ringHom_eq f1 (RingHom.prod πm πn) x

private lemma and5_comm_iff {A1 A2 B1 B2 C1 C2 D1 D2 E1 E2 : Prop} :
    ((A1 ∧ A2) ∧ (B1 ∧ B2) ∧ (C1 ∧ C2) ∧ (D1 ∧ D2) ∧ (E1 ∧ E2)) ↔
      ((A1 ∧ B1 ∧ C1 ∧ D1 ∧ E1) ∧ (A2 ∧ B2 ∧ C2 ∧ D2 ∧ E2)) := by
  tauto

private lemma card_smallTripleFinset_mul (d w1 w2 : ℤ) (Lu L1 L2 K0 : ℕ)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    #(smallTripleFinset d w1 w2 Lu L1 L2 K0 (m * n)) =
      #(smallTripleFinset d w1 w2 Lu L1 L2 K0 m) *
        #(smallTripleFinset d w1 w2 Lu L1 L2 K0 n) := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  let _ : NeZero m := ⟨hm0⟩
  let _ : NeZero n := ⟨hn0⟩
  let _ : NeZero (m * n) := ⟨hmn0⟩
  let eQ := ZMod.chineseRemainder hcop
  obtain ⟨eGu, hGu⟩ := castHom_gcd_crt Lu hcop
  obtain ⟨eG1, hG1⟩ := castHom_gcd_crt L1 hcop
  obtain ⟨eG2, hG2⟩ := castHom_gcd_crt L2 hcop
  obtain ⟨eGK, hGK⟩ := castHom_gcd_crt K0 hcop
  have hiff : ∀ t : ZMod (m * n) × ZMod (m * n) × ZMod (m * n),
      isSmallTripleMod d w1 w2 Lu L1 L2 K0 (m * n) t ↔
        isSmallTripleMod d w1 w2 Lu L1 L2 K0 m ((eQ t.1).1, (eQ t.2.1).1, (eQ t.2.2).1) ∧
        isSmallTripleMod d w1 w2 Lu L1 L2 K0 n ((eQ t.1).2, (eQ t.2.1).2, (eQ t.2.2).2) := by
    intro ⟨u, s1, s2⟩
    unfold isSmallTripleMod
    dsimp only
    have hu : ZMod.castHom (Nat.gcd_dvd_right Lu (m * n)) (ZMod (Nat.gcd Lu (m * n))) u = 0 ↔
        ZMod.castHom (Nat.gcd_dvd_right Lu m) (ZMod (Nat.gcd Lu m)) (eQ u).1 = 0 ∧
        ZMod.castHom (Nat.gcd_dvd_right Lu n) (ZMod (Nat.gcd Lu n)) (eQ u).2 = 0 := by
      rw [← map_eq_zero_iff eGu eGu.injective, hGu u, Prod.mk_eq_zero]
    have h1 : ZMod.castHom (Nat.gcd_dvd_right L1 (m * n)) (ZMod (Nat.gcd L1 (m * n))) s1 = 0 ↔
        ZMod.castHom (Nat.gcd_dvd_right L1 m) (ZMod (Nat.gcd L1 m)) (eQ s1).1 = 0 ∧
        ZMod.castHom (Nat.gcd_dvd_right L1 n) (ZMod (Nat.gcd L1 n)) (eQ s1).2 = 0 := by
      rw [← map_eq_zero_iff eG1 eG1.injective, hG1 s1, Prod.mk_eq_zero]
    have h2 : ZMod.castHom (Nat.gcd_dvd_right L2 (m * n)) (ZMod (Nat.gcd L2 (m * n))) s2 = 0 ↔
        ZMod.castHom (Nat.gcd_dvd_right L2 m) (ZMod (Nat.gcd L2 m)) (eQ s2).1 = 0 ∧
        ZMod.castHom (Nat.gcd_dvd_right L2 n) (ZMod (Nat.gcd L2 n)) (eQ s2).2 = 0 := by
      rw [← map_eq_zero_iff eG2 eG2.injective, hG2 s2, Prod.mk_eq_zero]
    set πK := ZMod.castHom (Nat.gcd_dvd_right K0 (m * n)) (ZMod (Nat.gcd K0 (m * n)))
    set πKm := ZMod.castHom (Nat.gcd_dvd_right K0 m) (ZMod (Nat.gcd K0 m))
    set πKn := ZMod.castHom (Nat.gcd_dvd_right K0 n) (ZMod (Nat.gcd K0 n))
    have hK_lin : (w1 : ZMod (Nat.gcd K0 (m * n))) * πK s2 +
          (w2 : ZMod (Nat.gcd K0 (m * n))) * πK s1 = 0 ↔
        (w1 : ZMod (Nat.gcd K0 m)) * πKm (eQ s2).1 + (w2 : ZMod (Nat.gcd K0 m)) * πKm (eQ s1).1 = 0 ∧
        (w1 : ZMod (Nat.gcd K0 n)) * πKn (eQ s2).2 + (w2 : ZMod (Nat.gcd K0 n)) * πKn (eQ s1).2 = 0 := by
      rw [← map_eq_zero_iff eGK eGK.injective]
      simp only [map_add, map_mul, map_intCast, hGK]
      exact Prod.ext_iff
    have hK_sq : (πK s1) ^ 2 - (d : ZMod (Nat.gcd K0 (m * n))) * (πK u) ^ 2 *
          (w1 : ZMod (Nat.gcd K0 (m * n))) ^ 2 = 0 ↔
        (πKm (eQ s1).1) ^ 2 - (d : ZMod (Nat.gcd K0 m)) * (πKm (eQ u).1) ^ 2 *
          (w1 : ZMod (Nat.gcd K0 m)) ^ 2 = 0 ∧
        (πKn (eQ s1).2) ^ 2 - (d : ZMod (Nat.gcd K0 n)) * (πKn (eQ u).2) ^ 2 *
          (w1 : ZMod (Nat.gcd K0 n)) ^ 2 = 0 := by
      rw [← map_eq_zero_iff eGK eGK.injective]
      simp only [map_sub, map_mul, map_pow, map_intCast, hGK]
      exact Prod.ext_iff
    rw [hu, h1, h2, hK_lin, hK_sq]
    exact and5_comm_iff
  unfold smallTripleFinset
  simp only [dif_neg hmn0, dif_neg hm0, dif_neg hn0]
  have hiff_gen : ∃ e : ZMod (m * n) ≃+* ZMod m × ZMod n,
      ∀ t : ZMod (m * n) × ZMod (m * n) × ZMod (m * n),
        isSmallTripleMod d w1 w2 Lu L1 L2 K0 (m * n) t ↔
          isSmallTripleMod d w1 w2 Lu L1 L2 K0 m ((e t.1).1, (e t.2.1).1, (e t.2.2).1) ∧
          isSmallTripleMod d w1 w2 Lu L1 L2 K0 n ((e t.1).2, (e t.2.1).2, (e t.2.2).2) :=
    ⟨eQ, hiff⟩
  rcases hiff_gen with ⟨e, he⟩
  exact card_filter_prod3_ringEquiv e
    (isSmallTripleMod d w1 w2 Lu L1 L2 K0 (m * n))
    (isSmallTripleMod d w1 w2 Lu L1 L2 K0 m)
    (isSmallTripleMod d w1 w2 Lu L1 L2 K0 n)
    he

/-- Closed-form local prime count at `p` for `smallTripleFinset`. -/
def localPrimeCount (d : ℤ) (Lu L1 L2 K0 p : ℕ) : ℕ :=
  if p ∣ K0 then
    if p ∣ Lu then 1 else 1 + (p - 1) * nuMod d p
  else
    (if p ∣ Lu then 1 else p) *
    (if p ∣ L1 then 1 else p) *
    (if p ∣ L2 then 1 else p)

private lemma card_smallTripleFinset_prime (d w1 w2 : ℤ) (Lu L1 L2 K0 : ℕ)
    {p : ℕ} (hp : p.Prime)
    (hK_w1 : ¬ (p ∣ K0 ∧ p ∣ w1.natAbs))
    (hK_w2 : ¬ (p ∣ K0 ∧ p ∣ w2.natAbs))
    (hLu_12 : p ∣ K0 → (p ∣ Lu ↔ p ∣ L1 ∨ p ∣ L2)) :
    #(smallTripleFinset d w1 w2 Lu L1 L2 K0 p) = localPrimeCount d Lu L1 L2 K0 p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hcast_zero_iff : ∀ (L : ℕ) (x : ZMod p),
      ZMod.castHom (Nat.gcd_dvd_right L p) (ZMod (Nat.gcd L p)) x = 0 ↔
        (p ∣ L → x = 0) := fun L x => by
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right L p) with hg1 | hgp
    · have hnot : ¬ (p ∣ L) := fun h =>
        hp.ne_one (Nat.dvd_one.mp (hg1 ▸ Nat.dvd_gcd h (dvd_refl p)))
      have : Subsingleton (ZMod (Nat.gcd L p)) := by rw [hg1]; infer_instance
      exact ⟨fun _ hpL => (hnot hpL).elim, fun _ => Subsingleton.elim _ _⟩
    · have hpL : p ∣ L := hgp ▸ Nat.gcd_dvd_left L p
      let e : ZMod (Nat.gcd L p) ≃+* ZMod p := zmodCongr hgp
      have hhom : ∀ y : ZMod p,
          e (ZMod.castHom (Nat.gcd_dvd_right L p) (ZMod (Nat.gcd L p)) y) = y := fun y =>
        zmod_ringHom_eq
          (e.toRingHom.comp (ZMod.castHom (Nat.gcd_dvd_right L p) _))
          (RingHom.id (ZMod p)) y
      rw [← map_eq_zero_iff e e.injective, hhom x]
      exact ⟨fun hx _ => hx, fun h => h hpL⟩
  unfold smallTripleFinset localPrimeCount
  rw [dif_neg hp.ne_zero]
  by_cases hpK : p ∣ K0
  · rw [if_pos hpK]
    have hgK : Nat.gcd K0 p = p := Nat.dvd_antisymm (Nat.gcd_dvd_right K0 p) (Nat.dvd_gcd hpK (dvd_refl p))
    let eK : ZMod (Nat.gcd K0 p) ≃+* ZMod p := zmodCongr hgK
    have hπK : ∀ y : ZMod p,
        eK (ZMod.castHom (Nat.gcd_dvd_right K0 p) (ZMod (Nat.gcd K0 p)) y) = y := fun y =>
      zmod_ringHom_eq
        (eK.toRingHom.comp (ZMod.castHom (Nat.gcd_dvd_right K0 p) _))
        (RingHom.id (ZMod p)) y
    have hw1_ne : (w1 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ w1 := (ZMod.intCast_zmod_eq_zero_iff_dvd w1 p).mp h0
      exact hK_w1 ⟨hpK, Int.ofNat_dvd_left.mp hdvd⟩
    have hw2_ne : (w2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ w2 := (ZMod.intCast_zmod_eq_zero_iff_dvd w2 p).mp h0
      exact hK_w2 ⟨hpK, Int.ofNat_dvd_left.mp hdvd⟩
    have hmem_K : ∀ t : ZMod p × ZMod p × ZMod p,
        isSmallTripleMod d w1 w2 Lu L1 L2 K0 p t ↔
          (p ∣ Lu → t.1 = 0) ∧ (p ∣ L1 → t.2.1 = 0) ∧ (p ∣ L2 → t.2.2 = 0) ∧
          (w1 : ZMod p) * t.2.2 + (w2 : ZMod p) * t.2.1 = 0 ∧
          t.2.1 ^ 2 - (d : ZMod p) * t.1 ^ 2 * (w1 : ZMod p) ^ 2 = 0 := fun t => by
      unfold isSmallTripleMod; dsimp only
      rw [hcast_zero_iff Lu t.1, hcast_zero_iff L1 t.2.1, hcast_zero_iff L2 t.2.2]
      have hlin : (w1 : ZMod (Nat.gcd K0 p)) *
            ZMod.castHom (Nat.gcd_dvd_right K0 p) _ t.2.2 +
            (w2 : ZMod (Nat.gcd K0 p)) *
            ZMod.castHom (Nat.gcd_dvd_right K0 p) _ t.2.1 = 0 ↔
          (w1 : ZMod p) * t.2.2 + (w2 : ZMod p) * t.2.1 = 0 := by
        rw [← map_eq_zero_iff eK eK.injective]
        simp only [map_add, map_mul, map_intCast, hπK]
      have hsq : (ZMod.castHom (Nat.gcd_dvd_right K0 p) _ t.2.1) ^ 2 -
            (d : ZMod (Nat.gcd K0 p)) * (ZMod.castHom (Nat.gcd_dvd_right K0 p) _ t.1) ^ 2 *
            (w1 : ZMod (Nat.gcd K0 p)) ^ 2 = 0 ↔
          t.2.1 ^ 2 - (d : ZMod p) * t.1 ^ 2 * (w1 : ZMod p) ^ 2 = 0 := by
        rw [← map_eq_zero_iff eK eK.injective]
        simp only [map_sub, map_mul, map_pow, map_intCast, hπK]
      rw [hlin, hsq]
    by_cases hpLu : p ∣ Lu
    · rw [if_pos hpLu]
      have hsingleton : (Finset.univ.filter (isSmallTripleMod d w1 w2 Lu L1 L2 K0 p)) =
          {(0, 0, 0)} := by
        ext ⟨u, s1, s2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_K,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hu, hs1, hs2, hlin, _⟩
          have hu0 : u = 0 := hu hpLu
          rcases (hLu_12 hpK).mp hpLu with hp1 | hp2
          · have h10 : s1 = 0 := hs1 hp1
            rw [h10, mul_zero, add_zero] at hlin
            exact ⟨hu0, h10, (mul_eq_zero.mp hlin).resolve_left hw1_ne⟩
          · have h20 : s2 = 0 := hs2 hp2
            rw [h20, mul_zero, zero_add] at hlin
            exact ⟨hu0, (mul_eq_zero.mp hlin).resolve_left hw2_ne, h20⟩
        · rintro ⟨rfl, rfl, rfl⟩
          simp
      rw [hsingleton, Finset.card_singleton]
    · rw [if_neg hpLu]
      have hnp1 : ¬ (p ∣ L1) := fun h => hpLu ((hLu_12 hpK).mpr (Or.inl h))
      have hnp2 : ¬ (p ∣ L2) := fun h => hpLu ((hLu_12 hpK).mpr (Or.inr h))
      set S := Finset.univ.filter (isSmallTripleMod d w1 w2 Lu L1 L2 K0 p)
      set S0 := S.filter (fun t => t.1 = 0)
      set Snz := S.filter (fun t => t.1 ≠ 0)
      have hpart : S = S0 ∪ Snz := by
        ext t; simp only [S0, Snz, Finset.mem_union, Finset.mem_filter]
        by_cases h : t.1 = 0 <;> simp [h]
      have hdisj : Disjoint S0 Snz := by
        rw [Finset.disjoint_left]; intro t h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hS0 : S0 = {(0, 0, 0)} := by
        ext ⟨u, s1, s2⟩
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, hmem_K,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, _, _, hlin, hsq⟩, rfl⟩
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, zero_mul, sub_zero, sq_eq_zero_iff] at hsq
          rw [hsq, mul_zero, add_zero] at hlin
          exact ⟨rfl, hsq, (mul_eq_zero.mp hlin).resolve_left hw1_ne⟩
        · rintro ⟨rfl, rfl, rfl⟩
          simp [hpLu, hnp1, hnp2]
      set Roots := (Finset.univ : Finset (ZMod p)).filter (fun ρ => ρ ^ 2 = (d : ZMod p))
      have hRoots_card : #Roots = nuMod d p := by
        unfold nuMod; rw [dif_neg hp.ne_zero]
      set Unz := (Finset.univ : Finset (ZMod p)).filter (fun u => u ≠ 0)
      have hUnz_card : #Unz = p - 1 := by
        have huniv : (Finset.univ : Finset (ZMod p)) = insert 0 Unz := by
          ext u; simp [Unz]; tauto
        have h0_not : (0 : ZMod p) ∉ Unz := by simp [Unz]
        have hcard := congr_arg Finset.card huniv
        rw [Finset.card_univ, ZMod.card p, Finset.card_insert_of_notMem h0_not] at hcard
        omega
      have hSnz_card : #Snz = (p - 1) * nuMod d p := by
        rw [← hUnz_card, ← hRoots_card, ← Finset.card_product]
        symm
        refine Finset.card_bij
          (fun x _ => (x.1, x.2 * x.1 * (w1 : ZMod p),
            -(w1 : ZMod p)⁻¹ * (w2 : ZMod p) * (x.2 * x.1 * (w1 : ZMod p)))) ?_ ?_ ?_
        · rintro ⟨u, ρ⟩ hx
          rcases Finset.mem_product.mp hx with ⟨hu_mem, hρ_mem⟩
          have hu_ne : u ≠ 0 := (Finset.mem_filter.mp hu_mem).2
          have hρ_sq : ρ ^ 2 = (d : ZMod p) := (Finset.mem_filter.mp hρ_mem).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu_ne⟩
          rw [hmem_K]
          refine ⟨fun h => (hpLu h).elim, fun h => (hnp1 h).elim, fun h => (hnp2 h).elim, ?_, ?_⟩
          · dsimp only
            have : (w1 : ZMod p) * (-(w1 : ZMod p)⁻¹ * (w2 : ZMod p) * (ρ * u * (w1 : ZMod p))) =
                -((w1 : ZMod p) * (w1 : ZMod p)⁻¹) * ((w2 : ZMod p) * (ρ * u * (w1 : ZMod p))) := by
              ring
            rw [this, mul_inv_cancel₀ hw1_ne]; ring
          · dsimp only
            calc (ρ * u * (w1 : ZMod p)) ^ 2 - (d : ZMod p) * u ^ 2 * (w1 : ZMod p) ^ 2
                = (ρ ^ 2 - (d : ZMod p)) * u ^ 2 * (w1 : ZMod p) ^ 2 := by ring
              _ = 0 := by rw [hρ_sq, sub_self, zero_mul, zero_mul]
        · rintro ⟨u1, ρ1⟩ hx1 ⟨u2, ρ2⟩ _ heq
          have hu1_ne : u1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hx1).1).2
          injection heq with hu_eq hrest
          injection hrest with hs1_eq _
          subst hu_eq
          have hcancel : u1 * (w1 : ZMod p) ≠ 0 := mul_ne_zero hu1_ne hw1_ne
          have hρ_eq : ρ1 = ρ2 := mul_right_cancel₀ hcancel (by simpa [mul_assoc] using hs1_eq)
          subst hρ_eq; rfl
        · rintro ⟨u, s1, s2⟩ ht
          rcases Finset.mem_filter.mp ht with ⟨htS, hu_ne⟩
          rcases (hmem_K (u, s1, s2)).mp (Finset.mem_filter.mp htS).2 with
            ⟨_, _, _, hlin, hsq⟩
          dsimp only at hu_ne hlin hsq
          set ρ : ZMod p := s1 * (u * (w1 : ZMod p))⁻¹
          have huw1_ne : u * (w1 : ZMod p) ≠ 0 := mul_ne_zero hu_ne hw1_ne
          have hs1_eq : ρ * u * (w1 : ZMod p) = s1 := by
            dsimp [ρ]; rw [mul_assoc ρ u (w1 : ZMod p), inv_mul_cancel_right₀ huw1_ne]
          have hρ_sq : ρ ^ 2 = (d : ZMod p) := by
            have h1 : (ρ * (u * (w1 : ZMod p))) ^ 2 = (d : ZMod p) * (u * (w1 : ZMod p)) ^ 2 := by
              have : ρ * (u * (w1 : ZMod p)) = s1 := by rw [← mul_assoc, hs1_eq]
              rw [this]; linear_combination hsq
            rw [mul_pow] at h1
            exact mul_right_cancel₀ (pow_ne_zero 2 huw1_ne) h1
          have hs2_eq : -(w1 : ZMod p)⁻¹ * (w2 : ZMod p) * s1 = s2 := by
            have hmul : (w1 : ZMod p) * s2 = -((w2 : ZMod p) * s1) := by
              linear_combination hlin
            calc -(w1 : ZMod p)⁻¹ * (w2 : ZMod p) * s1
                = (w1 : ZMod p)⁻¹ * (-((w2 : ZMod p) * s1)) := by ring
              _ = (w1 : ZMod p)⁻¹ * ((w1 : ZMod p) * s2) := by rw [← hmul]
              _ = s2 := inv_mul_cancel_left₀ hw1_ne s2
          refine ⟨(u, ρ), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_ne⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ_sq⟩⟩, ?_⟩
          dsimp only; rw [hs1_eq, hs2_eq]
      change #S = _
      rw [hpart, Finset.card_union_of_disjoint hdisj, hS0, Finset.card_singleton, hSnz_card]
  · rw [if_neg hpK]
    have hgK1 : Nat.gcd K0 p = 1 := by
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right K0 p) with h1 | hgp
      · exact h1
      · exact (hpK (hgp ▸ Nat.gcd_dvd_left K0 p)).elim
    haveI : Subsingleton (ZMod (Nat.gcd K0 p)) := by rw [hgK1]; infer_instance
    let Fu : Finset (ZMod p) := Finset.univ.filter (fun u => p ∣ Lu → u = 0)
    let F1 : Finset (ZMod p) := Finset.univ.filter (fun s1 => p ∣ L1 → s1 = 0)
    let F2 : Finset (ZMod p) := Finset.univ.filter (fun s2 => p ∣ L2 → s2 = 0)
    have hcard_F : ∀ (L : ℕ),
        #(Finset.univ.filter (fun x : ZMod p => p ∣ L → x = 0)) = if p ∣ L then 1 else p :=
      fun L => by
        by_cases hpL : p ∣ L
        · rw [if_pos hpL]
          have : (Finset.univ.filter (fun x : ZMod p => p ∣ L → x = 0)) = {0} := by
            ext x; simp [hpL]
          rw [this, Finset.card_singleton]
        · rw [if_neg hpL]
          have : (Finset.univ.filter (fun x : ZMod p => p ∣ L → x = 0)) = Finset.univ := by
            ext x; simp [hpL]
          rw [this, Finset.card_univ, ZMod.card p]
    have hprod_eq : (Finset.univ.filter (isSmallTripleMod d w1 w2 Lu L1 L2 K0 p)) =
        Fu ×ˢ (F1 ×ˢ F2) := by
      ext ⟨u, s1, s2⟩
      simp only [Fu, F1, F2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, isSmallTripleMod, hcast_zero_iff]
      exact ⟨fun ⟨h1, h2, h3, _, _⟩ => ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    rw [hprod_eq, Finset.card_product, Finset.card_product,
      hcard_F Lu, hcard_F L1, hcard_F L2, mul_assoc]
private lemma coprime_div_of_squarefree {k d : ℕ} (hk : Squarefree k) (hd : d ∣ k) :
    Nat.Coprime d (k / d) := by
  obtain ⟨q, hq⟩ := hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => hk.ne_zero (by rw [hq, h0, zero_mul])
  have hdiv : k / d = q := by rw [hq, Nat.mul_div_cancel_left q hd_pos]
  rw [hdiv]
  refine Nat.coprime_of_dvd' fun p hp hpd hpq => ?_
  have hsq : p * p ∣ k := by
    rw [hq]; exact mul_dvd_mul hpd hpq
  exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp hk p hp) hsq)

private lemma prod_primeFactors_eq_of_squarefree {Q : ℕ} (hQ : Squarefree Q) :
    ∏ p ∈ Q.primeFactors, p = Q := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    have hQ0 : Q ≠ 0 := hQ.ne_zero
    by_cases hQ1 : Q = 1
    · subst hQ1; simp
    · set p := Q.minFac
      have hp : p.Prime := Nat.minFac_prime hQ1
      have hp_dvd : p ∣ Q := Nat.minFac_dvd Q
      set m := Q / p
      have hpm : p * m = Q := Nat.mul_div_cancel' hp_dvd
      have hm_sf : Squarefree m := hQ.squarefree_of_dvd ⟨p, by linarith [hpm]⟩
      have hm_lt : m < Q := Nat.div_lt_self (Nat.pos_of_ne_zero hQ0) hp.one_lt
      have hcop : Nat.Coprime p m := coprime_div_of_squarefree hQ hp_dvd
      have hpf : Q.primeFactors = insert p m.primeFactors := by
        rw [← hpm, Nat.primeFactors_mul hp.ne_zero hm_sf.ne_zero, hp.primeFactors]
        ext q; simp
      have hp_not_m : p ∉ m.primeFactors := fun hmem =>
        hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p)
          (Nat.dvd_of_mem_primeFactors hmem)))
      rw [hpf, Finset.prod_insert hp_not_m, ih m hm_lt hm_sf, hpm]

private lemma card_smallTripleFinset_prod_primes (d w1 w2 : ℤ) (Lu L1 L2 K0 : ℕ)
    (S : Finset ℕ) (hS_prime : ∀ p ∈ S, p.Prime)
    (hK_w1 : ∀ p ∈ S, ¬ (p ∣ K0 ∧ p ∣ w1.natAbs))
    (hK_w2 : ∀ p ∈ S, ¬ (p ∣ K0 ∧ p ∣ w2.natAbs))
    (hLu_12 : ∀ p ∈ S, p ∣ K0 → (p ∣ Lu ↔ p ∣ L1 ∨ p ∣ L2)) :
    #(smallTripleFinset d w1 w2 Lu L1 L2 K0 (∏ p ∈ S, p)) =
      ∏ p ∈ S, localPrimeCount d Lu L1 L2 K0 p := by
  induction S using Finset.cons_induction with
  | empty =>
    simp [card_smallTripleFinset_one]
  | cons p S hp_not ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hp : p.Prime := hS_prime p (Finset.mem_cons_self p S)
    have hS_pr : ∀ q ∈ S, q.Prime := fun q hq => hS_prime q (Finset.mem_cons.mpr (Or.inr hq))
    have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (hp.coprime_iff_not_dvd).mpr fun hdvd =>
          hp_not (((Nat.prime_dvd_prime_iff_eq hp (hS_pr q hq)).mp hdvd) ▸ hq)
    have hprod_pos : 1 ≤ ∏ q ∈ S, q :=
      Finset.prod_pos fun q hq => (hS_pr q hq).pos
    rw [card_smallTripleFinset_mul d w1 w2 Lu L1 L2 K0 hp.pos hprod_pos hcop,
      card_smallTripleFinset_prime d w1 w2 Lu L1 L2 K0 hp
        (hK_w1 p (Finset.mem_cons_self p S))
        (hK_w2 p (Finset.mem_cons_self p S))
        (hLu_12 p (Finset.mem_cons_self p S)),
      ih hS_pr
        (fun q hq => hK_w1 q (Finset.mem_cons.mpr (Or.inr hq)))
        (fun q hq => hK_w2 q (Finset.mem_cons.mpr (Or.inr hq)))
        (fun q hq => hLu_12 q (Finset.mem_cons.mpr (Or.inr hq)))]

/-- Auxiliary parameters `(k₀₁, k₀₂, g_k, K₀, M₀', L_u, L₁, L₂, Q_rad)` attached to `(w₁, w₂, M₀)`
and `(k₀, a₁, a₂)`. -/
def qRadOf (w1 w2 M0 k0 a1 a2 : ℕ) : ℕ :=
  let k01 := Nat.gcd k0 w1
  let k02 := Nat.gcd k0 w2
  let gk := Nat.gcd k0 M0
  let K0 := k0 / (k01 * k02 * gk)
  let Lu := Nat.lcm a1 a2
  let L1 := Nat.lcm a1 k01
  let L2 := Nat.lcm a2 k02
  Nat.lcm K0 (Nat.lcm Lu (Nat.lcm L1 L2))

/-- Closed-form cardinality of `smallTripleFinset` on `Q_rad`, depending only on `(w₁, w₂, M₀)` as
natural numbers! -/
def qRadTripleCount (d : ℤ) (w1 w2 M0 k0 a1 a2 : ℕ) : ℕ :=
  let k01 := Nat.gcd k0 w1
  let k02 := Nat.gcd k0 w2
  let gk := Nat.gcd k0 M0
  let K0 := k0 / (k01 * k02 * gk)
  let Lu := Nat.lcm a1 a2
  let L1 := Nat.lcm a1 k01
  let L2 := Nat.lcm a2 k02
  let Q := Nat.lcm K0 (Nat.lcm Lu (Nat.lcm L1 L2))
  ∏ p ∈ Q.primeFactors, localPrimeCount d Lu L1 L2 K0 p

lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hnot_pa2 : ¬ (p * p ∣ a) := Nat.squarefree_iff_prime_squarefree.mp ha p hp
  have hnot_pb2 : ¬ (p * p ∣ b) := Nat.squarefree_iff_prime_squarefree.mp hb p hp
  have hdvd_ab : p * p ∣ a * b := dvd_trans hsq (Nat.lcm_dvd_mul a b)
  have hpa : p ∣ a := by
    by_contra hna
    have hcop : Nat.Coprime (p * p) a :=
      ((hp.coprime_iff_not_dvd.mpr hna).mul_left (hp.coprime_iff_not_dvd.mpr hna))
    exact hnot_pb2 (hcop.dvd_of_dvd_mul_left hdvd_ab)
  have hpb : p ∣ b := by
    by_contra hnb
    have hcop : Nat.Coprime (p * p) b :=
      ((hp.coprime_iff_not_dvd.mpr hnb).mul_left (hp.coprime_iff_not_dvd.mpr hnb))
    exact hnot_pa2 (hcop.dvd_of_dvd_mul_right hdvd_ab)
  obtain ⟨a', rfl⟩ := hpa
  obtain ⟨b', rfl⟩ := hpb
  have hna' : ¬ (p ∣ a') := fun ⟨k, hk⟩ => hnot_pa2 ⟨k, by rw [hk]; ring⟩
  have hnb' : ¬ (p ∣ b') := fun ⟨k, hk⟩ => hnot_pb2 ⟨k, by rw [hk]; ring⟩
  have hcube : (p * p) * p ∣ (p * p) * (a' * b') := by
    have h1 : p * (p * p) ∣ Nat.gcd (p * a') (p * b') * Nat.lcm (p * a') (p * b') :=
      mul_dvd_mul (Nat.dvd_gcd (dvd_mul_right p a') (dvd_mul_right p b')) hsq
    rw [Nat.gcd_mul_lcm] at h1
    convert h1 using 1 <;> ring
  have hp_ab' : p ∣ a' * b' :=
    (Nat.mul_dvd_mul_iff_left (Nat.mul_pos hp.pos hp.pos)).mp hcube
  rcases hp.dvd_mul.mp hp_ab' with h1 | h2
  · exact hna' h1
  · exact hnb' h2

lemma dvd_lcm_iff_prime {p a b : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    exact hp.dvd_mul.mp (dvd_trans h (Nat.lcm_dvd_mul a b))
  · rintro (ha | hb)
    · exact dvd_trans ha (Nat.dvd_lcm_left a b)
    · exact dvd_trans hb (Nat.dvd_lcm_right a b)

private lemma one_add_pred_mul_two_le_sq {p : ℕ} (hp : 2 ≤ p) :
    1 + (p - 1) * 2 ≤ p ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  rw [sq]
  have : m + 2 - 1 = m + 1 := by omega
  rw [this]
  nlinarith

private lemma qRad_props {d : ℤ} {w1 w2 m0 : ℤ} (hout : IsOuterTriple w1 w2 m0)
    {k0 a1 a2 : ℕ} (hk0_sf : Squarefree k0) (ha1_sf : Squarefree a1) (ha2_sf : Squarefree a2)
    (ha1_M0 : Nat.Coprime a1 m0.natAbs) (ha2_M0 : Nat.Coprime a2 m0.natAbs) :
    let M0 := m0.natAbs
    let k01 := Nat.gcd k0 w1.natAbs
    let k02 := Nat.gcd k0 w2.natAbs
    let gk := Nat.gcd k0 M0
    let K0 := k0 / (k01 * k02 * gk)
    let Lu := Nat.lcm a1 a2
    let L1 := Nat.lcm a1 k01
    let L2 := Nat.lcm a2 k02
    let Q := qRadOf w1.natAbs w2.natAbs M0 k0 a1 a2
    k01 * k02 * gk * K0 = k0 ∧
    1 ≤ M0 * gk ∧
    1 ≤ Q ∧
    Q ≤ k0 * a1 * a2 ∧
    Squarefree Q ∧
    Nat.Coprime K0 w1.natAbs ∧
    Nat.Coprime K0 w2.natAbs ∧
    Nat.Coprime K0 M0 ∧
    Nat.Coprime Q M0 ∧
    Nat.Coprime Q (M0 * gk) ∧
    #(smallTripleFinset d w1 w2 Lu L1 L2 K0 Q) =
      qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 ∧
    qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 ≤ Q ^ 2 := by
  rcases hout with ⟨hw1, hw2, hm0, hw12, hm0_w12⟩
  set M0 := m0.natAbs
  have hM0_pos : 1 ≤ M0 := Int.natAbs_pos.mpr hm0
  have hm0_w1 : Nat.Coprime M0 w1.natAbs := by
    rw [Int.natAbs_mul] at hm0_w12
    exact hm0_w12.coprime_dvd_right (Nat.dvd_mul_right _ _)
  have hm0_w2 : Nat.Coprime M0 w2.natAbs := by
    rw [Int.natAbs_mul] at hm0_w12
    exact hm0_w12.coprime_dvd_right (Nat.dvd_mul_left _ _)
  set k01 := Nat.gcd k0 w1.natAbs
  set k02 := Nat.gcd k0 w2.natAbs
  set gk := Nat.gcd k0 M0
  have hk12_cop : Nat.Coprime k01 k02 :=
    (hw12.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
  have hk1g_cop : Nat.Coprime k01 gk :=
    (hm0_w1.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
  have hk2g_cop : Nat.Coprime k02 gk :=
    (hm0_w2.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
  have hprod_dvd : k01 * k02 * gk ∣ k0 := by
    have h12 : k01 * k02 ∣ k0 :=
      hk12_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    exact (hk1g_cop.mul_left hk2g_cop).mul_dvd_of_dvd_of_dvd h12 (Nat.gcd_dvd_left _ _)
  set K0 := k0 / (k01 * k02 * gk)
  have hk0_fac : k01 * k02 * gk * K0 = k0 := Nat.mul_div_cancel' hprod_dvd
  have hK0_dvd : K0 ∣ k0 := ⟨k01 * k02 * gk, by linarith [hk0_fac]⟩
  have hcop_D_K0 : Nat.Coprime (k01 * k02 * gk) K0 :=
    coprime_div_of_squarefree hk0_sf hprod_dvd
  have hK0_sf : Squarefree K0 := hk0_sf.squarefree_of_dvd hK0_dvd
  have hk01_sf : Squarefree k01 := hk0_sf.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have hk02_sf : Squarefree k02 := hk0_sf.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have hgk_pos : 1 ≤ gk := Nat.pos_of_ne_zero fun h0 =>
    hk0_sf.ne_zero ((Nat.gcd_eq_zero_iff.mp h0).1)
  have hM0'_pos : 1 ≤ M0 * gk := Nat.mul_pos hM0_pos hgk_pos
  have hK0_w1 : Nat.Coprime K0 w1.natAbs := by
    refine Nat.coprime_of_dvd' fun p _ hpK hpw1 => ?_
    have hpk01 : p ∣ k01 := Nat.dvd_gcd (dvd_trans hpK hK0_dvd) hpw1
    have hpD : p ∣ k01 * k02 * gk :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpk01 k02) gk
    exact hcop_D_K0.gcd_eq_one ▸ Nat.dvd_gcd hpD hpK
  have hK0_w2 : Nat.Coprime K0 w2.natAbs := by
    refine Nat.coprime_of_dvd' fun p _ hpK hpw2 => ?_
    have hpk02 : p ∣ k02 := Nat.dvd_gcd (dvd_trans hpK hK0_dvd) hpw2
    have hpD : p ∣ k01 * k02 * gk :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpk02 k01) gk
    exact hcop_D_K0.gcd_eq_one ▸ Nat.dvd_gcd hpD hpK
  have hK0_M0 : Nat.Coprime K0 M0 := by
    refine Nat.coprime_of_dvd' fun p _ hpK hpM0 => ?_
    have hpgk : p ∣ gk := Nat.dvd_gcd (dvd_trans hpK hK0_dvd) hpM0
    have hpD : p ∣ k01 * k02 * gk := dvd_mul_of_dvd_right hpgk _
    exact hcop_D_K0.gcd_eq_one ▸ Nat.dvd_gcd hpD hpK
  set Lu := Nat.lcm a1 a2
  set L1 := Nat.lcm a1 k01
  set L2 := Nat.lcm a2 k02
  set Q := qRadOf w1.natAbs w2.natAbs M0 k0 a1 a2
  have hQ_def : Q = Nat.lcm K0 (Nat.lcm Lu (Nat.lcm L1 L2)) := rfl
  have hLu_sf : Squarefree Lu := squarefree_lcm ha1_sf ha2_sf
  have hL1_sf : Squarefree L1 := squarefree_lcm ha1_sf hk01_sf
  have hL2_sf : Squarefree L2 := squarefree_lcm ha2_sf hk02_sf
  have hQ_sf : Squarefree Q := by
    rw [hQ_def]
    exact squarefree_lcm hK0_sf (squarefree_lcm hLu_sf (squarefree_lcm hL1_sf hL2_sf))
  have hQ_pos : 1 ≤ Q := Nat.pos_of_ne_zero hQ_sf.ne_zero
  have hQ_dvd_prod : Q ∣ k0 * a1 * a2 := by
    rw [hQ_def]
    have hk01_k0 : k01 ∣ k0 := Nat.gcd_dvd_left _ _
    have hk02_k0 : k02 ∣ k0 := Nat.gcd_dvd_left _ _
    have hLu_d : Lu ∣ k0 * a1 * a2 :=
      Nat.lcm_dvd (dvd_mul_of_dvd_left (dvd_mul_left a1 k0) a2)
        (dvd_mul_left a2 (k0 * a1))
    -- Because L1 = lcm(a1, k01) and gcd(a1, k01) could be > 1, lcm(a1, k01) ∣ k0 * a1!
    have hL1_d : L1 ∣ k0 * a1 * a2 :=
      dvd_mul_of_dvd_left
        (Nat.lcm_dvd (dvd_mul_left a1 k0) (dvd_trans hk01_k0 (dvd_mul_right k0 a1))) a2
    have hL2_d : L2 ∣ k0 * a1 * a2 :=
      Nat.lcm_dvd (dvd_mul_left a2 (k0 * a1))
        (dvd_mul_of_dvd_left (dvd_trans hk02_k0 (dvd_mul_right k0 a1)) a2)
    have hK0_d : K0 ∣ k0 * a1 * a2 :=
      dvd_mul_of_dvd_left (dvd_trans hK0_dvd (dvd_mul_right k0 a1)) a2
    exact Nat.lcm_dvd hK0_d (Nat.lcm_dvd hLu_d (Nat.lcm_dvd hL1_d hL2_d))
  have hprod_pos : 0 < k0 * a1 * a2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hk0_sf.ne_zero)
      (Nat.pos_of_ne_zero ha1_sf.ne_zero)) (Nat.pos_of_ne_zero ha2_sf.ne_zero)
  have hQ_le : Q ≤ k0 * a1 * a2 := Nat.le_of_dvd hprod_pos hQ_dvd_prod
  have hcop_lcm : ∀ {x y z : ℕ}, Nat.Coprime x z → Nat.Coprime y z →
      Nat.Coprime (Nat.lcm x y) z := fun hx hy =>
    (hx.mul_left hy).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
  have hQ_M0 : Nat.Coprime Q M0 := by
    rw [hQ_def]
    have hLu_M0 : Nat.Coprime Lu M0 := hcop_lcm ha1_M0 ha2_M0
    have hk01_M0 : Nat.Coprime k01 M0 := hm0_w1.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
    have hk02_M0 : Nat.Coprime k02 M0 := hm0_w2.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
    have hL1_M0 : Nat.Coprime L1 M0 := hcop_lcm ha1_M0 hk01_M0
    have hL2_M0 : Nat.Coprime L2 M0 := hcop_lcm ha2_M0 hk02_M0
    exact hcop_lcm hK0_M0 (hcop_lcm hLu_M0 (hcop_lcm hL1_M0 hL2_M0))
  have hQ_M0' : Nat.Coprime Q (M0 * gk) :=
    hQ_M0.mul_right (hQ_M0.coprime_dvd_right (Nat.gcd_dvd_right k0 M0))
  have hcard_Q : #(smallTripleFinset d w1 w2 Lu L1 L2 K0 Q) =
      qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 := by
    unfold qRadTripleCount
    change #(smallTripleFinset d w1 w2 Lu L1 L2 K0 Q) =
      ∏ p ∈ Q.primeFactors, localPrimeCount d Lu L1 L2 K0 p
    conv_lhs => rw [← prod_primeFactors_eq_of_squarefree hQ_sf]
    refine card_smallTripleFinset_prod_primes d w1 w2 Lu L1 L2 K0 Q.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p hp ⟨hpK, hpw1⟩ =>
        (Nat.prime_of_mem_primeFactors hp).ne_one
          (Nat.dvd_one.mp (hK0_w1.gcd_eq_one ▸ Nat.dvd_gcd hpK hpw1)))
      (fun p hp ⟨hpK, hpw2⟩ =>
        (Nat.prime_of_mem_primeFactors hp).ne_one
          (Nat.dvd_one.mp (hK0_w2.gcd_eq_one ▸ Nat.dvd_gcd hpK hpw2)))
      (fun p hp hpK => ?_)
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hnp_k01 : ¬ (p ∣ k01) := fun hk1 =>
      hpr.ne_one (Nat.dvd_one.mp
        (hK0_w1.gcd_eq_one ▸ Nat.dvd_gcd hpK (dvd_trans hk1 (Nat.gcd_dvd_right _ _))))
    have hnp_k02 : ¬ (p ∣ k02) := fun hk2 =>
      hpr.ne_one (Nat.dvd_one.mp
        (hK0_w2.gcd_eq_one ▸ Nat.dvd_gcd hpK (dvd_trans hk2 (Nat.gcd_dvd_right _ _))))
    dsimp [Lu, L1, L2]
    rw [dvd_lcm_iff_prime hpr, dvd_lcm_iff_prime hpr, dvd_lcm_iff_prime hpr]
    tauto
  have hle_Q2 : qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 ≤ Q ^ 2 := by
    have hQ2_prod : Q ^ 2 = ∏ p ∈ Q.primeFactors, p ^ 2 := by
      conv_lhs => rw [← prod_primeFactors_eq_of_squarefree hQ_sf]
      rw [Finset.prod_pow]
    rw [hQ2_prod]
    unfold qRadTripleCount
    change (∏ p ∈ Q.primeFactors, localPrimeCount d Lu L1 L2 K0 p) ≤
      ∏ p ∈ Q.primeFactors, p ^ 2
    refine prod_le_prod fun p hp => ?_
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ge2 : 2 ≤ p := hpr.two_le
    have hp_dvd_Q : p ∣ Q := Nat.dvd_of_mem_primeFactors hp
    unfold localPrimeCount
    by_cases hpK : p ∣ K0
    · rw [if_pos hpK]
      by_cases hpLu : p ∣ Lu
      · rw [if_pos hpLu]
        exact Nat.one_le_pow 2 p (by omega)
      · rw [if_neg hpLu]
        have hnu : nuMod d p ≤ 2 := nuMod_prime_le_two d hpr
        have h1 : 1 + (p - 1) * nuMod d p ≤ 1 + (p - 1) * 2 :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (p - 1) hnu) 1
        exact le_trans h1 (one_add_pred_mul_two_le_sq hp_ge2)
    · rw [if_neg hpK]
      have h123 : p ∣ Lu ∨ p ∣ L1 ∨ p ∣ L2 := by
        have hq1 := (dvd_lcm_iff_prime hpr).mp (hQ_def ▸ hp_dvd_Q)
        rcases hq1.resolve_left hpK |> (dvd_lcm_iff_prime hpr).mp with hLu | h12
        · exact Or.inl hLu
        · exact Or.inr ((dvd_lcm_iff_prime hpr).mp h12)
      have hle_p : ∀ P : Prop, [Decidable P] → (if P then 1 else p) ≤ p := fun P _ => by
        split_ifs <;> omega
      rcases h123 with h1 | h2 | h3
      · rw [if_pos h1, one_mul]
        calc (if p ∣ L1 then 1 else p) * (if p ∣ L2 then 1 else p) ≤ p * p :=
              Nat.mul_le_mul (hle_p _) (hle_p _)
          _ = p ^ 2 := (sq p).symm
      · rw [if_pos h2, mul_one]
        calc (if p ∣ Lu then 1 else p) * (if p ∣ L2 then 1 else p) ≤ p * p :=
              Nat.mul_le_mul (hle_p _) (hle_p _)
          _ = p ^ 2 := (sq p).symm
      · rw [if_pos h3, mul_one]
        calc (if p ∣ Lu then 1 else p) * (if p ∣ L1 then 1 else p) ≤ p * p :=
              Nat.mul_le_mul (hle_p _) (hle_p _)
          _ = p ^ 2 := (sq p).symm
  exact ⟨hk0_fac, hM0'_pos, hQ_pos, hQ_le, hQ_sf, hK0_w1, hK0_w2, hK0_M0,
    hQ_M0, hQ_M0', hcard_Q, hle_Q2⟩

private lemma card_modM0_solutions_eq_nuMod (d : ℤ) {w1 w2 u0 : ℤ} {M : ℕ}
    [NeZero M] (hw1_pos : 0 < w1) (hu0_pos : 0 < u0)
    (hw1_M : Nat.Coprime w1.natAbs M) (hu0_M : Nat.Coprime u0.natAbs M) :
    #((Finset.univ : Finset (ZMod M × ZMod M)).filter fun p =>
      (w1 : ZMod M) * p.2 + (w2 : ZMod M) * p.1 = 0 ∧
      p.1 ^ 2 = (d : ZMod M) * (u0 : ZMod M) ^ 2 * (w1 : ZMod M) ^ 2) = nuMod d M := by
  have hM0 : M ≠ 0 := NeZero.ne M
  have hw1_cast : (w1 : ZMod M) = (w1.natAbs : ZMod M) := by
    have : w1 = (w1.natAbs : ℤ) := (Int.natAbs_of_nonneg hw1_pos.le).symm
    conv_lhs => rw [this]
    exact Int.cast_natCast _
  have hu0_cast : (u0 : ZMod M) = (u0.natAbs : ZMod M) := by
    have : u0 = (u0.natAbs : ℤ) := (Int.natAbs_of_nonneg hu0_pos.le).symm
    conv_lhs => rw [this]
    exact Int.cast_natCast _
  have hw1_u : IsUnit (w1 : ZMod M) := by
    rw [hw1_cast]; exact (ZMod.isUnit_iff_coprime w1.natAbs M).mpr hw1_M
  have hu0_u : IsUnit (u0 : ZMod M) := by
    rw [hu0_cast]; exact (ZMod.isUnit_iff_coprime u0.natAbs M).mpr hu0_M
  let w1u : (ZMod M)ˣ := hw1_u.unit
  let uw1 : (ZMod M)ˣ := (hu0_u.mul hw1_u).unit
  have hw1u_val : (↑w1u : ZMod M) = (w1 : ZMod M) := IsUnit.unit_spec hw1_u
  have huw1_val : (↑uw1 : ZMod M) = (u0 : ZMod M) * (w1 : ZMod M) :=
    IsUnit.unit_spec (hu0_u.mul hw1_u)
  have hw1_inv : (w1 : ZMod M) * (↑w1u⁻¹ : ZMod M) = 1 := by
    rw [← hw1u_val]; exact Units.mul_inv w1u
  have hw1_inv_l : (↑w1u⁻¹ : ZMod M) * (w1 : ZMod M) = 1 := by
    rw [mul_comm, hw1_inv]
  have huw1_inv : ((u0 : ZMod M) * (w1 : ZMod M)) * (↑uw1⁻¹ : ZMod M) = 1 := by
    rw [← huw1_val]; exact Units.mul_inv uw1
  unfold nuMod
  rw [dif_neg hM0]
  symm
  refine Finset.card_bij
    (fun ρ _ => (ρ * ((u0 : ZMod M) * (w1 : ZMod M)),
      -((↑w1u⁻¹ : ZMod M) * (w2 : ZMod M) * (ρ * ((u0 : ZMod M) * (w1 : ZMod M)))))) ?_ ?_ ?_
  · intro ρ hρ
    have hρ_sq : ρ ^ 2 = (d : ZMod M) := (Finset.mem_filter.mp hρ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · dsimp only
      have : (w1 : ZMod M) *
          (-((↑w1u⁻¹ : ZMod M) * (w2 : ZMod M) * (ρ * ((u0 : ZMod M) * (w1 : ZMod M))))) =
          -((w1 : ZMod M) * (↑w1u⁻¹ : ZMod M)) *
            ((w2 : ZMod M) * (ρ * ((u0 : ZMod M) * (w1 : ZMod M)))) := by ring
      rw [this, hw1_inv]; ring
    · dsimp only
      calc (ρ * ((u0 : ZMod M) * (w1 : ZMod M))) ^ 2
          = ρ ^ 2 * (u0 : ZMod M) ^ 2 * (w1 : ZMod M) ^ 2 := by ring
        _ = (d : ZMod M) * (u0 : ZMod M) ^ 2 * (w1 : ZMod M) ^ 2 := by rw [hρ_sq]
  · intro ρ1 _ ρ2 _ heq
    have h1 := (Prod.mk.injEq _ _ _ _ |>.mp heq).1
    calc ρ1 = ρ1 * (((u0 : ZMod M) * (w1 : ZMod M)) * (↑uw1⁻¹ : ZMod M)) := by
          rw [huw1_inv, mul_one]
      _ = (ρ1 * ((u0 : ZMod M) * (w1 : ZMod M))) * (↑uw1⁻¹ : ZMod M) := by ring
      _ = (ρ2 * ((u0 : ZMod M) * (w1 : ZMod M))) * (↑uw1⁻¹ : ZMod M) := by rw [h1]
      _ = ρ2 * (((u0 : ZMod M) * (w1 : ZMod M)) * (↑uw1⁻¹ : ZMod M)) := by ring
      _ = ρ2 := by rw [huw1_inv, mul_one]
  · rintro ⟨r1, r2⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hlin, hsq⟩
    dsimp only at hlin hsq
    set ρ : ZMod M := r1 * (↑uw1⁻¹ : ZMod M)
    have hr1_eq : ρ * ((u0 : ZMod M) * (w1 : ZMod M)) = r1 := by
      dsimp [ρ]
      calc r1 * (↑uw1⁻¹ : ZMod M) * ((u0 : ZMod M) * (w1 : ZMod M))
          = r1 * (((u0 : ZMod M) * (w1 : ZMod M)) * (↑uw1⁻¹ : ZMod M)) := by ring
        _ = r1 := by rw [huw1_inv, mul_one]
    have hρ_sq : ρ ^ 2 = (d : ZMod M) := by
      calc ρ ^ 2 = r1 ^ 2 * (↑uw1⁻¹ : ZMod M) ^ 2 := by dsimp [ρ]; ring
        _ = ((d : ZMod M) * (u0 : ZMod M) ^ 2 * (w1 : ZMod M) ^ 2) * (↑uw1⁻¹ : ZMod M) ^ 2 := by
            rw [hsq]
        _ = (d : ZMod M) * (((u0 : ZMod M) * (w1 : ZMod M)) * (↑uw1⁻¹ : ZMod M)) ^ 2 := by ring
        _ = (d : ZMod M) := by rw [huw1_inv, one_pow, mul_one]
    have hr2_eq : -((↑w1u⁻¹ : ZMod M) * (w2 : ZMod M) * r1) = r2 := by
      have hmul : (w1 : ZMod M) * r2 = -((w2 : ZMod M) * r1) := by linear_combination hlin
      calc -((↑w1u⁻¹ : ZMod M) * (w2 : ZMod M) * r1)
          = (↑w1u⁻¹ : ZMod M) * (-((w2 : ZMod M) * r1)) := by ring
        _ = (↑w1u⁻¹ : ZMod M) * ((w1 : ZMod M) * r2) := by rw [← hmul]
        _ = ((↑w1u⁻¹ : ZMod M) * (w1 : ZMod M)) * r2 := by ring
        _ = r2 := by rw [hw1_inv_l, one_mul]
    refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ_sq⟩, ?_⟩
    rw [hr1_eq, hr2_eq]

private lemma baseFiberDiv_eq_empty_of_not_coprime {d : ℤ} {B : ℝ} {k : Fin 3}
    {w1 w2 m0 : ℤ} {k0 a1 a2 : ℕ}
    (hnot : ¬ (Nat.Coprime a1 m0.natAbs ∧ Nat.Coprime a2 m0.natAbs)) :
    baseFiberDiv d B k w1 w2 m0 k0 a1 a2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ⟨u0, s1, s2⟩ hp
  unfold baseFiberDiv baseFiber at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨⟨_, _, _, _, hu0_m0⟩, _, ha1_gcd, ha2_gcd⟩
  have ha1_u0 : a1 ∣ u0.natAbs := dvd_trans ha1_gcd (Nat.gcd_dvd_right _ _)
  have ha2_u0 : a2 ∣ u0.natAbs := dvd_trans ha2_gcd (Nat.gcd_dvd_right _ _)
  exact hnot ⟨hu0_m0.coprime_dvd_left ha1_u0, hu0_m0.coprime_dvd_left ha2_u0⟩

private lemma mem_baseFiberDiv_iff_mod {d : ℤ} {B : ℝ} {k : Fin 3}
    {w1 w2 m0 : ℤ} (hout : IsOuterTriple w1 w2 m0)
    {k0 a1 a2 : ℕ} (hk0_sf : Squarefree k0) (ha1_sf : Squarefree a1) (ha2_sf : Squarefree a2)
    (ha1_M0 : Nat.Coprime a1 m0.natAbs) (ha2_M0 : Nat.Coprime a2 m0.natAbs)
    (u0 s1 s2 : ℤ) :
    let M0 := m0.natAbs
    let k01 := Nat.gcd k0 w1.natAbs
    let k02 := Nat.gcd k0 w2.natAbs
    let gk := Nat.gcd k0 M0
    let K0 := k0 / (k01 * k02 * gk)
    let M0' := M0 * gk
    let Lu := Nat.lcm a1 a2
    let L1 := Nat.lcm a1 k01
    let L2 := Nat.lcm a2 k02
    let Q := qRadOf w1.natAbs w2.natAbs M0 k0 a1 a2
    (u0, s1, s2) ∈ baseFiberDiv d B k w1 w2 m0 k0 a1 a2 ↔
      (u0, s1, s2) ∈ innerSearchBox B w1 w2 m0 ∧
      toCone3D B w1 w2 m0 u0 s1 s2 ∈
        Cone3DGood k d (decide (0 < m0)) (cuspW B) (sliverT2 B) ∧
      Nat.Coprime u0.natAbs M0 ∧
      ((w1 : ZMod M0') * (s2 : ZMod M0') + (w2 : ZMod M0') * (s1 : ZMod M0') = 0 ∧
        (s1 : ZMod M0') ^ 2 = (d : ZMod M0') * (u0 : ZMod M0') ^ 2 * (w1 : ZMod M0') ^ 2) ∧
      isSmallTripleMod d w1 w2 Lu L1 L2 K0 Q
        ((u0 : ZMod Q), (s1 : ZMod Q), (s2 : ZMod Q)) := by
  obtain ⟨hk0_fac, hM0'_pos, hQ_pos, _, _, hK0_w1, hK0_w2, hK0_M0, _, _, _, _⟩ :=
    qRad_props (d := d) hout hk0_sf ha1_sf ha2_sf ha1_M0 ha2_M0
  rcases hout with ⟨hw1, hw2, hm0, hw12, hm0_w12⟩
  set M0 := m0.natAbs
  have hm0_w1 : Nat.Coprime M0 w1.natAbs := by
    rw [Int.natAbs_mul] at hm0_w12
    exact hm0_w12.coprime_dvd_right (Nat.dvd_mul_right _ _)
  have hm0_w2 : Nat.Coprime M0 w2.natAbs := by
    rw [Int.natAbs_mul] at hm0_w12
    exact hm0_w12.coprime_dvd_right (Nat.dvd_mul_left _ _)
  set k01 := Nat.gcd k0 w1.natAbs
  set k02 := Nat.gcd k0 w2.natAbs
  set gk := Nat.gcd k0 M0
  set K0 := k0 / (k01 * k02 * gk)
  set M0' := M0 * gk
  set Lu := Nat.lcm a1 a2
  set L1 := Nat.lcm a1 k01
  set L2 := Nat.lcm a2 k02
  set Q := qRadOf w1.natAbs w2.natAbs M0 k0 a1 a2
  have hQ_def : Q = Nat.lcm K0 (Nat.lcm Lu (Nat.lcm L1 L2)) := rfl
  let _ : NeZero M0' := ⟨by omega⟩
  let _ : NeZero Q := ⟨by omega⟩
  have hLu_Q : Nat.gcd Lu Q = Lu :=
    Nat.gcd_eq_left (by rw [hQ_def]; exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
  have hL1_Q : Nat.gcd L1 Q = L1 :=
    Nat.gcd_eq_left (by
      rw [hQ_def]
      exact dvd_trans (Nat.dvd_lcm_left _ _)
        (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)))
  have hL2_Q : Nat.gcd L2 Q = L2 :=
    Nat.gcd_eq_left (by
      rw [hQ_def]
      exact dvd_trans (Nat.dvd_lcm_right _ _)
        (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)))
  have hK0_Q : Nat.gcd K0 Q = K0 :=
    Nat.gcd_eq_left (by rw [hQ_def]; exact Nat.dvd_lcm_left _ _)
  -- Helper: castHom (gcd_dvd_right L Q) (u : ZMod Q) = 0 ↔ (L : ℤ) ∣ u when gcd L Q = L
  have hcast_dvd : ∀ {L : ℕ} (hLQ : Nat.gcd L Q = L) (z : ℤ),
      ZMod.castHom (Nat.gcd_dvd_right L Q) (ZMod (Nat.gcd L Q)) (z : ZMod Q) = 0 ↔
        (L : ℤ) ∣ z := fun {L} hLQ z => by
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, hLQ]
  have hsmall_iff :
      isSmallTripleMod d w1 w2 Lu L1 L2 K0 Q ((u0 : ZMod Q), (s1 : ZMod Q), (s2 : ZMod Q)) ↔
        (Lu : ℤ) ∣ u0 ∧ (L1 : ℤ) ∣ s1 ∧ (L2 : ℤ) ∣ s2 ∧
        (K0 : ℤ) ∣ (w1 * s2 + w2 * s1) ∧
        (K0 : ℤ) ∣ (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := by
    unfold isSmallTripleMod; dsimp only
    rw [hcast_dvd hLu_Q u0, hcast_dvd hL1_Q s1, hcast_dvd hL2_Q s2]
    have hK_lin : (w1 : ZMod (Nat.gcd K0 Q)) *
          ZMod.castHom (Nat.gcd_dvd_right K0 Q) _ (s2 : ZMod Q) +
          (w2 : ZMod (Nat.gcd K0 Q)) *
          ZMod.castHom (Nat.gcd_dvd_right K0 Q) _ (s1 : ZMod Q) = 0 ↔
        (K0 : ℤ) ∣ (w1 * s2 + w2 * s1) := by
      simp only [map_intCast]
      have : (w1 : ZMod (Nat.gcd K0 Q)) * (s2 : ZMod (Nat.gcd K0 Q)) +
          (w2 : ZMod (Nat.gcd K0 Q)) * (s1 : ZMod (Nat.gcd K0 Q)) =
          ((w1 * s2 + w2 * s1 : ℤ) : ZMod (Nat.gcd K0 Q)) := by push_cast; rfl
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd, hK0_Q]
    have hK_sq : (ZMod.castHom (Nat.gcd_dvd_right K0 Q) _ (s1 : ZMod Q)) ^ 2 -
          (d : ZMod (Nat.gcd K0 Q)) *
          (ZMod.castHom (Nat.gcd_dvd_right K0 Q) _ (u0 : ZMod Q)) ^ 2 *
          (w1 : ZMod (Nat.gcd K0 Q)) ^ 2 = 0 ↔
        (K0 : ℤ) ∣ (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := by
      simp only [map_intCast]
      have : (s1 : ZMod (Nat.gcd K0 Q)) ^ 2 -
          (d : ZMod (Nat.gcd K0 Q)) * (u0 : ZMod (Nat.gcd K0 Q)) ^ 2 *
          (w1 : ZMod (Nat.gcd K0 Q)) ^ 2 =
          ((s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2 : ℤ) : ZMod (Nat.gcd K0 Q)) := by push_cast; rfl
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd, hK0_Q]
    rw [hK_lin, hK_sq]
  have hM0'_iff :
      ((w1 : ZMod M0') * (s2 : ZMod M0') + (w2 : ZMod M0') * (s1 : ZMod M0') = 0 ∧
        (s1 : ZMod M0') ^ 2 = (d : ZMod M0') * (u0 : ZMod M0') ^ 2 * (w1 : ZMod M0') ^ 2) ↔
      (M0' : ℤ) ∣ (w1 * s2 + w2 * s1) ∧ (M0' : ℤ) ∣ (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := by
    have h1 : (w1 : ZMod M0') * (s2 : ZMod M0') + (w2 : ZMod M0') * (s1 : ZMod M0') =
        ((w1 * s2 + w2 * s1 : ℤ) : ZMod M0') := by push_cast; rfl
    have h2 : ((s1 : ZMod M0') ^ 2 = (d : ZMod M0') * (u0 : ZMod M0') ^ 2 * (w1 : ZMod M0') ^ 2) ↔
        (((s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2 : ℤ) : ZMod M0') = 0) := by
      push_cast; exact sub_eq_zero.symm
    rw [h1, h2, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- Algebraic identity relating `s1 * s2 + d * u0^2 * w1 * w2` and `s1^2 - d * u0^2 * w1^2`
  have hcross_ident : w1 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) + w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) =
      s1 * (w1 * s2 + w2 * s1) := by ring
  have hM0_dvd_iff : ∀ z : ℤ, m0 ∣ z ↔ (M0 : ℤ) ∣ z := fun z => by
    dsimp [M0]; rw [Int.natCast_natAbs]; exact (abs_dvd m0 z).symm
  have hM0'_w1 : Nat.Coprime M0' w1.natAbs :=
    hm0_w1.mul_left (hm0_w1.coprime_dvd_left (Nat.gcd_dvd_right k0 M0))
  have hM0'_w2 : Nat.Coprime M0' w2.natAbs :=
    hm0_w2.mul_left (hm0_w2.coprime_dvd_left (Nat.gcd_dvd_right k0 M0))
  unfold baseFiberDiv baseFiber
  simp only [Finset.mem_filter]
  rw [hsmall_iff, hM0'_iff]
  constructor
  · rintro ⟨⟨hbox, hgood, hlin, hsq1, hu0_m0⟩, hk0_gcd, ha1_gcd, ha2_gcd⟩
    obtain ⟨_, hlin_eq, hcross_eq⟩ :=
      cross_dvd_of_lin_and_sq ⟨hw1, hw2, hm0, hw12, hm0_w12⟩ hlin hsq1
    set w0 := innerW0 w1 w2 m0 s1 s2
    set s0 := innerS0 d w1 w2 m0 u0 s1 s2
    have hk0_w0 : (k0 : ℤ) ∣ w0 := Int.ofNat_dvd_left.mpr (dvd_trans hk0_gcd (Nat.gcd_dvd_right _ _))
    have hk0_s0 : (k0 : ℤ) ∣ s0 := Int.ofNat_dvd_left.mpr (dvd_trans hk0_gcd (Nat.gcd_dvd_left _ _))
    have ha1_s1 : (a1 : ℤ) ∣ s1 := Int.ofNat_dvd_left.mpr (dvd_trans ha1_gcd (Nat.gcd_dvd_left _ _))
    have ha1_u0 : (a1 : ℤ) ∣ u0 := Int.ofNat_dvd_left.mpr (dvd_trans ha1_gcd (Nat.gcd_dvd_right _ _))
    have ha2_s2 : (a2 : ℤ) ∣ s2 := Int.ofNat_dvd_left.mpr (dvd_trans ha2_gcd (Nat.gcd_dvd_left _ _))
    have ha2_u0 : (a2 : ℤ) ∣ u0 := Int.ofNat_dvd_left.mpr (dvd_trans ha2_gcd (Nat.gcd_dvd_right _ _))
    have hLu_u0 : (Lu : ℤ) ∣ u0 :=
      Int.ofNat_dvd_left.mpr (Nat.lcm_dvd (Int.ofNat_dvd_left.mp ha1_u0) (Int.ofNat_dvd_left.mp ha2_u0))
    have hk01_s1 : (k01 : ℤ) ∣ s1 := by
      have hk01_w0 : (k01 : ℤ) ∣ m0 * w0 :=
        dvd_mul_of_dvd_right (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left k0 w1.natAbs)) hk0_w0) m0
      rw [← hlin_eq] at hk01_w0
      have hk01_w1 : (k01 : ℤ) ∣ w1 * s2 :=
        dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right k0 w1.natAbs)) s2
      have hk01_w2s1 : (k01 : ℤ) ∣ w2 * s1 := (dvd_add_right hk01_w1).mp hk01_w0
      have hcop12 : Nat.Coprime k01 w2.natAbs := hw12.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact int_dvd_of_nat_coprime (by simpa using hcop12) hk01_w2s1
    have hk02_s2 : (k02 : ℤ) ∣ s2 := by
      have hk02_w0 : (k02 : ℤ) ∣ m0 * w0 :=
        dvd_mul_of_dvd_right (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left k0 w2.natAbs)) hk0_w0) m0
      rw [← hlin_eq] at hk02_w0
      have hk02_w2 : (k02 : ℤ) ∣ w2 * s1 :=
        dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right k0 w2.natAbs)) s1
      have hk02_w1s2 : (k02 : ℤ) ∣ w1 * s2 := (dvd_add_left hk02_w2).mp hk02_w0
      have hcop21 : Nat.Coprime k02 w1.natAbs := hw12.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact int_dvd_of_nat_coprime (by simpa using hcop21) hk02_w1s2
    have hL1_s1 : (L1 : ℤ) ∣ s1 :=
      Int.ofNat_dvd_left.mpr (Nat.lcm_dvd (Int.ofNat_dvd_left.mp ha1_s1) (Int.ofNat_dvd_left.mp hk01_s1))
    have hL2_s2 : (L2 : ℤ) ∣ s2 :=
      Int.ofNat_dvd_left.mpr (Nat.lcm_dvd (Int.ofNat_dvd_left.mp ha2_s2) (Int.ofNat_dvd_left.mp hk02_s2))
    have hgk_w0 : (gk : ℤ) ∣ w0 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left k0 M0)) hk0_w0
    have hgk_s0 : (gk : ℤ) ∣ s0 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left k0 M0)) hk0_s0
    have hM0'_lin : (M0' : ℤ) ∣ (w1 * s2 + w2 * s1) := by
      rw [hlin_eq, show (M0' : ℤ) = (M0 : ℤ) * (gk : ℤ) from Nat.cast_mul M0 gk]
      exact mul_dvd_mul ((hM0_dvd_iff m0).mp (dvd_refl m0)) hgk_w0
    have hM0'_cross : (M0' : ℤ) ∣ (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by
      have : s1 * s2 + d * u0 ^ 2 * w1 * w2 = (-m0) * s0 := by linarith [hcross_eq]
      rw [this, show (M0' : ℤ) = (M0 : ℤ) * (gk : ℤ) from Nat.cast_mul M0 gk]
      exact mul_dvd_mul (dvd_neg.mpr ((hM0_dvd_iff m0).mp (dvd_refl m0))) hgk_s0
    have hM0'_sq : (M0' : ℤ) ∣ (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := by
      have hw2_sq : (M0' : ℤ) ∣ w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := by
        have : w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) =
            s1 * (w1 * s2 + w2 * s1) - w1 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by
          linarith [hcross_ident]
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right hM0'_lin s1) (dvd_mul_of_dvd_right hM0'_cross w1)
      exact int_dvd_of_nat_coprime (by simpa using hM0'_w2) hw2_sq
    have hK0_dvd_k0 : (K0 : ℤ) ∣ (k0 : ℤ) :=
      Int.ofNat_dvd.mpr ⟨k01 * k02 * gk, by linarith [hk0_fac]⟩
    have hK0_lin : (K0 : ℤ) ∣ (w1 * s2 + w2 * s1) := by
      rw [hlin_eq]; exact dvd_mul_of_dvd_right (dvd_trans hK0_dvd_k0 hk0_w0) m0
    have hK0_cross : (K0 : ℤ) ∣ (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by
      have : s1 * s2 + d * u0 ^ 2 * w1 * w2 = (-m0) * s0 := by linarith [hcross_eq]
      rw [this]; exact dvd_mul_of_dvd_right (dvd_trans hK0_dvd_k0 hk0_s0) (-m0)
    have hK0_sq : (K0 : ℤ) ∣ (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := by
      have hw2_sq : (K0 : ℤ) ∣ w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := by
        have : w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) =
            s1 * (w1 * s2 + w2 * s1) - w1 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by
          linarith [hcross_ident]
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right hK0_lin s1) (dvd_mul_of_dvd_right hK0_cross w1)
      exact int_dvd_of_nat_coprime (by simpa using hK0_w2) hw2_sq
    exact ⟨hbox, hgood, hu0_m0, ⟨hM0'_lin, hM0'_sq⟩,
      ⟨hLu_u0, hL1_s1, hL2_s2, hK0_lin, hK0_sq⟩⟩
  · rintro ⟨hbox, hgood, hu0_m0, ⟨hM0'_lin, hM0'_sq⟩,
      ⟨hLu_u0, hL1_s1, hL2_s2, hK0_lin, hK0_sq⟩⟩
    have hM0_M0' : (M0 : ℤ) ∣ (M0' : ℤ) := Int.ofNat_dvd.mpr (dvd_mul_right M0 gk)
    have hlin : m0 ∣ (w1 * s2 + w2 * s1) :=
      (hM0_dvd_iff _).mpr (dvd_trans hM0_M0' hM0'_lin)
    have hsq1 : m0 ∣ (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) :=
      (hM0_dvd_iff _).mpr (dvd_trans hM0_M0' hM0'_sq)
    obtain ⟨_, hlin_eq, hcross_eq⟩ :=
      cross_dvd_of_lin_and_sq ⟨hw1, hw2, hm0, hw12, hm0_w12⟩ hlin hsq1
    set w0 := innerW0 w1 w2 m0 s1 s2
    set s0 := innerS0 d w1 w2 m0 u0 s1 s2
    have ha1_gcd : a1 ∣ Nat.gcd s1.natAbs u0.natAbs :=
      Nat.dvd_gcd
        (dvd_trans (Nat.dvd_lcm_left a1 k01) (Int.ofNat_dvd_left.mp hL1_s1))
        (dvd_trans (Nat.dvd_lcm_left a1 a2) (Int.ofNat_dvd_left.mp hLu_u0))
    have ha2_gcd : a2 ∣ Nat.gcd s2.natAbs u0.natAbs :=
      Nat.dvd_gcd
        (dvd_trans (Nat.dvd_lcm_left a2 k02) (Int.ofNat_dvd_left.mp hL2_s2))
        (dvd_trans (Nat.dvd_lcm_right a1 a2) (Int.ofNat_dvd_left.mp hLu_u0))
    -- Reassemble k0 = k01 * k02 * gk * K0 dividing gcd(|s0|, w0):
    have hk01_s1 : (k01 : ℤ) ∣ s1 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right a1 k01)) hL1_s1
    have hk02_s2 : (k02 : ℤ) ∣ s2 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right a2 k02)) hL2_s2
    have hk01_M0 : Nat.Coprime k01 M0 := hm0_w1.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
    have hk02_M0 : Nat.Coprime k02 M0 := hm0_w2.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
    have hk01_w1 : (k01 : ℤ) ∣ w1 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right k0 w1.natAbs)
    have hk02_w2 : (k02 : ℤ) ∣ w2 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right k0 w2.natAbs)
    have hk01_both : k01 ∣ Nat.gcd s0.natAbs w0.natAbs := by
      have hw : (k01 : ℤ) ∣ m0 * w0 := by
        rw [← hlin_eq]; exact dvd_add (dvd_mul_of_dvd_left hk01_w1 s2) (dvd_mul_of_dvd_right hk01_s1 w2)
      have hs : (k01 : ℤ) ∣ m0 * s0 := by
        have : m0 * s0 = -(s1 * s2 + d * u0 ^ 2 * w1 * w2) := by linarith [hcross_eq]
        rw [this]
        exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hk01_s1 s2)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hk01_w1 _) w2))
      exact Nat.dvd_gcd
        (Int.ofNat_dvd_left.mp (int_dvd_of_nat_coprime (by simpa using hk01_M0) hs))
        (Int.ofNat_dvd_left.mp (int_dvd_of_nat_coprime (by simpa using hk01_M0) hw))
    have hk02_both : k02 ∣ Nat.gcd s0.natAbs w0.natAbs := by
      have hw : (k02 : ℤ) ∣ m0 * w0 := by
        rw [← hlin_eq]; exact dvd_add (dvd_mul_of_dvd_right hk02_s2 w1) (dvd_mul_of_dvd_left hk02_w2 s1)
      have hs : (k02 : ℤ) ∣ m0 * s0 := by
        have : m0 * s0 = -(s1 * s2 + d * u0 ^ 2 * w1 * w2) := by linarith [hcross_eq]
        rw [this]
        exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hk02_s2 s1)
          (dvd_mul_of_dvd_right hk02_w2 _))
      exact Nat.dvd_gcd
        (Int.ofNat_dvd_left.mp (int_dvd_of_nat_coprime (by simpa using hk02_M0) hs))
        (Int.ofNat_dvd_left.mp (int_dvd_of_nat_coprime (by simpa using hk02_M0) hw))
    have hgk_both : gk ∣ Nat.gcd s0.natAbs w0.natAbs := by
      have hM0'_cross : (M0' : ℤ) ∣ (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by
        have hw1_cr : (M0' : ℤ) ∣ w1 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by
          have : w1 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) =
              s1 * (w1 * s2 + w2 * s1) - w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := by
            linarith [hcross_ident]
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_right hM0'_lin s1) (dvd_mul_of_dvd_right hM0'_sq w2)
        exact int_dvd_of_nat_coprime (by simpa using hM0'_w1) hw1_cr
      have hM0_ne : M0 ≠ 0 := Int.natAbs_ne_zero.mpr hm0
      have hgk_w0 : gk ∣ w0.natAbs := by
        have hnat : M0 * gk ∣ M0 * w0.natAbs := by
          rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp (hlin_eq ▸ hM0'_lin)
        exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hM0_ne)).mp hnat
      have hgk_s0 : gk ∣ s0.natAbs := by
        have hms0 : (M0' : ℤ) ∣ m0 * s0 := by
          have : m0 * s0 = -(s1 * s2 + d * u0 ^ 2 * w1 * w2) := by linarith [hcross_eq]
          rw [this]; exact dvd_neg.mpr hM0'_cross
        have hnat : M0 * gk ∣ M0 * s0.natAbs := by
          rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hms0
        exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hM0_ne)).mp hnat
      exact Nat.dvd_gcd hgk_s0 hgk_w0
    have hK0_both : K0 ∣ Nat.gcd s0.natAbs w0.natAbs := by
      have hK0_cross : (K0 : ℤ) ∣ (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by
        have hw1_cr : (K0 : ℤ) ∣ w1 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) := by
          have : w1 * (s1 * s2 + d * u0 ^ 2 * w1 * w2) =
              s1 * (w1 * s2 + w2 * s1) - w2 * (s1 ^ 2 - d * u0 ^ 2 * w1 ^ 2) := by
            linarith [hcross_ident]
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_right hK0_lin s1) (dvd_mul_of_dvd_right hK0_sq w2)
        exact int_dvd_of_nat_coprime (by simpa using hK0_w1) hw1_cr
      have hw : (K0 : ℤ) ∣ m0 * w0 := hlin_eq ▸ hK0_lin
      have hs : (K0 : ℤ) ∣ m0 * s0 := by
        have : m0 * s0 = -(s1 * s2 + d * u0 ^ 2 * w1 * w2) := by linarith [hcross_eq]
        rw [this]; exact dvd_neg.mpr hK0_cross
      exact Nat.dvd_gcd
        (Int.ofNat_dvd_left.mp (int_dvd_of_nat_coprime (by simpa using hK0_M0) hs))
        (Int.ofNat_dvd_left.mp (int_dvd_of_nat_coprime (by simpa using hK0_M0) hw))
    have hk12_cop : Nat.Coprime k01 k02 :=
      (hw12.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hk12g_cop : Nat.Coprime (k01 * k02) gk :=
      (hk01_M0.coprime_dvd_right (Nat.gcd_dvd_right _ _)).mul_left
        (hk02_M0.coprime_dvd_right (Nat.gcd_dvd_right _ _))
    have hD_K0_cop : Nat.Coprime (k01 * k02 * gk) K0 :=
      ((hK0_w1.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).mul_left
        (hK0_w2.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _))).mul_left
        (hK0_M0.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _))
    have hk0_gcd : k0 ∣ Nat.gcd s0.natAbs w0.natAbs := by
      rw [← hk0_fac]
      exact hD_K0_cop.mul_dvd_of_dvd_of_dvd
        (hk12g_cop.mul_dvd_of_dvd_of_dvd
          (hk12_cop.mul_dvd_of_dvd_of_dvd hk01_both hk02_both) hgk_both)
        hK0_both
    exact ⟨⟨hbox, hgood, hlin, hsq1, hu0_m0⟩, hk0_gcd, ha1_gcd, ha2_gcd⟩

private lemma sum_inv_lcm_Icc_le {N1 N2 : ℕ} (hN1 : 1 ≤ N1) (hN2 : 1 ≤ N2) :
    ∑ a1 ∈ Finset.Icc 1 N1, ∑ a2 ∈ Finset.Icc 1 N2,
      (1 : ℝ) / (Nat.lcm a1 a2 : ℝ) ≤
      (Real.log (N1 : ℝ) + 1) ^ 2 * (Real.log (N2 : ℝ) + 1) := by
  rw [← Finset.sum_product']
  let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p =>
    let g := Nat.gcd p.1 p.2
    (g, (p.1 / g, p.2 / g))
  let wt : ℕ × (ℕ × ℕ) → ℝ := fun t =>
    ((1 : ℝ) / (t.1 : ℝ)) * (((1 : ℝ) / (t.2.1 : ℝ)) * ((1 : ℝ) / (t.2.2 : ℝ)))
  set Box3 := Finset.Icc 1 N1 ×ˢ (Finset.Icc 1 N1 ×ˢ Finset.Icc 1 N2)
  have hmaps : ∀ p ∈ Finset.Icc 1 N1 ×ˢ Finset.Icc 1 N2, φ p ∈ Box3 := by
    rintro ⟨a1, a2⟩ hp
    rcases Finset.mem_product.mp hp with ⟨ha1, ha2⟩
    rcases Finset.mem_Icc.mp ha1 with ⟨ha1_lo, ha1_hi⟩
    rcases Finset.mem_Icc.mp ha2 with ⟨ha2_lo, ha2_hi⟩
    set g := Nat.gcd a1 a2
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a1 a2) ha1_lo
    have hg_le : g ≤ N1 := le_trans (Nat.le_of_dvd ha1_lo (Nat.gcd_dvd_left a1 a2)) ha1_hi
    have hq1_pos : 1 ≤ a1 / g := Nat.div_pos (Nat.le_of_dvd ha1_lo (Nat.gcd_dvd_left a1 a2)) hg_pos
    have hq2_pos : 1 ≤ a2 / g := Nat.div_pos (Nat.le_of_dvd ha2_lo (Nat.gcd_dvd_right a1 a2)) hg_pos
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq1_pos, le_trans (Nat.div_le_self a1 g) ha1_hi⟩,
        Finset.mem_Icc.mpr ⟨hq2_pos, le_trans (Nat.div_le_self a2 g) ha2_hi⟩⟩⟩
  have hinj : Set.InjOn φ ((Finset.Icc 1 N1 ×ˢ Finset.Icc 1 N2 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ heq
    dsimp [φ] at heq
    rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨hg_eq, hrest⟩
    rcases Prod.mk.injEq _ _ _ _ |>.mp hrest with ⟨hq1_eq, hq2_eq⟩
    have ha1_eq : a1 = Nat.gcd a1 a2 * (a1 / Nat.gcd a1 a2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left a1 a2)).symm
    have hb1_eq : b1 = Nat.gcd b1 b2 * (b1 / Nat.gcd b1 b2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left b1 b2)).symm
    have ha2_eq : a2 = Nat.gcd a1 a2 * (a2 / Nat.gcd a1 a2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right a1 a2)).symm
    have hb2_eq : b2 = Nat.gcd b1 b2 * (b2 / Nat.gcd b1 b2) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right b1 b2)).symm
    have h1 : a1 = b1 := by rw [ha1_eq, hb1_eq, hq1_eq, hg_eq]
    have h2 : a2 = b2 := by rw [ha2_eq, hb2_eq, hq2_eq, hg_eq]
    exact Prod.ext h1 h2
  have hlcm_eq : ∀ p ∈ Finset.Icc 1 N1 ×ˢ Finset.Icc 1 N2,
      (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) = wt (φ p) := by
    rintro ⟨a1, a2⟩ hp
    rcases Finset.mem_product.mp hp with ⟨ha1, _⟩
    have ha1_lo := (Finset.mem_Icc.mp ha1).1
    set g := Nat.gcd a1 a2
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left a1 a2) ha1_lo
    have hmul : g * Nat.lcm a1 a2 = g * (g * (a1 / g) * (a2 / g)) := by
      rw [Nat.gcd_mul_lcm]
      have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left a1 a2)
      have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a1 a2)
      calc a1 * a2 = (g * (a1 / g)) * (g * (a2 / g)) := by rw [h1, h2]
        _ = g * (g * (a1 / g) * (a2 / g)) := by ring
    have hlcm : Nat.lcm a1 a2 = g * (a1 / g) * (a2 / g) := Nat.eq_of_mul_eq_mul_left hg_pos hmul
    dsimp [φ, wt]
    rw [hlcm]; push_cast; ring
  calc ∑ p ∈ Finset.Icc 1 N1 ×ˢ Finset.Icc 1 N2, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ)
      = ∑ p ∈ Finset.Icc 1 N1 ×ˢ Finset.Icc 1 N2, wt (φ p) :=
        Finset.sum_congr rfl hlcm_eq
    _ = ∑ t ∈ (Finset.Icc 1 N1 ×ˢ Finset.Icc 1 N2).image φ, wt t :=
        (Finset.sum_image (f := wt) hinj).symm
    _ ≤ ∑ t ∈ Box3, wt t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => by dsimp [wt]; positivity)
    _ = (∑ g ∈ Finset.Icc 1 N1, (1 : ℝ) / (g : ℝ)) *
          ((∑ q1 ∈ Finset.Icc 1 N1, (1 : ℝ) / (q1 : ℝ)) *
            (∑ q2 ∈ Finset.Icc 1 N2, (1 : ℝ) / (q2 : ℝ))) := by
        dsimp [Box3, wt]
        simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (Real.log (N1 : ℝ) + 1) ^ 2 * (Real.log (N2 : ℝ) + 1) := by
        have hmax1 : max (N1 : ℝ) 1 = (N1 : ℝ) := max_eq_left (by exact_mod_cast hN1)
        have hmax2 : max (N2 : ℝ) 1 = (N2 : ℝ) := max_eq_left (by exact_mod_cast hN2)
        have h1 : ∑ n ∈ Finset.Icc 1 N1, (1 : ℝ) / (n : ℝ) ≤ Real.log (N1 : ℝ) + 1 := by
          have := sum_inv_Icc_le_log N1; rwa [hmax1] at this
        have h2 : ∑ n ∈ Finset.Icc 1 N2, (1 : ℝ) / (n : ℝ) ≤ Real.log (N2 : ℝ) + 1 := by
          have := sum_inv_Icc_le_log N2; rwa [hmax2] at this
        have h1_nn : 0 ≤ ∑ g ∈ Finset.Icc 1 N1, (1 : ℝ) / (g : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have h2_nn : 0 ≤ ∑ q2 ∈ Finset.Icc 1 N2, (1 : ℝ) / (q2 : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hlog1_nn : 0 ≤ Real.log (N1 : ℝ) + 1 := le_trans h1_nn h1
        calc (∑ g ∈ Finset.Icc 1 N1, (1 : ℝ) / (g : ℝ)) *
              ((∑ q1 ∈ Finset.Icc 1 N1, (1 : ℝ) / (q1 : ℝ)) *
                (∑ q2 ∈ Finset.Icc 1 N2, (1 : ℝ) / (q2 : ℝ)))
            ≤ (Real.log (N1 : ℝ) + 1) * ((Real.log (N1 : ℝ) + 1) * (Real.log (N2 : ℝ) + 1)) :=
              mul_le_mul h1 (mul_le_mul h1 h2 h2_nn hlog1_nn) (mul_nonneg h1_nn h2_nn) hlog1_nn
          _ = (Real.log (N1 : ℝ) + 1) ^ 2 * (Real.log (N2 : ℝ) + 1) := by ring

/-! ### Submultiplicativity of `nuMod` and Stage-A/B Sieve Assembly -/

lemma nuMod_pos_of_dvd {d : ℤ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hdvd : m ∣ n) (hpos : 0 < nuMod d n) : 1 ≤ nuMod d m := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  let _ : NeZero m := ⟨hm0⟩
  let _ : NeZero n := ⟨hn0⟩
  unfold nuMod at hpos ⊢
  rw [dif_neg hn0] at hpos
  rw [dif_neg hm0]
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  have hr_sq : r ^ 2 = (d : ZMod n) := (Finset.mem_filter.mp hr).2
  let φ := ZMod.castHom hdvd (ZMod m)
  have hmem : φ r ∈ (Finset.univ : Finset (ZMod m)).filter (fun x => x ^ 2 = (d : ZMod m)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    calc (φ r) ^ 2 = φ (r ^ 2) := (map_pow φ r 2).symm
      _ = φ (d : ZMod n) := by rw [hr_sq]
      _ = (d : ZMod m) := map_intCast φ d
  exact Finset.card_pos.mpr ⟨φ r, hmem⟩

lemma nuMod_mul_dvd_le {d : ℤ} (hd : d ≠ 0) {M g : ℕ} (hM : 1 ≤ M) (hg : g ∣ M) :
    nuMod d (M * g) ≤ (4 * d.natAbs) ^ (4 * d.natAbs) * nuMod d M := by
  have hM0 : M ≠ 0 := by omega
  have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg hM
  have hg0 : g ≠ 0 := by omega
  have hd_pos : 1 ≤ 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd; omega
  set Sbad : ℕ → Finset ℕ := fun n => n.primeFactors.filter (· ∣ 4 * d.natAbs)
  have hind : ∀ m a : ℕ, m ≠ 0 → a ≠ 0 → a ∣ m →
      nuMod d (m * a) ≤ (4 * d.natAbs) ^ #(Sbad m) * nuMod d m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a hm ha hdiv
      by_cases hm1 : m = 1
      · subst hm1
        have ha1 : a = 1 := Nat.dvd_one.mp hdiv
        subst ha1; simp [Sbad, nuMod_one]
      · set p : ℕ := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        obtain ⟨k, m', hpm', hm_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
        obtain ⟨l, a', hpa', ha_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha p hp.ne_one
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hkz : k = 0 := by omega
          rw [hkz, pow_zero, one_mul] at hm_eq
          exact hpm' (hm_eq ▸ Nat.minFac_dvd m)
        have hm'_ne : m' ≠ 0 := fun h0 => hm (by rw [hm_eq, h0, mul_zero])
        have ha'_ne : a' ≠ 0 := fun h0 => ha (by rw [ha_eq, h0, mul_zero])
        have hm'_lt : m' < m := by
          calc m' = 1 * m' := (one_mul m').symm
            _ < p ^ k * m' := Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by omega))
                (Nat.pos_of_ne_zero hm'_ne)
            _ = m := hm_eq.symm
        have ha'_dvd_m' : a' ∣ m' := by
          have hcop_a'p : Nat.Coprime a' (p ^ k) :=
            (((hp.coprime_iff_not_dvd).mpr hpa').pow_left k).symm
          have h1 : a' ∣ p ^ k * m' :=
            dvd_trans ⟨p ^ l, by rw [ha_eq, mul_comm]⟩ (hm_eq ▸ hdiv)
          exact hcop_a'p.dvd_of_dvd_mul_left h1
        have hcop_m : Nat.Coprime (p ^ k) m' := ((hp.coprime_iff_not_dvd).mpr hpm').pow_left k
        have hcop_ma : Nat.Coprime (p ^ (k + l)) (m' * a') :=
          (((hp.coprime_iff_not_dvd).mpr hpm').mul_right
            ((hp.coprime_iff_not_dvd).mpr hpa')).pow_left (k + l)
        have hma_eq : m * a = p ^ (k + l) * (m' * a') := by
          rw [hm_eq, ha_eq, pow_add]; ring
        have hp_not_m' : p ∉ Sbad m' := by
          dsimp [Sbad]; rw [Finset.mem_filter, Nat.mem_primeFactors]; tauto
        have hSbad_eq : Sbad m =
            if p ∣ 4 * d.natAbs then insert p (Sbad m') else Sbad m' := by
          by_cases hpd : p ∣ 4 * d.natAbs
          · rw [if_pos hpd]
            ext q; dsimp [Sbad]
            rw [hm_eq, hcop_m.primeFactors_mul, Nat.primeFactors_prime_pow (by omega : k ≠ 0) hp,
              Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert,
              Finset.mem_filter]
            constructor
            · rintro ⟨hq1, hqd⟩
              rcases hq1 with rfl | hq
              · exact Or.inl rfl
              · exact Or.inr ⟨hq, hqd⟩
            · rintro (rfl | ⟨hq, hqd⟩)
              · exact ⟨Or.inl rfl, hpd⟩
              · exact ⟨Or.inr hq, hqd⟩
          · rw [if_neg hpd]
            ext q; dsimp [Sbad]
            rw [hm_eq, hcop_m.primeFactors_mul, Nat.primeFactors_prime_pow (by omega : k ≠ 0) hp,
              Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
            constructor
            · rintro ⟨hq1, hqd⟩
              rcases hq1 with rfl | hq
              · exact (hpd hqd).elim
              · exact ⟨hq, hqd⟩
            · rintro ⟨hq, hqd⟩
              exact ⟨Or.inr hq, hqd⟩
        have hpow_card : (4 * d.natAbs) ^ #(Sbad m) =
            (if p ∣ 4 * d.natAbs then 4 * d.natAbs else 1) * (4 * d.natAbs) ^ #(Sbad m') := by
          rw [hSbad_eq]
          split_ifs with hpd
          · rw [Finset.card_insert_of_notMem hp_not_m', pow_succ']
          · rw [one_mul]
        have hloc : nuMod d (p ^ (k + l)) ≤
            (if p ∣ 4 * d.natAbs then 4 * d.natAbs else 1) * nuMod d (p ^ k) := by
          by_cases hpd : p ∣ 4 * d.natAbs
          · rw [if_pos hpd]
            rcases Nat.eq_zero_or_pos (nuMod d (p ^ (k + l))) with h0 | hpos
            · rw [h0]; exact Nat.zero_le _
            · have h1 : 1 ≤ nuMod d (p ^ k) :=
                nuMod_pos_of_dvd (Nat.one_le_pow k p hp.pos) (Nat.one_le_pow (k + l) p hp.pos)
                  (pow_dvd_pow p (Nat.le_add_right k l)) hpos
              calc nuMod d (p ^ (k + l)) ≤ 4 * d.natAbs := nuMod_prime_pow_le hd hp (k + l)
                _ = (4 * d.natAbs) * 1 := (mul_one _).symm
                _ ≤ (4 * d.natAbs) * nuMod d (p ^ k) := Nat.mul_le_mul_left _ h1
          · rw [if_neg hpd, one_mul]
            have hp2 : p ≠ 2 := fun h2 => hpd (h2 ▸ ⟨2 * d.natAbs, by ring⟩)
            have hnpd : ¬ (p : ℤ) ∣ d := fun hdvd =>
              hpd (dvd_mul_of_dvd_right (Int.natCast_dvd.mp hdvd) 4)
            rw [nuMod_prime_pow_of_not_dvd hp hp2 hnpd (by omega),
              nuMod_prime_pow_of_not_dvd hp hp2 hnpd hk1]
        rw [hpow_card, hma_eq, nuMod_mul_of_coprime d hcop_ma,
          hm_eq, nuMod_mul_of_coprime d hcop_m]
        calc nuMod d (p ^ (k + l)) * nuMod d (m' * a')
            ≤ ((if p ∣ 4 * d.natAbs then 4 * d.natAbs else 1) * nuMod d (p ^ k)) *
              ((4 * d.natAbs) ^ #(Sbad m') * nuMod d m') :=
              Nat.mul_le_mul hloc (ih m' hm'_lt a' hm'_ne ha'_ne ha'_dvd_m')
          _ = (if p ∣ 4 * d.natAbs then 4 * d.natAbs else 1) *
                (4 * d.natAbs) ^ #(Sbad m') * (nuMod d (p ^ k) * nuMod d m') := by ring
  have hcard_le : #(Sbad M) ≤ 4 * d.natAbs := by
    have hsub : Sbad M ⊆ Finset.Icc 1 (4 * d.natAbs) := by
      intro q hq
      dsimp [Sbad] at hq
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hq
      exact Finset.mem_Icc.mpr ⟨hq.1.1.pos, Nat.le_of_dvd hd_pos hq.2⟩
    calc #(Sbad M) ≤ #(Finset.Icc 1 (4 * d.natAbs)) := Finset.card_le_card hsub
      _ = 4 * d.natAbs := by simp
  calc nuMod d (M * g)
      ≤ (4 * d.natAbs) ^ #(Sbad M) * nuMod d M := hind M g hM0 hg0 hg
    _ ≤ (4 * d.natAbs) ^ (4 * d.natAbs) * nuMod d M :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd_pos hcard_le)

/-- Individual 4-tuple sieve density term for `(k₀, a₁, a₂, e)` above an unsigned outer triple
`(w₁, w₂, M₀)`. -/
def sieveTerm (d : ℤ) (w1 w2 M0 k0 a1 a2 e : ℕ) : ℝ :=
  if Squarefree k0 ∧ Squarefree a1 ∧ Squarefree a2 ∧ Squarefree e ∧
      Nat.Coprime a1 M0 ∧ Nat.Coprime a2 M0 ∧ e ∣ M0 then
    let gk := Nat.gcd k0 M0
    let Q := qRadOf w1 w2 M0 k0 a1 a2
    (μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ) * (μ e : ℝ) *
      ((nuMod d (M0 * gk) : ℝ) / (gk : ℝ) ^ 2) *
      ((qRadTripleCount d w1 w2 M0 k0 a1 a2 : ℝ) / ((e : ℝ) * (Q : ℝ) ^ 3))
  else 0

private lemma smallPairFinset_eq_empty_of_not_dvd (d w1 w2 : ℤ) (Lu L1 L2 K0 : ℕ)
    {Q : ℕ} (hQ : 1 ≤ Q) (hLu_dvd_Q : Lu ∣ Q) {u0 : ℤ} (hnot : ¬ ((Lu : ℤ) ∣ u0)) :
    smallPairFinset d w1 w2 Lu L1 L2 K0 Q (u0 : ZMod Q) = ∅ := by
  have hQ0 : Q ≠ 0 := by omega
  let _ : NeZero Q := ⟨hQ0⟩
  have hLu_Q : Nat.gcd Lu Q = Lu := Nat.gcd_eq_left hLu_dvd_Q
  unfold smallPairFinset
  rw [dif_neg hQ0, Finset.filter_eq_empty_iff]
  rintro ⟨r1, r2⟩ _ hmod
  have hπu := hmod.1
  dsimp only at hπu
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, hLu_Q] at hπu
  exact hnot hπu

private lemma volume_cone3DGood_slice_le (k : Fin 3) (d : ℤ) (posSign : Bool)
    {W T2 : ℝ} (hW : 1 ≤ W) (z0 : ℝ) :
    volume.real {p : ℝ × ℝ | (z0, p) ∈ Cone3DGood k d posSign W T2} ≤ 4 * W ^ 4 := by
  set S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | (z0, p) ∈ Cone3DGood k d posSign W T2}
  set Box1D : Set ℝ := Set.Icc (-(W ^ 2)) (W ^ 2)
  set Box2D : Set (ℝ × ℝ) := Box1D ×ˢ Box1D
  have hBox1D_fin : volume Box1D < ⊤ := by
    dsimp [Box1D]; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hBox2D_fin : volume Box2D < ⊤ := by
    change (volume.prod volume) (Box1D ×ˢ Box1D) < ⊤
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hBox1D_fin hBox1D_fin
  have hsub : S2 ⊆ Box2D := fun p hp => (cone3DGood_subset_box k d posSign hW hp).2
  have hBox2D_real : volume.real Box2D = 4 * W ^ 4 := by
    dsimp [Box2D, Box1D]
    rw [Measure.real]
    change ((volume.prod volume)
      (Set.Icc (-(W ^ 2)) (W ^ 2) ×ˢ Set.Icc (-(W ^ 2)) (W ^ 2))).toReal = _
    rw [Measure.prod_prod, Real.volume_Icc,
      show W ^ 2 - -(W ^ 2) = 2 * W ^ 2 by ring,
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [← hBox2D_real, Measure.real, Measure.real]
  exact ENNReal.toReal_mono hBox2D_fin.ne (measure_mono hsub)

private def sliceWt2D (d : ℤ) (B : ℝ) (k : Fin 3) (w1 w2 m0 : ℤ) (k0 a1 a2 : ℕ) (u0 : ℤ) : ℝ :=
  let M0 := m0.natAbs
  let k01 := Nat.gcd k0 w1.natAbs
  let k02 := Nat.gcd k0 w2.natAbs
  let gk := Nat.gcd k0 M0
  let K0 := k0 / (k01 * k02 * gk)
  let M0' := M0 * gk
  let Lu := Nat.lcm a1 a2
  let L1 := Nat.lcm a1 k01
  let L2 := Nat.lcm a2 k02
  let Q := qRadOf w1.natAbs w2.natAbs M0 k0 a1 a2
  let A := scaleA B w1 w2 m0
  let G := Cone3DGood k d (decide (0 < m0)) (cuspW B) (sliverT2 B)
  (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / ((M0' : ℝ) ^ 2 * (Q : ℝ) ^ 2)) * (nuMod d M0' : ℝ) *
    (#(smallPairFinset d w1 w2 Lu L1 L2 K0 Q (u0 : ZMod Q)) : ℝ) *
    volume.real {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G}

private lemma abs_baseFiberDiv_StageA {d : ℤ} (hd : d ≠ 0)
    {k : Fin 3} {B : ℝ} (hB : 16 ≤ B)
    {w1 w2 m0 : ℤ} (ho : IsOuterPolytope B (shaveT3 B) w1 w2 m0)
    {k0 a1 a2 : ℕ} (hk0_sf : Squarefree k0) (ha1_sf : Squarefree a1) (ha2_sf : Squarefree a2)
    (ha1_M0 : Nat.Coprime a1 m0.natAbs) (ha2_M0 : Nat.Coprime a2 m0.natAbs) :
    let M0 := m0.natAbs
    let V := B / ((w1 : ℝ) * (w2 : ℝ) * (M0 : ℝ))
    let W := cuspW B
    let L := Real.log B
    let C_sub : ℝ := ((4 * d.natAbs : ℝ) ^ (4 * d.natAbs))
    let U : ℤ := ⌊scaleA B w1 w2 m0 * W⌋
    |(#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℝ) -
      ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => Nat.Coprime u0.natAbs M0),
        sliceWt2D d B k w1 w2 m0 k0 a1 a2 u0| ≤
    C_sub * V * (nuMod d M0 : ℝ) *
      (12000 * W ^ 3 * ((k0 * a1 * a2 : ℕ) : ℝ) * (L ^ (20000 : ℕ))⁻¹ +
        3000 * W * ((k0 * a1 * a2 : ℕ) : ℝ) ^ 2 * (L ^ (40000 : ℕ))⁻¹) := by
  dsimp only
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hL2 : 2 < Real.log B := hcut.1
  have hW1 : 1 ≤ cuspW B := hcut.2.1
  have hT3_pos : 0 < shaveT3 B := lt_of_lt_of_le zero_lt_one hcut.2.2.2.2.1
  have hT3_rpow : (shaveT3 B) ^ (1 / 3 : ℝ) = (Real.log B) ^ (20000 : ℕ) := hcut.2.2.2.2.2.1
  rcases ho.1 with ⟨hw1, hw2, hm0, hw12, hm0_w12⟩
  set M0 : ℕ := m0.natAbs
  have hM0_pos : 1 ≤ M0 := Int.natAbs_pos.mpr hm0
  have hM0_r : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0_pos
  have hw1_r : (0 : ℝ) < (w1 : ℝ) := Int.cast_pos.mpr hw1
  have hw2_r : (0 : ℝ) < (w2 : ℝ) := Int.cast_pos.mpr hw2
  set V : ℝ := B / ((w1 : ℝ) * (w2 : ℝ) * (M0 : ℝ))
  have hV_pos : 0 < V := by dsimp [V]; positivity
  set W : ℝ := cuspW B
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW1
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := lt_trans zero_lt_two hL2
  set G := Cone3DGood k d (decide (0 < m0)) W (sliverT2 B)
  set C_sub : ℝ := ((4 * d.natAbs : ℝ) ^ (4 * d.natAbs))
  have hC_sub_pos : 0 < C_sub := by
    have : 1 ≤ 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd; omega
    dsimp [C_sub]; positivity
  obtain ⟨_, hM0'_pos, hQ_pos, hQ_le, _, _, _, _, _, hQ_M0', hcard_Q, hle_Q2⟩ :=
    qRad_props (d := d) ho.1 hk0_sf ha1_sf ha2_sf ha1_M0 ha2_M0
  set k01 := Nat.gcd k0 w1.natAbs
  set k02 := Nat.gcd k0 w2.natAbs
  set gk := Nat.gcd k0 M0
  set K0 := k0 / (k01 * k02 * gk)
  set M0' := M0 * gk
  set Lu := Nat.lcm a1 a2
  set L1 := Nat.lcm a1 k01
  set L2 := Nat.lcm a2 k02
  set Q := qRadOf w1.natAbs w2.natAbs M0 k0 a1 a2
  have hQ_def : Q = Nat.lcm K0 (Nat.lcm Lu (Nat.lcm L1 L2)) := rfl
  have hLu_pos : 1 ≤ Lu :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha1_sf.ne_zero ha2_sf.ne_zero)
  have hLu_dvd_Q : Lu ∣ Q := by
    rw [hQ_def]; exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  have hgk_pos : 1 ≤ gk := Nat.pos_of_ne_zero fun h0 =>
    hk0_sf.ne_zero (Nat.gcd_eq_zero_iff.mp h0).1
  have hgk_dvd_M0 : gk ∣ M0 := Nat.gcd_dvd_right k0 M0
  have hnu_M0' : (nuMod d M0' : ℝ) ≤ C_sub * (nuMod d M0 : ℝ) := by
    dsimp [M0', C_sub]; exact_mod_cast nuMod_mul_dvd_le hd hM0_pos hgk_dvd_M0
  set A := scaleA B w1 w2 m0
  have hA_pos : 0 < A := scaleA_pos hB_pos hw1 hw2 hm0
  have hM0_eq_abs : (M0 : ℝ) = |(m0 : ℝ)| := by
    dsimp [M0]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hA3_vol : A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2 = V := by
    have hcube := scaleA_cube (m0 := m0) hB_pos.le hw1 hw2
    rw [← hM0_eq_abs] at hcube
    dsimp [A, V] at hcube ⊢; rw [hcube]; field_simp [hw1_r.ne', hw2_r.ne', hM0_r.ne']
  obtain ⟨_, hAw1_lo, hAw2_lo⟩ := scaleA_bounds_of_isOuterPolytope hB_pos hT3_pos ho
  rw [hT3_rpow, ← hM0_eq_abs] at hAw1_lo hAw2_lo
  have h_ratio1 : (M0 : ℝ) / (A * (w1 : ℝ)) ≤ (L ^ (20000 : ℕ))⁻¹ := by
    rw [div_le_iff₀ (mul_pos hA_pos hw1_r), le_inv_mul_iff₀ (pow_pos hL_pos 20000)]
    exact hAw1_lo
  have h_ratio2 : (M0 : ℝ) / (A * (w2 : ℝ)) ≤ (L ^ (20000 : ℕ))⁻¹ := by
    rw [div_le_iff₀ (mul_pos hA_pos hw2_r), le_inv_mul_iff₀ (pow_pos hL_pos 20000)]
    exact hAw2_lo
  set U : ℤ := ⌊A * W⌋
  set S1 : ℤ := ⌊A * (w1 : ℝ) * W ^ 2⌋
  set S2 : ℤ := ⌊A * (w2 : ℝ) * W ^ 2⌋
  have hU_nn : 0 ≤ U := Int.floor_nonneg.mpr (by positivity)
  set U_cop := (Finset.Icc 1 U).filter (fun u0 : ℤ => Nat.Coprime u0.natAbs M0)
  let fib2D : ℤ → Finset (ℤ × ℤ) := fun u0 =>
    (Finset.Icc (-S1) S1 ×ˢ Finset.Icc (-S2) S2).filter fun p : ℤ × ℤ =>
      (u0, p.1, p.2) ∈ baseFiberDiv d B k w1 w2 m0 k0 a1 a2
  have hbase_sum : (#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℝ) =
      ∑ u0 ∈ U_cop, (#(fib2D u0) : ℝ) := by
    have hbij : baseFiberDiv d B k w1 w2 m0 k0 a1 a2 =
        U_cop.biUnion (fun u0 => (fib2D u0).image (fun p => (u0, p.1, p.2))) := by
      ext ⟨u0, s1, s2⟩
      simp only [U_cop, fib2D, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hmem
        have hiff := (mem_baseFiberDiv_iff_mod ho.1 hk0_sf ha1_sf ha2_sf ha1_M0 ha2_M0
          u0 s1 s2).mp hmem
        rcases hiff with ⟨hbox, _, hu0_cop, _, _⟩
        unfold innerSearchBox at hbox
        rcases Finset.mem_product.mp hbox with ⟨hu_box, hs12_box⟩
        rcases Finset.mem_product.mp hs12_box with ⟨hs1_box, hs2_box⟩
        exact ⟨u0, ⟨hu_box, hu0_cop⟩, (s1, s2), ⟨⟨hs1_box, hs2_box⟩, hmem⟩, rfl, rfl, rfl⟩
      · rintro ⟨u0', _, ⟨s1', s2'⟩, ⟨_, hmem⟩, rfl, rfl, rfl⟩
        exact hmem
    have hpdisj : (U_cop : Set ℤ).PairwiseDisjoint
        (fun u0 => (fib2D u0).image (fun p => (u0, p.1, p.2))) := by
      intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact hxy (Prod.mk.injEq _ _ _ _ |>.mp heq).1.symm
    rw [hbij, Finset.card_biUnion hpdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    have hinj_u0 : Function.Injective (fun p : ℤ × ℤ => (u0, p.1, p.2)) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ heq
      rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨_, h23⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp h23 with ⟨rfl, rfl⟩
      rfl
    exact_mod_cast Finset.card_image_of_injective (fib2D u0) hinj_u0
  set P : ℕ := M0' * Q
  have hP_pos : 1 ≤ P := Nat.mul_pos hM0'_pos hQ_pos
  have hM0'_r : (0 : ℝ) < (M0' : ℝ) := by exact_mod_cast hM0'_pos
  have hQ_r : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  let _ : NeZero M0' := ⟨by omega⟩
  let _ : NeZero Q := ⟨by omega⟩
  let _ : NeZero P := ⟨by omega⟩
  let eCRT : ZMod P ≃+* ZMod M0' × ZMod Q := ZMod.chineseRemainder hQ_M0'.symm
  have hw1_M0 : Nat.Coprime w1.natAbs M0 := by
    rw [Int.natAbs_mul] at hm0_w12
    exact (hm0_w12.coprime_dvd_right (Nat.dvd_mul_right _ _)).symm
  have hw1_M0' : Nat.Coprime w1.natAbs M0' :=
    hw1_M0.mul_right (hw1_M0.coprime_dvd_right hgk_dvd_M0)
  set coeff2D : ℝ :=
    (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / ((M0' : ℝ) ^ 2 * (Q : ℝ) ^ 2)) * (nuMod d M0' : ℝ)
  let wt_u : ℤ → ℝ := sliceWt2D d B k w1 w2 m0 k0 a1 a2
  have h2D_u0 : ∀ u0 ∈ U_cop,
      |(#(fib2D u0) : ℝ) - wt_u u0| ≤
        if (Lu : ℤ) ∣ u0 then
          (nuMod d M0' : ℝ) * (Q : ℝ) ^ 2 *
            (6000 * W ^ 2 * (A * ((w1 : ℝ) + (w2 : ℝ)) / (P : ℝ)) + 3000)
        else 0 := by
    intro u0 hu0_mem
    rcases Finset.mem_filter.mp hu0_mem with ⟨hu0_box, hu0_cop⟩
    have hu0_pos : 0 < u0 := lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hu0_box).1
    have hu0_M0' : Nat.Coprime u0.natAbs M0' :=
      hu0_cop.mul_right (hu0_cop.coprime_dvd_right hgk_dvd_M0)
    set SolM := (Finset.univ : Finset (ZMod M0' × ZMod M0')).filter fun p =>
      (w1 : ZMod M0') * p.2 + (w2 : ZMod M0') * p.1 = 0 ∧
      p.1 ^ 2 = (d : ZMod M0') * (u0 : ZMod M0') ^ 2 * (w1 : ZMod M0') ^ 2
    have hSolM_card : #SolM = nuMod d M0' :=
      card_modM0_solutions_eq_nuMod d hw1 hu0_pos hw1_M0' hu0_M0'
    set SolQ := smallPairFinset d w1 w2 Lu L1 L2 K0 Q (u0 : ZMod Q)
    by_cases hLu_u0 : (Lu : ℤ) ∣ u0
    · rw [if_pos hLu_u0]
      let F2_of : (ZMod M0' × ZMod M0') × (ZMod Q × ZMod Q) → Finset (ℤ × ℤ) := fun rq =>
        (Finset.Icc (-S1) S1 ×ˢ Finset.Icc (-S2) S2).filter fun p : ℤ × ℤ =>
          (p.1 : ZMod P) = eCRT.symm (rq.1.1, rq.2.1) ∧
          (p.2 : ZMod P) = eCRT.symm (rq.1.2, rq.2.2) ∧
          toCone3D B w1 w2 m0 u0 p.1 p.2 ∈ G
      have hfib_decomp : fib2D u0 = (SolM ×ˢ SolQ).biUnion F2_of := by
        ext ⟨s1, s2⟩
        simp only [fib2D, F2_of, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product]
        constructor
        · rintro ⟨⟨hs1_box, hs2_box⟩, hmem⟩
          have hmod := (mem_baseFiberDiv_iff_mod ho.1 hk0_sf ha1_sf ha2_sf ha1_M0 ha2_M0
            u0 s1 s2).mp hmem
          rcases hmod with ⟨_, hG, _, hM_cond, hQ_cond⟩
          have hm_mem : ((s1 : ZMod M0'), (s2 : ZMod M0')) ∈ SolM :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_cond⟩
          have hq_mem : ((s1 : ZMod Q), (s2 : ZMod Q)) ∈ SolQ := by
            dsimp [SolQ]; unfold smallPairFinset; rw [dif_neg (by omega : Q ≠ 0)]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_cond⟩
          refine ⟨(((s1 : ZMod M0'), (s2 : ZMod M0')), ((s1 : ZMod Q), (s2 : ZMod Q))),
            ⟨hm_mem, hq_mem⟩, ⟨hs1_box, hs2_box⟩, ?_, ?_, hG⟩
          · apply eCRT.injective
            rw [eCRT.apply_symm_apply, map_intCast]; rfl
          · apply eCRT.injective
            rw [eCRT.apply_symm_apply, map_intCast]; rfl
        · rintro ⟨⟨⟨rm1, rm2⟩, ⟨rq1, rq2⟩⟩, ⟨hm_mem, hq_mem⟩, ⟨hs1_box, hs2_box⟩,
            hr1, hr2, hG⟩
          refine ⟨⟨hs1_box, hs2_box⟩,
            (mem_baseFiberDiv_iff_mod ho.1 hk0_sf ha1_sf ha2_sf ha1_M0 ha2_M0
              u0 s1 s2).mpr ?_⟩
          have hs1_crt : eCRT (s1 : ZMod P) = (rm1, rq1) := by
            rw [hr1, eCRT.apply_symm_apply]
          have hs2_crt : eCRT (s2 : ZMod P) = (rm2, rq2) := by
            rw [hr2, eCRT.apply_symm_apply]
          rw [map_intCast] at hs1_crt hs2_crt
          have hrm1 : (s1 : ZMod M0') = rm1 := (Prod.mk.injEq _ _ _ _ |>.mp hs1_crt).1
          have hrq1 : (s1 : ZMod Q) = rq1 := (Prod.mk.injEq _ _ _ _ |>.mp hs1_crt).2
          have hrm2 : (s2 : ZMod M0') = rm2 := (Prod.mk.injEq _ _ _ _ |>.mp hs2_crt).1
          have hrq2 : (s2 : ZMod Q) = rq2 := (Prod.mk.injEq _ _ _ _ |>.mp hs2_crt).2
          have hbox_all : (u0, s1, s2) ∈ innerSearchBox B w1 w2 m0 :=
            Finset.mem_product.mpr ⟨hu0_box, Finset.mem_product.mpr ⟨hs1_box, hs2_box⟩⟩
          have hQ_c : isSmallTripleMod d w1 w2 Lu L1 L2 K0 Q
              ((u0 : ZMod Q), (s1 : ZMod Q), (s2 : ZMod Q)) := by
            rw [hrq1, hrq2]
            dsimp [SolQ] at hq_mem; unfold smallPairFinset at hq_mem
            rw [dif_neg (by omega : Q ≠ 0)] at hq_mem
            exact (Finset.mem_filter.mp hq_mem).2
          have hM_c := (Finset.mem_filter.mp hm_mem).2
          rw [← hrm1, ← hrm2] at hM_c
          exact ⟨hbox_all, hG, hu0_cop, hM_c, hQ_c⟩
      have hpdisj2 : ((SolM ×ˢ SolQ : Finset _) : Set _).PairwiseDisjoint F2_of := by
        intro a _ b _ hab
        change Disjoint (F2_of a) (F2_of b)
        rw [Finset.disjoint_left]
        rintro ⟨s1, s2⟩ ha hb
        rcases (Finset.mem_filter.mp ha).2 with ⟨ha1, ha2, _⟩
        rcases (Finset.mem_filter.mp hb).2 with ⟨hb1, hb2, _⟩
        have h1 : (a.1.1, a.2.1) = (b.1.1, b.2.1) :=
          eCRT.symm.injective (ha1.symm.trans hb1)
        have h2 : (a.1.2, a.2.2) = (b.1.2, b.2.2) :=
          eCRT.symm.injective (ha2.symm.trans hb2)
        rcases a with ⟨⟨am1, am2⟩, ⟨aq1, aq2⟩⟩
        rcases b with ⟨⟨bm1, bm2⟩, ⟨bq1, bq2⟩⟩
        rcases Prod.mk.injEq _ _ _ _ |>.mp h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.injEq _ _ _ _ |>.mp h2 with ⟨rfl, rfl⟩
        exact hab rfl
      have hfib_card : (#(fib2D u0) : ℝ) = ∑ rq ∈ SolM ×ˢ SolQ, (#(F2_of rq) : ℝ) := by
        rw [hfib_decomp, Finset.card_biUnion hpdisj2, Nat.cast_sum]
      have hP2_eq : (P : ℝ) ^ 2 = (M0' : ℝ) ^ 2 * (Q : ℝ) ^ 2 := by
        dsimp [P]; push_cast; ring
      have hwt_eq : wt_u u0 =
          ∑ _rq ∈ SolM ×ˢ SolQ,
            (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (P : ℝ) ^ 2) *
              volume.real {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G} := by
        rw [Finset.sum_const, Finset.card_product, hSolM_card, nsmul_eq_mul, hP2_eq]
        dsimp [wt_u, sliceWt2D, coeff2D, SolQ, M0', gk, K0, k01, k02, Lu, L1, L2, Q, A, G, W, M0]
        push_cast; ring
      have hSolQ_le : (#SolQ : ℝ) ≤ (Q : ℝ) ^ 2 := by
        have h1 : #SolQ ≤ #(smallTripleFinset d w1 w2 Lu L1 L2 K0 Q) := by
          rw [← sum_card_smallPairFinset d w1 w2 Lu L1 L2 K0]
          exact Finset.single_le_sum
            (f := fun ru : ZMod Q => #(smallPairFinset d w1 w2 Lu L1 L2 K0 Q ru))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (u0 : ZMod Q))
        exact_mod_cast le_trans h1 (hcard_Q ▸ hle_Q2)
      rw [hfib_card, hwt_eq, ← Finset.sum_sub_distrib]
      calc |∑ rq ∈ SolM ×ˢ SolQ,
              ((#(F2_of rq) : ℝ) -
                (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (P : ℝ) ^ 2) *
                  volume.real {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G})|
          ≤ ∑ rq ∈ SolM ×ˢ SolQ,
              |(#(F2_of rq) : ℝ) -
                (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (P : ℝ) ^ 2) *
                  volume.real {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G}| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _rq ∈ SolM ×ˢ SolQ,
              (6000 * W ^ 2 * (A * ((w1 : ℝ) + (w2 : ℝ)) / (P : ℝ)) + 3000) :=
            Finset.sum_le_sum fun rq _ =>
              card_ap2D_cone3DGood_approx hB ho.1 u0 hP_pos
                (eCRT.symm (rq.1.1, rq.2.1)) (eCRT.symm (rq.1.2, rq.2.2))
        _ = (nuMod d M0' : ℝ) * (#SolQ : ℝ) *
              (6000 * W ^ 2 * (A * ((w1 : ℝ) + (w2 : ℝ)) / (P : ℝ)) + 3000) := by
            rw [Finset.sum_const, Finset.card_product, hSolM_card, nsmul_eq_mul]
            push_cast; ring
        _ ≤ (nuMod d M0' : ℝ) * (Q : ℝ) ^ 2 *
              (6000 * W ^ 2 * (A * ((w1 : ℝ) + (w2 : ℝ)) / (P : ℝ)) + 3000) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hSolQ_le (Nat.cast_nonneg _)) (by positivity)
    · rw [if_neg hLu_u0]
      have hSolQ_emp : SolQ = ∅ :=
        smallPairFinset_eq_empty_of_not_dvd d w1 w2 Lu L1 L2 K0 hQ_pos hLu_dvd_Q hLu_u0
      have hfib_emp : fib2D u0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨s1, s2⟩ hp
        have hmem := (Finset.mem_filter.mp hp).2
        have hQ_c := ((mem_baseFiberDiv_iff_mod ho.1 hk0_sf ha1_sf ha2_sf ha1_M0 ha2_M0
          u0 s1 s2).mp hmem).2.2.2.2
        have hmemQ : ((s1 : ZMod Q), (s2 : ZMod Q)) ∈ SolQ := by
          dsimp [SolQ]; unfold smallPairFinset; rw [dif_neg (by omega : Q ≠ 0)]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_c⟩
        rw [hSolQ_emp] at hmemQ
        exact Finset.notMem_empty _ hmemQ
      change |(#(fib2D u0) : ℝ) -
        ((A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / ((M0' : ℝ) ^ 2 * (Q : ℝ) ^ 2)) * (nuMod d M0' : ℝ) *
          (#SolQ : ℝ) * volume.real {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G})| ≤ 0
      simp only [hfib_emp, hSolQ_emp, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul,
        sub_zero, abs_zero, le_refl]
  rw [hbase_sum, ← Finset.sum_sub_distrib]
  set U_Lu := (Finset.Icc 1 U).filter (fun u0 : ℤ => (Lu : ℤ) ∣ u0)
  have hU_Lu_card : (#U_Lu : ℝ) ≤ A * W := by
    have hLu_ge1 : (1 : ℝ) ≤ (Lu : ℝ) := by exact_mod_cast hLu_pos
    calc (#U_Lu : ℝ) ≤ (U : ℝ) / (Lu : ℝ) := card_pos_mult_Icc_le hLu_pos hU_nn
      _ ≤ A * W / 1 := div_le_div₀ (by positivity) (Int.floor_le (A * W)) zero_lt_one hLu_ge1
      _ = A * W := div_one _
  set err_pt : ℝ := (nuMod d M0' : ℝ) * (Q : ℝ) ^ 2 *
    (6000 * W ^ 2 * (A * ((w1 : ℝ) + (w2 : ℝ)) / (P : ℝ)) + 3000)
  have herr_nn : 0 ≤ err_pt := by dsimp [err_pt]; positivity
  have hsum_err : ∑ u0 ∈ U_cop, (if (Lu : ℤ) ∣ u0 then err_pt else 0) ≤
      (A * W) * err_pt := by
    rw [← Finset.sum_filter]
    have hsub : U_cop.filter (fun u0 : ℤ => (Lu : ℤ) ∣ u0) ⊆ U_Lu := by
      intro u0 hu0
      rcases Finset.mem_filter.mp hu0 with ⟨hu_c, hlu⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu_c).1, hlu⟩
    calc ∑ _u0 ∈ U_cop.filter (fun u0 : ℤ => (Lu : ℤ) ∣ u0), err_pt
        ≤ ∑ _u0 ∈ U_Lu, err_pt :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => herr_nn)
      _ = (#U_Lu : ℝ) * err_pt := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A * W) * err_pt := mul_le_mul_of_nonneg_right hU_Lu_card herr_nn
  have hQ_le_r : (Q : ℝ) ≤ ((k0 * a1 * a2 : ℕ) : ℝ) := by exact_mod_cast hQ_le
  have hM0_le_M0' : (M0 : ℝ) ≤ (M0' : ℝ) := by
    dsimp [M0']; push_cast
    exact le_mul_of_one_le_right hM0_r.le (by exact_mod_cast hgk_pos)
  have hP_ge : (M0 : ℝ) * (Q : ℝ) ≤ (P : ℝ) := by
    dsimp [P]; push_cast; exact mul_le_mul_of_nonneg_right hM0_le_M0' hQ_r.le
  have hp1 : (A * W) * ((nuMod d M0' : ℝ) * (Q : ℝ) ^ 2 *
        (6000 * W ^ 2 * (A * ((w1 : ℝ) + (w2 : ℝ)) / (P : ℝ)))) ≤
      C_sub * V * (nuMod d M0 : ℝ) *
        (12000 * W ^ 3 * ((k0 * a1 * a2 : ℕ) : ℝ) * (L ^ (20000 : ℕ))⁻¹) := by
    have hdivP : A * ((w1 : ℝ) + (w2 : ℝ)) / (P : ℝ) ≤
        A * ((w1 : ℝ) + (w2 : ℝ)) / ((M0 : ℝ) * (Q : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hM0_r hQ_r) hP_ge
    have hAw12 : A ^ 2 * ((w1 : ℝ) + (w2 : ℝ)) / (M0 : ℝ) ≤
        2 * V * (L ^ (20000 : ℕ))⁻¹ := by
      have h1 : A ^ 2 * (w1 : ℝ) / (M0 : ℝ) =
          (A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2) * ((M0 : ℝ) / (A * (w2 : ℝ))) := by
        field_simp [hA_pos.ne', hw2_r.ne', hM0_r.ne']
      have h2 : A ^ 2 * (w2 : ℝ) / (M0 : ℝ) =
          (A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2) * ((M0 : ℝ) / (A * (w1 : ℝ))) := by
        field_simp [hA_pos.ne', hw1_r.ne', hM0_r.ne']
      rw [hA3_vol] at h1 h2
      have hb1 : A ^ 2 * (w1 : ℝ) / (M0 : ℝ) ≤ V * (L ^ (20000 : ℕ))⁻¹ := by
        rw [h1]; exact mul_le_mul_of_nonneg_left h_ratio2 hV_pos.le
      have hb2 : A ^ 2 * (w2 : ℝ) / (M0 : ℝ) ≤ V * (L ^ (20000 : ℕ))⁻¹ := by
        rw [h2]; exact mul_le_mul_of_nonneg_left h_ratio1 hV_pos.le
      have hadd : A ^ 2 * ((w1 : ℝ) + (w2 : ℝ)) / (M0 : ℝ) =
          A ^ 2 * (w1 : ℝ) / (M0 : ℝ) + A ^ 2 * (w2 : ℝ) / (M0 : ℝ) := by ring
      linarith
    calc (A * W) * ((nuMod d M0' : ℝ) * (Q : ℝ) ^ 2 *
            (6000 * W ^ 2 * (A * ((w1 : ℝ) + (w2 : ℝ)) / (P : ℝ))))
        ≤ (A * W) * ((C_sub * (nuMod d M0 : ℝ)) * (Q : ℝ) ^ 2 *
            (6000 * W ^ 2 * (A * ((w1 : ℝ) + (w2 : ℝ)) / ((M0 : ℝ) * (Q : ℝ))))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul
              (mul_le_mul_of_nonneg_right hnu_M0' (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hdivP (by positivity))
              (by positivity) (by positivity))
            (by positivity)
      _ = 6000 * C_sub * (nuMod d M0 : ℝ) * W ^ 3 * (Q : ℝ) *
            (A ^ 2 * ((w1 : ℝ) + (w2 : ℝ)) / (M0 : ℝ)) := by
          field_simp [hM0_r.ne', hQ_r.ne']
      _ ≤ 6000 * C_sub * (nuMod d M0 : ℝ) * W ^ 3 * ((k0 * a1 * a2 : ℕ) : ℝ) *
            (2 * V * (L ^ (20000 : ℕ))⁻¹) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hQ_le_r (by positivity))
            hAw12 (by positivity) (by positivity)
      _ = C_sub * V * (nuMod d M0 : ℝ) *
            (12000 * W ^ 3 * ((k0 * a1 * a2 : ℕ) : ℝ) * (L ^ (20000 : ℕ))⁻¹) := by ring
  have hp2 : (A * W) * ((nuMod d M0' : ℝ) * (Q : ℝ) ^ 2 * 3000) ≤
      C_sub * V * (nuMod d M0 : ℝ) *
        (3000 * W * ((k0 * a1 * a2 : ℕ) : ℝ) ^ 2 * (L ^ (40000 : ℕ))⁻¹) := by
    have hA_le_V : A ≤ V * (L ^ (40000 : ℕ))⁻¹ := by
      have h1 : A = (A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2) *
          ((M0 : ℝ) / (A * (w1 : ℝ))) * ((M0 : ℝ) / (A * (w2 : ℝ))) := by
        field_simp [hA_pos.ne', hw1_r.ne', hw2_r.ne', hM0_r.ne']
      rw [hA3_vol] at h1
      calc A = V * ((M0 : ℝ) / (A * (w1 : ℝ))) * ((M0 : ℝ) / (A * (w2 : ℝ))) := h1
        _ ≤ V * (L ^ (20000 : ℕ))⁻¹ * (L ^ (20000 : ℕ))⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_ratio1 hV_pos.le)
              h_ratio2 (by positivity) (by positivity)
        _ = V * (L ^ (40000 : ℕ))⁻¹ := by
            rw [mul_assoc, ← mul_inv, ← pow_add]
    have hQ2_le : (Q : ℝ) ^ 2 ≤ ((k0 * a1 * a2 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ hQ_r.le hQ_le_r 2
    calc (A * W) * ((nuMod d M0' : ℝ) * (Q : ℝ) ^ 2 * 3000)
        = 3000 * W * A * (nuMod d M0' : ℝ) * (Q : ℝ) ^ 2 := by ring
      _ ≤ 3000 * W * (V * (L ^ (40000 : ℕ))⁻¹) *
            (C_sub * (nuMod d M0 : ℝ)) * ((k0 * a1 * a2 : ℕ) : ℝ) ^ 2 := by
          refine mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_left hA_le_V (by positivity))
              hnu_M0' (by positivity) (by positivity))
            hQ2_le (by positivity) (by positivity)
      _ = C_sub * V * (nuMod d M0 : ℝ) *
            (3000 * W * ((k0 * a1 * a2 : ℕ) : ℝ) ^ 2 * (L ^ (40000 : ℕ))⁻¹) := by ring
  calc |∑ u0 ∈ U_cop, ((#(fib2D u0) : ℝ) - wt_u u0)|
      ≤ ∑ u0 ∈ U_cop, |(#(fib2D u0) : ℝ) - wt_u u0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u0 ∈ U_cop, (if (Lu : ℤ) ∣ u0 then err_pt else 0) :=
        Finset.sum_le_sum h2D_u0
    _ ≤ (A * W) * err_pt := hsum_err
    _ ≤ _ := by dsimp [err_pt]; linarith only [hp1, hp2]

private lemma abs_baseFiberDiv_sub_sieveTerm_le {d : ℤ} (hd : d ≠ 0)
    {k : Fin 3} {B : ℝ} (hB : 16 ≤ B)
    {w1 w2 m0 : ℤ} (ho : IsOuterPolytope B (shaveT3 B) w1 w2 m0)
    (k0 a1 a2 : ℕ) :
    let M0 := m0.natAbs
    let V := B / ((w1 : ℝ) * (w2 : ℝ) * (M0 : ℝ))
    let W := cuspW B
    let L := Real.log B
    let G := Cone3DGood k d (decide (0 < m0)) W (sliverT2 B)
    let C_sub : ℝ := ((4 * d.natAbs : ℝ) ^ (4 * d.natAbs))
    |(μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ) * (#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℝ) -
      V * volume.real G *
        ∑ e ∈ M0.divisors.filter (· ≤ sieveT1c B),
          sieveTerm d w1.natAbs w2.natAbs M0 k0 a1 a2 e| ≤
    C_sub * V * (nuMod d M0 : ℝ) *
      (12000 * W ^ 3 * ((k0 * a1 * a2 : ℕ) : ℝ) * (L ^ (20000 : ℕ))⁻¹ +
        3000 * W * ((k0 * a1 * a2 : ℕ) : ℝ) ^ 2 * (L ^ (40000 : ℕ))⁻¹ +
        12000 * (sieveT1c B : ℝ) * W ^ 4 * (L ^ (20000 : ℕ))⁻¹) +
    4 * C_sub * W ^ 5 * V * (nuMod d M0 : ℝ) * ((1 : ℝ) / (Nat.lcm a1 a2 : ℝ)) *
      ∑ e ∈ M0.divisors.filter (fun e => sieveT1c B < e), (1 : ℝ) / (e : ℝ) := by
  dsimp only
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hL2 : 2 < Real.log B := hcut.1
  have hW1 : 1 ≤ cuspW B := hcut.2.1
  have hT3_pos : 0 < shaveT3 B := lt_of_lt_of_le zero_lt_one hcut.2.2.2.2.1
  have hT3_rpow : (shaveT3 B) ^ (1 / 3 : ℝ) = (Real.log B) ^ (20000 : ℕ) := hcut.2.2.2.2.2.1
  rcases ho.1 with ⟨hw1, hw2, hm0, hw12, hm0_w12⟩
  set M0 : ℕ := m0.natAbs
  have hM0_pos : 1 ≤ M0 := Int.natAbs_pos.mpr hm0
  have hM0_r : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0_pos
  have hw1_r : (0 : ℝ) < (w1 : ℝ) := Int.cast_pos.mpr hw1
  have hw2_r : (0 : ℝ) < (w2 : ℝ) := Int.cast_pos.mpr hw2
  set V : ℝ := B / ((w1 : ℝ) * (w2 : ℝ) * (M0 : ℝ))
  have hV_pos : 0 < V := by dsimp [V]; positivity
  set W : ℝ := cuspW B
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW1
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := lt_trans zero_lt_two hL2
  set G := Cone3DGood k d (decide (0 < m0)) W (sliverT2 B)
  set C_sub : ℝ := ((4 * d.natAbs : ℝ) ^ (4 * d.natAbs))
  have hC_sub_pos : 0 < C_sub := by
    have : 1 ≤ 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd; omega
    dsimp [C_sub]; positivity
  have hrhs_nn : 0 ≤
      C_sub * V * (nuMod d M0 : ℝ) *
        (12000 * W ^ 3 * ((k0 * a1 * a2 : ℕ) : ℝ) * (L ^ (20000 : ℕ))⁻¹ +
          3000 * W * ((k0 * a1 * a2 : ℕ) : ℝ) ^ 2 * (L ^ (40000 : ℕ))⁻¹ +
          12000 * (sieveT1c B : ℝ) * W ^ 4 * (L ^ (20000 : ℕ))⁻¹) +
      4 * C_sub * W ^ 5 * V * (nuMod d M0 : ℝ) * ((1 : ℝ) / (Nat.lcm a1 a2 : ℝ)) *
        ∑ e ∈ M0.divisors.filter (fun e => sieveT1c B < e), (1 : ℝ) / (e : ℝ) := by
    refine add_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
  -- Trivial cases when (k0, a1, a2) is not squarefree or (a1, a2) is not coprime to M0
  by_cases hsf : Squarefree k0 ∧ Squarefree a1 ∧ Squarefree a2
  · rcases hsf with ⟨hk0_sf, ha1_sf, ha2_sf⟩
    by_cases hcop12 : Nat.Coprime a1 M0 ∧ Nat.Coprime a2 M0
    · rcases hcop12 with ⟨ha1_M0, ha2_M0⟩
      obtain ⟨hk0_fac, hM0'_pos, hQ_pos, hQ_le, hQ_sf, hK0_w1, hK0_w2, hK0_M0,
        hQ_M0, hQ_M0', hcard_Q, hle_Q2⟩ :=
        qRad_props (d := d) ho.1 hk0_sf ha1_sf ha2_sf ha1_M0 ha2_M0
      set k01 := Nat.gcd k0 w1.natAbs
      set k02 := Nat.gcd k0 w2.natAbs
      set gk := Nat.gcd k0 M0
      set K0 := k0 / (k01 * k02 * gk)
      set M0' := M0 * gk
      set Lu := Nat.lcm a1 a2
      set L1 := Nat.lcm a1 k01
      set L2 := Nat.lcm a2 k02
      set Q := qRadOf w1.natAbs w2.natAbs M0 k0 a1 a2
      have hQ_def : Q = Nat.lcm K0 (Nat.lcm Lu (Nat.lcm L1 L2)) := rfl
      have hLu_pos : 1 ≤ Lu :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha1_sf.ne_zero ha2_sf.ne_zero)
      have hLu_dvd_Q : Lu ∣ Q := by
        rw [hQ_def]; exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
      have hgk_pos : 1 ≤ gk := Nat.pos_of_ne_zero fun h0 =>
        hk0_sf.ne_zero (Nat.gcd_eq_zero_iff.mp h0).1
      have hgk_dvd_M0 : gk ∣ M0 := Nat.gcd_dvd_right k0 M0
      have hnu_M0' : (nuMod d M0' : ℝ) ≤ C_sub * (nuMod d M0 : ℝ) := by
        dsimp [M0', C_sub]
        exact_mod_cast nuMod_mul_dvd_le hd hM0_pos hgk_dvd_M0
      set A := scaleA B w1 w2 m0
      have hA_pos : 0 < A := scaleA_pos hB_pos hw1 hw2 hm0
      have hM0_eq_abs : (M0 : ℝ) = |(m0 : ℝ)| := by
        dsimp [M0]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hA3_vol : A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2 = V := by
        have hcube := scaleA_cube (m0 := m0) hB_pos.le hw1 hw2
        rw [← hM0_eq_abs] at hcube
        dsimp [A, V] at hcube ⊢
        rw [hcube]; field_simp [hw1_r.ne', hw2_r.ne', hM0_r.ne']
      obtain ⟨hA_lo, hAw1_lo, hAw2_lo⟩ := scaleA_bounds_of_isOuterPolytope hB_pos hT3_pos ho
      rw [hT3_rpow] at hA_lo hAw1_lo hAw2_lo
      rw [← hM0_eq_abs] at hAw1_lo hAw2_lo
      have h_inv_A : A⁻¹ ≤ (L ^ (20000 : ℕ))⁻¹ :=
        inv_anti₀ (pow_pos hL_pos 20000) hA_lo
      have h_ratio1 : (M0 : ℝ) / (A * (w1 : ℝ)) ≤ (L ^ (20000 : ℕ))⁻¹ := by
        rw [div_le_iff₀ (mul_pos hA_pos hw1_r), le_inv_mul_iff₀ (pow_pos hL_pos 20000)]
        exact hAw1_lo
      have h_ratio2 : (M0 : ℝ) / (A * (w2 : ℝ)) ≤ (L ^ (20000 : ℕ))⁻¹ := by
        rw [div_le_iff₀ (mul_pos hA_pos hw2_r), le_inv_mul_iff₀ (pow_pos hL_pos 20000)]
        exact hAw2_lo
      -- Factor out (μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ)
      have hsieve_fac : ∀ e ∈ M0.divisors.filter (· ≤ sieveT1c B),
          sieveTerm d w1.natAbs w2.natAbs M0 k0 a1 a2 e =
            (μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ) *
              ((μ e : ℝ) * ((nuMod d M0' : ℝ) / (gk : ℝ) ^ 2) *
                ((qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) /
                  ((e : ℝ) * (Q : ℝ) ^ 3))) := by
        intro e he
        have he_dvd : e ∣ M0 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
        unfold sieveTerm
        by_cases he_sf : Squarefree e
        · rw [if_pos ⟨hk0_sf, ha1_sf, ha2_sf, he_sf, ha1_M0, ha2_M0, he_dvd⟩]
          dsimp [M0', gk, Q]; ring
        · have hmu0 : μ e = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree he_sf
          rw [if_neg (fun h => he_sf h.2.2.2.1), hmu0]
          simp
      have hmu_prod_le1 : |(μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ)| ≤ 1 := by
        rw [abs_mul, abs_mul]
        have h1 : |(μ k0 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := k0)
        have h2 : |(μ a1 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := a1)
        have h3 : |(μ a2 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := a2)
        calc |(μ k0 : ℝ)| * |(μ a1 : ℝ)| * |(μ a2 : ℝ)|
            ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
                h3 (abs_nonneg _) (by norm_num)
          _ = 1 := by ring
      have hlhs_le :
          |(μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ) * (#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℝ) -
            V * volume.real G *
              ∑ e ∈ M0.divisors.filter (· ≤ sieveT1c B),
                sieveTerm d w1.natAbs w2.natAbs M0 k0 a1 a2 e| ≤
          |(#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℝ) -
            V * volume.real G *
              ∑ e ∈ M0.divisors.filter (· ≤ sieveT1c B),
                (μ e : ℝ) * ((nuMod d M0' : ℝ) / (gk : ℝ) ^ 2) *
                  ((qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) /
                    ((e : ℝ) * (Q : ℝ) ^ 3))| := by
        rw [Finset.sum_congr rfl hsieve_fac, ← Finset.mul_sum]
        have hrew : (μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ) *
              (#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℝ) -
            V * volume.real G *
              (((μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ)) *
                ∑ e ∈ M0.divisors.filter (· ≤ sieveT1c B),
                  (μ e : ℝ) * ((nuMod d M0' : ℝ) / (gk : ℝ) ^ 2) *
                    ((qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) /
                      ((e : ℝ) * (Q : ℝ) ^ 3))) =
            ((μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ)) *
              ((#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℝ) -
                V * volume.real G *
                  ∑ e ∈ M0.divisors.filter (· ≤ sieveT1c B),
                    (μ e : ℝ) * ((nuMod d M0' : ℝ) / (gk : ℝ) ^ 2) *
                      ((qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) /
                        ((e : ℝ) * (Q : ℝ) ^ 3))) := by ring
        rw [hrew, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hmu_prod_le1
      refine le_trans hlhs_le ?_
      -- Step 1 (Stage A): 2D slice comparison via abs_baseFiberDiv_StageA
      set U : ℤ := ⌊A * W⌋
      have hU_nn : 0 ≤ U := Int.floor_nonneg.mpr (by positivity)
      set U_cop := (Finset.Icc 1 U).filter (fun u0 : ℤ => Nat.Coprime u0.natAbs M0)
      have hM0'_r : (0 : ℝ) < (M0' : ℝ) := by exact_mod_cast hM0'_pos
      have hQ_r : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
      let _ : NeZero Q := ⟨by omega⟩
      set coeff2D : ℝ :=
        (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / ((M0' : ℝ) ^ 2 * (Q : ℝ) ^ 2)) * (nuMod d M0' : ℝ)
      have hcoeff2D_nn : 0 ≤ coeff2D := by dsimp [coeff2D]; positivity
      let wt_u : ℤ → ℝ := sliceWt2D d B k w1 w2 m0 k0 a1 a2
      have hwt_u_def : ∀ u0 : ℤ, wt_u u0 =
          coeff2D * (#(smallPairFinset d w1 w2 Lu L1 L2 K0 Q (u0 : ZMod Q)) : ℝ) *
            volume.real {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G} := fun _ => rfl
      have hE2D :
          |(#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℝ) - ∑ u0 ∈ U_cop, wt_u u0| ≤
            C_sub * V * (nuMod d M0 : ℝ) *
              (12000 * W ^ 3 * ((k0 * a1 * a2 : ℕ) : ℝ) * (L ^ (20000 : ℕ))⁻¹ +
                3000 * W * ((k0 * a1 * a2 : ℕ) : ℝ) ^ 2 * (L ^ (40000 : ℕ))⁻¹) :=
        abs_baseFiberDiv_StageA hd hB ho hk0_sf ha1_sf ha2_sf ha1_M0 ha2_M0
      -- Step 2: Expand 1_{Coprime u0.natAbs M0} = ∑_{e ∈ M0.divisors, e ∣ u0} μ(e)
      have hmoeb_u : ∑ u0 ∈ U_cop, wt_u u0 =
          ∑ e ∈ M0.divisors, (μ e : ℝ) *
            ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0 := by
        have hlhs_u : ∑ u0 ∈ U_cop, wt_u u0 =
            ∑ u0 ∈ Finset.Icc 1 U,
              (if Nat.gcd u0.natAbs M0 = 1 then (1 : ℝ) else 0) * wt_u u0 := by
          dsimp [U_cop]; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun u0 _ => ?_
          by_cases hc : Nat.Coprime u0.natAbs M0
          · rw [if_pos hc, if_pos (Nat.coprime_iff_gcd_eq_one.mp hc), one_mul]
          · rw [if_neg hc, if_neg (fun hg => hc (Nat.coprime_iff_gcd_eq_one.mpr hg)), zero_mul]
        rw [hlhs_u]
        have hpt_u : ∀ u0 ∈ Finset.Icc 1 U,
            (if Nat.gcd u0.natAbs M0 = 1 then (1 : ℝ) else 0) * wt_u u0 =
              ∑ e ∈ M0.divisors, (if (e : ℤ) ∣ u0 then (μ e : ℝ) * wt_u u0 else 0) := by
          intro u0 _
          have hg_pos : 1 ≤ Nat.gcd u0.natAbs M0 :=
            Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hM0_pos
          rw [← moebius_sum_divisors_eq hg_pos, Finset.sum_mul]
          have hsub_div : (Nat.gcd u0.natAbs M0).divisors =
              M0.divisors.filter (fun e : ℕ => (e : ℤ) ∣ u0) := by
            ext e
            simp only [Nat.mem_divisors, Finset.mem_filter]
            have hM0_ne : M0 ≠ 0 := by omega
            have hg_ne : Nat.gcd u0.natAbs M0 ≠ 0 := by omega
            rw [Nat.dvd_gcd_iff, Int.ofNat_dvd_left]
            tauto
          rw [hsub_div, Finset.sum_filter]
        rw [Finset.sum_congr rfl hpt_u, Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
      -- Split M0.divisors into e ≤ T1c and e > T1c
      set D_lo := M0.divisors.filter (· ≤ sieveT1c B)
      set D_hi := M0.divisors.filter (fun e => sieveT1c B < e)
      have hD_part : M0.divisors = D_lo ∪ D_hi := by
        ext e; simp only [D_lo, D_hi, Finset.mem_union, Finset.mem_filter]
        by_cases h : e ≤ sieveT1c B
        · have : ¬ sieveT1c B < e := not_lt.mpr h; tauto
        · have : sieveT1c B < e := lt_of_not_ge h; tauto
      have hD_disj : Disjoint D_lo D_hi := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        omega
      rw [hD_part, Finset.sum_union hD_disj] at hmoeb_u
      -- Step 2b: Bound the e > T1c tail sum
      have hE_hi :
          |∑ e ∈ D_hi, (μ e : ℝ) *
              ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0| ≤
            4 * C_sub * W ^ 5 * V * (nuMod d M0 : ℝ) * ((1 : ℝ) / (Lu : ℝ)) *
              ∑ e ∈ D_hi, (1 : ℝ) / (e : ℝ) := by
        have hLu_M0 : Nat.Coprime Lu M0 :=
          (ha1_M0.mul_left ha2_M0).coprime_dvd_left (Nat.lcm_dvd_mul a1 a2)
        have hper_e : ∀ e ∈ D_hi,
            |(μ e : ℝ) *
              ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0| ≤
              (4 * C_sub * W ^ 5 * V * (nuMod d M0 : ℝ) * ((1 : ℝ) / (Lu : ℝ))) *
                ((1 : ℝ) / (e : ℝ)) := by
          intro e he
          have he_dvd : e ∣ M0 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
          have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hM0_pos
          have he_Lu : Nat.Coprime e Lu := hLu_M0.symm.coprime_dvd_left he_dvd
          have heLu_pos : 1 ≤ e * Lu := Nat.mul_pos he_pos hLu_pos
          have hwt_nn : ∀ u0 : ℤ, 0 ≤ wt_u u0 := fun u0 => by
            rw [hwt_u_def u0]
            exact mul_nonneg (mul_nonneg hcoeff2D_nn (Nat.cast_nonneg _))
              MeasureTheory.measureReal_nonneg
          have hwt_bound : ∀ u0 : ℤ, wt_u u0 ≤
              if (Lu : ℤ) ∣ u0 then coeff2D * (Q : ℝ) ^ 2 * (4 * W ^ 4) else 0 := fun u0 => by
            rw [hwt_u_def u0]
            by_cases hlu : (Lu : ℤ) ∣ u0
            · rw [if_pos hlu]
              have hSolQ_le : (#(smallPairFinset d w1 w2 Lu L1 L2 K0 Q (u0 : ZMod Q)) : ℝ) ≤
                  (Q : ℝ) ^ 2 := by
                have h1 : #(smallPairFinset d w1 w2 Lu L1 L2 K0 Q (u0 : ZMod Q)) ≤
                    #(smallTripleFinset d w1 w2 Lu L1 L2 K0 Q) := by
                  rw [← sum_card_smallPairFinset d w1 w2 Lu L1 L2 K0]
                  exact Finset.single_le_sum
                    (f := fun ru : ZMod Q => #(smallPairFinset d w1 w2 Lu L1 L2 K0 Q ru))
                    (fun _ _ => Nat.zero_le _)
                    (Finset.mem_univ (u0 : ZMod Q))
                exact_mod_cast le_trans h1 (hcard_Q ▸ hle_Q2)
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left hSolQ_le hcoeff2D_nn)
                (volume_cone3DGood_slice_le k d (decide (0 < m0)) hW1 ((u0 : ℝ) / A))
                MeasureTheory.measureReal_nonneg (mul_nonneg hcoeff2D_nn (sq_nonneg _))
            · rw [if_neg hlu]
              rw [smallPairFinset_eq_empty_of_not_dvd d w1 w2 Lu L1 L2 K0 hQ_pos hLu_dvd_Q hlu,
                Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul]
          have hsub_eLu : ((Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0)).filter
              (fun u0 : ℤ => (Lu : ℤ) ∣ u0) ⊆
              (Finset.Icc 1 U).filter (fun u0 : ℤ => ((e * Lu : ℕ) : ℤ) ∣ u0) := by
            intro u0 hu0
            rcases Finset.mem_filter.mp hu0 with ⟨hu_e, hlu⟩
            rcases Finset.mem_filter.mp hu_e with ⟨hbox, he_u⟩
            refine Finset.mem_filter.mpr ⟨hbox, ?_⟩
            exact Int.ofNat_dvd_left.mpr
              (he_Lu.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp he_u)
                (Int.ofNat_dvd_left.mp hlu))
          have hcard_eLu : ((#((Finset.Icc 1 U).filter
              (fun u0 : ℤ => ((e * Lu : ℕ) : ℤ) ∣ u0)) : ℕ) : ℝ) ≤
              A * W / ((e : ℝ) * (Lu : ℝ)) := by
            calc ((#((Finset.Icc 1 U).filter
                    (fun u0 : ℤ => ((e * Lu : ℕ) : ℤ) ∣ u0)) : ℕ) : ℝ)
                ≤ (U : ℝ) / ((e * Lu : ℕ) : ℝ) := card_pos_mult_Icc_le heLu_pos hU_nn
              _ ≤ A * W / ((e * Lu : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right (Int.floor_le (A * W)) (by positivity)
              _ = A * W / ((e : ℝ) * (Lu : ℝ)) := by push_cast; rfl
          have hmu_e : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := e)
          have hsum_u_le : ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0 ≤
              (coeff2D * (Q : ℝ) ^ 2 * (4 * W ^ 4)) * (A * W / ((e : ℝ) * (Lu : ℝ))) := by
            calc ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0
                ≤ ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0),
                    (if (Lu : ℤ) ∣ u0 then coeff2D * (Q : ℝ) ^ 2 * (4 * W ^ 4) else 0) :=
                  Finset.sum_le_sum fun u0 _ => hwt_bound u0
              _ = ∑ _u0 ∈ ((Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0)).filter
                    (fun u0 : ℤ => (Lu : ℤ) ∣ u0),
                    (coeff2D * (Q : ℝ) ^ 2 * (4 * W ^ 4)) := (Finset.sum_filter _ _).symm
              _ ≤ ∑ _u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => ((e * Lu : ℕ) : ℤ) ∣ u0),
                    (coeff2D * (Q : ℝ) ^ 2 * (4 * W ^ 4)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_eLu (fun _ _ _ => by positivity)
              _ = (coeff2D * (Q : ℝ) ^ 2 * (4 * W ^ 4)) *
                    ((#((Finset.Icc 1 U).filter
                      (fun u0 : ℤ => ((e * Lu : ℕ) : ℤ) ∣ u0)) : ℕ) : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
              _ ≤ (coeff2D * (Q : ℝ) ^ 2 * (4 * W ^ 4)) * (A * W / ((e : ℝ) * (Lu : ℝ))) :=
                  mul_le_mul_of_nonneg_left hcard_eLu (by positivity)
          have hcoeff_le : coeff2D * (Q : ℝ) ^ 2 ≤
              (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2) * (C_sub * (nuMod d M0 : ℝ)) := by
            have hM0_le_M0' : (M0 : ℝ) ^ 2 ≤ (M0' : ℝ) ^ 2 := by
              dsimp [M0']; push_cast
              exact pow_le_pow_left₀ hM0_r.le
                (le_mul_of_one_le_right hM0_r.le (by exact_mod_cast hgk_pos)) 2
            calc coeff2D * (Q : ℝ) ^ 2
                = (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (M0' : ℝ) ^ 2) * (nuMod d M0' : ℝ) := by
                  dsimp [coeff2D]; field_simp [hM0'_r.ne', hQ_r.ne']
              _ ≤ (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2) * (C_sub * (nuMod d M0 : ℝ)) :=
                  mul_le_mul (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM0_r) hM0_le_M0')
                    hnu_M0' (Nat.cast_nonneg _) (by positivity)
          have he_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
          have hLu_r : (0 : ℝ) < (Lu : ℝ) := by exact_mod_cast hLu_pos
          rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun u0 _ => hwt_nn u0)]
          calc |(μ e : ℝ)| * ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0
              ≤ 1 * ((coeff2D * (Q : ℝ) ^ 2 * (4 * W ^ 4)) * (A * W / ((e : ℝ) * (Lu : ℝ)))) :=
                mul_le_mul hmu_e hsum_u_le
                  (Finset.sum_nonneg fun u0 _ => hwt_nn u0) zero_le_one
            _ ≤ ((A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2) * (C_sub * (nuMod d M0 : ℝ)) *
                  (4 * W ^ 4)) * (A * W / ((e : ℝ) * (Lu : ℝ))) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)) (by positivity)
            _ = 4 * C_sub * W ^ 5 * (A ^ 3 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2) *
                  (nuMod d M0 : ℝ) * ((1 : ℝ) / (Lu : ℝ)) * ((1 : ℝ) / (e : ℝ)) := by
                field_simp [hM0_r.ne', he_r.ne', hLu_r.ne']
            _ = (4 * C_sub * W ^ 5 * V * (nuMod d M0 : ℝ) * ((1 : ℝ) / (Lu : ℝ))) *
                  ((1 : ℝ) / (e : ℝ)) := by rw [hA3_vol]
        calc |∑ e ∈ D_hi, (μ e : ℝ) *
                ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0|
            ≤ ∑ e ∈ D_hi, |(μ e : ℝ) *
                ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ e ∈ D_hi,
                (4 * C_sub * W ^ 5 * V * (nuMod d M0 : ℝ) * ((1 : ℝ) / (Lu : ℝ))) *
                  ((1 : ℝ) / (e : ℝ)) :=
              Finset.sum_le_sum hper_e
          _ = 4 * C_sub * W ^ 5 * V * (nuMod d M0 : ℝ) * ((1 : ℝ) / (Lu : ℝ)) *
                ∑ e ∈ D_hi, (1 : ℝ) / (e : ℝ) := (Finset.mul_sum _ _ _).symm
      -- Step 3 (Stage B): 1D comparison on D_lo (e ≤ T1c)
      have hE_lo :
          |(∑ e ∈ D_lo, (μ e : ℝ) *
              ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0) -
            V * volume.real G *
              ∑ e ∈ D_lo,
                (μ e : ℝ) * ((nuMod d M0' : ℝ) / (gk : ℝ) ^ 2) *
                  ((qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) /
                    ((e : ℝ) * (Q : ℝ) ^ 3))| ≤
          C_sub * V * (nuMod d M0 : ℝ) *
            (12000 * (sieveT1c B : ℝ) * W ^ 4 * (L ^ (20000 : ℕ))⁻¹) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hper_lo : ∀ e ∈ D_lo,
            |(μ e : ℝ) *
                (∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0) -
              V * volume.real G *
                ((μ e : ℝ) * ((nuMod d M0' : ℝ) / (gk : ℝ) ^ 2) *
                  ((qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) /
                    ((e : ℝ) * (Q : ℝ) ^ 3)))| ≤
            C_sub * V * (nuMod d M0 : ℝ) * (12000 * W ^ 4 * (L ^ (20000 : ℕ))⁻¹) := by
          intro e he
          have he_dvd : e ∣ M0 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
          have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hM0_pos
          have he_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
          have hgk_r : (0 : ℝ) < (gk : ℝ) := by exact_mod_cast hgk_pos
          have hcop_eQ : Nat.Coprime e Q := hQ_M0.symm.coprime_dvd_left he_dvd
          set P0 : ℕ := e * Q
          have hP0_pos : 1 ≤ P0 := Nat.mul_pos he_pos hQ_pos
          let _ : NeZero e := ⟨by omega⟩
          let _ : NeZero P0 := ⟨by omega⟩
          let eCRT0 : ZMod P0 ≃+* ZMod e × ZMod Q := ZMod.chineseRemainder hcop_eQ
          -- Partition u0 ∈ Icc 1 U with e ∣ u0 by ru := (u0 : ZMod Q)
          let U_ru : ZMod Q → Finset ℤ := fun ru =>
            (Finset.Icc 1 U).filter (fun u0 : ℤ => (u0 : ZMod P0) = eCRT0.symm (0, ru))
          have hfilt_eq : ∀ ru : ZMod Q,
              ((Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0)).filter
                (fun u0 : ℤ => (u0 : ZMod Q) = ru) = U_ru ru := fun ru => by
            ext u0
            simp only [U_ru, Finset.mem_filter]
            refine ⟨fun ⟨⟨hbox, he_u⟩, hru⟩ => ⟨hbox, ?_⟩, fun ⟨hbox, hcrt⟩ => ?_⟩
            · apply eCRT0.injective
              rw [eCRT0.apply_symm_apply, map_intCast]
              exact Prod.ext ((ZMod.intCast_zmod_eq_zero_iff_dvd u0 e).mpr he_u) hru
            · have hmap : eCRT0 (u0 : ZMod P0) = (0, ru) := by
                rw [hcrt, eCRT0.apply_symm_apply]
              rw [map_intCast] at hmap
              exact ⟨⟨hbox, (ZMod.intCast_zmod_eq_zero_iff_dvd u0 e).mp
                (Prod.mk.injEq _ _ _ _ |>.mp hmap).1⟩,
                (Prod.mk.injEq _ _ _ _ |>.mp hmap).2⟩
          have hpart_ru :
              ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0 =
                coeff2D * ∑ ru : ZMod Q,
                  (#(smallPairFinset d w1 w2 Lu L1 L2 K0 Q ru) : ℝ) *
                    ∑ u0 ∈ U_ru ru, volume.real {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G} := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun u0 : ℤ => (u0 : ZMod Q)) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ru _ => ?_
            rw [hfilt_eq ru, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u0 hu0 => ?_
            have hru_eq : (u0 : ZMod Q) = ru := by
              have hcrt := (Finset.mem_filter.mp hu0).2
              have hmap : eCRT0 (u0 : ZMod P0) = (0, ru) := by
                rw [hcrt, eCRT0.apply_symm_apply]
              rw [map_intCast] at hmap
              exact (Prod.mk.injEq _ _ _ _ |>.mp hmap).2
            rw [hwt_u_def u0, hru_eq]; ring
          have hmain_ru :
              V * volume.real G *
                (((nuMod d M0' : ℝ) / (gk : ℝ) ^ 2) *
                  ((qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) /
                    ((e : ℝ) * (Q : ℝ) ^ 3))) =
              coeff2D * ∑ ru : ZMod Q,
                (#(smallPairFinset d w1 w2 Lu L1 L2 K0 Q ru) : ℝ) *
                  ((A / (P0 : ℝ)) * volume.real G) := by
            have hsum_Q : (∑ ru : ZMod Q,
                (#(smallPairFinset d w1 w2 Lu L1 L2 K0 Q ru) : ℝ)) =
                (qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) := by
              rw [← Nat.cast_sum, sum_card_smallPairFinset, hcard_Q]
            rw [← Finset.sum_mul, hsum_Q]
            dsimp [coeff2D, M0', P0]
            rw [← hA3_vol]
            push_cast
            field_simp [hM0_r.ne', hgk_r.ne', he_r.ne', hQ_r.ne']
          have hmu_e : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := e)
          have hfac_e :
              (μ e : ℝ) *
                  (∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0) -
                V * volume.real G *
                  ((μ e : ℝ) * ((nuMod d M0' : ℝ) / (gk : ℝ) ^ 2) *
                    ((qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) /
                      ((e : ℝ) * (Q : ℝ) ^ 3))) =
              (μ e : ℝ) *
                ((∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0) -
                  V * volume.real G *
                    (((nuMod d M0' : ℝ) / (gk : ℝ) ^ 2) *
                      ((qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) /
                        ((e : ℝ) * (Q : ℝ) ^ 3)))) := by ring
          rw [hfac_e, abs_mul]
          refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hmu_e) ?_
          rw [hpart_ru, hmain_ru, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_nonneg hcoeff2D_nn]
          have hsum_1D :
              |∑ ru : ZMod Q,
                  ((#(smallPairFinset d w1 w2 Lu L1 L2 K0 Q ru) : ℝ) *
                    (∑ u0 ∈ U_ru ru, volume.real {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G}) -
                   (#(smallPairFinset d w1 w2 Lu L1 L2 K0 Q ru) : ℝ) *
                    ((A / (P0 : ℝ)) * volume.real G))| ≤
              (Q : ℝ) ^ 2 * (12000 * W ^ 4) := by
            calc |∑ ru : ZMod Q, _|
                ≤ ∑ ru : ZMod Q,
                    |(#(smallPairFinset d w1 w2 Lu L1 L2 K0 Q ru) : ℝ) *
                      ((∑ u0 ∈ U_ru ru, volume.real {p : ℝ × ℝ | ((u0 : ℝ) / A, p) ∈ G}) -
                        (A / (P0 : ℝ)) * volume.real G)| := by
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _)
                    (le_of_eq (Finset.sum_congr rfl fun _ _ => by rw [← mul_sub]))
              _ ≤ ∑ ru : ZMod Q,
                    (#(smallPairFinset d w1 w2 Lu L1 L2 K0 Q ru) : ℝ) * (12000 * W ^ 4) := by
                  refine Finset.sum_le_sum fun ru _ => ?_
                  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                  exact mul_le_mul_of_nonneg_left
                    (sum_ap1D_sliceVol_cone3DGood_approx hB ho.1 hP0_pos (eCRT0.symm (0, ru)))
                    (Nat.cast_nonneg _)
              _ = (qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) * (12000 * W ^ 4) := by
                  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_card_smallPairFinset, hcard_Q]
              _ ≤ (Q : ℝ) ^ 2 * (12000 * W ^ 4) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hle_Q2) (by positivity)
          have hA2_V : A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (M0' : ℝ) ^ 2 ≤
              V * (L ^ (20000 : ℕ))⁻¹ := by
            have hM0_le_M0' : (M0 : ℝ) ^ 2 ≤ (M0' : ℝ) ^ 2 := by
              dsimp [M0']; push_cast
              exact pow_le_pow_left₀ hM0_r.le
                (le_mul_of_one_le_right hM0_r.le (by exact_mod_cast hgk_pos)) 2
            have h1 : A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2 = V * A⁻¹ := by
              rw [← hA3_vol]; field_simp [hA_pos.ne', hM0_r.ne']
            calc A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (M0' : ℝ) ^ 2
                ≤ A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (M0 : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM0_r) hM0_le_M0'
              _ = V * A⁻¹ := h1
              _ ≤ V * (L ^ (20000 : ℕ))⁻¹ := mul_le_mul_of_nonneg_left h_inv_A hV_pos.le
          calc coeff2D * |∑ ru : ZMod Q, _|
              ≤ coeff2D * ((Q : ℝ) ^ 2 * (12000 * W ^ 4)) :=
                mul_le_mul_of_nonneg_left hsum_1D hcoeff2D_nn
            _ = (A ^ 2 * (w1 : ℝ) * (w2 : ℝ) / (M0' : ℝ) ^ 2) *
                  (nuMod d M0' : ℝ) * (12000 * W ^ 4) := by
                dsimp [coeff2D]; field_simp [hM0'_r.ne', hQ_r.ne']
            _ ≤ (V * (L ^ (20000 : ℕ))⁻¹) * (C_sub * (nuMod d M0 : ℝ)) * (12000 * W ^ 4) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hA2_V hnu_M0' (Nat.cast_nonneg _) (by positivity))
                  (by positivity)
            _ = C_sub * V * (nuMod d M0 : ℝ) * (12000 * W ^ 4 * (L ^ (20000 : ℕ))⁻¹) := by ring
        have hD_lo_card : (#D_lo : ℝ) ≤ (sieveT1c B : ℝ) := by
          have hsub_lo : D_lo ⊆ Finset.Icc 1 (sieveT1c B) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨hdiv, hle⟩
            exact Finset.mem_Icc.mpr
              ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdiv) hM0_pos, hle⟩
          calc (#D_lo : ℝ) ≤ (#(Finset.Icc 1 (sieveT1c B)) : ℝ) :=
                by exact_mod_cast Finset.card_le_card hsub_lo
            _ = (sieveT1c B : ℝ) := by simp
        calc |∑ e ∈ D_lo, _|
            ≤ ∑ e ∈ D_lo, |(μ e : ℝ) *
                (∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0) -
              V * volume.real G *
                ((μ e : ℝ) * ((nuMod d M0' : ℝ) / (gk : ℝ) ^ 2) *
                  ((qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) /
                    ((e : ℝ) * (Q : ℝ) ^ 3)))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e ∈ D_lo,
                C_sub * V * (nuMod d M0 : ℝ) * (12000 * W ^ 4 * (L ^ (20000 : ℕ))⁻¹) :=
              Finset.sum_le_sum hper_lo
          _ = (#D_lo : ℝ) *
                (C_sub * V * (nuMod d M0 : ℝ) * (12000 * W ^ 4 * (L ^ (20000 : ℕ))⁻¹)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (sieveT1c B : ℝ) *
                (C_sub * V * (nuMod d M0 : ℝ) * (12000 * W ^ 4 * (L ^ (20000 : ℕ))⁻¹)) :=
              mul_le_mul_of_nonneg_right hD_lo_card (by positivity)
          _ = C_sub * V * (nuMod d M0 : ℝ) *
                (12000 * (sieveT1c B : ℝ) * W ^ 4 * (L ^ (20000 : ℕ))⁻¹) := by ring
      -- Combine E_2D, E_hi, and E_lo via triangle inequality!
      set main_lo := V * volume.real G *
        ∑ e ∈ D_lo, (μ e : ℝ) * ((nuMod d M0' : ℝ) / (gk : ℝ) ^ 2) *
          ((qRadTripleCount d w1.natAbs w2.natAbs M0 k0 a1 a2 : ℝ) / ((e : ℝ) * (Q : ℝ) ^ 3))
      set sum_lo := ∑ e ∈ D_lo, (μ e : ℝ) *
        ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0
      set sum_hi := ∑ e ∈ D_hi, (μ e : ℝ) *
        ∑ u0 ∈ (Finset.Icc 1 U).filter (fun u0 : ℤ => (e : ℤ) ∣ u0), wt_u u0
      have htri : |(#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℝ) - main_lo| ≤
          |(#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℝ) - (sum_lo + sum_hi)| +
            |sum_lo - main_lo| + |sum_hi| := by
        have h1 := abs_sub_le (#(baseFiberDiv d B k w1 w2 m0 k0 a1 a2) : ℝ)
          (sum_lo + sum_hi) main_lo
        have h2 : |(sum_lo + sum_hi) - main_lo| ≤ |sum_lo - main_lo| + |sum_hi| := by
          have : (sum_lo + sum_hi) - main_lo = (sum_lo - main_lo) + sum_hi := by ring
          rw [this]; exact abs_add_le _ _
        linarith
      rw [← hmoeb_u] at htri
      linarith only [htri, hE2D, hE_lo, hE_hi]
    · have hemp : baseFiberDiv d B k w1 w2 m0 k0 a1 a2 = ∅ :=
        baseFiberDiv_eq_empty_of_not_coprime hcop12
      have hs0 : ∑ e ∈ M0.divisors.filter (· ≤ sieveT1c B),
          sieveTerm d w1.natAbs w2.natAbs M0 k0 a1 a2 e = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        unfold sieveTerm
        rw [if_neg (fun h => hcop12 ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩)]
      rw [hemp, hs0, Finset.card_empty, Nat.cast_zero, mul_zero, mul_zero, sub_zero, abs_zero]
      exact hrhs_nn
  · have hmu0 : (μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ) = 0 := by
      by_cases hk : Squarefree k0
      · by_cases ha1 : Squarefree a1
        · have ha2 : ¬ Squarefree a2 := fun h => hsf ⟨hk, ha1, h⟩
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree ha2]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree ha1]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk]; simp
    have hs0 : ∑ e ∈ M0.divisors.filter (· ≤ sieveT1c B),
        sieveTerm d w1.natAbs w2.natAbs M0 k0 a1 a2 e = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      unfold sieveTerm
      rw [if_neg (fun h => hsf ⟨h.1, h.2.1, h.2.2.1⟩)]
    rw [hmu0, hs0, zero_mul, mul_zero, sub_zero, abs_zero]
    exact hrhs_nn

/-- Global Stage-A + Möbius-`e` + Stage-B transition from the truncated `(k₀, a₁, a₂)` lattice
count `baseFiberDiv` to the 4-tuple truncated local sieve sum weighted by `Cone3DGood` volume. -/
theorem abs_k0_a1_a2_sieve_sub_trunc_cone_le {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C_sieve3 : ℝ, 0 < C_sieve3 ∧ ∀ (k : Fin 3) (B : ℝ), 16 ≤ B →
      |∑ o ∈ outerPolytopeFinset B (shaveT3 B),
        ((∑ k0 ∈ Finset.Icc 1 (sieveT0 B),
            ∑ a1 ∈ Finset.Icc 1 (sieveT1a B),
              ∑ a2 ∈ Finset.Icc 1 (sieveT1b B),
                (μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ) *
                  (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ)) -
          (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
            volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) *
            ∑ k0 ∈ Finset.Icc 1 (sieveT0 B),
              ∑ a1 ∈ Finset.Icc 1 (sieveT1a B),
                ∑ a2 ∈ Finset.Icc 1 (sieveT1b B),
                  ∑ e ∈ o.2.2.natAbs.divisors.filter (· ≤ sieveT1c B),
                    sieveTerm d o.1.natAbs o.2.1.natAbs o.2.2.natAbs k0 a1 a2 e)| ≤
        C_sieve3 * B := by
  have hd_ne : d ≠ 0 := fun h0 => hd (h0 ▸ IsSquare.zero)
  set C_sub : ℝ := ((4 * d.natAbs : ℝ) ^ (4 * d.natAbs))
  have hC_sub_pos : 0 < C_sub := by
    have : 1 ≤ 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd_ne; omega
    dsimp [C_sub]; positivity
  obtain ⟨C_opoly, hC_opoly_pos, hopoly_le⟩ := sum_outerPolytope_nuMod_div_le hd
  obtain ⟨C_rpow, hC_rpow_pos, hsum_rpow⟩ :=
    sum_nuMod_rpow_neg_le hd (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨C_nulog, hC_nulog_pos, hsum_nulog⟩ := sum_nuMod_div_le_log hd
  set C_lcm : ℝ := (2801 : ℝ) ^ 2 * 5601
  set C_part1 : ℝ := 27000 * C_sub * C_opoly
  set C_part2 : ℝ := 4 * C_sub * C_lcm * (96 * C_sub * C_rpow * C_nulog)
  refine ⟨C_part1 + C_part2, by positivity, fun k B hB => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hL2 : 2 < Real.log B := hcut.1
  have hL1 : 1 ≤ Real.log B := by linarith
  have hT3_ge1 : 1 ≤ shaveT3 B := hcut.2.2.2.2.1
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  set W : ℝ := cuspW B
  set T0 : ℕ := sieveT0 B
  set T1a : ℕ := sieveT1a B
  set T1b : ℕ := sieveT1b B
  set T1c : ℕ := sieveT1c B
  have hT0_hi : (T0 : ℝ) ≤ L ^ (400 : ℕ) := hcut.2.2.2.2.2.2.2.2.1
  have hT1a_pos : 1 ≤ T1a := hcut.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT1a_hi : (T1a : ℝ) ≤ L ^ (2800 : ℕ) := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT1b_pos : 1 ≤ T1b := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT1b_hi : (T1b : ℝ) ≤ L ^ (5600 : ℕ) := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT1c_lo : L ^ (8400 : ℕ) / 32 ≤ (T1c : ℝ) := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT1c_hi : (T1c : ℝ) ≤ L ^ (8400 : ℕ) := hcut.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  set OSet := outerPolytopeFinset B (shaveT3 B)
  -- Per-(o, k0, a1, a2) bound simplified on the truncated box
  have hper_quad : ∀ o ∈ OSet, ∀ k0 ∈ Finset.Icc 1 T0, ∀ a1 ∈ Finset.Icc 1 T1a,
      ∀ a2 ∈ Finset.Icc 1 T1b,
        |((μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ) *
            (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ)) -
          (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
            volume.real (Cone3DGood k d (decide (0 < o.2.2)) W (sliverT2 B)) *
            ∑ e ∈ o.2.2.natAbs.divisors.filter (· ≤ T1c),
              sieveTerm d o.1.natAbs o.2.1.natAbs o.2.2.natAbs k0 a1 a2 e| ≤
        (C_sub * (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
          (nuMod d o.2.2.natAbs : ℝ) * (27000 * (L ^ (10000 : ℕ))⁻¹)) +
        (4 * C_sub * W ^ 5 * (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
          (nuMod d o.2.2.natAbs : ℝ) * ((1 : ℝ) / (Nat.lcm a1 a2 : ℝ)) *
          ∑ e ∈ o.2.2.natAbs.divisors.filter (fun e => T1c < e), (1 : ℝ) / (e : ℝ)) := by
    intro o ho_mem k0 hk0 a1 ha1 a2 ha2
    have ho : IsOuterPolytope B (shaveT3 B) o.1 o.2.1 o.2.2 :=
      (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
    have hstep := abs_baseFiberDiv_sub_sieveTerm_le hd_ne (k := k) hB ho k0 a1 a2
    dsimp only at hstep
    have hprod_le : ((k0 * a1 * a2 : ℕ) : ℝ) ≤ L ^ (8800 : ℕ) := by
      push_cast
      have hk0_r : (k0 : ℝ) ≤ L ^ (400 : ℕ) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hk0).2) hT0_hi
      have ha1_r : (a1 : ℝ) ≤ L ^ (2800 : ℕ) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp ha1).2) hT1a_hi
      have ha2_r : (a2 : ℝ) ≤ L ^ (5600 : ℕ) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp ha2).2) hT1b_hi
      calc (k0 : ℝ) * (a1 : ℝ) * (a2 : ℝ)
          ≤ L ^ (400 : ℕ) * L ^ (2800 : ℕ) * L ^ (5600 : ℕ) :=
            mul_le_mul (mul_le_mul hk0_r ha1_r (by positivity) (by positivity))
              ha2_r (by positivity) (by positivity)
        _ = L ^ (8800 : ℕ) := by ring
    have hW_eq : W = L ^ (400 : ℕ) := rfl
    have h1 : 12000 * W ^ 3 * ((k0 * a1 * a2 : ℕ) : ℝ) * (L ^ (20000 : ℕ))⁻¹ ≤
        12000 * (L ^ (10000 : ℕ))⁻¹ := by
      calc 12000 * W ^ 3 * ((k0 * a1 * a2 : ℕ) : ℝ) * (L ^ (20000 : ℕ))⁻¹
          ≤ 12000 * (L ^ (400 : ℕ)) ^ 3 * L ^ (8800 : ℕ) * (L ^ (20000 : ℕ))⁻¹ := by
            rw [hW_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (by positivity)
        _ = 12000 * (L ^ (10000 : ℕ) * (L ^ (20000 : ℕ))⁻¹) := by ring
        _ = 12000 * (L ^ (10000 : ℕ))⁻¹ := by
            have hL10k : L ^ (10000 : ℕ) ≠ 0 := by positivity
            rw [show (20000 : ℕ) = 10000 + 10000 by norm_num, pow_add, mul_inv]
            field_simp [hL10k]
    have h2 : 3000 * W * ((k0 * a1 * a2 : ℕ) : ℝ) ^ 2 * (L ^ (40000 : ℕ))⁻¹ ≤
        3000 * (L ^ (10000 : ℕ))⁻¹ := by
      have hsq : ((k0 * a1 * a2 : ℕ) : ℝ) ^ 2 ≤ (L ^ (8800 : ℕ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hprod_le 2
      have hpow_le : L ^ (28000 : ℕ) ≤ L ^ (40000 : ℕ) :=
        pow_le_pow_right₀ hL1 (by omega)
      calc 3000 * W * ((k0 * a1 * a2 : ℕ) : ℝ) ^ 2 * (L ^ (40000 : ℕ))⁻¹
          ≤ 3000 * L ^ (400 : ℕ) * (L ^ (8800 : ℕ)) ^ 2 * (L ^ (40000 : ℕ))⁻¹ := by
            rw [hW_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
        _ ≤ 3000 * L ^ (400 : ℕ) * (L ^ (8800 : ℕ)) ^ 2 * (L ^ (28000 : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_left
              (inv_anti₀ (by positivity) hpow_le) (by positivity)
        _ = 3000 * (L ^ (18000 : ℕ) * (L ^ (28000 : ℕ))⁻¹) := by ring
        _ = 3000 * (L ^ (10000 : ℕ))⁻¹ := by
            have hL18k : L ^ (18000 : ℕ) ≠ 0 := by positivity
            rw [show (28000 : ℕ) = 18000 + 10000 by norm_num, pow_add, mul_inv]
            field_simp [hL18k]
    have h3 : 12000 * (T1c : ℝ) * W ^ 4 * (L ^ (20000 : ℕ))⁻¹ ≤
        12000 * (L ^ (10000 : ℕ))⁻¹ := by
      calc 12000 * (T1c : ℝ) * W ^ 4 * (L ^ (20000 : ℕ))⁻¹
          ≤ 12000 * L ^ (8400 : ℕ) * (L ^ (400 : ℕ)) ^ 4 * (L ^ (20000 : ℕ))⁻¹ := by
            rw [hW_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hT1c_hi (by norm_num)) (by positivity))
              (by positivity)
        _ = 12000 * (L ^ (10000 : ℕ) * (L ^ (20000 : ℕ))⁻¹) := by ring
        _ = 12000 * (L ^ (10000 : ℕ))⁻¹ := by
            have hL10k : L ^ (10000 : ℕ) ≠ 0 := by positivity
            rw [show (20000 : ℕ) = 10000 + 10000 by norm_num, pow_add, mul_inv]
            field_simp [hL10k]
    have hV_nn : 0 ≤ C_sub * (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
        (nuMod d o.2.2.natAbs : ℝ) := by
      have hw1_r : (0 : ℝ) < (o.1 : ℝ) := Int.cast_pos.mpr ho.1.1
      have hw2_r : (0 : ℝ) < (o.2.1 : ℝ) := Int.cast_pos.mpr ho.1.2.1
      have hm0_r : (0 : ℝ) < (o.2.2.natAbs : ℝ) :=
        by exact_mod_cast Int.natAbs_pos.mpr ho.1.2.2.1
      positivity
    refine le_trans hstep (add_le_add_left ?_ _)
    exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3]) hV_nn
  -- Bound Part 1 summed over (o, k0, a1, a2)
  have hcard_box : (#(Finset.Icc 1 T0) : ℝ) * (#(Finset.Icc 1 T1a) : ℝ) *
      (#(Finset.Icc 1 T1b) : ℝ) ≤ L ^ (8800 : ℕ) := by
    have hc0 : (#(Finset.Icc 1 T0) : ℝ) = (T0 : ℝ) := by simp
    have hca : (#(Finset.Icc 1 T1a) : ℝ) = (T1a : ℝ) := by simp
    have hcb : (#(Finset.Icc 1 T1b) : ℝ) = (T1b : ℝ) := by simp
    rw [hc0, hca, hcb]
    calc (T0 : ℝ) * (T1a : ℝ) * (T1b : ℝ)
        ≤ L ^ (400 : ℕ) * L ^ (2800 : ℕ) * L ^ (5600 : ℕ) :=
          mul_le_mul (mul_le_mul hT0_hi hT1a_hi (by positivity) (by positivity))
            hT1b_hi (by positivity) (by positivity)
      _ = L ^ (8800 : ℕ) := by ring
  have hpart1_sum :
      ∑ o ∈ OSet, ∑ _k0 ∈ Finset.Icc 1 T0, ∑ _a1 ∈ Finset.Icc 1 T1a,
        ∑ _a2 ∈ Finset.Icc 1 T1b,
          (C_sub * (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
            (nuMod d o.2.2.natAbs : ℝ) * (27000 * (L ^ (10000 : ℕ))⁻¹)) ≤
      C_part1 * B := by
    have hrew : ∑ o ∈ OSet, ∑ _k0 ∈ Finset.Icc 1 T0, ∑ _a1 ∈ Finset.Icc 1 T1a,
        ∑ _a2 ∈ Finset.Icc 1 T1b,
          (C_sub * (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
            (nuMod d o.2.2.natAbs : ℝ) * (27000 * (L ^ (10000 : ℕ))⁻¹)) =
        ((#(Finset.Icc 1 T0) : ℝ) * (#(Finset.Icc 1 T1a) : ℝ) * (#(Finset.Icc 1 T1b) : ℝ)) *
          (27000 * C_sub * B * (L ^ (10000 : ℕ))⁻¹) *
          ∑ o ∈ OSet,
            (nuMod d o.2.2.natAbs : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hrew]
    have hdecay1 : L ^ (8800 : ℕ) * (L ^ (10000 : ℕ))⁻¹ * L ^ 3 ≤ 1 := by
      have h1 : L ^ (8800 : ℕ) * (L ^ (10000 : ℕ))⁻¹ * L ^ 3 =
          L ^ (8803 : ℕ) / L ^ (10000 : ℕ) := by
        have hL10k : L ^ (10000 : ℕ) ≠ 0 := by positivity
        field_simp [hL10k]
      rw [h1, div_le_one (by positivity)]
      exact pow_le_pow_right₀ hL1 (by omega)
    calc ((#(Finset.Icc 1 T0) : ℝ) * (#(Finset.Icc 1 T1a) : ℝ) * (#(Finset.Icc 1 T1b) : ℝ)) *
            (27000 * C_sub * B * (L ^ (10000 : ℕ))⁻¹) *
            ∑ o ∈ OSet,
              (nuMod d o.2.2.natAbs : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))
        ≤ L ^ (8800 : ℕ) * (27000 * C_sub * B * (L ^ (10000 : ℕ))⁻¹) * (C_opoly * L ^ 3) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_right hcard_box (by positivity))
            (hopoly_le B hB)
            (Finset.sum_nonneg fun o ho_mem => by
              have ho := (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
              have : (0 : ℝ) < (o.1 : ℝ) := Int.cast_pos.mpr ho.1.1
              have : (0 : ℝ) < (o.2.1 : ℝ) := Int.cast_pos.mpr ho.1.2.1
              positivity)
            (by positivity)
      _ = (27000 * C_sub * C_opoly * B) * (L ^ (8800 : ℕ) * (L ^ (10000 : ℕ))⁻¹ * L ^ 3) := by
          ring
      _ ≤ (27000 * C_sub * C_opoly * B) * 1 :=
          mul_le_mul_of_nonneg_left hdecay1 (by positivity)
      _ = C_part1 * B := by dsimp [C_part1]; ring
  -- Bound Part 2 summed over (o, k0, a1, a2)
  have hlcm_box :
      ∑ _k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
        (1 : ℝ) / (Nat.lcm a1 a2 : ℝ) ≤ C_lcm * L ^ (403 : ℕ) := by
    have hlog_L : Real.log L ≤ L := by
      have := Real.log_le_sub_one_of_pos hL_pos; linarith
    have hlog_T1a : Real.log (T1a : ℝ) + 1 ≤ 2801 * L := by
      calc Real.log (T1a : ℝ) + 1
          ≤ Real.log (L ^ (2800 : ℕ)) + 1 :=
            add_le_add_left (Real.log_le_log (by exact_mod_cast hT1a_pos) hT1a_hi) 1
        _ = 2800 * Real.log L + 1 := by rw [Real.log_pow]; norm_num
        _ ≤ 2800 * L + L := add_le_add (mul_le_mul_of_nonneg_left hlog_L (by norm_num)) hL1
        _ = 2801 * L := by ring
    have hlog_T1b : Real.log (T1b : ℝ) + 1 ≤ 5601 * L := by
      calc Real.log (T1b : ℝ) + 1
          ≤ Real.log (L ^ (5600 : ℕ)) + 1 :=
            add_le_add_left (Real.log_le_log (by exact_mod_cast hT1b_pos) hT1b_hi) 1
        _ = 5600 * Real.log L + 1 := by rw [Real.log_pow]; norm_num
        _ ≤ 5600 * L + L := add_le_add (mul_le_mul_of_nonneg_left hlog_L (by norm_num)) hL1
        _ = 5601 * L := by ring
    have hlcm12 : ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
        (1 : ℝ) / (Nat.lcm a1 a2 : ℝ) ≤ (2801 * L) ^ 2 * (5601 * L) := by
      calc ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b, (1 : ℝ) / (Nat.lcm a1 a2 : ℝ)
          ≤ (Real.log (T1a : ℝ) + 1) ^ 2 * (Real.log (T1b : ℝ) + 1) :=
            sum_inv_lcm_Icc_le hT1a_pos hT1b_pos
        _ ≤ (2801 * L) ^ 2 * (5601 * L) := by
            have hnn_a : 0 ≤ Real.log (T1a : ℝ) + 1 :=
              add_nonneg (Real.log_nonneg (by exact_mod_cast hT1a_pos)) zero_le_one
            have hnn_b : 0 ≤ Real.log (T1b : ℝ) + 1 :=
              add_nonneg (Real.log_nonneg (by exact_mod_cast hT1b_pos)) zero_le_one
            exact mul_le_mul (pow_le_pow_left₀ hnn_a hlog_T1a 2) hlog_T1b hnn_b (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc0 : (#(Finset.Icc 1 T0) : ℝ) = (T0 : ℝ) := by simp
    rw [hc0]
    calc (T0 : ℝ) * (∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
            (1 : ℝ) / (Nat.lcm a1 a2 : ℝ))
        ≤ L ^ (400 : ℕ) * ((2801 * L) ^ 2 * (5601 * L)) :=
          mul_le_mul hT0_hi hlcm12
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (by positivity)
      _ = C_lcm * L ^ (403 : ℕ) := by dsimp [C_lcm]; ring
  -- Bound the outer (o, e > T1c) sum via injection into NB^4 × Fin 2
  have houter_tail :
      ∑ o ∈ OSet,
        ((1 : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
          (nuMod d o.2.2.natAbs : ℝ) *
          (∑ e ∈ o.2.2.natAbs.divisors.filter (fun e => T1c < e), (1 : ℝ) / (e : ℝ)) ≤
      (96 * C_sub * C_rpow * C_nulog) * L ^ 3 * (L ^ (4200 : ℕ))⁻¹ := by
    set NB : ℕ := ⌊B⌋₊
    have hNB_pos : 1 ≤ NB := Nat.le_floor (by exact_mod_cast hB1)
    have hlog_NB : Real.log (max (NB : ℝ) 1) + 1 ≤ 2 * L := by
      rw [max_eq_left (by exact_mod_cast hNB_pos)]
      have hle : Real.log (NB : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast hNB_pos) (Nat.floor_le hB_pos.le)
      linarith
    let Sig := OSet.sigma (fun o => o.2.2.natAbs.divisors.filter (fun e => T1c < e))
    let Box5 : Finset (ℕ × ℕ × ℕ × ℕ × Fin 2) :=
      Finset.Icc 1 NB ×ˢ (Finset.Icc 1 NB ×ˢ
        (Finset.Icc (T1c + 1) NB ×ˢ (Finset.Icc 1 NB ×ˢ Finset.univ)))
    let ψ : (Σ _o : ℤ × ℤ × ℤ, ℕ) → ℕ × ℕ × ℕ × ℕ × Fin 2 := fun s =>
      (s.1.1.natAbs, s.1.2.1.natAbs, s.2, s.1.2.2.natAbs / s.2,
        if 0 < s.1.2.2 then 0 else 1)
    have hinj_ψ : Set.InjOn ψ (Sig : Set (Σ _o : ℤ × ℤ × ℤ, ℕ)) := by
      rintro ⟨⟨w1a, w2a, m0a⟩, ea⟩ ha ⟨⟨w1b, w2b, m0b⟩, eb⟩ hb heq
      rcases Finset.mem_sigma.mp ha with ⟨ha_o, ha_e⟩
      rcases Finset.mem_sigma.mp hb with ⟨hb_o, hb_e⟩
      have hoa := (mem_outerPolytopeFinset hB1 hT3_ge1).mp ha_o
      have hob := (mem_outerPolytopeFinset hB1 hT3_ge1).mp hb_o
      have hea_dvd : ea ∣ m0a.natAbs := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha_e).1
      have heb_dvd : eb ∣ m0b.natAbs := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb_e).1
      dsimp [ψ] at heq
      rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨h1, h25⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp h25 with ⟨h2, h35⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp h35 with ⟨h3, h45⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp h45 with ⟨h4, h5⟩
      have hw1_eq : w1a = w1b := by
        have : (w1a.natAbs : ℤ) = (w1b.natAbs : ℤ) := congr_arg Nat.cast h1
        rwa [Int.natCast_natAbs, Int.natCast_natAbs,
          abs_of_pos hoa.1.1, abs_of_pos hob.1.1] at this
      have hw2_eq : w2a = w2b := by
        have : (w2a.natAbs : ℤ) = (w2b.natAbs : ℤ) := congr_arg Nat.cast h2
        rwa [Int.natCast_natAbs, Int.natCast_natAbs,
          abs_of_pos hoa.1.2.1, abs_of_pos hob.1.2.1] at this
      have hm0_nat_eq : m0a.natAbs = m0b.natAbs := by
        calc m0a.natAbs = (m0a.natAbs / ea) * ea := (Nat.div_mul_cancel hea_dvd).symm
          _ = (m0b.natAbs / eb) * eb := by rw [h4, h3]
          _ = m0b.natAbs := Nat.div_mul_cancel heb_dvd
      have hm0_eq : m0a = m0b := by
        have habs : |m0a| = |m0b| := by
          have : (m0a.natAbs : ℤ) = (m0b.natAbs : ℤ) := congr_arg Nat.cast hm0_nat_eq
          rwa [Int.natCast_natAbs, Int.natCast_natAbs] at this
        by_cases hpa : 0 < m0a
        · rw [if_pos hpa] at h5
          have hpb : 0 < m0b := by
            by_contra hnb; rw [if_neg hnb] at h5; exact Fin.zero_ne_one h5
          rw [abs_of_pos hpa, abs_of_pos hpb] at habs; exact habs
        · rw [if_neg hpa] at h5
          have hnb : ¬ 0 < m0b := by
            intro hpb; rw [if_pos hpb] at h5; exact Fin.zero_ne_one h5.symm
          have hna : m0a < 0 := lt_of_le_of_ne (not_lt.mp hpa) hoa.1.2.2.1
          have hnb' : m0b < 0 := lt_of_le_of_ne (not_lt.mp hnb) hob.1.2.2.1
          rw [abs_of_neg hna, abs_of_neg hnb'] at habs; linarith
      subst hw1_eq; subst hw2_eq; subst hm0_eq; subst h3; rfl
    have hmaps_ψ : ∀ s ∈ Sig, ψ s ∈ Box5 := by
      rintro ⟨o, e⟩ hs
      rcases Finset.mem_sigma.mp hs with ⟨ho_mem, he_mem⟩
      have ho := (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
      obtain ⟨hw1, hw1_hi, hw2, hw2_hi, hm0_lo, hm0_hi⟩ :=
        outerPolytope_coord_bounds hB1 hT3_ge1 ho
      have hfl_eq : (⌊B⌋ : ℤ) = (NB : ℤ) := (Int.natCast_floor_eq_floor hB_pos.le).symm
      rw [hfl_eq] at hw1_hi hw2_hi hm0_lo hm0_hi
      have hM0_pos : 1 ≤ o.2.2.natAbs := Int.natAbs_pos.mpr ho.1.2.2.1
      have hM0_hi : o.2.2.natAbs ≤ NB := by
        have : (o.2.2.natAbs : ℤ) ≤ (NB : ℤ) := by
          rw [Int.natCast_natAbs, abs_le]; exact ⟨by omega, hm0_hi⟩
        exact_mod_cast this
      rcases Finset.mem_filter.mp he_mem with ⟨he_div, he_gt⟩
      have he_dvd : e ∣ o.2.2.natAbs := Nat.dvd_of_mem_divisors he_div
      have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hM0_pos
      have he_hi : e ≤ NB := le_trans (Nat.le_of_dvd hM0_pos he_dvd) hM0_hi
      dsimp only [Box5, ψ]
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_product]
      refine ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr ho.1.1.ne', ?_⟩,
        Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr ho.1.2.1.ne', ?_⟩,
        Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt he_gt, he_hi⟩,
        Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hM0_pos he_dvd) he_pos,
          le_trans (Nat.div_le_self _ _) hM0_hi⟩,
        Finset.mem_univ _⟩
      · have : (o.1.natAbs : ℤ) ≤ (NB : ℤ) := by
          rw [Int.natCast_natAbs, abs_of_pos hw1]; exact hw1_hi
        exact_mod_cast this
      · have : (o.2.1.natAbs : ℤ) ≤ (NB : ℤ) := by
          rw [Int.natCast_natAbs, abs_of_pos hw2]; exact hw2_hi
        exact_mod_cast this
    let g5 : ℕ × ℕ × ℕ × ℕ × Fin 2 → ℝ := fun q =>
      C_sub * ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) *
        (6 * (L ^ (4200 : ℕ))⁻¹ * (nuMod d q.2.2.1 : ℝ) * (q.2.2.1 : ℝ) ^ (-(3 / 2 : ℝ))) *
        ((nuMod d q.2.2.2.1 : ℝ) / (q.2.2.2.1 : ℝ))
    have hpt_ψ : ∀ s ∈ Sig,
        ((1 : ℝ) / ((s.1.1 : ℝ) * (s.1.2.1 : ℝ) * (s.1.2.2.natAbs : ℝ))) *
          (nuMod d s.1.2.2.natAbs : ℝ) * ((1 : ℝ) / (s.2 : ℝ)) ≤ g5 (ψ s) := by
      rintro ⟨o, e⟩ hs
      rcases Finset.mem_sigma.mp hs with ⟨ho_mem, he_mem⟩
      have ho := (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
      have hM0_pos : 1 ≤ o.2.2.natAbs := Int.natAbs_pos.mpr ho.1.2.2.1
      rcases Finset.mem_filter.mp he_mem with ⟨he_div, he_gt⟩
      have he_dvd : e ∣ o.2.2.natAbs := Nat.dvd_of_mem_divisors he_div
      have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hM0_pos
      set m : ℕ := o.2.2.natAbs / e
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hM0_pos he_dvd) he_pos
      have hM0_eq : o.2.2.natAbs = e * m := (Nat.mul_div_cancel' he_dvd).symm
      have hnu_le : (nuMod d o.2.2.natAbs : ℝ) ≤
          C_sub * (nuMod d e : ℝ) * (nuMod d m : ℝ) := by
        rw [hM0_eq]; dsimp [C_sub]
        exact_mod_cast nuMod_mul_le hd_ne he_pos hm_pos
      have he_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
      have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hw1_cast : ((o.1.natAbs : ℕ) : ℝ) = (o.1 : ℝ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos ho.1.1]
      have hw2_cast : ((o.2.1.natAbs : ℕ) : ℝ) = (o.2.1 : ℝ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos ho.1.2.1]
      have hw1_r : (0 : ℝ) < (o.1 : ℝ) := Int.cast_pos.mpr ho.1.1
      have hw2_r : (0 : ℝ) < (o.2.1 : ℝ) := Int.cast_pos.mpr ho.1.2.1
      have hsqrt_e : L ^ (4200 : ℕ) / 6 ≤ Real.sqrt (e : ℝ) := by
        rw [Real.le_sqrt (by positivity) he_r.le]
        have he_ge_T1c : (T1c : ℝ) ≤ (e : ℝ) := by exact_mod_cast (le_of_lt he_gt)
        calc (L ^ (4200 : ℕ) / 6) ^ 2 = L ^ (8400 : ℕ) / 36 := by ring
          _ ≤ L ^ (8400 : ℕ) / 32 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
          _ ≤ (T1c : ℝ) := hT1c_lo
          _ ≤ (e : ℝ) := he_ge_T1c
      have he_sq_inv : (1 : ℝ) / (e : ℝ) ^ 2 ≤
          6 * (L ^ (4200 : ℕ))⁻¹ * (e : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hsq_eq : (e : ℝ) ^ 2 = Real.sqrt (e : ℝ) * (e : ℝ) ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add he_r,
            show (1 / 2 : ℝ) + (3 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hinv_sqrt : (Real.sqrt (e : ℝ))⁻¹ ≤ 6 * (L ^ (4200 : ℕ))⁻¹ := by
          have h1 := inv_anti₀ (by positivity : 0 < L ^ (4200 : ℕ) / 6) hsqrt_e
          rwa [inv_div, div_eq_mul_inv] at h1
        rw [hsq_eq, one_div, mul_inv, ← Real.rpow_neg he_r.le]
        exact mul_le_mul_of_nonneg_right hinv_sqrt (by positivity)
      dsimp [g5, ψ]
      rw [hw1_cast, hw2_cast]
      change ((1 : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
          (nuMod d o.2.2.natAbs : ℝ) * ((1 : ℝ) / (e : ℝ)) ≤
        C_sub * ((1 : ℝ) / (o.1 : ℝ)) * ((1 : ℝ) / (o.2.1 : ℝ)) *
          (6 * (L ^ (4200 : ℕ))⁻¹ * (nuMod d e : ℝ) * (e : ℝ) ^ (-(3 / 2 : ℝ))) *
          ((nuMod d m : ℝ) / (m : ℝ))
      have hM0_r_eq : (o.2.2.natAbs : ℝ) = (e : ℝ) * (m : ℝ) := by
        rw [hM0_eq]; push_cast; rfl
      rw [hM0_r_eq]
      calc ((1 : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * ((e : ℝ) * (m : ℝ)))) *
              (nuMod d o.2.2.natAbs : ℝ) * ((1 : ℝ) / (e : ℝ))
          = ((1 : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (m : ℝ))) *
              (nuMod d o.2.2.natAbs : ℝ) * ((1 : ℝ) / (e : ℝ) ^ 2) := by
            field_simp [hw1_r.ne', hw2_r.ne', he_r.ne', hm_r.ne']
        _ ≤ ((1 : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (m : ℝ))) *
              (C_sub * (nuMod d e : ℝ) * (nuMod d m : ℝ)) *
              (6 * (L ^ (4200 : ℕ))⁻¹ * (e : ℝ) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hnu_le (by positivity))
              he_sq_inv (by positivity) (by positivity)
        _ = C_sub * ((1 : ℝ) / (o.1 : ℝ)) * ((1 : ℝ) / (o.2.1 : ℝ)) *
              (6 * (L ^ (4200 : ℕ))⁻¹ * (nuMod d e : ℝ) * (e : ℝ) ^ (-(3 / 2 : ℝ))) *
              ((nuMod d m : ℝ) / (m : ℝ)) := by
            field_simp [hw1_r.ne', hw2_r.ne', hm_r.ne']
    have hsub_ψ : Sig.image ψ ⊆ Box5 := Finset.image_subset_iff.mpr hmaps_ψ
    have hbox5_prod :
        ∑ q ∈ Box5, g5 q =
          2 * C_sub * (6 * (L ^ (4200 : ℕ))⁻¹) *
            (∑ w1 ∈ Finset.Icc 1 NB, (1 : ℝ) / (w1 : ℝ)) *
            (∑ w2 ∈ Finset.Icc 1 NB, (1 : ℝ) / (w2 : ℝ)) *
            (∑ e ∈ Finset.Icc (T1c + 1) NB, (nuMod d e : ℝ) * (e : ℝ) ^ (-(3 / 2 : ℝ))) *
            (∑ m ∈ Finset.Icc 1 NB, (nuMod d m : ℝ) / (m : ℝ)) := by
      dsimp only [Box5, g5]
      simp only [Finset.sum_product, Fin.sum_univ_two, ← two_mul]
      have harg : ∀ (x x1 x2 x3 : ℕ),
          2 * (C_sub * ((1 : ℝ) / (x : ℝ)) * ((1 : ℝ) / (x1 : ℝ)) *
            (6 * (L ^ (4200 : ℕ))⁻¹ * (nuMod d x2 : ℝ) * (x2 : ℝ) ^ (-(3 / 2 : ℝ))) *
            ((nuMod d x3 : ℝ) / (x3 : ℝ))) =
          (((2 * C_sub * (6 * (L ^ (4200 : ℕ))⁻¹)) * ((1 : ℝ) / (x : ℝ))) *
            ((1 : ℝ) / (x1 : ℝ)) *
            ((nuMod d x2 : ℝ) * (x2 : ℝ) ^ (-(3 / 2 : ℝ)))) *
            ((nuMod d x3 : ℝ) / (x3 : ℝ)) := fun _ _ _ _ => by ring
      simp_rw [harg]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    have he_sub : Finset.Icc (T1c + 1) NB ⊆ Finset.Icc 1 NB :=
      Finset.Icc_subset_Icc_left (by omega)
    have hsum_e_le : ∑ e ∈ Finset.Icc (T1c + 1) NB,
        (nuMod d e : ℝ) * (e : ℝ) ^ (-(3 / 2 : ℝ)) ≤ C_rpow :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg he_sub (fun _ _ _ => by positivity))
        (hsum_rpow NB)
    have hsum_w_le : ∑ w ∈ Finset.Icc 1 NB, (1 : ℝ) / (w : ℝ) ≤ 2 * L :=
      le_trans (sum_inv_Icc_le_log NB) hlog_NB
    have hsum_m_le : ∑ m ∈ Finset.Icc 1 NB, (nuMod d m : ℝ) / (m : ℝ) ≤ C_nulog * (2 * L) :=
      le_trans (hsum_nulog NB) (mul_le_mul_of_nonneg_left hlog_NB hC_nulog_pos.le)
    calc ∑ o ∈ OSet,
            ((1 : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
              (nuMod d o.2.2.natAbs : ℝ) *
              (∑ e ∈ o.2.2.natAbs.divisors.filter (fun e => T1c < e), (1 : ℝ) / (e : ℝ))
        = ∑ s ∈ Sig,
            ((1 : ℝ) / ((s.1.1 : ℝ) * (s.1.2.1 : ℝ) * (s.1.2.2.natAbs : ℝ))) *
              (nuMod d s.1.2.2.natAbs : ℝ) * ((1 : ℝ) / (s.2 : ℝ)) := by
          dsimp [Sig]; rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun o _ => Finset.mul_sum _ _ _
      _ ≤ ∑ s ∈ Sig, g5 (ψ s) := Finset.sum_le_sum hpt_ψ
      _ = ∑ q ∈ Sig.image ψ, g5 q := (Finset.sum_image hinj_ψ).symm
      _ ≤ ∑ q ∈ Box5, g5 q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_ψ (fun _ _ _ => by dsimp [g5]; positivity)
      _ ≤ 2 * C_sub * (6 * (L ^ (4200 : ℕ))⁻¹) * (2 * L) * (2 * L) * C_rpow *
            (C_nulog * (2 * L)) := by
          rw [hbox5_prod]
          have hnn_w : 0 ≤ ∑ w ∈ Finset.Icc 1 NB, (1 : ℝ) / (w : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hnn_e : 0 ≤ ∑ e ∈ Finset.Icc (T1c + 1) NB,
              (nuMod d e : ℝ) * (e : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hnn_m : 0 ≤ ∑ m ∈ Finset.Icc 1 NB, (nuMod d m : ℝ) / (m : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          refine mul_le_mul
            (mul_le_mul
              (mul_le_mul
                (mul_le_mul_of_nonneg_left hsum_w_le (by positivity))
                hsum_w_le hnn_w (by positivity))
              hsum_e_le hnn_e (by positivity))
            hsum_m_le hnn_m (by positivity)
      _ = (96 * C_sub * C_rpow * C_nulog) * L ^ 3 * (L ^ (4200 : ℕ))⁻¹ := by ring
  have hpart2_sum :
      ∑ o ∈ OSet, ∑ _k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a,
        ∑ a2 ∈ Finset.Icc 1 T1b,
          (4 * C_sub * W ^ 5 * (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
            (nuMod d o.2.2.natAbs : ℝ) * ((1 : ℝ) / (Nat.lcm a1 a2 : ℝ)) *
            ∑ e ∈ o.2.2.natAbs.divisors.filter (fun e => T1c < e), (1 : ℝ) / (e : ℝ)) ≤
      C_part2 * B := by
    have hfac2 :
        ∑ o ∈ OSet, ∑ _k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a,
          ∑ a2 ∈ Finset.Icc 1 T1b,
            (4 * C_sub * W ^ 5 * (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
              (nuMod d o.2.2.natAbs : ℝ) * ((1 : ℝ) / (Nat.lcm a1 a2 : ℝ)) *
              ∑ e ∈ o.2.2.natAbs.divisors.filter (fun e => T1c < e), (1 : ℝ) / (e : ℝ)) =
        (4 * C_sub * W ^ 5 * B) *
          (∑ _k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
            (1 : ℝ) / (Nat.lcm a1 a2 : ℝ)) *
          (∑ o ∈ OSet,
            ((1 : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
              (nuMod d o.2.2.natAbs : ℝ) *
              (∑ e ∈ o.2.2.natAbs.divisors.filter (fun e => T1c < e), (1 : ℝ) / (e : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k0 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a2 _ => by ring
    rw [hfac2]
    have hW5 : W ^ 5 = L ^ (2000 : ℕ) := by dsimp [W]; unfold cuspW; dsimp [L]; ring
    have hdecay2 : L ^ (2000 : ℕ) * L ^ (403 : ℕ) * L ^ 3 * (L ^ (4200 : ℕ))⁻¹ ≤ 1 := by
      have h1 : L ^ (2000 : ℕ) * L ^ (403 : ℕ) * L ^ 3 * (L ^ (4200 : ℕ))⁻¹ =
          L ^ (2406 : ℕ) / L ^ (4200 : ℕ) := by
        have hL4200 : L ^ (4200 : ℕ) ≠ 0 := by positivity
        field_simp [hL4200]
      rw [h1, div_le_one (by positivity)]
      exact pow_le_pow_right₀ hL1 (by omega)
    have hnn_outer : 0 ≤ ∑ o ∈ OSet,
        ((1 : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
          (nuMod d o.2.2.natAbs : ℝ) *
          (∑ e ∈ o.2.2.natAbs.divisors.filter (fun e => T1c < e), (1 : ℝ) / (e : ℝ)) := by
      refine Finset.sum_nonneg fun o ho_mem => ?_
      have ho := (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
      have : (0 : ℝ) < (o.1 : ℝ) := Int.cast_pos.mpr ho.1.1
      have : (0 : ℝ) < (o.2.1 : ℝ) := Int.cast_pos.mpr ho.1.2.1
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    rw [hW5]
    calc (4 * C_sub * L ^ (2000 : ℕ) * B) *
            (∑ _k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
              (1 : ℝ) / (Nat.lcm a1 a2 : ℝ)) *
            (∑ o ∈ OSet,
              ((1 : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
                (nuMod d o.2.2.natAbs : ℝ) *
                (∑ e ∈ o.2.2.natAbs.divisors.filter (fun e => T1c < e), (1 : ℝ) / (e : ℝ)))
        ≤ (4 * C_sub * L ^ (2000 : ℕ) * B) * (C_lcm * L ^ (403 : ℕ)) *
            ((96 * C_sub * C_rpow * C_nulog) * L ^ 3 * (L ^ (4200 : ℕ))⁻¹) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hlcm_box (by positivity))
            houter_tail hnn_outer (by positivity)
      _ = (C_part2 * B) *
            (L ^ (2000 : ℕ) * L ^ (403 : ℕ) * L ^ 3 * (L ^ (4200 : ℕ))⁻¹) := by
          dsimp [C_part2]; ring
      _ ≤ (C_part2 * B) * 1 := mul_le_mul_of_nonneg_left hdecay2 (by positivity)
      _ = C_part2 * B := mul_one _
  -- Combine via triangle inequality across (o, k0, a1, a2)
  have hrew_diff : ∀ o ∈ OSet,
      (∑ k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
          (μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ) *
            (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ)) -
        (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
          volume.real (Cone3DGood k d (decide (0 < o.2.2)) W (sliverT2 B)) *
          ∑ k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
            ∑ e ∈ o.2.2.natAbs.divisors.filter (· ≤ T1c),
              sieveTerm d o.1.natAbs o.2.1.natAbs o.2.2.natAbs k0 a1 a2 e =
      ∑ k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
        (((μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ) *
            (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ)) -
          (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
            volume.real (Cone3DGood k d (decide (0 < o.2.2)) W (sliverT2 B)) *
            ∑ e ∈ o.2.2.natAbs.divisors.filter (· ≤ T1c),
              sieveTerm d o.1.natAbs o.2.1.natAbs o.2.2.natAbs k0 a1 a2 e) := by
    intro o _
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ o ∈ OSet, _|
      = |∑ o ∈ OSet, ∑ k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a,
            ∑ a2 ∈ Finset.Icc 1 T1b, _| := by
          rw [Finset.sum_congr rfl hrew_diff]
    _ ≤ ∑ o ∈ OSet, ∑ k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a,
          ∑ a2 ∈ Finset.Icc 1 T1b, |_ - _| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun _ _ =>
                  le_trans (Finset.abs_sum_le_sum_abs _ _)
                    (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)))
    _ ≤ ∑ o ∈ OSet, ∑ k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a,
          ∑ a2 ∈ Finset.Icc 1 T1b, _ :=
        Finset.sum_le_sum fun o ho => Finset.sum_le_sum fun k0 hk0 =>
          Finset.sum_le_sum fun a1 ha1 => Finset.sum_le_sum (hper_quad o ho k0 hk0 a1 ha1)
    _ = (∑ o ∈ OSet, ∑ _k0 ∈ Finset.Icc 1 T0, ∑ _a1 ∈ Finset.Icc 1 T1a,
          ∑ _a2 ∈ Finset.Icc 1 T1b, _) +
        (∑ o ∈ OSet, ∑ _k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a,
          ∑ a2 ∈ Finset.Icc 1 T1b, _) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ C_part1 * B + C_part2 * B := add_le_add hpart1_sum hpart2_sum
    _ = (C_part1 + C_part2) * B := (add_mul _ _ _).symm


end QuinticDelPezzoManin
