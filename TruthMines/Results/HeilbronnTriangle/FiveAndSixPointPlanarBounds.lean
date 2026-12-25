module

public import TruthMines.Results.HeilbronnTriangle.PlanarHullTriangulation
public import Mathlib.Analysis.Real.Sqrt

/-! # Exact five- and six-point planar convex-hull triangle area bounds -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HeilbronnTriangle

/-- Cyclic shift invariance of `polygonArea`. -/
theorem polygonArea_shiftIter {h : ℕ} (hh : 0 < h) (v : Fin h → Plane) (s : ℕ) :
    polygonArea hh (fun i : Fin h => v ⟨(i.1 + s) % h, Nat.mod_lt _ hh⟩) = polygonArea hh v := by
  let σ : Fin h → Fin h := fun i => ⟨(i.1 + s) % h, Nat.mod_lt _ hh⟩
  have hσ_next : ∀ i : Fin h, nextIdx hh (σ i) = σ (nextIdx hh i) := by
    intro i; ext; simp only [nextIdx, σ]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    have hval := congrArg Fin.val hij
    dsimp only [σ] at hval
    have hadd : ((i.1 + s) % h + (h - s % h)) % h = ((j.1 + s) % h + (h - s % h)) % h := by
      rw [hval]
    have hsimp (x : ℕ) (hx : x < h) : ((x + s) % h + (h - s % h)) % h = x := by
      rw [Nat.mod_add_mod]
      have hdiv : s = h * (s / h) + s % h := (Nat.div_add_mod s h).symm
      have hlt : s % h < h := Nat.mod_lt s hh
      have hmul : h * (s / h + 1) = h * (s / h) + h := Nat.mul_succ h (s / h)
      have heq : x + s + (h - s % h) = x + h * (s / h + 1) := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    ext
    rw [← hsimp i.1 i.2, ← hsimp j.1 j.2, hadd]
  have hσ_bij : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
  unfold polygonArea
  refine Fintype.sum_bijective σ hσ_bij _ _ (fun i => ?_)
  dsimp only
  rw [hσ_next i]

/-- Gauss's 1823 pentagon area syzygy relating the area `S` of any planar pentagon to its five
consecutive ear areas `A₀, …, A₄`: `S² - (∑ Aᵢ) S + ∑ Aᵢ Aᵢ₊₁ = 0`. -/
theorem gauss_pentagon_identity (v : Fin 5 → Plane) :
    let S := polygonArea (by omega) v
    let A := earArea (by omega) v
    S ^ 2 - (A 0 + A 1 + A 2 + A 3 + A 4) * S +
      (A 0 * A 1 + A 1 * A 2 + A 2 * A 3 + A 3 * A 4 + A 4 * A 0) = 0 := by
  dsimp only
  unfold polygonArea earArea
  rw [Fin.sum_univ_five]
  change (((v 0 0 * v 1 1 - v 1 0 * v 0 1) / 2 +
      (v 1 0 * v 2 1 - v 2 0 * v 1 1) / 2 +
      (v 2 0 * v 3 1 - v 3 0 * v 2 1) / 2 +
      (v 3 0 * v 4 1 - v 4 0 * v 3 1) / 2 +
      (v 4 0 * v 0 1 - v 0 0 * v 4 1) / 2) ^ 2 -
    (signedArea (v 4) (v 0) (v 1) + signedArea (v 0) (v 1) (v 2) +
      signedArea (v 1) (v 2) (v 3) + signedArea (v 2) (v 3) (v 4) +
      signedArea (v 3) (v 4) (v 0)) *
    ((v 0 0 * v 1 1 - v 1 0 * v 0 1) / 2 +
      (v 1 0 * v 2 1 - v 2 0 * v 1 1) / 2 +
      (v 2 0 * v 3 1 - v 3 0 * v 2 1) / 2 +
      (v 3 0 * v 4 1 - v 4 0 * v 3 1) / 2 +
      (v 4 0 * v 0 1 - v 0 0 * v 4 1) / 2) +
    (signedArea (v 4) (v 0) (v 1) * signedArea (v 0) (v 1) (v 2) +
      signedArea (v 0) (v 1) (v 2) * signedArea (v 1) (v 2) (v 3) +
      signedArea (v 1) (v 2) (v 3) * signedArea (v 2) (v 3) (v 4) +
      signedArea (v 2) (v 3) (v 4) * signedArea (v 3) (v 4) (v 0) +
      signedArea (v 3) (v 4) (v 0) * signedArea (v 4) (v 0) (v 1))) = 0
  unfold signedArea
  ring

private theorem pentagon_residual_ears_pos {v : Fin 5 → Plane} (hv : IsCCWConvexPolygon v) :
    let S := polygonArea (by omega) v
    let A := earArea (by omega) v
    0 < S - A 1 - A 4 ∧ 0 < S - A 2 - A 0 ∧ 0 < S - A 3 - A 1 ∧
      0 < S - A 4 - A 2 ∧ 0 < S - A 0 - A 3 := by
  dsimp only
  let S := polygonArea (by omega) v
  let A := earArea (by omega) v
  have hB0 : 0 < S - A 1 - A 4 := by
    have h := hv 0 2 3 (by decide) (by decide)
    have hid : S - A 1 - A 4 = signedArea (v 0) (v 2) (v 3) := by
      unfold S A polygonArea earArea; rw [Fin.sum_univ_five]
      change ((v 0 0 * v 1 1 - v 1 0 * v 0 1) / 2 + (v 1 0 * v 2 1 - v 2 0 * v 1 1) / 2 +
        (v 2 0 * v 3 1 - v 3 0 * v 2 1) / 2 + (v 3 0 * v 4 1 - v 4 0 * v 3 1) / 2 +
        (v 4 0 * v 0 1 - v 0 0 * v 4 1) / 2) -
        signedArea (v 0) (v 1) (v 2) - signedArea (v 3) (v 4) (v 0) =
        signedArea (v 0) (v 2) (v 3)
      unfold signedArea; ring
    linarith
  have hB1 : 0 < S - A 2 - A 0 := by
    have h := hv 1 3 4 (by decide) (by decide)
    have hid : S - A 2 - A 0 = signedArea (v 1) (v 3) (v 4) := by
      unfold S A polygonArea earArea; rw [Fin.sum_univ_five]
      change ((v 0 0 * v 1 1 - v 1 0 * v 0 1) / 2 + (v 1 0 * v 2 1 - v 2 0 * v 1 1) / 2 +
        (v 2 0 * v 3 1 - v 3 0 * v 2 1) / 2 + (v 3 0 * v 4 1 - v 4 0 * v 3 1) / 2 +
        (v 4 0 * v 0 1 - v 0 0 * v 4 1) / 2) -
        signedArea (v 1) (v 2) (v 3) - signedArea (v 4) (v 0) (v 1) =
        signedArea (v 1) (v 3) (v 4)
      unfold signedArea; ring
    linarith
  have hB2 : 0 < S - A 3 - A 1 := by
    have h := hv 0 2 4 (by decide) (by decide)
    have hid : S - A 3 - A 1 = signedArea (v 0) (v 2) (v 4) := by
      unfold S A polygonArea earArea; rw [Fin.sum_univ_five]
      change ((v 0 0 * v 1 1 - v 1 0 * v 0 1) / 2 + (v 1 0 * v 2 1 - v 2 0 * v 1 1) / 2 +
        (v 2 0 * v 3 1 - v 3 0 * v 2 1) / 2 + (v 3 0 * v 4 1 - v 4 0 * v 3 1) / 2 +
        (v 4 0 * v 0 1 - v 0 0 * v 4 1) / 2) -
        signedArea (v 2) (v 3) (v 4) - signedArea (v 0) (v 1) (v 2) =
        signedArea (v 0) (v 2) (v 4)
      unfold signedArea; ring
    linarith
  have hB3 : 0 < S - A 4 - A 2 := by
    have h := hv 0 1 3 (by decide) (by decide)
    have hid : S - A 4 - A 2 = signedArea (v 0) (v 1) (v 3) := by
      unfold S A polygonArea earArea; rw [Fin.sum_univ_five]
      change ((v 0 0 * v 1 1 - v 1 0 * v 0 1) / 2 + (v 1 0 * v 2 1 - v 2 0 * v 1 1) / 2 +
        (v 2 0 * v 3 1 - v 3 0 * v 2 1) / 2 + (v 3 0 * v 4 1 - v 4 0 * v 3 1) / 2 +
        (v 4 0 * v 0 1 - v 0 0 * v 4 1) / 2) -
        signedArea (v 3) (v 4) (v 0) - signedArea (v 1) (v 2) (v 3) =
        signedArea (v 0) (v 1) (v 3)
      unfold signedArea; ring
    linarith
  have hB4 : 0 < S - A 0 - A 3 := by
    have h := hv 1 2 4 (by decide) (by decide)
    have hid : S - A 0 - A 3 = signedArea (v 1) (v 2) (v 4) := by
      unfold S A polygonArea earArea; rw [Fin.sum_univ_five]
      change ((v 0 0 * v 1 1 - v 1 0 * v 0 1) / 2 + (v 1 0 * v 2 1 - v 2 0 * v 1 1) / 2 +
        (v 2 0 * v 3 1 - v 3 0 * v 2 1) / 2 + (v 3 0 * v 4 1 - v 4 0 * v 3 1) / 2 +
        (v 4 0 * v 0 1 - v 0 0 * v 4 1) / 2) -
        signedArea (v 4) (v 0) (v 1) - signedArea (v 2) (v 3) (v 4) =
        signedArea (v 1) (v 2) (v 4)
      unfold signedArea; ring
    linarith
  exact ⟨hB0, hB1, hB2, hB3, hB4⟩

/-- Sharp convex-pentagon ear inequality: if all five consecutive ears of a counterclockwise
convex pentagon `v` have area at least `m ≥ 0`, then `((5 + √5) / 2) * m ≤ polygonArea v`. -/
theorem convex_pentagon_area_ge_of_ears {v : Fin 5 → Plane} (hv : IsCCWConvexPolygon v)
    {m : ℝ} (hm : 0 ≤ m) (hear : ∀ i : Fin 5, m ≤ earArea (by omega) v i) :
    ((5 + Real.sqrt 5) / 2) * m ≤ polygonArea (by omega) v := by
  let S := polygonArea (by omega) v
  let A := earArea (by omega) v
  have hgauss := gauss_pentagon_identity v
  change S ^ 2 - (A 0 + A 1 + A 2 + A 3 + A 4) * S +
    (A 0 * A 1 + A 1 * A 2 + A 2 * A 3 + A 3 * A 4 + A 4 * A 0) = 0 at hgauss
  obtain ⟨hB0, hB1, hB2, hB3, hB4⟩ := pentagon_residual_ears_pos hv
  change 0 < S - A 1 - A 4 at hB0
  change 0 < S - A 2 - A 0 at hB1
  change 0 < S - A 3 - A 1 at hB2
  change 0 < S - A 4 - A 2 at hB3
  change 0 < S - A 0 - A 3 at hB4
  have h0 := hear 0; have h1 := hear 1; have h2 := hear 2; have h3 := hear 3; have h4 := hear 4
  change m ≤ A 0 at h0; change m ≤ A 1 at h1; change m ≤ A 2 at h2
  change m ≤ A 3 at h3; change m ≤ A 4 at h4
  have hquad : 0 ≤ S ^ 2 - 5 * m * S + 5 * m ^ 2 := by
    have hdecomp : S ^ 2 - 5 * m * S + 5 * m ^ 2 =
        (S ^ 2 - (A 0 + A 1 + A 2 + A 3 + A 4) * S +
          (A 0 * A 1 + A 1 * A 2 + A 2 * A 3 + A 3 * A 4 + A 4 * A 0)) +
        ((A 0 - m) * (S - A 1 - A 4) + (A 1 - m) * (S - A 2 - A 0) +
          (A 2 - m) * (S - A 3 - A 1) + (A 3 - m) * (S - A 4 - A 2) +
          (A 4 - m) * (S - A 0 - A 3)) +
        ((A 0 - m) * (A 1 - m) + (A 1 - m) * (A 2 - m) + (A 2 - m) * (A 3 - m) +
          (A 3 - m) * (A 4 - m) + (A 4 - m) * (A 0 - m)) := by ring
    rw [hdecomp, hgauss, zero_add]
    have p0 := mul_nonneg (sub_nonneg.mpr h0) hB0.le
    have p1 := mul_nonneg (sub_nonneg.mpr h1) hB1.le
    have p2 := mul_nonneg (sub_nonneg.mpr h2) hB2.le
    have p3 := mul_nonneg (sub_nonneg.mpr h3) hB3.le
    have p4 := mul_nonneg (sub_nonneg.mpr h4) hB4.le
    have q0 := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)
    have q1 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    have q2 := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
    have q3 := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
    have q4 := mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h0)
    linarith
  have hS_ge_2m : 2 * m ≤ S := by linarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrt5_gt_2 : (2 : ℝ) < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hdiff_sq : (Real.sqrt 5 * m) ^ 2 ≤ (2 * S - 5 * m) ^ 2 := by
    have : (2 * S - 5 * m) ^ 2 - (Real.sqrt 5 * m) ^ 2 =
        4 * (S ^ 2 - 5 * m * S + 5 * m ^ 2) + (5 - Real.sqrt 5 ^ 2) * m ^ 2 := by ring
    rw [hsq5] at this
    linarith
  have hsum_nonneg : 0 ≤ (2 * S - 5 * m) + Real.sqrt 5 * m := by
    nlinarith [hm, hS_ge_2m, hrt5_gt_2]
  change ((5 + Real.sqrt 5) / 2) * m ≤ S
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · linarith
  · have hsum_pos : 0 < (2 * S - 5 * m) + Real.sqrt 5 * m := by
      nlinarith [hm_pos, hS_ge_2m, hrt5_gt_2]
    have hprod_nonneg : 0 ≤ ((2 * S - 5 * m) - Real.sqrt 5 * m) *
        ((2 * S - 5 * m) + Real.sqrt 5 * m) := by linarith
    have hsub_nonneg : 0 ≤ (2 * S - 5 * m) - Real.sqrt 5 * m :=
      nonneg_of_mul_nonneg_left hprod_nonneg hsum_pos
    linarith

/-- Equivalent upper-ratio form of the sharp convex-pentagon ear inequality:
every counterclockwise convex pentagon has a consecutive ear of area at most
`((5 - √5) / 10) * polygonArea v`. -/
theorem convex_pentagon_min_ear_le {v : Fin 5 → Plane} (hv : IsCCWConvexPolygon v) :
    ∃ i : Fin 5, earArea (by omega) v i ≤ ((5 - Real.sqrt 5) / 10) * polygonArea (by omega) v := by
  obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image (earArea (by omega) v) ⟨0, Finset.mem_univ 0⟩
  refine ⟨i, ?_⟩
  have hm_pos : 0 ≤ earArea (by omega) v i := (earArea_pos (by omega) hv i).le
  have hS := convex_pentagon_area_ge_of_ears hv hm_pos (fun j => hmin j (Finset.mem_univ j))
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrt5_lt_5 : Real.sqrt 5 < 5 := by nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hfac_pos : 0 < (5 - Real.sqrt 5) / 10 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hS hfac_pos.le
  have hprod : ((5 - Real.sqrt 5) / 10) * (((5 + Real.sqrt 5) / 2) * earArea (by omega) v i) =
      earArea (by omega) v i := by
    have : (5 - Real.sqrt 5) * (5 + Real.sqrt 5) = 25 - Real.sqrt 5 ^ 2 := by ring
    nlinarith [this, hsq5]
  linarith

/-- If two adjacent ears of a CCW convex pentagon of area at least `5m` each have area at least `3m`
and the remaining three ears each have area at least `m ≥ 0`, then `6 * m ≤ polygonArea v`. -/
theorem convex_pentagon_area_ge_of_two_adjacent_three_ears {v : Fin 5 → Plane}
    (hv : IsCCWConvexPolygon v) {m : ℝ} (hm : 0 ≤ m)
    (h0 : 3 * m ≤ earArea (by omega) v 0) (h1 : 3 * m ≤ earArea (by omega) v 1)
    (h2 : m ≤ earArea (by omega) v 2) (h3 : m ≤ earArea (by omega) v 3)
    (h4 : m ≤ earArea (by omega) v 4) (hS5 : 5 * m ≤ polygonArea (by omega) v) :
    6 * m ≤ polygonArea (by omega) v := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · linarith
  · let S := polygonArea (by omega) v
    let A := earArea (by omega) v
    have hgauss := gauss_pentagon_identity v
    change S ^ 2 - (A 0 + A 1 + A 2 + A 3 + A 4) * S +
      (A 0 * A 1 + A 1 * A 2 + A 2 * A 3 + A 3 * A 4 + A 4 * A 0) = 0 at hgauss
    obtain ⟨hB0, hB1, hB2, hB3, hB4⟩ := pentagon_residual_ears_pos hv
    change 0 < S - A 1 - A 4 at hB0; change 0 < S - A 2 - A 0 at hB1
    change 0 < S - A 3 - A 1 at hB2; change 0 < S - A 4 - A 2 at hB3
    change 0 < S - A 0 - A 3 at hB4
    change 3 * m ≤ A 0 at h0; change 3 * m ≤ A 1 at h1; change m ≤ A 2 at h2
    change m ≤ A 3 at h3; change m ≤ A 4 at h4; change 5 * m ≤ S at hS5
    have hquad : 0 ≤ S ^ 2 - 9 * m * S + 17 * m ^ 2 := by
      have hdecomp : S ^ 2 - 9 * m * S + 17 * m ^ 2 =
          (S ^ 2 - (A 0 + A 1 + A 2 + A 3 + A 4) * S +
            (A 0 * A 1 + A 1 * A 2 + A 2 * A 3 + A 3 * A 4 + A 4 * A 0)) +
          ((A 0 - 3 * m) * (S - A 1 - A 4) + (A 1 - 3 * m) * (S - A 2 - A 0) +
            (A 2 - m) * (S - A 3 - A 1) + (A 3 - m) * (S - A 4 - A 2) +
            (A 4 - m) * (S - A 0 - A 3)) +
          ((A 0 - 3 * m) * (A 1 - 3 * m) + (A 1 - 3 * m) * (A 2 - m) +
            (A 2 - m) * (A 3 - m) + (A 3 - m) * (A 4 - m) +
            (A 4 - m) * (A 0 - 3 * m)) := by ring
      rw [hdecomp, hgauss, zero_add]
      have p0 := mul_nonneg (sub_nonneg.mpr h0) hB0.le
      have p1 := mul_nonneg (sub_nonneg.mpr h1) hB1.le
      have p2 := mul_nonneg (sub_nonneg.mpr h2) hB2.le
      have p3 := mul_nonneg (sub_nonneg.mpr h3) hB3.le
      have p4 := mul_nonneg (sub_nonneg.mpr h4) hB4.le
      have q0 := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)
      have q1 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
      have q2 := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
      have q3 := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
      have q4 := mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h0)
      linarith
    have hprod : 0 ≤ (2 * S - 12 * m) * (2 * S - 6 * m) := by
      have : (2 * S - 12 * m) * (2 * S - 6 * m) =
          4 * (S ^ 2 - 9 * m * S + 17 * m ^ 2) + 4 * m ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg m]
    have hpos_fac : 0 < 2 * S - 6 * m := by linarith
    have hge := nonneg_of_mul_nonneg_left hprod hpos_fac
    change 6 * m ≤ S
    linarith

/-- Sharp convex-hexagon ear inequality: if all six consecutive ears of a counterclockwise convex
hexagon `v` have area at least `m ≥ 0`, then `6 * m ≤ polygonArea v`. -/
theorem convex_hexagon_area_ge_of_ears {v : Fin 6 → Plane} (hv : IsCCWConvexPolygon v)
    {m : ℝ} (hm : 0 ≤ m) (hear : ∀ i : Fin 6, m ≤ earArea (by omega) v i) :
    6 * m ≤ polygonArea (by omega) v := by
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · linarith [polygonArea_pos (by omega : 3 ≤ 6) hv]
  · let A0 := signedArea (v 5) (v 0) (v 1)
    let f1 := signedArea (v 0) (v 1) (v 2)
    let A2 := signedArea (v 1) (v 2) (v 3)
    let A3 := signedArea (v 2) (v 3) (v 4)
    let A4 := signedArea (v 3) (v 4) (v 5)
    let f4 := signedArea (v 4) (v 5) (v 0)
    let a := signedArea (v 0) (v 2) (v 3)
    let b := signedArea (v 0) (v 3) (v 4)
    let u := signedArea (v 0) (v 1) (v 3)
    let w := signedArea (v 0) (v 2) (v 4)
    let z := signedArea (v 0) (v 3) (v 5)
    have ha : 0 < a := hv 0 2 3 (by decide) (by decide)
    have hb : 0 < b := hv 0 3 4 (by decide) (by decide)
    have hu : 0 < u := hv 0 1 3 (by decide) (by decide)
    have hw : 0 < w := hv 0 2 4 (by decide) (by decide)
    have hz : 0 < z := hv 0 3 5 (by decide) (by decide)
    have hA0 : m ≤ A0 := by simpa [earArea, prevIdx, nextIdx, A0] using hear 0
    have hf1 : m ≤ f1 := by simpa [earArea, prevIdx, nextIdx, f1] using hear 1
    have hA2 : m ≤ A2 := by simpa [earArea, prevIdx, nextIdx, A2] using hear 2
    have hA3 : m ≤ A3 := by simpa [earArea, prevIdx, nextIdx, A3] using hear 3
    have hA4 : m ≤ A4 := by simpa [earArea, prevIdx, nextIdx, A4] using hear 4
    have hf4 : m ≤ f4 := by simpa [earArea, prevIdx, nextIdx, f4] using hear 5
    have hu_eq : u = f1 + a - A2 := by unfold u f1 a A2 signedArea; ring
    have hw_eq : w = a + b - A3 := by unfold w a b A3 signedArea; ring
    have hz_eq : z = b + f4 - A4 := by unfold z b f4 A4 signedArea; ring
    have hplucker : u * w * z = a * u * f4 + f1 * b * z + a * b * A0 := by
      unfold u w z a b f1 f4 A0 signedArea; ring
    have hS_eq : polygonArea (by omega) v = f1 + a + b + f4 := by
      unfold polygonArea
      rw [Fin.sum_univ_six]
      change ((v 0 0 * v 1 1 - v 1 0 * v 0 1) / 2 +
        (v 1 0 * v 2 1 - v 2 0 * v 1 1) / 2 +
        (v 2 0 * v 3 1 - v 3 0 * v 2 1) / 2 +
        (v 3 0 * v 4 1 - v 4 0 * v 3 1) / 2 +
        (v 4 0 * v 5 1 - v 5 0 * v 4 1) / 2 +
        (v 5 0 * v 0 1 - v 0 0 * v 5 1) / 2) = f1 + a + b + f4
      unfold f1 a b f4 signedArea; ring
    let d1 := f1 - m
    let d4 := f4 - m
    have hd1 : 0 ≤ d1 := by linarith
    have hd4 : 0 ≤ d4 := by linarith
    have hu_le : u ≤ a + d1 := by linarith
    have hw_le : w ≤ a + b - m := by linarith
    have hz_le : z ≤ b + d4 := by linarith
    have had1 : 0 < a + d1 := by linarith
    have hbd4 : 0 < b + d4 := by linarith
    have hf1_pos : 0 < f1 := by linarith
    have hf4_pos : 0 < f4 := by linarith
    have huz_pos : 0 < u * z := mul_pos hu hz
    have hv_ge : a * (m + d4) * (a + d1) + (m + d1) * b * (b + d4) + a * b * m ≤
        (a + b - m) * (a + d1) * (b + d4) := by
      have t1 : u * z * (a * (m + d4) * (a + d1)) ≤ (a * u * f4) * (a + d1) * (b + d4) := by
        have hstep := mul_le_mul_of_nonneg_left hz_le
          (mul_nonneg (mul_nonneg (mul_nonneg ha.le hu.le) hf4_pos.le) had1.le)
        have hf4_eq : f4 = m + d4 := by unfold d4; ring
        have hrew1 : a * u * f4 * (a + d1) * z = u * z * (a * (m + d4) * (a + d1)) := by
          rw [hf4_eq]; ring
        have hrew2 : a * u * f4 * (a + d1) * (b + d4) = (a * u * f4) * (a + d1) * (b + d4) := by
          ring
        linarith
      have t2 : u * z * ((m + d1) * b * (b + d4)) ≤ (f1 * b * z) * (a + d1) * (b + d4) := by
        have hstep := mul_le_mul_of_nonneg_left hu_le
          (mul_nonneg (mul_nonneg (mul_nonneg hf1_pos.le hb.le) hz.le) hbd4.le)
        have hf1_eq : f1 = m + d1 := by unfold d1; ring
        have hrew1 : f1 * b * z * (b + d4) * u = u * z * ((m + d1) * b * (b + d4)) := by
          rw [hf1_eq]; ring
        have hrew2 : f1 * b * z * (b + d4) * (a + d1) = (f1 * b * z) * (a + d1) * (b + d4) := by
          ring
        linarith
      have t3 : u * z * (a * b * m) ≤ (a * b * A0) * (a + d1) * (b + d4) := by
        have huz_le : u * z ≤ (a + d1) * (b + d4) :=
          mul_le_mul hu_le hz_le hz.le had1.le
        have hstep1 := mul_le_mul_of_nonneg_left huz_le
          (mul_nonneg (mul_nonneg ha.le hb.le) hm_pos.le)
        have hstep2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA0 (mul_nonneg ha.le hb.le))
          (mul_nonneg had1.le hbd4.le)
        have hrew1 : a * b * m * (u * z) = u * z * (a * b * m) := by ring
        have hrew2 : a * b * m * ((a + d1) * (b + d4)) = (a * b * m) * ((a + d1) * (b + d4)) := by
          ring
        have hrew3 : (a * b * A0) * ((a + d1) * (b + d4)) =
            (a * b * A0) * (a + d1) * (b + d4) := by ring
        linarith
      have tsum : u * z * (a * (m + d4) * (a + d1) + (m + d1) * b * (b + d4) + a * b * m) ≤
          (u * w * z) * (a + d1) * (b + d4) := by
        have hcomb : (a * u * f4) * (a + d1) * (b + d4) + (f1 * b * z) * (a + d1) * (b + d4) +
            (a * b * A0) * (a + d1) * (b + d4) = (u * w * z) * (a + d1) * (b + d4) := by
          rw [hplucker]; ring
        linarith
      have tw : (u * w * z) * (a + d1) * (b + d4) ≤
          u * z * ((a + b - m) * (a + d1) * (b + d4)) := by
        have hstep := mul_le_mul_of_nonneg_left hw_le
          (mul_nonneg huz_pos.le (mul_nonneg had1.le hbd4.le))
        have hrew1 : u * z * ((a + d1) * (b + d4)) * w = (u * w * z) * (a + d1) * (b + d4) := by
          ring
        have hrew2 : u * z * ((a + d1) * (b + d4)) * (a + b - m) =
            u * z * ((a + b - m) * (a + d1) * (b + d4)) := by ring
        linarith
      exact le_of_mul_le_mul_left (tsum.trans tw) huz_pos
    have hfactor :
        (a + b - m) * (a + d1) * (b + d4) -
          (a * (m + d4) * (a + d1) + (m + d1) * b * (b + d4) + a * b * m) =
        (a + b + d1 + d4) * (a * b - m * (a + b)) - m * d1 * d4 := by ring
    have hab_ge : m * (a + b) ≤ a * b := by
      have hpos_den : 0 < a + b + d1 + d4 := by linarith
      have hmd : 0 ≤ m * d1 * d4 := mul_nonneg (mul_nonneg hm_pos.le hd1) hd4
      have hprod : 0 ≤ (a + b + d1 + d4) * (a * b - m * (a + b)) := by linarith
      have := nonneg_of_mul_nonneg_right hprod hpos_den
      linarith
    have hsum_ab : 4 * m ≤ a + b := by
      have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
      have hid : (a + b) * (a + b - 4 * m) = (a - b) ^ 2 + 4 * (a * b - m * (a + b)) := by ring
      have hpos_sum : 0 < a + b := by linarith
      have hprod : 0 ≤ (a + b) * (a + b - 4 * m) := by linarith
      have := nonneg_of_mul_nonneg_right hprod hpos_sum
      linarith
    rw [hS_eq]
    linarith

/-- Motzkin-Straus five-cycle inequality: for any nonnegative reals `x₀, …, x₄`,
`4 * (x₀ x₁ + x₁ x₂ + x₂ x₃ + x₃ x₄ + x₄ x₀) ≤ (x₀ + x₁ + x₂ + x₃ + x₄)²`. -/
theorem five_cycle_sum_sq_ge_four_mul (x0 x1 x2 x3 x4 : ℝ)
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) :
    4 * (x0 * x1 + x1 * x2 + x2 * x3 + x3 * x4 + x4 * x0) ≤
      (x0 + x1 + x2 + x3 + x4) ^ 2 := by
  have base (a b c d e : ℝ) (he : 0 ≤ e)
      (ha : e ≤ a) (hb : e ≤ b) (hc : e ≤ c) (hd : e ≤ d) :
      4 * (a * b + b * c + c * d + d * e + e * a) ≤ (a + b + c + d + e) ^ 2 := by
    let u0 := a - e
    let u1 := b - e
    let u2 := c - e
    let u3 := d - e
    have hu0 : 0 ≤ u0 := sub_nonneg.mpr ha
    have hu1 : 0 ≤ u1 := sub_nonneg.mpr hb
    have hu2 : 0 ≤ u2 := sub_nonneg.mpr hc
    have hu3 : 0 ≤ u3 := sub_nonneg.mpr hd
    have hid : (a + b + c + d + e) ^ 2 - 4 * (a * b + b * c + c * d + d * e + e * a) =
        ((u0 + u2) - (u1 + u3)) ^ 2 + 4 * (u0 * u3) + 5 * e ^ 2 +
          2 * (e * (u0 + u1 + u2 + u3)) := by
      unfold u0 u1 u2 u3; ring
    have p1 := sq_nonneg ((u0 + u2) - (u1 + u3))
    have p2 := mul_nonneg hu0 hu3
    have p3 := sq_nonneg e
    have p4 := mul_nonneg he (by linarith : 0 ≤ u0 + u1 + u2 + u3)
    linarith
  let f : Fin 5 → ℝ := fun i =>
    if i.1 = 0 then x0 else if i.1 = 1 then x1 else if i.1 = 2 then x2 else if i.1 = 3 then x3 else x4
  obtain ⟨i, _, hmin⟩ := (Finset.univ : Finset (Fin 5)).exists_min_image f ⟨0, Finset.mem_univ 0⟩
  have hm0 := hmin 0 (Finset.mem_univ 0)
  have hm1 := hmin 1 (Finset.mem_univ 1)
  have hm2 := hmin 2 (Finset.mem_univ 2)
  have hm3 := hmin 3 (Finset.mem_univ 3)
  have hm4 := hmin 4 (Finset.mem_univ 4)
  fin_cases i
  · simp [f] at hm0 hm1 hm2 hm3 hm4
    have := base x1 x2 x3 x4 x0 h0 (by linarith) (by linarith) (by linarith) (by linarith); linarith
  · simp [f] at hm0 hm1 hm2 hm3 hm4
    have := base x2 x3 x4 x0 x1 h1 (by linarith) (by linarith) (by linarith) (by linarith); linarith
  · simp [f] at hm0 hm1 hm2 hm3 hm4
    have := base x3 x4 x0 x1 x2 h2 (by linarith) (by linarith) (by linarith) (by linarith); linarith
  · simp [f] at hm0 hm1 hm2 hm3 hm4
    have := base x4 x0 x1 x2 x3 h3 (by linarith) (by linarith) (by linarith) (by linarith); linarith
  · simp [f] at hm0 hm1 hm2 hm3 hm4
    exact base x0 x1 x2 x3 x4 h4 (by linarith) (by linarith) (by linarith) (by linarith)

private theorem pentagon_interior_neg_d0 {w : Fin 5 → Plane} (hw : IsCCWConvexPolygon w)
    {p : Plane} {m : ℝ} (hm : 0 < m)
    (hear : ∀ i : Fin 5, m ≤ earArea (by omega) w i)
    (hrad : ∀ i : Fin 5, m ≤ signedArea p (w i) (w (nextIdx (by omega) i)))
    (hdiag : ∀ i : Fin 5,
      m ≤ |signedArea p (w (prevIdx (by omega) i)) (w (nextIdx (by omega) i))|)
    (hd0_neg : signedArea p (w 4) (w 1) ≤ -m) :
    6 * m ≤ polygonArea (by omega) w := by
  let r : Fin 5 → ℝ := fun i => signedArea p (w i) (w (nextIdx (by omega) i))
  let d : Fin 5 → ℝ := fun i => signedArea p (w (prevIdx (by omega) i)) (w (nextIdx (by omega) i))
  have hr0 : m ≤ r 0 := hrad 0; have hr1 : m ≤ r 1 := hrad 1; have hr2 : m ≤ r 2 := hrad 2
  have hr3 : m ≤ r 3 := hrad 3; have hr4 : m ≤ r 4 := hrad 4
  have hS_eq : polygonArea (by omega) w = r 0 + r 1 + r 2 + r 3 + r 4 := by
    rw [← sum_signedArea_eq_polygonArea (by omega) w p, Fin.sum_univ_five]
  have hd0 : d 0 ≤ -m := by simpa [d, prevIdx, nextIdx] using hd0_neg
  have hsplit (i : Fin 5) : m ≤ d i ∨ d i ≤ -m := by
    rcases le_abs.mp (hdiag i) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hsplit 2 with hd2_pos | hd2_neg
  · rcases hsplit 3 with hd3_pos | hd3_neg
    · rcases hsplit 1 with hd1_pos | hd1_neg
      · rcases hsplit 4 with hd4_pos | hd4_neg
        · -- Only d 0 <= -m; d 1, d 2, d 3, d 4 >= m
          have hp1 : r 0 * r 2 = d 1 * d 2 + r 1 * d 4 := by
            change signedArea p (w 0) (w 1) * signedArea p (w 2) (w 3) =
              signedArea p (w 0) (w 2) * signedArea p (w 1) (w 3) +
              signedArea p (w 1) (w 2) * signedArea p (w 3) (w 0)
            unfold signedArea; ring
          have hp3 : r 2 * r 4 = d 3 * d 4 + r 3 * d 1 := by
            change signedArea p (w 2) (w 3) * signedArea p (w 4) (w 0) =
              signedArea p (w 2) (w 4) * signedArea p (w 3) (w 0) +
              signedArea p (w 3) (w 4) * signedArea p (w 0) (w 2)
            unfold signedArea; ring
          have h12 : m ^ 2 ≤ d 1 * d 2 := by
            have := mul_le_mul hd1_pos hd2_pos hm.le (by linarith); nlinarith
          have h14 : m ^ 2 ≤ r 1 * d 4 := by
            have := mul_le_mul hr1 hd4_pos hm.le (by linarith); nlinarith
          have h34 : m ^ 2 ≤ d 3 * d 4 := by
            have := mul_le_mul hd3_pos hd4_pos hm.le (by linarith); nlinarith
          have h31 : m ^ 2 ≤ r 3 * d 1 := by
            have := mul_le_mul hr3 hd1_pos hm.le (by linarith); nlinarith
          have hsum_r2 : 4 * m ^ 2 ≤ r 2 * (r 0 + r 4) := by linarith
          have hsq : 0 ≤ (r 2 - 2 * m) ^ 2 := sq_nonneg (r 2 - 2 * m)
          have hprod : 0 ≤ r 2 * (r 0 + r 2 + r 4 - 4 * m) := by
            have : r 2 * (r 0 + r 2 + r 4 - 4 * m) =
                (r 2 - 2 * m) ^ 2 + (r 2 * (r 0 + r 4) - 4 * m ^ 2) := by ring
            linarith
          have hr2_pos : 0 < r 2 := by linarith
          have := nonneg_of_mul_nonneg_right hprod hr2_pos
          rw [hS_eq]; linarith
        · -- d 4 <= -m and d 0 <= -m (adjacent pair 4, 0): shift by 4
          let w' : Fin 5 → Plane := fun t => w ⟨(t.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩
          have hw' : IsCCWConvexPolygon w' := hw.shiftIter (by omega) 4
          have hSw' : polygonArea (by omega) w' = polygonArea (by omega) w :=
            polygonArea_shiftIter (by omega) w 4
          have hA4 : 3 * m ≤ earArea (by omega) w 4 := by
            have hid : earArea (by omega) w 4 = r 3 + r 4 - d 4 := by
              change signedArea (w 3) (w 4) (w 0) =
                signedArea p (w 3) (w 4) + signedArea p (w 4) (w 0) - signedArea p (w 3) (w 0)
              unfold signedArea; ring
            linarith
          have hA0 : 3 * m ≤ earArea (by omega) w 0 := by
            have hid : earArea (by omega) w 0 = r 4 + r 0 - d 0 := by
              change signedArea (w 4) (w 0) (w 1) =
                signedArea p (w 4) (w 0) + signedArea p (w 0) (w 1) - signedArea p (w 4) (w 1)
              unfold signedArea; ring
            linarith
          have he0 : 3 * m ≤ earArea (by omega) w' 0 := by
            simpa [w', earArea_shiftIter (by omega) w 4 0] using hA4
          have he1 : 3 * m ≤ earArea (by omega) w' 1 := by
            simpa [w', earArea_shiftIter (by omega) w 4 1] using hA0
          have he2 : m ≤ earArea (by omega) w' 2 := by
            simpa [w', earArea_shiftIter (by omega) w 4 2] using hear 1
          have he3 : m ≤ earArea (by omega) w' 3 := by
            simpa [w', earArea_shiftIter (by omega) w 4 3] using hear 2
          have he4 : m ≤ earArea (by omega) w' 4 := by
            simpa [w', earArea_shiftIter (by omega) w 4 4] using hear 3
          have hS5' : 5 * m ≤ polygonArea (by omega) w' := by rw [hSw', hS_eq]; linarith
          rw [← hSw']
          exact convex_pentagon_area_ge_of_two_adjacent_three_ears hw' hm.le
            he0 he1 he2 he3 he4 hS5'
      · -- d 0 <= -m and d 1 <= -m (adjacent pair 0, 1)
        have hA0 : 3 * m ≤ earArea (by omega) w 0 := by
          have hid : earArea (by omega) w 0 = r 4 + r 0 - d 0 := by
            change signedArea (w 4) (w 0) (w 1) =
              signedArea p (w 4) (w 0) + signedArea p (w 0) (w 1) - signedArea p (w 4) (w 1)
            unfold signedArea; ring
          linarith
        have hA1 : 3 * m ≤ earArea (by omega) w 1 := by
          have hid : earArea (by omega) w 1 = r 0 + r 1 - d 1 := by
            change signedArea (w 0) (w 1) (w 2) =
              signedArea p (w 0) (w 1) + signedArea p (w 1) (w 2) - signedArea p (w 0) (w 2)
            unfold signedArea; ring
          linarith
        have hS5 : 5 * m ≤ polygonArea (by omega) w := by rw [hS_eq]; linarith
        exact convex_pentagon_area_ge_of_two_adjacent_three_ears hw hm.le
          hA0 hA1 (hear 2) (hear 3) (hear 4) hS5
    · -- d 0 <= -m and d 3 <= -m (non-adjacent)
      have hpos : 0 < signedArea (w 1) (w 2) (w 4) := hw 1 2 4 (by decide) (by decide)
      have hid : signedArea (w 1) (w 2) (w 4) = r 1 + d 0 + d 3 := by
        change signedArea (w 1) (w 2) (w 4) =
          signedArea p (w 1) (w 2) + signedArea p (w 4) (w 1) + signedArea p (w 2) (w 4)
        unfold signedArea; ring
      rw [hS_eq]; linarith
  · -- d 0 <= -m and d 2 <= -m (non-adjacent)
    have hpos : 0 < signedArea (w 1) (w 3) (w 4) := hw 1 3 4 (by decide) (by decide)
    have hid : signedArea (w 1) (w 3) (w 4) = r 3 + d 0 + d 2 := by
      change signedArea (w 1) (w 3) (w 4) =
        signedArea p (w 3) (w 4) + signedArea p (w 4) (w 1) + signedArea p (w 1) (w 3)
      unfold signedArea; ring
    rw [hS_eq]; linarith

/-- Pentagon-plus-interior-point six-point theorem: if `v` is a counterclockwise convex pentagon
and `p` is an interior point such that all hull ears, radial triangles, and diagonal-through-`p`
triangles have area at least `m > 0`, then `6 * m ≤ polygonArea v`. -/
theorem pentagon_interior_six_point_area_ge {v : Fin 5 → Plane} (hv : IsCCWConvexPolygon v)
    {p : Plane} {m : ℝ} (hm : 0 < m)
    (hear : ∀ i : Fin 5, m ≤ earArea (by omega) v i)
    (hrad : ∀ i : Fin 5, m ≤ signedArea p (v i) (v (nextIdx (by omega) i)))
    (hdiag : ∀ i : Fin 5,
      m ≤ |signedArea p (v (prevIdx (by omega) i)) (v (nextIdx (by omega) i))|) :
    6 * m ≤ polygonArea (by omega) v := by
  let r : Fin 5 → ℝ := fun i => signedArea p (v i) (v (nextIdx (by omega) i))
  let d : Fin 5 → ℝ := fun i => signedArea p (v (prevIdx (by omega) i)) (v (nextIdx (by omega) i))
  by_cases hall_pos : ∀ i : Fin 5, m ≤ d i
  · have hr0 : m ≤ r 0 := hrad 0; have hr1 : m ≤ r 1 := hrad 1; have hr2 : m ≤ r 2 := hrad 2
    have hr3 : m ≤ r 3 := hrad 3; have hr4 : m ≤ r 4 := hrad 4
    have hd0 : m ≤ d 0 := hall_pos 0; have hd1 : m ≤ d 1 := hall_pos 1
    have hd2 : m ≤ d 2 := hall_pos 2; have hd3 : m ≤ d 3 := hall_pos 3
    have hd4 : m ≤ d 4 := hall_pos 4
    let S := polygonArea (by omega) v
    have hS_eq : S = r 0 + r 1 + r 2 + r 3 + r 4 := by
      unfold S; rw [← sum_signedArea_eq_polygonArea (by omega) v p, Fin.sum_univ_five]
    have hp0 : r 4 * r 1 = d 0 * d 1 + r 0 * d 3 := by
      change signedArea p (v 4) (v 0) * signedArea p (v 1) (v 2) =
        signedArea p (v 4) (v 1) * signedArea p (v 0) (v 2) +
        signedArea p (v 0) (v 1) * signedArea p (v 2) (v 4)
      unfold signedArea; ring
    have hp1 : r 0 * r 2 = d 1 * d 2 + r 1 * d 4 := by
      change signedArea p (v 0) (v 1) * signedArea p (v 2) (v 3) =
        signedArea p (v 0) (v 2) * signedArea p (v 1) (v 3) +
        signedArea p (v 1) (v 2) * signedArea p (v 3) (v 0)
      unfold signedArea; ring
    have hp2 : r 1 * r 3 = d 2 * d 3 + r 2 * d 0 := by
      change signedArea p (v 1) (v 2) * signedArea p (v 3) (v 4) =
        signedArea p (v 1) (v 3) * signedArea p (v 2) (v 4) +
        signedArea p (v 2) (v 3) * signedArea p (v 4) (v 1)
      unfold signedArea; ring
    have hp3 : r 2 * r 4 = d 3 * d 4 + r 3 * d 1 := by
      change signedArea p (v 2) (v 3) * signedArea p (v 4) (v 0) =
        signedArea p (v 2) (v 4) * signedArea p (v 3) (v 0) +
        signedArea p (v 3) (v 4) * signedArea p (v 0) (v 2)
      unfold signedArea; ring
    have hp4 : r 3 * r 0 = d 4 * d 0 + r 4 * d 2 := by
      change signedArea p (v 3) (v 4) * signedArea p (v 0) (v 1) =
        signedArea p (v 3) (v 0) * signedArea p (v 4) (v 1) +
        signedArea p (v 4) (v 0) * signedArea p (v 1) (v 3)
      unfold signedArea; ring
    have q0 := mul_le_mul hd0 hd1 hm.le (by linarith)
    have q1 := mul_le_mul hd1 hd2 hm.le (by linarith)
    have q2 := mul_le_mul hd2 hd3 hm.le (by linarith)
    have q3 := mul_le_mul hd3 hd4 hm.le (by linarith)
    have q4 := mul_le_mul hd4 hd0 hm.le (by linarith)
    have s0 := mul_le_mul_of_nonneg_left hd3 (by linarith : 0 ≤ r 0)
    have s1 := mul_le_mul_of_nonneg_left hd4 (by linarith : 0 ≤ r 1)
    have s2 := mul_le_mul_of_nonneg_left hd0 (by linarith : 0 ≤ r 2)
    have s3 := mul_le_mul_of_nonneg_left hd1 (by linarith : 0 ≤ r 3)
    have s4 := mul_le_mul_of_nonneg_left hd2 (by linarith : 0 ≤ r 4)
    have hcyc_ge : 5 * m ^ 2 + m * S ≤
        r 0 * r 2 + r 2 * r 4 + r 4 * r 1 + r 1 * r 3 + r 3 * r 0 := by
      rw [hS_eq]; nlinarith
    have hmotzkin := five_cycle_sum_sq_ge_four_mul (r 0) (r 2) (r 4) (r 1) (r 3)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hS_sq : 4 * (5 * m ^ 2 + m * S) ≤ S ^ 2 := by
      have hrew : (r 0 + r 2 + r 4 + r 1 + r 3) ^ 2 = S ^ 2 := by rw [hS_eq]; ring
      linarith
    have hprod : 0 ≤ (S - 6 * m) * (S + 2 * m) := by
      have : (S - 6 * m) * (S + 2 * m) =
          (S ^ 2 - 4 * (5 * m ^ 2 + m * S)) + 8 * m ^ 2 := by ring
      nlinarith [sq_nonneg m]
    have hpos_fac : 0 < S + 2 * m := by rw [hS_eq]; linarith
    have := nonneg_of_mul_nonneg_left hprod hpos_fac
    change 6 * m ≤ S; linarith
  · have hex_neg : ∃ i : Fin 5, d i ≤ -m := by
      by_contra hnone
      apply hall_pos
      intro i
      rcases le_abs.mp (hdiag i) with h | h
      · exact h
      · exfalso; exact hnone ⟨i, by linarith⟩
    obtain ⟨i, hi_neg⟩ := hex_neg
    let w : Fin 5 → Plane := fun t => v ⟨(t.1 + i.1) % 5, Nat.mod_lt _ (by omega)⟩
    have hw : IsCCWConvexPolygon w := hv.shiftIter (by omega) i.1
    have hSw : polygonArea (by omega) w = polygonArea (by omega) v :=
      polygonArea_shiftIter (by omega) v i.1
    rw [← hSw]
    refine @pentagon_interior_neg_d0 w hw p m hm ?_ ?_ ?_ ?_
    · intro t
      rw [earArea_shiftIter (by omega) v i.1 t]
      exact hear _
    · intro t
      have hnext : nextIdx (by omega) (⟨(t.1 + i.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
          ⟨((nextIdx (by omega) t).1 + i.1) % 5, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [nextIdx]; rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
      dsimp only [w]
      rw [← hnext]
      exact hrad _
    · intro t
      have hprev : prevIdx (by omega) (⟨(t.1 + i.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
          ⟨((prevIdx (by omega) t).1 + i.1) % 5, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [prevIdx]; omega
      have hnext : nextIdx (by omega) (⟨(t.1 + i.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
          ⟨((nextIdx (by omega) t).1 + i.1) % 5, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [nextIdx]; omega
      dsimp only [w]
      rw [← hprev, ← hnext]
      exact hdiag _
    · have hp0 : (⟨((4 : Fin 5).1 + i.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
          prevIdx (by omega) i := by
        ext; simp only [prevIdx]; omega
      have hn0 : (⟨((1 : Fin 5).1 + i.1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
          nextIdx (by omega) i := by
        ext; simp only [nextIdx]; omega
      dsimp only [w]
      rw [hp0, hn0]
      exact hi_neg

/-- Dress-Yang-Zeng six-point planar convex-hull theorem: for every six-point configuration `S` in
the plane whose distinct triples all determine triangles of area at least `m > 0`, `S` contains the
vertices of a counterclockwise convex `h`-gon `v` (`3 ≤ h ≤ 6`) satisfying
`6 * m ≤ polygonArea v`. -/
theorem dress_yang_zeng_six_point_bound {S : Finset Plane} (hcard : S.card = 6)
    {m : ℝ} (hm : 0 < m)
    (hmin : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → m ≤ triangleArea p q r) :
    ∃ (h : ℕ) (hh : 3 ≤ h) (v : Fin h → Plane),
      h ≤ 6 ∧ IsCCWConvexPolygon v ∧ Finset.univ.image v ⊆ S ∧
        6 * m ≤ polygonArea (by omega) v := by
  obtain ⟨h, hh, v, hle, hv, hvS, htri, hint⟩ :=
    planar_hull_decomposition (by omega : 3 ≤ S.card) hm hmin
  rw [hcard] at hle htri
  refine ⟨h, hh, v, hle, hv, hvS, ?_⟩
  have hcases : h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · norm_num at htri; linarith
  · norm_num at htri; linarith
  · have hinj : Function.Injective v := hv.injective (by omega)
    have himg_card : (Finset.univ.image v).card = 5 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hsdiff_card : (S \ Finset.univ.image v).card = 1 := by
      rw [Finset.card_sdiff_of_subset hvS, hcard, himg_card]
    obtain ⟨p, hp_mem⟩ : (S \ Finset.univ.image v).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨hpS, hpnot⟩ := Finset.mem_sdiff.mp hp_mem
    have hmemS (idx : Fin 5) : v idx ∈ S :=
      hvS (Finset.mem_image_of_mem v (Finset.mem_univ idx))
    refine pentagon_interior_six_point_area_ge hv hm (fun i => ?_)
      (fun i => hint p hp_mem i) (fun i => ?_)
    · rw [earArea_eq_triangleArea (by omega) hv i]
      have hp_ne_i : prevIdx (by omega) i ≠ i := by
        fin_cases i <;> simp [prevIdx]
      have hi_ne_n : i ≠ nextIdx (by omega) i := by
        fin_cases i <;> simp [nextIdx]
      have hp_ne_n : prevIdx (by omega) i ≠ nextIdx (by omega) i := by
        fin_cases i <;> simp [prevIdx, nextIdx]
      exact hmin _ (hmemS _) _ (hmemS _) _ (hmemS _)
        (hinj.ne hp_ne_i) (hinj.ne hi_ne_n) (hinj.ne hp_ne_n)
    · rw [← triangleArea_eq_abs_signedArea]
      have h1 : p ≠ v (prevIdx (by omega) i) := fun heq =>
        hpnot (heq ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
      have h2 : p ≠ v (nextIdx (by omega) i) := fun heq =>
        hpnot (heq ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))
      have h12_idx : prevIdx (by omega) i ≠ nextIdx (by omega) i := by
        fin_cases i <;> simp [prevIdx, nextIdx]
      exact hmin p hpS _ (hmemS _) _ (hmemS _) h1 (hinj.ne h12_idx) h2
  · have hinj : Function.Injective v := hv.injective (by omega)
    have hmemS (idx : Fin 6) : v idx ∈ S :=
      hvS (Finset.mem_image_of_mem v (Finset.mem_univ idx))
    refine convex_hexagon_area_ge_of_ears hv hm.le (fun i => ?_)
    rw [earArea_eq_triangleArea (by omega) hv i]
    have hp_ne_i : prevIdx (by omega) i ≠ i := by fin_cases i <;> simp [prevIdx]
    have hi_ne_n : i ≠ nextIdx (by omega) i := by fin_cases i <;> simp [nextIdx]
    have hp_ne_n : prevIdx (by omega) i ≠ nextIdx (by omega) i := by fin_cases i <;> simp [prevIdx, nextIdx]
    exact hmin _ (hmemS _) _ (hmemS _) _ (hmemS _)
      (hinj.ne hp_ne_i) (hinj.ne hi_ne_n) (hinj.ne hp_ne_n)

end TruthMines.Results.HeilbronnTriangle
