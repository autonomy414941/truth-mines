module

public import TruthMines.Results.PPWEigenvalueSumConjecture.EllipseBartaWitness

/-!
# Full-Cover Anisotropic Barta Reduction (`PlanarPPWBartaCoverHolds` → Rescaled Trial Energy Bound)

Bridges the finite rational certificate `PlanarPPWBartaCoverHolds` 1-to-1 across the entire
anisotropy range `h ∈ [0, 1)`:

* **Slab 0 (`h ∈ [0, 36/200]`)**: `O(h²)`-divided disk Barta family (`Regime1SlabCert certSlab0`)
  with exact cancellation of the `O(h⁰)` and `O(h¹)` deficits and quadratic-over-affine
  perspective convexity.
* **Slabs 1–5 (`h ∈ [36/200, 170/200]`)**: disk-supported Barta witnesses (`DiskSlabCert`).
* **Slabs 6–8 (`h ∈ [170/200, 1)`)**: elongated ellipse-supported Barta witnesses
  (`EllipseSlabCert`), including the `h_b = 1` endpoint of `certSlab8`.
-/


@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology ContinuousLinearMap Set
open scoped BigOperators Real
open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.PPWEigenvalueSumConjecture

noncomputable section

/-! ## 1. Slab-0 (`Regime1SlabCert`) Bessel & Polynomial Identities and Piece Constructors -/

private lemma j0Sq_mul_uSq_eq {t : ℝ} (ht : t < 1) :
    firstZeroBesselJ0 ^ 2 * (1 - t) ^ 2 =
      -4 * (1 - t) * besselF t - 4 * t * (1 - t) * besselV0AnisoU t := by
  have hD : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht)
  have hode := abDen_ode t
  unfold besselF besselV0AnisoU
  apply mul_right_cancel₀ hD
  calc
    firstZeroBesselJ0 ^ 2 * (1 - t) ^ 2 * abDen t
        = (1 - t) ^ 2 * (4 * t * deriv (deriv abDen) t + 4 * deriv abDen t +
            firstZeroBesselJ0 ^ 2 * abDen t) -
          4 * (1 - t) ^ 2 * deriv abDen t -
          4 * t * (1 - t) ^ 2 * deriv (deriv abDen) t := by ring
    _ = -4 * (1 - t) ^ 2 * deriv abDen t - 4 * t * (1 - t) ^ 2 * deriv (deriv abDen) t := by
        rw [hode, mul_zero, zero_sub]; ring
    _ = (-4 * (1 - t) * ((1 - t) * deriv abDen t / abDen t) -
          4 * t * (1 - t) * ((1 - t) * (deriv (deriv abDen) t / abDen t))) * abDen t := by
        field_simp [hD]

private lemma hasDerivAt_regime1PA (sl : Regime1SlabData) (t : ℝ) :
    HasDerivAt (regime1PA sl) (regime1PAD1 sl t) t := by
  unfold regime1PA regime1PAD1
  have hu : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  have hp := hasDerivAt_poly1DP sl.cPA certDenom t
  exact ((hu.mul hp).const_add (regime1PAConst sl)).congr_deriv (by ring)

private lemma hasDerivAt_regime1A (sl : Regime1SlabData) (t : ℝ) :
    HasDerivAt (regime1A sl) (regime1AD1 sl t) t := by
  unfold regime1A regime1AD1
  have hu : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  exact (hu.mul (hasDerivAt_regime1PA sl t)).congr_deriv (by ring)

private def mkDiskDriftPiece1 {K K_c dG dG_c : Plane → ℝ}
    (hKc : Continuous K_c) (hdGc : Continuous dG_c)
    (hK_eq : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 < 1 → K_c y = K y)
    (hdG_eq : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 < 1 → dG_c y = dG y)
    (hderiv : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 < 1 →
      HasDerivAt (fun s => s * (1 - (s ^ 2 + y.2 ^ 2)) * K (s, y.2)) (dG y) y.1) :
    DriftPiece1 1 1 where
  U := fun y => if y.1 ^ 2 + y.2 ^ 2 < 1 then y.1 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * K y else 0
  dU := fun y => if y.1 ^ 2 + y.2 ^ 2 < 1 then dG y else 0
  cont_U := by
    have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    let g : Plane → ℝ := fun y => y.1 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * K_c y
    have hg : Continuous g :=
      (continuous_fst.mul (continuous_const.sub hcont_t)).mul hKc
    have heq : (fun y : Plane =>
        if y.1 ^ 2 + y.2 ^ 2 < 1 then y.1 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * K y else 0) =
        fun y => if y.1 ^ 2 + y.2 ^ 2 < 1 then g y else 0 := by
      ext y
      by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
      · simp only [hlt, ↓reduceIte, g, hK_eq y hlt]
      · simp only [hlt, ↓reduceIte]
    rw [heq]
    exact continuous_if_normSq_lt_one hg (fun y hy => by dsimp [g]; rw [hy]; ring)
  U_bdd := by
    have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    let g : Plane → ℝ := fun y => y.1 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * K_c y
    have hg : Continuous g :=
      (continuous_fst.mul (continuous_const.sub hcont_t)).mul hKc
    exact exists_bound_of_piecewise_ball (R := 1) zero_le_one hg
      (fun y hy => by simp [hy, g, hK_eq y hy])
      (fun y hy => by simp [not_lt.mpr hy])
  meas_dU := by
    have heq : (fun y : Plane => if y.1 ^ 2 + y.2 ^ 2 < 1 then dG y else 0) =
        fun y => if y.1 ^ 2 + y.2 ^ 2 < 1 then dG_c y else 0 := by
      ext y
      by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
      · simp only [hlt, ↓reduceIte, hdG_eq y hlt]
      · simp only [hlt, ↓reduceIte]
    rw [heq]
    exact aestronglyMeasurable_if_normSq_lt hdGc
  dU_bdd := exists_bound_of_piecewise_ball (R := 1) zero_le_one hdGc
    (fun y hy => by simp [hy, hdG_eq y hy])
    (fun y hy => by simp [not_lt.mpr hy])
  deriv_U := fun y hy => by
    have hne : y.1 ^ 2 + y.2 ^ 2 ≠ 1 := fun h1 => hy (Or.inl h1)
    have hct : Continuous (fun s : ℝ => s ^ 2 + y.2 ^ 2) :=
      (continuous_id.pow 2).add continuous_const
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      have hev : (fun s : ℝ =>
          if s ^ 2 + y.2 ^ 2 < 1 then s * (1 - (s ^ 2 + y.2 ^ 2)) * K (s, y.2) else 0) =ᶠ[𝓝 y.1]
          fun s => s * (1 - (s ^ 2 + y.2 ^ 2)) * K (s, y.2) := by
        filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
        have hs' : s ^ 2 + y.2 ^ 2 < 1 := hs
        simp only [hs', ↓reduceIte]
      exact (hderiv y hlt).congr_of_eventuallyEq hev
    · have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr (le_of_lt hgt)
      simp only [hnot, ↓reduceIte]
      have hev : (fun s : ℝ =>
          if s ^ 2 + y.2 ^ 2 < 1 then s * (1 - (s ^ 2 + y.2 ^ 2)) * K (s, y.2) else 0) =ᶠ[𝓝 y.1]
          fun _ => 0 := by
        filter_upwards [hct.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
        have hs' : 1 < s ^ 2 + y.2 ^ 2 := hs
        simp only [not_lt.mpr (le_of_lt hs'), ↓reduceIte]
      exact (hasDerivAt_const y.1 0).congr_of_eventuallyEq hev

private def mkDiskDriftPiece2 {K K_c dG dG_c : Plane → ℝ}
    (hKc : Continuous K_c) (hdGc : Continuous dG_c)
    (hK_eq : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 < 1 → K_c y = K y)
    (hdG_eq : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 < 1 → dG_c y = dG y)
    (hderiv : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 < 1 →
      HasDerivAt (fun s => s * (1 - (y.1 ^ 2 + s ^ 2)) * K (y.1, s)) (dG y) y.2) :
    DriftPiece2 1 1 where
  U := fun y => if y.1 ^ 2 + y.2 ^ 2 < 1 then y.2 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * K y else 0
  dU := fun y => if y.1 ^ 2 + y.2 ^ 2 < 1 then dG y else 0
  cont_U := by
    have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    let g : Plane → ℝ := fun y => y.2 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * K_c y
    have hg : Continuous g :=
      (continuous_snd.mul (continuous_const.sub hcont_t)).mul hKc
    have heq : (fun y : Plane =>
        if y.1 ^ 2 + y.2 ^ 2 < 1 then y.2 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * K y else 0) =
        fun y => if y.1 ^ 2 + y.2 ^ 2 < 1 then g y else 0 := by
      ext y
      by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
      · simp only [hlt, ↓reduceIte, g, hK_eq y hlt]
      · simp only [hlt, ↓reduceIte]
    rw [heq]
    exact continuous_if_normSq_lt_one hg (fun y hy => by dsimp [g]; rw [hy]; ring)
  U_bdd := by
    have hcont_t : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    let g : Plane → ℝ := fun y => y.2 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * K_c y
    have hg : Continuous g :=
      (continuous_snd.mul (continuous_const.sub hcont_t)).mul hKc
    exact exists_bound_of_piecewise_ball (R := 1) zero_le_one hg
      (fun y hy => by simp [hy, g, hK_eq y hy])
      (fun y hy => by simp [not_lt.mpr hy])
  meas_dU := by
    have heq : (fun y : Plane => if y.1 ^ 2 + y.2 ^ 2 < 1 then dG y else 0) =
        fun y => if y.1 ^ 2 + y.2 ^ 2 < 1 then dG_c y else 0 := by
      ext y
      by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
      · simp only [hlt, ↓reduceIte, hdG_eq y hlt]
      · simp only [hlt, ↓reduceIte]
    rw [heq]
    exact aestronglyMeasurable_if_normSq_lt hdGc
  dU_bdd := exists_bound_of_piecewise_ball (R := 1) zero_le_one hdGc
    (fun y hy => by simp [hy, hdG_eq y hy])
    (fun y hy => by simp [not_lt.mpr hy])
  deriv_U := fun y hy => by
    have hne : y.1 ^ 2 + y.2 ^ 2 ≠ 1 := fun h1 => hy (Or.inl h1)
    have hct : Continuous (fun s : ℝ => y.1 ^ 2 + s ^ 2) :=
      continuous_const.add (continuous_id.pow 2)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      have hev : (fun s : ℝ =>
          if y.1 ^ 2 + s ^ 2 < 1 then s * (1 - (y.1 ^ 2 + s ^ 2)) * K (y.1, s) else 0) =ᶠ[𝓝 y.2]
          fun s => s * (1 - (y.1 ^ 2 + s ^ 2)) * K (y.1, s) := by
        filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
        have hs' : y.1 ^ 2 + s ^ 2 < 1 := hs
        simp only [hs', ↓reduceIte]
      exact (hderiv y hlt).congr_of_eventuallyEq hev
    · have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr (le_of_lt hgt)
      simp only [hnot, ↓reduceIte]
      have hev : (fun s : ℝ =>
          if y.1 ^ 2 + s ^ 2 < 1 then s * (1 - (y.1 ^ 2 + s ^ 2)) * K (y.1, s) else 0) =ᶠ[𝓝 y.2]
          fun _ => 0 := by
        filter_upwards [hct.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
        have hs' : 1 < y.1 ^ 2 + s ^ 2 := hs
        simp only [not_lt.mpr (le_of_lt hs'), ↓reduceIte]
      exact (hasDerivAt_const y.2 0).congr_of_eventuallyEq hev

private def regime1Phi1 (sl : Regime1SlabData) (p : Plane) : ℝ :=
  (p.1 - p.2) * poly1DP sl.cP1Num (sl.cP1Den : ℝ) (p.1 + p.2)

private def regime1Phi1x (sl : Regime1SlabData) (p : Plane) : ℝ :=
  poly1DP sl.cP1Num (sl.cP1Den : ℝ) (p.1 + p.2) +
    (p.1 - p.2) * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) (p.1 + p.2)

private def regime1Phi1z (sl : Regime1SlabData) (p : Plane) : ℝ :=
  -poly1DP sl.cP1Num (sl.cP1Den : ℝ) (p.1 + p.2) +
    (p.1 - p.2) * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) (p.1 + p.2)

private def regime1Phi1xx (sl : Regime1SlabData) (p : Plane) : ℝ :=
  2 * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) (p.1 + p.2) +
    (p.1 - p.2) * poly1DD2 sl.cP1Num (sl.cP1Den : ℝ) (p.1 + p.2)

private def regime1Phi1zz (sl : Regime1SlabData) (p : Plane) : ℝ :=
  -2 * poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) (p.1 + p.2) +
    (p.1 - p.2) * poly1DD2 sl.cP1Num (sl.cP1Den : ℝ) (p.1 + p.2)

private lemma hasDerivAt_add_const_comp {f : ℝ → ℝ} {f' : ℝ} (x z : ℝ)
    (hf : HasDerivAt f f' (x + z)) :
    HasDerivAt (fun s => f (s + z)) f' x := by
  have h1 : HasDerivAt (fun s => s + z) 1 x := (hasDerivAt_id' x).add_const z
  simpa only [Function.comp_def, mul_one] using HasDerivAt.comp x hf h1

private lemma hasDerivAt_const_add_comp {f : ℝ → ℝ} {f' : ℝ} (x z : ℝ)
    (hf : HasDerivAt f f' (x + z)) :
    HasDerivAt (fun s => f (x + s)) f' z := by
  have h1 : HasDerivAt (fun s => x + s) 1 z := (hasDerivAt_id' z).const_add x
  simpa only [Function.comp_def, mul_one] using HasDerivAt.comp z hf h1

private def regime1W1Piece (sl : Regime1SlabData) : WeightPiece 1 1 :=
  let hp0 := contDiff_poly1DP sl.cP1Num (sl.cP1Den : ℝ)
  let hp1 := contDiff_poly1DD1 sl.cP1Num (sl.cP1Den : ℝ)
  let hp2 := contDiff_poly1DD2 sl.cP1Num (sl.cP1Den : ℝ)
  let hsum_cont : Continuous (fun p : Plane => p.1 + p.2) := continuous_fst.add continuous_snd
  let hdiff_cont : Continuous (fun p : Plane => p.1 - p.2) := continuous_fst.sub continuous_snd
  truncEllWeightPiece 1 1 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩)
    (regime1Phi1 sl) (regime1Phi1x sl) (regime1Phi1z sl) (regime1Phi1xx sl) (regime1Phi1zz sl)
    ((contDiff_fst.sub contDiff_snd).mul (hp0.of_le (by simp) |>.comp (contDiff_fst.add contDiff_snd)))
    ((hp0.continuous.comp hsum_cont).add (hdiff_cont.mul (hp1.continuous.comp hsum_cont)))
    ((hp0.continuous.comp hsum_cont).neg.add (hdiff_cont.mul (hp1.continuous.comp hsum_cont)))
    (((continuous_const.mul (hp1.continuous.comp hsum_cont))).add
      (hdiff_cont.mul (hp2.continuous.comp hsum_cont)))
    (((continuous_const.mul (hp1.continuous.comp hsum_cont))).add
      (hdiff_cont.mul (hp2.continuous.comp hsum_cont)))
    (fun p => by
      unfold regime1Phi1 regime1Phi1x regime1Phi1z
      have hd1 : HasFDerivAt (fun q : Plane => q.1 - q.2) (fst ℝ ℝ ℝ - snd ℝ ℝ ℝ) p :=
        ((fst ℝ ℝ ℝ).hasFDerivAt (x := p)).sub ((snd ℝ ℝ ℝ).hasFDerivAt (x := p))
      have hd2 : HasFDerivAt (fun q : Plane => poly1DP sl.cP1Num (sl.cP1Den : ℝ) (q.1 + q.2))
          ((poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) (p.1 + p.2)) • (fst ℝ ℝ ℝ + snd ℝ ℝ ℝ)) p := by
        have hsum : HasFDerivAt (fun q : Plane => q.1 + q.2) (fst ℝ ℝ ℝ + snd ℝ ℝ ℝ) p :=
          ((fst ℝ ℝ ℝ).hasFDerivAt (x := p)).add ((snd ℝ ℝ ℝ).hasFDerivAt (x := p))
        exact HasDerivAt.comp_hasFDerivAt p
          (hasDerivAt_poly1DP sl.cP1Num (sl.cP1Den : ℝ) (p.1 + p.2)) hsum
      refine (hd1.mul hd2).congr_fderiv ?_
      refine ContinuousLinearMap.ext (fun v => ?_)
      simp [smul_eq_mul]; ring)
    (fun x z => by
      unfold regime1Phi1 regime1Phi1x
      have h1 : HasDerivAt (fun s => s - z) 1 x := (hasDerivAt_id' x).sub_const z
      have h2 := hasDerivAt_add_const_comp x z (hasDerivAt_poly1DP sl.cP1Num (sl.cP1Den : ℝ) (x + z))
      exact (h1.mul h2).congr_deriv (by dsimp only [Pi.mul_apply]; ring))
    (fun x z => by
      unfold regime1Phi1x regime1Phi1xx
      have h0 := hasDerivAt_add_const_comp x z (hasDerivAt_poly1DP sl.cP1Num (sl.cP1Den : ℝ) (x + z))
      have h1 : HasDerivAt (fun s => s - z) 1 x := (hasDerivAt_id' x).sub_const z
      have h2 := hasDerivAt_add_const_comp x z (hasDerivAt_poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) (x + z))
      exact (h0.add (h1.mul h2)).congr_deriv (by dsimp only [Pi.add_apply, Pi.mul_apply]; ring))
    (fun x z => by
      unfold regime1Phi1 regime1Phi1z
      have h1 : HasDerivAt (fun s => x - s) (-1) z := (hasDerivAt_id' z).const_sub x
      have h2 := hasDerivAt_const_add_comp x z (hasDerivAt_poly1DP sl.cP1Num (sl.cP1Den : ℝ) (x + z))
      exact (h1.mul h2).congr_deriv (by dsimp only [Pi.mul_apply]; ring))
    (fun x z => by
      unfold regime1Phi1z regime1Phi1zz
      have h0 := hasDerivAt_const_add_comp x z (hasDerivAt_poly1DP sl.cP1Num (sl.cP1Den : ℝ) (x + z))
      have h1 : HasDerivAt (fun s => x - s) (-1) z := (hasDerivAt_id' z).const_sub x
      have h2 := hasDerivAt_const_add_comp x z (hasDerivAt_poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) (x + z))
      exact (h0.neg.add (h1.mul h2)).congr_deriv
        (by dsimp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]; ring))

private def regime1WP (sl : Regime1SlabData) (h : ℝ) : WeightPiece 1 1 :=
  ((besselWeightPiece 1 1).add (WeightPiece.smul h (regime1W1Piece sl))).add
    (WeightPiece.smul (h ^ 2)
      (truncChebWeightPiece 1 1 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩) sl.degP2 0 sl.cP2))

private def regime1K11 (sl : Regime1SlabData) (y : Plane) : ℝ :=
  let t := y.1 ^ 2 + y.2 ^ 2
  let q := y.1 ^ 2 - y.2 ^ 2
  2 * besselF t * q * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t +
    q * regime1PA sl t - 2 * y.2 ^ 2 * regime1KB sl t

private def regime1D11 (sl : Regime1SlabData) (y : Plane) : ℝ :=
  let t := y.1 ^ 2 + y.2 ^ 2
  let u := 1 - t
  let q := y.1 ^ 2 - y.2 ^ 2
  let F := besselF t
  let P1 := poly1DP sl.cP1Num (sl.cP1Den : ℝ) t
  let P1d := poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t
  2 * (3 * y.1 ^ 2 - y.2 ^ 2) * u * F * P1 +
    4 * y.1 ^ 2 * q * (-2 * F + u * besselV0AnisoU t - F ^ 2) * P1 +
    4 * y.1 ^ 2 * q * u * F * P1d +
    ((3 * y.1 ^ 2 - y.2 ^ 2) * regime1A sl t + 2 * y.1 ^ 2 * q * regime1AD1 sl t -
      2 * y.2 ^ 2 * regime1B sl t - 4 * y.1 ^ 2 * y.2 ^ 2 * deriv (regime1B sl) t)

private def regime1K12 (sl : Regime1SlabData) (y : Plane) : ℝ :=
  let t := y.1 ^ 2 + y.2 ^ 2
  let q := y.1 ^ 2 - y.2 ^ 2
  2 * besselF t * q * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t +
    q * regime1PA sl t + 2 * y.1 ^ 2 * regime1KB sl t

private def regime1D12 (sl : Regime1SlabData) (y : Plane) : ℝ :=
  let t := y.1 ^ 2 + y.2 ^ 2
  let u := 1 - t
  let q := y.1 ^ 2 - y.2 ^ 2
  let F := besselF t
  let P1 := poly1DP sl.cP1Num (sl.cP1Den : ℝ) t
  let P1d := poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t
  2 * (y.1 ^ 2 - 3 * y.2 ^ 2) * u * F * P1 +
    4 * y.2 ^ 2 * q * (-2 * F + u * besselV0AnisoU t - F ^ 2) * P1 +
    4 * y.2 ^ 2 * q * u * F * P1d +
    ((y.1 ^ 2 - 3 * y.2 ^ 2) * regime1A sl t + 2 * y.2 ^ 2 * q * regime1AD1 sl t +
      2 * y.1 ^ 2 * regime1B sl t + 4 * y.1 ^ 2 * y.2 ^ 2 * deriv (regime1B sl) t)

private def regime1K2F (sl : Regime1SlabData) (y : Plane) : ℝ :=
  2 * besselF (y.1 ^ 2 + y.2 ^ 2) * bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)

private def regime1D2F1 (sl : Regime1SlabData) (y : Plane) : ℝ :=
  let t := y.1 ^ 2 + y.2 ^ 2
  let u := 1 - t
  let F := besselF t
  let P2v := bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)
  let P2x := bivarChebPx sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)
  2 * u * F * P2v + 4 * y.1 ^ 2 * (-2 * F + u * besselV0AnisoU t - F ^ 2) * P2v +
    4 * y.1 ^ 2 * u * F * P2x

private def regime1D2F2 (sl : Regime1SlabData) (y : Plane) : ℝ :=
  let t := y.1 ^ 2 + y.2 ^ 2
  let u := 1 - t
  let F := besselF t
  let P2v := bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)
  let P2z := bivarChebPz sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)
  2 * u * F * P2v + 4 * y.2 ^ 2 * (-2 * F + u * besselV0AnisoU t - F ^ 2) * P2v +
    4 * y.2 ^ 2 * u * F * P2z

private def regime1Oh1DP1 (sl : Regime1SlabData) (P : ClampedBesselPack sl) : DriftPiece1 1 1 :=
  let ht : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  let hq : Continuous (fun y : Plane => y.1 ^ 2 - y.2 ^ 2) :=
    (continuous_fst.pow 2).sub (continuous_snd.pow 2)
  let hu : Continuous (fun y : Plane => 1 - (y.1 ^ 2 + y.2 ^ 2)) := continuous_const.sub ht
  let hP1 : Continuous (fun y : Plane => poly1DP sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + y.2 ^ 2)) :=
    (contDiff_poly1DP sl.cP1Num (sl.cP1Den : ℝ)).continuous.comp ht
  let hP1d : Continuous (fun y : Plane => poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + y.2 ^ 2)) :=
    (contDiff_poly1DD1 sl.cP1Num (sl.cP1Den : ℝ)).continuous.comp ht
  let hPA : Continuous (fun y : Plane => regime1PA sl (y.1 ^ 2 + y.2 ^ 2)) :=
    (continuous_const.add (hu.mul ((contDiff_poly1DP sl.cPA certDenom).continuous.comp ht)))
  let hA : Continuous (fun y : Plane => regime1A sl (y.1 ^ 2 + y.2 ^ 2)) := hu.mul hPA
  let hAd : Continuous (fun y : Plane => regime1AD1 sl (y.1 ^ 2 + y.2 ^ 2)) :=
    hPA.neg.add (hu.mul (((contDiff_poly1DP sl.cPA certDenom).continuous.comp ht).neg.add
      (hu.mul ((contDiff_poly1DD1 sl.cPA certDenom).continuous.comp ht))))
  let hF : Continuous (fun y : Plane => P.F_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_F.comp ht
  let hV0 : Continuous (fun y : Plane => P.V0_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_V0.comp ht
  let hKB : Continuous (fun y : Plane => P.KB_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_KB.comp ht
  let hB_c : Continuous (fun y : Plane => (1 - (y.1 ^ 2 + y.2 ^ 2)) * P.KB_c (y.1 ^ 2 + y.2 ^ 2)) :=
    hu.mul hKB
  let hBd : Continuous (fun y : Plane => P.Bd_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_Bd.comp ht
  mkDiskDriftPiece1 (K := regime1K11 sl) (dG := regime1D11 sl)
    (K_c := fun y =>
      2 * P.F_c (y.1 ^ 2 + y.2 ^ 2) * (y.1 ^ 2 - y.2 ^ 2) *
          poly1DP sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + y.2 ^ 2) +
        (y.1 ^ 2 - y.2 ^ 2) * regime1PA sl (y.1 ^ 2 + y.2 ^ 2) -
        2 * y.2 ^ 2 * P.KB_c (y.1 ^ 2 + y.2 ^ 2))
    (dG_c := fun y =>
      let t := y.1 ^ 2 + y.2 ^ 2
      let u := 1 - t
      let q := y.1 ^ 2 - y.2 ^ 2
      let F := P.F_c t
      let P1 := poly1DP sl.cP1Num (sl.cP1Den : ℝ) t
      let P1d := poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t
      2 * (3 * y.1 ^ 2 - y.2 ^ 2) * u * F * P1 +
        4 * y.1 ^ 2 * q * (-2 * F + u * P.V0_c t - F ^ 2) * P1 +
        4 * y.1 ^ 2 * q * u * F * P1d +
        ((3 * y.1 ^ 2 - y.2 ^ 2) * regime1A sl t + 2 * y.1 ^ 2 * q * regime1AD1 sl t -
          2 * y.2 ^ 2 * (u * P.KB_c t) - 4 * y.1 ^ 2 * y.2 ^ 2 * P.Bd_c t))
    (((((continuous_const.mul hF).mul hq).mul hP1).add (hq.mul hPA)).sub
      ((continuous_const.mul (continuous_snd.pow 2)).mul hKB))
    (((((((continuous_const.mul ((continuous_const.mul (continuous_fst.pow 2)).sub (continuous_snd.pow 2))).mul hu).mul hF).mul hP1).add
      ((((continuous_const.mul (continuous_fst.pow 2)).mul hq).mul
        (((continuous_const.mul hF).add (hu.mul hV0)).sub (hF.pow 2))).mul hP1)).add
      (((((continuous_const.mul (continuous_fst.pow 2)).mul hq).mul hu).mul hF).mul hP1d)).add
      (((((((continuous_const.mul (continuous_fst.pow 2)).sub (continuous_snd.pow 2)).mul hA).add
        (((continuous_const.mul (continuous_fst.pow 2)).mul hq).mul hAd)).sub
        ((continuous_const.mul (continuous_snd.pow 2)).mul hB_c)).sub
        (((continuous_const.mul (continuous_fst.pow 2)).mul (continuous_snd.pow 2)).mul hBd))))
    (fun y hlt => by
      have hm : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
      have he := P.eq_on _ hm
      unfold regime1K11; dsimp only
      rw [he.2.2.2.1, he.2.2.2.2.2.2.2.1])
    (fun y hlt => by
      have hm : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
      have he := P.eq_on _ hm
      have hu_ne : 1 - (y.1 ^ 2 + y.2 ^ 2) ≠ 0 := ne_of_gt (by linarith)
      have hB_u : (1 - (y.1 ^ 2 + y.2 ^ 2)) * regime1KB sl (y.1 ^ 2 + y.2 ^ 2) =
          regime1B sl (y.1 ^ 2 + y.2 ^ 2) := by
        unfold regime1KB; exact mul_div_cancel₀ _ hu_ne
      unfold regime1D11; dsimp only
      rw [he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2, hB_u])
    (fun y hlt => by
      have hct : Continuous (fun s : ℝ => s ^ 2 + y.2 ^ 2) :=
        (continuous_id.pow 2).add continuous_const
      have hev : (fun s : ℝ => s * (1 - (s ^ 2 + y.2 ^ 2)) * regime1K11 sl (s, y.2)) =ᶠ[𝓝 y.1]
          fun s =>
            (2 * s * (s ^ 2 - y.2 ^ 2)) *
              ((1 - (s ^ 2 + y.2 ^ 2)) * besselF (s ^ 2 + y.2 ^ 2)) *
              poly1DP sl.cP1Num (sl.cP1Den : ℝ) (s ^ 2 + y.2 ^ 2) +
            (s * (s ^ 2 - y.2 ^ 2)) * regime1A sl (s ^ 2 + y.2 ^ 2) -
            (2 * y.2 ^ 2 * s) * regime1B sl (s ^ 2 + y.2 ^ 2) := by
        filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
        have hs' : s ^ 2 + y.2 ^ 2 < 1 := hs
        have hu_ne : 1 - (s ^ 2 + y.2 ^ 2) ≠ 0 := ne_of_gt (by linarith)
        unfold regime1K11 regime1A regime1KB; dsimp only
        field_simp [hu_ne]
      have ht_d : HasDerivAt (fun s : ℝ => s ^ 2 + y.2 ^ 2) (2 * y.1) y.1 := by
        simpa using (hasDerivAt_pow 2 y.1).add_const (y.2 ^ 2)
      have hsq_d : HasDerivAt (fun s : ℝ => s * (s ^ 2 - y.2 ^ 2)) (3 * y.1 ^ 2 - y.2 ^ 2) y.1 := by
        have h1 := (hasDerivAt_id' y.1).mul ((hasDerivAt_pow 2 y.1).sub_const (y.2 ^ 2))
        exact h1.congr_deriv (by ring)
      have h2sq_d : HasDerivAt (fun s : ℝ => 2 * s * (s ^ 2 - y.2 ^ 2))
          (2 * (3 * y.1 ^ 2 - y.2 ^ 2)) y.1 := by
        have h1 := (hsq_d.const_mul 2)
        change HasDerivAt (fun s : ℝ => 2 * (s * (s ^ 2 - y.2 ^ 2))) _ y.1 at h1
        exact (h1.congr_of_eventuallyEq (Eventually.of_forall (fun s => by ring))).congr_deriv (by ring)
      have huF_d : HasDerivAt (fun s : ℝ => (1 - (s ^ 2 + y.2 ^ 2)) * besselF (s ^ 2 + y.2 ^ 2))
          ((-2 * besselF (y.1 ^ 2 + y.2 ^ 2) +
            (1 - (y.1 ^ 2 + y.2 ^ 2)) * besselV0AnisoU (y.1 ^ 2 + y.2 ^ 2) -
            (besselF (y.1 ^ 2 + y.2 ^ 2)) ^ 2) * (2 * y.1)) y.1 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.1 (hasDerivAt_mul_besselF hlt) ht_d
      have hP1_d : HasDerivAt (fun s : ℝ => poly1DP sl.cP1Num (sl.cP1Den : ℝ) (s ^ 2 + y.2 ^ 2))
          (poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + y.2 ^ 2) * (2 * y.1)) y.1 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.1
          (hasDerivAt_poly1DP sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + y.2 ^ 2)) ht_d
      have hA_d : HasDerivAt (fun s : ℝ => regime1A sl (s ^ 2 + y.2 ^ 2))
          (regime1AD1 sl (y.1 ^ 2 + y.2 ^ 2) * (2 * y.1)) y.1 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.1
          (hasDerivAt_regime1A sl (y.1 ^ 2 + y.2 ^ 2)) ht_d
      have hB_d : HasDerivAt (fun s : ℝ => regime1B sl (s ^ 2 + y.2 ^ 2))
          (deriv (regime1B sl) (y.1 ^ 2 + y.2 ^ 2) * (2 * y.1)) y.1 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.1 (P.hasDerivAt_B _ hlt) ht_d
      have hlin_d : HasDerivAt (fun s : ℝ => 2 * y.2 ^ 2 * s) (2 * y.2 ^ 2) y.1 := by
        simpa using (hasDerivAt_id' y.1).const_mul (2 * y.2 ^ 2)
      have htot := (((h2sq_d.mul huF_d).mul hP1_d).add (hsq_d.mul hA_d)).sub (hlin_d.mul hB_d)
      change HasDerivAt (fun s : ℝ =>
        (2 * s * (s ^ 2 - y.2 ^ 2)) *
          ((1 - (s ^ 2 + y.2 ^ 2)) * besselF (s ^ 2 + y.2 ^ 2)) *
          poly1DP sl.cP1Num (sl.cP1Den : ℝ) (s ^ 2 + y.2 ^ 2) +
        (s * (s ^ 2 - y.2 ^ 2)) * regime1A sl (s ^ 2 + y.2 ^ 2) -
        (2 * y.2 ^ 2 * s) * regime1B sl (s ^ 2 + y.2 ^ 2)) _ y.1 at htot
      refine (htot.congr_deriv ?_).congr_of_eventuallyEq hev
      dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
      unfold regime1D11; dsimp only; ring)

private def regime1Oh1DP2 (sl : Regime1SlabData) (P : ClampedBesselPack sl) : DriftPiece2 1 1 :=
  let ht : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  let hq : Continuous (fun y : Plane => y.1 ^ 2 - y.2 ^ 2) :=
    (continuous_fst.pow 2).sub (continuous_snd.pow 2)
  let hu : Continuous (fun y : Plane => 1 - (y.1 ^ 2 + y.2 ^ 2)) := continuous_const.sub ht
  let hP1 : Continuous (fun y : Plane => poly1DP sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + y.2 ^ 2)) :=
    (contDiff_poly1DP sl.cP1Num (sl.cP1Den : ℝ)).continuous.comp ht
  let hP1d : Continuous (fun y : Plane => poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + y.2 ^ 2)) :=
    (contDiff_poly1DD1 sl.cP1Num (sl.cP1Den : ℝ)).continuous.comp ht
  let hPA : Continuous (fun y : Plane => regime1PA sl (y.1 ^ 2 + y.2 ^ 2)) :=
    (continuous_const.add (hu.mul ((contDiff_poly1DP sl.cPA certDenom).continuous.comp ht)))
  let hA : Continuous (fun y : Plane => regime1A sl (y.1 ^ 2 + y.2 ^ 2)) := hu.mul hPA
  let hAd : Continuous (fun y : Plane => regime1AD1 sl (y.1 ^ 2 + y.2 ^ 2)) :=
    hPA.neg.add (hu.mul (((contDiff_poly1DP sl.cPA certDenom).continuous.comp ht).neg.add
      (hu.mul ((contDiff_poly1DD1 sl.cPA certDenom).continuous.comp ht))))
  let hF : Continuous (fun y : Plane => P.F_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_F.comp ht
  let hV0 : Continuous (fun y : Plane => P.V0_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_V0.comp ht
  let hKB : Continuous (fun y : Plane => P.KB_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_KB.comp ht
  let hB_c : Continuous (fun y : Plane => (1 - (y.1 ^ 2 + y.2 ^ 2)) * P.KB_c (y.1 ^ 2 + y.2 ^ 2)) :=
    hu.mul hKB
  let hBd : Continuous (fun y : Plane => P.Bd_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_Bd.comp ht
  mkDiskDriftPiece2 (K := regime1K12 sl) (dG := regime1D12 sl)
    (K_c := fun y =>
      2 * P.F_c (y.1 ^ 2 + y.2 ^ 2) * (y.1 ^ 2 - y.2 ^ 2) *
          poly1DP sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + y.2 ^ 2) +
        (y.1 ^ 2 - y.2 ^ 2) * regime1PA sl (y.1 ^ 2 + y.2 ^ 2) +
        2 * y.1 ^ 2 * P.KB_c (y.1 ^ 2 + y.2 ^ 2))
    (dG_c := fun y =>
      let t := y.1 ^ 2 + y.2 ^ 2
      let u := 1 - t
      let q := y.1 ^ 2 - y.2 ^ 2
      let F := P.F_c t
      let P1 := poly1DP sl.cP1Num (sl.cP1Den : ℝ) t
      let P1d := poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t
      2 * (y.1 ^ 2 - 3 * y.2 ^ 2) * u * F * P1 +
        4 * y.2 ^ 2 * q * (-2 * F + u * P.V0_c t - F ^ 2) * P1 +
        4 * y.2 ^ 2 * q * u * F * P1d +
        ((y.1 ^ 2 - 3 * y.2 ^ 2) * regime1A sl t + 2 * y.2 ^ 2 * q * regime1AD1 sl t +
          2 * y.1 ^ 2 * (u * P.KB_c t) + 4 * y.1 ^ 2 * y.2 ^ 2 * P.Bd_c t))
    (((((continuous_const.mul hF).mul hq).mul hP1).add (hq.mul hPA)).add
      ((continuous_const.mul (continuous_fst.pow 2)).mul hKB))
    (((((((continuous_const.mul ((continuous_fst.pow 2).sub (continuous_const.mul (continuous_snd.pow 2)))).mul hu).mul hF).mul hP1).add
      ((((continuous_const.mul (continuous_snd.pow 2)).mul hq).mul
        (((continuous_const.mul hF).add (hu.mul hV0)).sub (hF.pow 2))).mul hP1)).add
      (((((continuous_const.mul (continuous_snd.pow 2)).mul hq).mul hu).mul hF).mul hP1d)).add
      (((((((continuous_fst.pow 2).sub (continuous_const.mul (continuous_snd.pow 2))).mul hA).add
        (((continuous_const.mul (continuous_snd.pow 2)).mul hq).mul hAd)).add
        ((continuous_const.mul (continuous_fst.pow 2)).mul hB_c)).add
        (((continuous_const.mul (continuous_fst.pow 2)).mul (continuous_snd.pow 2)).mul hBd))))
    (fun y hlt => by
      have hm : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
      have he := P.eq_on _ hm
      unfold regime1K12; dsimp only
      rw [he.2.2.2.1, he.2.2.2.2.2.2.2.1])
    (fun y hlt => by
      have hm : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
      have he := P.eq_on _ hm
      have hu_ne : 1 - (y.1 ^ 2 + y.2 ^ 2) ≠ 0 := ne_of_gt (by linarith)
      have hB_u : (1 - (y.1 ^ 2 + y.2 ^ 2)) * regime1KB sl (y.1 ^ 2 + y.2 ^ 2) =
          regime1B sl (y.1 ^ 2 + y.2 ^ 2) := by
        unfold regime1KB; exact mul_div_cancel₀ _ hu_ne
      unfold regime1D12; dsimp only
      rw [he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2, hB_u])
    (fun y hlt => by
      have hct : Continuous (fun s : ℝ => y.1 ^ 2 + s ^ 2) :=
        continuous_const.add (continuous_id.pow 2)
      have hev : (fun s : ℝ => s * (1 - (y.1 ^ 2 + s ^ 2)) * regime1K12 sl (y.1, s)) =ᶠ[𝓝 y.2]
          fun s =>
            (2 * s * (y.1 ^ 2 - s ^ 2)) *
              ((1 - (y.1 ^ 2 + s ^ 2)) * besselF (y.1 ^ 2 + s ^ 2)) *
              poly1DP sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + s ^ 2) +
            (s * (y.1 ^ 2 - s ^ 2)) * regime1A sl (y.1 ^ 2 + s ^ 2) +
            (2 * y.1 ^ 2 * s) * regime1B sl (y.1 ^ 2 + s ^ 2) := by
        filter_upwards [hct.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
        have hs' : y.1 ^ 2 + s ^ 2 < 1 := hs
        have hu_ne : 1 - (y.1 ^ 2 + s ^ 2) ≠ 0 := ne_of_gt (by linarith)
        unfold regime1K12 regime1A regime1KB; dsimp only
        field_simp [hu_ne]
      have ht_d : HasDerivAt (fun s : ℝ => y.1 ^ 2 + s ^ 2) (2 * y.2) y.2 := by
        simpa using (hasDerivAt_pow 2 y.2).const_add (y.1 ^ 2)
      have hsq_d : HasDerivAt (fun s : ℝ => s * (y.1 ^ 2 - s ^ 2)) (y.1 ^ 2 - 3 * y.2 ^ 2) y.2 := by
        have h1 := (hasDerivAt_id' y.2).mul ((hasDerivAt_pow 2 y.2).const_sub (y.1 ^ 2))
        exact h1.congr_deriv (by ring)
      have h2sq_d : HasDerivAt (fun s : ℝ => 2 * s * (y.1 ^ 2 - s ^ 2))
          (2 * (y.1 ^ 2 - 3 * y.2 ^ 2)) y.2 := by
        have h1 := (hsq_d.const_mul 2)
        change HasDerivAt (fun s : ℝ => 2 * (s * (y.1 ^ 2 - s ^ 2))) _ y.2 at h1
        exact (h1.congr_of_eventuallyEq (Eventually.of_forall (fun s => by ring))).congr_deriv (by ring)
      have huF_d : HasDerivAt (fun s : ℝ => (1 - (y.1 ^ 2 + s ^ 2)) * besselF (y.1 ^ 2 + s ^ 2))
          ((-2 * besselF (y.1 ^ 2 + y.2 ^ 2) +
            (1 - (y.1 ^ 2 + y.2 ^ 2)) * besselV0AnisoU (y.1 ^ 2 + y.2 ^ 2) -
            (besselF (y.1 ^ 2 + y.2 ^ 2)) ^ 2) * (2 * y.2)) y.2 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.2 (hasDerivAt_mul_besselF hlt) ht_d
      have hP1_d : HasDerivAt (fun s : ℝ => poly1DP sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + s ^ 2))
          (poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + y.2 ^ 2) * (2 * y.2)) y.2 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.2
          (hasDerivAt_poly1DP sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + y.2 ^ 2)) ht_d
      have hA_d : HasDerivAt (fun s : ℝ => regime1A sl (y.1 ^ 2 + s ^ 2))
          (regime1AD1 sl (y.1 ^ 2 + y.2 ^ 2) * (2 * y.2)) y.2 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.2
          (hasDerivAt_regime1A sl (y.1 ^ 2 + y.2 ^ 2)) ht_d
      have hB_d : HasDerivAt (fun s : ℝ => regime1B sl (y.1 ^ 2 + s ^ 2))
          (deriv (regime1B sl) (y.1 ^ 2 + y.2 ^ 2) * (2 * y.2)) y.2 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.2 (P.hasDerivAt_B _ hlt) ht_d
      have hlin_d : HasDerivAt (fun s : ℝ => 2 * y.1 ^ 2 * s) (2 * y.1 ^ 2) y.2 := by
        simpa using (hasDerivAt_id' y.2).const_mul (2 * y.1 ^ 2)
      have htot := (((h2sq_d.mul huF_d).mul hP1_d).add (hsq_d.mul hA_d)).add (hlin_d.mul hB_d)
      change HasDerivAt (fun s : ℝ =>
        (2 * s * (y.1 ^ 2 - s ^ 2)) *
          ((1 - (y.1 ^ 2 + s ^ 2)) * besselF (y.1 ^ 2 + s ^ 2)) *
          poly1DP sl.cP1Num (sl.cP1Den : ℝ) (y.1 ^ 2 + s ^ 2) +
        (s * (y.1 ^ 2 - s ^ 2)) * regime1A sl (y.1 ^ 2 + s ^ 2) +
        (2 * y.1 ^ 2 * s) * regime1B sl (y.1 ^ 2 + s ^ 2)) _ y.2 at htot
      refine (htot.congr_deriv ?_).congr_of_eventuallyEq hev
      dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
      unfold regime1D12; dsimp only; ring)

private def regime1Oh2FDP1 (sl : Regime1SlabData) (P : ClampedBesselPack sl) : DriftPiece1 1 1 :=
  let ht : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  let hu : Continuous (fun y : Plane => 1 - (y.1 ^ 2 + y.2 ^ 2)) := continuous_const.sub ht
  let hsq : Continuous (fun y : Plane => (y.1 ^ 2, y.2 ^ 2)) :=
    (continuous_fst.pow 2).prodMk (continuous_snd.pow 2)
  let hF : Continuous (fun y : Plane => P.F_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_F.comp ht
  let hV0 : Continuous (fun y : Plane => P.V0_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_V0.comp ht
  let hP2 : Continuous (fun y : Plane => bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)) :=
    (contDiff_bivarChebP sl.degP2 0 sl.cP2 certDenom).continuous.comp hsq
  let hP2x : Continuous (fun y : Plane => bivarChebPx sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)) :=
    (by
      unfold bivarChebPx
      refine continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun a _ => ?_))
      exact (continuous_const.mul ((contDiff_chebTD1 a).continuous.comp (continuous_fst.pow 2))).mul
        ((contDiff_chebT (d - a)).continuous.comp (continuous_snd.pow 2)))
  mkDiskDriftPiece1 (K := regime1K2F sl) (dG := regime1D2F1 sl)
    (K_c := fun y => 2 * P.F_c (y.1 ^ 2 + y.2 ^ 2) *
      bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2))
    (dG_c := fun y =>
      let t := y.1 ^ 2 + y.2 ^ 2
      let u := 1 - t
      let F := P.F_c t
      let P2v := bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)
      let P2x := bivarChebPx sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)
      2 * u * F * P2v + 4 * y.1 ^ 2 * (-2 * F + u * P.V0_c t - F ^ 2) * P2v +
        4 * y.1 ^ 2 * u * F * P2x)
    (((continuous_const.mul hF).mul hP2))
    ((((((continuous_const.mul hu).mul hF).mul hP2).add
      (((continuous_const.mul (continuous_fst.pow 2)).mul
        (((continuous_const.mul hF).add (hu.mul hV0)).sub (hF.pow 2))).mul hP2)).add
      ((((continuous_const.mul (continuous_fst.pow 2)).mul hu).mul hF).mul hP2x)))
    (fun y hlt => by
      have hm : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
      unfold regime1K2F; rw [(P.eq_on _ hm).2.2.2.1])
    (fun y hlt => by
      have hm : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
      have he := P.eq_on _ hm
      unfold regime1D2F1; dsimp only; rw [he.2.2.2.1, he.2.2.2.2.1])
    (fun y hlt => by
      have heq : (fun s : ℝ => s * (1 - (s ^ 2 + y.2 ^ 2)) * regime1K2F sl (s, y.2)) =
          fun s => (2 * s) * ((1 - (s ^ 2 + y.2 ^ 2)) * besselF (s ^ 2 + y.2 ^ 2)) *
            bivarChebP sl.degP2 0 sl.cP2 certDenom (s ^ 2) (y.2 ^ 2) := by
        ext s; unfold regime1K2F; ring
      rw [heq]
      have ht_d : HasDerivAt (fun s : ℝ => s ^ 2 + y.2 ^ 2) (2 * y.1) y.1 := by
        simpa using (hasDerivAt_pow 2 y.1).add_const (y.2 ^ 2)
      have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 y.1 := by
        simpa using (hasDerivAt_id' y.1).const_mul 2
      have huF : HasDerivAt (fun s : ℝ => (1 - (s ^ 2 + y.2 ^ 2)) * besselF (s ^ 2 + y.2 ^ 2))
          ((-2 * besselF (y.1 ^ 2 + y.2 ^ 2) +
            (1 - (y.1 ^ 2 + y.2 ^ 2)) * besselV0AnisoU (y.1 ^ 2 + y.2 ^ 2) -
            (besselF (y.1 ^ 2 + y.2 ^ 2)) ^ 2) * (2 * y.1)) y.1 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.1 (hasDerivAt_mul_besselF hlt) ht_d
      have hP2_d : HasDerivAt (fun s : ℝ => bivarChebP sl.degP2 0 sl.cP2 certDenom (s ^ 2) (y.2 ^ 2))
          (bivarChebPx sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2) * (2 * y.1)) y.1 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.1
          (hasDerivAt_bivarChebP_x sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2))
          (hasDerivAt_pow 2 y.1)
      have htot := (hlin.mul huF).mul hP2_d
      change HasDerivAt (fun s : ℝ =>
        (2 * s) * ((1 - (s ^ 2 + y.2 ^ 2)) * besselF (s ^ 2 + y.2 ^ 2)) *
          bivarChebP sl.degP2 0 sl.cP2 certDenom (s ^ 2) (y.2 ^ 2)) _ y.1 at htot
      exact htot.congr_deriv (by dsimp only [Pi.mul_apply]; unfold regime1D2F1; dsimp only; ring))

private def regime1Oh2FDP2 (sl : Regime1SlabData) (P : ClampedBesselPack sl) : DriftPiece2 1 1 :=
  let ht : Continuous (fun y : Plane => y.1 ^ 2 + y.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  let hu : Continuous (fun y : Plane => 1 - (y.1 ^ 2 + y.2 ^ 2)) := continuous_const.sub ht
  let hsq : Continuous (fun y : Plane => (y.1 ^ 2, y.2 ^ 2)) :=
    (continuous_fst.pow 2).prodMk (continuous_snd.pow 2)
  let hF : Continuous (fun y : Plane => P.F_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_F.comp ht
  let hV0 : Continuous (fun y : Plane => P.V0_c (y.1 ^ 2 + y.2 ^ 2)) := P.cont_V0.comp ht
  let hP2 : Continuous (fun y : Plane => bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)) :=
    (contDiff_bivarChebP sl.degP2 0 sl.cP2 certDenom).continuous.comp hsq
  let hP2z : Continuous (fun y : Plane => bivarChebPz sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)) :=
    (by
      unfold bivarChebPz
      refine continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun a _ => ?_))
      exact (continuous_const.mul ((contDiff_chebT a).continuous.comp (continuous_fst.pow 2))).mul
        ((contDiff_chebTD1 (d - a)).continuous.comp (continuous_snd.pow 2)))
  mkDiskDriftPiece2 (K := regime1K2F sl) (dG := regime1D2F2 sl)
    (K_c := fun y => 2 * P.F_c (y.1 ^ 2 + y.2 ^ 2) *
      bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2))
    (dG_c := fun y =>
      let t := y.1 ^ 2 + y.2 ^ 2
      let u := 1 - t
      let F := P.F_c t
      let P2v := bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)
      let P2z := bivarChebPz sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2)
      2 * u * F * P2v + 4 * y.2 ^ 2 * (-2 * F + u * P.V0_c t - F ^ 2) * P2v +
        4 * y.2 ^ 2 * u * F * P2z)
    (((continuous_const.mul hF).mul hP2))
    ((((((continuous_const.mul hu).mul hF).mul hP2).add
      (((continuous_const.mul (continuous_snd.pow 2)).mul
        (((continuous_const.mul hF).add (hu.mul hV0)).sub (hF.pow 2))).mul hP2)).add
      ((((continuous_const.mul (continuous_snd.pow 2)).mul hu).mul hF).mul hP2z)))
    (fun y hlt => by
      have hm : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
      unfold regime1K2F; rw [(P.eq_on _ hm).2.2.2.1])
    (fun y hlt => by
      have hm : y.1 ^ 2 + y.2 ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, hlt⟩
      have he := P.eq_on _ hm
      unfold regime1D2F2; dsimp only; rw [he.2.2.2.1, he.2.2.2.2.1])
    (fun y hlt => by
      have heq : (fun s : ℝ => s * (1 - (y.1 ^ 2 + s ^ 2)) * regime1K2F sl (y.1, s)) =
          fun s => (2 * s) * ((1 - (y.1 ^ 2 + s ^ 2)) * besselF (y.1 ^ 2 + s ^ 2)) *
            bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (s ^ 2) := by
        ext s; unfold regime1K2F; ring
      rw [heq]
      have ht_d : HasDerivAt (fun s : ℝ => y.1 ^ 2 + s ^ 2) (2 * y.2) y.2 := by
        simpa using (hasDerivAt_pow 2 y.2).const_add (y.1 ^ 2)
      have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 y.2 := by
        simpa using (hasDerivAt_id' y.2).const_mul 2
      have huF : HasDerivAt (fun s : ℝ => (1 - (y.1 ^ 2 + s ^ 2)) * besselF (y.1 ^ 2 + s ^ 2))
          ((-2 * besselF (y.1 ^ 2 + y.2 ^ 2) +
            (1 - (y.1 ^ 2 + y.2 ^ 2)) * besselV0AnisoU (y.1 ^ 2 + y.2 ^ 2) -
            (besselF (y.1 ^ 2 + y.2 ^ 2)) ^ 2) * (2 * y.2)) y.2 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.2 (hasDerivAt_mul_besselF hlt) ht_d
      have hP2_d : HasDerivAt (fun s : ℝ => bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (s ^ 2))
          (bivarChebPz sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2) * (2 * y.2)) y.2 := by
        simpa [Function.comp_def] using HasDerivAt.comp y.2
          (hasDerivAt_bivarChebP_z sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (y.2 ^ 2))
          (hasDerivAt_pow 2 y.2)
      have htot := (hlin.mul huF).mul hP2_d
      change HasDerivAt (fun s : ℝ =>
        (2 * s) * ((1 - (y.1 ^ 2 + s ^ 2)) * besselF (y.1 ^ 2 + s ^ 2)) *
          bivarChebP sl.degP2 0 sl.cP2 certDenom (y.1 ^ 2) (s ^ 2)) _ y.2 at htot
      exact htot.congr_deriv (by dsimp only [Pi.mul_apply]; unfold regime1D2F2; dsimp only; ring))

private def regime1DP1 (sl : Regime1SlabData) (P : ClampedBesselPack sl) (h : ℝ) :
    DriftPiece1 1 1 :=
  (((besselDriftPiece1 1 1).add (DriftPiece1.smul h (regime1Oh1DP1 sl P))).add
    (DriftPiece1.smul (h ^ 2) (regime1Oh2FDP1 sl P))).add
    (DriftPiece1.smul (h ^ 2)
      (truncChebDriftPiece1 1 1 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩) sl.degK2 0 sl.cK21))

private def regime1DP2 (sl : Regime1SlabData) (P : ClampedBesselPack sl) (h : ℝ) :
    DriftPiece2 1 1 :=
  (((besselDriftPiece2 1 1).add (DriftPiece2.smul h (regime1Oh1DP2 sl P))).add
    (DriftPiece2.smul (h ^ 2) (regime1Oh2FDP2 sl P))).add
    (DriftPiece2.smul (h ^ 2)
      (truncChebDriftPiece2 1 1 1 1 zero_lt_one zero_lt_one (Or.inl ⟨rfl, rfl⟩) sl.degK2 0 sl.cK22))

private lemma regime1WP_w (sl : Regime1SlabData) (h : ℝ) (y : Plane) :
    (regime1WP sl h).w y =
      besselBaseW y + h * truncEllWeight 1 1 (regime1Phi1 sl) y +
        h ^ 2 * truncEllWeight 1 1 (fun p => bivarChebP sl.degP2 0 sl.cP2 certDenom p.1 p.2) y := rfl

private lemma regime1WP_w11 (sl : Regime1SlabData) (h : ℝ) (y : Plane) :
    (regime1WP sl h).w11 y =
      besselBaseWD11 y +
        h * truncEllWeightD11 1 1 (regime1Phi1 sl) (regime1Phi1x sl) (regime1Phi1xx sl) y +
        h ^ 2 * truncEllWeightD11 1 1
          (fun p => bivarChebP sl.degP2 0 sl.cP2 certDenom p.1 p.2)
          (fun p => bivarChebPx sl.degP2 0 sl.cP2 certDenom p.1 p.2)
          (fun p => bivarChebPxx sl.degP2 0 sl.cP2 certDenom p.1 p.2) y := rfl

private lemma regime1WP_w22 (sl : Regime1SlabData) (h : ℝ) (y : Plane) :
    (regime1WP sl h).w22 y =
      besselBaseWD22 y +
        h * truncEllWeightD22 1 1 (regime1Phi1 sl) (regime1Phi1z sl) (regime1Phi1zz sl) y +
        h ^ 2 * truncEllWeightD22 1 1
          (fun p => bivarChebP sl.degP2 0 sl.cP2 certDenom p.1 p.2)
          (fun p => bivarChebPz sl.degP2 0 sl.cP2 certDenom p.1 p.2)
          (fun p => bivarChebPzz sl.degP2 0 sl.cP2 certDenom p.1 p.2) y := rfl

private lemma regime1DP1_U (sl : Regime1SlabData) (P : ClampedBesselPack sl) (h : ℝ) (y : Plane) :
    (regime1DP1 sl P h).U y =
      besselBaseU1 y +
        h * (if y.1 ^ 2 + y.2 ^ 2 < 1 then y.1 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * regime1K11 sl y else 0) +
        h ^ 2 * (if y.1 ^ 2 + y.2 ^ 2 < 1 then y.1 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * regime1K2F sl y else 0) +
        h ^ 2 * truncEllDrift1 1 1 (fun p => bivarChebP sl.degK2 0 sl.cK21 certDenom p.1 p.2) y := rfl

private lemma regime1DP1_dU (sl : Regime1SlabData) (P : ClampedBesselPack sl) (h : ℝ) (y : Plane) :
    (regime1DP1 sl P h).dU y =
      besselBaseDU1 y +
        h * (if y.1 ^ 2 + y.2 ^ 2 < 1 then regime1D11 sl y else 0) +
        h ^ 2 * (if y.1 ^ 2 + y.2 ^ 2 < 1 then regime1D2F1 sl y else 0) +
        h ^ 2 * truncEllDriftD1 1 1
          (fun p => bivarChebP sl.degK2 0 sl.cK21 certDenom p.1 p.2)
          (fun p => bivarChebPx sl.degK2 0 sl.cK21 certDenom p.1 p.2) y := rfl

private lemma regime1DP2_U (sl : Regime1SlabData) (P : ClampedBesselPack sl) (h : ℝ) (y : Plane) :
    (regime1DP2 sl P h).U y =
      besselBaseU2 y +
        h * (if y.1 ^ 2 + y.2 ^ 2 < 1 then y.2 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * regime1K12 sl y else 0) +
        h ^ 2 * (if y.1 ^ 2 + y.2 ^ 2 < 1 then y.2 * (1 - (y.1 ^ 2 + y.2 ^ 2)) * regime1K2F sl y else 0) +
        h ^ 2 * truncEllDrift2 1 1 (fun p => bivarChebP sl.degK2 0 sl.cK22 certDenom p.1 p.2) y := rfl

private lemma regime1DP2_dU (sl : Regime1SlabData) (P : ClampedBesselPack sl) (h : ℝ) (y : Plane) :
    (regime1DP2 sl P h).dU y =
      besselBaseDU2 y +
        h * (if y.1 ^ 2 + y.2 ^ 2 < 1 then regime1D12 sl y else 0) +
        h ^ 2 * (if y.1 ^ 2 + y.2 ^ 2 < 1 then regime1D2F2 sl y else 0) +
        h ^ 2 * truncEllDriftD2 1 1
          (fun p => bivarChebP sl.degK2 0 sl.cK22 certDenom p.1 p.2)
          (fun p => bivarChebPz sl.degK2 0 sl.cK22 certDenom p.1 p.2) y := rfl

/-! ## 2. Slab-0 Exterior & Interior Positivity and Witness Assembly -/

private lemma ppwBartaPotential_pos_of_regime1_ext {h h1 alp2 : ℝ}
    (hh0 : 0 ≤ h) (hh_le : h ≤ h1)
    (hext1 : 0 < ppwDelta - 1 - h1 * (ppwDelta + 1) - h1 ^ 2 * |alp2|)
    (_hext0 : 0 < ppwDelta - h1 * ppwDelta - h1 ^ 2 * |alp2|)
    {y : Plane} (hgt : 1 < y.1 ^ 2 + y.2 ^ 2) :
    0 < ppwBartaPotential h (-h * ppwDelta + h ^ 2 * alp2) y := by
  set t := y.1 ^ 2 + y.2 ^ 2
  have ht_pos : 0 < t := lt_trans zero_lt_one hgt
  have hnot : ¬ (t < 1) := not_lt.mpr (le_of_lt hgt)
  set ur : ℝ := 1 / t
  have hur0 : 0 < ur := one_div_pos.mpr ht_pos
  have hur1 : ur < 1 := (div_lt_one ht_pos).mpr hgt
  set σ : ℝ := (y.1 ^ 2 - y.2 ^ 2) * ur
  have hσ_abs : |σ| ≤ 1 := by
    dsimp [σ, ur]
    rw [abs_mul, abs_of_pos hur0]
    have hab : |y.1 ^ 2 - y.2 ^ 2| ≤ t :=
      abs_le.mpr ⟨by dsimp [t]; linarith [sq_nonneg y.1, sq_nonneg y.2],
                  by dsimp [t]; linarith [sq_nonneg y.1, sq_nonneg y.2]⟩
    exact (mul_le_mul_of_nonneg_right hab (le_of_lt hur0)).trans
      (by dsimp [ur]; rw [mul_one_div_cancel (ne_of_gt ht_pos)])
  have hσ_le1 : σ ≤ 1 := (abs_le.mp hσ_abs).2
  have hΔ_pos : 0 < ppwDelta := lt_trans zero_lt_one ppwDelta_gt_one
  have hh2_le : h ^ 2 ≤ h1 ^ 2 := sq_le_sq' (by linarith) hh_le
  have halp_term : -(h1 ^ 2 * |alp2|) ≤ h ^ 2 * alp2 * σ := by
    have h1 : |h ^ 2 * alp2 * σ| ≤ h1 ^ 2 * |alp2| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h)]
      calc
        h ^ 2 * |alp2| * |σ| ≤ h ^ 2 * |alp2| * 1 :=
          mul_le_mul_of_nonneg_left hσ_abs (mul_nonneg (sq_nonneg h) (abs_nonneg alp2))
        _ = h ^ 2 * |alp2| := mul_one _
        _ ≤ h1 ^ 2 * |alp2| := mul_le_mul_of_nonneg_right hh2_le (abs_nonneg alp2)
    exact (abs_le.mp h1).1
  have hE0_pos : 0 < ppwDelta - h * ppwDelta * σ + h ^ 2 * alp2 * σ := by
    have h1 : h * ppwDelta * σ ≤ h1 * ppwDelta := by
      calc
        h * ppwDelta * σ ≤ h * ppwDelta * 1 :=
          mul_le_mul_of_nonneg_left hσ_le1 (mul_nonneg hh0 (le_of_lt hΔ_pos))
        _ = h * ppwDelta := mul_one _
        _ ≤ h1 * ppwDelta := mul_le_mul_of_nonneg_right hh_le (le_of_lt hΔ_pos)
    linarith [_hext0]
  have hE1_pos : 0 < (ppwDelta - 1) - h * (ppwDelta + 1) * σ + h ^ 2 * alp2 * σ := by
    have h1 : h * (ppwDelta + 1) * σ ≤ h1 * (ppwDelta + 1) := by
      calc
        h * (ppwDelta + 1) * σ ≤ h * (ppwDelta + 1) * 1 :=
          mul_le_mul_of_nonneg_left hσ_le1 (mul_nonneg hh0 (by linarith))
        _ = h * (ppwDelta + 1) := mul_one _
        _ ≤ h1 * (ppwDelta + 1) := mul_le_mul_of_nonneg_right hh_le (by linarith)
    linarith [hext1]
  unfold ppwBartaPotential
  change 0 < if t < 1 then _ else _
  simp only [hnot, ↓reduceIte]
  have hid :
      (ppwDelta - 1 / t) + h * (-((y.1 ^ 2 - y.2 ^ 2) * (1 / t)) * (1 / t)) +
        (-h * ppwDelta + h ^ 2 * alp2) * ((y.1 ^ 2 - y.2 ^ 2) * (1 / t)) =
      (1 - ur) * (ppwDelta - h * ppwDelta * σ + h ^ 2 * alp2 * σ) +
      ur * ((ppwDelta - 1) - h * (ppwDelta + 1) * σ + h ^ 2 * alp2 * σ) := by
    dsimp [ur, σ]; ring
  change 0 < (ppwDelta - 1 / t) + h * (-((y.1 ^ 2 - y.2 ^ 2) * (1 / t)) * (1 / t)) +
    (-h * ppwDelta + h ^ 2 * alp2) * ((y.1 ^ 2 - y.2 ^ 2) * (1 / t))
  rw [hid]
  exact add_pos (mul_pos (sub_pos.mpr hur1) hE0_pos) (mul_pos hur0 hE1_pos)

private noncomputable def regime1L0 (sl : Regime1SlabData) (t c : ℝ) : ℝ :=
  let alp2 : ℝ := (sl.alpha2 : ℝ) / certDenom
  let u := 1 - t
  let x2 := t * c
  let z2 := t * (1 - c)
  let q := x2 - z2
  let P1 := poly1DP sl.cP1Num (sl.cP1Den : ℝ) t
  let P1d := poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t
  let P1dd := poly1DD2 sl.cP1Num (sl.cP1Den : ℝ) t
  let g1 := u ^ 2 * P1
  let g1d := -2 * u * P1 + u ^ 2 * P1d
  let g1dd := 2 * P1 - 4 * u * P1d + u ^ 2 * P1dd
  let F := besselF t
  let K11r := q * regime1PA sl t - 2 * z2 * regime1KB sl t
  let K12r := q * regime1PA sl t + 2 * x2 * regime1KB sl t
  let d1G1 := (3 * x2 - z2) * regime1A sl t + 2 * x2 * q * regime1AD1 sl t -
    2 * z2 * regime1B sl t - 4 * x2 * z2 * deriv (regime1B sl) t
  let d2G2 := (x2 - 3 * z2) * regime1A sl t + 2 * z2 * q * regime1AD1 sl t +
    2 * x2 * regime1B sl t + 4 * x2 * z2 * deriv (regime1B sl) t
  let Lbase :=
    (2 * g1 + 4 * t * g1d + 2 * q ^ 2 * g1dd) +
      4 * F * (t * u * P1 + q ^ 2 * (-2 * P1 + u * P1d)) +
      4 * q ^ 2 * u * P1 * besselV0AnisoU t +
      (d1G1 - d2G2) + 4 * F * (x2 * K11r - z2 * K12r) + alp2 * (q * (besselP t) ^ 2)
  let P2v := bivarChebP sl.degP2 0 sl.cP2 certDenom x2 z2
  let P2x := bivarChebPx sl.degP2 0 sl.cP2 certDenom x2 z2
  let P2z := bivarChebPz sl.degP2 0 sl.cP2 certDenom x2 z2
  let P2xx := bivarChebPxx sl.degP2 0 sl.cP2 certDenom x2 z2
  let P2zz := bivarChebPzz sl.degP2 0 sl.cP2 certDenom x2 z2
  let dw1 := -2 * P2v + u * P2x
  let dw2 := -2 * P2v + u * P2z
  let d11p2 := (8 * x2 - 4 * u) * P2v - 16 * x2 * u * P2x + 2 * u ^ 2 * (P2x + 2 * x2 * P2xx)
  let d22p2 := (8 * z2 - 4 * u) * P2v - 16 * z2 * u * P2z + 2 * u ^ 2 * (P2z + 2 * z2 * P2zz)
  let Pk21 := bivarChebP sl.degK2 0 sl.cK21 certDenom x2 z2
  let Pk22 := bivarChebP sl.degK2 0 sl.cK22 certDenom x2 z2
  let Pk21x := bivarChebPx sl.degK2 0 sl.cK21 certDenom x2 z2
  let Pk22z := bivarChebPz sl.degK2 0 sl.cK22 certDenom x2 z2
  let tk21 := (-2 * x2 + u) * Pk21 + 2 * x2 * u * Pk21x + 4 * F * x2 * Pk21
  let tk22 := (-2 * z2 + u) * Pk22 + 2 * z2 * u * Pk22z + 4 * F * z2 * Pk22
  Lbase - (1 / 2 : ℝ) * (d11p2 + d22p2) - 4 * F * (x2 * dw1 + z2 * dw2) - tk21 - tk22

private noncomputable def regime1L1 (sl : Regime1SlabData) (t c : ℝ) : ℝ :=
  let u := 1 - t
  let x2 := t * c
  let z2 := t * (1 - c)
  let q := x2 - z2
  let F := besselF t
  let P2v := bivarChebP sl.degP2 0 sl.cP2 certDenom x2 z2
  let P2x := bivarChebPx sl.degP2 0 sl.cP2 certDenom x2 z2
  let P2z := bivarChebPz sl.degP2 0 sl.cP2 certDenom x2 z2
  let P2xx := bivarChebPxx sl.degP2 0 sl.cP2 certDenom x2 z2
  let P2zz := bivarChebPzz sl.degP2 0 sl.cP2 certDenom x2 z2
  let dw1 := -2 * P2v + u * P2x
  let dw2 := -2 * P2v + u * P2z
  let d11p2 := (8 * x2 - 4 * u) * P2v - 16 * x2 * u * P2x + 2 * u ^ 2 * (P2x + 2 * x2 * P2xx)
  let d22p2 := (8 * z2 - 4 * u) * P2v - 16 * z2 * u * P2z + 2 * u ^ 2 * (P2z + 2 * z2 * P2zz)
  let Pk21 := bivarChebP sl.degK2 0 sl.cK21 certDenom x2 z2
  let Pk22 := bivarChebP sl.degK2 0 sl.cK22 certDenom x2 z2
  let Pk21x := bivarChebPx sl.degK2 0 sl.cK21 certDenom x2 z2
  let Pk22z := bivarChebPz sl.degK2 0 sl.cK22 certDenom x2 z2
  let tk21 := (-2 * x2 + u) * Pk21 + 2 * x2 * u * Pk21x + 4 * F * x2 * Pk21
  let tk22 := (-2 * z2 + u) * Pk22 + 2 * z2 * u * Pk22z + 4 * F * z2 * Pk22
  (1 / 2 : ℝ) * (d11p2 - d22p2) + 4 * F * (x2 * dw1 - z2 * dw2) +
    4 * q * u * P2v * besselV0AnisoU t + tk21 - tk22

private lemma regime1EvalMode_three (sl : Regime1SlabData) (t c : ℝ) :
    let x2 := t * c
    let z2 := t * (1 - c)
    let q := x2 - z2
    let K11r := q * regime1PA sl t - 2 * z2 * regime1KB sl t
    let K12r := q * regime1PA sl t + 2 * x2 * regime1KB sl t
    regime1EvalMode sl 3 t c =
      regime1L0 sl t c - (x2 * K11r ^ 2 + z2 * K12r ^ 2) / besselHw0 t := by
  unfold regime1EvalMode regime1L0
  simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 2 by decide, eq_self, ↓reduceIte]

private lemma regime1EvalMode_four (sl : Regime1SlabData) (t c : ℝ) :
    let h1 : ℝ := (sl.hBNum : ℝ) / (sl.hDen : ℝ)
    let c0 : ℝ := (sl.c0Shift : ℝ)
    let x2 := t * c
    let z2 := t * (1 - c)
    let q := x2 - z2
    let P1 := poly1DP sl.cP1Num (sl.cP1Den : ℝ) t
    let K11r := q * regime1PA sl t - 2 * z2 * regime1KB sl t
    let K12r := q * regime1PA sl t + 2 * x2 * regime1KB sl t
    let Pk21 := bivarChebP sl.degK2 0 sl.cK21 certDenom x2 z2
    let Pk22 := bivarChebP sl.degK2 0 sl.cK22 certDenom x2 z2
    let t1r := (1 - (1 / 2 : ℝ) * h1) * K11r + h1 * Pk21
    let t2r := h1 * Pk21
    let t3r := (1 + (1 / 2 : ℝ) * h1) * K12r + h1 * Pk22
    let t4r := h1 * Pk22
    let Haff1 := besselHw0 t + h1 * (q * P1 - h1 * c0)
    regime1EvalMode sl 4 t c =
      regime1L0 sl t c + h1 * regime1L1 sl t c -
        (x2 * (t1r ^ 2 + t2r ^ 2) + z2 * (t3r ^ 2 + (2 + h1) * t4r ^ 2)) / Haff1 := by
  unfold regime1EvalMode regime1L0 regime1L1
  simp only [show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
    show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]

private lemma regime1_interior_nonneg (sl : Regime1SlabData) (P : ClampedBesselPack sl)
    {h : ℝ} (hh0 : 0 ≤ h) (hh_le : h ≤ (sl.hBNum : ℝ) / (sl.hDen : ℝ))
    (hh1_pos : 0 < (sl.hBNum : ℝ) / (sl.hDen : ℝ))
    (hc0_nn : 0 ≤ (sl.c0Shift : ℝ))
    (hmodes : ∀ mode : ℕ, mode < 5 → ∀ t ∈ Ico (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      0 < regime1EvalMode sl mode t c)
    {y : Plane} (hlt : y.1 ^ 2 + y.2 ^ 2 < 1) :
    0 < (regime1WP sl h).w y ∧
    0 ≤ ppwBartaPotential h (-h * ppwDelta + h ^ 2 * ((sl.alpha2 : ℝ) / certDenom)) y -
      firstZeroBesselJ0 ^ 2 * (regime1WP sl h).w y -
      (1 / 2 : ℝ) * ((1 - h) * (regime1WP sl h).w11 y + (1 + h) * (regime1WP sl h).w22 y) -
      (1 - h) * ((regime1DP1 sl P h).dU y + ((regime1DP1 sl P h).U y) ^ 2 / (regime1WP sl h).w y) -
      (1 + h) * ((regime1DP2 sl P h).dU y + ((regime1DP2 sl P h).U y) ^ 2 / (regime1WP sl h).w y) := by
  set h1 : ℝ := (sl.hBNum : ℝ) / (sl.hDen : ℝ)
  set c0 : ℝ := (sl.c0Shift : ℝ)
  set alp2 : ℝ := (sl.alpha2 : ℝ) / certDenom
  set t := rayT y
  set c := rayC y
  have ht_eq : y.1 ^ 2 + y.2 ^ 2 = t := rfl
  have ht_lt1 : t < 1 := hlt
  have ht_mem : t ∈ Ico (0 : ℝ) 1 := ⟨rayT_nonneg y, hlt⟩
  have hc_mem : c ∈ Icc (0 : ℝ) 1 := rayC_mem_Icc y
  have hx2 : t * c = y.1 ^ 2 := rayT_mul_rayC y
  have hz2 : t * (1 - c) = y.2 ^ 2 := rayT_mul_one_sub_rayC y
  set x2 := t * c
  set z2 := t * (1 - c)
  set u := 1 - t
  set q := x2 - z2
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hx2_nn : 0 ≤ x2 := by rw [hx2]; exact sq_nonneg y.1
  have hz2_nn : 0 ≤ z2 := by rw [hz2]; exact sq_nonneg y.2
  have hslack11 : ellSlack 1 1 y = u := by unfold ellSlack ellCoord; dsimp [u, t, rayT]; ring
  have hcoord11 : ellCoord 1 1 y = (x2, z2) := by unfold ellCoord; rw [hx2, hz2]; norm_num
  have hsl_pos : 0 < ellSlack 1 1 y := by rw [hslack11]; exact hu_pos
  set P1 := poly1DP sl.cP1Num (sl.cP1Den : ℝ) t
  set P2v := bivarChebP sl.degP2 0 sl.cP2 certDenom x2 z2
  set Hh := besselHw0 t + h * (q * P1) + h ^ 2 * P2v
  set Haff := besselHw0 t + h * (q * P1 - h1 * c0)
  set Haff1 := besselHw0 t + h1 * (q * P1 - h1 * c0)
  set θ : ℝ := h / h1
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hh0 (le_of_lt hh1_pos), (div_le_one hh1_pos).mpr hh_le⟩
  have hh_θ : θ * h1 = h := div_mul_cancel₀ h (ne_of_gt hh1_pos)
  have hm0 : 0 < P2v + c0 := by
    have h0 := hmodes 0 (by omega) t ht_mem c hc_mem
    unfold regime1EvalMode at h0; simpa [P2v, x2, z2, c0] using h0
  have hm1 : 0 < besselHw0 t := besselHw0_pos hlt
  have hm2 : 0 < Haff1 := by
    have h2 := hmodes 2 (by omega) t ht_mem c hc_mem
    unfold regime1EvalMode at h2; simpa [Haff1, h1, c0, P1, q, x2, z2] using h2
  have hHaff_comb : (1 - θ) * besselHw0 t + θ * Haff1 = Haff := by
    dsimp [Haff, Haff1]; linear_combination (q * P1 - h1 * c0) * hh_θ
  have hHaff_pos : 0 < Haff := by
    rw [← hHaff_comb]
    rcases eq_or_lt_of_le hθ_mem.1 with h0 | hθ_pos
    · rw [← h0]; simp [hm1]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hθ_mem.2) (le_of_lt hm1))
        (mul_pos hθ_pos hm2)
  have hHaff_le : Haff ≤ Hh := by
    have h1 : -(h * h1 * c0) ≤ h ^ 2 * P2v := by
      have hc_le : h * (h * c0) ≤ h * (h1 * c0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh_le hc0_nn) hh0
      nlinarith [sq_nonneg h, hm0]
    dsimp [Haff, Hh]; linarith
  have hHh_pos : 0 < Hh := lt_of_lt_of_le hHaff_pos hHaff_le
  have hHh_ne : Hh ≠ 0 := ne_of_gt hHh_pos
  have hw_eq : (regime1WP sl h).w y = u ^ 2 * Hh := by
    rw [regime1WP_w, besselBaseW_eq_of_lt_one hlt]
    unfold truncEllWeight regime1Phi1
    rw [hslack11, hcoord11, posPartSq_eq_sq_of_nonneg (le_of_lt hu_pos), ht_eq]
    dsimp [Hh, P1, P2v, q, u]
    have hsum_xz : x2 + z2 = t := by dsimp [x2, z2]; ring
    rw [hsum_xz]; ring
  have hw_pos : 0 < (regime1WP sl h).w y := by
    rw [hw_eq]; exact mul_pos (sq_pos_of_pos hu_pos) hHh_pos
  refine ⟨hw_pos, ?_⟩
  set F := besselF t
  set K11r := q * regime1PA sl t - 2 * z2 * regime1KB sl t
  set K12r := q * regime1PA sl t + 2 * x2 * regime1KB sl t
  set Pk21 := bivarChebP sl.degK2 0 sl.cK21 certDenom x2 z2
  set Pk22 := bivarChebP sl.degK2 0 sl.cK22 certDenom x2 z2
  have hq_y : y.1 ^ 2 - y.2 ^ 2 = q := by dsimp [q]; rw [hx2, hz2]
  have hq1 : ((regime1DP1 sl P h).U y) ^ 2 / (regime1WP sl h).w y =
      4 * x2 * F ^ 2 * Hh + 4 * h * x2 * F * (K11r + h * Pk21) +
        h ^ 2 * (x2 * (K11r + h * Pk21) ^ 2 / Hh) := by
    have hU1 : (regime1DP1 sl P h).U y = y.1 * u * (2 * F * Hh + h * (K11r + h * Pk21)) := by
      rw [regime1DP1_U]
      unfold besselBaseU1 besselU0 besselK0 truncEllDrift1 regime1K11 regime1K2F
      simp only [hlt, ↓reduceIte]
      rw [hslack11, hcoord11, posPart_eq_self_of_nonneg (le_of_lt hu_pos), ht_eq, hq_y, ← hx2, ← hz2]
      dsimp [Hh, F, K11r, Pk21, P1, P2v, u]; ring
    rw [hU1, hw_eq]
    set R1 := K11r + h * Pk21
    have hy1_sq : y.1 ^ 2 = x2 := hx2.symm
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hu_ne) hHh_ne)]
    have hmul : h ^ 2 * (x2 * R1 ^ 2 / Hh) * (u ^ 2 * Hh) = h ^ 2 * u ^ 2 * x2 * R1 ^ 2 := by
      calc
        h ^ 2 * (x2 * R1 ^ 2 / Hh) * (u ^ 2 * Hh) =
            h ^ 2 * u ^ 2 * ((x2 * R1 ^ 2 / Hh) * Hh) := by ring
        _ = h ^ 2 * u ^ 2 * x2 * R1 ^ 2 := by rw [div_mul_cancel₀ _ hHh_ne]; ring
    linear_combination (u ^ 2 * (2 * F * Hh + h * R1) ^ 2) * hy1_sq - hmul
  have hq2 : ((regime1DP2 sl P h).U y) ^ 2 / (regime1WP sl h).w y =
      4 * z2 * F ^ 2 * Hh + 4 * h * z2 * F * (K12r + h * Pk22) +
        h ^ 2 * (z2 * (K12r + h * Pk22) ^ 2 / Hh) := by
    have hU2 : (regime1DP2 sl P h).U y = y.2 * u * (2 * F * Hh + h * (K12r + h * Pk22)) := by
      rw [regime1DP2_U]
      unfold besselBaseU2 besselU0 besselK0 truncEllDrift2 regime1K12 regime1K2F
      simp only [hlt, ↓reduceIte]
      rw [hslack11, hcoord11, posPart_eq_self_of_nonneg (le_of_lt hu_pos), ht_eq, hq_y, ← hx2, ← hz2]
      dsimp [Hh, F, K12r, Pk22, P1, P2v, u]; ring
    rw [hU2, hw_eq]
    set R2 := K12r + h * Pk22
    have hy2_sq : y.2 ^ 2 = z2 := hz2.symm
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hu_ne) hHh_ne)]
    have hmul : h ^ 2 * (z2 * R2 ^ 2 / Hh) * (u ^ 2 * Hh) = h ^ 2 * u ^ 2 * z2 * R2 ^ 2 := by
      calc
        h ^ 2 * (z2 * R2 ^ 2 / Hh) * (u ^ 2 * Hh) =
            h ^ 2 * u ^ 2 * ((z2 * R2 ^ 2 / Hh) * Hh) := by ring
        _ = h ^ 2 * u ^ 2 * z2 * R2 ^ 2 := by rw [div_mul_cancel₀ _ hHh_ne]; ring
    linear_combination (u ^ 2 * (2 * F * Hh + h * R2) ^ 2) * hy2_sq - hmul
  -- Exact O(h^0) + O(h^1) cancellation & O(h^2) + O(h^3) polynomial identity
  have hcollapse :
      ppwBartaPotential h (-h * ppwDelta + h ^ 2 * alp2) y -
        firstZeroBesselJ0 ^ 2 * (regime1WP sl h).w y -
        (1 / 2 : ℝ) * ((1 - h) * (regime1WP sl h).w11 y + (1 + h) * (regime1WP sl h).w22 y) -
        (1 - h) * ((regime1DP1 sl P h).dU y + ((regime1DP1 sl P h).U y) ^ 2 / (regime1WP sl h).w y) -
        (1 + h) * ((regime1DP2 sl P h).dU y + ((regime1DP2 sl P h).U y) ^ 2 / (regime1WP sl h).w y) =
      h ^ 2 * (regime1L0 sl t c + h * regime1L1 sl t c -
        ((1 - h) * x2 * (K11r + h * Pk21) ^ 2 + (1 + h) * z2 * (K12r + h * Pk22) ^ 2) / Hh) := by
    let P1d := poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t
    let P1dd := poly1DD2 sl.cP1Num (sl.cP1Den : ℝ) t
    let g1d := -2 * u * P1 + u ^ 2 * P1d
    let g1dd := 2 * P1 - 4 * u * P1d + u ^ 2 * P1dd
    rw [hq1, hq2, hw_eq, regime1WP_w11, regime1WP_w22, regime1DP1_dU, regime1DP2_dU]
    unfold ppwBartaPotential besselBaseWD11 besselBaseWD22 besselBaseDU1 besselBaseDU2
      truncEllWeightD11 truncEllWeightD22 truncEllDriftD1 truncEllDriftD2
      regime1Phi1 regime1Phi1x regime1Phi1z regime1Phi1xx regime1Phi1zz
      regime1D11 regime1D12 regime1D2F1 regime1D2F2
    dsimp only
    simp only [hlt, hsl_pos, ↓reduceIte]
    rw [hslack11, hcoord11, ht_eq, ← hx2, ← hz2]
    dsimp only
    have hsum_xz : x2 + z2 = t := by dsimp [x2, z2]; ring
    have hj0_w : firstZeroBesselJ0 ^ 2 * (u ^ 2 * Hh) =
        (-4 * u * F - 4 * t * u * besselV0AnisoU t) * Hh := by
      have hj := j0Sq_mul_uSq_eq ht_lt1
      calc
        firstZeroBesselJ0 ^ 2 * (u ^ 2 * Hh) = (firstZeroBesselJ0 ^ 2 * (1 - t) ^ 2) * Hh := by
          dsimp [u]; ring
        _ = (-4 * u * F - 4 * t * u * besselV0AnisoU t) * Hh := by
          rw [hj]
    have hK0_sq : 4 * (besselK0 t) ^ 2 / besselHw0 t = 4 * besselHw0 t * F ^ 2 := by
      unfold besselK0
      have hHw_ne : besselHw0 t ≠ 0 := ne_of_gt hm1
      dsimp [F]; field_simp [hHw_ne]
    have hK0_t_sq : 4 * t * (besselK0 t) ^ 2 / besselHw0 t = 4 * t * besselHw0 t * F ^ 2 := by
      unfold besselK0
      have hHw_ne : besselHw0 t ≠ 0 := ne_of_gt hm1
      dsimp [F]; field_simp [hHw_ne]
    have hW0 : besselW0 t =
        (-4 * u * F - 4 * t * u * besselV0AnisoU t) * besselHw0 t +
        (2 * besselGp t + 2 * t * besselGpp t) +
        (4 * (u * (besselHw0 t * F)) + 4 * t * besselU0D1 t) +
        4 * t * besselHw0 t * F ^ 2 := by
      rw [besselW0_eq_isotropic_barta ht_lt1, hK0_t_sq, ← mul_assoc, j0Sq_mul_uSq_eq ht_lt1]
      unfold besselU0 besselK0; dsimp [u, F]
    have hU0 : besselU0 t = u * (besselHw0 t * F) := by unfold besselU0 besselK0; rfl
    have h2B : 2 * regime1B sl t =
        (besselW1Rad t - ppwDelta * (besselP t) ^ 2 + 2 * besselGpp t +
          4 * besselU0D1 t + 4 * besselHw0 t * F ^ 2 +
          (-(6 * g1d + 2 * t * g1dd) - 4 * F * ((1 - 3 * t) * P1 + t * u * P1d))) -
        4 * ((1 - t) * regime1PA sl t) -
        2 * t * (-regime1PA sl t + (1 - t) * regime1PAD1 sl t) -
        4 * t * F * regime1PA sl t := by
      unfold regime1B regime1S1 regime1A regime1AD1
      dsimp only
      rw [hK0_sq]
      dsimp [F, P1, P1d, P1dd, g1d, g1dd, u]; ring
    rw [hj0_w, hW0, hU0, hsum_xz]
    unfold regime1L0 regime1L1
    dsimp [g1d, g1dd, Hh, K11r, K12r, P1, P2v, Pk21, Pk22, F, alp2, q, x2, z2, u]
    unfold regime1A regime1AD1
    have hdiv_split :
        (1 - h) * (h ^ 2 * ((t * c) * ((t * c - t * (1 - c)) * regime1PA sl t -
              2 * (t * (1 - c)) * regime1KB sl t +
              h * bivarChebP sl.degK2 0 sl.cK21 certDenom (t * c) (t * (1 - c))) ^ 2 /
            (besselHw0 t + h * ((t * c - t * (1 - c)) * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t) +
              h ^ 2 * bivarChebP sl.degP2 0 sl.cP2 certDenom (t * c) (t * (1 - c))))) +
          (1 + h) * (h ^ 2 * ((t * (1 - c)) * ((t * c - t * (1 - c)) * regime1PA sl t +
              2 * (t * c) * regime1KB sl t +
              h * bivarChebP sl.degK2 0 sl.cK22 certDenom (t * c) (t * (1 - c))) ^ 2 /
            (besselHw0 t + h * ((t * c - t * (1 - c)) * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t) +
              h ^ 2 * bivarChebP sl.degP2 0 sl.cP2 certDenom (t * c) (t * (1 - c))))) =
        h ^ 2 * (((1 - h) * (t * c) * ((t * c - t * (1 - c)) * regime1PA sl t -
              2 * (t * (1 - c)) * regime1KB sl t +
              h * bivarChebP sl.degK2 0 sl.cK21 certDenom (t * c) (t * (1 - c))) ^ 2 +
          (1 + h) * (t * (1 - c)) * ((t * c - t * (1 - c)) * regime1PA sl t +
              2 * (t * c) * regime1KB sl t +
              h * bivarChebP sl.degK2 0 sl.cK22 certDenom (t * c) (t * (1 - c))) ^ 2) /
            (besselHw0 t + h * ((t * c - t * (1 - c)) * poly1DP sl.cP1Num (sl.cP1Den : ℝ) t) +
              h ^ 2 * bivarChebP sl.degP2 0 sl.cP2 certDenom (t * c) (t * (1 - c)))) := by
      rw [add_div]; ring
    linear_combination -h * (t * c - t * (1 - c)) * h2B - hdiv_split
  rw [hcollapse]
  -- Quadratic-over-affine perspective inequality across `θ = h / h1 ∈ [0, 1]`
  refine mul_nonneg (sq_nonneg h) ?_
  set A1 := (1 - (1 / 2 : ℝ) * h) * K11r + h * Pk21
  set A2 := h * Pk21
  set A3 := (1 + (1 / 2 : ℝ) * h) * K12r + h * Pk22
  set A4 := h * Pk22
  have hsq1 : (1 - h) * (K11r + h * Pk21) ^ 2 ≤ A1 ^ 2 + A2 ^ 2 := by
    have hdiff : A1 ^ 2 + A2 ^ 2 - (1 - h) * (K11r + h * Pk21) ^ 2 =
        h ^ 2 * (((1 / 2 : ℝ) * K11r + Pk21) ^ 2 + h * Pk21 ^ 2) := by
      dsimp [A1, A2]; ring
    have hnn : 0 ≤ h ^ 2 * (((1 / 2 : ℝ) * K11r + Pk21) ^ 2 + h * Pk21 ^ 2) :=
      mul_nonneg (sq_nonneg h) (add_nonneg (sq_nonneg _) (mul_nonneg hh0 (sq_nonneg _)))
    linarith
  have hsq2 : (1 + h) * (K12r + h * Pk22) ^ 2 ≤ A3 ^ 2 + (2 + h1) * A4 ^ 2 := by
    have hdiff : A3 ^ 2 + (2 + h1) * A4 ^ 2 - (1 + h) * (K12r + h * Pk22) ^ 2 =
        h ^ 2 * (((1 / 2 : ℝ) * K12r - Pk22) ^ 2 + (1 + h1 - h) * Pk22 ^ 2) := by
      dsimp [A3, A4]; ring
    have hnn : 0 ≤ h ^ 2 * (((1 / 2 : ℝ) * K12r - Pk22) ^ 2 + (1 + h1 - h) * Pk22 ^ 2) :=
      mul_nonneg (sq_nonneg h) (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _)))
    linarith
  have hnum_le :
      ((1 - h) * x2 * (K11r + h * Pk21) ^ 2 + (1 + h) * z2 * (K12r + h * Pk22) ^ 2) / Hh ≤
      (x2 * (A1 ^ 2 + A2 ^ 2) + z2 * (A3 ^ 2 + (2 + h1) * A4 ^ 2)) / Haff := by
    have hstep1 :
        ((1 - h) * x2 * (K11r + h * Pk21) ^ 2 + (1 + h) * z2 * (K12r + h * Pk22) ^ 2) / Hh ≤
        (x2 * (A1 ^ 2 + A2 ^ 2) + z2 * (A3 ^ 2 + (2 + h1) * A4 ^ 2)) / Hh := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hHh_pos)
      have hx_le : (1 - h) * x2 * (K11r + h * Pk21) ^ 2 ≤ x2 * (A1 ^ 2 + A2 ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hsq1 hx2_nn
        linarith
      have hz_le : (1 + h) * z2 * (K12r + h * Pk22) ^ 2 ≤ z2 * (A3 ^ 2 + (2 + h1) * A4 ^ 2) := by
        have h2 := mul_le_mul_of_nonneg_left hsq2 hz2_nn
        linarith
      exact add_le_add hx_le hz_le
    have hnn_top : 0 ≤ x2 * (A1 ^ 2 + A2 ^ 2) + z2 * (A3 ^ 2 + (2 + h1) * A4 ^ 2) :=
      add_nonneg (mul_nonneg hx2_nn (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg hz2_nn (add_nonneg (sq_nonneg _)
          (mul_nonneg (by linarith) (sq_nonneg _))))
    exact hstep1.trans (div_le_div_of_nonneg_left hnn_top hHaff_pos hHaff_le)
  set t1r := (1 - (1 / 2 : ℝ) * h1) * K11r + h1 * Pk21
  set t2r := h1 * Pk21
  set t3r := (1 + (1 / 2 : ℝ) * h1) * K12r + h1 * Pk22
  set t4r := h1 * Pk22
  have hA1 : A1 = (1 - θ) * K11r + θ * t1r := by
    dsimp [A1, t1r]; linear_combination (-(1 / 2 : ℝ) * K11r + Pk21) * hh_θ.symm
  have hA2 : A2 = (1 - θ) * 0 + θ * t2r := by
    dsimp [A2, t2r]; linear_combination Pk21 * hh_θ.symm
  have hA3 : A3 = (1 - θ) * K12r + θ * t3r := by
    dsimp [A3, t3r]; linear_combination ((1 / 2 : ℝ) * K12r + Pk22) * hh_θ.symm
  have hA4 : A4 = (1 - θ) * 0 + θ * t4r := by
    dsimp [A4, t4r]; linear_combination Pk22 * hh_θ.symm
  have hp1 := sq_div_linear_le hθ_mem hm1 (le_of_lt hm2)
    (fun h0 => absurd h0 (ne_of_gt hm2)) (Or.inr hm2) (n₀ := K11r) (n₁ := t1r)
  have hp2 := sq_div_linear_le hθ_mem hm1 (le_of_lt hm2)
    (fun h0 => absurd h0 (ne_of_gt hm2)) (Or.inr hm2) (n₀ := 0) (n₁ := t2r)
  have hp3 := sq_div_linear_le hθ_mem hm1 (le_of_lt hm2)
    (fun h0 => absurd h0 (ne_of_gt hm2)) (Or.inr hm2) (n₀ := K12r) (n₁ := t3r)
  have hp4 := sq_div_linear_le hθ_mem hm1 (le_of_lt hm2)
    (fun h0 => absurd h0 (ne_of_gt hm2)) (Or.inr hm2) (n₀ := 0) (n₁ := t4r)
  rw [← hA1, hHaff_comb] at hp1
  rw [← hA2, hHaff_comb] at hp2
  rw [← hA3, hHaff_comb] at hp3
  rw [← hA4, hHaff_comb] at hp4
  have haff_le :
      (x2 * (A1 ^ 2 + A2 ^ 2) + z2 * (A3 ^ 2 + (2 + h1) * A4 ^ 2)) / Haff ≤
      (1 - θ) * ((x2 * K11r ^ 2 + z2 * K12r ^ 2) / besselHw0 t) +
      θ * ((x2 * (t1r ^ 2 + t2r ^ 2) + z2 * (t3r ^ 2 + (2 + h1) * t4r ^ 2)) / Haff1) := by
    have hlhs :
        (x2 * (A1 ^ 2 + A2 ^ 2) + z2 * (A3 ^ 2 + (2 + h1) * A4 ^ 2)) / Haff =
        x2 * (A1 ^ 2 / Haff + A2 ^ 2 / Haff) +
          z2 * (A3 ^ 2 / Haff + (2 + h1) * (A4 ^ 2 / Haff)) := by
      have hHaff_ne : Haff ≠ 0 := ne_of_gt hHaff_pos
      field_simp [hHaff_ne]
    have hrhs :
        x2 * (((1 - θ) * (K11r ^ 2 / besselHw0 t) + θ * (t1r ^ 2 / Haff1)) +
              ((1 - θ) * ((0 : ℝ) ^ 2 / besselHw0 t) + θ * (t2r ^ 2 / Haff1))) +
        z2 * (((1 - θ) * (K12r ^ 2 / besselHw0 t) + θ * (t3r ^ 2 / Haff1)) +
              (2 + h1) * ((1 - θ) * ((0 : ℝ) ^ 2 / besselHw0 t) + θ * (t4r ^ 2 / Haff1))) =
        (1 - θ) * ((x2 * K11r ^ 2 + z2 * K12r ^ 2) / besselHw0 t) +
        θ * ((x2 * (t1r ^ 2 + t2r ^ 2) + z2 * (t3r ^ 2 + (2 + h1) * t4r ^ 2)) / Haff1) := by
      field_simp [ne_of_gt hm1, ne_of_gt hm2]; ring
    rw [hlhs, ← hrhs]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) hx2_nn)
      (mul_le_mul_of_nonneg_left
        (add_le_add hp3 (mul_le_mul_of_nonneg_left hp4 (by linarith))) hz2_nn)
  have hm3 : 0 < regime1L0 sl t c - (x2 * K11r ^ 2 + z2 * K12r ^ 2) / besselHw0 t := by
    have h3 := hmodes 3 (by omega) t ht_mem c hc_mem
    rw [regime1EvalMode_three] at h3
    dsimp only [K11r, K12r, q, x2, z2]
    exact h3
  have hm4 : 0 < regime1L0 sl t c + h1 * regime1L1 sl t c -
      (x2 * (t1r ^ 2 + t2r ^ 2) + z2 * (t3r ^ 2 + (2 + h1) * t4r ^ 2)) / Haff1 := by
    have h4 := hmodes 4 (by omega) t ht_mem c hc_mem
    rw [regime1EvalMode_four] at h4
    dsimp only [t1r, t2r, t3r, t4r, Haff1, K11r, K12r, Pk21, Pk22, P1, q, x2, z2, h1, c0]
    exact h4
  have hL_comb : regime1L0 sl t c + h * regime1L1 sl t c =
      (1 - θ) * regime1L0 sl t c + θ * (regime1L0 sl t c + h1 * regime1L1 sl t c) := by
    linear_combination (regime1L1 sl t c) * hh_θ.symm
  have hcomb_nn :
      0 ≤ (1 - θ) * (regime1L0 sl t c - (x2 * K11r ^ 2 + z2 * K12r ^ 2) / besselHw0 t) +
        θ * (regime1L0 sl t c + h1 * regime1L1 sl t c -
          (x2 * (t1r ^ 2 + t2r ^ 2) + z2 * (t3r ^ 2 + (2 + h1) * t4r ^ 2)) / Haff1) :=
    add_nonneg
      (mul_nonneg (sub_nonneg.mpr hθ_mem.2) (le_of_lt hm3))
      (mul_nonneg hθ_mem.1 (le_of_lt hm4))
  have htot_le := hnum_le.trans haff_le
  linarith

theorem regime1_slab_witness_of_cert (sl : Regime1SlabData) (hCert : Regime1SlabCert sl)
    {h : ℝ}
    (hh0 : 0 ≤ h)
    (hh_le : h ≤ (sl.hBNum : ℝ) / (sl.hDen : ℝ))
    (hh1_pos : 0 < (sl.hBNum : ℝ) / (sl.hDen : ℝ))
    (hh1_lt1 : (sl.hBNum : ℝ) / (sl.hDen : ℝ) < 1)
    (hc0_nn : 0 ≤ (sl.c0Shift : ℝ)) :
    ∃ (R₁ R₂ α : ℝ) (W : AnisotropicBartaWitness R₁ R₂),
      ∀ y : Plane, y ∉ bartaCurveSet R₁ R₂ →
        0 ≤ ppwBartaPotential h α y -
          firstZeroBesselJ0 ^ 2 * W.w y -
          (1 / 2 : ℝ) * ((1 - h) * W.w11 y + (1 + h) * W.w22 y) -
          (1 - h) * (W.dU1 y + (W.U1 y) ^ 2 / W.w y) -
          (1 + h) * (W.dU2 y + (W.U2 y) ^ 2 / W.w y) := by
  rcases hCert with ⟨hext1, hext0, hmodes⟩
  obtain ⟨P⟩ := exists_clampedBesselPack sl
  have hh1 : h < 1 := lt_of_le_of_lt hh_le hh1_lt1
  set alp2 : ℝ := (sl.alpha2 : ℝ) / certDenom
  set α : ℝ := -h * ppwDelta + h ^ 2 * alp2
  let WP := regime1WP sl h
  let DP1 := regime1DP1 sl P h
  let DP2 := regime1DP2 sl P h
  have hslack11 : ∀ y : Plane, ellSlack 1 1 y = 1 - (y.1 ^ 2 + y.2 ^ 2) := by
    intro y; unfold ellSlack ellCoord; norm_num
  have hw_zero_ge1 : ∀ y : Plane, 1 ≤ y.1 ^ 2 + y.2 ^ 2 → WP.w y = 0 := by
    intro y hge
    have hu_le : ellSlack 1 1 y ≤ 0 := by rw [hslack11 y]; linarith
    rw [show WP.w y = (regime1WP sl h).w y from rfl, regime1WP_w,
      besselBaseW_eq_zero_of_ge_one hge]
    unfold truncEllWeight
    rw [posPartSq_eq_zero_of_nonpos hu_le]; ring
  have hw_nn : ∀ y : Plane, 0 ≤ WP.w y := by
    intro y
    by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
    · exact le_of_lt (regime1_interior_nonneg sl P hh0 hh_le hh1_pos hc0_nn hmodes hlt).1
    · rw [hw_zero_ge1 y (not_lt.mp hlt)]
  have hU_zero_ge1 : ∀ y : Plane, 1 ≤ y.1 ^ 2 + y.2 ^ 2 → DP1.U y = 0 ∧ DP2.U y = 0 := by
    intro y hge
    have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr hge
    have hu_le : ellSlack 1 1 y ≤ 0 := by rw [hslack11 y]; linarith
    constructor
    · rw [show DP1.U y = (regime1DP1 sl P h).U y from rfl, regime1DP1_U]
      unfold besselBaseU1 truncEllDrift1
      simp only [hnot, ↓reduceIte]
      rw [posPart_eq_zero_of_nonpos hu_le]; ring
    · rw [show DP2.U y = (regime1DP2 sl P h).U y from rfl, regime1DP2_U]
      unfold besselBaseU2 truncEllDrift2
      simp only [hnot, ↓reduceIte]
      rw [posPart_eq_zero_of_nonpos hu_le]; ring
  have hU_zero : ∀ y : Plane, WP.w y = 0 → DP1.U y = 0 ∧ DP2.U y = 0 := by
    intro y hw0
    by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
    · exact absurd hw0
        (ne_of_gt (regime1_interior_nonneg sl P hh0 hh_le hh1_pos hc0_nn hmodes hlt).1)
    · exact hU_zero_ge1 y (not_lt.mp hlt)
  refine exists_witness_of_pieces hh0 hh1 α zero_lt_one zero_lt_one WP DP1 DP2 hw_nn hU_zero
    (fun y hwy => by
      by_cases hlt : y.1 ^ 2 + y.2 ^ 2 < 1
      · exact (regime1_interior_nonneg sl P hh0 hh_le hh1_pos hc0_nn hmodes hlt).2
      · rw [hw_zero_ge1 y (not_lt.mp hlt)] at hwy
        exact absurd hwy (lt_irrefl 0))
    (fun y hy => ?_)
  have hne : y.1 ^ 2 + y.2 ^ 2 ≠ 1 := fun h1 => hy (Or.inl h1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (regime1_interior_nonneg sl P hh0 hh_le hh1_pos hc0_nn hmodes hlt).2
  · have hge : 1 ≤ y.1 ^ 2 + y.2 ^ 2 := le_of_lt hgt
    have hnot : ¬ (y.1 ^ 2 + y.2 ^ 2 < 1) := not_lt.mpr hge
    have hsl_not : ¬ (0 < ellSlack 1 1 y) := by rw [hslack11 y]; linarith
    have hw0 := hw_zero_ge1 y hge
    have hU0 := hU_zero_ge1 y hge
    have hw11_0 : WP.w11 y = 0 := by
      rw [show WP.w11 y = (regime1WP sl h).w11 y from rfl, regime1WP_w11]
      unfold besselBaseWD11 truncEllWeightD11
      simp only [hnot, hsl_not, ↓reduceIte, mul_zero, add_zero]
    have hw22_0 : WP.w22 y = 0 := by
      rw [show WP.w22 y = (regime1WP sl h).w22 y from rfl, regime1WP_w22]
      unfold besselBaseWD22 truncEllWeightD22
      simp only [hnot, hsl_not, ↓reduceIte, mul_zero, add_zero]
    have hdU1_0 : DP1.dU y = 0 := by
      rw [show DP1.dU y = (regime1DP1 sl P h).dU y from rfl, regime1DP1_dU]
      unfold besselBaseDU1 truncEllDriftD1
      simp only [hnot, hsl_not, ↓reduceIte, mul_zero, add_zero]
    have hdU2_0 : DP2.dU y = 0 := by
      rw [show DP2.dU y = (regime1DP2 sl P h).dU y from rfl, regime1DP2_dU]
      unfold besselBaseDU2 truncEllDriftD2
      simp only [hnot, hsl_not, ↓reduceIte, mul_zero, add_zero]
    rw [hw0, hw11_0, hw22_0, hdU1_0, hdU2_0, hU0.1, hU0.2]
    simp only [mul_zero, add_zero, sub_zero, div_zero]
    exact le_of_lt (ppwBartaPotential_pos_of_regime1_ext hh0 hh_le hext1 hext0 hgt)

/-! ## 3. Full 9-Slab Certificate Cover → Rescaled Trial Energy Inequality -/

/-- **Full-Cover Anisotropic Barta Energy Theorem (`h ∈ [0, 1)`)**:
From `PlanarPPWBartaCoverHolds`, every `u₁²`-balanced rescaled Ashbaugh–Benguria trial pair
satisfies the disk-sharp energy bound
`∫ (|∇f₁|² + |∇f₂|²) u₁² ≤ ((j_{1,1}² - j_{0,1}²) / j_{0,1}²) λ₁ G`. -/
theorem anisotropic_barta_energy_le_of_certificate
    (hCert : PlanarPPWBartaCoverHolds)
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {h G : ℝ} {T : Mat2} {b : Plane}
    (hh0 : 0 ≤ h) (hh1 : h < 1) (hdet : 0 < T.det)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (hf₁ : ContDiff ℝ 1 (fun x => (abVec (diagCoord (ppwScale S) T b x)).1))
    (hf₂ : ContDiff ℝ 1 (fun x => (abVec (diagCoord (ppwScale S) T b x)).2))
    (hG_eq : G = ∫ x : Plane,
      (((abVec (diagCoord (ppwScale S) T b x)).1) ^ 2 +
       ((abVec (diagCoord (ppwScale S) T b x)).2) ^ 2) * (S.u1 x) ^ 2)
    (hbal : ∫ x : Plane,
      (((abVec (diagCoord (ppwScale S) T b x)).1) ^ 2 -
       ((abVec (diagCoord (ppwScale S) T b x)).2) ^ 2) * (S.u1 x) ^ 2 = 0)
    (hgrad_trace : ∀ x : Plane,
      let y := diagCoord (ppwScale S) T b x
      let t := y.1 ^ 2 + y.2 ^ 2
      euclidDot (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).1) x)
                (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).1) x) +
      euclidDot (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).2) x)
                (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).2) x) =
        (ppwScale S) ^ 2 *
          ((abProfile t) ^ 2 + (abProfile t + 2 * t * abProfileDeriv t) ^ 2 +
            4 * h * (y.2 ^ 2 - y.1 ^ 2) * abProfileDeriv t *
              (abProfile t + t * abProfileDeriv t))) :
    (∫ x : Plane,
      (euclidDot (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).1) x)
                 (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).1) x) +
       euclidDot (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).2) x)
                 (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).2) x)) *
        (S.u1 x) ^ 2) ≤
      ((firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) / firstZeroBesselJ0 ^ 2) * S.lam1 * G := by
  rcases hCert with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
  have hwit : ∃ (R₁ R₂ α : ℝ) (W : AnisotropicBartaWitness R₁ R₂),
      ∀ y : Plane, y ∉ bartaCurveSet R₁ R₂ →
        0 ≤ ppwBartaPotential h α y -
          firstZeroBesselJ0 ^ 2 * W.w y -
          (1 / 2 : ℝ) * ((1 - h) * W.w11 y + (1 + h) * W.w22 y) -
          (1 - h) * (W.dU1 y + (W.U1 y) ^ 2 / W.w y) -
          (1 + h) * (W.dU2 y + (W.U2 y) ^ 2 / W.w y) := by
    by_cases hs0 : h ≤ (36 : ℝ) / 200
    · exact regime1_slab_witness_of_cert certSlab0 hc0 hh0
        (by simpa [certSlab0] using hs0)
        (by norm_num [certSlab0])
        (by norm_num [certSlab0])
        (by norm_num [certSlab0])
    · by_cases hs1 : h ≤ (56 : ℝ) / 200
      · exact disk_slab_witness_of_cert certSlab1 hc1
          (by norm_num [certSlab1])
          (by norm_num [certSlab1])
          (by norm_num [certSlab1])
          ⟨by simp [certSlab1]; linarith, by simpa [certSlab1] using hs1⟩
      · by_cases hs2 : h ≤ (84 : ℝ) / 200
        · exact disk_slab_witness_of_cert certSlab2 hc2
            (by norm_num [certSlab2])
            (by norm_num [certSlab2])
            (by norm_num [certSlab2])
            ⟨by simp [certSlab2]; linarith, by simpa [certSlab2] using hs2⟩
        · by_cases hs3 : h ≤ (116 : ℝ) / 200
          · exact disk_slab_witness_of_cert certSlab3 hc3
              (by norm_num [certSlab3])
              (by norm_num [certSlab3])
              (by norm_num [certSlab3])
              ⟨by simp [certSlab3]; linarith, by simpa [certSlab3] using hs3⟩
          · by_cases hs4 : h ≤ (146 : ℝ) / 200
            · exact disk_slab_witness_of_cert certSlab4 hc4
                (by norm_num [certSlab4])
                (by norm_num [certSlab4])
                (by norm_num [certSlab4])
                ⟨by simp [certSlab4]; linarith, by simpa [certSlab4] using hs4⟩
            · by_cases hs5 : h ≤ (170 : ℝ) / 200
              · exact disk_slab_witness_of_cert certSlab5 hc5
                  (by norm_num [certSlab5])
                  (by norm_num [certSlab5])
                  (by norm_num [certSlab5])
                  ⟨by simp [certSlab5]; linarith, by simpa [certSlab5] using hs5⟩
              · by_cases hs6 : h ≤ (181 : ℝ) / 200
                · exact ellipse_slab_witness_of_cert certSlab6 hc6
                    (by norm_num [certSlab6])
                    (by norm_num [certSlab6])
                    (by norm_num [certSlab6])
                    (by norm_num [certSlab6])
                    (by norm_num [certSlab6])
                    (by decide)
                    (by norm_num [certSlab6])
                    ⟨by simp [certSlab6]; linarith, by simpa [certSlab6] using hs6⟩
                    hh1
                · by_cases hs7 : h ≤ (191 : ℝ) / 200
                  · exact ellipse_slab_witness_of_cert certSlab7 hc7
                      (by norm_num [certSlab7])
                      (by norm_num [certSlab7])
                      (by norm_num [certSlab7])
                      (by norm_num [certSlab7])
                      (by norm_num [certSlab7])
                      (by decide)
                      (by norm_num [certSlab7])
                      ⟨by simp [certSlab7]; linarith, by simpa [certSlab7] using hs7⟩
                      hh1
                  · exact ellipse_slab_witness_of_cert certSlab8 hc8
                      (by norm_num [certSlab8])
                      (by norm_num [certSlab8])
                      (by norm_num [certSlab8])
                      (by norm_num [certSlab8])
                      (by norm_num [certSlab8])
                      (by decide)
                      (by norm_num [certSlab8])
                      ⟨by simp [certSlab8]; linarith, by simp [certSlab8]; linarith⟩
                      hh1
  rcases hwit with ⟨R₁, R₂, α, W, hpt⟩
  exact abTrial_energy_le_of_pointwise_barta S hh0 hh1 hdet hTT W hpt hf₁ hf₂ hG_eq hbal hgrad_trace

end

end TruthMines.PPWEigenvalueSumConjecture
