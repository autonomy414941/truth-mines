import TruthMines.CatalecticantCubicArcRigidity.FourfoldRigidity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# Fivefold (`PG(5, F)`) Sharp Nine-Point Dimension Cap, Certified Exact Nine-Arc Nullity, and Projection Descent

Results for `CubicHasseJetNullspace` on projective arcs in `PG(5, F)` (`k = 6`):
- Characteristic-free reciprocal `3 × 3` determinant obstruction for `LiesOnProjectiveNRC` in
  simplex frame (`simplexFrame_fivefold_nrc_reciprocal_det_eq_zero`).
- Characteristic-free sharp `m ≥ 9` dimension cap and `m ≤ 8` lower bound: over every field `F`
  (of any characteristic, including `2` and `3`), `Module.finrank F (CubicHasseJetNullspace v) ≤ 4`
  holds for every projective `m`-arc with `m ≥ 9` (`cubicHasseJet_fivefold_finrank_le_four_of_nine_le`,
  and in particular for `m ≥ 10`, `cubicHasseJet_fivefold_finrank_le_four`), with exact equality
  `= 4` on every normal rational curve arc for `m ≥ 9`
  (`cubicHasseJet_fivefold_nrc_finrank_eq_four_of_nine_le`), whereas every projective `m`-arc with
  `6 ≤ m ≤ 8` satisfies `6 ≤ Module.finrank F (CubicHasseJetNullspace v)`
  (`cubicHasseJet_fivefold_eight_arc_finrank_ge_six`), proving that `m ≥ 9` is the exact threshold
  for the upper bound `finrank ≤ 4`.
- Certified exact nullity `= 4` of the Veronese Cayley–Bacharach `9`-arc in `PG(5, ZMod 19)`
  (`cubicHasseJet_veroneseBaseNineArc_finrank_eq_four`,
  `exists_fivefold_nine_arc_finrank_eq_four_not_nrc`): at `m = 9` (where Alexander–Hirschowitz /
  Brambilla–Ottaviani `arXiv:math/0701409` gives generic double-point cubic nullity `56 - 54 = 2`),
  `veroneseBaseNineArc` has certified exact nullity `4` without lying on a normal rational curve,
  refuting the `m = 9` analogue of the NRC-rigidity converse `finrank = 4 → LiesOnProjectiveNRC v`
  (while satisfying `finrank ≤ 4` and remaining distinct from the still-open `m ≥ 10` converse
  `FivefoldTenArcCubicJetRigidityConverse`).
- Projection-kernel normal rational curve descent (`fivefold_finalDeriv_kernel_implies_projected_nrc`):
  over any field `F` with `(2 : F) ≠ 0` and `m + 1 ≥ 9`, a nonzero element of
  `ker(∂_5) ∩ CubicHasseJetNullspace v` at `v_5 = e_5` forces the projected `m`-arc in `PG(4, F)` to
  lie on a normal rational curve.
-/

namespace TruthMines.CatalecticantCubicArcRigidity

open MvPolynomial
open scoped Matrix

lemma normalRationalSix_proportional {F : Type*} [CommRing F] {s₁ t₁ s₂ t₂ : F}
    (h : t₁ * s₂ = s₁ * t₂) (u : Fin 6) :
    s₁ ^ 5 * normalRationalHomPoint 6 s₂ t₂ u = s₂ ^ 5 * normalRationalHomPoint 6 s₁ t₁ u ∧
    t₁ ^ 5 * normalRationalHomPoint 6 s₂ t₂ u = t₂ ^ 5 * s₁ ^ (5 - u.1) * t₁ ^ u.1 := by
  fin_cases u <;> simp only [normalRationalHomPoint] <;> norm_num
  · refine ⟨by ring, ?_⟩
    calc t₁ ^ 5 * s₂ ^ 5 = (t₁ * s₂) ^ 5 := by ring
      _ = (s₁ * t₂) ^ 5 := by rw [h]
      _ = t₂ ^ 5 * s₁ ^ 5 := by ring
  · refine ⟨?_, ?_⟩
    · calc s₁ ^ 5 * (s₂ ^ 4 * t₂) = s₁ ^ 4 * s₂ ^ 4 * (s₁ * t₂) := by ring
        _ = s₁ ^ 4 * s₂ ^ 4 * (t₁ * s₂) := by rw [← h]
        _ = s₂ ^ 5 * (s₁ ^ 4 * t₁) := by ring
    · calc t₁ ^ 5 * (s₂ ^ 4 * t₂) = t₁ * t₂ * (t₁ * s₂) ^ 4 := by ring
        _ = t₁ * t₂ * (s₁ * t₂) ^ 4 := by rw [h]
        _ = t₂ ^ 5 * s₁ ^ 4 * t₁ := by ring
  · refine ⟨?_, ?_⟩
    · calc s₁ ^ 5 * (s₂ ^ 3 * t₂ ^ 2) = s₁ ^ 3 * s₂ ^ 3 * (s₁ * t₂) ^ 2 := by ring
        _ = s₁ ^ 3 * s₂ ^ 3 * (t₁ * s₂) ^ 2 := by rw [← h]
        _ = s₂ ^ 5 * (s₁ ^ 3 * t₁ ^ 2) := by ring
    · calc t₁ ^ 5 * (s₂ ^ 3 * t₂ ^ 2) = t₁ ^ 2 * t₂ ^ 2 * (t₁ * s₂) ^ 3 := by ring
        _ = t₁ ^ 2 * t₂ ^ 2 * (s₁ * t₂) ^ 3 := by rw [h]
        _ = t₂ ^ 5 * s₁ ^ 3 * t₁ ^ 2 := by ring
  · refine ⟨?_, ?_⟩
    · calc s₁ ^ 5 * (s₂ ^ 2 * t₂ ^ 3) = s₁ ^ 2 * s₂ ^ 2 * (s₁ * t₂) ^ 3 := by ring
        _ = s₁ ^ 2 * s₂ ^ 2 * (t₁ * s₂) ^ 3 := by rw [← h]
        _ = s₂ ^ 5 * (s₁ ^ 2 * t₁ ^ 3) := by ring
    · calc t₁ ^ 5 * (s₂ ^ 2 * t₂ ^ 3) = t₁ ^ 3 * t₂ ^ 3 * (t₁ * s₂) ^ 2 := by ring
        _ = t₁ ^ 3 * t₂ ^ 3 * (s₁ * t₂) ^ 2 := by rw [h]
        _ = t₂ ^ 5 * s₁ ^ 2 * t₁ ^ 3 := by ring
  · refine ⟨?_, ?_⟩
    · calc s₁ ^ 5 * (s₂ * t₂ ^ 4) = s₁ * s₂ * (s₁ * t₂) ^ 4 := by ring
        _ = s₁ * s₂ * (t₁ * s₂) ^ 4 := by rw [← h]
        _ = s₂ ^ 5 * (s₁ * t₁ ^ 4) := by ring
    · calc t₁ ^ 5 * (s₂ * t₂ ^ 4) = t₁ ^ 4 * t₂ ^ 4 * (t₁ * s₂) := by ring
        _ = t₁ ^ 4 * t₂ ^ 4 * (s₁ * t₂) := by rw [h]
        _ = t₂ ^ 5 * s₁ * t₁ ^ 4 := by ring
  · refine ⟨?_, by ring⟩
    calc s₁ ^ 5 * t₂ ^ 5 = (s₁ * t₂) ^ 5 := by ring
      _ = (t₁ * s₂) ^ 5 := by rw [← h]
      _ = s₂ ^ 5 * t₁ ^ 5 := by ring

def binaryLagrangeCoeffsSix {F : Type*} [CommRing F] (s t : Fin 6 → F) (j : Fin 6) (u : Fin 6) : F :=
  let A : Fin 5 → F := fun r => t (j.succAbove r)
  let B : Fin 5 → F := fun r => -s (j.succAbove r)
  match u.1 with
  | 0 => A 0 * A 1 * A 2 * A 3 * A 4
  | 1 => B 0 * A 1 * A 2 * A 3 * A 4 + A 0 * B 1 * A 2 * A 3 * A 4 +
         A 0 * A 1 * B 2 * A 3 * A 4 + A 0 * A 1 * A 2 * B 3 * A 4 +
         A 0 * A 1 * A 2 * A 3 * B 4
  | 2 => B 0 * B 1 * A 2 * A 3 * A 4 + B 0 * A 1 * B 2 * A 3 * A 4 +
         B 0 * A 1 * A 2 * B 3 * A 4 + B 0 * A 1 * A 2 * A 3 * B 4 +
         A 0 * B 1 * B 2 * A 3 * A 4 + A 0 * B 1 * A 2 * B 3 * A 4 +
         A 0 * B 1 * A 2 * A 3 * B 4 + A 0 * A 1 * B 2 * B 3 * A 4 +
         A 0 * A 1 * B 2 * A 3 * B 4 + A 0 * A 1 * A 2 * B 3 * B 4
  | 3 => A 0 * A 1 * B 2 * B 3 * B 4 + A 0 * B 1 * A 2 * B 3 * B 4 +
         A 0 * B 1 * B 2 * A 3 * B 4 + A 0 * B 1 * B 2 * B 3 * A 4 +
         B 0 * A 1 * A 2 * B 3 * B 4 + B 0 * A 1 * B 2 * A 3 * B 4 +
         B 0 * A 1 * B 2 * B 3 * A 4 + B 0 * B 1 * A 2 * A 3 * B 4 +
         B 0 * B 1 * A 2 * B 3 * A 4 + B 0 * B 1 * B 2 * A 3 * A 4
  | 4 => A 0 * B 1 * B 2 * B 3 * B 4 + B 0 * A 1 * B 2 * B 3 * B 4 +
         B 0 * B 1 * A 2 * B 3 * B 4 + B 0 * B 1 * B 2 * A 3 * B 4 +
         B 0 * B 1 * B 2 * B 3 * A 4
  | _ => B 0 * B 1 * B 2 * B 3 * B 4

lemma binaryLagrangeCoeffsSix_sum_normalRational {F : Type*} [CommRing F]
    (s t : Fin 6 → F) (j : Fin 6) (S T : F) :
    (∑ u : Fin 6, binaryLagrangeCoeffsSix s t j u * normalRationalHomPoint 6 S T u) =
    ∏ r : Fin 5, (t (j.succAbove r) * S - s (j.succAbove r) * T) := by
  rw [Fin.sum_univ_six, Fin.prod_univ_five]
  simp only [binaryLagrangeCoeffsSix, normalRationalHomPoint]
  norm_num; ring

/-- Characteristic-free Cremona `3 × 3` determinant obstruction for `LiesOnProjectiveNRC` in `PG(5, F)`. -/
theorem simplexFrame_fivefold_nrc_reciprocal_det_eq_zero {F : Type*} [Field F] {m : ℕ} (hm : 6 ≤ m)
    {w : Fin m → Fin 6 → F}
    (hbasis : ∀ j : Fin 6, w ⟨j.1, by omega⟩ = Pi.single j 1)
    (r₁ r₂ r₃ : Fin m)
    (hnz1 : ∀ j : Fin 6, w r₁ j ≠ 0)
    (hnz2 : ∀ j : Fin 6, w r₂ j ≠ 0)
    (hnz3 : ∀ j : Fin 6, w r₃ j ≠ 0)
    (j₁ j₂ j₃ : Fin 6)
    (hnrc : LiesOnProjectiveNRC w) :
    let y1 := fun j => (w r₁ j)⁻¹
    let y2 := fun j => (w r₂ j)⁻¹
    let y3 := fun j => (w r₃ j)⁻¹
    y1 j₁ * (y2 j₂ * y3 j₃ - y2 j₃ * y3 j₂) -
    y1 j₂ * (y2 j₁ * y3 j₃ - y2 j₃ * y3 j₁) +
    y1 j₃ * (y2 j₁ * y3 j₂ - y2 j₂ * y3 j₁) = 0 := by
  rcases hnrc with ⟨g, c, s, t, hst, hw_eq⟩
  let Ginv : Matrix (Fin 6) (Fin 6) F := (g⁻¹).1
  let s0 : Fin 6 → F := fun j => s ⟨j.1, by omega⟩
  let t0 : Fin 6 → F := fun j => t ⟨j.1, by omega⟩
  let c0 : Fin 6 → Fˣ := fun j => c ⟨j.1, by omega⟩
  have hg_inv_col : ∀ (j u : Fin 6),
      Ginv u j = (c0 j : F) * normalRationalHomPoint 6 (s0 j) (t0 j) u := by
    intro j u
    have hbj : w ⟨j.1, by omega⟩ = Pi.single j 1 := hbasis j
    have heqj := hw_eq ⟨j.1, by omega⟩
    rw [hbj] at heqj
    have hmul := congrArg (Matrix.mulVec Ginv) heqj
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at hmul
    have hginv : Ginv * g.1 = 1 := by simp [Ginv]
    rw [hginv, Matrix.one_mulVec] at hmul
    have hcol : Matrix.mulVec Ginv (Pi.single j 1) u = Ginv u j := by
      change (∑ l : Fin 6, Ginv u l * (Pi.single j (1 : F) : Fin 6 → F) l) = _
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; rw [pi_single_one_ne hlj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hcol, hmul]; rfl
  have hnot_prop : ∀ (j : Fin 6) (i : Fin m),
      (∃ u : Fin 6, u ≠ j ∧ w i u ≠ 0) → t0 j * s i - s0 j * t i ≠ 0 := by
    intro j i ⟨u₀, hu₀j, hwu_nz⟩ hprop0
    have hrel := sub_eq_zero.mp hprop0
    have hej := hw_eq ⟨j.1, by omega⟩; rw [hbasis j] at hej
    have hei := hw_eq i
    have h1 := congrFun hej u₀
    have h2 := congrFun hei u₀
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h1 h2
    have hej0 : (Pi.single j (1 : F) : Fin 6 → F) u₀ = 0 := pi_single_one_ne hu₀j
    rw [hej0] at h1
    rcases hst ⟨j.1, by omega⟩ with hsj | htj
    · have hsj' : s0 j ≠ 0 := hsj
      have hpt : ∀ u : Fin 6, (s0 j) ^ 5 * normalRationalHomPoint 6 (s i) (t i) u =
          (s i) ^ 5 * normalRationalHomPoint 6 (s0 j) (t0 j) u := fun u => (normalRationalSix_proportional hrel u).1
      have hcomp : (c0 j : F) * (s0 j) ^ 5 * w i u₀ = 0 := by
        calc (c0 j : F) * (s0 j) ^ 5 * w i u₀
            = (c0 j : F) * (c i : F) * ∑ u : Fin 6, (g.1 : Matrix (Fin 6) (Fin 6) F) u₀ u * ((s0 j) ^ 5 * normalRationalHomPoint 6 (s i) (t i) u) := by
              rw [h2]; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
          _ = (c0 j : F) * (c i : F) * ∑ u : Fin 6, (g.1 : Matrix (Fin 6) (Fin 6) F) u₀ u * ((s i) ^ 5 * normalRationalHomPoint 6 (s0 j) (t0 j) u) := by
              simp_rw [hpt]
          _ = (c i : F) * (s i) ^ 5 * ((c0 j : F) * ∑ u : Fin 6, (g.1 : Matrix (Fin 6) (Fin 6) F) u₀ u * normalRationalHomPoint 6 (s0 j) (t0 j) u) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
          _ = 0 := by rw [← h1, mul_zero]
      exact mul_ne_zero (mul_ne_zero (Units.ne_zero (c0 j)) (pow_ne_zero 5 hsj')) hwu_nz hcomp
    · have htj' : t0 j ≠ 0 := htj
      have hpt : ∀ u : Fin 6, (t0 j) ^ 5 * normalRationalHomPoint 6 (s i) (t i) u =
          (t i) ^ 5 * normalRationalHomPoint 6 (s0 j) (t0 j) u := by
        intro u
        have hp := (normalRationalSix_proportional hrel u).2
        simpa only [normalRationalHomPoint, mul_assoc] using hp
      have hcomp : (c0 j : F) * (t0 j) ^ 5 * w i u₀ = 0 := by
        calc (c0 j : F) * (t0 j) ^ 5 * w i u₀
            = (c0 j : F) * (c i : F) * ∑ u : Fin 6, (g.1 : Matrix (Fin 6) (Fin 6) F) u₀ u * ((t0 j) ^ 5 * normalRationalHomPoint 6 (s i) (t i) u) := by
              rw [h2]; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
          _ = (c0 j : F) * (c i : F) * ∑ u : Fin 6, (g.1 : Matrix (Fin 6) (Fin 6) F) u₀ u * ((t i) ^ 5 * normalRationalHomPoint 6 (s0 j) (t0 j) u) := by
              simp_rw [hpt]
          _ = (c i : F) * (t i) ^ 5 * ((c0 j : F) * ∑ u : Fin 6, (g.1 : Matrix (Fin 6) (Fin 6) F) u₀ u * normalRationalHomPoint 6 (s0 j) (t0 j) u) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
          _ = 0 := by rw [← h1, mul_zero]
      exact mul_ne_zero (mul_ne_zero (Units.ne_zero (c0 j)) (pow_ne_zero 5 htj')) hwu_nz hcomp
  have hlag_rel : ∀ (r : Fin m) (j : Fin 6),
      (c0 j : F) * (∏ q : Fin 5, (t0 (j.succAbove q) * s0 j - s0 (j.succAbove q) * t0 j)) * w r j =
      (c r : F) * (∏ q : Fin 5, (t0 (j.succAbove q) * s r - s0 (j.succAbove q) * t r)) := by
    intro r j
    have hvec : Matrix.mulVec Ginv (w r) = (c r : F) • normalRationalHomPoint 6 (s r) (t r) := by
      rw [hw_eq r, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      have hginv : Ginv * g.1 = 1 := by simp [Ginv]
      rw [hginv, Matrix.one_mulVec]
    have hsum_u :
        (∑ u : Fin 6, binaryLagrangeCoeffsSix s0 t0 j u * Matrix.mulVec Ginv (w r) u) =
        (c r : F) * (∏ q : Fin 5, (t0 (j.succAbove q) * s r - s0 (j.succAbove q) * t r)) := by
      simp_rw [congrFun hvec, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
               mul_comm (binaryLagrangeCoeffsSix s0 t0 j _) (c r : F), mul_assoc,
               ← Finset.mul_sum, binaryLagrangeCoeffsSix_sum_normalRational]
    rw [← hsum_u]
    have hlhs :
        (∑ u : Fin 6, binaryLagrangeCoeffsSix s0 t0 j u * Matrix.mulVec Ginv (w r) u) =
        ∑ l : Fin 6, (c0 l : F) *
          (∑ u : Fin 6, binaryLagrangeCoeffsSix s0 t0 j u * normalRationalHomPoint 6 (s0 l) (t0 l) u) * w r l := by
      simp only [Matrix.mulVec, dotProduct, hg_inv_col, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hlhs, Finset.sum_eq_single j]
    · rw [binaryLagrangeCoeffsSix_sum_normalRational]
    · intro l _ hlj
      rw [binaryLagrangeCoeffsSix_sum_normalRational]
      have hprod0 : (∏ p : Fin 6, (t0 p * s0 l - s0 p * t0 l)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ l) ?_; ring
      rw [Fin.prod_univ_succAbove (fun p => t0 p * s0 l - s0 p * t0 l) j] at hprod0
      have hjl_nz : t0 j * s0 l - s0 j * t0 l ≠ 0 := by
        refine hnot_prop j ⟨l.1, by omega⟩ ⟨l, hlj, ?_⟩
        rw [hbasis l]; simp
      have hrest0 := (mul_eq_zero.mp hprod0).resolve_left hjl_nz
      rw [hrest0, mul_zero, zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  let D : Fin 6 → F := fun j =>
    (c0 j : F) * (∏ q : Fin 5, (t0 (j.succAbove q) * s0 j - s0 (j.succAbove q) * t0 j))
  let Pi_fn : Fin m → F := fun r =>
    (c r : F) * (∏ p : Fin 6, (t0 p * s r - s0 p * t r))
  have hrank2 : ∀ (r : Fin m), (∀ j : Fin 6, w r j ≠ 0) → ∀ j : Fin 6,
      Pi_fn r * (w r j)⁻¹ = s r * (D j * t0 j) - t r * (D j * s0 j) := by
    intro r hr_nz j
    have hrel := hlag_rel r j
    have hprod_split : Pi_fn r =
        (t0 j * s r - s0 j * t r) * ((c r : F) * ∏ q : Fin 5, (t0 (j.succAbove q) * s r - s0 (j.succAbove q) * t r)) := by
      dsimp [Pi_fn]
      rw [Fin.prod_univ_succAbove (fun p => t0 p * s r - s0 p * t r) j]; ring
    rw [hprod_split, ← hrel]
    have hw_inv : w r j * (w r j)⁻¹ = 1 := mul_inv_cancel₀ (hr_nz j)
    calc (t0 j * s r - s0 j * t r) * (D j * w r j) * (w r j)⁻¹
        = (t0 j * s r - s0 j * t r) * D j * (w r j * (w r j)⁻¹) := by ring
      _ = s r * (D j * t0 j) - t r * (D j * s0 j) := by rw [hw_inv]; ring
  have hPi_nz : ∀ (r : Fin m), (∀ j : Fin 6, w r j ≠ 0) → Pi_fn r ≠ 0 := by
    intro r hr_nz
    dsimp [Pi_fn]
    refine mul_ne_zero (Units.ne_zero (c r)) (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    let j' : Fin 6 := if j = 0 then 1 else 0
    have hjj' : j' ≠ j := by dsimp [j']; fin_cases j <;> decide
    exact hnot_prop j r ⟨j', hjj', hr_nz j'⟩
  intro y1 y2 y3
  let det_y := y1 j₁ * (y2 j₂ * y3 j₃ - y2 j₃ * y3 j₂) -
               y1 j₂ * (y2 j₁ * y3 j₃ - y2 j₃ * y3 j₁) +
               y1 j₃ * (y2 j₁ * y3 j₂ - y2 j₂ * y3 j₁)
  change det_y = 0
  have hscaled : (Pi_fn r₁ * Pi_fn r₂ * Pi_fn r₃) * det_y = 0 := by
    calc (Pi_fn r₁ * Pi_fn r₂ * Pi_fn r₃) * det_y
        = (Pi_fn r₁ * y1 j₁) * ((Pi_fn r₂ * y2 j₂) * (Pi_fn r₃ * y3 j₃) - (Pi_fn r₂ * y2 j₃) * (Pi_fn r₃ * y3 j₂)) -
          (Pi_fn r₁ * y1 j₂) * ((Pi_fn r₂ * y2 j₁) * (Pi_fn r₃ * y3 j₃) - (Pi_fn r₂ * y2 j₃) * (Pi_fn r₃ * y3 j₁)) +
          (Pi_fn r₁ * y1 j₃) * ((Pi_fn r₂ * y2 j₁) * (Pi_fn r₃ * y3 j₂) - (Pi_fn r₂ * y2 j₂) * (Pi_fn r₃ * y3 j₁)) := by
            dsimp [det_y]; ring
      _ = 0 := by
          dsimp [y1, y2, y3]
          rw [hrank2 r₁ hnz1 j₁, hrank2 r₁ hnz1 j₂, hrank2 r₁ hnz1 j₃,
              hrank2 r₂ hnz2 j₁, hrank2 r₂ hnz2 j₂, hrank2 r₂ hnz2 j₃,
              hrank2 r₃ hnz3 j₁, hrank2 r₃ hnz3 j₂, hrank2 r₃ hnz3 j₃]
          ring
  exact (mul_eq_zero.mp hscaled).resolve_left
    (mul_ne_zero (mul_ne_zero (hPi_nz r₁ hnz1) (hPi_nz r₂ hnz2)) (hPi_nz r₃ hnz3))

def fivefoldSquarefreeTriple (t : Fin 20) : Fin 6 × Fin 6 × Fin 6 :=
  match t.1 with
  | 0 => (0, 1, 2) | 1 => (0, 1, 3) | 2 => (0, 1, 4) | 3 => (0, 1, 5)
  | 4 => (0, 2, 3) | 5 => (0, 2, 4) | 6 => (0, 2, 5) | 7 => (0, 3, 4)
  | 8 => (0, 3, 5) | 9 => (0, 4, 5) | 10 => (1, 2, 3) | 11 => (1, 2, 4)
  | 12 => (1, 2, 5) | 13 => (1, 3, 4) | 14 => (1, 3, 5) | 15 => (1, 4, 5)
  | 16 => (2, 3, 4) | 17 => (2, 3, 5) | 18 => (2, 4, 5) | _ => (3, 4, 5)

noncomputable def fivefoldSquarefreeCoeffMap {F : Type*} [Field F] {m : ℕ}
    (w : Fin m → Fin 6 → F) :
    CubicHasseJetNullspace w →ₗ[F] (Fin 20 → F) where
  toFun P t :=
    let (a, b, c) := fivefoldSquarefreeTriple t
    P.1.coeff (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1)
  map_add' P Q := by ext t; exact coeff_add_apply P.1 Q.1 _
  map_smul' r P := by ext t; simp

lemma fivefoldSquarefreeCoeffMap_injective {F : Type*} [Field F] {m : ℕ} (hm : 6 ≤ m)
    {w : Fin m → Fin 6 → F} (hbasis : ∀ j : Fin 6, w ⟨j.1, by omega⟩ = Pi.single j 1) :
    Function.Injective (fivefoldSquarefreeCoeffMap w) := by
  intro P Q hPQ
  ext1
  apply MvPolynomial.ext
  intro d
  by_cases hvalid : (∑ l : Fin 6, d l = 3) ∧ (∀ l : Fin 6, d l ≤ 1)
  · rcases hvalid with ⟨hsum, hle⟩
    have hsum6 : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 3 := by simpa [Fin.sum_univ_six] using hsum
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
    have hex : ∃ t : Fin 20,
        let (a, b, c) := fivefoldSquarefreeTriple t
        Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 = d := by
      by_cases z0 : d 0 = 1
      · by_cases z1 : d 1 = 1
        · by_cases z2 : d 2 = 1
          · exact ⟨0, by ext i; fin_cases i <;> simp <;> omega⟩
          · by_cases z3 : d 3 = 1
            · exact ⟨1, by ext i; fin_cases i <;> simp <;> omega⟩
            · by_cases z4 : d 4 = 1
              · exact ⟨2, by ext i; fin_cases i <;> simp <;> omega⟩
              · exact ⟨3, by ext i; fin_cases i <;> simp <;> omega⟩
        · by_cases z2 : d 2 = 1
          · by_cases z3 : d 3 = 1
            · exact ⟨4, by ext i; fin_cases i <;> simp <;> omega⟩
            · by_cases z4 : d 4 = 1
              · exact ⟨5, by ext i; fin_cases i <;> simp <;> omega⟩
              · exact ⟨6, by ext i; fin_cases i <;> simp <;> omega⟩
          · by_cases z3 : d 3 = 1
            · by_cases z4 : d 4 = 1
              · exact ⟨7, by ext i; fin_cases i <;> simp <;> omega⟩
              · exact ⟨8, by ext i; fin_cases i <;> simp <;> omega⟩
            · exact ⟨9, by ext i; fin_cases i <;> simp <;> omega⟩
      · by_cases z1 : d 1 = 1
        · by_cases z2 : d 2 = 1
          · by_cases z3 : d 3 = 1
            · exact ⟨10, by ext i; fin_cases i <;> simp <;> omega⟩
            · by_cases z4 : d 4 = 1
              · exact ⟨11, by ext i; fin_cases i <;> simp <;> omega⟩
              · exact ⟨12, by ext i; fin_cases i <;> simp <;> omega⟩
          · by_cases z3 : d 3 = 1
            · by_cases z4 : d 4 = 1
              · exact ⟨13, by ext i; fin_cases i <;> simp <;> omega⟩
              · exact ⟨14, by ext i; fin_cases i <;> simp <;> omega⟩
            · exact ⟨15, by ext i; fin_cases i <;> simp <;> omega⟩
        · by_cases z2 : d 2 = 1
          · by_cases z3 : d 3 = 1
            · by_cases z4 : d 4 = 1
              · exact ⟨16, by ext i; fin_cases i <;> simp <;> omega⟩
              · exact ⟨17, by ext i; fin_cases i <;> simp <;> omega⟩
            · exact ⟨18, by ext i; fin_cases i <;> simp <;> omega⟩
          · exact ⟨19, by ext i; fin_cases i <;> simp <;> omega⟩
    rcases hex with ⟨t, ht⟩
    have hbt := congrFun hPQ t
    simpa only [fivefoldSquarefreeCoeffMap, LinearMap.coe_mk, AddHom.coe_mk, ht] using hbt
  · have hP0 : P.1.coeff d = 0 := by
      by_contra hne; exact hvalid (squarefree_of_basis_jet hm hbasis P.2 d (mem_support_iff.mpr hne))
    have hQ0 : Q.1.coeff d = 0 := by
      by_contra hne; exact hvalid (squarefree_of_basis_jet hm hbasis Q.2 d (mem_support_iff.mpr hne))
    rw [hP0, hQ0]

local instance fact_prime_nineteen : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- Explicit Simplex-Frame Veronese Cayley–Bacharach `9`-arc in `PG(5, ZMod 19)`. -/
def veroneseBaseNineArc (i : Fin 9) : Fin 6 → ZMod 19 :=
  match i.1 with
  | 0 => ![1, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0, 0, 0]
  | 2 => ![0, 0, 1, 0, 0, 0]
  | 3 => ![0, 0, 0, 1, 0, 0]
  | 4 => ![0, 0, 0, 0, 1, 0]
  | 5 => ![0, 0, 0, 0, 0, 1]
  | 6 => ![1, 1, 1, 1, 1, 1]
  | 7 => ![6, 10, 8, 1, 14, 16]
  | _ => ![5, 13, 3, 9, 15, 18]

private lemma veroneseBaseNineArc_tail_nz (t : Fin 3) (a : Fin 6) :
    veroneseBaseNineArc ⟨t.1 + 6, by omega⟩ a ≠ 0 := by
  fin_cases t <;> fin_cases a <;> decide

private lemma veroneseBaseNineArc_tail_pair_det_nz (s t : Fin 3) (hst : s ≠ t) (a b : Fin 6) (hab : a ≠ b) :
    veroneseBaseNineArc ⟨s.1 + 6, by omega⟩ a * veroneseBaseNineArc ⟨t.1 + 6, by omega⟩ b -
    veroneseBaseNineArc ⟨s.1 + 6, by omega⟩ b * veroneseBaseNineArc ⟨t.1 + 6, by omega⟩ a ≠ 0 := by
  decide +revert

private lemma veroneseBaseNineArc_tail_triple_det_nz (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    veroneseBaseNineArc 6 a * (veroneseBaseNineArc 7 b * veroneseBaseNineArc 8 c - veroneseBaseNineArc 7 c * veroneseBaseNineArc 8 b) -
    veroneseBaseNineArc 6 b * (veroneseBaseNineArc 7 a * veroneseBaseNineArc 8 c - veroneseBaseNineArc 7 c * veroneseBaseNineArc 8 a) +
    veroneseBaseNineArc 6 c * (veroneseBaseNineArc 7 a * veroneseBaseNineArc 8 b - veroneseBaseNineArc 7 b * veroneseBaseNineArc 8 a) ≠ 0 := by
  decide +revert

theorem isProjectiveArc_veroneseBaseNineArc : IsProjectiveArc veroneseBaseNineArc := by
  classical
  intro ι
  let M : Matrix (Fin 6) (Fin 6) (ZMod 19) := fun r c => veroneseBaseNineArc (ι r) c
  change IsUnit M.det
  rw [isUnit_iff_ne_zero]
  intro hdet0
  rcases (matrix_det_eq_zero_iff_exists_mulVec M).mp hdet0 with ⟨x, hx_nz, hMx⟩
  have hdot_ι : ∀ r : Fin 6, dotProduct (veroneseBaseNineArc (ι r)) x = 0 := fun r => congrFun hMx r
  let S : Finset (Fin 9) := Finset.univ.filter fun i => dotProduct (veroneseBaseNineArc i) x = 0
  have hS_ge6 : 6 ≤ S.card := by
    have himg : Finset.univ.image ι ⊆ S := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdot_ι r⟩
    have hcard6 : (Finset.univ.image ι).card = 6 := by
      rw [Finset.card_image_of_injective _ ι.injective]; decide
    exact hcard6 ▸ Finset.card_le_card himg
  let embB : Fin 6 ↪ Fin 9 := ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let embT : Fin 3 ↪ Fin 9 := ⟨fun t => ⟨t.1 + 6, by omega⟩, fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)⟩
  let Z : Finset (Fin 6) := Finset.univ.filter fun j => x j = 0
  let N : Finset (Fin 6) := Finset.univ.filter fun j => x j ≠ 0
  let T0 : Finset (Fin 3) := Finset.univ.filter fun t => dotProduct (veroneseBaseNineArc (embT t)) x = 0
  have hbasis_dot : ∀ j : Fin 6, dotProduct (veroneseBaseNineArc (embB j)) x = x j := by
    intro j
    change dotProduct (veroneseBaseNineArc ⟨j.1, by omega⟩) x = x j
    fin_cases j <;> simp [veroneseBaseNineArc, dotProduct, Fin.sum_univ_six]
  have hS_split : S.card = Z.card + T0.card := by
    have hunion : S = Z.map embB ∪ T0.map embT := by
      ext i
      simp only [S, Z, T0, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hdot
        by_cases hi6 : i.1 < 6
        · left
          refine ⟨⟨i.1, hi6⟩, ?_, Fin.ext rfl⟩
          have heq : embB ⟨i.1, hi6⟩ = i := Fin.ext rfl
          rw [← hbasis_dot ⟨i.1, hi6⟩, heq]; exact hdot
        · right
          have hlt3 : i.1 - 6 < 3 := by omega
          have heq : embT ⟨i.1 - 6, hlt3⟩ = i := Fin.ext (show (i.1 - 6) + 6 = i.1 by omega)
          refine ⟨⟨i.1 - 6, hlt3⟩, ?_, heq⟩
          rw [heq]; exact hdot
      · rintro (⟨j, hxj, rfl⟩ | ⟨t, hxt, rfl⟩)
        · rw [hbasis_dot j]; exact hxj
        · exact hxt
    have hdisj : Disjoint (Z.map embB) (T0.map embT) := by
      rw [Finset.disjoint_left]
      intro i hiB hiT
      rcases Finset.mem_map.mp hiB with ⟨j, _, rfl⟩
      rcases Finset.mem_map.mp hiT with ⟨t, _, heq⟩
      have : t.1 + 6 = j.1 := congrArg Fin.val heq
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hZN : Z.card + N.card = 6 := by
    have hdisjZN : Disjoint Z N := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunionZN : Z ∪ N = Finset.univ := by
      ext j; simp only [Z, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => em (x j = 0)⟩
    rw [← Finset.card_union_of_disjoint hdisjZN, hunionZN]
    decide
  have hT_le3 : T0.card ≤ 3 := by
    have := Finset.card_le_univ T0; simpa using this
  have hN_pos : 1 ≤ N.card := by
    rw [Finset.one_le_card]
    have hex : ∃ j : Fin 6, x j ≠ 0 := by
      by_contra hno
      apply hx_nz; funext j; by_contra hnz; exact hno ⟨j, hnz⟩
    rcases hex with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hN_le_T : N.card ≤ T0.card := by omega
  have hN_le3 : N.card ≤ 3 := by omega
  have hsum_N : ∀ t : Fin 3, dotProduct (veroneseBaseNineArc (embT t)) x = ∑ j ∈ N, veroneseBaseNineArc (embT t) j * x j := by
    intro t
    dsimp [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ N)]
    intro j _ hjN
    have hxj0 : x j = 0 := by
      by_contra hnz; exact hjN (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩)
    rw [hxj0, mul_zero]
  rcases (by omega : N.card = 1 ∨ N.card = 2 ∨ N.card = 3) with h1 | h2 | h3
  · rcases Finset.card_eq_one.mp h1 with ⟨a, haN⟩
    have ha_mem : a ∈ N := by rw [haN]; exact Finset.mem_singleton_self a
    have hxa_nz : x a ≠ 0 := (Finset.mem_filter.mp ha_mem).2
    have hT_pos : T0.Nonempty := Finset.card_pos.mp (by omega)
    rcases hT_pos with ⟨t, ht⟩
    have hdt : dotProduct (veroneseBaseNineArc (embT t)) x = 0 := (Finset.mem_filter.mp ht).2
    rw [hsum_N t, haN, Finset.sum_singleton] at hdt
    exact mul_ne_zero (veroneseBaseNineArc_tail_nz t a) hxa_nz hdt
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, haN⟩
    have hb_mem : b ∈ N := by rw [haN]; simp
    have hxb_nz : x b ≠ 0 := (Finset.mem_filter.mp hb_mem).2
    have hT_gt1 : 1 < T0.card := by omega
    rcases Finset.one_lt_card.mp hT_gt1 with ⟨s, hs, t, ht, hst⟩
    have hds : dotProduct (veroneseBaseNineArc (embT s)) x = 0 := (Finset.mem_filter.mp hs).2
    have hdt : dotProduct (veroneseBaseNineArc (embT t)) x = 0 := (Finset.mem_filter.mp ht).2
    rw [hsum_N s, haN, Finset.sum_pair hab] at hds
    rw [hsum_N t, haN, Finset.sum_pair hab] at hdt
    have hdet2 : (veroneseBaseNineArc (embT s) a * veroneseBaseNineArc (embT t) b - veroneseBaseNineArc (embT s) b * veroneseBaseNineArc (embT t) a) * x b = 0 := by
      calc (veroneseBaseNineArc (embT s) a * veroneseBaseNineArc (embT t) b - veroneseBaseNineArc (embT s) b * veroneseBaseNineArc (embT t) a) * x b
          = veroneseBaseNineArc (embT s) a * (veroneseBaseNineArc (embT t) a * x a + veroneseBaseNineArc (embT t) b * x b) -
            veroneseBaseNineArc (embT t) a * (veroneseBaseNineArc (embT s) a * x a + veroneseBaseNineArc (embT s) b * x b) := by ring
        _ = 0 := by rw [hds, hdt]; ring
    exact mul_ne_zero (veroneseBaseNineArc_tail_pair_det_nz s t hst a b hab) hxb_nz hdet2
  · rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, hab, hac, hbc, haN⟩
    have hc_mem : c ∈ N := by rw [haN]; simp
    have hxc_nz : x c ≠ 0 := (Finset.mem_filter.mp hc_mem).2
    have hT_all : T0 = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ T0) (by simpa using (by omega : 3 ≤ T0.card))
    have h0T : (0 : Fin 3) ∈ T0 := by rw [hT_all]; exact Finset.mem_univ 0
    have h1T : (1 : Fin 3) ∈ T0 := by rw [hT_all]; exact Finset.mem_univ 1
    have h2T : (2 : Fin 3) ∈ T0 := by rw [hT_all]; exact Finset.mem_univ 2
    have hd6 : dotProduct (veroneseBaseNineArc (embT 0)) x = 0 := (Finset.mem_filter.mp h0T).2
    have hd7 : dotProduct (veroneseBaseNineArc (embT 1)) x = 0 := (Finset.mem_filter.mp h1T).2
    have hd8 : dotProduct (veroneseBaseNineArc (embT 2)) x = 0 := (Finset.mem_filter.mp h2T).2
    have hnot_ab : a ∉ ({b, c} : Finset (Fin 6)) := by simp [hab, hac]
    rw [hsum_N 0, haN, Finset.sum_insert hnot_ab, Finset.sum_pair hbc] at hd6
    rw [hsum_N 1, haN, Finset.sum_insert hnot_ab, Finset.sum_pair hbc] at hd7
    rw [hsum_N 2, haN, Finset.sum_insert hnot_ab, Finset.sum_pair hbc] at hd8
    have he0 : embT 0 = 6 := rfl; have he1 : embT 1 = 7 := rfl; have he2 : embT 2 = 8 := rfl
    rw [he0] at hd6; rw [he1] at hd7; rw [he2] at hd8
    have hdet3 :
        (veroneseBaseNineArc 6 a * (veroneseBaseNineArc 7 b * veroneseBaseNineArc 8 c - veroneseBaseNineArc 7 c * veroneseBaseNineArc 8 b) -
         veroneseBaseNineArc 6 b * (veroneseBaseNineArc 7 a * veroneseBaseNineArc 8 c - veroneseBaseNineArc 7 c * veroneseBaseNineArc 8 a) +
         veroneseBaseNineArc 6 c * (veroneseBaseNineArc 7 a * veroneseBaseNineArc 8 b - veroneseBaseNineArc 7 b * veroneseBaseNineArc 8 a)) * x c = 0 := by
      calc _ = (veroneseBaseNineArc 7 a * veroneseBaseNineArc 8 b - veroneseBaseNineArc 8 a * veroneseBaseNineArc 7 b) *
                 (veroneseBaseNineArc 6 a * x a + (veroneseBaseNineArc 6 b * x b + veroneseBaseNineArc 6 c * x c)) -
               (veroneseBaseNineArc 6 a * veroneseBaseNineArc 8 b - veroneseBaseNineArc 8 a * veroneseBaseNineArc 6 b) *
                 (veroneseBaseNineArc 7 a * x a + (veroneseBaseNineArc 7 b * x b + veroneseBaseNineArc 7 c * x c)) +
               (veroneseBaseNineArc 6 a * veroneseBaseNineArc 7 b - veroneseBaseNineArc 7 a * veroneseBaseNineArc 6 b) *
                 (veroneseBaseNineArc 8 a * x a + (veroneseBaseNineArc 8 b * x b + veroneseBaseNineArc 8 c * x c)) := by ring
        _ = 0 := by rw [hd6, hd7, hd8]; ring
    exact mul_ne_zero (veroneseBaseNineArc_tail_triple_det_nz a b c hab hac hbc) hxc_nz hdet3

noncomputable def veroneseBaseCubicOmitFifth : MvPolynomial (Fin 6) (ZMod 19) :=
  C 5 * X 0 * X 1 * X 2 + C 14 * X 0 * X 1 * X 3 + C 10 * X 0 * X 1 * X 4 + C 10 * X 0 * X 1 * X 5 +
  C 7 * X 0 * X 2 * X 3 + C 13 * X 0 * X 2 * X 4 + C 14 * X 0 * X 2 * X 5 + C 5 * X 0 * X 3 * X 4 +
  C 13 * X 0 * X 3 * X 5 + C 4 * X 0 * X 4 * X 5 + C 14 * X 1 * X 2 * X 3 + C 11 * X 1 * X 2 * X 4 +
  C 11 * X 1 * X 2 * X 5 + C 15 * X 1 * X 3 * X 4 + C 7 * X 1 * X 3 * X 5 + C 17 * X 1 * X 4 * X 5 +
  C 1 * X 2 * X 3 * X 4

noncomputable def veroneseBaseCubicOmitFourth : MvPolynomial (Fin 6) (ZMod 19) :=
  C 16 * X 0 * X 1 * X 2 + C 2 * X 0 * X 1 * X 3 + C 9 * X 0 * X 1 * X 4 + C 12 * X 0 * X 1 * X 5 +
  C 1 * X 0 * X 2 * X 3 + C 12 * X 0 * X 2 * X 4 + C 2 * X 0 * X 2 * X 5 + C 6 * X 0 * X 3 * X 4 +
  C 10 * X 0 * X 3 * X 5 + C 6 * X 0 * X 4 * X 5 + C 7 * X 1 * X 2 * X 4 + C 18 * X 1 * X 2 * X 5 +
  C 4 * X 1 * X 3 * X 4 + C 14 * X 1 * X 3 * X 5 + C 13 * X 1 * X 4 * X 5 + C 1 * X 2 * X 3 * X 5

noncomputable def veroneseBaseCubicOmitThird : MvPolynomial (Fin 6) (ZMod 19) :=
  C 8 * X 0 * X 1 * X 2 + C 13 * X 0 * X 1 * X 4 + C 18 * X 0 * X 1 * X 5 + C 5 * X 0 * X 2 * X 3 +
  C 9 * X 0 * X 2 * X 4 + C 9 * X 0 * X 2 * X 5 + C 9 * X 0 * X 3 * X 4 + C 11 * X 0 * X 3 * X 5 +
  C 13 * X 0 * X 4 * X 5 + C 4 * X 1 * X 2 * X 3 + C 16 * X 1 * X 2 * X 4 + C 5 * X 1 * X 2 * X 5 +
  C 12 * X 1 * X 3 * X 4 + C 16 * X 1 * X 3 * X 5 + C 3 * X 1 * X 4 * X 5 + C 1 * X 2 * X 4 * X 5

noncomputable def veroneseBaseCubicOmitSecond : MvPolynomial (Fin 6) (ZMod 19) :=
  C 14 * X 0 * X 1 * X 2 + C 16 * X 0 * X 1 * X 3 + C 10 * X 0 * X 1 * X 4 + C 18 * X 0 * X 1 * X 5 +
  C 3 * X 0 * X 2 * X 3 + C 5 * X 0 * X 2 * X 4 + C 18 * X 0 * X 3 * X 4 + C 13 * X 0 * X 3 * X 5 +
  C 17 * X 0 * X 4 * X 5 + C 3 * X 1 * X 2 * X 3 + C 6 * X 1 * X 2 * X 4 + C 7 * X 1 * X 2 * X 5 +
  C 1 * X 1 * X 3 * X 4 + C 2 * X 1 * X 3 * X 5 + C 18 * X 1 * X 4 * X 5 + C 1 * X 3 * X 4 * X 5

private lemma veroneseBaseNineArc_basis : ∀ j : Fin 6, veroneseBaseNineArc ⟨j.1, by omega⟩ = Pi.single j 1 := by
  intro j; funext s; fin_cases j <;> fin_cases s <;> decide

private lemma veroneseBase_squarefreeCubic_mem_homog (a : ZMod 19) (i j l : Fin 6) :
    C a * X i * X j * X l ∈ homogeneousSubmodule (Fin 6) (ZMod 19) 3 := by
  rw [mem_homogeneousSubmodule]
  simpa using (((isHomogeneous_C (Fin 6) a).mul (isHomogeneous_X _ i)).mul
    (isHomogeneous_X _ j)).mul (isHomogeneous_X _ l)

private lemma veroneseBaseCubicOmitFifth_mem : veroneseBaseCubicOmitFifth ∈ CubicHasseJetNullspace veroneseBaseNineArc := by
  have hpd_all : ∀ (j : Fin 6) (i : Fin 9), eval (veroneseBaseNineArc i) (pderiv j veroneseBaseCubicOmitFifth) = 0 := by
    intro j
    fin_cases j <;>
    · simp only [veroneseBaseCubicOmitFifth, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X]
      intro i; fin_cases i <;> (simp [veroneseBaseNineArc]; try decide)
  refine ⟨?_, fun i => ⟨?_, fun j => hpd_all j i⟩⟩
  · unfold veroneseBaseCubicOmitFifth; repeat apply Submodule.add_mem
    all_goals exact veroneseBase_squarefreeCubic_mem_homog _ _ _ _
  · fin_cases i <;> (simp [veroneseBaseCubicOmitFifth, veroneseBaseNineArc]; try decide)

private lemma veroneseBaseCubicOmitFourth_mem : veroneseBaseCubicOmitFourth ∈ CubicHasseJetNullspace veroneseBaseNineArc := by
  have hpd_all : ∀ (j : Fin 6) (i : Fin 9), eval (veroneseBaseNineArc i) (pderiv j veroneseBaseCubicOmitFourth) = 0 := by
    intro j
    fin_cases j <;>
    · simp only [veroneseBaseCubicOmitFourth, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X]
      intro i; fin_cases i <;> (simp [veroneseBaseNineArc]; try decide)
  refine ⟨?_, fun i => ⟨?_, fun j => hpd_all j i⟩⟩
  · unfold veroneseBaseCubicOmitFourth; repeat apply Submodule.add_mem
    all_goals exact veroneseBase_squarefreeCubic_mem_homog _ _ _ _
  · fin_cases i <;> (simp [veroneseBaseCubicOmitFourth, veroneseBaseNineArc]; try decide)

private lemma veroneseBaseCubicOmitThird_mem : veroneseBaseCubicOmitThird ∈ CubicHasseJetNullspace veroneseBaseNineArc := by
  have hpd_all : ∀ (j : Fin 6) (i : Fin 9), eval (veroneseBaseNineArc i) (pderiv j veroneseBaseCubicOmitThird) = 0 := by
    intro j
    fin_cases j <;>
    · simp only [veroneseBaseCubicOmitThird, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X]
      intro i; fin_cases i <;> (simp [veroneseBaseNineArc]; try decide)
  refine ⟨?_, fun i => ⟨?_, fun j => hpd_all j i⟩⟩
  · unfold veroneseBaseCubicOmitThird; repeat apply Submodule.add_mem
    all_goals exact veroneseBase_squarefreeCubic_mem_homog _ _ _ _
  · fin_cases i <;> (simp [veroneseBaseCubicOmitThird, veroneseBaseNineArc]; try decide)

private lemma veroneseBaseCubicOmitSecond_mem : veroneseBaseCubicOmitSecond ∈ CubicHasseJetNullspace veroneseBaseNineArc := by
  have hpd_all : ∀ (j : Fin 6) (i : Fin 9), eval (veroneseBaseNineArc i) (pderiv j veroneseBaseCubicOmitSecond) = 0 := by
    intro j
    fin_cases j <;>
    · simp only [veroneseBaseCubicOmitSecond, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X]
      intro i; fin_cases i <;> (simp [veroneseBaseNineArc]; try decide)
  refine ⟨?_, fun i => ⟨?_, fun j => hpd_all j i⟩⟩
  · unfold veroneseBaseCubicOmitSecond; repeat apply Submodule.add_mem
    all_goals exact veroneseBase_squarefreeCubic_mem_homog _ _ _ _
  · fin_cases i <;> (simp [veroneseBaseCubicOmitSecond, veroneseBaseNineArc]; try decide)

theorem veroneseBaseNineArc_finrank_ge_four :
    4 ≤ Module.finrank (ZMod 19) (CubicHasseJetNullspace veroneseBaseNineArc) := by
  have hZero := veroneseBaseCubicOmitFifth_mem
  have hOne := veroneseBaseCubicOmitFourth_mem
  have hTwo := veroneseBaseCubicOmitThird_mem
  have hThree := veroneseBaseCubicOmitSecond_mem
  have hfin : Module.Finite (ZMod 19) (CubicHasseJetNullspace veroneseBaseNineArc) :=
    Module.Finite.of_injective (fivefoldSquarefreeCoeffMap veroneseBaseNineArc)
      (fivefoldSquarefreeCoeffMap_injective (by decide : 6 ≤ 9) veroneseBaseNineArc_basis)
  let B : Fin 4 → CubicHasseJetNullspace veroneseBaseNineArc :=
    ![⟨veroneseBaseCubicOmitFifth, hZero⟩, ⟨veroneseBaseCubicOmitFourth, hOne⟩,
      ⟨veroneseBaseCubicOmitThird, hTwo⟩, ⟨veroneseBaseCubicOmitSecond, hThree⟩]
  let ψ : (Fin 4 → ZMod 19) →ₗ[ZMod 19] CubicHasseJetNullspace veroneseBaseNineArc :=
    { toFun := fun f => f 0 • B 0 + f 1 • B 1 + f 2 • B 2 + f 3 • B 3
      map_add' := fun f g => by simp [add_smul]; abel
      map_smul' := fun r f => by simp [mul_smul, smul_add] }
  have hψInj : Function.Injective ψ := by
    intro f g hfg
    have hdiff : ((f 0 - g 0) • veroneseBaseCubicOmitFifth + (f 1 - g 1) • veroneseBaseCubicOmitFourth +
                  (f 2 - g 2) • veroneseBaseCubicOmitThird + (f 3 - g 3) • veroneseBaseCubicOmitSecond) = 0 := by
      have hsub : ψ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
      simpa [ψ, B, Subtype.ext_iff] using hsub
    funext r
    fin_cases r
    · have hc := congrArg (eval ![0, 0, 1, 1, 1, (0 : ZMod 19)]) hdiff
      simp only [smul_eq_C_mul, map_add, map_mul, eval_C, map_zero,
                 show eval ![0, 0, 1, 1, 1, (0 : ZMod 19)] veroneseBaseCubicOmitFifth = 1 by simp [veroneseBaseCubicOmitFifth],
                 show eval ![0, 0, 1, 1, 1, (0 : ZMod 19)] veroneseBaseCubicOmitFourth = 0 by simp [veroneseBaseCubicOmitFourth],
                 show eval ![0, 0, 1, 1, 1, (0 : ZMod 19)] veroneseBaseCubicOmitThird = 0 by simp [veroneseBaseCubicOmitThird],
                 show eval ![0, 0, 1, 1, 1, (0 : ZMod 19)] veroneseBaseCubicOmitSecond = 0 by simp [veroneseBaseCubicOmitSecond]] at hc
      simpa using sub_eq_zero.mp (by simpa using hc)
    · have hc := congrArg (eval ![0, 0, 1, 1, 0, (1 : ZMod 19)]) hdiff
      simp only [smul_eq_C_mul, map_add, map_mul, eval_C, map_zero,
                 show eval ![0, 0, 1, 1, 0, (1 : ZMod 19)] veroneseBaseCubicOmitFifth = 0 by simp [veroneseBaseCubicOmitFifth],
                 show eval ![0, 0, 1, 1, 0, (1 : ZMod 19)] veroneseBaseCubicOmitFourth = 1 by simp [veroneseBaseCubicOmitFourth],
                 show eval ![0, 0, 1, 1, 0, (1 : ZMod 19)] veroneseBaseCubicOmitThird = 0 by simp [veroneseBaseCubicOmitThird],
                 show eval ![0, 0, 1, 1, 0, (1 : ZMod 19)] veroneseBaseCubicOmitSecond = 0 by simp [veroneseBaseCubicOmitSecond]] at hc
      simpa using sub_eq_zero.mp (by simpa using hc)
    · have hc := congrArg (eval ![0, 0, 1, 0, 1, (1 : ZMod 19)]) hdiff
      simp only [smul_eq_C_mul, map_add, map_mul, eval_C, map_zero,
                 show eval ![0, 0, 1, 0, 1, (1 : ZMod 19)] veroneseBaseCubicOmitFifth = 0 by simp [veroneseBaseCubicOmitFifth],
                 show eval ![0, 0, 1, 0, 1, (1 : ZMod 19)] veroneseBaseCubicOmitFourth = 0 by simp [veroneseBaseCubicOmitFourth],
                 show eval ![0, 0, 1, 0, 1, (1 : ZMod 19)] veroneseBaseCubicOmitThird = 1 by simp [veroneseBaseCubicOmitThird],
                 show eval ![0, 0, 1, 0, 1, (1 : ZMod 19)] veroneseBaseCubicOmitSecond = 0 by simp [veroneseBaseCubicOmitSecond]] at hc
      simpa using sub_eq_zero.mp (by simpa using hc)
    · have hc := congrArg (eval ![0, 0, 0, 1, 1, (1 : ZMod 19)]) hdiff
      simp only [smul_eq_C_mul, map_add, map_mul, eval_C, map_zero,
                 show eval ![0, 0, 0, 1, 1, (1 : ZMod 19)] veroneseBaseCubicOmitFifth = 0 by simp [veroneseBaseCubicOmitFifth],
                 show eval ![0, 0, 0, 1, 1, (1 : ZMod 19)] veroneseBaseCubicOmitFourth = 0 by simp [veroneseBaseCubicOmitFourth],
                 show eval ![0, 0, 0, 1, 1, (1 : ZMod 19)] veroneseBaseCubicOmitThird = 0 by simp [veroneseBaseCubicOmitThird],
                 show eval ![0, 0, 0, 1, 1, (1 : ZMod 19)] veroneseBaseCubicOmitSecond = 1 by simp [veroneseBaseCubicOmitSecond]] at hc
      simpa using sub_eq_zero.mp (by simpa using hc)
  have hle := @finrank_le_of_injective_finite (ZMod 19) (Fin 4 → ZMod 19)
    (CubicHasseJetNullspace veroneseBaseNineArc) _ _ _ _ _ hfin ψ hψInj
  simpa [Module.finrank_fin_fun] using hle

theorem veroneseBaseNineArc_not_liesOnProjectiveNRC :
    ¬ LiesOnProjectiveNRC veroneseBaseNineArc := by
  intro hnrc
  have hdetZero := simplexFrame_fivefold_nrc_reciprocal_det_eq_zero (by decide : 6 ≤ 9) veroneseBaseNineArc_basis
    6 7 8 (veroneseBaseNineArc_tail_nz 0) (veroneseBaseNineArc_tail_nz 1) (veroneseBaseNineArc_tail_nz 2) 0 1 2 hnrc
  dsimp only [veroneseBaseNineArc] at hdetZero
  norm_num at hdetZero
  have hiSix : (6 : ZMod 19)⁻¹ = 16 := inv_eq_of_mul_eq_one_right (by decide)
  have hiTen : (10 : ZMod 19)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  have hiEight : (8 : ZMod 19)⁻¹ = 12 := inv_eq_of_mul_eq_one_right (by decide)
  have hiFive : (5 : ZMod 19)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have hiThirteen : (13 : ZMod 19)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
  have hiThree : (3 : ZMod 19)⁻¹ = 13 := inv_eq_of_mul_eq_one_right (by decide)
  rw [hiSix, hiTen, hiEight, hiFive, hiThirteen, hiThree] at hdetZero
  revert hdetZero
  decide

/-- Lower-bound witness for `veroneseBaseNineArc` at `m = 9` over `ZMod 19` (`4 ≤ finrank` and
`¬ LiesOnProjectiveNRC`); paired below with `cubicHasseJet_fivefold_finrank_le_four_of_nine_le` in
`exists_fivefold_nine_arc_finrank_eq_four_not_nrc` to certify exact nullity `finrank = 4` (refuting
the `m = 9` analogue of the NRC-rigidity converse `finrank = 4 → LiesOnProjectiveNRC v` while still
satisfying `finrank ≤ 4`). -/
theorem exists_fivefold_nine_arc_finrank_ge_four_not_nrc :
    ∃ v : Fin 9 → Fin 6 → ZMod 19,
      IsProjectiveArc v ∧
      4 ≤ Module.finrank (ZMod 19) (CubicHasseJetNullspace v) ∧
      ¬ LiesOnProjectiveNRC v :=
  ⟨veroneseBaseNineArc, isProjectiveArc_veroneseBaseNineArc,
    veroneseBaseNineArc_finrank_ge_four, veroneseBaseNineArc_not_liesOnProjectiveNRC⟩

/-- Projection of an `(m + 1)`-arc in `PG(5, F)` from index `5` (`e_5`) onto `PG(4, F)`. -/
def projectedArcFromFinalVertex {F : Type*} {m : ℕ} (v : Fin (m + 1) → Fin 6 → F) (h5 : 5 < m + 1) :
    Fin m → Fin 5 → F :=
  fun i j => v ((⟨5, h5⟩ : Fin (m + 1)).succAbove i) (Fin.castSucc j)

/-- `PG(5, F: → PG(4, F)` Projection-Kernel NRC Rigidity):
Over every field `F` with `(2 : F) ≠ 0`, for any projective `(m + 1)`-arc `v` (`m ≥ 8`) in `PG(5, F)`
normalized at `v 5 = e_5`, if `CubicHasseJetNullspace v` contains a nonzero cubic `P` in `ker(pderiv 5)`,
then the `e_5`-projected `m`-arc `projectedArcFromFinalVertex v` lies on a projective NRC in `PG(4, F)`. -/
theorem fivefold_finalDeriv_kernel_implies_projected_nrc {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {m : ℕ} (hm : 8 ≤ m) {v : Fin (m + 1) → Fin 6 → F} (hv : IsProjectiveArc v)
    (hv5 : v ⟨5, by omega⟩ = Pi.single 5 1)
    {P : MvPolynomial (Fin 6) F} (hP : P ∈ CubicHasseJetNullspace v)
    (hP_nz : P ≠ 0) (hpd5 : pderiv 5 P = 0) :
    LiesOnProjectiveNRC (projectedArcFromFinalVertex v (by omega)) := by
  classical
  let vbar := projectedArcFromFinalVertex v (by omega)
  have hvbar_arc : IsProjectiveArc vbar := by
    intro ι
    let M5 : Matrix (Fin 5) (Fin 5) F := fun r c => vbar (ι r) c
    change IsUnit M5.det
    rw [isUnit_iff_ne_zero]
    intro hdet0
    rcases (matrix_det_eq_zero_iff_exists_mulVec M5).mp hdet0 with ⟨x, hx_nz, hM5x⟩
    let c5 : Fin (m + 1) := ⟨5, by omega⟩
    let f6 : Fin 6 → Fin (m + 1) := fun r =>
      if hr : r.1 < 5 then c5.succAbove (ι ⟨r.1, hr⟩) else c5
    have hf6_inj : Function.Injective f6 := by
      intro a b hab
      dsimp [f6] at hab
      by_cases ha : a.1 < 5 <;> by_cases hb : b.1 < 5
      · simp only [ha, hb, ↓reduceDIte] at hab
        have h1 := ι.injective (Fin.succAbove_right_injective hab)
        exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h1)
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd hab (Fin.succAbove_ne c5 _)
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd hab.symm (Fin.succAbove_ne c5 _)
      · exact Fin.ext (by omega)
    let emb6 : Fin 6 ↪ Fin (m + 1) := ⟨f6, hf6_inj⟩
    let M6 : Matrix (Fin 6) (Fin 6) F := fun r c => v (emb6 r) c
    let x6 : Fin 6 → F := fun c => if hc : c.1 < 5 then x ⟨c.1, hc⟩ else 0
    have hx6_cast : ∀ j : Fin 5, x6 (Fin.castSucc j) = x j := fun j => by
      dsimp [x6]; simp [j.isLt]
    have hx6_nz : x6 ≠ 0 := by
      intro h0; apply hx_nz; funext j
      have := congrFun h0 (Fin.castSucc j)
      rw [hx6_cast j] at this; exact this
    have hM6x : Matrix.mulVec M6 x6 = 0 := by
      funext r
      change (∑ c : Fin 6, v (f6 r) c * x6 c) = 0
      rw [Fin.sum_univ_castSucc]
      have hx6_last : x6 (Fin.last 5) = 0 := by simp [x6, Fin.last]
      rw [hx6_last, mul_zero, add_zero]
      simp_rw [hx6_cast]
      by_cases hr : r.1 < 5
      · have hfr : f6 r = c5.succAbove (ι ⟨r.1, hr⟩) := by simp [f6, hr]
        rw [hfr]
        have hr5 := congrFun hM5x ⟨r.1, hr⟩
        simpa [M5, vbar, projectedArcFromFinalVertex, Matrix.mulVec, dotProduct] using hr5
      · have hfr : f6 r = c5 := by simp [f6, hr]
        rw [hfr, hv5]
        apply Finset.sum_eq_zero
        intro j _
        have hj5 : Fin.castSucc j ≠ (5 : Fin 6) := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [pi_single_one_ne hj5, zero_mul]
    have hdet6_0 : M6.det = 0 := (matrix_det_eq_zero_iff_exists_mulVec M6).mpr ⟨x6, hx6_nz, hM6x⟩
    exact (hv emb6).ne_zero hdet6_0
  -- Show every d ∈ P.support has d 5 = 0!
  have hPhom : P.IsHomogeneous 3 := (mem_homogeneousSubmodule 3 P).mp hP.1
  have hd5_zero : ∀ d ∈ P.support, d 5 = 0 := by
    intro d hd
    have hdeg : ∑ l : Fin 6, d l = 3 := by
      have hd' := hPhom (mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd'
    have hd5_le3 : d 5 ≤ 3 := by
      have := Finset.single_le_sum (fun l _ => Nat.zero_le (d l)) (Finset.mem_univ (5 : Fin 6))
      omega
    by_cases h0 : d 5 = 0
    · exact h0
    · exfalso
      by_cases h3 : d 5 = 3
      · have hdeq : d = Finsupp.single 5 3 := by
          have hsum_er : d 5 + ∑ l ∈ Finset.univ.erase 5, d l = 3 := by
            simpa [Finset.add_sum_erase _ _ (Finset.mem_univ (5 : Fin 6))] using hdeg
          have hall0 : ∀ l ∈ Finset.univ.erase 5, d l = 0 :=
            Finset.sum_eq_zero_iff.mp (by omega)
          ext l
          by_cases hl5 : l = 5
          · subst hl5; simp [h3]
          · simp [Ne.symm hl5, hall0 l (Finset.mem_erase.mpr ⟨hl5, Finset.mem_univ l⟩)]
        have hev5 : P.coeff (Finsupp.single 5 3) = 0 := by
          rw [← eval_single_one_of_isHomogeneous hPhom 5, ← hv5]
          exact (hP.2 ⟨5, by omega⟩).1
        exact (mem_support_iff.mp hd) (hdeq ▸ hev5)
      · -- d 5 ∈ {1, 2}! Write d = d' + Finsupp.single 5 1!
        let d' : Fin 6 →₀ ℕ := d - Finsupp.single 5 1
        have hd_split : d' + Finsupp.single 5 1 = d := by
          ext l
          by_cases hl5 : l = 5
          · subst hl5; simp [d']; omega
          · simp [d', Ne.symm hl5]
        have hcp : (pderiv 5 P).coeff d' = 0 := by rw [hpd5]; simp
        rw [coeff_pderiv, hd_split] at hcp
        have hd'5 : d' 5 = d 5 - 1 := by simp [d']
        have hfac_nz : ((d' 5 : ℕ) : F) + 1 ≠ 0 := by
          rcases (by omega : d 5 = 1 ∨ d 5 = 2) with h1 | h2d
          · rw [hd'5, h1]; norm_num
          · rw [hd'5, h2d]; norm_num; exact h2
        exact (mem_support_iff.mp hd) ((mul_eq_zero.mp hcp).resolve_right hfac_nz)
  -- Project P to R ∈ MvPolynomial (Fin 5) F!
  let π : MvPolynomial (Fin 6) F →ₐ[F] MvPolynomial (Fin 5) F :=
    aeval (fun l : Fin 6 => if hl : l.1 < 5 then X ⟨l.1, hl⟩ else 0)
  let R : MvPolynomial (Fin 5) F := π P
  have hlift : rename Fin.castSucc R = P := by
    have hP_sum : P = ∑ d ∈ P.support, monomial d (P.coeff d) := P.as_sum
    have hR_sum : R = ∑ d ∈ P.support, π (monomial d (P.coeff d)) := by
      dsimp only [R]; conv_lhs => rw [hP_sum]; rw [map_sum]
    rw [hR_sum, map_sum]
    conv_rhs => rw [hP_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd5 := hd5_zero d hd
    have hcomp : ((rename Fin.castSucc).comp π) (monomial d (P.coeff d)) = monomial d (P.coeff d) := by
      rw [AlgHom.comp_apply]
      simp only [π, aeval_monomial, map_mul, AlgHom.commutes,
                 Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      have hprod_eq : (∏ i : Fin 6, (rename Fin.castSucc) ((if hi : i.1 < 5 then X ⟨i.1, hi⟩ else (0 : MvPolynomial (Fin 5) F)) ^ d i)) =
          ∏ i : Fin 6, (X i : MvPolynomial (Fin 6) F) ^ d i := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i.1 < 5
        · simp only [hi, ↓reduceDIte, map_pow, rename_X]
          have hci : Fin.castSucc (⟨i.1, hi⟩ : Fin 5) = i := Fin.ext rfl
          rw [hci]
        · have hi5 : i = 5 := Fin.ext (by omega)
          subst hi5; simp [hd5]
      rw [hprod_eq]
      have hid := aeval_X_left_apply (monomial d (P.coeff d))
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] at hid
      exact hid
    exact hcomp
  have hR_nz : R ≠ 0 := by
    intro h0; apply hP_nz; rw [← hlift, h0, map_zero]
  have hR_hom : R.IsHomogeneous 3 := by
    intro d5 hd5
    have hcoeff : R.coeff d5 = P.coeff (d5.mapDomain Fin.castSucc) := by
      rw [← hlift, coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective 5)]
    rw [hcoeff] at hd5
    have hdeg6 := hPhom hd5
    simp only [Finsupp.weight_apply] at hdeg6 ⊢
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp)] at hdeg6
    exact hdeg6
  have hR_mem : R ∈ CubicHasseJetNullspace vbar := by
    refine ⟨(mem_homogeneousSubmodule 3 R).mpr hR_hom, fun i => ⟨?_, fun j => ?_⟩⟩
    · let idx := (⟨5, by omega⟩ : Fin (m + 1)).succAbove i
      have hev : eval (vbar i) R = eval (v idx) (rename Fin.castSucc R) := by
        rw [eval_rename]; rfl
      rw [hev, hlift]
      exact (hP.2 idx).1
    · let idx := (⟨5, by omega⟩ : Fin (m + 1)).succAbove i
      have hpd_ren : rename Fin.castSucc (pderiv j R) = pderiv (Fin.castSucc j) (rename Fin.castSucc R) := by
        simpa using (pderiv_rename (Fin.castSucc_injective 5) j R).symm
      have hev : eval (vbar i) (pderiv j R) = eval (v idx) (rename Fin.castSucc (pderiv j R)) := by
        rw [eval_rename]; rfl
      rw [hev, hpd_ren, hlift]
      exact (hP.2 idx).2 (Fin.castSucc j)
  apply (cubicHasseJet_fourfold_ne_bot_iff_nrc h2 hm hvbar_arc).mp
  intro hbot
  have hmem0 : R ∈ (⊥ : Submodule F _) := hbot ▸ hR_mem
  exact hR_nz ((Submodule.mem_bot F).mp hmem0)


/-! ### Characteristic-Free Fivefold (`PG(5, F)`) Catalecticant Nullity Lower & Upper Bounds -/

private lemma catalecticantMinor_fivefold_homog {F : Type*} [CommRing F] (a b c : ℕ)
    (ha : a + 2 < 6) (hb : b + 2 < 6) (hc : c + 2 < 6) :
    (catalecticantCubicMinor (R := F) a b c ha hb hc).IsHomogeneous 3 := by
  have hX : ∀ u : Fin 6, (X u : MvPolynomial (Fin 6) F).IsHomogeneous 1 := isHomogeneous_X F
  have hterm : ∀ u₁ u₂ u₃ : Fin 6,
      (X u₁ * X u₂ * X u₃ : MvPolynomial (Fin 6) F).IsHomogeneous 3 :=
    fun u₁ u₂ u₃ => ((hX u₁).mul (hX u₂)).mul (hX u₃)
  let ua0 : Fin 6 := ⟨a, by omega⟩
  let ua1 : Fin 6 := ⟨a + 1, by omega⟩
  let ua2 : Fin 6 := ⟨a + 2, ha⟩
  let ub0 : Fin 6 := ⟨b, by omega⟩
  let ub1 : Fin 6 := ⟨b + 1, by omega⟩
  let ub2 : Fin 6 := ⟨b + 2, hb⟩
  let uc0 : Fin 6 := ⟨c, by omega⟩
  let uc1 : Fin 6 := ⟨c + 1, by omega⟩
  let uc2 : Fin 6 := ⟨c + 2, hc⟩
  have heq : catalecticantCubicMinor (R := F) a b c ha hb hc =
      X ua0 * X ub1 * X uc2 - X ua0 * X uc1 * X ub2 -
      X ub0 * X ua1 * X uc2 + X ub0 * X uc1 * X ua2 +
      X uc0 * X ua1 * X ub2 - X uc0 * X ub1 * X ua2 := by
    dsimp [catalecticantCubicMinor, ua0, ua1, ua2, ub0, ub1, ub2, uc0, uc1, uc2]; ring
  rw [heq, ← mem_homogeneousSubmodule]
  repeat first | apply Submodule.sub_mem | apply Submodule.add_mem
  all_goals { rw [mem_homogeneousSubmodule]; exact hterm _ _ _ }

/-- Characteristic-free `PG(5, F)` NRC Catalecticant nullity lower bound (`4 ≤ finrank`):
Over every field `F` (including characteristic `2` and `3`), every projective `m`-arc (`6 ≤ m`)
lying on a normal rational curve in `PG(5, F)` satisfies
`4 ≤ Module.finrank F (CubicHasseJetNullspace v)`. -/
theorem cubicHasseJet_fivefold_nrc_finrank_ge_four {F : Type*} [Field F] {m : ℕ} (hm : 6 ≤ m)
    {v : Fin m → Fin 6 → F} (hv : IsProjectiveArc v) (hnrc : LiesOnProjectiveNRC v) :
    4 ≤ Module.finrank F (CubicHasseJetNullspace v) := by
  have hfin_v : Module.Finite F (CubicHasseJetNullspace v) := by
    let emb6 : Fin 6 ↪ Fin m :=
      ⟨fun r => ⟨r.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let M0 : Matrix (Fin 6) (Fin 6) F := fun r s => v (emb6 r) s
    have hM0T : IsUnit (M0ᵀ).det := by simpa [Matrix.det_transpose] using hv emb6
    let g0 : Matrix.GeneralLinearGroup (Fin 6) F :=
      ((Matrix.isUnit_iff_isUnit_det M0ᵀ).mpr hM0T).unit
    have hg0_coe : g0.1 = M0ᵀ := rfl
    let u := projTransform g0⁻¹ (fun _ => 1) v
    have hu_basis : ∀ j : Fin 6, u ⟨j.1, by omega⟩ = Pi.single j 1 := by
      intro j
      change (1 : F) • Matrix.mulVec (g0⁻¹).1 (v (emb6 j)) = Pi.single j 1
      rw [one_smul]
      have hvj : v (emb6 j) = Matrix.mulVec g0.1 (Pi.single j 1) := by
        funext s; rw [hg0_coe]
        change v (emb6 j) s = ∑ x : Fin 6, M0 x s * (Pi.single j (1 : F) : Fin 6 → F) x
        rw [Finset.sum_eq_single j]
        · simp [M0]
        · intro x _ hxj; rw [pi_single_one_ne hxj, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hvj, Matrix.mulVec_mulVec]
      have hinv : (g0⁻¹).1 * g0.1 = 1 := by simp
      rw [hinv, Matrix.one_mulVec]
    have hfin_u : Module.Finite F (CubicHasseJetNullspace u) :=
      Module.Finite.of_injective (fivefoldSquarefreeCoeffMap u) (fivefoldSquarefreeCoeffMap_injective hm hu_basis)
    exact Module.Finite.equiv (cubicHasseJetEquiv g0⁻¹ (fun _ => 1) v)
  rcases hnrc with ⟨g₀, c₀, s, t, _, hv_eq⟩
  have hv_tr : v = projTransform g₀ c₀ (fun i => normalRationalHomPoint 6 (s i) (t i)) := funext hv_eq
  let v_std : Fin m → Fin 6 → F := fun i => normalRationalHomPoint 6 (s i) (t i)
  have hfin_std : Module.Finite F (CubicHasseJetNullspace v_std) := by
    have hfin_tr : Module.Finite F (CubicHasseJetNullspace (projTransform g₀ c₀ v_std)) :=
      hv_tr ▸ hfin_v
    exact @Module.Finite.equiv F _ _ _ _ _ _ _ hfin_tr (cubicHasseJetEquiv g₀ c₀ v_std)
  rw [hv_tr, cubicHasseJetNullspace_finrank_projTransform g₀ c₀ v_std]
  let Ma : MvPolynomial (Fin 6) F := catalecticantCubicMinor 0 1 2 (by omega) (by omega) (by omega)
  let Mb : MvPolynomial (Fin 6) F := catalecticantCubicMinor 0 1 3 (by omega) (by omega) (by omega)
  let Mc : MvPolynomial (Fin 6) F := catalecticantCubicMinor 0 2 3 (by omega) (by omega) (by omega)
  let Md : MvPolynomial (Fin 6) F := catalecticantCubicMinor 1 2 3 (by omega) (by omega) (by omega)
  have hmem : ∀ (a b c : ℕ) (ha : a + 2 < 6) (hb : b + 2 < 6) (hc : c + 2 < 6),
      catalecticantCubicMinor (R := F) a b c ha hb hc ∈ CubicHasseJetNullspace v_std := by
    intro a b c ha hb hc
    refine ⟨(mem_homogeneousSubmodule 3 _).mpr (catalecticantMinor_fivefold_homog a b c ha hb hc),
      fun i => ⟨catalecticantCubicMinor_eval_normalRational_eq_zero a b c ha hb hc (s i) (t i),
                fun j => pderiv_catalecticantCubicMinor_eval_normalRational_eq_zero a b c ha hb hc j (s i) (t i)⟩⟩
  let B : Fin 4 → CubicHasseJetNullspace v_std :=
    ![⟨Ma, hmem 0 1 2 _ _ _⟩, ⟨Mb, hmem 0 1 3 _ _ _⟩, ⟨Mc, hmem 0 2 3 _ _ _⟩, ⟨Md, hmem 1 2 3 _ _ _⟩]
  let ψ : (Fin 4 → F) →ₗ[F] CubicHasseJetNullspace v_std :=
    { toFun := fun f => f 0 • B 0 + f 1 • B 1 + f 2 • B 2 + f 3 • B 3
      map_add' := fun f g => by
        apply Subtype.ext
        simp only [Pi.add_apply, add_smul, Submodule.coe_add]
        ring
      map_smul' := fun r f => by simp [mul_smul, smul_add] }
  have hψ_inj : Function.Injective ψ := by
    intro f g hfg
    have hdiff : (f 0 - g 0) • Ma + (f 1 - g 1) • Mb + (f 2 - g 2) • Mc + (f 3 - g 3) • Md = 0 := by
      have hsub : ψ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
      simpa [ψ, B, Subtype.ext_iff] using hsub
    funext r
    fin_cases r
    · change f 0 = g 0
      have hc := congrArg (eval (![0, 0, 1, 0, 0, 0] : Fin 6 → F)) hdiff
      simp [Ma, Mb, Mc, Md, catalecticantCubicMinor, smul_eq_C_mul] at hc
      linear_combination -hc
    · change f 1 = g 1
      have hc := congrArg (eval (![0, 1, 0, 0, 0, 1] : Fin 6 → F)) hdiff
      simp [Ma, Mb, Mc, Md, catalecticantCubicMinor, smul_eq_C_mul] at hc
      linear_combination -hc
    · change f 2 = g 2
      have hc := congrArg (eval (![1, 0, 0, 0, 1, 0] : Fin 6 → F)) hdiff
      simp [Ma, Mb, Mc, Md, catalecticantCubicMinor, smul_eq_C_mul] at hc
      linear_combination -hc
    · change f 3 = g 3
      have hc := congrArg (eval (![0, 0, 0, 1, 0, 0] : Fin 6 → F)) hdiff
      simp [Ma, Mb, Mc, Md, catalecticantCubicMinor, smul_eq_C_mul] at hc
      linear_combination -hc
  have hle := @finrank_le_of_injective_finite F (Fin 4 → F) (CubicHasseJetNullspace v_std) _ _ _ _ _ hfin_std ψ hψ_inj
  simpa [Module.finrank_fin_fun] using hle

private def sqfreeQuadFourBilin {F : Type*} [CommRing F]
    (qAB qAC qAD qBC qBD qCD : F) (u v : Fin 4 → F) : F :=
  qAB * (u 0 * v 1 + u 1 * v 0) + qAC * (u 0 * v 2 + u 2 * v 0) +
  qAD * (u 0 * v 3 + u 3 * v 0) + qBC * (u 1 * v 2 + u 2 * v 1) +
  qBD * (u 1 * v 3 + u 3 * v 1) + qCD * (u 2 * v 3 + u 3 * v 2)

private lemma sqfreeQuadFourBilin_symm {F : Type*} [CommRing F]
    (qAB qAC qAD qBC qBD qCD : F) (u v : Fin 4 → F) :
    sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD u v =
    sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD v u := by
  dsimp [sqfreeQuadFourBilin]; ring

private lemma sqfreeQuadFourBilin_add_left {F : Type*} [CommRing F]
    (qAB qAC qAD qBC qBD qCD : F) (u₁ u₂ v : Fin 4 → F) :
    sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD (u₁ + u₂) v =
    sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD u₁ v +
    sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD u₂ v := by
  dsimp [sqfreeQuadFourBilin]; ring

private lemma sqfreeQuadFourBilin_smul_left {F : Type*} [CommRing F]
    (qAB qAC qAD qBC qBD qCD : F) (c : F) (u v : Fin 4 → F) :
    sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD (c • u) v =
    c * sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD u v := by
  dsimp [sqfreeQuadFourBilin]; ring

private lemma sqfreeQuadFourBilin_sum_left {F : Type*} [CommRing F]
    (qAB qAC qAD qBC qBD qCD : F) (α : Fin 4 → F) (g : Fin 4 → Fin 4 → F) (v : Fin 4 → F) :
    sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD (fun j => ∑ r : Fin 4, α r * g r j) v =
    ∑ r : Fin 4, α r * sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD (g r) v := by
  have hfun : (fun j : Fin 4 => ∑ r : Fin 4, α r * g r j) =
      α 0 • g 0 + α 1 • g 1 + α 2 • g 2 + α 3 • g 3 := by
    funext j; simp [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, Fin.sum_univ_four]
  simp only [sqfreeQuadFourBilin_add_left, sqfreeQuadFourBilin_smul_left]

private def sqfreeQuadFourEval {F : Type*} [CommRing F]
    (qAB qAC qAD qBC qBD qCD : F) (u : Fin 4 → F) : F :=
  qAB * u 0 * u 1 + qAC * u 0 * u 2 + qAD * u 0 * u 3 +
  qBC * u 1 * u 2 + qBD * u 1 * u 3 + qCD * u 2 * u 3

private lemma sqfreeQuadFourEval_add {F : Type*} [CommRing F]
    (qAB qAC qAD qBC qBD qCD : F) (u v : Fin 4 → F) :
    sqfreeQuadFourEval qAB qAC qAD qBC qBD qCD (u + v) =
    sqfreeQuadFourEval qAB qAC qAD qBC qBD qCD u +
    sqfreeQuadFourEval qAB qAC qAD qBC qBD qCD v +
    sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD u v := by
  dsimp [sqfreeQuadFourEval, sqfreeQuadFourBilin]; ring

private lemma sqfreeQuadFourEval_smul {F : Type*} [CommRing F]
    (qAB qAC qAD qBC qBD qCD : F) (s : F) (u : Fin 4 → F) :
    sqfreeQuadFourEval qAB qAC qAD qBC qBD qCD (s • u) =
    s * s * sqfreeQuadFourEval qAB qAC qAD qBC qBD qCD u := by
  dsimp [sqfreeQuadFourEval]; ring

private lemma sqfreeQuadFourEval_single {F : Type*} [CommRing F]
    (qAB qAC qAD qBC qBD qCD : F) (a : Fin 4) :
    sqfreeQuadFourEval qAB qAC qAD qBC qBD qCD (Pi.single a 1) = 0 := by
  fin_cases a <;> simp [sqfreeQuadFourEval]

private lemma sqfreeQuadFourBilin_single_diag {F : Type*} [CommRing F]
    (qAB qAC qAD qBC qBD qCD : F) (a : Fin 4) :
    sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD (Pi.single a 1) (Pi.single a 1) = 0 := by
  fin_cases a <;> simp [sqfreeQuadFourBilin]

private lemma sqfreeQuadFourEval_spanThree_eq_zero {F : Type*} [CommRing F]
    (qAB qAC qAD qBC qBD qCD : F) (g : Fin 3 → Fin 4 → F)
    (hQ : ∀ r : Fin 3, sqfreeQuadFourEval qAB qAC qAD qBC qBD qCD (g r) = 0)
    (hB : ∀ s r : Fin 3, r ≠ s → sqfreeQuadFourBilin qAB qAC qAD qBC qBD qCD (g s) (g r) = 0)
    (γ : Fin 3 → F) :
    sqfreeQuadFourEval qAB qAC qAD qBC qBD qCD (γ 0 • g 0 + γ 1 • g 1 + γ 2 • g 2) = 0 := by
  rw [sqfreeQuadFourEval_add, sqfreeQuadFourEval_add]
  rw [sqfreeQuadFourBilin_add_left]
  simp only [sqfreeQuadFourEval_smul, sqfreeQuadFourBilin_smul_left]
  rw [sqfreeQuadFourBilin_symm _ _ _ _ _ _ (g 0) (γ 1 • g 1),
      sqfreeQuadFourBilin_symm _ _ _ _ _ _ (g 0) (γ 2 • g 2),
      sqfreeQuadFourBilin_symm _ _ _ _ _ _ (g 1) (γ 2 • g 2)]
  simp only [sqfreeQuadFourBilin_smul_left]
  rw [hQ 0, hQ 1, hQ 2,
      hB 1 0 (by decide), hB 2 0 (by decide), hB 2 1 (by decide)]
  ring

private noncomputable def fivefoldTripleFinsupp (t : Fin 20) : Fin 6 →₀ ℕ :=
  let (a, b, q) := fivefoldSquarefreeTriple t
  Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single q 1

private def fivefoldTripleMask (t : Fin 20) (u : Fin 6) : ℕ :=
  let (a, b, q) := fivefoldSquarefreeTriple t
  (if a = u then 1 else 0) + (if b = u then 1 else 0) + (if q = u then 1 else 0)

private lemma fivefoldTripleFinsupp_apply (t : Fin 20) (u : Fin 6) :
    fivefoldTripleFinsupp t u = fivefoldTripleMask t u := by
  dsimp [fivefoldTripleFinsupp, fivefoldTripleMask]
  simp [Finsupp.single_apply]

private lemma fivefoldTripleMask_injective :
    ∀ s t : Fin 20, (∀ u : Fin 6, fivefoldTripleMask s u = fivefoldTripleMask t u) → s = t := by
  decide

private lemma fivefoldTripleFinsupp_injective : Function.Injective fivefoldTripleFinsupp := by
  intro s t h
  apply fivefoldTripleMask_injective s t
  intro u
  rw [← fivefoldTripleFinsupp_apply, ← fivefoldTripleFinsupp_apply, h]

private lemma fivefoldTripleMask_valid :
    ∀ t : Fin 20, (∑ u : Fin 6, fivefoldTripleMask t u = 3) ∧ (∀ u : Fin 6, fivefoldTripleMask t u ≤ 1) := by
  decide

private noncomputable def twentyTermCubicSix {F : Type*} [CommRing F] (c : Fin 20 → F) :
    MvPolynomial (Fin 6) F :=
  ∑ t : Fin 20,
    let (a, b, q) := fivefoldSquarefreeTriple t
    C (c t) * X a * X b * X q

private lemma twentyTermCubicSix_eq {F : Type*} [Field F] {m : ℕ} (hm : 6 ≤ m)
    {w : Fin m → Fin 6 → F} (hbasis : ∀ j : Fin 6, w ⟨j.1, by omega⟩ = Pi.single j 1)
    (P : CubicHasseJetNullspace w) :
    P.1 = twentyTermCubicSix (fivefoldSquarefreeCoeffMap w P) := by
  set c := fivefoldSquarefreeCoeffMap w P
  have hsq := squarefree_of_basis_jet hm hbasis P.2
  apply MvPolynomial.ext
  intro d
  unfold twentyTermCubicSix
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ t : Fin 20,
      (let (a, b, q) := fivefoldSquarefreeTriple t; C (c t) * X a * X b * X q).coeff d =
      if fivefoldTripleFinsupp t = d then c t else 0 := by
    intro t
    exact coeff_C_mul_tripleVar (c t) (fivefoldSquarefreeTriple t).1 (fivefoldSquarefreeTriple t).2.1 (fivefoldSquarefreeTriple t).2.2 d
  simp_rw [hterm]
  by_cases hvalid : (∑ l : Fin 6, d l = 3) ∧ (∀ l : Fin 6, d l ≤ 1)
  · rcases hvalid with ⟨hsum, hle⟩
    have hsum6 : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 3 := by simpa [Fin.sum_univ_six] using hsum
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
    have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
    have hex : ∃ t : Fin 20, fivefoldTripleFinsupp t = d := by
      by_cases z0 : d 0 = 1
      · by_cases z1 : d 1 = 1
        · by_cases z2 : d 2 = 1
          · exact ⟨0, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
          · by_cases z3 : d 3 = 1
            · exact ⟨1, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
            · by_cases z4 : d 4 = 1
              · exact ⟨2, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
              · exact ⟨3, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
        · by_cases z2 : d 2 = 1
          · by_cases z3 : d 3 = 1
            · exact ⟨4, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
            · by_cases z4 : d 4 = 1
              · exact ⟨5, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
              · exact ⟨6, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
          · by_cases z3 : d 3 = 1
            · by_cases z4 : d 4 = 1
              · exact ⟨7, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
              · exact ⟨8, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
            · exact ⟨9, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
      · by_cases z1 : d 1 = 1
        · by_cases z2 : d 2 = 1
          · by_cases z3 : d 3 = 1
            · exact ⟨10, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
            · by_cases z4 : d 4 = 1
              · exact ⟨11, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
              · exact ⟨12, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
          · by_cases z3 : d 3 = 1
            · by_cases z4 : d 4 = 1
              · exact ⟨13, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
              · exact ⟨14, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
            · exact ⟨15, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
        · by_cases z2 : d 2 = 1
          · by_cases z3 : d 3 = 1
            · by_cases z4 : d 4 = 1
              · exact ⟨16, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
              · exact ⟨17, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
            · exact ⟨18, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
          · exact ⟨19, by ext i; fin_cases i <;> simp [fivefoldTripleFinsupp, fivefoldSquarefreeTriple] <;> omega⟩
    rcases hex with ⟨t₀, ht₀⟩
    rw [Finset.sum_eq_single t₀]
    · simp only [ht₀, ↓reduceIte]
      simpa only [c, fivefoldSquarefreeCoeffMap, LinearMap.coe_mk, AddHom.coe_mk, fivefoldTripleFinsupp] using
        congrArg P.1.coeff ht₀.symm
    · intro t _ hne
      have hne_d : fivefoldTripleFinsupp t ≠ d :=
        fun h => hne (fivefoldTripleFinsupp_injective (h.trans ht₀.symm))
      simp only [hne_d, ↓reduceIte]
    · intro hmem; exact absurd (Finset.mem_univ t₀) hmem
  · have hP0 : P.1.coeff d = 0 := by
      by_contra hne; exact hvalid (hsq d (mem_support_iff.mpr hne))
    rw [hP0]
    symm
    refine Finset.sum_eq_zero fun t _ => ?_
    have hne_d : fivefoldTripleFinsupp t ≠ d := by
      intro ht; subst ht
      exact hvalid (by simpa only [fivefoldTripleFinsupp_apply] using fivefoldTripleMask_valid t)
    simp only [hne_d, ↓reduceIte]

private noncomputable def sixteenTermCubicSix {F : Type*} [CommRing F] (c : Fin 20 → F) :
    MvPolynomial (Fin 6) F :=
  C (c 0) * X 0 * X 1 * X 2 + C (c 1) * X 0 * X 1 * X 3 +
  C (c 2) * X 0 * X 1 * X 4 + C (c 3) * X 0 * X 1 * X 5 +
  C (c 4) * X 0 * X 2 * X 3 + C (c 5) * X 0 * X 2 * X 4 +
  C (c 6) * X 0 * X 2 * X 5 + C (c 7) * X 0 * X 3 * X 4 +
  C (c 8) * X 0 * X 3 * X 5 + C (c 9) * X 0 * X 4 * X 5 +
  C (c 10) * X 1 * X 2 * X 3 + C (c 11) * X 1 * X 2 * X 4 +
  C (c 12) * X 1 * X 2 * X 5 + C (c 13) * X 1 * X 3 * X 4 +
  C (c 14) * X 1 * X 3 * X 5 + C (c 15) * X 1 * X 4 * X 5

private lemma twentyTermCubicSix_expand {F : Type*} [CommRing F] (c : Fin 20 → F) :
    twentyTermCubicSix c =
    sixteenTermCubicSix c +
    C (c 16) * X 2 * X 3 * X 4 + C (c 17) * X 2 * X 3 * X 5 +
    C (c 18) * X 2 * X 4 * X 5 + C (c 19) * X 3 * X 4 * X 5 := by
  unfold twentyTermCubicSix sixteenTermCubicSix
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

private lemma sixteenTermCubicSix_eq_of_trail_zero {F : Type*} [Field F] {m : ℕ} (hm : 6 ≤ m)
    {w : Fin m → Fin 6 → F} (hbasis : ∀ j : Fin 6, w ⟨j.1, by omega⟩ = Pi.single j 1)
    (P : CubicHasseJetNullspace w)
    (h16 : fivefoldSquarefreeCoeffMap w P 16 = 0) (h17 : fivefoldSquarefreeCoeffMap w P 17 = 0)
    (h18 : fivefoldSquarefreeCoeffMap w P 18 = 0) (h19 : fivefoldSquarefreeCoeffMap w P 19 = 0) :
    P.1 = sixteenTermCubicSix (fivefoldSquarefreeCoeffMap w P) := by
  rw [twentyTermCubicSix_eq hm hbasis P, twentyTermCubicSix_expand]
  rw [h16, h17, h18, h19]
  simp only [map_zero, zero_mul, add_zero]

private noncomputable def fivefoldTrailCoeffMap {F : Type*} [Field F] {m : ℕ}
    (w : Fin m → Fin 6 → F) : CubicHasseJetNullspace w →ₗ[F] (Fin 4 → F) where
  toFun P r :=
    match r.1 with
    | 0 => fivefoldSquarefreeCoeffMap w P 16
    | 1 => fivefoldSquarefreeCoeffMap w P 17
    | 2 => fivefoldSquarefreeCoeffMap w P 18
    | _ => fivefoldSquarefreeCoeffMap w P 19
  map_add' P Q := by ext r; fin_cases r <;> simp
  map_smul' r P := by ext s; fin_cases s <;> simp

private def fivefoldBasisAndTailIndex {m : ℕ} (hm : 9 ≤ m) (bIdx : Fin 4) (s : Fin 6) : Fin m :=
  match s.1 with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2 + bIdx.1, by omega⟩
  | 3 => ⟨6, by omega⟩
  | 4 => ⟨7, by omega⟩
  | _ => ⟨8, by omega⟩

private lemma fivefoldBasisAndTailIndex_injective {m : ℕ} (hm : 9 ≤ m) (bIdx : Fin 4) :
    Function.Injective (fivefoldBasisAndTailIndex hm bIdx) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  have hbLt : bIdx.1 < 4 := bIdx.isLt
  by_cases hEq : a.1 = b.1
  · exact Fin.ext hEq
  · unfold fivefoldBasisAndTailIndex at hv
    rcases (by omega : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 ∨ a.1 = 4 ∨ a.1 = 5) with
      ha | ha | ha | ha | ha | ha <;>
    rcases (by omega : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 ∨ b.1 = 4 ∨ b.1 = 5) with
      hb | hb | hb | hb | hb | hb <;>
    { rw [ha, hb] at hv
      simp only at hv
      omega }

private lemma fivefoldTrailCoeffMap_injective {F : Type*} [Field F] {m : ℕ} (hm : 9 ≤ m)
    {w : Fin m → Fin 6 → F} (hw : IsSimplexFrameArc (by omega : 7 ≤ m) w) :
    Function.Injective (fivefoldTrailCoeffMap w) := by
  let Φ := fivefoldTrailCoeffMap w
  intro Pfirst Psecond hΦeq
  set P := Pfirst - Psecond
  suffices hPZero : P = 0 from sub_eq_zero.mp hPZero
  have hΦZero : Φ P = 0 := by dsimp [P, Φ]; rw [map_sub, hΦeq, sub_self]
  have hcSixteen : fivefoldSquarefreeCoeffMap w P 16 = 0 := congrFun hΦZero 0
  have hcSeventeen : fivefoldSquarefreeCoeffMap w P 17 = 0 := congrFun hΦZero 1
  have hcEighteen : fivefoldSquarefreeCoeffMap w P 18 = 0 := congrFun hΦZero 2
  have hcNineteen : fivefoldSquarefreeCoeffMap w P 19 = 0 := congrFun hΦZero 3
  set c := fivefoldSquarefreeCoeffMap w P
  have hPeq : P.1 = sixteenTermCubicSix c :=
    sixteenTermCubicSix_eq_of_trail_zero (by omega) hw.basis_pts P
      hcSixteen hcSeventeen hcEighteen hcNineteen
  let tailThree : Fin 3 → Fin m := fun r => ⟨6 + r.1, by omega⟩
  let vtThree : Fin 3 → Fin 4 → F := fun r j => w (tailThree r) ⟨2 + j.1, by omega⟩
  have hdetTwoNz : ∀ r s : Fin 3, r ≠ s →
      w (tailThree r) 0 * w (tailThree s) 1 - w (tailThree r) 1 * w (tailThree s) 0 ≠ 0 := by
    intro r s hrs hZero
    let fSix : Fin 6 → Fin m := fun u =>
      if u = 0 then tailThree r else if u = 1 then tailThree s else ⟨u.1, by omega⟩
    have hfSix : Function.Injective fSix := by
      intro a b hab
      have hv := congrArg Fin.val hab
      have hrsVal : r.1 ≠ s.1 := fun h => hrs (Fin.ext h)
      by_cases haZero : a = 0
      · subst haZero
        by_cases hbZero : b = 0
        · exact hbZero.symm
        · by_cases hbOne : b = 1
          · subst hbOne; simp [fSix, tailThree] at hv; omega
          · have hbZeroVal : b.1 ≠ 0 := fun h => hbZero (Fin.ext h)
            have hbOneVal : b.1 ≠ 1 := fun h => hbOne (Fin.ext h)
            simp [fSix, tailThree, hbZero, hbOne] at hv; omega
      · have haZeroVal : a.1 ≠ 0 := fun h => haZero (Fin.ext h)
        by_cases haOne : a = 1
        · subst haOne
          by_cases hbZero : b = 0
          · subst hbZero; simp [fSix, tailThree] at hv; omega
          · by_cases hbOne : b = 1
            · exact hbOne.symm
            · have hbOneVal : b.1 ≠ 1 := fun h => hbOne (Fin.ext h)
              simp [fSix, tailThree, hbZero, hbOne] at hv; omega
        · have haOneVal : a.1 ≠ 1 := fun h => haOne (Fin.ext h)
          by_cases hbZero : b = 0
          · subst hbZero; simp [fSix, tailThree, haZero, haOne] at hv; omega
          · by_cases hbOne : b = 1
            · subst hbOne; simp [fSix, tailThree, haZero, haOne] at hv; omega
            · simp [fSix, tailThree, haZero, haOne, hbZero, hbOne] at hv
              exact Fin.ext hv
    let embSix : Fin 6 ↪ Fin m := ⟨fSix, hfSix⟩
    let MSix : Matrix (Fin 6) (Fin 6) F := fun u q => w (embSix u) q
    have hwrZero : w (tailThree r) 0 ≠ 0 := hw.coord_ne_zero (tailThree r) (by dsimp [tailThree]; omega) 0
    let xSix : Fin 6 → F := ![w (tailThree r) 1, -w (tailThree r) 0, 0, 0, 0, 0]
    have hxSixNz : xSix ≠ 0 := by
      intro hxZero; have := congrFun hxZero 1; simp [xSix] at this; exact hwrZero this
    have hMSix : Matrix.mulVec MSix xSix = 0 := by
      funext u; change (∑ q : Fin 6, w (fSix u) q * xSix q) = 0
      rw [Fin.sum_univ_six]
      fin_cases u
      · dsimp [fSix, xSix]; ring
      · dsimp [fSix, xSix]; linear_combination -hZero
      · have hbTwo := hw.basis_pts 2; dsimp at hbTwo; dsimp [fSix]; rw [hbTwo]; simp [xSix]
      · have hbThree := hw.basis_pts 3; dsimp at hbThree; dsimp [fSix]; rw [hbThree]; simp [xSix]
      · have hbFour := hw.basis_pts 4; dsimp at hbFour; dsimp [fSix]; rw [hbFour]; simp [xSix]
      · have hbFive := hw.basis_pts 5; dsimp at hbFive; dsimp [fSix]; rw [hbFive]; simp [xSix]
    exact (hw.arc embSix).ne_zero ((matrix_det_eq_zero_iff_exists_mulVec MSix).mpr ⟨xSix, hxSixNz, hMSix⟩)
  -- Step A: The linear form in c 0..3 vanishes on all three tail directions vtThree r
  let linVal : Fin 3 → F := fun r =>
    vtThree r 0 * c 0 + vtThree r 1 * c 1 + vtThree r 2 * c 2 + vtThree r 3 * c 3
  have hLinZero : ∀ r : Fin 3, linVal r = 0 := by
    intro r
    have hjet := P.2.2 (tailThree r)
    have hev := hjet.1; have hpZero := hjet.2 0; have hpOne := hjet.2 1
    rw [hPeq] at hev hpZero hpOne
    simp only [sixteenTermCubicSix, map_add, map_mul, eval_C, eval_X,
               Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X] at hev hpZero hpOne
    norm_num at hev hpZero hpOne
    have hrel : -(w (tailThree r) 0 * w (tailThree r) 1) * linVal r = 0 := by
      dsimp [linVal, vtThree]
      linear_combination hev - w (tailThree r) 0 * hpZero - w (tailThree r) 1 * hpOne
    have hnzZero : w (tailThree r) 0 ≠ 0 := hw.coord_ne_zero (tailThree r) (by dsimp [tailThree]; omega) 0
    have hnzOne : w (tailThree r) 1 ≠ 0 := hw.coord_ne_zero (tailThree r) (by dsimp [tailThree]; omega) 1
    exact (mul_eq_zero.mp hrel).resolve_left (neg_ne_zero.mpr (mul_ne_zero hnzZero hnzOne))
  -- Step B: Characteristic-free quadratic & bilinear vanishing on the 3-space span(vtThree 0, vtThree 1, vtThree 2)
  let Qfirst := sqfreeQuadFourEval (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  let Qsecond := sqfreeQuadFourEval (c 10) (c 11) (c 12) (c 13) (c 14) (c 15)
  let Bfirst := sqfreeQuadFourBilin (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)
  let Bsecond := sqfreeQuadFourBilin (c 10) (c 11) (c 12) (c 13) (c 14) (c 15)
  have hQvt : ∀ r : Fin 3, Qfirst (vtThree r) = 0 ∧ Qsecond (vtThree r) = 0 := by
    intro r
    have hjet := P.2.2 (tailThree r)
    have hpZero := hjet.2 0; have hpOne := hjet.2 1
    rw [hPeq] at hpZero hpOne
    simp only [sixteenTermCubicSix, map_add, map_mul, eval_C, eval_X,
               Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X] at hpZero hpOne
    norm_num at hpZero hpOne
    have hLr := hLinZero r
    dsimp [linVal, vtThree] at hLr
    refine ⟨?_, ?_⟩
    · dsimp [Qfirst, sqfreeQuadFourEval, vtThree]
      linear_combination hpZero - w (tailThree r) 1 * hLr
    · dsimp [Qsecond, sqfreeQuadFourEval, vtThree]
      linear_combination hpOne - w (tailThree r) 0 * hLr
  have hBlin : ∀ s r : Fin 3,
      w (tailThree r) 0 * Bfirst (vtThree s) (vtThree r) +
      w (tailThree r) 1 * Bsecond (vtThree s) (vtThree r) = 0 := by
    intro s r
    have hjet := P.2.2 (tailThree r)
    have hpTwo := hjet.2 2; have hpThree := hjet.2 3; have hpFour := hjet.2 4; have hpFive := hjet.2 5
    rw [hPeq] at hpTwo hpThree hpFour hpFive
    simp only [sixteenTermCubicSix, map_add, map_mul, eval_C, eval_X,
               Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X] at hpTwo hpThree hpFour hpFive
    norm_num at hpTwo hpThree hpFour hpFive
    have hLs := hLinZero s
    dsimp [linVal, vtThree] at hLs
    dsimp [Bfirst, Bsecond, sqfreeQuadFourBilin, vtThree]
    linear_combination w (tailThree s) 2 * hpTwo + w (tailThree s) 3 * hpThree +
                       w (tailThree s) 4 * hpFour + w (tailThree s) 5 * hpFive -
                       w (tailThree r) 0 * w (tailThree r) 1 * hLs
  have hBvt : ∀ s r : Fin 3, r ≠ s →
      Bfirst (vtThree s) (vtThree r) = 0 ∧ Bsecond (vtThree s) (vtThree r) = 0 := by
    intro s r hrs
    have hFirst := hBlin s r
    have hSecond := hBlin r s
    dsimp only [Bfirst, Bsecond] at hSecond
    rw [sqfreeQuadFourBilin_symm (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (vtThree r) (vtThree s),
        sqfreeQuadFourBilin_symm (c 10) (c 11) (c 12) (c 13) (c 14) (c 15) (vtThree r) (vtThree s)] at hSecond
    change w (tailThree s) 0 * Bfirst (vtThree s) (vtThree r) +
           w (tailThree s) 1 * Bsecond (vtThree s) (vtThree r) = 0 at hSecond
    have hd := hdetTwoNz r s hrs
    have hBsecondEq : (w (tailThree r) 0 * w (tailThree s) 1 - w (tailThree r) 1 * w (tailThree s) 0) *
        Bsecond (vtThree s) (vtThree r) = 0 := by
      linear_combination w (tailThree r) 0 * hSecond - w (tailThree s) 0 * hFirst
    have hBsecondZero := (mul_eq_zero.mp hBsecondEq).resolve_left hd
    have hBfirstEq : (w (tailThree r) 0 * w (tailThree s) 1 - w (tailThree r) 1 * w (tailThree s) 0) *
        Bfirst (vtThree s) (vtThree r) = 0 := by
      linear_combination w (tailThree s) 1 * hFirst - w (tailThree r) 1 * hSecond
    have hBfirstZero := (mul_eq_zero.mp hBfirstEq).resolve_left hd
    exact ⟨hBfirstZero, hBsecondZero⟩
  -- Step C: Every standard basis vector Pi.single bIdx 1 complements span(vtThree) to Fin 4 → F
  let MFour : Fin 4 → Matrix (Fin 4) (Fin 4) F := fun bIdx r =>
    match r.1 with
    | 0 => (Pi.single bIdx (1 : F) : Fin 4 → F)
    | 1 => vtThree 0
    | 2 => vtThree 1
    | _ => vtThree 2
  have hMFourDet : ∀ bIdx : Fin 4, (MFour bIdx).det ≠ 0 := by
    intro bIdx hdetZero
    rcases (matrix_det_eq_zero_iff_exists_mulVec (MFour bIdx)).mp hdetZero with ⟨x, hxNz, hMx⟩
    let fSix : Fin 6 → Fin m := fivefoldBasisAndTailIndex hm bIdx
    let embSix : Fin 6 ↪ Fin m := ⟨fSix, fivefoldBasisAndTailIndex_injective hm bIdx⟩
    let MSix : Matrix (Fin 6) (Fin 6) F := fun r s => w (embSix r) s
    let xSix : Fin 6 → F := fun s => if hs : s.1 < 2 then 0 else x ⟨s.1 - 2, by omega⟩
    have hxSixNz : xSix ≠ 0 := by
      intro hZero; apply hxNz; funext j
      have hval := congrFun hZero ⟨2 + j.1, by omega⟩
      have himp : 1 < 2 + j.1 → x j = 0 := by simpa [xSix] using hval
      exact himp (by omega)
    have hMSix : Matrix.mulVec MSix xSix = 0 := by
      funext r
      change (∑ s : Fin 6, w (fSix r) s * xSix s) = 0
      fin_cases r
      · change (∑ s : Fin 6, w ⟨0, by omega⟩ s * xSix s) = 0
        have hfr : w ⟨0, by omega⟩ = Pi.single 0 1 := hw.basis_pts 0
        rw [hfr, Fin.sum_univ_six]; simp [xSix]
      · change (∑ s : Fin 6, w ⟨1, by omega⟩ s * xSix s) = 0
        have hfr : w ⟨1, by omega⟩ = Pi.single 1 1 := hw.basis_pts 1
        rw [hfr, Fin.sum_univ_six]; simp [xSix]
      · change (∑ s : Fin 6, w ⟨2 + bIdx.1, by omega⟩ s * xSix s) = 0
        have hfr : w ⟨2 + bIdx.1, by omega⟩ = Pi.single ⟨2 + bIdx.1, by omega⟩ 1 :=
          hw.basis_pts ⟨2 + bIdx.1, by omega⟩
        rw [hfr, Finset.sum_eq_single (⟨2 + bIdx.1, by omega⟩ : Fin 6)]
        · have hRowZero := congrFun hMx 0
          change (∑ j : Fin 4, (Pi.single bIdx (1 : F) : Fin 4 → F) j * x j) = 0 at hRowZero
          rw [Finset.sum_eq_single bIdx (fun j _ hj => by rw [pi_single_one_ne hj, zero_mul])
              (fun hb => absurd (Finset.mem_univ bIdx) hb)] at hRowZero
          simp only [Pi.single_eq_same, one_mul] at hRowZero
          have hxSixAt : xSix ⟨2 + bIdx.1, by omega⟩ = x bIdx := by
            dsimp [xSix]
            have hnot : ¬ (2 + bIdx.1 < 2) := by omega
            simp [hnot]
          rw [Pi.single_eq_same, one_mul, hxSixAt, hRowZero]
        · intro s _ hsNe; rw [pi_single_one_ne hsNe, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · dsimp [fSix, fivefoldBasisAndTailIndex]; rw [Fin.sum_univ_six]
        have hRow := congrFun hMx 1
        change (∑ j : Fin 4, vtThree 0 j * x j) = 0 at hRow
        rw [Fin.sum_univ_four] at hRow; simpa [xSix, vtThree, tailThree] using hRow
      · dsimp [fSix, fivefoldBasisAndTailIndex]; rw [Fin.sum_univ_six]
        have hRow := congrFun hMx 2
        change (∑ j : Fin 4, vtThree 1 j * x j) = 0 at hRow
        rw [Fin.sum_univ_four] at hRow; simpa [xSix, vtThree, tailThree] using hRow
      · dsimp [fSix, fivefoldBasisAndTailIndex]; rw [Fin.sum_univ_six]
        have hRow := congrFun hMx 3
        change (∑ j : Fin 4, vtThree 2 j * x j) = 0 at hRow
        rw [Fin.sum_univ_four] at hRow; simpa [xSix, vtThree, tailThree] using hRow
    exact (hw.arc embSix).ne_zero ((matrix_det_eq_zero_iff_exists_mulVec MSix).mpr ⟨xSix, hxSixNz, hMSix⟩)
  have hMFourSurj : ∀ bIdx : Fin 4, Function.Surjective (Matrix.mulVecLin ((MFour bIdx)ᵀ)) := by
    intro bIdx
    have hinj : Function.Injective (Matrix.mulVecLin ((MFour bIdx)ᵀ)) := by
      intro x y hxy
      by_contra hne
      have hMTZero : ((MFour bIdx)ᵀ).det = 0 := (matrix_det_eq_zero_iff_exists_mulVec ((MFour bIdx)ᵀ)).mpr
        ⟨x - y, sub_ne_zero.mpr hne, by
          rw [Matrix.mulVec_sub]
          exact sub_eq_zero.mpr hxy⟩
      rw [Matrix.det_transpose] at hMTZero
      exact hMFourDet bIdx hMTZero
    have htop : LinearMap.range (Matrix.mulVecLin ((MFour bIdx)ᵀ)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (LinearMap.finrank_range_of_inj hinj)
    intro y
    exact LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)
  have hBbasis : ∀ bIdx aIdx : Fin 4, aIdx ≠ bIdx →
      Bfirst (Pi.single bIdx 1) (Pi.single aIdx 1) = 0 ∧
      Bsecond (Pi.single bIdx 1) (Pi.single aIdx 1) = 0 := by
    intro bIdx aIdx _hab
    rcases hMFourSurj bIdx (Pi.single aIdx 1) with ⟨β, hβ⟩
    let hVec : Fin 4 → F := β 1 • vtThree 0 + β 2 • vtThree 1 + β 3 • vtThree 2
    have hDecomp : (Pi.single aIdx (1 : F) : Fin 4 → F) =
        β 0 • (Pi.single bIdx (1 : F) : Fin 4 → F) + hVec := by
      funext j
      rw [← hβ]
      change (∑ r : Fin 4, MFour bIdx r j * β r) = _
      rw [Fin.sum_univ_four]
      change (Pi.single bIdx (1 : F) : Fin 4 → F) j * β 0 +
          vtThree 0 j * β 1 + vtThree 1 j * β 2 + vtThree 2 j * β 3 =
        β 0 * (Pi.single bIdx (1 : F) : Fin 4 → F) j +
          (β 1 * vtThree 0 j + β 2 * vtThree 1 j + β 3 * vtThree 2 j)
      ring
    have hβZeroNz : β 0 ≠ 0 := by
      intro hβZero
      let αVec : Fin 4 → F := ![-1, β 1, β 2, β 3]
      have hαNz : αVec ≠ 0 := by
        intro hZero
        have hNegOne := congrFun hZero 0
        simp [αVec] at hNegOne
      have hMα : Matrix.mulVec ((MFour aIdx)ᵀ) αVec = 0 := by
        funext j
        have hj := congrFun hDecomp j
        rw [hβZero, zero_smul, zero_add] at hj
        change (∑ r : Fin 4, MFour aIdx r j * αVec r) = 0
        rw [Fin.sum_univ_four]
        dsimp [MFour, αVec, hVec] at hj ⊢
        linear_combination -hj
      have hMTZero : ((MFour aIdx)ᵀ).det = 0 :=
        (matrix_det_eq_zero_iff_exists_mulVec ((MFour aIdx)ᵀ)).mpr ⟨αVec, hαNz, hMα⟩
      rw [Matrix.det_transpose] at hMTZero
      exact hMFourDet aIdx hMTZero
    have hQhFirst : Qfirst hVec = 0 :=
      sqfreeQuadFourEval_spanThree_eq_zero (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) vtThree
        (fun r => (hQvt r).1) (fun s r hrs => (hBvt s r hrs).1) ![β 1, β 2, β 3]
    have hQhSecond : Qsecond hVec = 0 :=
      sqfreeQuadFourEval_spanThree_eq_zero (c 10) (c 11) (c 12) (c 13) (c 14) (c 15) vtThree
        (fun r => (hQvt r).2) (fun s r hrs => (hBvt s r hrs).2) ![β 1, β 2, β 3]
    have hBhFirst : Bfirst (Pi.single bIdx 1) hVec = 0 := by
      have hQeq : Qfirst (Pi.single aIdx 1) =
          Qfirst (β 0 • (Pi.single bIdx 1 : Fin 4 → F) + hVec) := congrArg Qfirst hDecomp
      dsimp only [Qfirst, Bfirst] at hQeq hQhFirst ⊢
      rw [sqfreeQuadFourEval_single, sqfreeQuadFourEval_add, sqfreeQuadFourEval_smul,
          sqfreeQuadFourEval_single, hQhFirst, sqfreeQuadFourBilin_smul_left,
          mul_zero, add_zero, zero_add] at hQeq
      exact (mul_eq_zero.mp hQeq.symm).resolve_left hβZeroNz
    have hBhSecond : Bsecond (Pi.single bIdx 1) hVec = 0 := by
      have hQeq : Qsecond (Pi.single aIdx 1) =
          Qsecond (β 0 • (Pi.single bIdx 1 : Fin 4 → F) + hVec) := congrArg Qsecond hDecomp
      dsimp only [Qsecond, Bsecond] at hQeq hQhSecond ⊢
      rw [sqfreeQuadFourEval_single, sqfreeQuadFourEval_add, sqfreeQuadFourEval_smul,
          sqfreeQuadFourEval_single, hQhSecond, sqfreeQuadFourBilin_smul_left,
          mul_zero, add_zero, zero_add] at hQeq
      exact (mul_eq_zero.mp hQeq.symm).resolve_left hβZeroNz
    refine ⟨?_, ?_⟩
    · dsimp only [Bfirst] at hBhFirst ⊢
      rw [sqfreeQuadFourBilin_symm, hDecomp, sqfreeQuadFourBilin_add_left,
          sqfreeQuadFourBilin_smul_left, sqfreeQuadFourBilin_single_diag,
          sqfreeQuadFourBilin_symm _ _ _ _ _ _ hVec, hBhFirst, mul_zero, add_zero]
    · dsimp only [Bsecond] at hBhSecond ⊢
      rw [sqfreeQuadFourBilin_symm, hDecomp, sqfreeQuadFourBilin_add_left,
          sqfreeQuadFourBilin_smul_left, sqfreeQuadFourBilin_single_diag,
          sqfreeQuadFourBilin_symm _ _ _ _ _ _ hVec, hBhSecond, mul_zero, add_zero]
  have hcFour : c 4 = 0 := by simpa [Bfirst, sqfreeQuadFourBilin] using (hBbasis 0 1 (by decide)).1
  have hcFive : c 5 = 0 := by simpa [Bfirst, sqfreeQuadFourBilin] using (hBbasis 0 2 (by decide)).1
  have hcSix : c 6 = 0 := by simpa [Bfirst, sqfreeQuadFourBilin] using (hBbasis 0 3 (by decide)).1
  have hcSeven : c 7 = 0 := by simpa [Bfirst, sqfreeQuadFourBilin] using (hBbasis 1 2 (by decide)).1
  have hcEight : c 8 = 0 := by simpa [Bfirst, sqfreeQuadFourBilin] using (hBbasis 1 3 (by decide)).1
  have hcNine : c 9 = 0 := by simpa [Bfirst, sqfreeQuadFourBilin] using (hBbasis 2 3 (by decide)).1
  have hcTen : c 10 = 0 := by simpa [Bsecond, sqfreeQuadFourBilin] using (hBbasis 0 1 (by decide)).2
  have hcEleven : c 11 = 0 := by simpa [Bsecond, sqfreeQuadFourBilin] using (hBbasis 0 2 (by decide)).2
  have hcTwelve : c 12 = 0 := by simpa [Bsecond, sqfreeQuadFourBilin] using (hBbasis 0 3 (by decide)).2
  have hcThirteen : c 13 = 0 := by simpa [Bsecond, sqfreeQuadFourBilin] using (hBbasis 1 2 (by decide)).2
  have hcFourteen : c 14 = 0 := by simpa [Bsecond, sqfreeQuadFourBilin] using (hBbasis 1 3 (by decide)).2
  have hcFifteen : c 15 = 0 := by simpa [Bsecond, sqfreeQuadFourBilin] using (hBbasis 2 3 (by decide)).2
  -- Step D: Evaluating pderiv 2..5 at w (tailThree 0) forces c 0..3 = 0
  have hwZeroNz : w (tailThree 0) 0 ≠ 0 :=
    hw.coord_ne_zero (tailThree 0) (by dsimp [tailThree]; omega) 0
  have hwOneNz : w (tailThree 0) 1 ≠ 0 :=
    hw.coord_ne_zero (tailThree 0) (by dsimp [tailThree]; omega) 1
  have hjetZero := (P.2.2 (tailThree 0)).2
  have hpTwoZero := hjetZero 2; have hpThreeZero := hjetZero 3
  have hpFourZero := hjetZero 4; have hpFiveZero := hjetZero 5
  rw [hPeq] at hpTwoZero hpThreeZero hpFourZero hpFiveZero
  simp only [sixteenTermCubicSix, hcFour, hcFive, hcSix, hcSeven, hcEight, hcNine,
             hcTen, hcEleven, hcTwelve, hcThirteen, hcFourteen, hcFifteen,
             map_zero, zero_mul, mul_zero, add_zero,
             map_add, map_mul, eval_C, eval_X,
             Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X] at hpTwoZero hpThreeZero hpFourZero hpFiveZero
  norm_num at hpTwoZero hpThreeZero hpFourZero hpFiveZero
  have hcZero : c 0 = 0 := (hpTwoZero.resolve_right hwOneNz).resolve_right hwZeroNz
  have hcOne : c 1 = 0 := (hpThreeZero.resolve_right hwOneNz).resolve_right hwZeroNz
  have hcTwo : c 2 = 0 := (hpFourZero.resolve_right hwOneNz).resolve_right hwZeroNz
  have hcThree : c 3 = 0 := (hpFiveZero.resolve_right hwOneNz).resolve_right hwZeroNz
  apply Subtype.ext
  rw [hPeq]
  simp [sixteenTermCubicSix, hcZero, hcOne, hcTwo, hcThree, hcFour, hcFive, hcSix, hcSeven,
        hcEight, hcNine, hcTen, hcEleven, hcTwelve, hcThirteen, hcFourteen, hcFifteen]

/-- Characteristic-free `PG(5, F)` Catalecticant cubic Hasse-jet-2 dimension cap for `9 ≤ m`
(`finrank ≤ 4`): Over every field `F` (of any characteristic, including `2` and `3`), every
projective `m`-arc (`9 ≤ m`) in `PG(5, F)` satisfies
`Module.finrank F (CubicHasseJetNullspace v) ≤ 4`. -/
theorem cubicHasseJet_fivefold_finrank_le_four_of_nine_le {F : Type*} [Field F] {m : ℕ}
    (hm : 9 ≤ m) {v : Fin m → Fin 6 → F} (hv : IsProjectiveArc v) :
    Module.finrank F (CubicHasseJetNullspace v) ≤ 4 := by
  rcases exists_simplexFrameArc (by omega : 7 ≤ m) hv with ⟨g, sc, hw⟩
  rw [← cubicHasseJetNullspace_finrank_projTransform g sc v]
  have hle := LinearMap.finrank_le_finrank_of_injective (fivefoldTrailCoeffMap_injective hm hw)
  simpa [Module.finrank_fin_fun] using hle

/-- Characteristic-free `PG(5, F)` Catalecticant cubic Hasse-jet-2 dimension cap (`finrank ≤ 4`
for `10 ≤ m`), retained as a corollary of `cubicHasseJet_fivefold_finrank_le_four_of_nine_le`. -/
theorem cubicHasseJet_fivefold_finrank_le_four {F : Type*} [Field F] {m : ℕ} (hm : 10 ≤ m)
    {v : Fin m → Fin 6 → F} (hv : IsProjectiveArc v) :
    Module.finrank F (CubicHasseJetNullspace v) ≤ 4 :=
  cubicHasseJet_fivefold_finrank_le_four_of_nine_le (by omega) hv

/-- Characteristic-free exact `PG(5, F)` Catalecticant cubic Hasse-jet-2 NRC nullity for `9 ≤ m`
(`finrank = 4`): Over every field `F` (of any characteristic), every projective `m`-arc (`9 ≤ m`)
lying on a normal rational curve in `PG(5, F)` has exact nullity
`Module.finrank F (CubicHasseJetNullspace v) = 4`. -/
theorem cubicHasseJet_fivefold_nrc_finrank_eq_four_of_nine_le {F : Type*} [Field F] {m : ℕ}
    (hm : 9 ≤ m) {v : Fin m → Fin 6 → F} (hv : IsProjectiveArc v) (hnrc : LiesOnProjectiveNRC v) :
    Module.finrank F (CubicHasseJetNullspace v) = 4 :=
  le_antisymm (cubicHasseJet_fivefold_finrank_le_four_of_nine_le hm hv)
    (cubicHasseJet_fivefold_nrc_finrank_ge_four (by omega) hv hnrc)

/-- Characteristic-free exact `PG(5, F)` Catalecticant cubic Hasse-jet-2 NRC nullity (`finrank = 4`
for `10 ≤ m`), retained as a corollary of `cubicHasseJet_fivefold_nrc_finrank_eq_four_of_nine_le`. -/
theorem cubicHasseJet_fivefold_nrc_finrank_eq_four {F : Type*} [Field F] {m : ℕ} (hm : 10 ≤ m)
    {v : Fin m → Fin 6 → F} (hv : IsProjectiveArc v) (hnrc : LiesOnProjectiveNRC v) :
    Module.finrank F (CubicHasseJetNullspace v) = 4 :=
  cubicHasseJet_fivefold_nrc_finrank_eq_four_of_nine_le (by omega) hv hnrc

/-- Certified exact nullity (`finrank = 4`, corresponding to rank `52` among the `54` first-order
Hasse-jet equations on the `56` homogeneous cubic monomials) of the explicit non-NRC Veronese
Cayley-Bacharach projective `9`-arc `veroneseBaseNineArc` in `PG(5, ZMod 19)`. -/
theorem cubicHasseJet_veroneseBaseNineArc_finrank_eq_four :
    Module.finrank (ZMod 19) (CubicHasseJetNullspace veroneseBaseNineArc) = 4 :=
  le_antisymm
    (cubicHasseJet_fivefold_finrank_le_four_of_nine_le (by decide : 9 ≤ 9)
      isProjectiveArc_veroneseBaseNineArc)
    veroneseBaseNineArc_finrank_ge_four

/-- Endpoint `m = 9` counterexample to the NRC-rigidity converse (`finrank = 4 → LiesOnProjectiveNRC v`):
There exists an explicit projective `9`-arc in `PG(5, ZMod 19)` (`veroneseBaseNineArc`) with exact
cubic Hasse-jet-2 nullity `Module.finrank (ZMod 19) (CubicHasseJetNullspace v) = 4` that does not
lie on any projective normal rational curve.

Because this `9`-arc satisfies `finrank ≤ 4`, it does not witness sharpness of a `10`-point
threshold for the upper bound `finrank ≤ 4` (which holds for all `9 ≤ m`, with sharpness at
`6 ≤ m ≤ 8` certified below by `cubicHasseJet_fivefold_eight_arc_finrank_ge_six`), nor does it
refute the still-open `10`-point converse `FivefoldTenArcCubicJetRigidityConverse` (at `m = 9`,
generic double-point cubic nullity in `PG(5)` is `56 - 54 = 2`, whereas at `m ≥ 10` generic
nullity drops to `0` by Alexander-Hirschowitz / Brambilla-Ottaviani). -/
theorem exists_fivefold_nine_arc_finrank_eq_four_not_nrc :
    ∃ v : Fin 9 → Fin 6 → ZMod 19,
      IsProjectiveArc v ∧
      Module.finrank (ZMod 19) (CubicHasseJetNullspace v) = 4 ∧
      ¬ LiesOnProjectiveNRC v :=
  ⟨veroneseBaseNineArc, isProjectiveArc_veroneseBaseNineArc,
    cubicHasseJet_veroneseBaseNineArc_finrank_eq_four, veroneseBaseNineArc_not_liesOnProjectiveNRC⟩

private lemma fivefoldSquarefreeTriple_distinct :
    ∀ t : Fin 20,
      let (a, b, q) := fivefoldSquarefreeTriple t
      a ≠ b ∧ a ≠ q ∧ b ≠ q := by
  decide

private lemma pi_single_one_mul_eq_zero {F : Type*} [CommRing F] (j u w : Fin 6) (huw : u ≠ w) :
    (Pi.single j (1 : F) : Fin 6 → F) u * (Pi.single j (1 : F) : Fin 6 → F) w = 0 := by
  by_cases hju : j = u
  · subst hju; rw [pi_single_one_ne huw.symm, mul_zero]
  · rw [pi_single_one_ne (Ne.symm hju), zero_mul]

private lemma twentyTermCubicSix_isHomogeneous {F : Type*} [CommRing F] (c : Fin 20 → F) :
    (twentyTermCubicSix c).IsHomogeneous 3 := by
  rw [← mem_homogeneousSubmodule]
  unfold twentyTermCubicSix
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [mem_homogeneousSubmodule]
  have hC : (C (c t) : MvPolynomial (Fin 6) F).IsHomogeneous 0 := isHomogeneous_C _ _
  have hXa : (X (fivefoldSquarefreeTriple t).1 : MvPolynomial (Fin 6) F).IsHomogeneous 1 :=
    isHomogeneous_X _ _
  have hXb : (X (fivefoldSquarefreeTriple t).2.1 : MvPolynomial (Fin 6) F).IsHomogeneous 1 :=
    isHomogeneous_X _ _
  have hXq : (X (fivefoldSquarefreeTriple t).2.2 : MvPolynomial (Fin 6) F).IsHomogeneous 1 :=
    isHomogeneous_X _ _
  simpa using ((hC.mul hXa).mul hXb).mul hXq

private lemma twentyTermCubicSix_coeff_triple {F : Type*} [CommRing F]
    (c : Fin 20 → F) (t : Fin 20) :
    (twentyTermCubicSix c).coeff (fivefoldTripleFinsupp t) = c t := by
  unfold twentyTermCubicSix
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single t]
  · have hc := coeff_C_mul_tripleVar (c t) (fivefoldSquarefreeTriple t).1
      (fivefoldSquarefreeTriple t).2.1 (fivefoldSquarefreeTriple t).2.2 (fivefoldTripleFinsupp t)
    change (C (c t) * X (fivefoldSquarefreeTriple t).1 *
      X (fivefoldSquarefreeTriple t).2.1 * X (fivefoldSquarefreeTriple t).2.2).coeff
      (fivefoldTripleFinsupp t) = c t
    rw [hc]
    change (if fivefoldTripleFinsupp t = fivefoldTripleFinsupp t then c t else 0) = c t
    simp only [↓reduceIte]
  · intro s _ hsNe
    have hc := coeff_C_mul_tripleVar (c s) (fivefoldSquarefreeTriple s).1
      (fivefoldSquarefreeTriple s).2.1 (fivefoldSquarefreeTriple s).2.2 (fivefoldTripleFinsupp t)
    have hne : fivefoldTripleFinsupp s ≠ fivefoldTripleFinsupp t :=
      fun h => hsNe (fivefoldTripleFinsupp_injective h)
    change (C (c s) * X (fivefoldSquarefreeTriple s).1 *
      X (fivefoldSquarefreeTriple s).2.1 * X (fivefoldSquarefreeTriple s).2.2).coeff
      (fivefoldTripleFinsupp t) = 0
    rw [hc]
    change (if fivefoldTripleFinsupp s = fivefoldTripleFinsupp t then c s else 0) = 0
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ t) hmem

private lemma twentyTermCubicSix_jet_at_single {F : Type*} [CommRing F]
    (c : Fin 20 → F) (j : Fin 6) :
    eval (Pi.single j 1) (twentyTermCubicSix c) = 0 ∧
    ∀ k : Fin 6, eval (Pi.single j 1) (pderiv k (twentyTermCubicSix c)) = 0 := by
  unfold twentyTermCubicSix
  refine ⟨?_, fun k => ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rcases fivefoldSquarefreeTriple_distinct t with ⟨hab, _, _⟩
    simp only [map_mul, eval_C, eval_X]
    have hprod := pi_single_one_mul_eq_zero (F := F) j
      (fivefoldSquarefreeTriple t).1 (fivefoldSquarefreeTriple t).2.1 hab
    linear_combination c t * (Pi.single j (1 : F) : Fin 6 → F) (fivefoldSquarefreeTriple t).2.2 * hprod
  · rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rcases fivefoldSquarefreeTriple_distinct t with ⟨hab, haq, hbq⟩
    set a := (fivefoldSquarefreeTriple t).1
    set b := (fivefoldSquarefreeTriple t).2.1
    set q := (fivefoldSquarefreeTriple t).2.2
    change eval (Pi.single j 1) (pderiv k (C (c t) * X a * X b * X q)) = 0
    simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, map_add, map_mul,
               eval_C, eval_X, mul_zero, add_zero]
    have hAB := pi_single_one_mul_eq_zero (F := F) j a b hab
    have hAQ := pi_single_one_mul_eq_zero (F := F) j a q haq
    have hBQ := pi_single_one_mul_eq_zero (F := F) j b q hbq
    linear_combination
      c t * (eval (Pi.single j 1) ((pderiv k) (X q))) * hAB +
      c t * (eval (Pi.single j 1) ((pderiv k) (X b))) * hAQ +
      c t * (eval (Pi.single j 1) ((pderiv k) (X a))) * hBQ

private lemma twentyTermCubicSix_add {F : Type*} [CommRing F] (cFirst cSecond : Fin 20 → F) :
    twentyTermCubicSix (cFirst + cSecond) =
    twentyTermCubicSix cFirst + twentyTermCubicSix cSecond := by
  unfold twentyTermCubicSix
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.add_apply, map_add]
  ring

private lemma twentyTermCubicSix_smul {F : Type*} [CommRing F] (r : F) (c : Fin 20 → F) :
    twentyTermCubicSix (r • c) = r • twentyTermCubicSix c := by
  unfold twentyTermCubicSix
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, map_mul]
  ring

/-- Sharpness of the `9 ≤ m` threshold for the characteristic-free `PG(5, F)` dimension cap
`finrank ≤ 4`: Over every field `F` (of any characteristic), every projective `m`-arc in
`PG(5, F)` with `6 ≤ m` and `m ≤ 8` satisfies
`6 ≤ Module.finrank F (CubicHasseJetNullspace v)` (so `finrank ≤ 4` never holds for `6 ≤ m ≤ 8`). -/
theorem cubicHasseJet_fivefold_eight_arc_finrank_ge_six {F : Type*} [Field F] {m : ℕ}
    (hmLow : 6 ≤ m) (hmHigh : m ≤ 8) {v : Fin m → Fin 6 → F} (hv : IsProjectiveArc v) :
    6 ≤ Module.finrank F (CubicHasseJetNullspace v) := by
  let embSix : Fin 6 ↪ Fin m :=
    ⟨fun r => ⟨r.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let MInit : Matrix (Fin 6) (Fin 6) F := fun r s => v (embSix r) s
  have hMInitT : IsUnit (MInitᵀ).det := by simpa [Matrix.det_transpose] using hv embSix
  let gInit : Matrix.GeneralLinearGroup (Fin 6) F :=
    ((Matrix.isUnit_iff_isUnit_det MInitᵀ).mpr hMInitT).unit
  have hgInitCoe : gInit.1 = MInitᵀ := rfl
  let u := projTransform gInit⁻¹ (fun _ => 1) v
  have huBasis : ∀ j : Fin 6, u ⟨j.1, by omega⟩ = Pi.single j 1 := by
    intro j
    change (1 : F) • Matrix.mulVec (gInit⁻¹).1 (v (embSix j)) = Pi.single j 1
    rw [one_smul]
    have hvj : v (embSix j) = Matrix.mulVec gInit.1 (Pi.single j 1) := by
      funext s; rw [hgInitCoe]
      change v (embSix j) s = ∑ x : Fin 6, MInit x s * (Pi.single j (1 : F) : Fin 6 → F) x
      rw [Finset.sum_eq_single j]
      · simp [MInit]
      · intro x _ hxj; rw [pi_single_one_ne hxj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hvj, Matrix.mulVec_mulVec]
    have hinv : (gInit⁻¹).1 * gInit.1 = 1 := by simp
    rw [hinv, Matrix.one_mulVec]
  have hfinU : Module.Finite F (CubicHasseJetNullspace u) :=
    Module.Finite.of_injective (fivefoldSquarefreeCoeffMap u)
      (fivefoldSquarefreeCoeffMap_injective hmLow huBasis)
  rw [← cubicHasseJetNullspace_finrank_projTransform gInit⁻¹ (fun _ => 1) v]
  let idxFirst : Fin m := if h : 6 < m then ⟨6, h⟩ else ⟨0, by omega⟩
  let idxSecond : Fin m := if h : 7 < m then ⟨7, h⟩ else ⟨0, by omega⟩
  let ptOf : Fin 2 → Fin 6 → F := fun s => if s.1 = 0 then u idxFirst else u idxSecond
  let tailJetMap : (Fin 20 → F) →ₗ[F] (Fin 2 × Fin 7 → F) :=
    { toFun := fun c p =>
        if hq : p.2.1 < 6 then
          eval (ptOf p.1) (pderiv ⟨p.2.1, hq⟩ (twentyTermCubicSix c))
        else
          eval (ptOf p.1) (twentyTermCubicSix c)
      map_add' := fun cFirst cSecond => by
        funext p
        dsimp only [Pi.add_apply]
        split_ifs with hq
        · rw [twentyTermCubicSix_add, map_add, map_add]
        · rw [twentyTermCubicSix_add, map_add]
      map_smul' := fun r c => by
        funext p
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with hq
        · rw [twentyTermCubicSix_smul, Derivation.map_smul, smul_eq_C_mul, map_mul, eval_C]
        · rw [twentyTermCubicSix_smul, smul_eq_C_mul, map_mul, eval_C] }
  have hrk := LinearMap.finrank_range_add_finrank_ker tailJetMap
  have hleRange : Module.finrank F (LinearMap.range tailJetMap) ≤
      Module.finrank F (Fin 2 × Fin 7 → F) := Submodule.finrank_le _
  have hcardDom : Module.finrank F (Fin 20 → F) = 20 := by simp
  have hcardCod : Module.finrank F (Fin 2 × Fin 7 → F) = 14 := by
    rw [Module.finrank_pi_fintype]
    simp [Finset.sum_const]
  have hkerGe : 6 ≤ Module.finrank F (LinearMap.ker tailJetMap) := by omega
  have hmemOfKer : ∀ c ∈ LinearMap.ker tailJetMap,
      twentyTermCubicSix c ∈ CubicHasseJetNullspace u := by
    intro c hcKer
    have hcZero : tailJetMap c = 0 := LinearMap.mem_ker.mp hcKer
    refine ⟨(mem_homogeneousSubmodule 3 _).mpr (twentyTermCubicSix_isHomogeneous c),
      fun i => ?_⟩
    by_cases hiLt : i.1 < 6
    · have hiEq : i = ⟨(⟨i.1, hiLt⟩ : Fin 6).1, by omega⟩ := Fin.ext rfl
      rw [hiEq, huBasis ⟨i.1, hiLt⟩]
      exact twentyTermCubicSix_jet_at_single c ⟨i.1, hiLt⟩
    · by_cases hiSix : i.1 = 6
      · have hSixLt : 6 < m := by omega
        have hiFirst : i = idxFirst := by
          apply Fin.ext; dsimp [idxFirst]; simp [hSixLt, hiSix]
        rw [hiFirst]
        refine ⟨?_, fun k => ?_⟩
        · have hev := congrFun hcZero ((0 : Fin 2), (⟨6, by decide⟩ : Fin 7))
          simpa [tailJetMap, ptOf] using hev
        · have hpd := congrFun hcZero ((0 : Fin 2), (⟨k.1, by omega⟩ : Fin 7))
          simpa [tailJetMap, ptOf, k.isLt] using hpd
      · have hiSeven : i.1 = 7 := by omega
        have hSevenLt : 7 < m := by omega
        have hiSecond : i = idxSecond := by
          apply Fin.ext; dsimp [idxSecond]; simp [hSevenLt, hiSeven]
        rw [hiSecond]
        refine ⟨?_, fun k => ?_⟩
        · have hev := congrFun hcZero ((1 : Fin 2), (⟨6, by decide⟩ : Fin 7))
          simpa [tailJetMap, ptOf] using hev
        · have hpd := congrFun hcZero ((1 : Fin 2), (⟨k.1, by omega⟩ : Fin 7))
          simpa [tailJetMap, ptOf, k.isLt] using hpd
  let embedKer : LinearMap.ker tailJetMap →ₗ[F] CubicHasseJetNullspace u :=
    { toFun := fun c => ⟨twentyTermCubicSix c.1, hmemOfKer c.1 c.2⟩
      map_add' := fun cFirst cSecond => by
        apply Subtype.ext
        exact twentyTermCubicSix_add cFirst.1 cSecond.1
      map_smul' := fun r c => by
        apply Subtype.ext
        exact twentyTermCubicSix_smul r c.1 }
  have hembedInj : Function.Injective embedKer := by
    intro cFirst cSecond hEq
    apply Subtype.ext
    funext t
    have hPolyEq : twentyTermCubicSix cFirst.1 = twentyTermCubicSix cSecond.1 :=
      congrArg Subtype.val hEq
    have hCoeffEq := congrArg (fun P => P.coeff (fivefoldTripleFinsupp t)) hPolyEq
    simpa only [twentyTermCubicSix_coeff_triple] using hCoeffEq
  have hleKer := @finrank_le_of_injective_finite F (LinearMap.ker tailJetMap)
    (CubicHasseJetNullspace u) _ _ _ _ _ hfinU embedKer hembedInj
  exact le_trans hkerGe hleKer

end TruthMines.CatalecticantCubicArcRigidity
