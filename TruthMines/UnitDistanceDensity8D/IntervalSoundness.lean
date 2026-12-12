import TruthMines.UnitDistanceDensity8D.SpectralDual
import TruthMines.UnitDistanceDensity8D.BesselHornerSoundness

/-!
# Soundness of `checkGlobalCert8D` and `checkBandChain8D` for the 8D Spectral Dual Profile

Bridges the pure-`Nat`/`Bool` certificate verifiers in `TruthMines.UnitDistanceDensity8D.IntervalChecker`
to the real-analytic `PlanarHypermetricCut` and `dualProfile` structures in `SpectralDual.lean`:

1. Exact correspondence between each `RawPlanarCut` certified by `checkSinglePlanarCut` and its
   8D `PlanarHypermetricCut`, verifying rational pairwise distances `(dx² + dy²) * rDen² = coordDen² * rNum²`.
2. Exact multiplier aggregation expressing `W2_DEN * cert.toDualProfile t` as `cert.scaledRadial t`.
3. Zero-frequency bound `1 ≤ cert.toDualProfile 0`, near-origin positivity on `(0, 1]`, asymptotic
   tail positivity on `[cert.sTail², ∞)` (combining `O(t⁻³/²)` `Ω₄` decay, `O(t⁻⁵/²)` `Ω₆` decay,
   and `min(1, 24 / (r t)³)` `Ω₈` decay), and midpoint 2nd-order Taylor interval positivity across
   every verified `checkBandChain8D`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity8D

open TruthMines.UnitDistanceDensity4D
open TruthMines.UnitDistanceDensity11D

noncomputable section

/-! ### Origin Values, Quadratic Near-Origin Envelopes, and List Indexing Helpers -/

private theorem abs_omega4_sub_one_le (x : ℝ) : |omega4 x - 1| ≤ x ^ 2 / 8 := by
  have h := abs_omega4_sub_series_le 1 x
  have hs : omega4Series 1 x = 1 := by unfold omega4Series; norm_num [Nat.factorial]
  have hr : (x ^ 2 / 4) ^ 1 / (((1 : Nat).factorial : ℝ) * ((2 : Nat).factorial : ℝ)) = x ^ 2 / 8 := by
    norm_num [Nat.factorial]; ring
  rwa [hs, hr] at h

private theorem abs_omega6_sub_one_le (x : ℝ) : |omega6 x - 1| ≤ x ^ 2 / 12 := by
  have h := abs_omega6_sub_series_le 1 x
  have hs : omega6Series 1 x = 1 := by unfold omega6Series; norm_num [Nat.factorial]
  have hr : 2 * (x ^ 2 / 4) ^ 1 / (((1 : Nat).factorial : ℝ) * ((3 : Nat).factorial : ℝ)) = x ^ 2 / 12 := by
    norm_num [Nat.factorial]; ring
  rwa [hs, hr] at h

private theorem abs_omega8_sub_one_le (x : ℝ) : |omega8 x - 1| ≤ x ^ 2 / 16 := by
  have h := abs_omega8_sub_series_le 1 x
  have hs : omega8Series 1 x = 1 := by unfold omega8Series; norm_num [Nat.factorial]
  have hr : 6 * (x ^ 2 / 4) ^ 1 / (((1 : Nat).factorial : ℝ) * ((4 : Nat).factorial : ℝ)) = x ^ 2 / 16 := by
    norm_num [Nat.factorial]; ring
  rwa [hs, hr] at h

private theorem listLenNat_eq {α : Type} (xs : List α) (acc : Nat) :
    listLenNat xs acc = xs.length + acc := by
  induction xs generalizing acc with
  | nil => simp [listLenNat]
  | cons _ rest ih =>
    simp only [listLenNat, ih, List.length_cons, nat_add_def]
    omega

private theorem listNthNat_eq_getElem? {α : Type} (xs : List α) (cur target : Nat) (hle : cur ≤ target) :
    listNthNat xs cur target = xs[target - cur]? := by
  induction xs generalizing cur with
  | nil => simp [listNthNat]
  | cons x rest ih =>
    unfold listNthNat
    by_cases hct : cur = target
    · subst hct; simp
    · have hbeq : Nat.beq cur target = false := by simp [nat_beq_def, hct]
      have hsub : target - cur = (target - (cur + 1)) + 1 := by omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, nat_add_def]
      rw [ih (cur + 1) (by omega), hsub, List.getElem?_cons_succ]

private theorem listNthNat_zero {α : Type} (xs : List α) (i : Nat) :
    listNthNat xs 0 i = xs[i]? := by
  simpa using listNthNat_eq_getElem? xs 0 i (Nat.zero_le i)

/-- Real value `rNum / rDen` of a rational radius record. -/
def radToReal (r : RationalRadius) : ℝ :=
  (r.rNum : ℝ) / (r.rDen : ℝ)

private def defaultRadius8D : RationalRadius := ⟨1, 1, 1, sZero⟩

/-- Radius lookup at index `idx` (`0` for `idx = 0`, `rads[idx - 1]` for `idx ≥ 1`). -/
def radValueAt8D (rads : List RationalRadius) (idx : Nat) : ℝ :=
  if idx = 0 then 0
  else match rads[idx - 1]? with
    | some r => radToReal r
    | none => 0

/-- Planar coordinate `i` of a `RawPlanarCut` in `ℝ × ℝ`. -/
def ptAt8D (c : RawPlanarCut) (i : Nat) : ℝ × ℝ :=
  let p := c.pts.getD i (sZero, sZero)
  (p.1.toReal / (c.coordDen : ℝ), p.2.toReal / (c.coordDen : ℝ))

/-- Hypermetric weight `i` of a `RawPlanarCut` in `ℤ`. -/
def bAt8D (c : RawPlanarCut) (i : Nat) : ℤ :=
  (c.bs.getD i sZero).toInt

/-- Real-analytic 8D `PlanarHypermetricCut` corresponding to `c : RawPlanarCut`. -/
def toPlanarCut8D (c : RawPlanarCut) : PlanarHypermetricCut where
  arity := c.arity
  pts := fun i => ptAt8D c i.val
  b := fun i => bAt8D c i.val
  weight := (c.weightNum : ℝ) / (W_DEN : ℝ)
  weight_nonneg := by unfold W_DEN; positivity

/-- Dual spectral profile `H(t)` associated to `cert : GlobalCert8D`. -/
def GlobalCert8D.toDualProfile (cert : GlobalCert8D) (t : ℝ) : ℝ :=
  dualProfile
    ((cert.bBoundNum : ℝ) / (W_DEN : ℝ))
    (cert.c8.toReal / (W_DEN : ℝ))
    (cert.c6.toReal / (W_DEN : ℝ))
    (cert.c4.toReal / (W_DEN : ℝ))
    (cert.cuts.map toPlanarCut8D)
    t

/-- Exact `W2_DEN`-scaled aggregated radial expression `G(t) = W2_DEN * H(t)`. -/
def GlobalCert8D.scaledRadial (cert : GlobalCert8D) (t : ℝ) : ℝ :=
  (cert.z0_2 : ℝ) +
  (2 * cert.c4.toReal) * omega4 t +
  (2 * cert.c6.toReal) * omega6 t +
  (cert.rads.map fun r => r.alpha.toReal * omega8 (radToReal r * t)).sum

/-- Scaled radial slope `L(t₀) = t₀ * G'(t₀)`. -/
def GlobalCert8D.scaledRadialSlope (cert : GlobalCert8D) (t₀ : ℝ) : ℝ :=
  -2 * (2 * cert.c4.toReal) * besselJ 2 t₀ +
  4 * (2 * cert.c6.toReal) * (omega4 t₀ - omega6 t₀) +
  (cert.rads.map fun r => 6 * r.alpha.toReal * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀))).sum

/-! ### Radius Table and Planar Cut Geometry Soundness -/

theorem checkRationalRadius_unpack {r : RationalRadius} (h : checkRationalRadius r = true) :
    1 ≤ r.rNum ∧ 1 ≤ r.rDen ∧ 1 ≤ r.rHi ∧
    r.rHi * r.rDen ≤ B_HI * r.rNum ∧ B_HI * r.rNum ≤ (r.rHi + 1) * r.rDen := by
  unfold checkRationalRadius at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_mul_def, nat_add_def] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem checkRationalRadius_bounds {r : RationalRadius} (h : checkRationalRadius r = true) :
    1 ≤ r.rDen ∧ 0 < radToReal r ∧
    (r.rHi : ℝ) ≤ (B_HI : ℝ) * radToReal r ∧
    (B_HI : ℝ) * radToReal r ≤ (r.rHi : ℝ) + 1 := by
  rcases checkRationalRadius_unpack h with ⟨hrNum, hrDen, _, hlo, hhi⟩
  have hrNum_pos : (0 : ℝ) < (r.rNum : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hrNum)
  have hrDen_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hrDen)
  have hloR : (r.rHi : ℝ) * (r.rDen : ℝ) ≤ (B_HI : ℝ) * (r.rNum : ℝ) := by exact_mod_cast hlo
  have hhiR : (B_HI : ℝ) * (r.rNum : ℝ) ≤ ((r.rHi : ℝ) + 1) * (r.rDen : ℝ) := by exact_mod_cast hhi
  refine ⟨hrDen, div_pos hrNum_pos hrDen_pos, ?_, ?_⟩
  · unfold radToReal
    rw [mul_div_assoc', le_div_iff₀ hrDen_pos]
    exact hloR
  · unfold radToReal
    rw [mul_div_assoc', div_le_iff₀ hrDen_pos]
    exact hhiR

private theorem checkAllRadii11D_getElem? {rads : List RationalRadius}
    (h : checkAllRadii11D rads = true) {k : Nat} {r : RationalRadius}
    (hk : rads[k]? = some r) : checkRationalRadius r = true := by
  induction rads generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    unfold checkAllRadii11D at h
    rw [Bool.and_eq_true] at h
    rcases k with _ | k'
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; exact h.1
    · simp only [List.getElem?_cons_succ] at hk
      exact ih h.2 hk

private def ptPairDist8D (coordDen : Nat) (pi pj : SInt × SInt) : ℝ :=
  Real.sqrt
    ((pj.1.toReal / (coordDen : ℝ) - pi.1.toReal / (coordDen : ℝ)) ^ 2 +
     (pj.2.toReal / (coordDen : ℝ) - pi.2.toReal / (coordDen : ℝ)) ^ 2)

private theorem checkCutPairDist_sound8D {coordDen : Nat} (hcd : 1 ≤ coordDen)
    (pi pj : SInt × SInt) (rIdx : Nat) {rads : List RationalRadius}
    (hrads : checkAllRadii11D rads = true)
    (h : checkCutPairDist coordDen pi pj rIdx rads = true) :
    rIdx < rads.length + 1 ∧ ptPairDist8D coordDen pi pj = radValueAt8D rads rIdx := by
  unfold checkCutPairDist at h
  let dx : Nat := (sAdd pj.1 (sNeg pi.1)).mag
  let dy : Nat := (sAdd pj.2 (sNeg pi.2)).mag
  let sqd : Nat := dx * dx + dy * dy
  have hdx_sq : (pj.1.toReal - pi.1.toReal) ^ 2 = (dx : ℝ) ^ 2 := by
    rw [← sq_abs (pj.1.toReal - pi.1.toReal)]
    congr 1
    have : pj.1.toReal - pi.1.toReal = (sAdd pj.1 (sNeg pi.1)).toReal := by
      rw [sAdd_toReal, sNeg_toReal]; ring
    rw [this, abs_sInt_toReal]
  have hdy_sq : (pj.2.toReal - pi.2.toReal) ^ 2 = (dy : ℝ) ^ 2 := by
    rw [← sq_abs (pj.2.toReal - pi.2.toReal)]
    congr 1
    have : pj.2.toReal - pi.2.toReal = (sAdd pj.2 (sNeg pi.2)).toReal := by
      rw [sAdd_toReal, sNeg_toReal]; ring
    rw [this, abs_sInt_toReal]
  have hcdR : (0 : ℝ) < (coordDen : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hcd)
  have hsum_sq :
      (pj.1.toReal / (coordDen : ℝ) - pi.1.toReal / (coordDen : ℝ)) ^ 2 +
        (pj.2.toReal / (coordDen : ℝ) - pi.2.toReal / (coordDen : ℝ)) ^ 2 =
      (sqd : ℝ) / (coordDen : ℝ) ^ 2 := by
    rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div, hdx_sq, hdy_sq]
    dsimp only [sqd]; push_cast; ring
  by_cases hr0 : rIdx = 0
  · subst hr0
    simp only [nat_beq_def, beq_self_eq_true, ↓reduceIte, nat_add_def, nat_mul_def,
      beq_iff_eq] at h
    refine ⟨Nat.zero_lt_succ _, ?_⟩
    unfold ptPairDist8D radValueAt8D
    rw [hsum_sq, show (sqd : ℝ) = 0 by exact_mod_cast h, zero_div, Real.sqrt_zero]; simp
  · have hbeq0 : Nat.beq rIdx 0 = false := by simp [nat_beq_def, hr0]
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, nat_sub_def, listNthNat_zero,
      nat_add_def, nat_mul_def] at h
    cases hget : rads[rIdx - 1]? with
    | none => rw [hget] at h; simp at h
    | some r =>
      rw [hget] at h
      simp only [nat_beq_def, beq_iff_eq] at h
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
      have hr_ok := checkRationalRadius_unpack (checkAllRadii11D_getElem? hrads hget)
      have hrDenR : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hr_ok.2.1)
      have hr_nn : 0 ≤ (r.rNum : ℝ) / (r.rDen : ℝ) := by positivity
      have hcast : (sqd : ℝ) * ((r.rDen : ℝ) * (r.rDen : ℝ)) =
          ((coordDen : ℝ) * (coordDen : ℝ)) * ((r.rNum : ℝ) * (r.rNum : ℝ)) := by
        exact_mod_cast h
      have hsq_eq : (sqd : ℝ) / (coordDen : ℝ) ^ 2 = ((r.rNum : ℝ) / (r.rDen : ℝ)) ^ 2 := by
        field_simp [hcdR.ne', hrDenR.ne']
        linarith only [hcast]
      refine ⟨by omega, ?_⟩
      unfold ptPairDist8D radValueAt8D radToReal
      rw [hsum_sq, hsq_eq, Real.sqrt_sq hr_nn]; simp [hr0, hget]

/-! ### Exact Radial Aggregation Identity (`cert.scaledRadial t = W2_DEN * cert.toDualProfile t`) -/

private theorem cutRowSum_weighted_sum8D (weightNum i coordDen : Nat) (hcd : 1 ≤ coordDen)
    (bi : SInt) (pi : SInt × SInt) {rads : List RationalRadius}
    (hrads : checkAllRadii11D rads = true) (t : ℝ) :
    ∀ (j : Nat) (pList : List (SInt × SInt)) (bList : List SInt) (rList : List Nat),
      pList.length = bList.length →
      checkCutRowGeom coordDen pi rads pList rList = true →
      (∑ idx ∈ Finset.range (rads.length + 1),
        (cutRowSum weightNum i bi idx j bList rList).toReal *
          omega8 (radValueAt8D rads idx * t)) =
      -(weightNum : ℝ) *
        ∑ k ∈ Finset.range bList.length,
          (twoCoeffSInt i (j + k) bi (bList.getD k sZero)).toReal *
            omega8 (ptPairDist8D coordDen pi (pList.getD k (sZero, sZero)) * t) := by
  intro j pList
  induction pList generalizing j with
  | nil =>
    intro bList rList hlen _
    cases bList with
    | nil => simp [cutRowSum]
    | cons _ _ => simp at hlen
  | cons pj pRest ih =>
    intro bList rList hlen hgeom
    cases bList with
    | nil => simp at hlen
    | cons bj bRest =>
      cases rList with
      | nil => simp [checkCutRowGeom] at hgeom
      | cons rIdx idxRest =>
        unfold checkCutRowGeom at hgeom
        rw [Bool.and_eq_true] at hgeom
        obtain ⟨hrIdx_lt, hdist_eq⟩ := checkCutPairDist_sound8D hcd pi pj rIdx hrads hgeom.1
        have hlen' : pRest.length = bRest.length := by simpa using hlen
        have hstep : ∀ idx : Nat,
            (cutRowSum weightNum i bi idx j (bj :: bRest) (rIdx :: idxRest)).toReal *
              omega8 (radValueAt8D rads idx * t) =
            (if rIdx = idx then
              -((twoCoeffSInt i j bi bj).toReal * (weightNum : ℝ)) *
                omega8 (radValueAt8D rads idx * t)
             else 0) +
            (cutRowSum weightNum i bi idx (j + 1) bRest idxRest).toReal *
              omega8 (radValueAt8D rads idx * t) := by
          intro idx
          dsimp only [cutRowSum]
          simp only [nat_add_def]
          by_cases heq : rIdx = idx
          · subst heq
            simp only [nat_beq_def, beq_self_eq_true, ↓reduceIte,
              sAdd_toReal, sNeg_toReal, sMulNat_toReal]
            ring
          · have hbeq : (rIdx == idx) = false := beq_false_of_ne heq
            simp only [nat_beq_def, hbeq, Bool.false_eq_true, ↓reduceIte, heq, zero_add]
        simp_rw [hstep]
        have hmem_idx : rIdx ∈ Finset.range (rads.length + 1) := Finset.mem_range.mpr hrIdx_lt
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp only [hmem_idx, ite_true]
        rw [ih (j + 1) bRest idxRest hlen' hgeom.2]
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
        have hshift :
            (∑ k ∈ Finset.range bRest.length,
              (twoCoeffSInt i (j + (k + 1)) bi (bRest.getD k sZero)).toReal *
                omega8 (ptPairDist8D coordDen pi (pRest.getD k (sZero, sZero)) * t)) =
            (∑ k ∈ Finset.range bRest.length,
              (twoCoeffSInt i (j + 1 + k) bi (bRest.getD k sZero)).toReal *
                omega8 (ptPairDist8D coordDen pi (pRest.getD k (sZero, sZero)) * t)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show j + (k + 1) = j + 1 + k by omega]
        rw [hshift, hdist_eq]
        ring

private theorem cutMatSum_weighted_sum8D (weightNum coordDen : Nat) (hcd : 1 ≤ coordDen)
    (allPts : List (SInt × SInt)) (allBs : List SInt) (hall : allPts.length = allBs.length)
    {rads : List RationalRadius} (hrads : checkAllRadii11D rads = true) (t : ℝ) :
    ∀ (i : Nat) (pOuter : List (SInt × SInt)) (bOuter : List SInt) (mList : List (List Nat)),
      pOuter.length = bOuter.length →
      checkCutMatGeom coordDen allPts rads pOuter mList = true →
      (∑ idx ∈ Finset.range (rads.length + 1),
        (cutMatSum weightNum allBs idx i bOuter mList).toReal *
          omega8 (radValueAt8D rads idx * t)) =
      -(weightNum : ℝ) *
        ∑ r ∈ Finset.range bOuter.length,
          ∑ k ∈ Finset.range allBs.length,
            (twoCoeffSInt (i + r) k (bOuter.getD r sZero) (allBs.getD k sZero)).toReal *
              omega8 (ptPairDist8D coordDen (pOuter.getD r (sZero, sZero))
                (allPts.getD k (sZero, sZero)) * t) := by
  intro i pOuter
  induction pOuter generalizing i with
  | nil =>
    intro bOuter mList hlen _
    cases bOuter with
    | nil => simp [cutMatSum]
    | cons _ _ => simp at hlen
  | cons pi pRest ih =>
    intro bOuter mList hlen hgeom
    cases bOuter with
    | nil => simp at hlen
    | cons bi bRest =>
      cases mList with
      | nil => simp [checkCutMatGeom] at hgeom
      | cons row mRest =>
        unfold checkCutMatGeom at hgeom
        rw [Bool.and_eq_true] at hgeom
        have hlen' : pRest.length = bRest.length := by simpa using hlen
        have hstep : ∀ idx : Nat,
            (cutMatSum weightNum allBs idx i (bi :: bRest) (row :: mRest)).toReal *
              omega8 (radValueAt8D rads idx * t) =
            (cutRowSum weightNum i bi idx 0 allBs row).toReal *
              omega8 (radValueAt8D rads idx * t) +
            (cutMatSum weightNum allBs idx (i + 1) bRest mRest).toReal *
              omega8 (radValueAt8D rads idx * t) := by
          intro idx
          dsimp only [cutMatSum]
          simp only [sAdd_toReal, nat_add_def]
          ring
        simp_rw [hstep]
        rw [Finset.sum_add_distrib,
          cutRowSum_weighted_sum8D weightNum i coordDen hcd bi pi hrads t 0 allPts allBs row hall hgeom.1,
          ih (i + 1) bRest mRest hlen' hgeom.2]
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.zero_add]
        have hshift :
            (∑ r ∈ Finset.range bRest.length,
              ∑ k ∈ Finset.range allBs.length,
                (twoCoeffSInt (i + (r + 1)) k (bRest.getD r sZero) (allBs.getD k sZero)).toReal *
                  omega8 (ptPairDist8D coordDen (pRest.getD r (sZero, sZero))
                    (allPts.getD k (sZero, sZero)) * t)) =
            (∑ r ∈ Finset.range bRest.length,
              ∑ k ∈ Finset.range allBs.length,
                (twoCoeffSInt (i + 1 + r) k (bRest.getD r sZero) (allBs.getD k sZero)).toReal *
                  omega8 (ptPairDist8D coordDen (pRest.getD r (sZero, sZero))
                    (allPts.getD k (sZero, sZero)) * t)) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
          rw [show i + (r + 1) = i + 1 + r by omega]
        rw [hshift]
        ring

private theorem singlePlanarCut_weighted_sum8D {rads : List RationalRadius}
    (hrads : checkAllRadii11D rads = true) {c : RawPlanarCut}
    (hc : checkSinglePlanarCut rads c = true) (t : ℝ) :
    (∑ idx ∈ Finset.range (rads.length + 1),
      (cutMatSum c.weightNum c.bs idx 0 c.bs c.distIdxMat).toReal *
        omega8 (radValueAt8D rads idx * t)) =
    -(W2_DEN : ℝ) * ((toPlanarCut8D c).weight * (toPlanarCut8D c).response t) := by
  unfold checkSinglePlanarCut at hc
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_beq_def, beq_iff_eq, listLenNat_eq,
    Nat.add_zero] at hc
  rcases hc with ⟨⟨⟨⟨hcd, hpts_len⟩, hbs_len⟩, _⟩, hgeom⟩
  have hall : c.pts.length = c.bs.length := hpts_len.trans hbs_len.symm
  rw [cutMatSum_weighted_sum8D c.weightNum c.coordDen hcd c.pts c.bs hall hrads t
        0 c.pts c.bs c.distIdxMat hall hgeom]
  simp only [Nat.zero_add]
  have hresp :
      2 * (toPlanarCut8D c).response t =
        ∑ r ∈ Finset.range c.bs.length,
          ∑ k ∈ Finset.range c.bs.length,
            (twoCoeffSInt r k (c.bs.getD r sZero) (c.bs.getD k sZero)).toReal *
              omega8 (ptPairDist8D c.coordDen (c.pts.getD r (sZero, sZero))
                (c.pts.getD k (sZero, sZero)) * t) := by
    have hterm : ∀ (i j : Fin c.arity),
        2 * ((toPlanarCut8D c).coeff i j * omega8 ((toPlanarCut8D c).pairDist i j * t)) =
        (twoCoeffSInt i.val j.val (c.bs.getD i.val sZero) (c.bs.getD j.val sZero)).toReal *
          omega8 (ptPairDist8D c.coordDen (c.pts.getD i.val (sZero, sZero))
            (c.pts.getD j.val (sZero, sZero)) * t) := by
      intro i j
      have hpd : (toPlanarCut8D c).pairDist i j =
          ptPairDist8D c.coordDen (c.pts.getD i.val (sZero, sZero))
            (c.pts.getD j.val (sZero, sZero)) := rfl
      have hcf : 2 * (toPlanarCut8D c).coeff i j =
          (twoCoeffSInt i.val j.val (c.bs.getD i.val sZero) (c.bs.getD j.val sZero)).toReal := by
        unfold PlanarHypermetricCut.coeff twoCoeffSInt toPlanarCut8D bAt8D
        dsimp only
        by_cases hij : i = j
        · subst hij
          simp only [ite_true, nat_beq_def, beq_self_eq_true, sAdd_toReal, sMul_toReal,
            sNeg_toReal, cast_sInt_toInt]
          ring
        · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hbeq : (i.val == j.val) = false := beq_false_of_ne hval
          simp only [hij, ite_false, nat_beq_def, hbeq, Bool.false_eq_true, sMul_toReal,
            cast_sInt_toInt]
          ring
      rw [← mul_assoc, hcf, hpd]
    have hinner : ∀ i : Fin c.arity,
        2 * (∑ j : Fin c.arity, (toPlanarCut8D c).coeff i j * omega8 ((toPlanarCut8D c).pairDist i j * t)) =
        ∑ k ∈ Finset.range c.arity,
          (twoCoeffSInt i.val k (c.bs.getD i.val sZero) (c.bs.getD k sZero)).toReal *
            omega8 (ptPairDist8D c.coordDen (c.pts.getD i.val (sZero, sZero))
              (c.pts.getD k (sZero, sZero)) * t) := by
      intro i
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => hterm i j
    rw [hbs_len]
    unfold PlanarHypermetricCut.response
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => hinner i
  rw [← hresp]
  unfold toPlanarCut8D W2_DEN W_DEN
  push_cast
  ring

private theorem allCutsSumAt_weighted_sum8D {rads : List RationalRadius}
    (hrads : checkAllRadii11D rads = true) {cuts : List RawPlanarCut}
    (hcuts : checkAllPlanarCuts rads cuts = true) (t : ℝ) :
    (∑ idx ∈ Finset.range (rads.length + 1),
      (allCutsSumAt idx cuts).toReal * omega8 (radValueAt8D rads idx * t)) =
    -(W2_DEN : ℝ) * ((cuts.map fun c => (toPlanarCut8D c).weight * (toPlanarCut8D c).response t).sum) := by
  induction cuts with
  | nil => simp [allCutsSumAt]
  | cons c rest ih =>
    unfold checkAllPlanarCuts at hcuts
    rw [Bool.and_eq_true] at hcuts
    have hstep : ∀ idx : Nat,
        (allCutsSumAt idx (c :: rest)).toReal * omega8 (radValueAt8D rads idx * t) =
        (cutMatSum c.weightNum c.bs idx 0 c.bs c.distIdxMat).toReal *
          omega8 (radValueAt8D rads idx * t) +
        (allCutsSumAt idx rest).toReal * omega8 (radValueAt8D rads idx * t) := by
      intro idx; dsimp only [allCutsSumAt]; rw [sAdd_toReal]; ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, singlePlanarCut_weighted_sum8D hrads hcuts.1 t, ih hcuts.2]
    simp only [List.map_cons, List.sum_cons]
    ring

private theorem checkRadiiAggregation_sum_eq8D (c8_2 : SInt) (cuts : List RawPlanarCut) (t : ℝ) :
    ∀ (startIdx : Nat) (rs : List RationalRadius),
      checkAllRadii11D rs = true →
      checkRadiiAggregation c8_2 cuts startIdx rs = true →
      (rs.map fun r => r.alpha.toReal * omega8 (radToReal r * t)).sum =
        (countUnitRadii11D rs : ℝ) * (c8_2.toReal * omega8 t) +
        ∑ k ∈ Finset.range rs.length,
          (allCutsSumAt (startIdx + k + 1) cuts).toReal *
            omega8 (radToReal (rs.getD k defaultRadius8D) * t) := by
  intro startIdx rs
  induction rs generalizing startIdx with
  | nil => simp [countUnitRadii11D]
  | cons r rest ih =>
    intro hrads hagg
    unfold checkAllRadii11D at hrads; rw [Bool.and_eq_true] at hrads
    unfold checkRadiiAggregation at hagg; rw [Bool.and_eq_true] at hagg
    have hr_ok := checkRationalRadius_unpack hrads.1
    have halpha := (sEq_sound hagg.1).symm
    rw [sAdd_toReal] at halpha
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [ih (startIdx + 1) hrads.2 hagg.2, halpha]
    have hshift :
        (∑ k ∈ Finset.range rest.length,
          (allCutsSumAt (startIdx + 1 + k + 1) cuts).toReal *
            omega8 (radToReal (rest.getD k defaultRadius8D) * t)) =
        (∑ k ∈ Finset.range rest.length,
          (allCutsSumAt (startIdx + (k + 1) + 1) cuts).toReal *
            omega8 (radToReal (rest.getD k defaultRadius8D) * t)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show startIdx + 1 + k + 1 = startIdx + (k + 1) + 1 by omega]
    rw [hshift]
    dsimp only [countUnitRadii11D]
    by_cases hunit : r.rNum = r.rDen
    · have hr_one : radToReal r = 1 := by
        unfold radToReal
        rw [hunit]
        have hrDen_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hr_ok.2.1)
        exact div_self hrDen_pos.ne'
      simp only [nat_beq_def, hunit, beq_self_eq_true, ↓reduceIte, nat_add_def, Nat.cast_add,
        Nat.cast_one, hr_one, one_mul]
      ring
    · have hbeq : (r.rNum == r.rDen) = false := beq_false_of_ne hunit
      simp only [nat_beq_def, hbeq, Bool.false_eq_true, ↓reduceIte, nat_add_def, Nat.zero_add,
        sZero_toReal]
      ring

theorem checkGlobalCert8D_unpack {cert : GlobalCert8D} (h : checkGlobalCert8D cert = true) :
    4 ≤ cert.sTail ∧ cert.sTail * cert.sTail ≤ T_TAIL_MAX ∧
    checkAllRadii11D cert.rads = true ∧ countUnitRadii11D cert.rads = 1 ∧
    checkAllPlanarCuts cert.rads cert.cuts = true ∧
    (2 * (cert.bBoundNum : ℝ)) + (allCutsSumAt 0 cert.cuts).toReal = (cert.z0_2 : ℝ) ∧
    checkRadiiAggregation (sMulNat cert.c8 2) cert.cuts 0 cert.rads = true ∧
    (W2_DEN : ℝ) ≤ (sAdd (sOfNat cert.z0_2)
      (sAdd (sMulNat cert.c4 2) (sAdd (sMulNat cert.c6 2) (sumAlpha cert.rads)))).toReal ∧
    calcMQuadUb8D (sMulNat cert.c4 2).mag (sMulNat cert.c6 2).mag cert.rads ≤ cert.mQuadUb ∧
    cert.mQuadUb ≤ W2_DEN ∧
    60 * (sMulNat cert.c4 2).mag + 35 * (sMulNat cert.c6 2).mag +
      25 * sumAlphaMag cert.rads ≤ cert.errG ∧
    400 * (sMulNat cert.c4 2).mag + 380 * (sMulNat cert.c6 2).mag +
      360 * sumAlphaMag cert.rads ≤ cert.errL ∧
    calcTailUb8D (sMulNat cert.c4 2).mag (sMulNat cert.c6 2).mag cert.sTail cert.rads ≤ cert.z0_2 := by
  unfold checkGlobalCert8D at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_beq_def, beq_iff_eq, nat_mul_def,
    nat_add_def, and_assoc] at h
  rcases h with ⟨hs1, hs2, hr1, hr2, hcuts, hz0, hagg, hh0, hq1, hq2, heg, hel, htail⟩
  have hz0_eq := sEq_sound hz0
  simp only [sAdd_toReal, sOfNat_toReal, Nat.cast_mul, Nat.cast_ofNat] at hz0_eq
  have hh0_le := sGeNat_sound hh0
  exact ⟨hs1, hs2, hr1, hr2, hcuts, hz0_eq, hagg, hh0_le, hq1, hq2,
    by omega, by omega, htail⟩

/-- **Exact Scaled Radial Profile Formula in `ℝ⁸`**:
Whenever `checkGlobalCert8D cert = true`, `cert.scaledRadial t = W2_DEN * cert.toDualProfile t`. -/
theorem scaledRadial_eq_mul_toDualProfile {cert : GlobalCert8D}
    (h : checkGlobalCert8D cert = true) (t : ℝ) :
    cert.scaledRadial t = (W2_DEN : ℝ) * cert.toDualProfile t := by
  rcases checkGlobalCert8D_unpack h with
    ⟨_, _, hrads, hunit1, hcuts, hz0_eq, hagg, _, _, _, _, _, _⟩
  have hrad_sum := checkRadiiAggregation_sum_eq8D (sMulNat cert.c8 2) cert.cuts t 0 cert.rads hrads hagg
  rw [hunit1, Nat.cast_one, one_mul, sMulNat_toReal] at hrad_sum
  simp only [Nat.zero_add, Nat.cast_ofNat] at hrad_sum
  have hall_sum := allCutsSumAt_weighted_sum8D hrads hcuts t
  have hr0_val : radValueAt8D cert.rads 0 = 0 := rfl
  rw [Finset.sum_range_succ', hr0_val, zero_mul, omega8_zero, mul_one] at hall_sum
  have hmatch :
      (∑ k ∈ Finset.range cert.rads.length,
        (allCutsSumAt (k + 1) cert.cuts).toReal * omega8 (radValueAt8D cert.rads (k + 1) * t)) =
      (∑ k ∈ Finset.range cert.rads.length,
        (allCutsSumAt (k + 1) cert.cuts).toReal *
          omega8 (radToReal (cert.rads.getD k defaultRadius8D) * t)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < cert.rads.length := Finset.mem_range.mp hk
    have hrad_val : radValueAt8D cert.rads (k + 1) = radToReal (cert.rads.getD k defaultRadius8D) := by
      unfold radValueAt8D
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
    rw [hrad_val]
  rw [hmatch] at hall_sum
  unfold GlobalCert8D.scaledRadial GlobalCert8D.toDualProfile dualProfile
  rw [hrad_sum]
  have hmap : (cert.cuts.map toPlanarCut8D).map (fun C => C.weight * C.response t) =
      cert.cuts.map (fun c => (toPlanarCut8D c).weight * (toPlanarCut8D c).response t) := by
    rw [List.map_map]; rfl
  rw [hmap]
  unfold W2_DEN at hall_sum
  unfold W2_DEN W_DEN
  push_cast at hall_sum ⊢
  linarith only [hz0_eq, hall_sum]

/-! ### Zero-Frequency, Near-Origin `(0, 1]`, and Asymptotic Tail `[sTail², ∞)` Soundness -/

private theorem sumAlpha_toReal8D (rs : List RationalRadius) :
    (sumAlpha rs).toReal = (rs.map fun r => r.alpha.toReal).sum := by
  induction rs with
  | nil => simp [sumAlpha]
  | cons r rest ih => simp [sumAlpha, sAdd_toReal, ih]

theorem toDualProfile_zero_ge_one {cert : GlobalCert8D} (h : checkGlobalCert8D cert = true) :
    1 ≤ cert.toDualProfile 0 := by
  rcases checkGlobalCert8D_unpack h with ⟨_, _, _, _, _, _, _, hh0, _, _, _, _, _⟩
  have hsc := scaledRadial_eq_mul_toDualProfile h 0
  have hg0 : cert.scaledRadial 0 =
      (sAdd (sOfNat cert.z0_2)
        (sAdd (sMulNat cert.c4 2) (sAdd (sMulNat cert.c6 2) (sumAlpha cert.rads)))).toReal := by
    unfold GlobalCert8D.scaledRadial
    simp only [omega4_zero, omega6_zero, mul_zero, omega8_zero, mul_one,
      sAdd_toReal, sOfNat_toReal, sMulNat_toReal, Nat.cast_ofNat, sumAlpha_toReal8D]
    ring
  rw [← hg0, hsc] at hh0
  have hw2 : (0 : ℝ) < (W2_DEN : ℝ) := by unfold W2_DEN; positivity
  nlinarith

private theorem sumRadiiQuadUb8D_bound (rs : List RationalRadius)
    (hrs : checkAllRadii11D rs = true) (t : ℝ) :
    |(rs.map fun r => r.alpha.toReal * (omega8 (radToReal r * t) - 1)).sum| ≤
      (sumRadiiQuadUb8D rs : ℝ) * t ^ 2 := by
  induction rs with
  | nil => simp [sumRadiiQuadUb8D]
  | cons r rest ih =>
    unfold checkAllRadii11D at hrs; rw [Bool.and_eq_true] at hrs
    have hr_ok := checkRationalRadius_unpack hrs.1
    simp only [List.map_cons, List.sum_cons, sumRadiiQuadUb8D, nat_add_def, nat_mul_def,
      Nat.cast_add]
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih hrs.2))
    rw [abs_mul, abs_sInt_toReal]
    calc (r.alpha.mag : ℝ) * |omega8 (radToReal r * t) - 1|
      _ ≤ (r.alpha.mag : ℝ) * ((radToReal r * t) ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left (abs_omega8_sub_one_le _) (Nat.cast_nonneg _)
      _ = (((r.alpha.mag * (r.rNum * r.rNum) : Nat) : ℝ) /
            ((16 * (r.rDen * r.rDen) : Nat) : ℝ)) * t ^ 2 := by
          unfold radToReal; push_cast; ring
      _ ≤ (cdivNat (r.alpha.mag * (r.rNum * r.rNum)) (16 * (r.rDen * r.rDen)) : ℝ) * t ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
          exact div_le_cdivNat _ _ (Nat.mul_pos (by norm_num) (Nat.mul_pos hr_ok.2.1 hr_ok.2.1))

theorem toDualProfile_nonneg_near_origin {cert : GlobalCert8D}
    (h : checkGlobalCert8D cert = true) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ cert.toDualProfile t := by
  rcases checkGlobalCert8D_unpack h with
    ⟨_, _, hrads, _, _, _, _, _, hq1, hq2, _, _, _⟩
  have hsc_t := scaledRadial_eq_mul_toDualProfile h t
  have hsc_0 := scaledRadial_eq_mul_toDualProfile h 0
  have hg0_ge : (W2_DEN : ℝ) ≤ cert.scaledRadial 0 := by
    rw [hsc_0]
    have h1 := toDualProfile_zero_ge_one h
    have hw2 : (0 : ℝ) ≤ (W2_DEN : ℝ) := by unfold W2_DEN; positivity
    exact le_mul_of_one_le_right hw2 h1
  have hlist :
      (cert.rads.map fun r => r.alpha.toReal * omega8 (radToReal r * t)).sum -
        (cert.rads.map fun r => r.alpha.toReal).sum =
      (cert.rads.map fun r => r.alpha.toReal * (omega8 (radToReal r * t) - 1)).sum := by
    induction cert.rads with
    | nil => simp
    | cons r rest ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith [ih]
  have hdiff_eq :
      cert.scaledRadial t - cert.scaledRadial 0 =
        (2 * cert.c4.toReal) * (omega4 t - 1) +
        ((2 * cert.c6.toReal) * (omega6 t - 1) +
          (cert.rads.map fun r => r.alpha.toReal * (omega8 (radToReal r * t) - 1)).sum) := by
    unfold GlobalCert8D.scaledRadial
    simp only [omega4_zero, omega6_zero, mul_zero, omega8_zero, mul_one]
    linarith [hlist]
  have hc4_mag : |2 * cert.c4.toReal| = ((sMulNat cert.c4 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc6_mag : |2 * cert.c6.toReal| = ((sMulNat cert.c6 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hb4 : |(2 * cert.c4.toReal) * (omega4 t - 1)| ≤
      (cdivNat (sMulNat cert.c4 2).mag 8 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc4_mag]
    calc ((sMulNat cert.c4 2).mag : ℝ) * |omega4 t - 1|
      _ ≤ ((sMulNat cert.c4 2).mag : ℝ) * (t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left (abs_omega4_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.c4 2).mag : ℝ) / (8 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.c4 2).mag 8 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 8 (by omega)) (sq_nonneg t)
  have hb6 : |(2 * cert.c6.toReal) * (omega6 t - 1)| ≤
      (cdivNat (sMulNat cert.c6 2).mag 12 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc6_mag]
    calc ((sMulNat cert.c6 2).mag : ℝ) * |omega6 t - 1|
      _ ≤ ((sMulNat cert.c6 2).mag : ℝ) * (t ^ 2 / 12) :=
          mul_le_mul_of_nonneg_left (abs_omega6_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.c6 2).mag : ℝ) / (12 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.c6 2).mag 12 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 12 (by omega)) (sq_nonneg t)
  have hb8 := sumRadiiQuadUb8D_bound cert.rads hrads t
  have hdiff_abs : |cert.scaledRadial t - cert.scaledRadial 0| ≤
      (calcMQuadUb8D (sMulNat cert.c4 2).mag (sMulNat cert.c6 2).mag cert.rads : ℝ) * t ^ 2 := by
    rw [hdiff_eq]
    unfold calcMQuadUb8D
    simp only [nat_add_def, Nat.cast_add]
    have h1 := (abs_add_le ((2 * cert.c4.toReal) * (omega4 t - 1))
      ((2 * cert.c6.toReal) * (omega6 t - 1) +
        (cert.rads.map fun r => r.alpha.toReal * (omega8 (radToReal r * t) - 1)).sum)).trans
      (add_le_add hb4 ((abs_add_le _ _).trans (add_le_add hb6 hb8)))
    linarith
  have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith [ht0, ht1]
  have hm_le : (calcMQuadUb8D (sMulNat cert.c4 2).mag (sMulNat cert.c6 2).mag cert.rads : ℝ) * t ^ 2 ≤
      (W2_DEN : ℝ) := by
    have h1 : (calcMQuadUb8D (sMulNat cert.c4 2).mag (sMulNat cert.c6 2).mag cert.rads : ℝ) ≤
        (W2_DEN : ℝ) := by exact_mod_cast (hq1.trans hq2)
    calc (calcMQuadUb8D (sMulNat cert.c4 2).mag (sMulNat cert.c6 2).mag cert.rads : ℝ) * t ^ 2
      _ ≤ (calcMQuadUb8D (sMulNat cert.c4 2).mag (sMulNat cert.c6 2).mag cert.rads : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left ht2_le1 (Nat.cast_nonneg _)
      _ ≤ (W2_DEN : ℝ) := by linarith
  have hsc_nn : 0 ≤ cert.scaledRadial t := by
    have hlo := (abs_le.mp (hdiff_abs.trans hm_le)).1
    linarith
  rw [hsc_t] at hsc_nn
  exact nonneg_of_mul_nonneg_right hsc_nn (by unfold W2_DEN; positivity)

private theorem le_minNat_of_le {x : ℝ} {a b : Nat} (ha : x ≤ (a : ℝ)) (hb : x ≤ (b : ℝ)) :
    x ≤ (minNat a b : ℝ) := by
  unfold minNat
  split_ifs <;> assumption

private theorem sumRadiiTailUb8D_bound {tTail : Nat} (htTail : 1 ≤ tTail)
    {t : ℝ} (ht : (tTail : ℝ) ≤ t)
    (rs : List RationalRadius) (hrs : checkAllRadii11D rs = true) :
    |(rs.map fun r => r.alpha.toReal * omega8 (radToReal r * t)).sum| ≤
      (sumRadiiTailUb8D tTail rs : ℝ) := by
  induction rs with
  | nil => simp [sumRadiiTailUb8D]
  | cons r rest ih =>
    unfold checkAllRadii11D at hrs; rw [Bool.and_eq_true] at hrs
    rcases checkRationalRadius_unpack hrs.1 with ⟨hrNum, hrDen, _, _, _⟩
    simp only [List.map_cons, List.sum_cons, sumRadiiTailUb8D, nat_add_def, nat_mul_def,
      Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih hrs.2))
    rw [abs_mul, abs_sInt_toReal]
    have htriv : (r.alpha.mag : ℝ) * |omega8 (radToReal r * t)| ≤ (r.alpha.mag : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_omega8_le_one _)
    by_cases h4 : 4 * r.rDen ≤ r.rNum * tTail
    · have hble : Nat.ble (4 * r.rDen) (r.rNum * tTail) = true := Nat.ble_eq.mpr h4
      simp only [hble, ↓reduceIte]
      refine le_minNat_of_le htriv ?_
      have hrDen_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hrDen)
      have hr_pos : 0 < radToReal r := by unfold radToReal; positivity
      have h4R : (4 : ℝ) ≤ radToReal r * (tTail : ℝ) := by
        unfold radToReal
        rw [div_mul_eq_mul_div, le_div_iff₀ hrDen_pos]
        exact_mod_cast h4
      have hrt4 : (4 : ℝ) ≤ radToReal r * t :=
        h4R.trans (mul_le_mul_of_nonneg_left ht hr_pos.le)
      have hcube_mono : (radToReal r * (tTail : ℝ)) ^ 3 ≤ (radToReal r * t) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_left ht hr_pos.le) 3
      have hpt_pos : 1 ≤ (r.rNum * tTail) * (r.rNum * tTail) * (r.rNum * tTail) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hrNum htTail) (Nat.mul_pos hrNum htTail))
          (Nat.mul_pos hrNum htTail)
      have hom8_tail : |omega8 (radToReal r * t)| ≤ 24 / (radToReal r * (tTail : ℝ)) ^ 3 :=
        (abs_omega8_le_twentyfour_div_cube hrt4).trans
          (div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) 3) hcube_mono)
      have hptR_pos : (0 : ℝ) < (r.rNum : ℝ) * (tTail : ℝ) := by positivity
      calc (r.alpha.mag : ℝ) * |omega8 (radToReal r * t)|
        _ ≤ (r.alpha.mag : ℝ) * (24 / (radToReal r * (tTail : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left hom8_tail (Nat.cast_nonneg _)
        _ = ((r.alpha.mag * (24 * (r.rDen * r.rDen * r.rDen)) : Nat) : ℝ) /
              (((r.rNum * tTail) * (r.rNum * tTail) * (r.rNum * tTail) : Nat) : ℝ) := by
            unfold radToReal
            push_cast
            field_simp [hrDen_pos.ne', hptR_pos.ne']
        _ ≤ (cdivNat (r.alpha.mag * (24 * (r.rDen * r.rDen * r.rDen)))
              ((r.rNum * tTail) * (r.rNum * tTail) * (r.rNum * tTail)) : ℝ) :=
            div_le_cdivNat _ _ hpt_pos
    · have hble : Nat.ble (4 * r.rDen) (r.rNum * tTail) = false :=
        Bool.eq_false_iff.mpr fun h => h4 (Nat.ble_eq.mp h)
      rw [hble]
      simpa using htriv

theorem toDualProfile_nonneg_tail {cert : GlobalCert8D}
    (h : checkGlobalCert8D cert = true) {t : ℝ}
    (ht : ((cert.sTail * cert.sTail : Nat) : ℝ) ≤ t) :
    0 ≤ cert.toDualProfile t := by
  rcases checkGlobalCert8D_unpack h with
    ⟨hs4, _, hrads, _, _, _, _, _, _, _, _, _, htail⟩
  have htTail_nat : 16 ≤ cert.sTail * cert.sTail := by nlinarith
  have ht16 : (16 : ℝ) ≤ t := by
    have h16 : (16 : ℝ) ≤ ((cert.sTail * cert.sTail : Nat) : ℝ) := by exact_mod_cast htTail_nat
    exact h16.trans ht
  have ht4 : (4 : ℝ) ≤ t := by linarith [ht16]
  have hs_pos : (0 : ℝ) < (cert.sTail : ℝ) := by exact_mod_cast (by omega : 0 < cert.sTail)
  have hs_le_sqrt : (cert.sTail : ℝ) ≤ Real.sqrt t := by
    calc (cert.sTail : ℝ) = Real.sqrt ((cert.sTail : ℝ) ^ 2) :=
          (Real.sqrt_sq hs_pos.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (by push_cast at ht; nlinarith)
  have hs2_le_t : (cert.sTail : ℝ) ^ 2 ≤ t := by push_cast at ht; nlinarith
  have hs3_le : (cert.sTail : ℝ) ^ 3 ≤ t * Real.sqrt t := by
    have : (cert.sTail : ℝ) ^ 3 = (cert.sTail : ℝ) ^ 2 * (cert.sTail : ℝ) := by ring
    rw [this]
    exact mul_le_mul hs2_le_t hs_le_sqrt hs_pos.le (by linarith)
  have hs5_le : (cert.sTail : ℝ) ^ 5 ≤ t ^ 2 * Real.sqrt t := by
    have hs4_le : (cert.sTail : ℝ) ^ 4 ≤ t ^ 2 := by
      calc (cert.sTail : ℝ) ^ 4 = ((cert.sTail : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ t ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hs2_le_t 2
    have : (cert.sTail : ℝ) ^ 5 = (cert.sTail : ℝ) ^ 4 * (cert.sTail : ℝ) := by ring
    rw [this]
    exact mul_le_mul hs4_le hs_le_sqrt hs_pos.le (sq_nonneg t)
  have hc4_mag : |2 * cert.c4.toReal| = ((sMulNat cert.c4 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc6_mag : |2 * cert.c6.toReal| = ((sMulNat cert.c6 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hs3_nat : 1 ≤ (cert.sTail * cert.sTail) * cert.sTail := by nlinarith
  have hs5_nat : 1 ≤ ((cert.sTail * cert.sTail) * cert.sTail) * (cert.sTail * cert.sTail) :=
    Nat.mul_pos hs3_nat (by omega)
  have hb4 : |(2 * cert.c4.toReal) * omega4 t| ≤
      (cdivNat (2 * (sMulNat cert.c4 2).mag) ((cert.sTail * cert.sTail) * cert.sTail) : ℝ) := by
    rw [abs_mul, hc4_mag]
    have hom4 : |omega4 t| ≤ 2 / (cert.sTail : ℝ) ^ 3 :=
      (abs_omega4_le_two_div_x_sqrt ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 3) hs3_le)
    calc ((sMulNat cert.c4 2).mag : ℝ) * |omega4 t|
      _ ≤ ((sMulNat cert.c4 2).mag : ℝ) * (2 / (cert.sTail : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hom4 (Nat.cast_nonneg _)
      _ = ((2 * (sMulNat cert.c4 2).mag : Nat) : ℝ) /
            (((cert.sTail * cert.sTail) * cert.sTail : Nat) : ℝ) := by push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hs3_nat
  have hb6 : |(2 * cert.c6.toReal) * omega6 t| ≤
      (cdivNat (8 * (sMulNat cert.c6 2).mag)
        (((cert.sTail * cert.sTail) * cert.sTail) * (cert.sTail * cert.sTail)) : ℝ) := by
    rw [abs_mul, hc6_mag]
    have hom6 : |omega6 t| ≤ 8 / (cert.sTail : ℝ) ^ 5 :=
      (abs_omega6_le_eight_div_sq_sqrt ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 5) hs5_le)
    calc ((sMulNat cert.c6 2).mag : ℝ) * |omega6 t|
      _ ≤ ((sMulNat cert.c6 2).mag : ℝ) * (8 / (cert.sTail : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left hom6 (Nat.cast_nonneg _)
      _ = ((8 * (sMulNat cert.c6 2).mag : Nat) : ℝ) /
            ((((cert.sTail * cert.sTail) * cert.sTail) * (cert.sTail * cert.sTail) : Nat) : ℝ) := by
          push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hs5_nat
  have hb8 := sumRadiiTailUb8D_bound (by omega : 1 ≤ cert.sTail * cert.sTail) ht cert.rads hrads
  have hrem_le :
      |(2 * cert.c4.toReal) * omega4 t +
        ((2 * cert.c6.toReal) * omega6 t +
          (cert.rads.map fun r => r.alpha.toReal * omega8 (radToReal r * t)).sum)| ≤
      (cert.z0_2 : ℝ) := by
    have htri := (abs_add_le ((2 * cert.c4.toReal) * omega4 t)
      ((2 * cert.c6.toReal) * omega6 t +
        (cert.rads.map fun r => r.alpha.toReal * omega8 (radToReal r * t)).sum)).trans
      (add_le_add hb4 ((abs_add_le _ _).trans (add_le_add hb6 hb8)))
    have htailR : (calcTailUb8D (sMulNat cert.c4 2).mag (sMulNat cert.c6 2).mag cert.sTail cert.rads : ℝ) ≤
        (cert.z0_2 : ℝ) := by exact_mod_cast htail
    unfold calcTailUb8D at htailR
    simp only [nat_add_def, nat_mul_def, Nat.cast_add] at htailR
    linarith
  have hsc_nn : 0 ≤ cert.scaledRadial t := by
    unfold GlobalCert8D.scaledRadial
    have hlo := (abs_le.mp hrem_le).1
    linarith
  rw [scaledRadial_eq_mul_toDualProfile h t] at hsc_nn
  exact nonneg_of_mul_nonneg_right hsc_nn (by unfold W2_DEN; positivity)

/-! ### Midpoint 2nd-Order Taylor Interval Soundness (`checkMidpointAt8D_sound`) -/

private theorem accumRadiiMidpoint8D_induct {t0Num tLoNum : Nat}
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM) (htLo1 : 1024 ≤ tLoNum)
    {t : ℝ} (ht_lo : (tLoNum : ℝ) / 1024 ≤ t) (ht0_lo : (tLoNum : ℝ) / 1024 ≤ (t0Num : ℝ) / 1024) :
    let t₀ : ℝ := (t0Num : ℝ) / 1024
    let t_lo : ℝ := (tLoNum : ℝ) / 1024
    ∀ (rs : List RationalRadius) (gAcc lAcc : SInt) (constAcc decayAcc : Nat)
      (gBase lBase errGBase errLBase remBase : ℝ),
      checkAllRadii11D rs = true →
      |gAcc.toReal - (B_LO : ℝ) * gBase| ≤ errGBase →
      |lAcc.toReal - (B_LO : ℝ) * lBase| ≤ errLBase →
      |remBase| ≤ ((constAcc : ℝ) + (decayAcc : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 →
      let (ok, gOut, lOut, constOut, decayOut) :=
        accumRadiiMidpoint8D t0Num tLoNum rs gAcc lAcc constAcc decayAcc
      ok = true →
        |gOut.toReal - (B_LO : ℝ) *
            (gBase + (rs.map fun r => r.alpha.toReal * omega8 (radToReal r * t₀)).sum)| ≤
          errGBase + 25 * (sumAlphaMag rs : ℝ) ∧
        |lOut.toReal - (B_LO : ℝ) *
            (lBase + (rs.map fun r =>
              6 * r.alpha.toReal * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀))).sum)| ≤
          errLBase + 360 * (sumAlphaMag rs : ℝ) ∧
        |remBase + (rs.map fun r =>
            r.alpha.toReal *
              (omega8 (radToReal r * t) -
                (omega8 (radToReal r * t₀) +
                  (6 * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)) / t₀) *
                    (t - t₀)))).sum| ≤
          ((constOut : ℝ) + (decayOut : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
  dsimp only
  set t₀ : ℝ := (t0Num : ℝ) / 1024
  set t_lo : ℝ := (tLoNum : ℝ) / 1024
  have ht_lo_pos : 0 < t_lo := by
    dsimp only [t_lo]
    have : (1024 : ℝ) ≤ (tLoNum : ℝ) := by exact_mod_cast htLo1
    linarith
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ht_lo_pos ht0_lo
  intro rs
  induction rs with
  | nil =>
    intro gAcc lAcc constAcc decayAcc gBase lBase errGBase errLBase remBase _ hg hl hrem hok
    simp only [accumRadiiMidpoint8D, List.map_nil, List.sum_nil, add_zero, sumAlphaMag,
      Nat.cast_zero, mul_zero] at hok ⊢
    exact ⟨hg, hl, hrem⟩
  | cons r rest ih =>
    intro gAcc lAcc constAcc decayAcc gBase lBase errGBase errLBase remBase hrs hg hl hrem
    unfold checkAllRadii11D at hrs; rw [Bool.and_eq_true] at hrs
    rcases checkRationalRadius_bounds hrs.1 with ⟨hrDen, hr_pos, hr_lo, hr_hi⟩
    unfold accumRadiiMidpoint8D
    dsimp only
    have heval : ∀ {ok_o : Bool} {om6_o om8_o : SInt},
        evalOm6Om8Nat r.rNum r.rDen r.rHi t0Num = (ok_o, om6_o, om8_o) →
        ok_o = true →
        |om6_o.toReal - (B_LO : ℝ) * omega6 (((r.rNum : ℝ) / (r.rDen : ℝ)) * ((t0Num : ℝ) / 1024))| ≤ 35 ∧
        |om8_o.toReal - (B_LO : ℝ) * omega8 (((r.rNum : ℝ) / (r.rDen : ℝ)) * ((t0Num : ℝ) / 1024))| ≤ 25 :=
      fun h hok => evalOm6Om8Nat_sound hrDen hr_lo hr_hi ht0 h hok
    generalize evalOm6Om8Nat r.rNum r.rDen r.rHi t0Num = ev at heval ⊢
    rcases ev with ⟨ok1, om6_v, om8_v⟩
    by_cases hok1 : ok1 = true
    · simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases heval rfl hok1 with ⟨hom6_err, hom8_err⟩
      change |om6_v.toReal - (B_LO : ℝ) * omega6 (radToReal r * t₀)| ≤ 35 at hom6_err
      change |om8_v.toReal - (B_LO : ℝ) * omega8 (radToReal r * t₀)| ≤ 25 at hom8_err
      set gNext := sAdd gAcc (sMul r.alpha om8_v)
      set lNext := sAdd lAcc (sMul (sMulNat r.alpha 6) (sAdd om6_v (sNeg om8_v)))
      have hgNext :
          |gNext.toReal - (B_LO : ℝ) * (gBase + r.alpha.toReal * omega8 (radToReal r * t₀))| ≤
            errGBase + 25 * (r.alpha.mag : ℝ) := by
        dsimp only [gNext]
        rw [sAdd_toReal, sMul_toReal]
        have hrew :
            (gAcc.toReal + r.alpha.toReal * om8_v.toReal) -
              (B_LO : ℝ) * (gBase + r.alpha.toReal * omega8 (radToReal r * t₀)) =
            (gAcc.toReal - (B_LO : ℝ) * gBase) +
              r.alpha.toReal * (om8_v.toReal - (B_LO : ℝ) * omega8 (radToReal r * t₀)) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans (add_le_add hg ?_)
        rw [abs_mul, abs_sInt_toReal, mul_comm 25]
        exact mul_le_mul_of_nonneg_left hom8_err (Nat.cast_nonneg _)
      have hlNext :
          |lNext.toReal - (B_LO : ℝ) *
              (lBase + 6 * r.alpha.toReal *
                (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)))| ≤
            errLBase + 360 * (r.alpha.mag : ℝ) := by
        dsimp only [lNext]
        rw [sAdd_toReal, sMul_toReal, sMulNat_toReal, sAdd_toReal, sNeg_toReal]
        simp only [Nat.cast_ofNat]
        have hrew :
            (lAcc.toReal + (r.alpha.toReal * 6) * (om6_v.toReal + -om8_v.toReal)) -
              (B_LO : ℝ) *
                (lBase + 6 * r.alpha.toReal *
                  (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀))) =
            (lAcc.toReal - (B_LO : ℝ) * lBase) +
              (6 * r.alpha.toReal) *
                ((om6_v.toReal - (B_LO : ℝ) * omega6 (radToReal r * t₀)) -
                 (om8_v.toReal - (B_LO : ℝ) * omega8 (radToReal r * t₀))) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans (add_le_add hl ?_)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_sInt_toReal]
        have hsub60 :
            |(om6_v.toReal - (B_LO : ℝ) * omega6 (radToReal r * t₀)) -
             (om8_v.toReal - (B_LO : ℝ) * omega8 (radToReal r * t₀))| ≤ 60 := by
          linarith [abs_sub (om6_v.toReal - (B_LO : ℝ) * omega6 (radToReal r * t₀))
                            (om8_v.toReal - (B_LO : ℝ) * omega8 (radToReal r * t₀))]
        nlinarith [Nat.cast_nonneg (α := ℝ) r.alpha.mag]
      -- Slope identity: omega8Deriv (r * t₀) * (r * (t - t₀)) = (6 * (omega6 - omega8) / t₀) * (t - t₀)
      have hslope_r :
          omega8Deriv (radToReal r * t₀) * (radToReal r * (t - t₀)) =
            (6 * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)) / t₀) * (t - t₀) := by
        have hrt0_ne : radToReal r * t₀ ≠ 0 := mul_ne_zero hr_pos.ne' ht₀_pos.ne'
        have hd8 := mul_omega8Deriv_eq (radToReal r * t₀)
        have hd8' : omega8Deriv (radToReal r * t₀) =
            6 * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)) / (radToReal r * t₀) := by
          rw [eq_div_iff hrt0_ne, mul_comm]; exact hd8
        rw [hd8']
        field_simp [hr_pos.ne', ht₀_pos.ne']
      set remTerm : ℝ :=
        r.alpha.toReal *
          (omega8 (radToReal r * t) -
            (omega8 (radToReal r * t₀) +
              (6 * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)) / t₀) * (t - t₀)))
      have hremTerm_eq :
          remTerm =
            r.alpha.toReal *
              (omega8 (radToReal r * t) -
                (omega8 (radToReal r * t₀) +
                  omega8Deriv (radToReal r * t₀) * (radToReal r * t - radToReal r * t₀))) := by
        dsimp only [remTerm]
        rw [← mul_sub (radToReal r) t t₀, hslope_r]
      by_cases hdec16 : Nat.mul (Nat.mul 16 T_GRID) r.rDen ≤ Nat.mul r.rNum tLoNum
      · have hble : Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) = true :=
          Nat.ble_eq.mpr hdec16
        simp only [hble, ↓reduceIte]
        have hy_lo16 : (16 : ℝ) ≤ radToReal r * t_lo := by
          unfold radToReal
          dsimp only [t_lo]
          have hrDen_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hrDen)
          have hcast : (16 : ℝ) * 1024 * (r.rDen : ℝ) ≤ (r.rNum : ℝ) * (tLoNum : ℝ) := by
            unfold T_GRID at hdec16; simp only [nat_mul_def] at hdec16; exact_mod_cast hdec16
          rw [div_mul_div_comm, le_div_iff₀ (mul_pos hrDen_pos (by norm_num))]
          linarith
        have hrem_r : |remTerm| ≤ ((r.alpha.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
          rw [hremTerm_eq, abs_mul, abs_sInt_toReal]
          have htay := abs_omega8_taylor1_sub_le_decay16 hy_lo16
            (mul_le_mul_of_nonneg_left ht0_lo hr_pos.le)
            (mul_le_mul_of_nonneg_left ht_lo hr_pos.le)
          calc (r.alpha.mag : ℝ) *
                |omega8 (radToReal r * t) -
                  (omega8 (radToReal r * t₀) +
                    omega8Deriv (radToReal r * t₀) * (radToReal r * t - radToReal r * t₀))|
            _ ≤ (r.alpha.mag : ℝ) *
                  ((1 / (radToReal r * t_lo) ^ 2) * (radToReal r * t - radToReal r * t₀) ^ 2) :=
                mul_le_mul_of_nonneg_left htay (Nat.cast_nonneg _)
            _ = ((r.alpha.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
                field_simp [hr_pos.ne', ht_lo_pos.ne']
        have hremNext :
            |remBase + remTerm| ≤
              ((constAcc : ℝ) + (Nat.add decayAcc r.alpha.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
          simp only [nat_add_def, Nat.cast_add]
          calc |remBase + remTerm|
            _ ≤ |remBase| + |remTerm| := abs_add_le _ _
            _ ≤ ((constAcc : ℝ) + (decayAcc : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 +
                  ((r.alpha.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := add_le_add hrem hrem_r
            _ = ((constAcc : ℝ) + ((decayAcc : ℝ) + (r.alpha.mag : ℝ)) / t_lo ^ 2) * (t - t₀) ^ 2 := by
                field_simp [ht_lo_pos.ne']; ring
        have hstep := ih gNext lNext constAcc (Nat.add decayAcc r.alpha.mag)
          (gBase + r.alpha.toReal * omega8 (radToReal r * t₀))
          (lBase + 6 * r.alpha.toReal * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)))
          (errGBase + 25 * (r.alpha.mag : ℝ))
          (errLBase + 360 * (r.alpha.mag : ℝ))
          (remBase + remTerm)
          hrs.2 hgNext hlNext hremNext
        generalize accumRadiiMidpoint8D t0Num tLoNum rest gNext lNext constAcc
          (Nat.add decayAcc r.alpha.mag) = resOut at hstep ⊢
        rcases resOut with ⟨okOut, gOut, lOut, constOut, decayOut⟩
        intro hokOut
        rcases hstep hokOut with ⟨h1, h2, h3⟩
        simp only [List.map_cons, List.sum_cons, sumAlphaMag, nat_add_def, Nat.cast_add]
        refine ⟨?_, ?_, ?_⟩
        · rw [← add_assoc gBase]; linarith
        · rw [← add_assoc lBase]; linarith
        · rw [← add_assoc remBase]; exact h3
      · have hble : Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) = false :=
          Bool.eq_false_iff.mpr fun h => hdec16 (Nat.ble_eq.mp h)
        rw [hble]
        simp only [Bool.false_eq_true, ↓reduceIte]
        set rCurv : Nat := cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                                   (Nat.mul 4 (Nat.mul r.rDen r.rDen))
        have hrem_r : |remTerm| ≤ (rCurv : ℝ) * (t - t₀) ^ 2 := by
          rw [hremTerm_eq, abs_mul, abs_sInt_toReal]
          have htay := abs_omega8_taylor1_sub_le (radToReal r * t₀) (radToReal r * t)
          have hrDen_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hrDen)
          calc (r.alpha.mag : ℝ) *
                |omega8 (radToReal r * t) -
                  (omega8 (radToReal r * t₀) +
                    omega8Deriv (radToReal r * t₀) * (radToReal r * t - radToReal r * t₀))|
            _ ≤ (r.alpha.mag : ℝ) * ((1 / 4 : ℝ) * (radToReal r * t - radToReal r * t₀) ^ 2) :=
                mul_le_mul_of_nonneg_left htay (Nat.cast_nonneg _)
            _ = (((Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum) : Nat) : ℝ) /
                  ((Nat.mul 4 (Nat.mul r.rDen r.rDen) : Nat) : ℝ)) * (t - t₀) ^ 2 := by
                unfold radToReal
                simp only [nat_mul_def]
                push_cast
                field_simp [hrDen_pos.ne']
            _ ≤ (rCurv : ℝ) * (t - t₀) ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                dsimp only [rCurv]
                simp only [nat_mul_def]
                exact div_le_cdivNat _ _ (Nat.mul_pos (by omega) (Nat.mul_pos hrDen hrDen))
        have hremNext :
            |remBase + remTerm| ≤
              ((Nat.add constAcc rCurv : ℝ) + (decayAcc : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
          simp only [nat_add_def, Nat.cast_add]
          calc |remBase + remTerm|
            _ ≤ |remBase| + |remTerm| := abs_add_le _ _
            _ ≤ ((constAcc : ℝ) + (decayAcc : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 +
                  (rCurv : ℝ) * (t - t₀) ^ 2 := add_le_add hrem hrem_r
            _ = (((constAcc : ℝ) + (rCurv : ℝ)) + (decayAcc : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
                ring
        have hstep := ih gNext lNext (Nat.add constAcc rCurv) decayAcc
          (gBase + r.alpha.toReal * omega8 (radToReal r * t₀))
          (lBase + 6 * r.alpha.toReal * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)))
          (errGBase + 25 * (r.alpha.mag : ℝ))
          (errLBase + 360 * (r.alpha.mag : ℝ))
          (remBase + remTerm)
          hrs.2 hgNext hlNext hremNext
        generalize accumRadiiMidpoint8D t0Num tLoNum rest gNext lNext (Nat.add constAcc rCurv)
          decayAcc = resOut at hstep ⊢
        rcases resOut with ⟨okOut, gOut, lOut, constOut, decayOut⟩
        intro hokOut
        rcases hstep hokOut with ⟨h1, h2, h3⟩
        simp only [List.map_cons, List.sum_cons, sumAlphaMag, nat_add_def, Nat.cast_add]
        refine ⟨?_, ?_, ?_⟩
        · rw [← add_assoc gBase]; linarith
        · rw [← add_assoc lBase]; linarith
        · rw [← add_assoc remBase]; exact h3
    · have hfalse : ok1 = false := Bool.eq_false_iff.mpr hok1
      simp [hfalse]

/-- **Soundness of `checkMidpointAt8D` on `[(t0Num - hNum) / 1024, (t0Num + hNum) / 1024]`**. -/
theorem checkMidpointAt8D_sound {cert : GlobalCert8D}
    (hcert : checkGlobalCert8D cert = true) {t0Num hNum : Nat}
    (hmid : checkMidpointAt8D cert t0Num hNum = true)
    {t : ℝ} (ht_lo : ((t0Num : ℝ) - (hNum : ℝ)) / 1024 ≤ t)
    (ht_hi : t ≤ ((t0Num : ℝ) + (hNum : ℝ)) / 1024) :
    0 ≤ cert.toDualProfile t := by
  rcases checkGlobalCert8D_unpack hcert with
    ⟨_, htTail_max, hrads, _, _, _, _, _, _, _, herrG_le, herrL_le, _⟩
  unfold checkMidpointAt8D at hmid
  dsimp only at hmid
  by_cases hguard :
      (Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul (Nat.mul cert.sTail cert.sTail) T_GRID)) = true
  · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def, nat_mul_def] at hguard
    rcases hguard with ⟨⟨_, htLo_ge⟩, htHi_le⟩
    have hTG : T_GRID = 1024 := rfl
    rw [hTG] at htLo_ge htHi_le
    set tLoNum : Nat := Nat.sub t0Num hNum
    have htLo1024 : 1024 ≤ tLoNum := by dsimp only [tLoNum]; simp only [nat_sub_def]; omega
    have ht0_max : t0Num ≤ T_TAIL_MAX_NUM := by
      unfold T_TAIL_MAX at htTail_max
      unfold T_TAIL_MAX_NUM
      omega
    have hu_sound : ∀ {ok_u : Bool} {j2_u om4_u om6_u : SInt},
        evalUnitBessel8D t0Num = (ok_u, j2_u, om4_u, om6_u) →
        ok_u = true →
        |j2_u.toReal - (B_LO : ℝ) * besselJ 2 ((t0Num : ℝ) / 1024)| ≤ 200 ∧
        |om4_u.toReal - (B_LO : ℝ) * omega4 ((t0Num : ℝ) / 1024)| ≤ 60 ∧
        |om6_u.toReal - (B_LO : ℝ) * omega6 ((t0Num : ℝ) / 1024)| ≤ 35 :=
      fun h hok => evalUnitBessel8D_sound ht0_max h hok
    generalize evalUnitBessel8D t0Num = uRes at hu_sound hmid
    rcases uRes with ⟨uOk, j2_1, om4_1, om6_1⟩
    dsimp only at hmid
    by_cases huOk : uOk = true
    · simp only [huOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
      rcases hu_sound rfl huOk with ⟨hj2_err, hom4_err, hom6_err⟩
      set t₀ : ℝ := (t0Num : ℝ) / 1024
      set t_lo : ℝ := (tLoNum : ℝ) / 1024
      set h : ℝ := (hNum : ℝ) / 1024
      have ht_lo_eq : ((t0Num : ℝ) - (hNum : ℝ)) / 1024 = t_lo := by
        dsimp only [t_lo, tLoNum]
        simp only [nat_sub_def]
        rw [Nat.cast_sub (by omega : hNum ≤ t0Num)]
      have ht_lo' : t_lo ≤ t := by rwa [← ht_lo_eq]
      have ht0_lo : t_lo ≤ t₀ := by
        dsimp only [t_lo, t₀, tLoNum]
        simp only [nat_sub_def]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le t0Num hNum) (by norm_num)
      have ht_lo_pos : 0 < t_lo := by
        dsimp only [t_lo]
        have : (1024 : ℝ) ≤ (tLoNum : ℝ) := by exact_mod_cast htLo1024
        linarith
      have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ht_lo_pos ht0_lo
      have habs_dt : |t - t₀| ≤ h := by
        dsimp only [t₀, h]
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      -- Unit-radius base initialization errors and remainders
      set c6_2 : SInt := sMulNat cert.c6 2
      set c4_2 : SInt := sMulNat cert.c4 2
      set gInit : SInt := sAdd (sOfNat (Nat.mul cert.z0_2 B_LO))
                            (sAdd (sMul c4_2 om4_1) (sMul c6_2 om6_1))
      set lInit : SInt := sAdd (sMul (sNeg (sMulNat c4_2 2)) j2_1)
                            (sMul (sMulNat c6_2 4) (sAdd om4_1 (sNeg om6_1)))
      set gBase0 : ℝ := (cert.z0_2 : ℝ) + (2 * cert.c4.toReal) * omega4 t₀ +
        (2 * cert.c6.toReal) * omega6 t₀
      set lBase0 : ℝ := -2 * (2 * cert.c4.toReal) * besselJ 2 t₀ +
        4 * (2 * cert.c6.toReal) * (omega4 t₀ - omega6 t₀)
      have hc4_toReal : c4_2.toReal = 2 * cert.c4.toReal := by
        dsimp only [c4_2]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
      have hc6_toReal : c6_2.toReal = 2 * cert.c6.toReal := by
        dsimp only [c6_2]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
      have hgInit_err :
          |gInit.toReal - (B_LO : ℝ) * gBase0| ≤
            60 * (c4_2.mag : ℝ) + 35 * (c6_2.mag : ℝ) := by
        dsimp only [gInit, gBase0]
        simp only [sAdd_toReal, sOfNat_toReal, sMul_toReal, nat_mul_def, Nat.cast_mul,
          hc4_toReal, hc6_toReal]
        have hrew :
            ((cert.z0_2 : ℝ) * (B_LO : ℝ) +
              ((2 * cert.c4.toReal) * om4_1.toReal + (2 * cert.c6.toReal) * om6_1.toReal)) -
              (B_LO : ℝ) * ((cert.z0_2 : ℝ) + (2 * cert.c4.toReal) * omega4 t₀ +
                (2 * cert.c6.toReal) * omega6 t₀) =
            (2 * cert.c4.toReal) * (om4_1.toReal - (B_LO : ℝ) * omega4 t₀) +
              (2 * cert.c6.toReal) * (om6_1.toReal - (B_LO : ℝ) * omega6 t₀) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, ← hc4_toReal, abs_sInt_toReal, mul_comm 60]
          exact mul_le_mul_of_nonneg_left hom4_err (Nat.cast_nonneg _)
        · rw [abs_mul, ← hc6_toReal, abs_sInt_toReal, mul_comm 35]
          exact mul_le_mul_of_nonneg_left hom6_err (Nat.cast_nonneg _)
      have hlInit_err :
          |lInit.toReal - (B_LO : ℝ) * lBase0| ≤
            400 * (c4_2.mag : ℝ) + 380 * (c6_2.mag : ℝ) := by
        dsimp only [lInit, lBase0]
        simp only [sAdd_toReal, sMul_toReal, sNeg_toReal, sMulNat_toReal, Nat.cast_ofNat,
          hc4_toReal, hc6_toReal]
        have hrew :
            (-((2 * cert.c4.toReal) * 2) * j2_1.toReal +
              ((2 * cert.c6.toReal) * 4) * (om4_1.toReal + -om6_1.toReal)) -
              (B_LO : ℝ) * (-2 * (2 * cert.c4.toReal) * besselJ 2 t₀ +
                4 * (2 * cert.c6.toReal) * (omega4 t₀ - omega6 t₀)) =
            (-2 * (2 * cert.c4.toReal)) * (j2_1.toReal - (B_LO : ℝ) * besselJ 2 t₀) +
              (4 * (2 * cert.c6.toReal)) *
                ((om4_1.toReal - (B_LO : ℝ) * omega4 t₀) -
                 (om6_1.toReal - (B_LO : ℝ) * omega6 t₀)) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), ← hc4_toReal,
            abs_sInt_toReal]
          nlinarith [Nat.cast_nonneg (α := ℝ) c4_2.mag]
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← hc6_toReal,
            abs_sInt_toReal]
          have h95 :
              |(om4_1.toReal - (B_LO : ℝ) * omega4 t₀) -
               (om6_1.toReal - (B_LO : ℝ) * omega6 t₀)| ≤ 95 := by
            linarith [abs_sub (om4_1.toReal - (B_LO : ℝ) * omega4 t₀)
                              (om6_1.toReal - (B_LO : ℝ) * omega6 t₀)]
          nlinarith [Nat.cast_nonneg (α := ℝ) c6_2.mag]
      -- Ω₄ and Ω₆ Taylor remainder bounds
      set sLo : Nat := Nat.sqrt (Nat.div tLoNum T_GRID)
      set om4Curv : Nat :=
        if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
          cdivNat (Nat.mul (Nat.mul T_GRID c4_2.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID)))
                  (Nat.mul sLo (Nat.mul tLoNum tLoNum))
        else cdivNat c4_2.mag 8
      set initConst : Nat := if Nat.ble (Nat.mul 16 T_GRID) tLoNum then 0 else cdivNat c6_2.mag 4
      set initDecay : Nat := if Nat.ble (Nat.mul 16 T_GRID) tLoNum then Nat.mul 2 c6_2.mag else 0
      set rem4 : ℝ := (2 * cert.c4.toReal) *
        (omega4 t - (omega4 t₀ + ((-2 * besselJ 2 t₀) / t₀) * (t - t₀)))
      set rem6 : ℝ := (2 * cert.c6.toReal) *
        (omega6 t - (omega6 t₀ + (4 * (omega4 t₀ - omega6 t₀) / t₀) * (t - t₀)))
      have hrem4_eq : rem4 = (2 * cert.c4.toReal) *
          (omega4 t - (omega4 t₀ + omega4Deriv t₀ * (t - t₀))) := by
        dsimp only [rem4]
        rw [omega4Deriv_eq_neg_two_besselJ_two_div ht₀_pos.ne']
      have hrem6_eq : rem6 = (2 * cert.c6.toReal) *
          (omega6 t - (omega6 t₀ + omega6Deriv t₀ * (t - t₀))) := by
        dsimp only [rem6]
        have hd6 : omega6Deriv t₀ = 4 * (omega4 t₀ - omega6 t₀) / t₀ := by
          rw [eq_div_iff ht₀_pos.ne', mul_comm]; exact mul_omega6Deriv_eq t₀
        rw [hd6]
      have hrem4_bound : |rem4| ≤ (om4Curv : ℝ) * (t - t₀) ^ 2 := by
        rw [hrem4_eq, abs_mul, ← hc4_toReal, abs_sInt_toReal]
        dsimp only [om4Curv]
        by_cases h4 : Nat.mul 4 T_GRID ≤ tLoNum
        · have hble4 : Nat.ble (Nat.mul 4 T_GRID) tLoNum = true := Nat.ble_eq.mpr h4
          simp only [hble4, ↓reduceIte]
          have ht_lo4 : (4 : ℝ) ≤ t_lo := by
            dsimp only [t_lo]
            unfold T_GRID at h4; simp only [nat_mul_def] at h4
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
            exact_mod_cast h4
          have hsLo1 : 1 ≤ sLo := by
            dsimp only [sLo]
            have hq1 : 1 ≤ Nat.div tLoNum T_GRID := by
              unfold T_GRID; simp only [nat_div_def]
              exact Nat.div_pos htLo1024 (by omega)
            by_contra h0
            have hs0 : Nat.sqrt (Nat.div tLoNum T_GRID) = 0 := by omega
            have hlt := Nat.lt_succ_sqrt (Nat.div tLoNum T_GRID)
            rw [hs0] at hlt
            omega
          have hsLo_pos : (0 : ℝ) < (sLo : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hsLo1)
          have hsLo_le_sqrt : (sLo : ℝ) ≤ Real.sqrt t_lo := by
            have hsq_nat : sLo * sLo ≤ tLoNum / 1024 := by
              dsimp only [sLo]; unfold T_GRID; simp only [nat_div_def]
              exact Nat.sqrt_le (tLoNum / 1024)
            have hdiv_le := (nat_div_sub_le_one tLoNum 1024 (by omega)).1
            have hsqR : (sLo : ℝ) ^ 2 ≤ t_lo := by
              have h1 : (sLo : ℝ) ^ 2 ≤ ((tLoNum / 1024 : Nat) : ℝ) := by
                rw [sq]; exact_mod_cast hsq_nat
              dsimp only [t_lo]
              linarith
            calc (sLo : ℝ) = Real.sqrt ((sLo : ℝ) ^ 2) := (Real.sqrt_sq hsLo_pos.le).symm
              _ ≤ Real.sqrt t_lo := Real.sqrt_le_sqrt hsqR
          have htay4 :
              |omega4 t - (omega4 t₀ + omega4Deriv t₀ * (t - t₀))| ≤
                ((t_lo + 3) / ((sLo : ℝ) * t_lo ^ 2)) * (t - t₀) ^ 2 := by
            have h := abs_taylor1_of_deriv2_le (y_lo := t_lo)
              (M := 2 * (t_lo + 3) / ((sLo : ℝ) * t_lo ^ 2))
              ht0_lo ht_lo'
              (fun z _ => hasDerivAt_omega4 z)
              (fun z _ => hasDerivAt_omega4Deriv z)
              (fun z hz => by
                have hz4 : (4 : ℝ) ≤ z := ht_lo4.trans hz
                have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num) hz4
                have hsq_z : (sLo : ℝ) ≤ Real.sqrt z :=
                  hsLo_le_sqrt.trans (Real.sqrt_le_sqrt hz)
                refine (abs_omega4Deriv2_le_decay hz4).trans ?_
                have hden : z * (sLo : ℝ) ≤ z * Real.sqrt z :=
                  mul_le_mul_of_nonneg_left hsq_z hz_pos.le
                have hstep1 : (2 + 6 / z) / (z * Real.sqrt z) ≤ (2 / z + 6 / z ^ 2) / (sLo : ℝ) := by
                  calc (2 + 6 / z) / (z * Real.sqrt z)
                    _ ≤ (2 + 6 / z) / (z * (sLo : ℝ)) :=
                        div_le_div_of_nonneg_left (by positivity) (mul_pos hz_pos hsLo_pos) hden
                    _ = (2 / z + 6 / z ^ 2) / (sLo : ℝ) := by
                        field_simp [hz_pos.ne', hsLo_pos.ne']
                have h1 : 2 / z ≤ 2 / t_lo :=
                  div_le_div_of_nonneg_left (by norm_num) ht_lo_pos hz
                have h2 : 6 / z ^ 2 ≤ 6 / t_lo ^ 2 :=
                  div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht_lo_pos)
                    (sq_le_sq' (by linarith) hz)
                have hstep2 : (2 / z + 6 / z ^ 2) / (sLo : ℝ) ≤
                    (2 / t_lo + 6 / t_lo ^ 2) / (sLo : ℝ) :=
                  div_le_div_of_nonneg_right (add_le_add h1 h2) hsLo_pos.le
                have hrew : (2 / t_lo + 6 / t_lo ^ 2) / (sLo : ℝ) =
                    2 * (t_lo + 3) / ((sLo : ℝ) * t_lo ^ 2) := by
                  field_simp [ht_lo_pos.ne', hsLo_pos.ne']; ring
                exact hstep1.trans (hstep2.trans_eq hrew))
            have hhalf : (2 * (t_lo + 3) / ((sLo : ℝ) * t_lo ^ 2)) / 2 =
                (t_lo + 3) / ((sLo : ℝ) * t_lo ^ 2) := by ring
            rwa [hhalf] at h
          have htLoNum_pos : (0 : ℝ) < (tLoNum : ℝ) := by
            have : 1 ≤ tLoNum := by omega
            exact_mod_cast (Nat.succ_le_iff.mp this)
          calc (c4_2.mag : ℝ) * |omega4 t - (omega4 t₀ + omega4Deriv t₀ * (t - t₀))|
            _ ≤ (c4_2.mag : ℝ) * (((t_lo + 3) / ((sLo : ℝ) * t_lo ^ 2)) * (t - t₀) ^ 2) :=
                mul_le_mul_of_nonneg_left htay4 (Nat.cast_nonneg _)
            _ = (((Nat.mul (Nat.mul T_GRID c4_2.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID)) : Nat) : ℝ) /
                  ((Nat.mul sLo (Nat.mul tLoNum tLoNum) : Nat) : ℝ)) * (t - t₀) ^ 2 := by
                dsimp only [t_lo]
                unfold T_GRID
                simp only [nat_mul_def, nat_add_def]
                push_cast
                field_simp [hsLo_pos.ne', htLoNum_pos.ne']; ring
            _ ≤ _ := by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                simp only [nat_mul_def, nat_add_def]
                exact div_le_cdivNat _ _
                  (Nat.mul_pos hsLo1 (Nat.mul_pos (by omega) (by omega)))
        · have hble4 : Nat.ble (Nat.mul 4 T_GRID) tLoNum = false :=
            Bool.eq_false_iff.mpr fun h => h4 (Nat.ble_eq.mp h)
          rw [hble4]
          simp only [Bool.false_eq_true, ↓reduceIte]
          calc (c4_2.mag : ℝ) * |omega4 t - (omega4 t₀ + omega4Deriv t₀ * (t - t₀))|
            _ ≤ (c4_2.mag : ℝ) * ((1 / 8 : ℝ) * (t - t₀) ^ 2) :=
                mul_le_mul_of_nonneg_left (abs_omega4_taylor1_sub_le t₀ t) (Nat.cast_nonneg _)
            _ = (((c4_2.mag : ℝ) / (8 : Nat))) * (t - t₀) ^ 2 := by norm_num; ring
            _ ≤ (cdivNat c4_2.mag 8 : ℝ) * (t - t₀) ^ 2 :=
                mul_le_mul_of_nonneg_right (div_le_cdivNat _ 8 (by omega)) (sq_nonneg _)
      have hrem6_bound : |rem6| ≤ ((initConst : ℝ) + (initDecay : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
        rw [hrem6_eq, abs_mul, ← hc6_toReal, abs_sInt_toReal]
        dsimp only [initConst, initDecay]
        by_cases h16 : Nat.mul 16 T_GRID ≤ tLoNum
        · have hble16 : Nat.ble (Nat.mul 16 T_GRID) tLoNum = true := Nat.ble_eq.mpr h16
          simp only [hble16, ↓reduceIte]
          have ht_lo16 : (16 : ℝ) ≤ t_lo := by
            dsimp only [t_lo]
            unfold T_GRID at h16; simp only [nat_mul_def] at h16
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
            exact_mod_cast h16
          simp only [Nat.cast_zero, zero_add, nat_mul_def, Nat.cast_mul, Nat.cast_ofNat]
          calc (c6_2.mag : ℝ) * |omega6 t - (omega6 t₀ + omega6Deriv t₀ * (t - t₀))|
            _ ≤ (c6_2.mag : ℝ) * ((2 / t_lo ^ 2) * (t - t₀) ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (abs_omega6_taylor1_sub_le_decay16 ht_lo16 ht0_lo ht_lo')
                  (Nat.cast_nonneg _)
            _ = (2 * (c6_2.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by ring
        · have hble16 : Nat.ble (Nat.mul 16 T_GRID) tLoNum = false :=
            Bool.eq_false_iff.mpr fun h => h16 (Nat.ble_eq.mp h)
          rw [hble16]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div, add_zero]
          calc (c6_2.mag : ℝ) * |omega6 t - (omega6 t₀ + omega6Deriv t₀ * (t - t₀))|
            _ ≤ (c6_2.mag : ℝ) * ((1 / 4 : ℝ) * (t - t₀) ^ 2) :=
                mul_le_mul_of_nonneg_left (abs_omega6_taylor1_sub_le t₀ t) (Nat.cast_nonneg _)
            _ = ((c6_2.mag : ℝ) / (4 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
            _ ≤ (cdivNat c6_2.mag 4 : ℝ) * (t - t₀) ^ 2 :=
                mul_le_mul_of_nonneg_right (div_le_cdivNat _ 4 (by omega)) (sq_nonneg _)
      -- Run inductive radius accumulator soundness
      have hacc := accumRadiiMidpoint8D_induct ht0_max htLo1024 ht_lo' ht0_lo
        cert.rads gInit lInit initConst initDecay gBase0 lBase0
        (60 * (c4_2.mag : ℝ) + 35 * (c6_2.mag : ℝ))
        (400 * (c4_2.mag : ℝ) + 380 * (c6_2.mag : ℝ))
        rem6 hrads hgInit_err hlInit_err hrem6_bound
      dsimp only at hacc
      generalize accumRadiiMidpoint8D t0Num tLoNum cert.rads gInit lInit initConst initDecay =
        accRes at hacc hmid
      rcases accRes with ⟨radsOk, gApp, lApp, constCurv, decayC2⟩
      dsimp only at hmid
      by_cases hrad_guard : (!radsOk || gApp.neg) = true
      · rw [hrad_guard] at hmid; simp at hmid
      · have hrad_gf : (!radsOk || gApp.neg) = false := Bool.eq_false_iff.mpr hrad_guard
        rw [hrad_gf] at hmid
        simp only [Bool.false_eq_true, ↓reduceIte] at hmid
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hrad_gf
        rcases hrad_gf with ⟨hradsOk, hgNeg_false⟩
        rcases hacc hradsOk with ⟨hgApp_err, hlApp_err, hrem68_bound⟩
        have hg_ident :
            gBase0 + (cert.rads.map fun r => r.alpha.toReal * omega8 (radToReal r * t₀)).sum =
              cert.scaledRadial t₀ := rfl
        have hl_ident :
            lBase0 + (cert.rads.map fun r =>
              6 * r.alpha.toReal * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀))).sum =
              cert.scaledRadialSlope t₀ := rfl
        rw [hg_ident] at hgApp_err
        rw [hl_ident] at hlApp_err
        have hgErr_cert : |gApp.toReal - (B_LO : ℝ) * cert.scaledRadial t₀| ≤ (cert.errG : ℝ) :=
          hgApp_err.trans (by exact_mod_cast herrG_le)
        have hlErr_cert : |lApp.toReal - (B_LO : ℝ) * cert.scaledRadialSlope t₀| ≤ (cert.errL : ℝ) :=
          hlApp_err.trans (by exact_mod_cast herrL_le)
        -- Total Taylor remainder of cert.scaledRadial
        set mEff : Nat := Nat.add om4Curv
          (Nat.add constCurv
            (cdivNat (Nat.mul (Nat.mul T_GRID T_GRID) decayC2) (Nat.mul tLoNum tLoNum)))
        have hsum_split :
            (cert.rads.map fun r => r.alpha.toReal * omega8 (radToReal r * t)).sum -
              ((cert.rads.map fun r => r.alpha.toReal * omega8 (radToReal r * t₀)).sum +
                ((cert.rads.map fun r =>
                  6 * r.alpha.toReal * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀))).sum /
                  t₀) * (t - t₀)) =
            (cert.rads.map fun r =>
              r.alpha.toReal *
                (omega8 (radToReal r * t) -
                  (omega8 (radToReal r * t₀) +
                    (6 * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)) / t₀) *
                      (t - t₀)))).sum := by
          induction cert.rads with
          | nil => simp
          | cons r rest ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [add_div, add_mul]
            have h1 :
                (6 * r.alpha.toReal * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)) / t₀) *
                  (t - t₀) =
                r.alpha.toReal *
                  ((6 * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)) / t₀) * (t - t₀)) := by
              ring
            linarith [ih, h1]
        have hG_taylor_id :
            cert.scaledRadial t -
              (cert.scaledRadial t₀ + (cert.scaledRadialSlope t₀ / t₀) * (t - t₀)) =
            rem4 + (rem6 + (cert.rads.map fun r =>
              r.alpha.toReal *
                (omega8 (radToReal r * t) -
                  (omega8 (radToReal r * t₀) +
                    (6 * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)) / t₀) *
                      (t - t₀)))).sum) := by
          unfold GlobalCert8D.scaledRadial GlobalCert8D.scaledRadialSlope
          dsimp only [rem4, rem6]
          have h1 :
              ((-2 * (2 * cert.c4.toReal) * besselJ 2 t₀ +
                4 * (2 * cert.c6.toReal) * (omega4 t₀ - omega6 t₀) +
                (cert.rads.map fun r =>
                  6 * r.alpha.toReal * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀))).sum) /
                t₀) * (t - t₀) =
              (2 * cert.c4.toReal) * (((-2 * besselJ 2 t₀) / t₀) * (t - t₀)) +
              (2 * cert.c6.toReal) * ((4 * (omega4 t₀ - omega6 t₀) / t₀) * (t - t₀)) +
              ((cert.rads.map fun r =>
                6 * r.alpha.toReal * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀))).sum /
                t₀) * (t - t₀) := by
            ring
          rw [h1]
          linarith [hsum_split]
        have hmEff_ge :
            (om4Curv : ℝ) + ((constCurv : ℝ) + (decayC2 : ℝ) / t_lo ^ 2) ≤ (mEff : ℝ) := by
          dsimp only [mEff]
          simp only [nat_add_def, nat_mul_def, Nat.cast_add]
          have htLoNum_pos : (0 : ℝ) < (tLoNum : ℝ) := by
            have : 1 ≤ tLoNum := by omega
            exact_mod_cast (Nat.succ_le_iff.mp this)
          have hdec_eq : (decayC2 : ℝ) / t_lo ^ 2 =
              (((T_GRID * T_GRID) * decayC2 : Nat) : ℝ) / ((tLoNum * tLoNum : Nat) : ℝ) := by
            dsimp only [t_lo]; unfold T_GRID; push_cast; field_simp [htLoNum_pos.ne']; ring
          rw [hdec_eq]
          have hcdiv := div_le_cdivNat ((T_GRID * T_GRID) * decayC2) (tLoNum * tLoNum)
            (Nat.mul_pos (by omega) (by omega))
          linarith
        have hG_taylor_err :
            |cert.scaledRadial t -
              (cert.scaledRadial t₀ + (cert.scaledRadialSlope t₀ / t₀) * (t - t₀))| ≤
            (mEff : ℝ) * h ^ 2 := by
          rw [hG_taylor_id]
          have hdt_sq : (t - t₀) ^ 2 ≤ h ^ 2 := by
            rw [← sq_abs (t - t₀)]
            exact pow_le_pow_left₀ (abs_nonneg _) habs_dt 2
          calc |rem4 + (rem6 + (cert.rads.map fun r =>
                  r.alpha.toReal *
                    (omega8 (radToReal r * t) -
                      (omega8 (radToReal r * t₀) +
                        (6 * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)) / t₀) *
                          (t - t₀)))).sum)|
            _ ≤ |rem4| + |rem6 + (cert.rads.map fun r =>
                  r.alpha.toReal *
                    (omega8 (radToReal r * t) -
                      (omega8 (radToReal r * t₀) +
                        (6 * (omega6 (radToReal r * t₀) - omega8 (radToReal r * t₀)) / t₀) *
                          (t - t₀)))).sum| := abs_add_le _ _
            _ ≤ (om4Curv : ℝ) * (t - t₀) ^ 2 +
                  ((constCurv : ℝ) + (decayC2 : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 :=
                add_le_add hrem4_bound hrem68_bound
            _ = ((om4Curv : ℝ) + ((constCurv : ℝ) + (decayC2 : ℝ) / t_lo ^ 2)) * (t - t₀) ^ 2 := by
                ring
            _ ≤ (mEff : ℝ) * (t - t₀) ^ 2 :=
                mul_le_mul_of_nonneg_right hmEff_ge (sq_nonneg _)
            _ ≤ (mEff : ℝ) * h ^ 2 :=
                mul_le_mul_of_nonneg_left hdt_sq (Nat.cast_nonneg _)
        -- Conclude 0 ≤ cert.scaledRadial t from Nat.ble rhs (t0Num * gApp.mag)
        simp only [Nat.ble_eq, nat_add_def, nat_mul_def] at hmid
        have hmidR :
            (t0Num : ℝ) * (cert.errG : ℝ) +
              ((hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) +
                (cdivNat ((((B_LO * t0Num) * mEff) * hNum) * hNum) (T_GRID * T_GRID) : ℝ)) ≤
            (t0Num : ℝ) * (gApp.mag : ℝ) := by
          exact_mod_cast hmid
        have hgApp_pos_eq : gApp.toReal = (gApp.mag : ℝ) := by
          unfold SInt.toReal; simp [hgNeg_false]
        have hg_lo : (gApp.mag : ℝ) - (cert.errG : ℝ) ≤ (B_LO : ℝ) * cert.scaledRadial t₀ := by
          have := (abs_le.mp hgErr_cert).2
          linarith [hgApp_pos_eq]
        have hl_abs : |(B_LO : ℝ) * cert.scaledRadialSlope t₀| ≤ (lApp.mag : ℝ) + (cert.errL : ℝ) := by
          have h1 : |(B_LO : ℝ) * cert.scaledRadialSlope t₀| ≤
              |lApp.toReal| + |(B_LO : ℝ) * cert.scaledRadialSlope t₀ - lApp.toReal| := by
            have := abs_add_le lApp.toReal ((B_LO : ℝ) * cert.scaledRadialSlope t₀ - lApp.toReal)
            simpa using this
          rw [abs_sInt_toReal, abs_sub_comm] at h1
          linarith [hlErr_cert]
        have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
        have ht0Num_pos : (0 : ℝ) < (t0Num : ℝ) := by
          have : 1 ≤ t0Num := by omega
          exact_mod_cast (Nat.succ_le_iff.mp this)
        have hquad_le :
            (t0Num : ℝ) * ((B_LO : ℝ) * ((mEff : ℝ) * h ^ 2)) ≤
              (cdivNat ((((B_LO * t0Num) * mEff) * hNum) * hNum) (T_GRID * T_GRID) : ℝ) := by
          have hid_q :
              (t0Num : ℝ) * ((B_LO : ℝ) * ((mEff : ℝ) * h ^ 2)) =
              (((((B_LO * t0Num) * mEff) * hNum) * hNum : Nat) : ℝ) /
                ((T_GRID * T_GRID : Nat) : ℝ) := by
            dsimp only [h]; unfold T_GRID; push_cast; ring
          rw [hid_q]
          exact div_le_cdivNat _ _ (by unfold T_GRID; omega)
        have hlin_abs :
            |(t0Num : ℝ) * ((B_LO : ℝ) * ((cert.scaledRadialSlope t₀ / t₀) * (t - t₀)))| ≤
              (hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) := by
          have hid_l :
              (t0Num : ℝ) * ((B_LO : ℝ) * ((cert.scaledRadialSlope t₀ / t₀) * (t - t₀))) =
              ((B_LO : ℝ) * cert.scaledRadialSlope t₀) * (1024 * (t - t₀)) := by
            dsimp only [t₀]; field_simp [ht0Num_pos.ne']
          rw [hid_l, abs_mul ((B_LO : ℝ) * cert.scaledRadialSlope t₀), abs_mul (1024 : ℝ),
            abs_of_pos (by norm_num : (0 : ℝ) < 1024)]
          have h1024 : 1024 * |t - t₀| ≤ (hNum : ℝ) := by dsimp only [h] at habs_dt; linarith
          calc |(B_LO : ℝ) * cert.scaledRadialSlope t₀| * (1024 * |t - t₀|)
            _ ≤ ((lApp.mag : ℝ) + (cert.errL : ℝ)) * (hNum : ℝ) :=
                mul_le_mul hl_abs h1024 (by positivity) (by positivity)
            _ = (hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) := mul_comm _ _
        have hprod_nn : 0 ≤ (t0Num : ℝ) * ((B_LO : ℝ) * cert.scaledRadial t) := by
          have htay_lo := (abs_le.mp hG_taylor_err).1
          have hmul_tay := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htay_lo hBLO_pos.le) ht0Num_pos.le
          have hmul_g0 := mul_le_mul_of_nonneg_left hg_lo ht0Num_pos.le
          have hlin_lo := (abs_le.mp hlin_abs).1
          linarith
        have hsc_nn : 0 ≤ cert.scaledRadial t :=
          nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hprod_nn ht0Num_pos) hBLO_pos
        rw [scaledRadial_eq_mul_toDualProfile hcert t] at hsc_nn
        exact nonneg_of_mul_nonneg_right hsc_nn (by unfold W2_DEN; positivity)
    · have huFalse : uOk = false := Bool.eq_false_iff.mpr huOk
      simp [huFalse] at hmid
  · have hgf :
        (Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
         Nat.ble (Nat.add t0Num hNum) (Nat.mul (Nat.mul cert.sTail cert.sTail) T_GRID)) = false :=
      Bool.eq_false_iff.mpr hguard
    rw [hgf] at hmid
    simp at hmid

/-- **Soundness of `checkBandChain8D` on `[cur / 1024, targetEnd / 1024)`**. -/
theorem checkBandChain8D_sound {cert : GlobalCert8D}
    (hcert : checkGlobalCert8D cert = true) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      checkBandChain8D cert cur targetEnd hs = true →
      ∀ {t : ℝ}, (cur : ℝ) / 1024 ≤ t → t < (targetEnd : ℝ) / 1024 →
        0 ≤ cert.toDualProfile t := by
  intro cur targetEnd hs
  induction hs generalizing cur with
  | nil =>
    intro hchain t hlo hhi
    unfold checkBandChain8D at hchain
    simp only [nat_beq_def, beq_iff_eq] at hchain
    subst hchain
    linarith
  | cons h rest ih =>
    intro hchain t hlo hhi
    unfold checkBandChain8D at hchain
    simp only [Bool.and_eq_true, nat_add_def, nat_mul_def] at hchain
    rcases hchain with ⟨⟨_, hmid⟩, hrest⟩
    rcases le_or_gt t (((cur + 2 * h : Nat) : ℝ) / 1024) with hle | hgt
    · refine checkMidpointAt8D_sound hcert hmid ?_ ?_
      · push_cast; linarith
      · push_cast at hle ⊢; linarith
    · exact ih (cur + 2 * h) hrest hgt.le hhi

/-- Compositional interval gluing for contiguous verified bands `[a / 1024, b / 1024)` and
`[b / 1024, c / 1024)`. -/
theorem glue_band_nonneg {P : ℝ → Prop} {a b c : Nat}
    (h1 : ∀ {t : ℝ}, (a : ℝ) / 1024 ≤ t → t < (b : ℝ) / 1024 → P t)
    (h2 : ∀ {t : ℝ}, (b : ℝ) / 1024 ≤ t → t < (c : ℝ) / 1024 → P t) :
    ∀ {t : ℝ}, (a : ℝ) / 1024 ≤ t → t < (c : ℝ) / 1024 → P t := by
  intro t ha hc
  rcases lt_or_ge t ((b : ℝ) / 1024) with htb | htb
  · exact h1 ha htb
  · exact h2 htb hc

/-- **Master Covered-Interval Certificate Soundness Theorem in `ℝ⁸`**:
Given `checkGlobalCert8D cert = true` and certified nonnegativity of `cert.toDualProfile` across
`[1024 / 1024, (cert.sTail² * 1024) / 1024)`, the dual profile satisfies `1 ≤ cert.toDualProfile 0`
and `0 ≤ cert.toDualProfile t` for all `t > 0`, yielding the unconditional supreme density bound
`unitDistanceSupremeDensity ≤ cert.bBoundNum / W_DEN`. -/
theorem unitDistanceSupremeDensity_le_of_covered {cert : GlobalCert8D}
    (hg : checkGlobalCert8D cert = true)
    (hmid : ∀ {t : ℝ}, (1024 : ℝ) / 1024 ≤ t →
      t < (((cert.sTail * cert.sTail) * 1024 : Nat) : ℝ) / 1024 →
      0 ≤ cert.toDualProfile t) :
    unitDistanceSupremeDensity ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by
  have hB_nn : 0 ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by unfold W_DEN; positivity
  refine unitDistanceSupremeDensity_le_of_dualProfile hB_nn
    (cert.c8.toReal / (W_DEN : ℝ))
    (cert.c6.toReal / (W_DEN : ℝ))
    (cert.c4.toReal / (W_DEN : ℝ))
    (cert.cuts.map toPlanarCut8D)
    (toDualProfile_zero_ge_one hg) ?_
  intro t ht
  change 0 ≤ cert.toDualProfile t
  rcases le_or_gt t 1 with ht1 | ht_gt1
  · exact toDualProfile_nonneg_near_origin hg ht ht1
  · rcases lt_or_ge t ((cert.sTail * cert.sTail : Nat) : ℝ) with ht_lt_tail | ht_ge_tail
    · refine hmid (by linarith) ?_
      push_cast at ht_lt_tail ⊢; linarith
    · exact toDualProfile_nonneg_tail hg ht_ge_tail

/-- **Measurable Set Upper Density Companion Bound in `ℝ⁸`**:
For any null-measurable unit-distance-avoiding set `A ⊆ ℝ⁸`,
`upperCubeDensity A ≤ cert.bBoundNum / W_DEN`. -/
theorem upperCubeDensity_le_of_covered {cert : GlobalCert8D}
    (hg : checkGlobalCert8D cert = true)
    (hmid : ∀ {t : ℝ}, (1024 : ℝ) / 1024 ≤ t →
      t < (((cert.sTail * cert.sTail) * 1024 : Nat) : ℝ) / 1024 →
      0 ≤ cert.toDualProfile t)
    {A : Set Space8} (hA_meas : MeasureTheory.NullMeasurableSet A MeasureTheory.volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by
  have hB_nn : 0 ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by unfold W_DEN; positivity
  refine upperCubeDensity_le_of_dualProfile hB_nn
    (cert.c8.toReal / (W_DEN : ℝ))
    (cert.c6.toReal / (W_DEN : ℝ))
    (cert.c4.toReal / (W_DEN : ℝ))
    (cert.cuts.map toPlanarCut8D)
    (toDualProfile_zero_ge_one hg) ?_ hA_meas hA_avoid
  intro t ht
  change 0 ≤ cert.toDualProfile t
  rcases le_or_gt t 1 with ht1 | ht_gt1
  · exact toDualProfile_nonneg_near_origin hg ht ht1
  · rcases lt_or_ge t ((cert.sTail * cert.sTail : Nat) : ℝ) with ht_lt_tail | ht_ge_tail
    · refine hmid (by linarith) ?_
      push_cast at ht_lt_tail ⊢; linarith
    · exact toDualProfile_nonneg_tail hg ht_ge_tail

end

end TruthMines.UnitDistanceDensity8D
