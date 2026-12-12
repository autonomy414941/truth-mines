import TruthMines.UnitDistanceDensity24D.SpectralDual
import TruthMines.UnitDistanceDensity24D.BesselHornerSoundness

/-!
# Soundness of `checkGlobalCert24D` and `checkBandChain24D` for the 24D Spectral Dual Profile

Bridges the pure-`Nat`/`Bool` certificate verifiers in `TruthMines.UnitDistanceDensity24D.IntervalChecker`
to the real-analytic `PlanarHypermetricCut` and `dualProfile` structures in `SpectralDual.lean`:

1. Exact correspondence between each `RawPlanarCut` certified by `checkSinglePlanarCut` and its
   24D `PlanarHypermetricCut`, verifying rational pairwise distances
   `(dx² + dy²) * rDen² = coordDen² * rNum²`.
2. Exact multiplier aggregation expressing `W2_DEN * cert.toDualProfile t` as `cert.scaledRadial t`.
3. Zero-frequency bound `1 ≤ cert.toDualProfile 0`, near-origin positivity on `(0, 1]`, asymptotic
   tail positivity on `[cert.sTail², ∞)` (combining `O(t⁻¹/²)` `J₂` decay, `O(t⁻³/²)` `Ω₄` decay,
   `O(t⁻⁵/²)` `Ω₆` decay, `O(t⁻³)` `Ω₈` decay, `O(t⁻⁴)` `Ω₁₀` decay, `O(t⁻⁵)` `Ω₁₂` decay, `O(t⁻⁶)` `Ω₁₄` decay, `O(t⁻⁷)` `Ω₁₆` decay, `O(t⁻⁸)` `Ω₁₈` decay, and `min(1, 185794560 / (r t)⁹)` `Ω₂₀` decay), and
   midpoint second-order Taylor interval positivity across every verified `checkBandChain24D`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity24D

open TruthMines.UnitDistanceDensity4D
open TruthMines.KernelFixedPoint

noncomputable section

/-! ### List Indexing Helpers and Dual Profile Embedding -/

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

private def defaultRadius24D : RationalRadius := ⟨1, 1, 1, sZero⟩

/-- Radius lookup at index `idx` (`0` for `idx = 0`, `rads[idx - 1]` for `idx ≥ 1`). -/
def radValueAt24D (rads : List RationalRadius) (idx : Nat) : ℝ :=
  if idx = 0 then 0
  else match rads[idx - 1]? with
    | some r => radToReal r
    | none => 0

/-- Planar coordinate `i` of a `RawPlanarCut` in `ℝ × ℝ`. -/
def ptAt24D (c : RawPlanarCut) (i : Nat) : ℝ × ℝ :=
  let p := c.pts.getD i (sZero, sZero)
  (p.1.toReal / (c.coordDen : ℝ), p.2.toReal / (c.coordDen : ℝ))

/-- Hypermetric weight `i` of a `RawPlanarCut` in `ℤ`. -/
def bAt24D (c : RawPlanarCut) (i : Nat) : ℤ :=
  (c.bs.getD i sZero).toInt

/-- Real-analytic 24D `PlanarHypermetricCut` corresponding to `c : RawPlanarCut`. -/
def toPlanarCut24D (c : RawPlanarCut) : PlanarHypermetricCut where
  arity := c.arity
  pts := fun i => ptAt24D c i.val
  b := fun i => bAt24D c i.val
  weight := (c.weightNum : ℝ) / (W_DEN : ℝ)
  weight_nonneg := by unfold W_DEN; positivity

/-- Dual spectral profile `H(t)` associated to `cert : GlobalCert24D`. -/
def GlobalCert24D.toDualProfile (cert : GlobalCert24D) (t : ℝ) : ℝ :=
  dualProfile
    ((cert.bBoundNum : ℝ) / (W_DEN : ℝ))
    (cert.cTwentyFour.toReal / (W_DEN : ℝ))
    (cert.cTwentyTwo.toReal / (W_DEN : ℝ))
    (cert.cTwenty.toReal / (W_DEN : ℝ))
    (cert.cEighteen.toReal / (W_DEN : ℝ))
    (cert.cSixteen.toReal / (W_DEN : ℝ))
    (cert.cFourteen.toReal / (W_DEN : ℝ))
    (cert.cTwelve.toReal / (W_DEN : ℝ))
    (cert.cTen.toReal / (W_DEN : ℝ))
    (cert.cEight.toReal / (W_DEN : ℝ))
    (cert.cSix.toReal / (W_DEN : ℝ))
    (cert.cFour.toReal / (W_DEN : ℝ))
    (cert.cBesselTwo.toReal / (W_DEN : ℝ))
    (cert.cuts.map toPlanarCut24D)
    t

/-- Exact `W2_DEN`-scaled aggregated radial expression `G(t) = W2_DEN * H(t)`. -/
def GlobalCert24D.scaledRadial (cert : GlobalCert24D) (t : ℝ) : ℝ :=
  (cert.zZeroScaled : ℝ) +
  (2 * cert.cBesselTwo.toReal) * besselJ 2 t +
  (2 * cert.cFour.toReal) * omega4 t +
  (2 * cert.cSix.toReal) * omega6 t +
  (2 * cert.cEight.toReal) * omega8 t +
  (2 * cert.cTen.toReal) * omega10 t +
  (2 * cert.cTwelve.toReal) * omega12 t +
  (2 * cert.cFourteen.toReal) * omega14 t +
  (2 * cert.cSixteen.toReal) * omega16 t +
  (2 * cert.cEighteen.toReal) * omega18 t +
  (2 * cert.cTwenty.toReal) * omega20 t +
  (2 * cert.cTwentyTwo.toReal) * omega22 t +
  (cert.rads.map fun r => r.alpha.toReal * omega24 (radToReal r * t)).sum

/-- Scaled radial slope `L(t₀) = t₀ * G'(t₀)`. -/
def GlobalCert24D.scaledRadialSlope (cert : GlobalCert24D) (t₀ : ℝ) : ℝ :=
  (2 * cert.cBesselTwo.toReal) * (t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) -
  2 * (2 * cert.cFour.toReal) * besselJ 2 t₀ +
  4 * (2 * cert.cSix.toReal) * (omega4 t₀ - omega6 t₀) +
  6 * (2 * cert.cEight.toReal) * (omega6 t₀ - omega8 t₀) +
  8 * (2 * cert.cTen.toReal) * (omega8 t₀ - omega10 t₀) +
  10 * (2 * cert.cTwelve.toReal) * (omega10 t₀ - omega12 t₀) +
  12 * (2 * cert.cFourteen.toReal) * (omega12 t₀ - omega14 t₀) +
  14 * (2 * cert.cSixteen.toReal) * (omega14 t₀ - omega16 t₀) +
  16 * (2 * cert.cEighteen.toReal) * (omega16 t₀ - omega18 t₀) +
  18 * (2 * cert.cTwenty.toReal) * (omega18 t₀ - omega20 t₀) +
  20 * (2 * cert.cTwentyTwo.toReal) * (omega20 t₀ - omega22 t₀) +
  (cert.rads.map fun r => 22 * r.alpha.toReal * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀))).sum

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

private theorem checkAllRadii_getElem? {rads : List RationalRadius}
    (h : checkAllRadii rads = true) {k : Nat} {r : RationalRadius}
    (hk : rads[k]? = some r) : checkRationalRadius r = true := by
  induction rads generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    unfold checkAllRadii at h
    rw [Bool.and_eq_true] at h
    rcases k with _ | k'
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk; exact h.1
    · simp only [List.getElem?_cons_succ] at hk
      exact ih h.2 hk

private def ptPairDist24D (coordDen : Nat) (pi pj : SInt × SInt) : ℝ :=
  Real.sqrt
    ((pj.1.toReal / (coordDen : ℝ) - pi.1.toReal / (coordDen : ℝ)) ^ 2 +
     (pj.2.toReal / (coordDen : ℝ) - pi.2.toReal / (coordDen : ℝ)) ^ 2)

private theorem checkCutPairDist_sound24D {coordDen : Nat} (hcd : 1 ≤ coordDen)
    (pi pj : SInt × SInt) (rIdx : Nat) {rads : List RationalRadius}
    (hrads : checkAllRadii rads = true)
    (h : checkCutPairDist coordDen pi pj rIdx rads = true) :
    rIdx < rads.length + 1 ∧ ptPairDist24D coordDen pi pj = radValueAt24D rads rIdx := by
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
    unfold ptPairDist24D radValueAt24D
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
      have hr_ok := checkRationalRadius_unpack (checkAllRadii_getElem? hrads hget)
      have hrDenR : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hr_ok.2.1)
      have hr_nn : 0 ≤ (r.rNum : ℝ) / (r.rDen : ℝ) := by positivity
      have hcast : (sqd : ℝ) * ((r.rDen : ℝ) * (r.rDen : ℝ)) =
          ((coordDen : ℝ) * (coordDen : ℝ)) * ((r.rNum : ℝ) * (r.rNum : ℝ)) := by
        exact_mod_cast h
      have hsq_eq : (sqd : ℝ) / (coordDen : ℝ) ^ 2 = ((r.rNum : ℝ) / (r.rDen : ℝ)) ^ 2 := by
        field_simp [hcdR.ne', hrDenR.ne']
        linarith only [hcast]
      refine ⟨by omega, ?_⟩
      unfold ptPairDist24D radValueAt24D radToReal
      rw [hsum_sq, hsq_eq, Real.sqrt_sq hr_nn]; simp [hr0, hget]

/-! ### Exact Radial Aggregation Identity (`cert.scaledRadial t = W2_DEN * cert.toDualProfile t`) -/

private theorem cutRowSum_weighted_sum24D (weightNum i coordDen : Nat) (hcd : 1 ≤ coordDen)
    (bi : SInt) (pi : SInt × SInt) {rads : List RationalRadius}
    (hrads : checkAllRadii rads = true) (t : ℝ) :
    ∀ (j : Nat) (pList : List (SInt × SInt)) (bList : List SInt) (rList : List Nat),
      pList.length = bList.length →
      checkCutRowGeom coordDen pi rads pList rList = true →
      (∑ idx ∈ Finset.range (rads.length + 1),
        (cutRowSum weightNum i bi idx j bList rList).toReal *
          omega24 (radValueAt24D rads idx * t)) =
      -(weightNum : ℝ) *
        ∑ k ∈ Finset.range bList.length,
          (twoCoeffSInt i (j + k) bi (bList.getD k sZero)).toReal *
            omega24 (ptPairDist24D coordDen pi (pList.getD k (sZero, sZero)) * t) := by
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
        obtain ⟨hrIdx_lt, hdist_eq⟩ := checkCutPairDist_sound24D hcd pi pj rIdx hrads hgeom.1
        have hlen' : pRest.length = bRest.length := by simpa using hlen
        have hstep : ∀ idx : Nat,
            (cutRowSum weightNum i bi idx j (bj :: bRest) (rIdx :: idxRest)).toReal *
              omega24 (radValueAt24D rads idx * t) =
            (if rIdx = idx then
              -((twoCoeffSInt i j bi bj).toReal * (weightNum : ℝ)) *
                omega24 (radValueAt24D rads idx * t)
             else 0) +
            (cutRowSum weightNum i bi idx (j + 1) bRest idxRest).toReal *
              omega24 (radValueAt24D rads idx * t) := by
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
                omega24 (ptPairDist24D coordDen pi (pRest.getD k (sZero, sZero)) * t)) =
            (∑ k ∈ Finset.range bRest.length,
              (twoCoeffSInt i (j + 1 + k) bi (bRest.getD k sZero)).toReal *
                omega24 (ptPairDist24D coordDen pi (pRest.getD k (sZero, sZero)) * t)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show j + (k + 1) = j + 1 + k by omega]
        rw [hshift, hdist_eq]
        ring

private theorem cutMatSum_weighted_sum24D (weightNum coordDen : Nat) (hcd : 1 ≤ coordDen)
    (allPts : List (SInt × SInt)) (allBs : List SInt) (hall : allPts.length = allBs.length)
    {rads : List RationalRadius} (hrads : checkAllRadii rads = true) (t : ℝ) :
    ∀ (i : Nat) (pOuter : List (SInt × SInt)) (bOuter : List SInt) (mList : List (List Nat)),
      pOuter.length = bOuter.length →
      checkCutMatGeom coordDen allPts rads pOuter mList = true →
      (∑ idx ∈ Finset.range (rads.length + 1),
        (cutMatSum weightNum allBs idx i bOuter mList).toReal *
          omega24 (radValueAt24D rads idx * t)) =
      -(weightNum : ℝ) *
        ∑ r ∈ Finset.range bOuter.length,
          ∑ k ∈ Finset.range allBs.length,
            (twoCoeffSInt (i + r) k (bOuter.getD r sZero) (allBs.getD k sZero)).toReal *
              omega24 (ptPairDist24D coordDen (pOuter.getD r (sZero, sZero))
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
              omega24 (radValueAt24D rads idx * t) =
            (cutRowSum weightNum i bi idx 0 allBs row).toReal *
              omega24 (radValueAt24D rads idx * t) +
            (cutMatSum weightNum allBs idx (i + 1) bRest mRest).toReal *
              omega24 (radValueAt24D rads idx * t) := by
          intro idx
          dsimp only [cutMatSum]
          simp only [sAdd_toReal, nat_add_def]
          ring
        simp_rw [hstep]
        rw [Finset.sum_add_distrib,
          cutRowSum_weighted_sum24D weightNum i coordDen hcd bi pi hrads t 0 allPts allBs row hall hgeom.1,
          ih (i + 1) bRest mRest hlen' hgeom.2]
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.zero_add]
        have hshift :
            (∑ r ∈ Finset.range bRest.length,
              ∑ k ∈ Finset.range allBs.length,
                (twoCoeffSInt (i + (r + 1)) k (bRest.getD r sZero) (allBs.getD k sZero)).toReal *
                  omega24 (ptPairDist24D coordDen (pRest.getD r (sZero, sZero))
                    (allPts.getD k (sZero, sZero)) * t)) =
            (∑ r ∈ Finset.range bRest.length,
              ∑ k ∈ Finset.range allBs.length,
                (twoCoeffSInt (i + 1 + r) k (bRest.getD r sZero) (allBs.getD k sZero)).toReal *
                  omega24 (ptPairDist24D coordDen (pRest.getD r (sZero, sZero))
                    (allPts.getD k (sZero, sZero)) * t)) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
          rw [show i + (r + 1) = i + 1 + r by omega]
        rw [hshift]
        ring

private theorem singlePlanarCut_weighted_sum24D {rads : List RationalRadius}
    (hrads : checkAllRadii rads = true) {c : RawPlanarCut}
    (hc : checkSinglePlanarCut rads c = true) (t : ℝ) :
    (∑ idx ∈ Finset.range (rads.length + 1),
      (cutMatSum c.weightNum c.bs idx 0 c.bs c.distIdxMat).toReal *
        omega24 (radValueAt24D rads idx * t)) =
    -(W2_DEN : ℝ) * ((toPlanarCut24D c).weight * (toPlanarCut24D c).response t) := by
  unfold checkSinglePlanarCut at hc
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_beq_def, beq_iff_eq, listLenNat_eq,
    Nat.add_zero] at hc
  rcases hc with ⟨⟨⟨⟨hcd, hpts_len⟩, hbs_len⟩, _⟩, hgeom⟩
  have hall : c.pts.length = c.bs.length := hpts_len.trans hbs_len.symm
  rw [cutMatSum_weighted_sum24D c.weightNum c.coordDen hcd c.pts c.bs hall hrads t
        0 c.pts c.bs c.distIdxMat hall hgeom]
  simp only [Nat.zero_add]
  have hresp :
      2 * (toPlanarCut24D c).response t =
        ∑ r ∈ Finset.range c.bs.length,
          ∑ k ∈ Finset.range c.bs.length,
            (twoCoeffSInt r k (c.bs.getD r sZero) (c.bs.getD k sZero)).toReal *
              omega24 (ptPairDist24D c.coordDen (c.pts.getD r (sZero, sZero))
                (c.pts.getD k (sZero, sZero)) * t) := by
    have hterm : ∀ (i j : Fin c.arity),
        2 * ((toPlanarCut24D c).coeff i j * omega24 ((toPlanarCut24D c).pairDist i j * t)) =
        (twoCoeffSInt i.val j.val (c.bs.getD i.val sZero) (c.bs.getD j.val sZero)).toReal *
          omega24 (ptPairDist24D c.coordDen (c.pts.getD i.val (sZero, sZero))
            (c.pts.getD j.val (sZero, sZero)) * t) := by
      intro i j
      have hpd : (toPlanarCut24D c).pairDist i j =
          ptPairDist24D c.coordDen (c.pts.getD i.val (sZero, sZero))
            (c.pts.getD j.val (sZero, sZero)) := rfl
      have hcf : 2 * (toPlanarCut24D c).coeff i j =
          (twoCoeffSInt i.val j.val (c.bs.getD i.val sZero) (c.bs.getD j.val sZero)).toReal := by
        unfold PlanarHypermetricCut.coeff twoCoeffSInt toPlanarCut24D bAt24D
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
        2 * (∑ j : Fin c.arity, (toPlanarCut24D c).coeff i j * omega24 ((toPlanarCut24D c).pairDist i j * t)) =
        ∑ k ∈ Finset.range c.arity,
          (twoCoeffSInt i.val k (c.bs.getD i.val sZero) (c.bs.getD k sZero)).toReal *
            omega24 (ptPairDist24D c.coordDen (c.pts.getD i.val (sZero, sZero))
              (c.pts.getD k (sZero, sZero)) * t) := by
      intro i
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => hterm i j
    rw [hbs_len]
    unfold PlanarHypermetricCut.response
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => hinner i
  rw [← hresp]
  unfold toPlanarCut24D W2_DEN W_DEN
  push_cast
  ring

private theorem allCutsSumAt_weighted_sum24D {rads : List RationalRadius}
    (hrads : checkAllRadii rads = true) {cuts : List RawPlanarCut}
    (hcuts : checkAllPlanarCuts rads cuts = true) (t : ℝ) :
    (∑ idx ∈ Finset.range (rads.length + 1),
      (allCutsSumAt idx cuts).toReal * omega24 (radValueAt24D rads idx * t)) =
    -(W2_DEN : ℝ) * ((cuts.map fun c => (toPlanarCut24D c).weight * (toPlanarCut24D c).response t).sum) := by
  induction cuts with
  | nil => simp [allCutsSumAt]
  | cons c rest ih =>
    unfold checkAllPlanarCuts at hcuts
    rw [Bool.and_eq_true] at hcuts
    have hstep : ∀ idx : Nat,
        (allCutsSumAt idx (c :: rest)).toReal * omega24 (radValueAt24D rads idx * t) =
        (cutMatSum c.weightNum c.bs idx 0 c.bs c.distIdxMat).toReal *
          omega24 (radValueAt24D rads idx * t) +
        (allCutsSumAt idx rest).toReal * omega24 (radValueAt24D rads idx * t) := by
      intro idx; dsimp only [allCutsSumAt]; rw [sAdd_toReal]; ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, singlePlanarCut_weighted_sum24D hrads hcuts.1 t, ih hcuts.2]
    simp only [List.map_cons, List.sum_cons]
    ring

private theorem checkRadiiAggregation_sum_eq24D (cTwentyFourScaled : SInt) (cuts : List RawPlanarCut) (t : ℝ) :
    ∀ (startIdx : Nat) (rs : List RationalRadius),
      checkAllRadii rs = true →
      checkRadiiAggregation cTwentyFourScaled cuts startIdx rs = true →
      (rs.map fun r => r.alpha.toReal * omega24 (radToReal r * t)).sum =
        (countUnitRadii rs : ℝ) * (cTwentyFourScaled.toReal * omega24 t) +
        ∑ k ∈ Finset.range rs.length,
          (allCutsSumAt (startIdx + k + 1) cuts).toReal *
            omega24 (radToReal (rs.getD k defaultRadius24D) * t) := by
  intro startIdx rs
  induction rs generalizing startIdx with
  | nil => simp [countUnitRadii]
  | cons r rest ih =>
    intro hrads hagg
    unfold checkAllRadii at hrads; rw [Bool.and_eq_true] at hrads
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
            omega24 (radToReal (rest.getD k defaultRadius24D) * t)) =
        (∑ k ∈ Finset.range rest.length,
          (allCutsSumAt (startIdx + (k + 1) + 1) cuts).toReal *
            omega24 (radToReal (rest.getD k defaultRadius24D) * t)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show startIdx + 1 + k + 1 = startIdx + (k + 1) + 1 by omega]
    rw [hshift]
    dsimp only [countUnitRadii]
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


theorem checkGlobalCert24D_unpack {cert : GlobalCert24D} (h : checkGlobalCert24D cert = true) :
    4 ≤ cert.sTail ∧ cert.sTail * cert.sTail ≤ T_TAIL_MAX ∧
    checkAllRadii cert.rads = true ∧ countUnitRadii cert.rads = 1 ∧
    checkAllPlanarCuts cert.rads cert.cuts = true ∧
    (2 * (cert.bBoundNum : ℝ)) + (allCutsSumAt 0 cert.cuts).toReal = (cert.zZeroScaled : ℝ) ∧
    checkRadiiAggregation (sMulNat cert.cTwentyFour 2) cert.cuts 0 cert.rads = true ∧
    (W2_DEN : ℝ) ≤ (sAdd (sOfNat cert.zZeroScaled)
      (sAdd (sMulNat cert.cTwentyTwo 2)
        (sAdd (sMulNat cert.cTwenty 2)
          (sAdd (sMulNat cert.cEighteen 2)
            (sAdd (sMulNat cert.cSixteen 2)
              (sAdd (sMulNat cert.cFourteen 2)
                (sAdd (sMulNat cert.cTwelve 2)
                  (sAdd (sMulNat cert.cTen 2)
                    (sAdd (sMulNat cert.cEight 2)
                      (sAdd (sMulNat cert.cSix 2)
                        (sAdd (sMulNat cert.cFour 2) (sumAlpha cert.rads)))))))))))).toReal ∧
    calcMQuadUb24D (sMulNat cert.cBesselTwo 2).mag (sMulNat cert.cFour 2).mag
      (sMulNat cert.cSix 2).mag (sMulNat cert.cEight 2).mag (sMulNat cert.cTen 2).mag
      (sMulNat cert.cTwelve 2).mag (sMulNat cert.cFourteen 2).mag (sMulNat cert.cSixteen 2).mag
      (sMulNat cert.cEighteen 2).mag (sMulNat cert.cTwenty 2).mag (sMulNat cert.cTwentyTwo 2).mag
      cert.rads ≤ cert.mQuadUb ∧
    cert.mQuadUb ≤ 4 * W2_DEN ∧
    448000 * (sMulNat cert.cBesselTwo 2).mag + 5440 * (sMulNat cert.cFour 2).mag +
      2000 * (sMulNat cert.cSix 2).mag + 120 * (sMulNat cert.cEight 2).mag +
      70 * (sMulNat cert.cTen 2).mag + 16 * (sMulNat cert.cTwelve 2).mag +
      12 * (sMulNat cert.cFourteen 2).mag + 8 * (sMulNat cert.cSixteen 2).mag +
      8 * (sMulNat cert.cEighteen 2).mag + 8 * (sMulNat cert.cTwenty 2).mag +
      8 * (sMulNat cert.cTwentyTwo 2).mag + 8 * sumAlphaMag cert.rads ≤ cert.errG ∧
    345600000 * (sMulNat cert.cBesselTwo 2).mag + 896000 * (sMulNat cert.cFour 2).mag +
      29760 * (sMulNat cert.cSix 2).mag + 12720 * (sMulNat cert.cEight 2).mag +
      1520 * (sMulNat cert.cTen 2).mag + 860 * (sMulNat cert.cTwelve 2).mag +
      336 * (sMulNat cert.cFourteen 2).mag + 280 * (sMulNat cert.cSixteen 2).mag +
      256 * (sMulNat cert.cEighteen 2).mag + 288 * (sMulNat cert.cTwenty 2).mag +
      320 * (sMulNat cert.cTwentyTwo 2).mag + 352 * sumAlphaMag cert.rads ≤ cert.errL ∧
    calcTailUb24D (sMulNat cert.cBesselTwo 2).mag (sMulNat cert.cFour 2).mag
      (sMulNat cert.cSix 2).mag (sMulNat cert.cEight 2).mag (sMulNat cert.cTen 2).mag
      (sMulNat cert.cTwelve 2).mag (sMulNat cert.cFourteen 2).mag (sMulNat cert.cSixteen 2).mag
      (sMulNat cert.cEighteen 2).mag (sMulNat cert.cTwenty 2).mag (sMulNat cert.cTwentyTwo 2).mag
      cert.sTail cert.rads ≤ cert.zZeroScaled := by
  unfold checkGlobalCert24D at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_beq_def, beq_iff_eq, nat_mul_def,
    nat_add_def, and_assoc] at h
  rcases h with ⟨hsLo, hsHi, hrAll, hrUnit, hcuts, hz0, hagg, hh0, hqLo, hqHi, heg, hel, htail⟩
  have hz0_eq := sEq_sound hz0
  simp only [sAdd_toReal, sOfNat_toReal, Nat.cast_mul, Nat.cast_ofNat] at hz0_eq
  have hh0_le := sGeNat_sound hh0
  exact ⟨hsLo, hsHi, hrAll, hrUnit, hcuts, hz0_eq, hagg, hh0_le, hqLo, hqHi,
    by omega, by omega, htail⟩

theorem scaledRadial_eq_mul_toDualProfile {cert : GlobalCert24D}
    (h : checkGlobalCert24D cert = true) (t : ℝ) :
    cert.scaledRadial t = (W2_DEN : ℝ) * cert.toDualProfile t := by
  rcases checkGlobalCert24D_unpack h with
    ⟨_, _, hrads, hunit1, hcuts, hz0_eq, hagg, _, _, _, _, _, _⟩
  have hrad_sum := checkRadiiAggregation_sum_eq24D (sMulNat cert.cTwentyFour 2) cert.cuts t 0 cert.rads hrads hagg
  rw [hunit1, Nat.cast_one, one_mul, sMulNat_toReal] at hrad_sum
  simp only [Nat.zero_add, Nat.cast_ofNat] at hrad_sum
  have hall_sum := allCutsSumAt_weighted_sum24D hrads hcuts t
  have hr0_val : radValueAt24D cert.rads 0 = 0 := rfl
  rw [Finset.sum_range_succ', hr0_val, zero_mul, omega24_zero, mul_one] at hall_sum
  have hmatch :
      (∑ k ∈ Finset.range cert.rads.length,
        (allCutsSumAt (k + 1) cert.cuts).toReal * omega24 (radValueAt24D cert.rads (k + 1) * t)) =
      (∑ k ∈ Finset.range cert.rads.length,
        (allCutsSumAt (k + 1) cert.cuts).toReal *
          omega24 (radToReal (cert.rads.getD k defaultRadius24D) * t)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < cert.rads.length := Finset.mem_range.mp hk
    have hrad_val : radValueAt24D cert.rads (k + 1) = radToReal (cert.rads.getD k defaultRadius24D) := by
      unfold radValueAt24D
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
    rw [hrad_val]
  rw [hmatch] at hall_sum
  unfold GlobalCert24D.scaledRadial GlobalCert24D.toDualProfile dualProfile
  rw [hrad_sum]
  have hmap : (cert.cuts.map toPlanarCut24D).map (fun C => C.weight * C.response t) =
      cert.cuts.map (fun c => (toPlanarCut24D c).weight * (toPlanarCut24D c).response t) := by
    rw [List.map_map]; rfl
  rw [hmap]
  unfold W2_DEN at hall_sum
  unfold W2_DEN W_DEN
  push_cast at hall_sum ⊢
  linarith only [hz0_eq, hall_sum]

private theorem sumAlpha_toReal24D (rs : List RationalRadius) :
    (sumAlpha rs).toReal = (rs.map fun r => r.alpha.toReal).sum := by
  induction rs with
  | nil => simp [sumAlpha]
  | cons r rest ih => simp [sumAlpha, sAdd_toReal, ih]

theorem toDualProfile_zero_ge_one {cert : GlobalCert24D} (h : checkGlobalCert24D cert = true) :
    1 ≤ cert.toDualProfile 0 := by
  rcases checkGlobalCert24D_unpack h with ⟨_, _, _, _, _, _, _, hh0, _, _, _, _, _⟩
  have hsc := scaledRadial_eq_mul_toDualProfile h 0
  have hj2_zero : besselJ 2 0 = 0 := besselJ_succ_at_zero 1
  have hg0 : cert.scaledRadial 0 =
      (sAdd (sOfNat cert.zZeroScaled)
        (sAdd (sMulNat cert.cTwentyTwo 2)
          (sAdd (sMulNat cert.cTwenty 2)
            (sAdd (sMulNat cert.cEighteen 2)
              (sAdd (sMulNat cert.cSixteen 2)
                (sAdd (sMulNat cert.cFourteen 2)
                  (sAdd (sMulNat cert.cTwelve 2)
                    (sAdd (sMulNat cert.cTen 2)
                      (sAdd (sMulNat cert.cEight 2)
                        (sAdd (sMulNat cert.cSix 2)
                          (sAdd (sMulNat cert.cFour 2) (sumAlpha cert.rads)))))))))))).toReal := by
    unfold GlobalCert24D.scaledRadial
    simp only [hj2_zero, omega4_zero, omega6_zero, omega8_zero, omega10_zero, omega12_zero,
      omega14_zero, omega16_zero, omega18_zero, omega20_zero, omega22_zero, omega24_zero,
      mul_zero, mul_one, sAdd_toReal, sOfNat_toReal, sMulNat_toReal, Nat.cast_ofNat, sumAlpha_toReal24D]
    ring
  rw [← hg0, hsc] at hh0
  have hw2 : (0 : ℝ) < (W2_DEN : ℝ) := by unfold W2_DEN; positivity
  nlinarith

private theorem sumRadiiQuadUb24D_bound (rs : List RationalRadius)
    (hrs : checkAllRadii rs = true) (t : ℝ) :
    |(rs.map fun r => r.alpha.toReal * (omega24 (radToReal r * t) - 1)).sum| ≤
      (sumRadiiQuadUb24D rs : ℝ) * t ^ 2 := by
  induction rs with
  | nil => simp [sumRadiiQuadUb24D]
  | cons r rest ih =>
    unfold checkAllRadii at hrs; rw [Bool.and_eq_true] at hrs
    have hr_ok := checkRationalRadius_unpack hrs.1
    simp only [List.map_cons, List.sum_cons, sumRadiiQuadUb24D, nat_add_def, nat_mul_def,
      Nat.cast_add]
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih hrs.2))
    rw [abs_mul, abs_sInt_toReal]
    calc (r.alpha.mag : ℝ) * |omega24 (radToReal r * t) - 1|
      _ ≤ (r.alpha.mag : ℝ) * ((radToReal r * t) ^ 2 / 48) :=
          mul_le_mul_of_nonneg_left (abs_omega24_sub_one_le _) (Nat.cast_nonneg _)
      _ = (((r.alpha.mag * (r.rNum * r.rNum) : Nat) : ℝ) /
            ((48 * (r.rDen * r.rDen) : Nat) : ℝ)) * t ^ 2 := by
          unfold radToReal; push_cast; ring
      _ ≤ (cdivNat (r.alpha.mag * (r.rNum * r.rNum)) (48 * (r.rDen * r.rDen)) : ℝ) * t ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
          exact div_le_cdivNat _ _ (Nat.mul_pos (by norm_num) (Nat.mul_pos hr_ok.2.1 hr_ok.2.1))

theorem toDualProfile_nonneg_near_origin {cert : GlobalCert24D}
    (h : checkGlobalCert24D cert = true) {t : ℝ} (ht0 : 0 < t) (htHalf : t ≤ 1 / 2) :
    0 ≤ cert.toDualProfile t := by
  rcases checkGlobalCert24D_unpack h with
    ⟨_, _, hrads, _, _, _, _, _, hqLo, hqHi, _, _, _⟩
  have hsc_t := scaledRadial_eq_mul_toDualProfile h t
  have hsc_0 := scaledRadial_eq_mul_toDualProfile h 0
  have hg0_ge : (W2_DEN : ℝ) ≤ cert.scaledRadial 0 := by
    rw [hsc_0]
    have h1 := toDualProfile_zero_ge_one h
    have hw2 : (0 : ℝ) ≤ (W2_DEN : ℝ) := by unfold W2_DEN; positivity
    exact le_mul_of_one_le_right hw2 h1
  have hlist :
      (cert.rads.map fun r => r.alpha.toReal * omega24 (radToReal r * t)).sum -
        (cert.rads.map fun r => r.alpha.toReal).sum =
      (cert.rads.map fun r => r.alpha.toReal * (omega24 (radToReal r * t) - 1)).sum := by
    induction cert.rads with
    | nil => simp
    | cons r rest ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith [ih]
  have hj2_zero : besselJ 2 0 = 0 := besselJ_succ_at_zero 1
  have hdiff_eq :
      cert.scaledRadial t - cert.scaledRadial 0 =
        (2 * cert.cBesselTwo.toReal) * besselJ 2 t +
        ((2 * cert.cFour.toReal) * (omega4 t - 1) +
          ((2 * cert.cSix.toReal) * (omega6 t - 1) +
            ((2 * cert.cEight.toReal) * (omega8 t - 1) +
              ((2 * cert.cTen.toReal) * (omega10 t - 1) +
                ((2 * cert.cTwelve.toReal) * (omega12 t - 1) +
                  ((2 * cert.cFourteen.toReal) * (omega14 t - 1) +
                    ((2 * cert.cSixteen.toReal) * (omega16 t - 1) +
                      ((2 * cert.cEighteen.toReal) * (omega18 t - 1) +
                        ((2 * cert.cTwenty.toReal) * (omega20 t - 1) +
                          ((2 * cert.cTwentyTwo.toReal) * (omega22 t - 1) +
                            (cert.rads.map fun r => r.alpha.toReal * (omega24 (radToReal r * t) - 1)).sum)))))))))) := by
    unfold GlobalCert24D.scaledRadial
    simp only [hj2_zero, omega4_zero, omega6_zero, omega8_zero, omega10_zero, omega12_zero,
      omega14_zero, omega16_zero, omega18_zero, omega20_zero, omega22_zero, omega24_zero,
      mul_zero, mul_one]
    linarith [hlist]
  have hcJ2_mag : |2 * cert.cBesselTwo.toReal| = ((sMulNat cert.cBesselTwo 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc4_mag : |2 * cert.cFour.toReal| = ((sMulNat cert.cFour 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc6_mag : |2 * cert.cSix.toReal| = ((sMulNat cert.cSix 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc8_mag : |2 * cert.cEight.toReal| = ((sMulNat cert.cEight 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc10_mag : |2 * cert.cTen.toReal| = ((sMulNat cert.cTen 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc12_mag : |2 * cert.cTwelve.toReal| = ((sMulNat cert.cTwelve 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc14_mag : |2 * cert.cFourteen.toReal| = ((sMulNat cert.cFourteen 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc16_mag : |2 * cert.cSixteen.toReal| = ((sMulNat cert.cSixteen 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc18_mag : |2 * cert.cEighteen.toReal| = ((sMulNat cert.cEighteen 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc20_mag : |2 * cert.cTwenty.toReal| = ((sMulNat cert.cTwenty 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc22_mag : |2 * cert.cTwentyTwo.toReal| = ((sMulNat cert.cTwentyTwo 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hbJ2 : |(2 * cert.cBesselTwo.toReal) * besselJ 2 t| ≤
      (cdivNat (sMulNat cert.cBesselTwo 2).mag 8 : ℝ) * t ^ 2 := by
    rw [abs_mul, hcJ2_mag]
    calc ((sMulNat cert.cBesselTwo 2).mag : ℝ) * |besselJ 2 t|
      _ ≤ ((sMulNat cert.cBesselTwo 2).mag : ℝ) * (t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left (abs_besselJ_2_le_sq_div_8 t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.cBesselTwo 2).mag : ℝ) / (8 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.cBesselTwo 2).mag 8 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 8 (by omega)) (sq_nonneg t)
  have hb4 : |(2 * cert.cFour.toReal) * (omega4 t - 1)| ≤
      (cdivNat (sMulNat cert.cFour 2).mag 8 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc4_mag]
    calc ((sMulNat cert.cFour 2).mag : ℝ) * |omega4 t - 1|
      _ ≤ ((sMulNat cert.cFour 2).mag : ℝ) * (t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left (abs_omega4_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.cFour 2).mag : ℝ) / (8 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.cFour 2).mag 8 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 8 (by omega)) (sq_nonneg t)
  have hb6 : |(2 * cert.cSix.toReal) * (omega6 t - 1)| ≤
      (cdivNat (sMulNat cert.cSix 2).mag 12 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc6_mag]
    calc ((sMulNat cert.cSix 2).mag : ℝ) * |omega6 t - 1|
      _ ≤ ((sMulNat cert.cSix 2).mag : ℝ) * (t ^ 2 / 12) :=
          mul_le_mul_of_nonneg_left (abs_omega6_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.cSix 2).mag : ℝ) / (12 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.cSix 2).mag 12 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 12 (by omega)) (sq_nonneg t)
  have hb8 : |(2 * cert.cEight.toReal) * (omega8 t - 1)| ≤
      (cdivNat (sMulNat cert.cEight 2).mag 16 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc8_mag]
    calc ((sMulNat cert.cEight 2).mag : ℝ) * |omega8 t - 1|
      _ ≤ ((sMulNat cert.cEight 2).mag : ℝ) * (t ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left (abs_omega8_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.cEight 2).mag : ℝ) / (16 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.cEight 2).mag 16 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 16 (by omega)) (sq_nonneg t)
  have hb10 : |(2 * cert.cTen.toReal) * (omega10 t - 1)| ≤
      (cdivNat (sMulNat cert.cTen 2).mag 20 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc10_mag]
    calc ((sMulNat cert.cTen 2).mag : ℝ) * |omega10 t - 1|
      _ ≤ ((sMulNat cert.cTen 2).mag : ℝ) * (t ^ 2 / 20) :=
          mul_le_mul_of_nonneg_left (abs_omega10_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.cTen 2).mag : ℝ) / (20 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.cTen 2).mag 20 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 20 (by omega)) (sq_nonneg t)
  have hb12 : |(2 * cert.cTwelve.toReal) * (omega12 t - 1)| ≤
      (cdivNat (sMulNat cert.cTwelve 2).mag 24 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc12_mag]
    calc ((sMulNat cert.cTwelve 2).mag : ℝ) * |omega12 t - 1|
      _ ≤ ((sMulNat cert.cTwelve 2).mag : ℝ) * (t ^ 2 / 24) :=
          mul_le_mul_of_nonneg_left (abs_omega12_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.cTwelve 2).mag : ℝ) / (24 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.cTwelve 2).mag 24 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 24 (by omega)) (sq_nonneg t)
  have hb14 : |(2 * cert.cFourteen.toReal) * (omega14 t - 1)| ≤
      (cdivNat (sMulNat cert.cFourteen 2).mag 28 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc14_mag]
    calc ((sMulNat cert.cFourteen 2).mag : ℝ) * |omega14 t - 1|
      _ ≤ ((sMulNat cert.cFourteen 2).mag : ℝ) * (t ^ 2 / 28) :=
          mul_le_mul_of_nonneg_left (abs_omega14_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.cFourteen 2).mag : ℝ) / (28 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.cFourteen 2).mag 28 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 28 (by omega)) (sq_nonneg t)
  have hb16 : |(2 * cert.cSixteen.toReal) * (omega16 t - 1)| ≤
      (cdivNat (sMulNat cert.cSixteen 2).mag 32 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc16_mag]
    calc ((sMulNat cert.cSixteen 2).mag : ℝ) * |omega16 t - 1|
      _ ≤ ((sMulNat cert.cSixteen 2).mag : ℝ) * (t ^ 2 / 32) :=
          mul_le_mul_of_nonneg_left (abs_omega16_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.cSixteen 2).mag : ℝ) / (32 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.cSixteen 2).mag 32 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 32 (by omega)) (sq_nonneg t)
  have hb18 : |(2 * cert.cEighteen.toReal) * (omega18 t - 1)| ≤
      (cdivNat (sMulNat cert.cEighteen 2).mag 36 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc18_mag]
    calc ((sMulNat cert.cEighteen 2).mag : ℝ) * |omega18 t - 1|
      _ ≤ ((sMulNat cert.cEighteen 2).mag : ℝ) * (t ^ 2 / 36) :=
          mul_le_mul_of_nonneg_left (abs_omega18_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.cEighteen 2).mag : ℝ) / (36 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.cEighteen 2).mag 36 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 36 (by omega)) (sq_nonneg t)
  have hb20 : |(2 * cert.cTwenty.toReal) * (omega20 t - 1)| ≤
      (cdivNat (sMulNat cert.cTwenty 2).mag 40 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc20_mag]
    calc ((sMulNat cert.cTwenty 2).mag : ℝ) * |omega20 t - 1|
      _ ≤ ((sMulNat cert.cTwenty 2).mag : ℝ) * (t ^ 2 / 40) :=
          mul_le_mul_of_nonneg_left (abs_omega20_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.cTwenty 2).mag : ℝ) / (40 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.cTwenty 2).mag 40 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 40 (by omega)) (sq_nonneg t)
  have hb22 : |(2 * cert.cTwentyTwo.toReal) * (omega22 t - 1)| ≤
      (cdivNat (sMulNat cert.cTwentyTwo 2).mag 44 : ℝ) * t ^ 2 := by
    rw [abs_mul, hc22_mag]
    calc ((sMulNat cert.cTwentyTwo 2).mag : ℝ) * |omega22 t - 1|
      _ ≤ ((sMulNat cert.cTwentyTwo 2).mag : ℝ) * (t ^ 2 / 44) :=
          mul_le_mul_of_nonneg_left (abs_omega22_sub_one_le t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.cTwentyTwo 2).mag : ℝ) / (44 : Nat)) * t ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.cTwentyTwo 2).mag 44 : ℝ) * t ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 44 (by omega)) (sq_nonneg t)
  have hb24 := sumRadiiQuadUb24D_bound cert.rads hrads t
  have hdiff_abs : |cert.scaledRadial t - cert.scaledRadial 0| ≤
      (calcMQuadUb24D (sMulNat cert.cBesselTwo 2).mag (sMulNat cert.cFour 2).mag
        (sMulNat cert.cSix 2).mag (sMulNat cert.cEight 2).mag (sMulNat cert.cTen 2).mag
        (sMulNat cert.cTwelve 2).mag (sMulNat cert.cFourteen 2).mag (sMulNat cert.cSixteen 2).mag
        (sMulNat cert.cEighteen 2).mag (sMulNat cert.cTwenty 2).mag (sMulNat cert.cTwentyTwo 2).mag
        cert.rads : ℝ) * t ^ 2 := by
    rw [hdiff_eq]
    unfold calcMQuadUb24D
    simp only [nat_add_def, Nat.cast_add]
    have h20_24 := (abs_add_le ((2 * cert.cTwenty.toReal) * (omega20 t - 1))
      ((2 * cert.cTwentyTwo.toReal) * (omega22 t - 1) +
        (cert.rads.map fun r => r.alpha.toReal * (omega24 (radToReal r * t) - 1)).sum)).trans
      (add_le_add hb20 ((abs_add_le _ _).trans (add_le_add hb22 hb24)))
    have h18_24 := (abs_add_le ((2 * cert.cEighteen.toReal) * (omega18 t - 1)) _).trans
      (add_le_add hb18 h20_24)
    have h16_24 := (abs_add_le ((2 * cert.cSixteen.toReal) * (omega16 t - 1)) _).trans
      (add_le_add hb16 h18_24)
    have h14_24 := (abs_add_le ((2 * cert.cFourteen.toReal) * (omega14 t - 1)) _).trans
      (add_le_add hb14 h16_24)
    have h12_24 := (abs_add_le ((2 * cert.cTwelve.toReal) * (omega12 t - 1)) _).trans
      (add_le_add hb12 h14_24)
    have h10_24 := (abs_add_le ((2 * cert.cTen.toReal) * (omega10 t - 1)) _).trans
      (add_le_add hb10 h12_24)
    have h8_24 := (abs_add_le ((2 * cert.cEight.toReal) * (omega8 t - 1)) _).trans
      (add_le_add hb8 h10_24)
    have h6_24 := (abs_add_le ((2 * cert.cSix.toReal) * (omega6 t - 1)) _).trans
      (add_le_add hb6 h8_24)
    have h4_24 := (abs_add_le ((2 * cert.cFour.toReal) * (omega4 t - 1)) _).trans
      (add_le_add hb4 h6_24)
    have hsum := (abs_add_le ((2 * cert.cBesselTwo.toReal) * besselJ 2 t) _).trans
      (add_le_add hbJ2 h4_24)
    exact hsum.trans_eq (by ring)
  have ht2_le_quarter : t ^ 2 ≤ 1 / 4 := by nlinarith only [ht0, htHalf]
  have hm_le :
      (calcMQuadUb24D (sMulNat cert.cBesselTwo 2).mag (sMulNat cert.cFour 2).mag
        (sMulNat cert.cSix 2).mag (sMulNat cert.cEight 2).mag (sMulNat cert.cTen 2).mag
        (sMulNat cert.cTwelve 2).mag (sMulNat cert.cFourteen 2).mag (sMulNat cert.cSixteen 2).mag
        (sMulNat cert.cEighteen 2).mag (sMulNat cert.cTwenty 2).mag (sMulNat cert.cTwentyTwo 2).mag
        cert.rads : ℝ) * t ^ 2 ≤ (W2_DEN : ℝ) := by
    have hle4W : (calcMQuadUb24D (sMulNat cert.cBesselTwo 2).mag (sMulNat cert.cFour 2).mag
        (sMulNat cert.cSix 2).mag (sMulNat cert.cEight 2).mag (sMulNat cert.cTen 2).mag
        (sMulNat cert.cTwelve 2).mag (sMulNat cert.cFourteen 2).mag (sMulNat cert.cSixteen 2).mag
        (sMulNat cert.cEighteen 2).mag (sMulNat cert.cTwenty 2).mag (sMulNat cert.cTwentyTwo 2).mag
        cert.rads : ℝ) ≤ 4 * (W2_DEN : ℝ) := by
      have h4 := hqLo.trans hqHi
      exact_mod_cast h4
    calc (calcMQuadUb24D (sMulNat cert.cBesselTwo 2).mag (sMulNat cert.cFour 2).mag
            (sMulNat cert.cSix 2).mag (sMulNat cert.cEight 2).mag (sMulNat cert.cTen 2).mag
            (sMulNat cert.cTwelve 2).mag (sMulNat cert.cFourteen 2).mag (sMulNat cert.cSixteen 2).mag
            (sMulNat cert.cEighteen 2).mag (sMulNat cert.cTwenty 2).mag (sMulNat cert.cTwentyTwo 2).mag
            cert.rads : ℝ) * t ^ 2
      _ ≤ (calcMQuadUb24D (sMulNat cert.cBesselTwo 2).mag (sMulNat cert.cFour 2).mag
            (sMulNat cert.cSix 2).mag (sMulNat cert.cEight 2).mag (sMulNat cert.cTen 2).mag
            (sMulNat cert.cTwelve 2).mag (sMulNat cert.cFourteen 2).mag (sMulNat cert.cSixteen 2).mag
            (sMulNat cert.cEighteen 2).mag (sMulNat cert.cTwenty 2).mag (sMulNat cert.cTwentyTwo 2).mag
            cert.rads : ℝ) * (1 / 4) :=
          mul_le_mul_of_nonneg_left ht2_le_quarter (Nat.cast_nonneg _)
      _ ≤ (W2_DEN : ℝ) := by linarith only [hle4W]
  have hsc_nn : 0 ≤ cert.scaledRadial t := by
    have hlo := (abs_le.mp (hdiff_abs.trans hm_le)).1
    linarith only [hlo, hg0_ge]
  rw [hsc_t] at hsc_nn
  exact nonneg_of_mul_nonneg_right hsc_nn (by unfold W2_DEN; positivity)

private theorem le_minNat_of_le {x : ℝ} {a b : Nat} (ha : x ≤ (a : ℝ)) (hb : x ≤ (b : ℝ)) :
    x ≤ (minNat a b : ℝ) := by
  unfold minNat
  split_ifs <;> assumption

private theorem sumRadiiTailUb24D_bound {tTail : Nat} (htTail : 1 ≤ tTail)
    {t : ℝ} (ht : (tTail : ℝ) ≤ t)
    (rs : List RationalRadius) (hrs : checkAllRadii rs = true) :
    |(rs.map fun r => r.alpha.toReal * omega24 (radToReal r * t)).sum| ≤
      (sumRadiiTailUb24D tTail rs : ℝ) := by
  induction rs with
  | nil => simp [sumRadiiTailUb24D]
  | cons r rest ih =>
    unfold checkAllRadii at hrs; rw [Bool.and_eq_true] at hrs
    rcases checkRationalRadius_unpack hrs.1 with ⟨hrNum, hrDen, _, _, _⟩
    simp only [List.map_cons, List.sum_cons, sumRadiiTailUb24D, nat_add_def, nat_mul_def,
      Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih hrs.2))
    rw [abs_mul, abs_sInt_toReal]
    have htriv : (r.alpha.mag : ℝ) * |omega24 (radToReal r * t)| ≤ (r.alpha.mag : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_omega24_le_one _)
    by_cases h4 : 4 * r.rDen ≤ r.rNum * tTail
    · have hble : Nat.ble (4 * r.rDen) (r.rNum * tTail) = true := Nat.ble_eq.mpr h4
      simp only [hble, ↓reduceIte]
      refine le_minNat_of_le htriv ?_
      set pt : Nat := r.rNum * tTail
      set q : Nat := r.rDen
      have hrDen_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hrDen)
      have hr_pos : 0 < radToReal r := by unfold radToReal; positivity
      have hrt_mono : radToReal r * (tTail : ℝ) ≤ radToReal r * t :=
        mul_le_mul_of_nonneg_left ht hr_pos.le
      have h4R : (4 : ℝ) ≤ radToReal r * (tTail : ℝ) := by
        unfold radToReal
        rw [div_mul_eq_mul_div, le_div_iff₀ hrDen_pos]
        exact_mod_cast h4
      have hrt4 : (4 : ℝ) ≤ radToReal r * t := h4R.trans hrt_mono
      have hpow11_mono : (radToReal r * (tTail : ℝ)) ^ 11 ≤ (radToReal r * t) ^ 11 :=
        pow_le_pow_left₀ (by linarith) hrt_mono 11
      have hom24_tail : |omega24 (radToReal r * t)| ≤
          81749606400 / (radToReal r * (tTail : ℝ)) ^ 11 :=
        (abs_omega24_le_div_pow_11 hrt4).trans
          (div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) 11) hpow11_mono)
      have hpt_nat : 1 ≤ pt := Nat.mul_pos hrNum htTail
      have hptR_pos : (0 : ℝ) < (pt : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hpt_nat)
      have hpt2_nat : 1 ≤ pt * pt := Nat.mul_pos hpt_nat hpt_nat
      have hpt4_nat : 1 ≤ (pt * pt) * (pt * pt) := Nat.mul_pos hpt2_nat hpt2_nat
      have hpt8_nat : 1 ≤ ((pt * pt) * (pt * pt)) * ((pt * pt) * (pt * pt)) :=
        Nat.mul_pos hpt4_nat hpt4_nat
      have hpt10_nat : 1 ≤ (((pt * pt) * (pt * pt)) * ((pt * pt) * (pt * pt))) * (pt * pt) :=
        Nat.mul_pos hpt8_nat hpt2_nat
      have hpt11_nat : 1 ≤ ((((pt * pt) * (pt * pt)) * ((pt * pt) * (pt * pt))) * (pt * pt)) * pt :=
        Nat.mul_pos hpt10_nat hpt_nat
      calc (r.alpha.mag : ℝ) * |omega24 (radToReal r * t)|
        _ ≤ (r.alpha.mag : ℝ) * (81749606400 / (radToReal r * (tTail : ℝ)) ^ 11) :=
            mul_le_mul_of_nonneg_left hom24_tail (Nat.cast_nonneg _)
        _ = ((r.alpha.mag * (81749606400 * (((((q * q) * (q * q)) * ((q * q) * (q * q))) * (q * q)) * q)) : Nat) : ℝ) /
              ((((((pt * pt) * (pt * pt)) * ((pt * pt) * (pt * pt))) * (pt * pt)) * pt : Nat) : ℝ) := by
            unfold radToReal
            have hpt_cast : (r.rNum : ℝ) * (tTail : ℝ) = (pt : ℝ) := by
              dsimp only [pt]; push_cast; ring
            have hq_cast : (r.rDen : ℝ) = (q : ℝ) := rfl
            rw [hq_cast]
            push_cast
            field_simp [hrDen_pos.ne', hptR_pos.ne']
            rw [← hpt_cast]
            ring
        _ ≤ (cdivNat (r.alpha.mag * (81749606400 * (((((q * q) * (q * q)) * ((q * q) * (q * q))) * (q * q)) * q)))
              (((((pt * pt) * (pt * pt)) * ((pt * pt) * (pt * pt))) * (pt * pt)) * pt) : ℝ) :=
            div_le_cdivNat _ _ hpt11_nat
    · have hble : Nat.ble (4 * r.rDen) (r.rNum * tTail) = false :=
        Bool.eq_false_iff.mpr fun h => h4 (Nat.ble_eq.mp h)
      rw [hble]
      simpa using htriv
theorem toDualProfile_nonneg_tail {cert : GlobalCert24D}
    (h : checkGlobalCert24D cert = true) {t : ℝ}
    (ht : ((cert.sTail * cert.sTail : Nat) : ℝ) ≤ t) :
    0 ≤ cert.toDualProfile t := by
  rcases checkGlobalCert24D_unpack h with
    ⟨hs4, _, hrads, _, _, _, _, _, _, _, _, _, htail⟩
  have htTail_nat : 16 ≤ cert.sTail * cert.sTail := by nlinarith
  have ht16 : (16 : ℝ) ≤ t := by
    have h16 : (16 : ℝ) ≤ ((cert.sTail * cert.sTail : Nat) : ℝ) := by exact_mod_cast htTail_nat
    exact h16.trans ht
  have ht4 : (4 : ℝ) ≤ t := by linarith [ht16]
  have hs_nat : 1 ≤ cert.sTail := by omega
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
  have hs4_le_t2 : (cert.sTail : ℝ) ^ 4 ≤ t ^ 2 := by
    have : (cert.sTail : ℝ) ^ 4 = ((cert.sTail : ℝ) ^ 2) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (sq_nonneg _) hs2_le_t 2
  have hs5_le : (cert.sTail : ℝ) ^ 5 ≤ t ^ 2 * Real.sqrt t := by
    have : (cert.sTail : ℝ) ^ 5 = (cert.sTail : ℝ) ^ 4 * (cert.sTail : ℝ) := by ring
    rw [this]
    exact mul_le_mul hs4_le_t2 hs_le_sqrt hs_pos.le (sq_nonneg t)
  have hs6_le : (cert.sTail : ℝ) ^ 6 ≤ t ^ 3 := by
    have : (cert.sTail : ℝ) ^ 6 = ((cert.sTail : ℝ) ^ 2) ^ 3 := by ring
    rw [this]
    exact pow_le_pow_left₀ (sq_nonneg _) hs2_le_t 3
  have hs8_le : (cert.sTail : ℝ) ^ 8 ≤ t ^ 4 := by
    have : (cert.sTail : ℝ) ^ 8 = ((cert.sTail : ℝ) ^ 2) ^ 4 := by ring
    rw [this]
    exact pow_le_pow_left₀ (sq_nonneg _) hs2_le_t 4
  have hs10_le : (cert.sTail : ℝ) ^ 10 ≤ t ^ 5 := by
    have : (cert.sTail : ℝ) ^ 10 = ((cert.sTail : ℝ) ^ 2) ^ 5 := by ring
    rw [this]
    exact pow_le_pow_left₀ (sq_nonneg _) hs2_le_t 5
  have hs12_le : (cert.sTail : ℝ) ^ 12 ≤ t ^ 6 := by
    have : (cert.sTail : ℝ) ^ 12 = ((cert.sTail : ℝ) ^ 2) ^ 6 := by ring
    rw [this]
    exact pow_le_pow_left₀ (sq_nonneg _) hs2_le_t 6
  have hs14_le : (cert.sTail : ℝ) ^ 14 ≤ t ^ 7 := by
    have : (cert.sTail : ℝ) ^ 14 = ((cert.sTail : ℝ) ^ 2) ^ 7 := by ring
    rw [this]
    exact pow_le_pow_left₀ (sq_nonneg _) hs2_le_t 7
  have hs16_le : (cert.sTail : ℝ) ^ 16 ≤ t ^ 8 := by
    have : (cert.sTail : ℝ) ^ 16 = ((cert.sTail : ℝ) ^ 2) ^ 8 := by ring
    rw [this]
    exact pow_le_pow_left₀ (sq_nonneg _) hs2_le_t 8
  have hs18_le : (cert.sTail : ℝ) ^ 18 ≤ t ^ 9 := by
    have : (cert.sTail : ℝ) ^ 18 = ((cert.sTail : ℝ) ^ 2) ^ 9 := by ring
    rw [this]
    exact pow_le_pow_left₀ (sq_nonneg _) hs2_le_t 9
  have hs20_le : (cert.sTail : ℝ) ^ 20 ≤ t ^ 10 := by
    have : (cert.sTail : ℝ) ^ 20 = ((cert.sTail : ℝ) ^ 2) ^ 10 := by ring
    rw [this]
    exact pow_le_pow_left₀ (sq_nonneg _) hs2_le_t 10
  have hcJ2_mag : |2 * cert.cBesselTwo.toReal| = ((sMulNat cert.cBesselTwo 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc4_mag : |2 * cert.cFour.toReal| = ((sMulNat cert.cFour 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc6_mag : |2 * cert.cSix.toReal| = ((sMulNat cert.cSix 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc8_mag : |2 * cert.cEight.toReal| = ((sMulNat cert.cEight 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc10_mag : |2 * cert.cTen.toReal| = ((sMulNat cert.cTen 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc12_mag : |2 * cert.cTwelve.toReal| = ((sMulNat cert.cTwelve 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc14_mag : |2 * cert.cFourteen.toReal| = ((sMulNat cert.cFourteen 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc16_mag : |2 * cert.cSixteen.toReal| = ((sMulNat cert.cSixteen 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc18_mag : |2 * cert.cEighteen.toReal| = ((sMulNat cert.cEighteen 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc20_mag : |2 * cert.cTwenty.toReal| = ((sMulNat cert.cTwenty 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  have hc22_mag : |2 * cert.cTwentyTwo.toReal| = ((sMulNat cert.cTwentyTwo 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat, mul_comm]
  set tT : Nat := cert.sTail * cert.sTail
  have ht2_nat : 1 ≤ tT := Nat.mul_pos hs_nat hs_nat
  have hs3_nat : 1 ≤ tT * cert.sTail := Nat.mul_pos ht2_nat hs_nat
  have hs5_nat : 1 ≤ (tT * tT) * cert.sTail :=
    Nat.mul_pos (Nat.mul_pos ht2_nat ht2_nat) hs_nat
  have ht3_nat : 1 ≤ (tT * tT) * tT :=
    Nat.mul_pos (Nat.mul_pos ht2_nat ht2_nat) ht2_nat
  have ht4_nat : 1 ≤ ((tT * tT) * tT) * tT := Nat.mul_pos ht3_nat ht2_nat
  have ht5_nat : 1 ≤ (((tT * tT) * tT) * tT) * tT := Nat.mul_pos ht4_nat ht2_nat
  have ht6_nat : 1 ≤ ((((tT * tT) * tT) * tT) * tT) * tT := Nat.mul_pos ht5_nat ht2_nat
  have ht7_nat : 1 ≤ (((((tT * tT) * tT) * tT) * tT) * tT) * tT := Nat.mul_pos ht6_nat ht2_nat
  have ht8_nat : 1 ≤ ((((((tT * tT) * tT) * tT) * tT) * tT) * tT) * tT := Nat.mul_pos ht7_nat ht2_nat
  have ht9_nat : 1 ≤ (((((((tT * tT) * tT) * tT) * tT) * tT) * tT) * tT) * tT := Nat.mul_pos ht8_nat ht2_nat
  have ht10_nat : 1 ≤ ((((((((tT * tT) * tT) * tT) * tT) * tT) * tT) * tT) * tT) * tT := Nat.mul_pos ht9_nat ht2_nat
  have hbJ2 : |(2 * cert.cBesselTwo.toReal) * besselJ 2 t| ≤
      (cdivNat (sMulNat cert.cBesselTwo 2).mag cert.sTail : ℝ) := by
    rw [abs_mul, hcJ2_mag]
    have hj2 : |besselJ 2 t| ≤ 1 / (cert.sTail : ℝ) :=
      (abs_besselJ_two_le_inv_sqrt ht4).trans
        (one_div_le_one_div_of_le hs_pos hs_le_sqrt)
    calc ((sMulNat cert.cBesselTwo 2).mag : ℝ) * |besselJ 2 t|
      _ ≤ ((sMulNat cert.cBesselTwo 2).mag : ℝ) * (1 / (cert.sTail : ℝ)) :=
          mul_le_mul_of_nonneg_left hj2 (Nat.cast_nonneg _)
      _ = ((sMulNat cert.cBesselTwo 2).mag : ℝ) / (cert.sTail : ℝ) := by ring
      _ ≤ _ := div_le_cdivNat _ _ hs_nat
  have hb4 : |(2 * cert.cFour.toReal) * omega4 t| ≤
      (cdivNat (2 * (sMulNat cert.cFour 2).mag) (tT * cert.sTail) : ℝ) := by
    rw [abs_mul, hc4_mag]
    have hom4 : |omega4 t| ≤ 2 / (cert.sTail : ℝ) ^ 3 :=
      (abs_omega4_le_two_div_x_sqrt ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 3) hs3_le)
    calc ((sMulNat cert.cFour 2).mag : ℝ) * |omega4 t|
      _ ≤ ((sMulNat cert.cFour 2).mag : ℝ) * (2 / (cert.sTail : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hom4 (Nat.cast_nonneg _)
      _ = ((2 * (sMulNat cert.cFour 2).mag : Nat) : ℝ) /
            ((tT * cert.sTail : Nat) : ℝ) := by dsimp only [tT]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hs3_nat
  have hb6 : |(2 * cert.cSix.toReal) * omega6 t| ≤
      (cdivNat (8 * (sMulNat cert.cSix 2).mag) ((tT * tT) * cert.sTail) : ℝ) := by
    rw [abs_mul, hc6_mag]
    have hom6 : |omega6 t| ≤ 8 / (cert.sTail : ℝ) ^ 5 :=
      (abs_omega6_le_8_div_sq_sqrt ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 5) hs5_le)
    calc ((sMulNat cert.cSix 2).mag : ℝ) * |omega6 t|
      _ ≤ ((sMulNat cert.cSix 2).mag : ℝ) * (8 / (cert.sTail : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left hom6 (Nat.cast_nonneg _)
      _ = ((8 * (sMulNat cert.cSix 2).mag : Nat) : ℝ) /
            (((tT * tT) * cert.sTail : Nat) : ℝ) := by dsimp only [tT]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hs5_nat
  have hb8 : |(2 * cert.cEight.toReal) * omega8 t| ≤
      (cdivNat (24 * (sMulNat cert.cEight 2).mag) ((tT * tT) * tT) : ℝ) := by
    rw [abs_mul, hc8_mag]
    have hom8 : |omega8 t| ≤ 24 / (cert.sTail : ℝ) ^ 6 :=
      (abs_omega8_le_24_div_cube ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 6) hs6_le)
    calc ((sMulNat cert.cEight 2).mag : ℝ) * |omega8 t|
      _ ≤ ((sMulNat cert.cEight 2).mag : ℝ) * (24 / (cert.sTail : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left hom8 (Nat.cast_nonneg _)
      _ = ((24 * (sMulNat cert.cEight 2).mag : Nat) : ℝ) /
            (((tT * tT) * tT : Nat) : ℝ) := by dsimp only [tT]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ ht3_nat
  have hb10 : |(2 * cert.cTen.toReal) * omega10 t| ≤
      (cdivNat (384 * (sMulNat cert.cTen 2).mag) (((tT * tT) * tT) * tT) : ℝ) := by
    rw [abs_mul, hc10_mag]
    have hom10 : |omega10 t| ≤ 384 / (cert.sTail : ℝ) ^ 8 :=
      (abs_omega10_le_div_pow_4 ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 8) hs8_le)
    calc ((sMulNat cert.cTen 2).mag : ℝ) * |omega10 t|
      _ ≤ ((sMulNat cert.cTen 2).mag : ℝ) * (384 / (cert.sTail : ℝ) ^ 8) :=
          mul_le_mul_of_nonneg_left hom10 (Nat.cast_nonneg _)
      _ = ((384 * (sMulNat cert.cTen 2).mag : Nat) : ℝ) /
            ((((tT * tT) * tT) * tT : Nat) : ℝ) := by dsimp only [tT]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ ht4_nat
  have hb12 : |(2 * cert.cTwelve.toReal) * omega12 t| ≤
      (cdivNat (3840 * (sMulNat cert.cTwelve 2).mag) ((((tT * tT) * tT) * tT) * tT) : ℝ) := by
    rw [abs_mul, hc12_mag]
    have hom12 : |omega12 t| ≤ 3840 / (cert.sTail : ℝ) ^ 10 :=
      (abs_omega12_le_div_pow_five ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 10) hs10_le)
    calc ((sMulNat cert.cTwelve 2).mag : ℝ) * |omega12 t|
      _ ≤ ((sMulNat cert.cTwelve 2).mag : ℝ) * (3840 / (cert.sTail : ℝ) ^ 10) :=
          mul_le_mul_of_nonneg_left hom12 (Nat.cast_nonneg _)
      _ = ((3840 * (sMulNat cert.cTwelve 2).mag : Nat) : ℝ) /
            (((((tT * tT) * tT) * tT) * tT : Nat) : ℝ) := by dsimp only [tT]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ ht5_nat
  have hb14 : |(2 * cert.cFourteen.toReal) * omega14 t| ≤
      (cdivNat (46080 * (sMulNat cert.cFourteen 2).mag) (((((tT * tT) * tT) * tT) * tT) * tT) : ℝ) := by
    rw [abs_mul, hc14_mag]
    have hom14 : |omega14 t| ≤ 46080 / (cert.sTail : ℝ) ^ 12 :=
      (abs_omega14_le_div_pow_6 ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 12) hs12_le)
    calc ((sMulNat cert.cFourteen 2).mag : ℝ) * |omega14 t|
      _ ≤ ((sMulNat cert.cFourteen 2).mag : ℝ) * (46080 / (cert.sTail : ℝ) ^ 12) :=
          mul_le_mul_of_nonneg_left hom14 (Nat.cast_nonneg _)
      _ = ((46080 * (sMulNat cert.cFourteen 2).mag : Nat) : ℝ) /
            ((((((tT * tT) * tT) * tT) * tT) * tT : Nat) : ℝ) := by dsimp only [tT]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ ht6_nat
  have hb16 : |(2 * cert.cSixteen.toReal) * omega16 t| ≤
      (cdivNat (645120 * (sMulNat cert.cSixteen 2).mag) ((((((tT * tT) * tT) * tT) * tT) * tT) * tT) : ℝ) := by
    rw [abs_mul, hc16_mag]
    have hom16 : |omega16 t| ≤ 645120 / (cert.sTail : ℝ) ^ 14 :=
      (abs_omega16_le_div_pow_seven ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 14) hs14_le)
    calc ((sMulNat cert.cSixteen 2).mag : ℝ) * |omega16 t|
      _ ≤ ((sMulNat cert.cSixteen 2).mag : ℝ) * (645120 / (cert.sTail : ℝ) ^ 14) :=
          mul_le_mul_of_nonneg_left hom16 (Nat.cast_nonneg _)
      _ = ((645120 * (sMulNat cert.cSixteen 2).mag : Nat) : ℝ) /
            (((((((tT * tT) * tT) * tT) * tT) * tT) * tT : Nat) : ℝ) := by dsimp only [tT]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ ht7_nat
  have hb18 : |(2 * cert.cEighteen.toReal) * omega18 t| ≤
      (cdivNat (10321920 * (sMulNat cert.cEighteen 2).mag) (((((((tT * tT) * tT) * tT) * tT) * tT) * tT) * tT) : ℝ) := by
    rw [abs_mul, hc18_mag]
    have hom18 : |omega18 t| ≤ 10321920 / (cert.sTail : ℝ) ^ 16 :=
      (abs_omega18_le_div_pow_8 ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 16) hs16_le)
    calc ((sMulNat cert.cEighteen 2).mag : ℝ) * |omega18 t|
      _ ≤ ((sMulNat cert.cEighteen 2).mag : ℝ) * (10321920 / (cert.sTail : ℝ) ^ 16) :=
          mul_le_mul_of_nonneg_left hom18 (Nat.cast_nonneg _)
      _ = ((10321920 * (sMulNat cert.cEighteen 2).mag : Nat) : ℝ) /
            ((((((((tT * tT) * tT) * tT) * tT) * tT) * tT) * tT : Nat) : ℝ) := by dsimp only [tT]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ ht8_nat
  have hb20 : |(2 * cert.cTwenty.toReal) * omega20 t| ≤
      (cdivNat (185794560 * (sMulNat cert.cTwenty 2).mag) ((((((((tT * tT) * tT) * tT) * tT) * tT) * tT) * tT) * tT) : ℝ) := by
    rw [abs_mul, hc20_mag]
    have hom20 : |omega20 t| ≤ 185794560 / (cert.sTail : ℝ) ^ 18 :=
      (abs_omega20_le_div_pow_nine ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 18) hs18_le)
    calc ((sMulNat cert.cTwenty 2).mag : ℝ) * |omega20 t|
      _ ≤ ((sMulNat cert.cTwenty 2).mag : ℝ) * (185794560 / (cert.sTail : ℝ) ^ 18) :=
          mul_le_mul_of_nonneg_left hom20 (Nat.cast_nonneg _)
      _ = ((185794560 * (sMulNat cert.cTwenty 2).mag : Nat) : ℝ) /
            (((((((((tT * tT) * tT) * tT) * tT) * tT) * tT) * tT) * tT : Nat) : ℝ) := by dsimp only [tT]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ ht9_nat
  have hb22 : |(2 * cert.cTwentyTwo.toReal) * omega22 t| ≤
      (cdivNat (3715891200 * (sMulNat cert.cTwentyTwo 2).mag) (((((((((tT * tT) * tT) * tT) * tT) * tT) * tT) * tT) * tT) * tT) : ℝ) := by
    rw [abs_mul, hc22_mag]
    have hom22 : |omega22 t| ≤ 3715891200 / (cert.sTail : ℝ) ^ 20 :=
      (abs_omega22_le_div_pow_10 ht4).trans
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos hs_pos 20) hs20_le)
    calc ((sMulNat cert.cTwentyTwo 2).mag : ℝ) * |omega22 t|
      _ ≤ ((sMulNat cert.cTwentyTwo 2).mag : ℝ) * (3715891200 / (cert.sTail : ℝ) ^ 20) :=
          mul_le_mul_of_nonneg_left hom22 (Nat.cast_nonneg _)
      _ = ((3715891200 * (sMulNat cert.cTwentyTwo 2).mag : Nat) : ℝ) /
            ((((((((((tT * tT) * tT) * tT) * tT) * tT) * tT) * tT) * tT) * tT : Nat) : ℝ) := by dsimp only [tT]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ ht10_nat
  have hb24 := sumRadiiTailUb24D_bound ht2_nat ht cert.rads hrads
  have hrem_le :
      |(2 * cert.cBesselTwo.toReal) * besselJ 2 t +
        ((2 * cert.cFour.toReal) * omega4 t +
          ((2 * cert.cSix.toReal) * omega6 t +
            ((2 * cert.cEight.toReal) * omega8 t +
              ((2 * cert.cTen.toReal) * omega10 t +
                ((2 * cert.cTwelve.toReal) * omega12 t +
                  ((2 * cert.cFourteen.toReal) * omega14 t +
                    ((2 * cert.cSixteen.toReal) * omega16 t +
                      ((2 * cert.cEighteen.toReal) * omega18 t +
                        ((2 * cert.cTwenty.toReal) * omega20 t +
                          ((2 * cert.cTwentyTwo.toReal) * omega22 t +
                            (cert.rads.map fun r => r.alpha.toReal * omega24 (radToReal r * t)).sum))))))))))| ≤
      (cert.zZeroScaled : ℝ) := by
    have h20_24 := (abs_add_le ((2 * cert.cTwenty.toReal) * omega20 t)
      ((2 * cert.cTwentyTwo.toReal) * omega22 t +
        (cert.rads.map fun r => r.alpha.toReal * omega24 (radToReal r * t)).sum)).trans
      (add_le_add hb20 ((abs_add_le _ _).trans (add_le_add hb22 hb24)))
    have h18_24 := (abs_add_le ((2 * cert.cEighteen.toReal) * omega18 t) _).trans
      (add_le_add hb18 h20_24)
    have h16_24 := (abs_add_le ((2 * cert.cSixteen.toReal) * omega16 t) _).trans
      (add_le_add hb16 h18_24)
    have h14_24 := (abs_add_le ((2 * cert.cFourteen.toReal) * omega14 t) _).trans
      (add_le_add hb14 h16_24)
    have h12_24 := (abs_add_le ((2 * cert.cTwelve.toReal) * omega12 t) _).trans
      (add_le_add hb12 h14_24)
    have h10_24 := (abs_add_le ((2 * cert.cTen.toReal) * omega10 t) _).trans
      (add_le_add hb10 h12_24)
    have h8_24 := (abs_add_le ((2 * cert.cEight.toReal) * omega8 t) _).trans
      (add_le_add hb8 h10_24)
    have h6_24 := (abs_add_le ((2 * cert.cSix.toReal) * omega6 t) _).trans
      (add_le_add hb6 h8_24)
    have h4_24 := (abs_add_le ((2 * cert.cFour.toReal) * omega4 t) _).trans
      (add_le_add hb4 h6_24)
    have htri := (abs_add_le ((2 * cert.cBesselTwo.toReal) * besselJ 2 t) _).trans
      (add_le_add hbJ2 h4_24)
    have htailR :
        (calcTailUb24D (sMulNat cert.cBesselTwo 2).mag (sMulNat cert.cFour 2).mag
          (sMulNat cert.cSix 2).mag (sMulNat cert.cEight 2).mag (sMulNat cert.cTen 2).mag
          (sMulNat cert.cTwelve 2).mag (sMulNat cert.cFourteen 2).mag (sMulNat cert.cSixteen 2).mag
          (sMulNat cert.cEighteen 2).mag (sMulNat cert.cTwenty 2).mag (sMulNat cert.cTwentyTwo 2).mag
          cert.sTail cert.rads : ℝ) ≤
          (cert.zZeroScaled : ℝ) := by
      exact_mod_cast htail
    unfold calcTailUb24D at htailR
    simp only [nat_add_def, nat_mul_def, Nat.cast_add] at htailR
    dsimp only [tT] at htri
    linarith
  have hsc_nn : 0 ≤ cert.scaledRadial t := by
    unfold GlobalCert24D.scaledRadial
    have hlo := (abs_le.mp hrem_le).1
    linarith
  rw [scaledRadial_eq_mul_toDualProfile h t] at hsc_nn
  exact nonneg_of_mul_nonneg_right hsc_nn (by unfold W2_DEN; positivity)
/-! ### Midpoint Second-Order Taylor Interval Soundness (`checkMidpointAt24D_sound`) -/

private theorem accumRadiiMidpoint24D_induct {t0Num tLoNum : Nat}
    (ht0 : t0Num ≤ T_TAIL_MAX_NUM) (htLoHalf : 32768 ≤ tLoNum)
    {t : ℝ} (ht_lo : (tLoNum : ℝ) / 65536 ≤ t)
    (ht0_lo : (tLoNum : ℝ) / 65536 ≤ (t0Num : ℝ) / 65536) :
    let t₀ : ℝ := (t0Num : ℝ) / 65536
    let t_lo : ℝ := (tLoNum : ℝ) / 65536
    ∀ (rs : List RationalRadius) (gAcc lAcc : SInt) (constAcc decayAcc : Nat)
      (gBase lBase errGBase errLBase remBase : ℝ),
      checkAllRadii rs = true →
      |gAcc.toReal - (B_EVAL : ℝ) * gBase| ≤ errGBase →
      |lAcc.toReal - (B_EVAL : ℝ) * lBase| ≤ errLBase →
      |remBase| ≤ ((constAcc : ℝ) + (decayAcc : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 →
      let (ok, gOut, lOut, constOut, decayOut) :=
        accumRadiiMidpoint24D t0Num tLoNum rs gAcc lAcc constAcc decayAcc
      ok = true →
        |gOut.toReal - (B_EVAL : ℝ) *
            (gBase + (rs.map fun r => r.alpha.toReal * omega24 (radToReal r * t₀)).sum)| ≤
          errGBase + 8 * (sumAlphaMag rs : ℝ) ∧
        |lOut.toReal - (B_EVAL : ℝ) *
            (lBase + (rs.map fun r =>
              22 * r.alpha.toReal * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀))).sum)| ≤
          errLBase + 352 * (sumAlphaMag rs : ℝ) ∧
        |remBase + (rs.map fun r =>
            r.alpha.toReal *
              (omega24 (radToReal r * t) -
                (omega24 (radToReal r * t₀) +
                  (22 * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)) / t₀) *
                    (t - t₀)))).sum| ≤
          ((constOut : ℝ) + (decayOut : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
  dsimp only
  set t₀ : ℝ := (t0Num : ℝ) / 65536
  set t_lo : ℝ := (tLoNum : ℝ) / 65536
  have ht_lo_pos : 0 < t_lo := by
    dsimp only [t_lo]
    have : (32768 : ℝ) ≤ (tLoNum : ℝ) := by exact_mod_cast htLoHalf
    linarith
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ht_lo_pos ht0_lo
  intro rs
  induction rs with
  | nil =>
    intro gAcc lAcc constAcc decayAcc gBase lBase errGBase errLBase remBase _ hg hl hrem hok
    simp only [accumRadiiMidpoint24D, List.map_nil, List.sum_nil, add_zero, sumAlphaMag,
      Nat.cast_zero, mul_zero] at hok ⊢
    exact ⟨hg, hl, hrem⟩
  | cons r rest ih =>
    intro gAcc lAcc constAcc decayAcc gBase lBase errGBase errLBase remBase hrs hg hl hrem
    unfold checkAllRadii at hrs; rw [Bool.and_eq_true] at hrs
    rcases checkRationalRadius_bounds hrs.1 with ⟨hrDen, hr_pos, hr_lo, hr_hi⟩
    unfold accumRadiiMidpoint24D
    dsimp only
    have heval : ∀ {ok_o : Bool} {om22_o om24_o : SInt},
        evalOm22Om24Nat r.rNum r.rDen r.rHi t0Num = (ok_o, om22_o, om24_o) →
        ok_o = true →
        |om22_o.toReal - (B_EVAL : ℝ) * omega22 (((r.rNum : ℝ) / (r.rDen : ℝ)) * ((t0Num : ℝ) / 65536))| ≤ 8 ∧
        |om24_o.toReal - (B_EVAL : ℝ) * omega24 (((r.rNum : ℝ) / (r.rDen : ℝ)) * ((t0Num : ℝ) / 65536))| ≤ 8 :=
      fun h hok => evalOm22Om24Nat_sound hrDen hr_lo hr_hi ht0 h hok
    generalize evalOm22Om24Nat r.rNum r.rDen r.rHi t0Num = ev at heval ⊢
    rcases ev with ⟨okRad, om22_v, om24_v⟩
    by_cases hokRad : okRad = true
    · simp only [hokRad, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases heval rfl hokRad with ⟨hom22_err, hom24_err⟩
      change |om22_v.toReal - (B_EVAL : ℝ) * omega22 (radToReal r * t₀)| ≤ 8 at hom22_err
      change |om24_v.toReal - (B_EVAL : ℝ) * omega24 (radToReal r * t₀)| ≤ 8 at hom24_err
      set gNext := sAdd gAcc (sMul r.alpha om24_v)
      set lNext := sAdd lAcc (sMul (sMulNat r.alpha 22) (sAdd om22_v (sNeg om24_v)))
      have hgNext :
          |gNext.toReal - (B_EVAL : ℝ) * (gBase + r.alpha.toReal * omega24 (radToReal r * t₀))| ≤
            errGBase + 8 * (r.alpha.mag : ℝ) := by
        dsimp only [gNext]
        rw [sAdd_toReal, sMul_toReal]
        have hrew :
            (gAcc.toReal + r.alpha.toReal * om24_v.toReal) -
              (B_EVAL : ℝ) * (gBase + r.alpha.toReal * omega24 (radToReal r * t₀)) =
            (gAcc.toReal - (B_EVAL : ℝ) * gBase) +
              r.alpha.toReal * (om24_v.toReal - (B_EVAL : ℝ) * omega24 (radToReal r * t₀)) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans (add_le_add hg ?_)
        rw [abs_mul, abs_sInt_toReal, mul_comm 8]
        exact mul_le_mul_of_nonneg_left hom24_err (Nat.cast_nonneg _)
      have hlNext :
          |lNext.toReal - (B_EVAL : ℝ) *
              (lBase + 22 * r.alpha.toReal *
                (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)))| ≤
            errLBase + 352 * (r.alpha.mag : ℝ) := by
        dsimp only [lNext]
        rw [sAdd_toReal, sMul_toReal, sMulNat_toReal, sAdd_toReal, sNeg_toReal]
        simp only [Nat.cast_ofNat]
        have hrew :
            (lAcc.toReal + (r.alpha.toReal * 22) * (om22_v.toReal + -om24_v.toReal)) -
              (B_EVAL : ℝ) *
                (lBase + 22 * r.alpha.toReal *
                  (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀))) =
            (lAcc.toReal - (B_EVAL : ℝ) * lBase) +
              (22 * r.alpha.toReal) *
                ((om22_v.toReal - (B_EVAL : ℝ) * omega22 (radToReal r * t₀)) -
                 (om24_v.toReal - (B_EVAL : ℝ) * omega24 (radToReal r * t₀))) := by ring
        rw [hrew]
        refine (abs_add_le _ _).trans (add_le_add hl ?_)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 22), abs_sInt_toReal]
        have hsub16 :
            |(om22_v.toReal - (B_EVAL : ℝ) * omega22 (radToReal r * t₀)) -
             (om24_v.toReal - (B_EVAL : ℝ) * omega24 (radToReal r * t₀))| ≤ 16 := by
          linarith [abs_sub (om22_v.toReal - (B_EVAL : ℝ) * omega22 (radToReal r * t₀))
                            (om24_v.toReal - (B_EVAL : ℝ) * omega24 (radToReal r * t₀))]
        nlinarith [Nat.cast_nonneg (α := ℝ) r.alpha.mag]
      have hslope_r :
          omega24Deriv (radToReal r * t₀) * (radToReal r * (t - t₀)) =
            (22 * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)) / t₀) * (t - t₀) := by
        have hrt0_ne : radToReal r * t₀ ≠ 0 := mul_ne_zero hr_pos.ne' ht₀_pos.ne'
        have hd24 := mul_omega24Deriv_eq (radToReal r * t₀)
        have hd24' : omega24Deriv (radToReal r * t₀) =
            22 * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)) / (radToReal r * t₀) := by
          rw [eq_div_iff hrt0_ne, mul_comm]; exact hd24
        rw [hd24']
        field_simp [hr_pos.ne', ht₀_pos.ne']
      set remTerm : ℝ :=
        r.alpha.toReal *
          (omega24 (radToReal r * t) -
            (omega24 (radToReal r * t₀) +
              (22 * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)) / t₀) * (t - t₀)))
      have hremTerm_eq :
          remTerm =
            r.alpha.toReal *
              (omega24 (radToReal r * t) -
                (omega24 (radToReal r * t₀) +
                  omega24Deriv (radToReal r * t₀) * (radToReal r * t - radToReal r * t₀))) := by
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
          have hcast : (16 : ℝ) * 65536 * (r.rDen : ℝ) ≤ (r.rNum : ℝ) * (tLoNum : ℝ) := by
            unfold T_GRID at hdec16; simp only [nat_mul_def] at hdec16; exact_mod_cast hdec16
          rw [div_mul_div_comm, le_div_iff₀ (mul_pos hrDen_pos (by norm_num))]
          linarith
        have hrem_r : |remTerm| ≤ ((4 * (r.alpha.mag : ℝ)) / t_lo ^ 2) * (t - t₀) ^ 2 := by
          rw [hremTerm_eq, abs_mul, abs_sInt_toReal]
          have htay := abs_omega24_taylor_first_sub_le_decay_large hy_lo16
            (mul_le_mul_of_nonneg_left ht0_lo hr_pos.le)
            (mul_le_mul_of_nonneg_left ht_lo hr_pos.le)
          calc (r.alpha.mag : ℝ) *
                |omega24 (radToReal r * t) -
                  (omega24 (radToReal r * t₀) +
                    omega24Deriv (radToReal r * t₀) * (radToReal r * t - radToReal r * t₀))|
            _ ≤ (r.alpha.mag : ℝ) *
                  ((4 / (radToReal r * t_lo) ^ 2) * (radToReal r * t - radToReal r * t₀) ^ 2) :=
                mul_le_mul_of_nonneg_left htay (Nat.cast_nonneg _)
            _ = ((4 * (r.alpha.mag : ℝ)) / t_lo ^ 2) * (t - t₀) ^ 2 := by
                field_simp [hr_pos.ne', ht_lo_pos.ne']
        have hremNext :
            |remBase + remTerm| ≤
              ((constAcc : ℝ) + (Nat.add decayAcc (Nat.mul 4 r.alpha.mag) : ℝ) / t_lo ^ 2) *
                (t - t₀) ^ 2 := by
          simp only [nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          calc |remBase + remTerm|
            _ ≤ |remBase| + |remTerm| := abs_add_le _ _
            _ ≤ ((constAcc : ℝ) + (decayAcc : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 +
                  ((4 * (r.alpha.mag : ℝ)) / t_lo ^ 2) * (t - t₀) ^ 2 := add_le_add hrem hrem_r
            _ = ((constAcc : ℝ) + ((decayAcc : ℝ) + 4 * (r.alpha.mag : ℝ)) / t_lo ^ 2) * (t - t₀) ^ 2 := by
                field_simp [ht_lo_pos.ne']; ring
        have hstep := ih gNext lNext constAcc (Nat.add decayAcc (Nat.mul 4 r.alpha.mag))
          (gBase + r.alpha.toReal * omega24 (radToReal r * t₀))
          (lBase + 22 * r.alpha.toReal * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)))
          (errGBase + 8 * (r.alpha.mag : ℝ))
          (errLBase + 352 * (r.alpha.mag : ℝ))
          (remBase + remTerm)
          hrs.2 hgNext hlNext hremNext
        generalize accumRadiiMidpoint24D t0Num tLoNum rest gNext lNext constAcc
          (Nat.add decayAcc (Nat.mul 4 r.alpha.mag)) = resOut at hstep ⊢
        rcases resOut with ⟨okOut, gOut, lOut, constOut, decayOut⟩
        intro hokOut
        rcases hstep hokOut with ⟨hG, hL, hR⟩
        simp only [List.map_cons, List.sum_cons, sumAlphaMag, nat_add_def, Nat.cast_add]
        refine ⟨?_, ?_, ?_⟩
        · rw [← add_assoc gBase]; linarith
        · rw [← add_assoc lBase]; linarith
        · rw [← add_assoc remBase]; exact hR
      · have hble : Nat.ble (Nat.mul (Nat.mul 16 T_GRID) r.rDen) (Nat.mul r.rNum tLoNum) = false :=
          Bool.eq_false_iff.mpr fun h => hdec16 (Nat.ble_eq.mp h)
        rw [hble]
        simp only [Bool.false_eq_true, ↓reduceIte]
        set rCurv : Nat := cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                                   (Nat.mul 4 (Nat.mul r.rDen r.rDen))
        have hrem_r : |remTerm| ≤ (rCurv : ℝ) * (t - t₀) ^ 2 := by
          rw [hremTerm_eq, abs_mul, abs_sInt_toReal]
          have htay := abs_omega24_taylor_first_sub_le (radToReal r * t₀) (radToReal r * t)
          have hrDen_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hrDen)
          calc (r.alpha.mag : ℝ) *
                |omega24 (radToReal r * t) -
                  (omega24 (radToReal r * t₀) +
                    omega24Deriv (radToReal r * t₀) * (radToReal r * t - radToReal r * t₀))|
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
          (gBase + r.alpha.toReal * omega24 (radToReal r * t₀))
          (lBase + 22 * r.alpha.toReal * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)))
          (errGBase + 8 * (r.alpha.mag : ℝ))
          (errLBase + 352 * (r.alpha.mag : ℝ))
          (remBase + remTerm)
          hrs.2 hgNext hlNext hremNext
        generalize accumRadiiMidpoint24D t0Num tLoNum rest gNext lNext (Nat.add constAcc rCurv)
          decayAcc = resOut at hstep ⊢
        rcases resOut with ⟨okOut, gOut, lOut, constOut, decayOut⟩
        intro hokOut
        rcases hstep hokOut with ⟨hG, hL, hR⟩
        simp only [List.map_cons, List.sum_cons, sumAlphaMag, nat_add_def, Nat.cast_add]
        refine ⟨?_, ?_, ?_⟩
        · rw [← add_assoc gBase]; linarith
        · rw [← add_assoc lBase]; linarith
        · rw [← add_assoc remBase]; exact hR
    · have hfalse : okRad = false := Bool.eq_false_iff.mpr hokRad
      simp [hfalse]

set_option maxHeartbeats 600000 in
private theorem unitInit_err24D (cert : GlobalCert24D) (t0Num : Nat)
    (j1Val j2Val om4Val om6Val om8Val om10Val om12Val om14Val om16Val om18Val om20Val om22Val : SInt)
    (ht₀_pos : 0 < (t0Num : ℝ) / 65536)
    (ht₀_le_max : (t0Num : ℝ) / 65536 ≤ 4096)
    (hj1_err : |j1Val.toReal - (B_EVAL : ℝ) * besselJ 1 ((t0Num : ℝ) / 65536)| ≤ 84000)
    (hj2_err : |j2Val.toReal - (B_EVAL : ℝ) * besselJ 2 ((t0Num : ℝ) / 65536)| ≤ 448000)
    (hom4_err : |om4Val.toReal - (B_EVAL : ℝ) * omega4 ((t0Num : ℝ) / 65536)| ≤ 5440)
    (hom6_err : |om6Val.toReal - (B_EVAL : ℝ) * omega6 ((t0Num : ℝ) / 65536)| ≤ 2000)
    (hom8_err : |om8Val.toReal - (B_EVAL : ℝ) * omega8 ((t0Num : ℝ) / 65536)| ≤ 120)
    (hom10_err : |om10Val.toReal - (B_EVAL : ℝ) * omega10 ((t0Num : ℝ) / 65536)| ≤ 70)
    (hom12_err : |om12Val.toReal - (B_EVAL : ℝ) * omega12 ((t0Num : ℝ) / 65536)| ≤ 16)
    (hom14_err : |om14Val.toReal - (B_EVAL : ℝ) * omega14 ((t0Num : ℝ) / 65536)| ≤ 12)
    (hom16_err : |om16Val.toReal - (B_EVAL : ℝ) * omega16 ((t0Num : ℝ) / 65536)| ≤ 8)
    (hom18_err : |om18Val.toReal - (B_EVAL : ℝ) * omega18 ((t0Num : ℝ) / 65536)| ≤ 8)
    (hom20_err : |om20Val.toReal - (B_EVAL : ℝ) * omega20 ((t0Num : ℝ) / 65536)| ≤ 8)
    (hom22_err : |om22Val.toReal - (B_EVAL : ℝ) * omega22 ((t0Num : ℝ) / 65536)| ≤ 8) :
    let t₀ : ℝ := (t0Num : ℝ) / 65536
    let cJ2Scaled : SInt := sMulNat cert.cBesselTwo 2
    let cFourScaled : SInt := sMulNat cert.cFour 2
    let cSixScaled : SInt := sMulNat cert.cSix 2
    let cEightScaled : SInt := sMulNat cert.cEight 2
    let cTenScaled : SInt := sMulNat cert.cTen 2
    let cTwelveScaled : SInt := sMulNat cert.cTwelve 2
    let cFourteenScaled : SInt := sMulNat cert.cFourteen 2
    let cSixteenScaled : SInt := sMulNat cert.cSixteen 2
    let cEighteenScaled : SInt := sMulNat cert.cEighteen 2
    let cTwentyScaled : SInt := sMulNat cert.cTwenty 2
    let cTwentyTwoScaled : SInt := sMulNat cert.cTwentyTwo 2
    let gInit : SInt :=
      sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
        (sAdd (sMul cJ2Scaled j2Val)
          (sAdd (sMul cFourScaled om4Val)
            (sAdd (sMul cSixScaled om6Val)
              (sAdd (sMul cEightScaled om8Val)
                (sAdd (sMul cTenScaled om10Val)
                  (sAdd (sMul cTwelveScaled om12Val)
                    (sAdd (sMul cFourteenScaled om14Val)
                      (sAdd (sMul cSixteenScaled om16Val)
                        (sAdd (sMul cEighteenScaled om18Val)
                          (sAdd (sMul cTwentyScaled om20Val)
                                (sMul cTwentyTwoScaled om22Val)))))))))))
    let tj1 : SInt := sTdivNat (sMulNat j1Val t0Num) T_GRID
    let lJ2 : SInt := sAdd tj1 (sNeg (sMulNat j2Val 2))
    let lInit : SInt :=
      sAdd (sMul cJ2Scaled lJ2)
        (sAdd (sMul (sNeg (sMulNat cFourScaled 2)) j2Val)
          (sAdd (sMul (sMulNat cSixScaled 4) (sAdd om4Val (sNeg om6Val)))
            (sAdd (sMul (sMulNat cEightScaled 6) (sAdd om6Val (sNeg om8Val)))
              (sAdd (sMul (sMulNat cTenScaled 8) (sAdd om8Val (sNeg om10Val)))
                (sAdd (sMul (sMulNat cTwelveScaled 10) (sAdd om10Val (sNeg om12Val)))
                  (sAdd (sMul (sMulNat cFourteenScaled 12) (sAdd om12Val (sNeg om14Val)))
                    (sAdd (sMul (sMulNat cSixteenScaled 14) (sAdd om14Val (sNeg om16Val)))
                      (sAdd (sMul (sMulNat cEighteenScaled 16) (sAdd om16Val (sNeg om18Val)))
                        (sAdd (sMul (sMulNat cTwentyScaled 18) (sAdd om18Val (sNeg om20Val)))
                              (sMul (sMulNat cTwentyTwoScaled 20) (sAdd om20Val (sNeg om22Val))))))))))))
    let gBase0 : ℝ :=
      (cert.zZeroScaled : ℝ) +
      (2 * cert.cBesselTwo.toReal) * besselJ 2 t₀ +
      (2 * cert.cFour.toReal) * omega4 t₀ +
      (2 * cert.cSix.toReal) * omega6 t₀ +
      (2 * cert.cEight.toReal) * omega8 t₀ +
      (2 * cert.cTen.toReal) * omega10 t₀ +
      (2 * cert.cTwelve.toReal) * omega12 t₀ +
      (2 * cert.cFourteen.toReal) * omega14 t₀ +
      (2 * cert.cSixteen.toReal) * omega16 t₀ +
      (2 * cert.cEighteen.toReal) * omega18 t₀ +
      (2 * cert.cTwenty.toReal) * omega20 t₀ +
      (2 * cert.cTwentyTwo.toReal) * omega22 t₀
    let lBase0 : ℝ :=
      (2 * cert.cBesselTwo.toReal) * (t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) -
      2 * (2 * cert.cFour.toReal) * besselJ 2 t₀ +
      4 * (2 * cert.cSix.toReal) * (omega4 t₀ - omega6 t₀) +
      6 * (2 * cert.cEight.toReal) * (omega6 t₀ - omega8 t₀) +
      8 * (2 * cert.cTen.toReal) * (omega8 t₀ - omega10 t₀) +
      10 * (2 * cert.cTwelve.toReal) * (omega10 t₀ - omega12 t₀) +
      12 * (2 * cert.cFourteen.toReal) * (omega12 t₀ - omega14 t₀) +
      14 * (2 * cert.cSixteen.toReal) * (omega14 t₀ - omega16 t₀) +
      16 * (2 * cert.cEighteen.toReal) * (omega16 t₀ - omega18 t₀) +
      18 * (2 * cert.cTwenty.toReal) * (omega18 t₀ - omega20 t₀) +
      20 * (2 * cert.cTwentyTwo.toReal) * (omega20 t₀ - omega22 t₀)
    |gInit.toReal - (B_EVAL : ℝ) * gBase0| ≤
      448000 * (cJ2Scaled.mag : ℝ) + 5440 * (cFourScaled.mag : ℝ) +
        2000 * (cSixScaled.mag : ℝ) + 120 * (cEightScaled.mag : ℝ) +
        70 * (cTenScaled.mag : ℝ) + 16 * (cTwelveScaled.mag : ℝ) +
        12 * (cFourteenScaled.mag : ℝ) + 8 * (cSixteenScaled.mag : ℝ) +
        8 * (cEighteenScaled.mag : ℝ) + 8 * (cTwentyScaled.mag : ℝ) +
        8 * (cTwentyTwoScaled.mag : ℝ) ∧
    |lInit.toReal - (B_EVAL : ℝ) * lBase0| ≤
      345600000 * (cJ2Scaled.mag : ℝ) + 896000 * (cFourScaled.mag : ℝ) +
        29760 * (cSixScaled.mag : ℝ) + 12720 * (cEightScaled.mag : ℝ) +
        1520 * (cTenScaled.mag : ℝ) + 860 * (cTwelveScaled.mag : ℝ) +
        336 * (cFourteenScaled.mag : ℝ) + 280 * (cSixteenScaled.mag : ℝ) +
        256 * (cEighteenScaled.mag : ℝ) + 288 * (cTwentyScaled.mag : ℝ) +
        320 * (cTwentyTwoScaled.mag : ℝ) := by
  dsimp only
  set t₀ : ℝ := (t0Num : ℝ) / 65536
  set cJ2Scaled : SInt := sMulNat cert.cBesselTwo 2
  set cFourScaled : SInt := sMulNat cert.cFour 2
  set cSixScaled : SInt := sMulNat cert.cSix 2
  set cEightScaled : SInt := sMulNat cert.cEight 2
  set cTenScaled : SInt := sMulNat cert.cTen 2
  set cTwelveScaled : SInt := sMulNat cert.cTwelve 2
  set cFourteenScaled : SInt := sMulNat cert.cFourteen 2
  set cSixteenScaled : SInt := sMulNat cert.cSixteen 2
  set cEighteenScaled : SInt := sMulNat cert.cEighteen 2
  set cTwentyScaled : SInt := sMulNat cert.cTwenty 2
  set cTwentyTwoScaled : SInt := sMulNat cert.cTwentyTwo 2
  set gInit : SInt :=
    sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
      (sAdd (sMul cJ2Scaled j2Val)
        (sAdd (sMul cFourScaled om4Val)
          (sAdd (sMul cSixScaled om6Val)
            (sAdd (sMul cEightScaled om8Val)
              (sAdd (sMul cTenScaled om10Val)
                (sAdd (sMul cTwelveScaled om12Val)
                  (sAdd (sMul cFourteenScaled om14Val)
                    (sAdd (sMul cSixteenScaled om16Val)
                      (sAdd (sMul cEighteenScaled om18Val)
                        (sAdd (sMul cTwentyScaled om20Val)
                              (sMul cTwentyTwoScaled om22Val)))))))))))
  set tj1 : SInt := sTdivNat (sMulNat j1Val t0Num) T_GRID
  set lJ2 : SInt := sAdd tj1 (sNeg (sMulNat j2Val 2))
  set lInit : SInt :=
    sAdd (sMul cJ2Scaled lJ2)
      (sAdd (sMul (sNeg (sMulNat cFourScaled 2)) j2Val)
        (sAdd (sMul (sMulNat cSixScaled 4) (sAdd om4Val (sNeg om6Val)))
          (sAdd (sMul (sMulNat cEightScaled 6) (sAdd om6Val (sNeg om8Val)))
            (sAdd (sMul (sMulNat cTenScaled 8) (sAdd om8Val (sNeg om10Val)))
              (sAdd (sMul (sMulNat cTwelveScaled 10) (sAdd om10Val (sNeg om12Val)))
                (sAdd (sMul (sMulNat cFourteenScaled 12) (sAdd om12Val (sNeg om14Val)))
                  (sAdd (sMul (sMulNat cSixteenScaled 14) (sAdd om14Val (sNeg om16Val)))
                    (sAdd (sMul (sMulNat cEighteenScaled 16) (sAdd om16Val (sNeg om18Val)))
                      (sAdd (sMul (sMulNat cTwentyScaled 18) (sAdd om18Val (sNeg om20Val)))
                            (sMul (sMulNat cTwentyTwoScaled 20) (sAdd om20Val (sNeg om22Val))))))))))))
  set gBase0 : ℝ :=
    (cert.zZeroScaled : ℝ) +
    (2 * cert.cBesselTwo.toReal) * besselJ 2 t₀ +
    (2 * cert.cFour.toReal) * omega4 t₀ +
    (2 * cert.cSix.toReal) * omega6 t₀ +
    (2 * cert.cEight.toReal) * omega8 t₀ +
    (2 * cert.cTen.toReal) * omega10 t₀ +
    (2 * cert.cTwelve.toReal) * omega12 t₀ +
    (2 * cert.cFourteen.toReal) * omega14 t₀ +
    (2 * cert.cSixteen.toReal) * omega16 t₀ +
    (2 * cert.cEighteen.toReal) * omega18 t₀ +
    (2 * cert.cTwenty.toReal) * omega20 t₀ +
    (2 * cert.cTwentyTwo.toReal) * omega22 t₀
  set lBase0 : ℝ :=
    (2 * cert.cBesselTwo.toReal) * (t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) -
    2 * (2 * cert.cFour.toReal) * besselJ 2 t₀ +
    4 * (2 * cert.cSix.toReal) * (omega4 t₀ - omega6 t₀) +
    6 * (2 * cert.cEight.toReal) * (omega6 t₀ - omega8 t₀) +
    8 * (2 * cert.cTen.toReal) * (omega8 t₀ - omega10 t₀) +
    10 * (2 * cert.cTwelve.toReal) * (omega10 t₀ - omega12 t₀) +
    12 * (2 * cert.cFourteen.toReal) * (omega12 t₀ - omega14 t₀) +
    14 * (2 * cert.cSixteen.toReal) * (omega14 t₀ - omega16 t₀) +
    16 * (2 * cert.cEighteen.toReal) * (omega16 t₀ - omega18 t₀) +
    18 * (2 * cert.cTwenty.toReal) * (omega18 t₀ - omega20 t₀) +
    20 * (2 * cert.cTwentyTwo.toReal) * (omega20 t₀ - omega22 t₀)
  have hcJ2_toReal : cJ2Scaled.toReal = 2 * cert.cBesselTwo.toReal := by dsimp only [cJ2Scaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc4_toReal : cFourScaled.toReal = 2 * cert.cFour.toReal := by dsimp only [cFourScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc6_toReal : cSixScaled.toReal = 2 * cert.cSix.toReal := by dsimp only [cSixScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc8_toReal : cEightScaled.toReal = 2 * cert.cEight.toReal := by dsimp only [cEightScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc10_toReal : cTenScaled.toReal = 2 * cert.cTen.toReal := by dsimp only [cTenScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc12_toReal : cTwelveScaled.toReal = 2 * cert.cTwelve.toReal := by dsimp only [cTwelveScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc14_toReal : cFourteenScaled.toReal = 2 * cert.cFourteen.toReal := by dsimp only [cFourteenScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc16_toReal : cSixteenScaled.toReal = 2 * cert.cSixteen.toReal := by dsimp only [cSixteenScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc18_toReal : cEighteenScaled.toReal = 2 * cert.cEighteen.toReal := by dsimp only [cEighteenScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc20_toReal : cTwentyScaled.toReal = 2 * cert.cTwenty.toReal := by dsimp only [cTwentyScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc22_toReal : cTwentyTwoScaled.toReal = 2 * cert.cTwentyTwo.toReal := by dsimp only [cTwentyTwoScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hgInit_err :
      |gInit.toReal - (B_EVAL : ℝ) * gBase0| ≤
        448000 * (cJ2Scaled.mag : ℝ) + 5440 * (cFourScaled.mag : ℝ) +
          2000 * (cSixScaled.mag : ℝ) + 120 * (cEightScaled.mag : ℝ) +
          70 * (cTenScaled.mag : ℝ) + 16 * (cTwelveScaled.mag : ℝ) +
          12 * (cFourteenScaled.mag : ℝ) + 8 * (cSixteenScaled.mag : ℝ) +
          8 * (cEighteenScaled.mag : ℝ) + 8 * (cTwentyScaled.mag : ℝ) +
          8 * (cTwentyTwoScaled.mag : ℝ) := by
    dsimp only [gInit, gBase0]
    simp only [sAdd_toReal, sOfNat_toReal, sMul_toReal, nat_mul_def, Nat.cast_mul,
      hcJ2_toReal, hc4_toReal, hc6_toReal, hc8_toReal, hc10_toReal, hc12_toReal,
      hc14_toReal, hc16_toReal, hc18_toReal, hc20_toReal, hc22_toReal]
    have hrew :
        ((cert.zZeroScaled : ℝ) * (B_EVAL : ℝ) +
          ((2 * cert.cBesselTwo.toReal) * j2Val.toReal +
            ((2 * cert.cFour.toReal) * om4Val.toReal +
              ((2 * cert.cSix.toReal) * om6Val.toReal +
                ((2 * cert.cEight.toReal) * om8Val.toReal +
                  ((2 * cert.cTen.toReal) * om10Val.toReal +
                    ((2 * cert.cTwelve.toReal) * om12Val.toReal +
                      ((2 * cert.cFourteen.toReal) * om14Val.toReal +
                        ((2 * cert.cSixteen.toReal) * om16Val.toReal +
                          ((2 * cert.cEighteen.toReal) * om18Val.toReal +
                            ((2 * cert.cTwenty.toReal) * om20Val.toReal +
                              (2 * cert.cTwentyTwo.toReal) * om22Val.toReal))))))))))) -
          (B_EVAL : ℝ) * ((cert.zZeroScaled : ℝ) +
            (2 * cert.cBesselTwo.toReal) * besselJ 2 t₀ +
            (2 * cert.cFour.toReal) * omega4 t₀ +
            (2 * cert.cSix.toReal) * omega6 t₀ +
            (2 * cert.cEight.toReal) * omega8 t₀ +
            (2 * cert.cTen.toReal) * omega10 t₀ +
            (2 * cert.cTwelve.toReal) * omega12 t₀ +
            (2 * cert.cFourteen.toReal) * omega14 t₀ +
            (2 * cert.cSixteen.toReal) * omega16 t₀ +
            (2 * cert.cEighteen.toReal) * omega18 t₀ +
            (2 * cert.cTwenty.toReal) * omega20 t₀ +
            (2 * cert.cTwentyTwo.toReal) * omega22 t₀) =
        (2 * cert.cBesselTwo.toReal) * (j2Val.toReal - (B_EVAL : ℝ) * besselJ 2 t₀) +
          ((2 * cert.cFour.toReal) * (om4Val.toReal - (B_EVAL : ℝ) * omega4 t₀) +
            ((2 * cert.cSix.toReal) * (om6Val.toReal - (B_EVAL : ℝ) * omega6 t₀) +
              ((2 * cert.cEight.toReal) * (om8Val.toReal - (B_EVAL : ℝ) * omega8 t₀) +
                ((2 * cert.cTen.toReal) * (om10Val.toReal - (B_EVAL : ℝ) * omega10 t₀) +
                  ((2 * cert.cTwelve.toReal) * (om12Val.toReal - (B_EVAL : ℝ) * omega12 t₀) +
                    ((2 * cert.cFourteen.toReal) * (om14Val.toReal - (B_EVAL : ℝ) * omega14 t₀) +
                      ((2 * cert.cSixteen.toReal) * (om16Val.toReal - (B_EVAL : ℝ) * omega16 t₀) +
                        ((2 * cert.cEighteen.toReal) * (om18Val.toReal - (B_EVAL : ℝ) * omega18 t₀) +
                          ((2 * cert.cTwenty.toReal) * (om20Val.toReal - (B_EVAL : ℝ) * omega20 t₀) +
                            (2 * cert.cTwentyTwo.toReal) * (om22Val.toReal - (B_EVAL : ℝ) * omega22 t₀)))))))))) := by ring
    rw [hrew]
    have h1 : |(2 * cert.cBesselTwo.toReal) * (j2Val.toReal - (B_EVAL : ℝ) * besselJ 2 t₀)| ≤ 448000 * (cJ2Scaled.mag : ℝ) := by
      rw [abs_mul, ← hcJ2_toReal, abs_sInt_toReal, mul_comm 448000]; exact mul_le_mul_of_nonneg_left hj2_err (Nat.cast_nonneg _)
    have h2 : |(2 * cert.cFour.toReal) * (om4Val.toReal - (B_EVAL : ℝ) * omega4 t₀)| ≤ 5440 * (cFourScaled.mag : ℝ) := by
      rw [abs_mul, ← hc4_toReal, abs_sInt_toReal, mul_comm 5440]; exact mul_le_mul_of_nonneg_left hom4_err (Nat.cast_nonneg _)
    have h3 : |(2 * cert.cSix.toReal) * (om6Val.toReal - (B_EVAL : ℝ) * omega6 t₀)| ≤ 2000 * (cSixScaled.mag : ℝ) := by
      rw [abs_mul, ← hc6_toReal, abs_sInt_toReal, mul_comm 2000]; exact mul_le_mul_of_nonneg_left hom6_err (Nat.cast_nonneg _)
    have h4 : |(2 * cert.cEight.toReal) * (om8Val.toReal - (B_EVAL : ℝ) * omega8 t₀)| ≤ 120 * (cEightScaled.mag : ℝ) := by
      rw [abs_mul, ← hc8_toReal, abs_sInt_toReal, mul_comm 120]; exact mul_le_mul_of_nonneg_left hom8_err (Nat.cast_nonneg _)
    have h5 : |(2 * cert.cTen.toReal) * (om10Val.toReal - (B_EVAL : ℝ) * omega10 t₀)| ≤ 70 * (cTenScaled.mag : ℝ) := by
      rw [abs_mul, ← hc10_toReal, abs_sInt_toReal, mul_comm 70]; exact mul_le_mul_of_nonneg_left hom10_err (Nat.cast_nonneg _)
    have h6 : |(2 * cert.cTwelve.toReal) * (om12Val.toReal - (B_EVAL : ℝ) * omega12 t₀)| ≤ 16 * (cTwelveScaled.mag : ℝ) := by
      rw [abs_mul, ← hc12_toReal, abs_sInt_toReal, mul_comm 16]; exact mul_le_mul_of_nonneg_left hom12_err (Nat.cast_nonneg _)
    have h7 : |(2 * cert.cFourteen.toReal) * (om14Val.toReal - (B_EVAL : ℝ) * omega14 t₀)| ≤ 12 * (cFourteenScaled.mag : ℝ) := by
      rw [abs_mul, ← hc14_toReal, abs_sInt_toReal, mul_comm 12]; exact mul_le_mul_of_nonneg_left hom14_err (Nat.cast_nonneg _)
    have h8 : |(2 * cert.cSixteen.toReal) * (om16Val.toReal - (B_EVAL : ℝ) * omega16 t₀)| ≤ 8 * (cSixteenScaled.mag : ℝ) := by
      rw [abs_mul, ← hc16_toReal, abs_sInt_toReal, mul_comm 8]; exact mul_le_mul_of_nonneg_left hom16_err (Nat.cast_nonneg _)
    have h9 : |(2 * cert.cEighteen.toReal) * (om18Val.toReal - (B_EVAL : ℝ) * omega18 t₀)| ≤ 8 * (cEighteenScaled.mag : ℝ) := by
      rw [abs_mul, ← hc18_toReal, abs_sInt_toReal, mul_comm 8]; exact mul_le_mul_of_nonneg_left hom18_err (Nat.cast_nonneg _)
    have h10 : |(2 * cert.cTwenty.toReal) * (om20Val.toReal - (B_EVAL : ℝ) * omega20 t₀)| ≤ 8 * (cTwentyScaled.mag : ℝ) := by
      rw [abs_mul, ← hc20_toReal, abs_sInt_toReal, mul_comm 8]; exact mul_le_mul_of_nonneg_left hom20_err (Nat.cast_nonneg _)
    have h11 : |(2 * cert.cTwentyTwo.toReal) * (om22Val.toReal - (B_EVAL : ℝ) * omega22 t₀)| ≤ 8 * (cTwentyTwoScaled.mag : ℝ) := by
      rw [abs_mul, ← hc22_toReal, abs_sInt_toReal, mul_comm 8]; exact mul_le_mul_of_nonneg_left hom22_err (Nat.cast_nonneg _)
    have hsum := (abs_add_le _ _).trans (add_le_add h1
      ((abs_add_le _ _).trans (add_le_add h2
        ((abs_add_le _ _).trans (add_le_add h3
          ((abs_add_le _ _).trans (add_le_add h4
            ((abs_add_le _ _).trans (add_le_add h5
              ((abs_add_le _ _).trans (add_le_add h6
                ((abs_add_le _ _).trans (add_le_add h7
                  ((abs_add_le _ _).trans (add_le_add h8
                    ((abs_add_le _ _).trans (add_le_add h9
                      ((abs_add_le _ _).trans (add_le_add h10 h11)))))))))))))))))))
    linarith
  have hlJ2_err :
      |lJ2.toReal - (B_EVAL : ℝ) * (t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀)| ≤ 345600000 := by
    dsimp only [lJ2]
    rw [sAdd_toReal, sNeg_toReal, sMulNat_toReal, Nat.cast_ofNat]
    have htj1_div := abs_sTdivNat_sub_div_le (sMulNat j1Val t0Num)
      (by unfold T_GRID; omega : 1 ≤ T_GRID)
    rw [sMulNat_toReal] at htj1_div
    change |tj1.toReal - (j1Val.toReal * (t0Num : ℝ)) / 65536| ≤ 1 at htj1_div
    have htj1_q :
        |(j1Val.toReal * (t0Num : ℝ)) / 65536 - (B_EVAL : ℝ) * (t₀ * besselJ 1 t₀)| ≤ 344064000 := by
      have hrew :
          (j1Val.toReal * (t0Num : ℝ)) / 65536 - (B_EVAL : ℝ) * (t₀ * besselJ 1 t₀) =
            t₀ * (j1Val.toReal - (B_EVAL : ℝ) * besselJ 1 t₀) := by
        dsimp only [t₀]; ring
      rw [hrew, abs_mul, abs_of_pos ht₀_pos]
      calc t₀ * |j1Val.toReal - (B_EVAL : ℝ) * besselJ 1 t₀|
        _ ≤ 4096 * 84000 := mul_le_mul ht₀_le_max hj1_err (abs_nonneg _) (by norm_num)
        _ = 344064000 := by norm_num
    have htj1_err : |tj1.toReal - (B_EVAL : ℝ) * (t₀ * besselJ 1 t₀)| ≤ 344064001 :=
      ((abs_sub_le _ _ _).trans (add_le_add htj1_div htj1_q)).trans (by norm_num)
    have hrew :
        (tj1.toReal + -(j2Val.toReal * 2)) -
          (B_EVAL : ℝ) * (t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) =
        (tj1.toReal - (B_EVAL : ℝ) * (t₀ * besselJ 1 t₀)) -
          2 * (j2Val.toReal - (B_EVAL : ℝ) * besselJ 2 t₀) := by ring
    rw [hrew]
    have hsub := abs_sub (tj1.toReal - (B_EVAL : ℝ) * (t₀ * besselJ 1 t₀))
      (2 * (j2Val.toReal - (B_EVAL : ℝ) * besselJ 2 t₀))
    have h2j2 : |2 * (j2Val.toReal - (B_EVAL : ℝ) * besselJ 2 t₀)| ≤ 896000 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hj2_err]
    linarith
  have hlInit_err :
      |lInit.toReal - (B_EVAL : ℝ) * lBase0| ≤
        345600000 * (cJ2Scaled.mag : ℝ) + 896000 * (cFourScaled.mag : ℝ) +
          29760 * (cSixScaled.mag : ℝ) + 12720 * (cEightScaled.mag : ℝ) +
          1520 * (cTenScaled.mag : ℝ) + 860 * (cTwelveScaled.mag : ℝ) +
          336 * (cFourteenScaled.mag : ℝ) + 280 * (cSixteenScaled.mag : ℝ) +
          256 * (cEighteenScaled.mag : ℝ) + 288 * (cTwentyScaled.mag : ℝ) +
          320 * (cTwentyTwoScaled.mag : ℝ) := by
    dsimp only [lInit, lBase0]
    simp only [sAdd_toReal, sMul_toReal, sNeg_toReal, sMulNat_toReal, Nat.cast_ofNat,
      hcJ2_toReal, hc4_toReal, hc6_toReal, hc8_toReal, hc10_toReal, hc12_toReal,
      hc14_toReal, hc16_toReal, hc18_toReal, hc20_toReal, hc22_toReal]
    have hrew :
        ((2 * cert.cBesselTwo.toReal) * lJ2.toReal +
          (-((2 * cert.cFour.toReal) * 2) * j2Val.toReal +
            (((2 * cert.cSix.toReal) * 4) * (om4Val.toReal + -om6Val.toReal) +
              (((2 * cert.cEight.toReal) * 6) * (om6Val.toReal + -om8Val.toReal) +
                (((2 * cert.cTen.toReal) * 8) * (om8Val.toReal + -om10Val.toReal) +
                  (((2 * cert.cTwelve.toReal) * 10) * (om10Val.toReal + -om12Val.toReal) +
                    (((2 * cert.cFourteen.toReal) * 12) * (om12Val.toReal + -om14Val.toReal) +
                      (((2 * cert.cSixteen.toReal) * 14) * (om14Val.toReal + -om16Val.toReal) +
                        (((2 * cert.cEighteen.toReal) * 16) * (om16Val.toReal + -om18Val.toReal) +
                          (((2 * cert.cTwenty.toReal) * 18) * (om18Val.toReal + -om20Val.toReal) +
                            ((2 * cert.cTwentyTwo.toReal) * 20) * (om20Val.toReal + -om22Val.toReal))))))))))) -
          (B_EVAL : ℝ) *
            ((2 * cert.cBesselTwo.toReal) * (t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) -
              2 * (2 * cert.cFour.toReal) * besselJ 2 t₀ +
              4 * (2 * cert.cSix.toReal) * (omega4 t₀ - omega6 t₀) +
              6 * (2 * cert.cEight.toReal) * (omega6 t₀ - omega8 t₀) +
              8 * (2 * cert.cTen.toReal) * (omega8 t₀ - omega10 t₀) +
              10 * (2 * cert.cTwelve.toReal) * (omega10 t₀ - omega12 t₀) +
              12 * (2 * cert.cFourteen.toReal) * (omega12 t₀ - omega14 t₀) +
              14 * (2 * cert.cSixteen.toReal) * (omega14 t₀ - omega16 t₀) +
              16 * (2 * cert.cEighteen.toReal) * (omega16 t₀ - omega18 t₀) +
              18 * (2 * cert.cTwenty.toReal) * (omega18 t₀ - omega20 t₀) +
              20 * (2 * cert.cTwentyTwo.toReal) * (omega20 t₀ - omega22 t₀)) =
        (2 * cert.cBesselTwo.toReal) *
            (lJ2.toReal - (B_EVAL : ℝ) * (t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀)) +
          ((-2 * (2 * cert.cFour.toReal)) * (j2Val.toReal - (B_EVAL : ℝ) * besselJ 2 t₀) +
            ((4 * (2 * cert.cSix.toReal)) * ((om4Val.toReal - (B_EVAL : ℝ) * omega4 t₀) - (om6Val.toReal - (B_EVAL : ℝ) * omega6 t₀)) +
              ((6 * (2 * cert.cEight.toReal)) * ((om6Val.toReal - (B_EVAL : ℝ) * omega6 t₀) - (om8Val.toReal - (B_EVAL : ℝ) * omega8 t₀)) +
                ((8 * (2 * cert.cTen.toReal)) * ((om8Val.toReal - (B_EVAL : ℝ) * omega8 t₀) - (om10Val.toReal - (B_EVAL : ℝ) * omega10 t₀)) +
                  ((10 * (2 * cert.cTwelve.toReal)) * ((om10Val.toReal - (B_EVAL : ℝ) * omega10 t₀) - (om12Val.toReal - (B_EVAL : ℝ) * omega12 t₀)) +
                    ((12 * (2 * cert.cFourteen.toReal)) * ((om12Val.toReal - (B_EVAL : ℝ) * omega12 t₀) - (om14Val.toReal - (B_EVAL : ℝ) * omega14 t₀)) +
                      ((14 * (2 * cert.cSixteen.toReal)) * ((om14Val.toReal - (B_EVAL : ℝ) * omega14 t₀) - (om16Val.toReal - (B_EVAL : ℝ) * omega16 t₀)) +
                        ((16 * (2 * cert.cEighteen.toReal)) * ((om16Val.toReal - (B_EVAL : ℝ) * omega16 t₀) - (om18Val.toReal - (B_EVAL : ℝ) * omega18 t₀)) +
                          ((18 * (2 * cert.cTwenty.toReal)) * ((om18Val.toReal - (B_EVAL : ℝ) * omega18 t₀) - (om20Val.toReal - (B_EVAL : ℝ) * omega20 t₀)) +
                            (20 * (2 * cert.cTwentyTwo.toReal)) * ((om20Val.toReal - (B_EVAL : ℝ) * omega20 t₀) - (om22Val.toReal - (B_EVAL : ℝ) * omega22 t₀))))))))))) := by ring
    rw [hrew]
    have h1 : |(2 * cert.cBesselTwo.toReal) * (lJ2.toReal - (B_EVAL : ℝ) * (t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀))| ≤ 345600000 * (cJ2Scaled.mag : ℝ) := by
      rw [abs_mul, ← hcJ2_toReal, abs_sInt_toReal, mul_comm 345600000]; exact mul_le_mul_of_nonneg_left hlJ2_err (Nat.cast_nonneg _)
    have h2 : |(-2 * (2 * cert.cFour.toReal)) * (j2Val.toReal - (B_EVAL : ℝ) * besselJ 2 t₀)| ≤ 896000 * (cFourScaled.mag : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), ← hc4_toReal, abs_sInt_toReal, neg_neg]
      calc 2 * (cFourScaled.mag : ℝ) * |j2Val.toReal - (B_EVAL : ℝ) * besselJ 2 t₀|
        _ ≤ 2 * (cFourScaled.mag : ℝ) * 448000 := mul_le_mul_of_nonneg_left hj2_err (by positivity)
        _ = 896000 * (cFourScaled.mag : ℝ) := by ring
    have h3 : |(4 * (2 * cert.cSix.toReal)) * ((om4Val.toReal - (B_EVAL : ℝ) * omega4 t₀) - (om6Val.toReal - (B_EVAL : ℝ) * omega6 t₀))| ≤ 29760 * (cSixScaled.mag : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← hc6_toReal, abs_sInt_toReal]
      have hs : |(om4Val.toReal - (B_EVAL : ℝ) * omega4 t₀) - (om6Val.toReal - (B_EVAL : ℝ) * omega6 t₀)| ≤ 7440 := by
        linarith [abs_sub (om4Val.toReal - (B_EVAL : ℝ) * omega4 t₀) (om6Val.toReal - (B_EVAL : ℝ) * omega6 t₀)]
      calc 4 * (cSixScaled.mag : ℝ) * _ ≤ 4 * (cSixScaled.mag : ℝ) * 7440 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 29760 * (cSixScaled.mag : ℝ) := by ring
    have h4 : |(6 * (2 * cert.cEight.toReal)) * ((om6Val.toReal - (B_EVAL : ℝ) * omega6 t₀) - (om8Val.toReal - (B_EVAL : ℝ) * omega8 t₀))| ≤ 12720 * (cEightScaled.mag : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), ← hc8_toReal, abs_sInt_toReal]
      have hs : |(om6Val.toReal - (B_EVAL : ℝ) * omega6 t₀) - (om8Val.toReal - (B_EVAL : ℝ) * omega8 t₀)| ≤ 2120 := by
        linarith [abs_sub (om6Val.toReal - (B_EVAL : ℝ) * omega6 t₀) (om8Val.toReal - (B_EVAL : ℝ) * omega8 t₀)]
      calc 6 * (cEightScaled.mag : ℝ) * _ ≤ 6 * (cEightScaled.mag : ℝ) * 2120 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 12720 * (cEightScaled.mag : ℝ) := by ring
    have h5 : |(8 * (2 * cert.cTen.toReal)) * ((om8Val.toReal - (B_EVAL : ℝ) * omega8 t₀) - (om10Val.toReal - (B_EVAL : ℝ) * omega10 t₀))| ≤ 1520 * (cTenScaled.mag : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), ← hc10_toReal, abs_sInt_toReal]
      have hs : |(om8Val.toReal - (B_EVAL : ℝ) * omega8 t₀) - (om10Val.toReal - (B_EVAL : ℝ) * omega10 t₀)| ≤ 190 := by
        linarith [abs_sub (om8Val.toReal - (B_EVAL : ℝ) * omega8 t₀) (om10Val.toReal - (B_EVAL : ℝ) * omega10 t₀)]
      calc 8 * (cTenScaled.mag : ℝ) * _ ≤ 8 * (cTenScaled.mag : ℝ) * 190 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 1520 * (cTenScaled.mag : ℝ) := by ring
    have h6 : |(10 * (2 * cert.cTwelve.toReal)) * ((om10Val.toReal - (B_EVAL : ℝ) * omega10 t₀) - (om12Val.toReal - (B_EVAL : ℝ) * omega12 t₀))| ≤ 860 * (cTwelveScaled.mag : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), ← hc12_toReal, abs_sInt_toReal]
      have hs : |(om10Val.toReal - (B_EVAL : ℝ) * omega10 t₀) - (om12Val.toReal - (B_EVAL : ℝ) * omega12 t₀)| ≤ 86 := by
        linarith [abs_sub (om10Val.toReal - (B_EVAL : ℝ) * omega10 t₀) (om12Val.toReal - (B_EVAL : ℝ) * omega12 t₀)]
      calc 10 * (cTwelveScaled.mag : ℝ) * _ ≤ 10 * (cTwelveScaled.mag : ℝ) * 86 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 860 * (cTwelveScaled.mag : ℝ) := by ring
    have h7 : |(12 * (2 * cert.cFourteen.toReal)) * ((om12Val.toReal - (B_EVAL : ℝ) * omega12 t₀) - (om14Val.toReal - (B_EVAL : ℝ) * omega14 t₀))| ≤ 336 * (cFourteenScaled.mag : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), ← hc14_toReal, abs_sInt_toReal]
      have hs : |(om12Val.toReal - (B_EVAL : ℝ) * omega12 t₀) - (om14Val.toReal - (B_EVAL : ℝ) * omega14 t₀)| ≤ 28 := by
        linarith [abs_sub (om12Val.toReal - (B_EVAL : ℝ) * omega12 t₀) (om14Val.toReal - (B_EVAL : ℝ) * omega14 t₀)]
      calc 12 * (cFourteenScaled.mag : ℝ) * _ ≤ 12 * (cFourteenScaled.mag : ℝ) * 28 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 336 * (cFourteenScaled.mag : ℝ) := by ring
    have h8 : |(14 * (2 * cert.cSixteen.toReal)) * ((om14Val.toReal - (B_EVAL : ℝ) * omega14 t₀) - (om16Val.toReal - (B_EVAL : ℝ) * omega16 t₀))| ≤ 280 * (cSixteenScaled.mag : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 14), ← hc16_toReal, abs_sInt_toReal]
      have hs : |(om14Val.toReal - (B_EVAL : ℝ) * omega14 t₀) - (om16Val.toReal - (B_EVAL : ℝ) * omega16 t₀)| ≤ 20 := by
        linarith [abs_sub (om14Val.toReal - (B_EVAL : ℝ) * omega14 t₀) (om16Val.toReal - (B_EVAL : ℝ) * omega16 t₀)]
      calc 14 * (cSixteenScaled.mag : ℝ) * _ ≤ 14 * (cSixteenScaled.mag : ℝ) * 20 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 280 * (cSixteenScaled.mag : ℝ) := by ring
    have h9 : |(16 * (2 * cert.cEighteen.toReal)) * ((om16Val.toReal - (B_EVAL : ℝ) * omega16 t₀) - (om18Val.toReal - (B_EVAL : ℝ) * omega18 t₀))| ≤ 256 * (cEighteenScaled.mag : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), ← hc18_toReal, abs_sInt_toReal]
      have hs : |(om16Val.toReal - (B_EVAL : ℝ) * omega16 t₀) - (om18Val.toReal - (B_EVAL : ℝ) * omega18 t₀)| ≤ 16 := by
        linarith [abs_sub (om16Val.toReal - (B_EVAL : ℝ) * omega16 t₀) (om18Val.toReal - (B_EVAL : ℝ) * omega18 t₀)]
      calc 16 * (cEighteenScaled.mag : ℝ) * _ ≤ 16 * (cEighteenScaled.mag : ℝ) * 16 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 256 * (cEighteenScaled.mag : ℝ) := by ring
    have h10 : |(18 * (2 * cert.cTwenty.toReal)) * ((om18Val.toReal - (B_EVAL : ℝ) * omega18 t₀) - (om20Val.toReal - (B_EVAL : ℝ) * omega20 t₀))| ≤ 288 * (cTwentyScaled.mag : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 18), ← hc20_toReal, abs_sInt_toReal]
      have hs : |(om18Val.toReal - (B_EVAL : ℝ) * omega18 t₀) - (om20Val.toReal - (B_EVAL : ℝ) * omega20 t₀)| ≤ 16 := by
        linarith [abs_sub (om18Val.toReal - (B_EVAL : ℝ) * omega18 t₀) (om20Val.toReal - (B_EVAL : ℝ) * omega20 t₀)]
      calc 18 * (cTwentyScaled.mag : ℝ) * _ ≤ 18 * (cTwentyScaled.mag : ℝ) * 16 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 288 * (cTwentyScaled.mag : ℝ) := by ring
    have h11 : |(20 * (2 * cert.cTwentyTwo.toReal)) * ((om20Val.toReal - (B_EVAL : ℝ) * omega20 t₀) - (om22Val.toReal - (B_EVAL : ℝ) * omega22 t₀))| ≤ 320 * (cTwentyTwoScaled.mag : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), ← hc22_toReal, abs_sInt_toReal]
      have hs : |(om20Val.toReal - (B_EVAL : ℝ) * omega20 t₀) - (om22Val.toReal - (B_EVAL : ℝ) * omega22 t₀)| ≤ 16 := by
        linarith [abs_sub (om20Val.toReal - (B_EVAL : ℝ) * omega20 t₀) (om22Val.toReal - (B_EVAL : ℝ) * omega22 t₀)]
      calc 20 * (cTwentyTwoScaled.mag : ℝ) * _ ≤ 20 * (cTwentyTwoScaled.mag : ℝ) * 16 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 320 * (cTwentyTwoScaled.mag : ℝ) := by ring
    have hsum := (abs_add_le _ _).trans (add_le_add h1
      ((abs_add_le _ _).trans (add_le_add h2
        ((abs_add_le _ _).trans (add_le_add h3
          ((abs_add_le _ _).trans (add_le_add h4
            ((abs_add_le _ _).trans (add_le_add h5
              ((abs_add_le _ _).trans (add_le_add h6
                ((abs_add_le _ _).trans (add_le_add h7
                  ((abs_add_le _ _).trans (add_le_add h8
                    ((abs_add_le _ _).trans (add_le_add h9
                      ((abs_add_le _ _).trans (add_le_add h10 h11)))))))))))))))))))
    linarith
  exact ⟨hgInit_err, hlInit_err⟩

private theorem unitTaylor_rem_bound24D (cert : GlobalCert24D) (t0Num tLoNum : Nat) (t : ℝ)
    (htLoHalf : 32768 ≤ tLoNum)
    (ht_lo' : (tLoNum : ℝ) / 65536 ≤ t)
    (ht0_lo : (tLoNum : ℝ) / 65536 ≤ (t0Num : ℝ) / 65536) :
    let t₀ : ℝ := (t0Num : ℝ) / 65536
    let t_lo : ℝ := (tLoNum : ℝ) / 65536
    let sLo : Nat := Nat.sqrt (Nat.div tLoNum T_GRID)
    let cJ2Scaled : SInt := sMulNat cert.cBesselTwo 2
    let cFourScaled : SInt := sMulNat cert.cFour 2
    let cSixScaled : SInt := sMulNat cert.cSix 2
    let cEightScaled : SInt := sMulNat cert.cEight 2
    let cTenScaled : SInt := sMulNat cert.cTen 2
    let cTwelveScaled : SInt := sMulNat cert.cTwelve 2
    let cFourteenScaled : SInt := sMulNat cert.cFourteen 2
    let cSixteenScaled : SInt := sMulNat cert.cSixteen 2
    let cEighteenScaled : SInt := sMulNat cert.cEighteen 2
    let cTwentyScaled : SInt := sMulNat cert.cTwenty 2
    let cTwentyTwoScaled : SInt := sMulNat cert.cTwentyTwo 2
    let j2Curv : Nat :=
      if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
        cdivNat (Nat.mul 5 cJ2Scaled.mag) (Nat.mul 8 sLo)
      else cdivNat cJ2Scaled.mag 2
    let om4Curv : Nat :=
      if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
        cdivNat (Nat.mul (Nat.mul T_GRID cFourScaled.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID)))
                (Nat.mul sLo (Nat.mul tLoNum tLoNum))
      else cdivNat cFourScaled.mag 8
    let initConst : Nat :=
      Nat.add j2Curv
        (if Nat.ble (Nat.mul 16 T_GRID) tLoNum then 0
         else Nat.add (cdivNat cSixScaled.mag 4)
                (Nat.add (cdivNat cEightScaled.mag 4)
                  (Nat.add (cdivNat cTenScaled.mag 4)
                    (Nat.add (cdivNat cTwelveScaled.mag 4)
                      (Nat.add (cdivNat cFourteenScaled.mag 4)
                        (Nat.add (cdivNat cSixteenScaled.mag 4)
                          (Nat.add (cdivNat cEighteenScaled.mag 4)
                            (Nat.add (cdivNat cTwentyScaled.mag 4)
                                     (cdivNat cTwentyTwoScaled.mag 4)))))))))
    let initDecay : Nat :=
      if Nat.ble (Nat.mul 16 T_GRID) tLoNum then
        Nat.add (Nat.mul 2 cSixScaled.mag)
          (Nat.add cEightScaled.mag
            (Nat.add cTenScaled.mag
              (Nat.add cTwelveScaled.mag
                (Nat.add (Nat.mul 2 cFourteenScaled.mag)
                  (Nat.add (Nat.mul 2 cSixteenScaled.mag)
                    (Nat.add (Nat.mul 2 cEighteenScaled.mag)
                      (Nat.add (Nat.mul 2 cTwentyScaled.mag)
                               (Nat.mul 3 cTwentyTwoScaled.mag))))))))
      else 0
    let remJ2 : ℝ := (2 * cert.cBesselTwo.toReal) *
      (besselJ 2 t - (besselJ 2 t₀ + ((t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) / t₀) * (t - t₀)))
    let rem4 : ℝ := (2 * cert.cFour.toReal) *
      (omega4 t - (omega4 t₀ + ((-2 * besselJ 2 t₀) / t₀) * (t - t₀)))
    let rem6 : ℝ := (2 * cert.cSix.toReal) *
      (omega6 t - (omega6 t₀ + (4 * (omega4 t₀ - omega6 t₀) / t₀) * (t - t₀)))
    let rem8 : ℝ := (2 * cert.cEight.toReal) *
      (omega8 t - (omega8 t₀ + (6 * (omega6 t₀ - omega8 t₀) / t₀) * (t - t₀)))
    let rem10 : ℝ := (2 * cert.cTen.toReal) *
      (omega10 t - (omega10 t₀ + (8 * (omega8 t₀ - omega10 t₀) / t₀) * (t - t₀)))
    let rem12 : ℝ := (2 * cert.cTwelve.toReal) *
      (omega12 t - (omega12 t₀ + (10 * (omega10 t₀ - omega12 t₀) / t₀) * (t - t₀)))
    let rem14 : ℝ := (2 * cert.cFourteen.toReal) *
      (omega14 t - (omega14 t₀ + (12 * (omega12 t₀ - omega14 t₀) / t₀) * (t - t₀)))
    let rem16 : ℝ := (2 * cert.cSixteen.toReal) *
      (omega16 t - (omega16 t₀ + (14 * (omega14 t₀ - omega16 t₀) / t₀) * (t - t₀)))
    let rem18 : ℝ := (2 * cert.cEighteen.toReal) *
      (omega18 t - (omega18 t₀ + (16 * (omega16 t₀ - omega18 t₀) / t₀) * (t - t₀)))
    let rem20 : ℝ := (2 * cert.cTwenty.toReal) *
      (omega20 t - (omega20 t₀ + (18 * (omega18 t₀ - omega20 t₀) / t₀) * (t - t₀)))
    let rem22 : ℝ := (2 * cert.cTwentyTwo.toReal) *
      (omega22 t - (omega22 t₀ + (20 * (omega20 t₀ - omega22 t₀) / t₀) * (t - t₀)))
    |rem4| ≤ (om4Curv : ℝ) * (t - t₀) ^ 2 ∧
    |remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16 + rem18 + rem20 + rem22| ≤
      ((initConst : ℝ) + (initDecay : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
  dsimp only
  set t₀ : ℝ := (t0Num : ℝ) / 65536
  set t_lo : ℝ := (tLoNum : ℝ) / 65536
  have ht_lo_pos : 0 < t_lo := by
    dsimp only [t_lo]
    have : (32768 : ℝ) ≤ (tLoNum : ℝ) := by exact_mod_cast htLoHalf
    linarith
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ht_lo_pos ht0_lo
  set sLo : Nat := Nat.sqrt (Nat.div tLoNum T_GRID)
  set cJ2Scaled : SInt := sMulNat cert.cBesselTwo 2
  set cFourScaled : SInt := sMulNat cert.cFour 2
  set cSixScaled : SInt := sMulNat cert.cSix 2
  set cEightScaled : SInt := sMulNat cert.cEight 2
  set cTenScaled : SInt := sMulNat cert.cTen 2
  set cTwelveScaled : SInt := sMulNat cert.cTwelve 2
  set cFourteenScaled : SInt := sMulNat cert.cFourteen 2
  set cSixteenScaled : SInt := sMulNat cert.cSixteen 2
  set cEighteenScaled : SInt := sMulNat cert.cEighteen 2
  set cTwentyScaled : SInt := sMulNat cert.cTwenty 2
  set cTwentyTwoScaled : SInt := sMulNat cert.cTwentyTwo 2
  have hcJ2_toReal : cJ2Scaled.toReal = 2 * cert.cBesselTwo.toReal := by dsimp only [cJ2Scaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc4_toReal : cFourScaled.toReal = 2 * cert.cFour.toReal := by dsimp only [cFourScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc6_toReal : cSixScaled.toReal = 2 * cert.cSix.toReal := by dsimp only [cSixScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc8_toReal : cEightScaled.toReal = 2 * cert.cEight.toReal := by dsimp only [cEightScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc10_toReal : cTenScaled.toReal = 2 * cert.cTen.toReal := by dsimp only [cTenScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc12_toReal : cTwelveScaled.toReal = 2 * cert.cTwelve.toReal := by dsimp only [cTwelveScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc14_toReal : cFourteenScaled.toReal = 2 * cert.cFourteen.toReal := by dsimp only [cFourteenScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc16_toReal : cSixteenScaled.toReal = 2 * cert.cSixteen.toReal := by dsimp only [cSixteenScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc18_toReal : cEighteenScaled.toReal = 2 * cert.cEighteen.toReal := by dsimp only [cEighteenScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc20_toReal : cTwentyScaled.toReal = 2 * cert.cTwenty.toReal := by dsimp only [cTwentyScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hc22_toReal : cTwentyTwoScaled.toReal = 2 * cert.cTwentyTwo.toReal := by dsimp only [cTwentyTwoScaled]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
  have hsLo_props : Nat.mul 4 T_GRID ≤ tLoNum →
      1 ≤ sLo ∧ (0 : ℝ) < (sLo : ℝ) ∧ (sLo : ℝ) ≤ Real.sqrt t_lo := by
    intro h4
    have h65536 : 65536 ≤ tLoNum := by unfold T_GRID at h4; simp only [nat_mul_def] at h4; omega
    have hsLo1 : 1 ≤ sLo := by
      dsimp only [sLo]
      have hq1 : 1 ≤ Nat.div tLoNum T_GRID := by
        unfold T_GRID; simp only [nat_div_def]
        exact Nat.div_pos h65536 (by omega)
      by_contra h0
      have hs0 : Nat.sqrt (Nat.div tLoNum T_GRID) = 0 := by omega
      have hlt := Nat.lt_succ_sqrt (Nat.div tLoNum T_GRID)
      rw [hs0] at hlt
      omega
    have hsLo_pos : (0 : ℝ) < (sLo : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hsLo1)
    have hsq_nat : sLo * sLo ≤ tLoNum / 65536 := by
      dsimp only [sLo]; unfold T_GRID; simp only [nat_div_def]
      exact Nat.sqrt_le (tLoNum / 65536)
    have hdiv_le := (nat_div_sub_le_one tLoNum 65536 (by omega)).1
    have hsqR : (sLo : ℝ) ^ 2 ≤ t_lo := by
      have h1 : (sLo : ℝ) ^ 2 ≤ ((tLoNum / 65536 : Nat) : ℝ) := by
        rw [sq]; exact_mod_cast hsq_nat
      dsimp only [t_lo]
      linarith
    have hsLo_le_sqrt : (sLo : ℝ) ≤ Real.sqrt t_lo := by
      calc (sLo : ℝ) = Real.sqrt ((sLo : ℝ) ^ 2) := (Real.sqrt_sq hsLo_pos.le).symm
        _ ≤ Real.sqrt t_lo := Real.sqrt_le_sqrt hsqR
    exact ⟨hsLo1, hsLo_pos, hsLo_le_sqrt⟩
  set j2Curv : Nat :=
    if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
      cdivNat (Nat.mul 5 cJ2Scaled.mag) (Nat.mul 8 sLo)
    else cdivNat cJ2Scaled.mag 2
  set om4Curv : Nat :=
    if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
      cdivNat (Nat.mul (Nat.mul T_GRID cFourScaled.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID)))
              (Nat.mul sLo (Nat.mul tLoNum tLoNum))
    else cdivNat cFourScaled.mag 8
  set initConst : Nat :=
    Nat.add j2Curv
      (if Nat.ble (Nat.mul 16 T_GRID) tLoNum then 0
       else Nat.add (cdivNat cSixScaled.mag 4)
              (Nat.add (cdivNat cEightScaled.mag 4)
                (Nat.add (cdivNat cTenScaled.mag 4)
                  (Nat.add (cdivNat cTwelveScaled.mag 4)
                    (Nat.add (cdivNat cFourteenScaled.mag 4)
                      (Nat.add (cdivNat cSixteenScaled.mag 4)
                        (Nat.add (cdivNat cEighteenScaled.mag 4)
                          (Nat.add (cdivNat cTwentyScaled.mag 4)
                                   (cdivNat cTwentyTwoScaled.mag 4)))))))))
  set initDecay : Nat :=
    if Nat.ble (Nat.mul 16 T_GRID) tLoNum then
      Nat.add (Nat.mul 2 cSixScaled.mag)
        (Nat.add cEightScaled.mag
          (Nat.add cTenScaled.mag
            (Nat.add cTwelveScaled.mag
              (Nat.add (Nat.mul 2 cFourteenScaled.mag)
                (Nat.add (Nat.mul 2 cSixteenScaled.mag)
                  (Nat.add (Nat.mul 2 cEighteenScaled.mag)
                    (Nat.add (Nat.mul 2 cTwentyScaled.mag)
                             (Nat.mul 3 cTwentyTwoScaled.mag))))))))
    else 0
  set remJ2 : ℝ := (2 * cert.cBesselTwo.toReal) *
    (besselJ 2 t - (besselJ 2 t₀ + ((t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) / t₀) * (t - t₀)))
  set rem4 : ℝ := (2 * cert.cFour.toReal) *
    (omega4 t - (omega4 t₀ + ((-2 * besselJ 2 t₀) / t₀) * (t - t₀)))
  set rem6 : ℝ := (2 * cert.cSix.toReal) *
    (omega6 t - (omega6 t₀ + (4 * (omega4 t₀ - omega6 t₀) / t₀) * (t - t₀)))
  set rem8 : ℝ := (2 * cert.cEight.toReal) *
    (omega8 t - (omega8 t₀ + (6 * (omega6 t₀ - omega8 t₀) / t₀) * (t - t₀)))
  set rem10 : ℝ := (2 * cert.cTen.toReal) *
    (omega10 t - (omega10 t₀ + (8 * (omega8 t₀ - omega10 t₀) / t₀) * (t - t₀)))
  set rem12 : ℝ := (2 * cert.cTwelve.toReal) *
    (omega12 t - (omega12 t₀ + (10 * (omega10 t₀ - omega12 t₀) / t₀) * (t - t₀)))
  set rem14 : ℝ := (2 * cert.cFourteen.toReal) *
    (omega14 t - (omega14 t₀ + (12 * (omega12 t₀ - omega14 t₀) / t₀) * (t - t₀)))
  set rem16 : ℝ := (2 * cert.cSixteen.toReal) *
    (omega16 t - (omega16 t₀ + (14 * (omega14 t₀ - omega16 t₀) / t₀) * (t - t₀)))
  set rem18 : ℝ := (2 * cert.cEighteen.toReal) *
    (omega18 t - (omega18 t₀ + (16 * (omega16 t₀ - omega18 t₀) / t₀) * (t - t₀)))
  set rem20 : ℝ := (2 * cert.cTwenty.toReal) *
    (omega20 t - (omega20 t₀ + (18 * (omega18 t₀ - omega20 t₀) / t₀) * (t - t₀)))
  set rem22 : ℝ := (2 * cert.cTwentyTwo.toReal) *
    (omega22 t - (omega22 t₀ + (20 * (omega20 t₀ - omega22 t₀) / t₀) * (t - t₀)))
  have hremJ2_eq : remJ2 = (2 * cert.cBesselTwo.toReal) *
      (besselJ 2 t - (besselJ 2 t₀ + besselJDeriv 2 t₀ * (t - t₀))) := by
    dsimp only [remJ2]
    have hdJ2 : besselJDeriv 2 t₀ = (t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) / t₀ := by
      rw [eq_div_iff ht₀_pos.ne', mul_comm]; exact mul_besselJDeriv_two_eq t₀
    rw [hdJ2]
  have hrem4_eq : rem4 = (2 * cert.cFour.toReal) *
      (omega4 t - (omega4 t₀ + omega4Deriv t₀ * (t - t₀))) := by
    dsimp only [rem4]; rw [omega4Deriv_eq_neg_two_besselJ_two_div ht₀_pos.ne']
  have hrem6_eq : rem6 = (2 * cert.cSix.toReal) * (omega6 t - (omega6 t₀ + omega6Deriv t₀ * (t - t₀))) := by
    dsimp only [rem6]; have hd : omega6Deriv t₀ = 4 * (omega4 t₀ - omega6 t₀) / t₀ := by rw [eq_div_iff ht₀_pos.ne', mul_comm]; exact mul_omega6Deriv_eq t₀
    rw [hd]
  have hrem8_eq : rem8 = (2 * cert.cEight.toReal) * (omega8 t - (omega8 t₀ + omega8Deriv t₀ * (t - t₀))) := by
    dsimp only [rem8]; have hd : omega8Deriv t₀ = 6 * (omega6 t₀ - omega8 t₀) / t₀ := by rw [eq_div_iff ht₀_pos.ne', mul_comm]; exact mul_omega8Deriv_eq t₀
    rw [hd]
  have hrem10_eq : rem10 = (2 * cert.cTen.toReal) * (omega10 t - (omega10 t₀ + omega10Deriv t₀ * (t - t₀))) := by
    dsimp only [rem10]; have hd : omega10Deriv t₀ = 8 * (omega8 t₀ - omega10 t₀) / t₀ := by rw [eq_div_iff ht₀_pos.ne', mul_comm]; exact mul_omega10Deriv_eq t₀
    rw [hd]
  have hrem12_eq : rem12 = (2 * cert.cTwelve.toReal) * (omega12 t - (omega12 t₀ + omega12Deriv t₀ * (t - t₀))) := by
    dsimp only [rem12]; have hd : omega12Deriv t₀ = 10 * (omega10 t₀ - omega12 t₀) / t₀ := by rw [eq_div_iff ht₀_pos.ne', mul_comm]; exact mul_omega12Deriv_eq t₀
    rw [hd]
  have hrem14_eq : rem14 = (2 * cert.cFourteen.toReal) * (omega14 t - (omega14 t₀ + omega14Deriv t₀ * (t - t₀))) := by
    dsimp only [rem14]; have hd : omega14Deriv t₀ = 12 * (omega12 t₀ - omega14 t₀) / t₀ := by rw [eq_div_iff ht₀_pos.ne', mul_comm]; exact mul_omega14Deriv_eq t₀
    rw [hd]
  have hrem16_eq : rem16 = (2 * cert.cSixteen.toReal) * (omega16 t - (omega16 t₀ + omega16Deriv t₀ * (t - t₀))) := by
    dsimp only [rem16]; have hd : omega16Deriv t₀ = 14 * (omega14 t₀ - omega16 t₀) / t₀ := by rw [eq_div_iff ht₀_pos.ne', mul_comm]; exact mul_omega16Deriv_eq t₀
    rw [hd]
  have hrem18_eq : rem18 = (2 * cert.cEighteen.toReal) * (omega18 t - (omega18 t₀ + omega18Deriv t₀ * (t - t₀))) := by
    dsimp only [rem18]; have hd : omega18Deriv t₀ = 16 * (omega16 t₀ - omega18 t₀) / t₀ := by rw [eq_div_iff ht₀_pos.ne', mul_comm]; exact mul_omega18Deriv_eq t₀
    rw [hd]
  have hrem20_eq : rem20 = (2 * cert.cTwenty.toReal) * (omega20 t - (omega20 t₀ + omega20Deriv t₀ * (t - t₀))) := by
    dsimp only [rem20]; have hd : omega20Deriv t₀ = 18 * (omega18 t₀ - omega20 t₀) / t₀ := by rw [eq_div_iff ht₀_pos.ne', mul_comm]; exact mul_omega20Deriv_eq t₀
    rw [hd]
  have hrem22_eq : rem22 = (2 * cert.cTwentyTwo.toReal) * (omega22 t - (omega22 t₀ + omega22Deriv t₀ * (t - t₀))) := by
    dsimp only [rem22]; have hd : omega22Deriv t₀ = 20 * (omega20 t₀ - omega22 t₀) / t₀ := by rw [eq_div_iff ht₀_pos.ne', mul_comm]; exact mul_omega22Deriv_eq t₀
    rw [hd]
  have hremJ2_bound : |remJ2| ≤ (j2Curv : ℝ) * (t - t₀) ^ 2 := by
    rw [hremJ2_eq, abs_mul, ← hcJ2_toReal, abs_sInt_toReal]
    dsimp only [j2Curv]
    by_cases h4 : Nat.mul 4 T_GRID ≤ tLoNum
    · rcases hsLo_props h4 with ⟨hsLo1, hsLo_pos, hsLo_le_sqrt⟩
      have hble4 : Nat.ble (Nat.mul 4 T_GRID) tLoNum = true := Nat.ble_eq.mpr h4
      simp only [hble4, ↓reduceIte]
      have ht_lo4 : (4 : ℝ) ≤ t_lo := by
        dsimp only [t_lo]
        unfold T_GRID at h4; simp only [nat_mul_def] at h4
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 65536)]
        exact_mod_cast h4
      have htay := (abs_besselJ_two_taylor_first_sub_le_decay ht_lo4 ht0_lo ht_lo').trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hsLo_pos hsLo_le_sqrt) (sq_nonneg _))
      calc (cJ2Scaled.mag : ℝ) * |besselJ 2 t - (besselJ 2 t₀ + besselJDeriv 2 t₀ * (t - t₀))|
        _ ≤ (cJ2Scaled.mag : ℝ) * (((5 / 8 : ℝ) / (sLo : ℝ)) * (t - t₀) ^ 2) :=
            mul_le_mul_of_nonneg_left htay (Nat.cast_nonneg _)
        _ = (((Nat.mul 5 cJ2Scaled.mag : Nat) : ℝ) / ((Nat.mul 8 sLo : Nat) : ℝ)) * (t - t₀) ^ 2 := by
            simp only [nat_mul_def]; push_cast; field_simp [hsLo_pos.ne']
        _ ≤ (cdivNat (Nat.mul 5 cJ2Scaled.mag) (Nat.mul 8 sLo) : ℝ) * (t - t₀) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            simp only [nat_mul_def]
            exact div_le_cdivNat _ _ (Nat.mul_pos (by omega) hsLo1)
    · have hble4 : Nat.ble (Nat.mul 4 T_GRID) tLoNum = false :=
        Bool.eq_false_iff.mpr fun h => h4 (Nat.ble_eq.mp h)
      rw [hble4]
      simp only [Bool.false_eq_true, ↓reduceIte]
      calc (cJ2Scaled.mag : ℝ) * |besselJ 2 t - (besselJ 2 t₀ + besselJDeriv 2 t₀ * (t - t₀))|
        _ ≤ (cJ2Scaled.mag : ℝ) * ((1 / 2 : ℝ) * (t - t₀) ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_besselJ_two_taylor_first_sub_le t₀ t) (Nat.cast_nonneg _)
        _ = ((cJ2Scaled.mag : ℝ) / (2 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
        _ ≤ (cdivNat cJ2Scaled.mag 2 : ℝ) * (t - t₀) ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_cdivNat _ 2 (by omega)) (sq_nonneg _)
  have hrem4_bound : |rem4| ≤ (om4Curv : ℝ) * (t - t₀) ^ 2 := by
    rw [hrem4_eq, abs_mul, ← hc4_toReal, abs_sInt_toReal]
    dsimp only [om4Curv]
    by_cases h4 : Nat.mul 4 T_GRID ≤ tLoNum
    · rcases hsLo_props h4 with ⟨hsLo1, hsLo_pos, hsLo_le_sqrt⟩
      have hble4 : Nat.ble (Nat.mul 4 T_GRID) tLoNum = true := Nat.ble_eq.mpr h4
      simp only [hble4, ↓reduceIte]
      have ht_lo4 : (4 : ℝ) ≤ t_lo := by
        dsimp only [t_lo]
        unfold T_GRID at h4; simp only [nat_mul_def] at h4
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 65536)]
        exact_mod_cast h4
      have htay4 :
          |omega4 t - (omega4 t₀ + omega4Deriv t₀ * (t - t₀))| ≤
            ((t_lo + 3) / ((sLo : ℝ) * t_lo ^ 2)) * (t - t₀) ^ 2 := by
        have h := abs_taylor_first_of_deriv2_le (y_lo := t_lo)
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
            have hstepA : (2 + 6 / z) / (z * Real.sqrt z) ≤ (2 / z + 6 / z ^ 2) / (sLo : ℝ) := by
              calc (2 + 6 / z) / (z * Real.sqrt z)
                _ ≤ (2 + 6 / z) / (z * (sLo : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) (mul_pos hz_pos hsLo_pos) hden
                _ = (2 / z + 6 / z ^ 2) / (sLo : ℝ) := by
                    field_simp [hz_pos.ne', hsLo_pos.ne']
            have hA : 2 / z ≤ 2 / t_lo :=
              div_le_div_of_nonneg_left (by norm_num) ht_lo_pos hz
            have hB : 6 / z ^ 2 ≤ 6 / t_lo ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht_lo_pos)
                (sq_le_sq' (by linarith) hz)
            have hstepB : (2 / z + 6 / z ^ 2) / (sLo : ℝ) ≤
                (2 / t_lo + 6 / t_lo ^ 2) / (sLo : ℝ) :=
              div_le_div_of_nonneg_right (add_le_add hA hB) hsLo_pos.le
            have hrew : (2 / t_lo + 6 / t_lo ^ 2) / (sLo : ℝ) =
                2 * (t_lo + 3) / ((sLo : ℝ) * t_lo ^ 2) := by
              field_simp [ht_lo_pos.ne', hsLo_pos.ne']; ring
            exact hstepA.trans (hstepB.trans_eq hrew))
        have hhalf : (2 * (t_lo + 3) / ((sLo : ℝ) * t_lo ^ 2)) / 2 =
            (t_lo + 3) / ((sLo : ℝ) * t_lo ^ 2) := by ring
        rwa [hhalf] at h
      have htLoNum_pos : (0 : ℝ) < (tLoNum : ℝ) := by
        have : 1 ≤ tLoNum := by omega
        exact_mod_cast (Nat.succ_le_iff.mp this)
      calc (cFourScaled.mag : ℝ) * |omega4 t - (omega4 t₀ + omega4Deriv t₀ * (t - t₀))|
        _ ≤ (cFourScaled.mag : ℝ) * (((t_lo + 3) / ((sLo : ℝ) * t_lo ^ 2)) * (t - t₀) ^ 2) :=
            mul_le_mul_of_nonneg_left htay4 (Nat.cast_nonneg _)
        _ = (((Nat.mul (Nat.mul T_GRID cFourScaled.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID)) : Nat) : ℝ) /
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
      calc (cFourScaled.mag : ℝ) * |omega4 t - (omega4 t₀ + omega4Deriv t₀ * (t - t₀))|
        _ ≤ (cFourScaled.mag : ℝ) * ((1 / 8 : ℝ) * (t - t₀) ^ 2) :=
            mul_le_mul_of_nonneg_left (abs_omega4_taylor_first_sub_le t₀ t) (Nat.cast_nonneg _)
        _ = (((cFourScaled.mag : ℝ) / (8 : Nat))) * (t - t₀) ^ 2 := by norm_num; ring
        _ ≤ (cdivNat cFourScaled.mag 8 : ℝ) * (t - t₀) ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_cdivNat _ 8 (by omega)) (sq_nonneg _)
  have hremInit_bound :
      |remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16 + rem18 + rem20 + rem22| ≤
        ((initConst : ℝ) + (initDecay : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
    dsimp only [initConst, initDecay]
    by_cases h16 : Nat.mul 16 T_GRID ≤ tLoNum
    · have hble16 : Nat.ble (Nat.mul 16 T_GRID) tLoNum = true := Nat.ble_eq.mpr h16
      rw [hble16]
      simp only [↓reduceIte, nat_add_def, nat_mul_def, Nat.add_zero, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat]
      have ht_lo16 : (16 : ℝ) ≤ t_lo := by
        dsimp only [t_lo]
        unfold T_GRID at h16; simp only [nat_mul_def] at h16
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 65536)]
        exact_mod_cast h16
      have hrem6_d : |rem6| ≤ (2 * (cSixScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
        rw [hrem6_eq, abs_mul, ← hc6_toReal, abs_sInt_toReal]
        calc (cSixScaled.mag : ℝ) * |omega6 t - (omega6 t₀ + omega6Deriv t₀ * (t - t₀))|
          _ ≤ (cSixScaled.mag : ℝ) * ((2 / t_lo ^ 2) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega6_taylor_first_sub_le_decay_large ht_lo16 ht0_lo ht_lo') (Nat.cast_nonneg _)
          _ = (2 * (cSixScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by ring
      have hrem8_d : |rem8| ≤ ((cEightScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
        rw [hrem8_eq, abs_mul, ← hc8_toReal, abs_sInt_toReal]
        calc (cEightScaled.mag : ℝ) * |omega8 t - (omega8 t₀ + omega8Deriv t₀ * (t - t₀))|
          _ ≤ (cEightScaled.mag : ℝ) * ((1 / t_lo ^ 2) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega8_taylor_first_sub_le_decay_large ht_lo16 ht0_lo ht_lo') (Nat.cast_nonneg _)
          _ = ((cEightScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by ring
      have hrem10_d : |rem10| ≤ ((cTenScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
        rw [hrem10_eq, abs_mul, ← hc10_toReal, abs_sInt_toReal]
        calc (cTenScaled.mag : ℝ) * |omega10 t - (omega10 t₀ + omega10Deriv t₀ * (t - t₀))|
          _ ≤ (cTenScaled.mag : ℝ) * ((1 / t_lo ^ 2) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega10_taylor_first_sub_le_decay_large ht_lo16 ht0_lo ht_lo') (Nat.cast_nonneg _)
          _ = ((cTenScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by ring
      have hrem12_d : |rem12| ≤ ((cTwelveScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
        rw [hrem12_eq, abs_mul, ← hc12_toReal, abs_sInt_toReal]
        calc (cTwelveScaled.mag : ℝ) * |omega12 t - (omega12 t₀ + omega12Deriv t₀ * (t - t₀))|
          _ ≤ (cTwelveScaled.mag : ℝ) * ((1 / t_lo ^ 2) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega12_taylor_first_sub_le_decay_large ht_lo16 ht0_lo ht_lo') (Nat.cast_nonneg _)
          _ = ((cTwelveScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by ring
      have hrem14_d : |rem14| ≤ (2 * (cFourteenScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
        rw [hrem14_eq, abs_mul, ← hc14_toReal, abs_sInt_toReal]
        calc (cFourteenScaled.mag : ℝ) * |omega14 t - (omega14 t₀ + omega14Deriv t₀ * (t - t₀))|
          _ ≤ (cFourteenScaled.mag : ℝ) * ((2 / t_lo ^ 2) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega14_taylor_first_sub_le_decay_large ht_lo16 ht0_lo ht_lo') (Nat.cast_nonneg _)
          _ = (2 * (cFourteenScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by ring
      have hrem16_d : |rem16| ≤ (2 * (cSixteenScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
        rw [hrem16_eq, abs_mul, ← hc16_toReal, abs_sInt_toReal]
        calc (cSixteenScaled.mag : ℝ) * |omega16 t - (omega16 t₀ + omega16Deriv t₀ * (t - t₀))|
          _ ≤ (cSixteenScaled.mag : ℝ) * ((2 / t_lo ^ 2) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega16_taylor_first_sub_le_decay_large ht_lo16 ht0_lo ht_lo') (Nat.cast_nonneg _)
          _ = (2 * (cSixteenScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by ring
      have hrem18_d : |rem18| ≤ (2 * (cEighteenScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
        rw [hrem18_eq, abs_mul, ← hc18_toReal, abs_sInt_toReal]
        calc (cEighteenScaled.mag : ℝ) * |omega18 t - (omega18 t₀ + omega18Deriv t₀ * (t - t₀))|
          _ ≤ (cEighteenScaled.mag : ℝ) * ((2 / t_lo ^ 2) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega18_taylor_first_sub_le_decay_large ht_lo16 ht0_lo ht_lo') (Nat.cast_nonneg _)
          _ = (2 * (cEighteenScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by ring
      have hrem20_d : |rem20| ≤ (2 * (cTwentyScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
        rw [hrem20_eq, abs_mul, ← hc20_toReal, abs_sInt_toReal]
        calc (cTwentyScaled.mag : ℝ) * |omega20 t - (omega20 t₀ + omega20Deriv t₀ * (t - t₀))|
          _ ≤ (cTwentyScaled.mag : ℝ) * ((2 / t_lo ^ 2) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega20_taylor_first_sub_le_decay_large ht_lo16 ht0_lo ht_lo') (Nat.cast_nonneg _)
          _ = (2 * (cTwentyScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by ring
      have hrem22_d : |rem22| ≤ (3 * (cTwentyTwoScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by
        rw [hrem22_eq, abs_mul, ← hc22_toReal, abs_sInt_toReal]
        calc (cTwentyTwoScaled.mag : ℝ) * |omega22 t - (omega22 t₀ + omega22Deriv t₀ * (t - t₀))|
          _ ≤ (cTwentyTwoScaled.mag : ℝ) * ((3 / t_lo ^ 2) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega22_taylor_first_sub_le_decay_large ht_lo16 ht0_lo ht_lo') (Nat.cast_nonneg _)
          _ = (3 * (cTwentyTwoScaled.mag : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 := by ring
      have hsum_d18 := (abs_add_le (remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16) rem18).trans
        (add_le_add
          ((abs_add_le (remJ2 + rem6 + rem8 + rem10 + rem12 + rem14) rem16).trans
            (add_le_add
              ((abs_add_le (remJ2 + rem6 + rem8 + rem10 + rem12) rem14).trans
                (add_le_add
                  ((abs_add_le (remJ2 + rem6 + rem8 + rem10) rem12).trans
                    (add_le_add
                      ((abs_add_le (remJ2 + rem6 + rem8) rem10).trans
                        (add_le_add
                          ((abs_add_le (remJ2 + rem6) rem8).trans
                            (add_le_add
                              ((abs_add_le remJ2 rem6).trans (add_le_add hremJ2_bound hrem6_d))
                              hrem8_d))
                          hrem10_d))
                      hrem12_d))
                  hrem14_d))
              hrem16_d))
          hrem18_d)
      have hsum_d20 := (abs_add_le (remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16 + rem18) rem20).trans
        (add_le_add hsum_d18 hrem20_d)
      have hsum_d := (abs_add_le (remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16 + rem18 + rem20) rem22).trans
        (add_le_add hsum_d20 hrem22_d)
      refine hsum_d.trans_eq ?_
      field_simp [ht_lo_pos.ne']; ring
    · have hble16 : Nat.ble (Nat.mul 16 T_GRID) tLoNum = false :=
        Bool.eq_false_iff.mpr fun h => h16 (Nat.ble_eq.mp h)
      rw [hble16]
      simp only [Bool.false_eq_true, ↓reduceIte, nat_add_def, Nat.cast_add,
        Nat.cast_zero, zero_div, add_zero]
      have hrem6_c : |rem6| ≤ (cdivNat cSixScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := by
        rw [hrem6_eq, abs_mul, ← hc6_toReal, abs_sInt_toReal]
        calc (cSixScaled.mag : ℝ) * |omega6 t - (omega6 t₀ + omega6Deriv t₀ * (t - t₀))|
          _ ≤ (cSixScaled.mag : ℝ) * ((1 / 4 : ℝ) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega6_taylor_first_sub_le t₀ t) (Nat.cast_nonneg _)
          _ = ((cSixScaled.mag : ℝ) / (4 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
          _ ≤ (cdivNat cSixScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := mul_le_mul_of_nonneg_right (div_le_cdivNat _ 4 (by omega)) (sq_nonneg _)
      have hrem8_c : |rem8| ≤ (cdivNat cEightScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := by
        rw [hrem8_eq, abs_mul, ← hc8_toReal, abs_sInt_toReal]
        calc (cEightScaled.mag : ℝ) * |omega8 t - (omega8 t₀ + omega8Deriv t₀ * (t - t₀))|
          _ ≤ (cEightScaled.mag : ℝ) * ((1 / 4 : ℝ) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega8_taylor_first_sub_le t₀ t) (Nat.cast_nonneg _)
          _ = ((cEightScaled.mag : ℝ) / (4 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
          _ ≤ (cdivNat cEightScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := mul_le_mul_of_nonneg_right (div_le_cdivNat _ 4 (by omega)) (sq_nonneg _)
      have hrem10_c : |rem10| ≤ (cdivNat cTenScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := by
        rw [hrem10_eq, abs_mul, ← hc10_toReal, abs_sInt_toReal]
        calc (cTenScaled.mag : ℝ) * |omega10 t - (omega10 t₀ + omega10Deriv t₀ * (t - t₀))|
          _ ≤ (cTenScaled.mag : ℝ) * ((1 / 4 : ℝ) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega10_taylor_first_sub_le t₀ t) (Nat.cast_nonneg _)
          _ = ((cTenScaled.mag : ℝ) / (4 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
          _ ≤ (cdivNat cTenScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := mul_le_mul_of_nonneg_right (div_le_cdivNat _ 4 (by omega)) (sq_nonneg _)
      have hrem12_c : |rem12| ≤ (cdivNat cTwelveScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := by
        rw [hrem12_eq, abs_mul, ← hc12_toReal, abs_sInt_toReal]
        calc (cTwelveScaled.mag : ℝ) * |omega12 t - (omega12 t₀ + omega12Deriv t₀ * (t - t₀))|
          _ ≤ (cTwelveScaled.mag : ℝ) * ((1 / 4 : ℝ) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega12_taylor_first_sub_le t₀ t) (Nat.cast_nonneg _)
          _ = ((cTwelveScaled.mag : ℝ) / (4 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
          _ ≤ (cdivNat cTwelveScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := mul_le_mul_of_nonneg_right (div_le_cdivNat _ 4 (by omega)) (sq_nonneg _)
      have hrem14_c : |rem14| ≤ (cdivNat cFourteenScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := by
        rw [hrem14_eq, abs_mul, ← hc14_toReal, abs_sInt_toReal]
        calc (cFourteenScaled.mag : ℝ) * |omega14 t - (omega14 t₀ + omega14Deriv t₀ * (t - t₀))|
          _ ≤ (cFourteenScaled.mag : ℝ) * ((1 / 4 : ℝ) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega14_taylor_first_sub_le t₀ t) (Nat.cast_nonneg _)
          _ = ((cFourteenScaled.mag : ℝ) / (4 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
          _ ≤ (cdivNat cFourteenScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := mul_le_mul_of_nonneg_right (div_le_cdivNat _ 4 (by omega)) (sq_nonneg _)
      have hrem16_c : |rem16| ≤ (cdivNat cSixteenScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := by
        rw [hrem16_eq, abs_mul, ← hc16_toReal, abs_sInt_toReal]
        calc (cSixteenScaled.mag : ℝ) * |omega16 t - (omega16 t₀ + omega16Deriv t₀ * (t - t₀))|
          _ ≤ (cSixteenScaled.mag : ℝ) * ((1 / 4 : ℝ) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega16_taylor_first_sub_le t₀ t) (Nat.cast_nonneg _)
          _ = ((cSixteenScaled.mag : ℝ) / (4 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
          _ ≤ (cdivNat cSixteenScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := mul_le_mul_of_nonneg_right (div_le_cdivNat _ 4 (by omega)) (sq_nonneg _)
      have hrem18_c : |rem18| ≤ (cdivNat cEighteenScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := by
        rw [hrem18_eq, abs_mul, ← hc18_toReal, abs_sInt_toReal]
        calc (cEighteenScaled.mag : ℝ) * |omega18 t - (omega18 t₀ + omega18Deriv t₀ * (t - t₀))|
          _ ≤ (cEighteenScaled.mag : ℝ) * ((1 / 4 : ℝ) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega18_taylor_first_sub_le t₀ t) (Nat.cast_nonneg _)
          _ = ((cEighteenScaled.mag : ℝ) / (4 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
          _ ≤ (cdivNat cEighteenScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := mul_le_mul_of_nonneg_right (div_le_cdivNat _ 4 (by omega)) (sq_nonneg _)
      have hrem20_c : |rem20| ≤ (cdivNat cTwentyScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := by
        rw [hrem20_eq, abs_mul, ← hc20_toReal, abs_sInt_toReal]
        calc (cTwentyScaled.mag : ℝ) * |omega20 t - (omega20 t₀ + omega20Deriv t₀ * (t - t₀))|
          _ ≤ (cTwentyScaled.mag : ℝ) * ((1 / 4 : ℝ) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega20_taylor_first_sub_le t₀ t) (Nat.cast_nonneg _)
          _ = ((cTwentyScaled.mag : ℝ) / (4 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
          _ ≤ (cdivNat cTwentyScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := mul_le_mul_of_nonneg_right (div_le_cdivNat _ 4 (by omega)) (sq_nonneg _)
      have hrem22_c : |rem22| ≤ (cdivNat cTwentyTwoScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := by
        rw [hrem22_eq, abs_mul, ← hc22_toReal, abs_sInt_toReal]
        calc (cTwentyTwoScaled.mag : ℝ) * |omega22 t - (omega22 t₀ + omega22Deriv t₀ * (t - t₀))|
          _ ≤ (cTwentyTwoScaled.mag : ℝ) * ((1 / 4 : ℝ) * (t - t₀) ^ 2) := mul_le_mul_of_nonneg_left (abs_omega22_taylor_first_sub_le t₀ t) (Nat.cast_nonneg _)
          _ = ((cTwentyTwoScaled.mag : ℝ) / (4 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
          _ ≤ (cdivNat cTwentyTwoScaled.mag 4 : ℝ) * (t - t₀) ^ 2 := mul_le_mul_of_nonneg_right (div_le_cdivNat _ 4 (by omega)) (sq_nonneg _)
      have hsum_c18 := (abs_add_le (remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16) rem18).trans
        (add_le_add
          ((abs_add_le (remJ2 + rem6 + rem8 + rem10 + rem12 + rem14) rem16).trans
            (add_le_add
              ((abs_add_le (remJ2 + rem6 + rem8 + rem10 + rem12) rem14).trans
                (add_le_add
                  ((abs_add_le (remJ2 + rem6 + rem8 + rem10) rem12).trans
                    (add_le_add
                      ((abs_add_le (remJ2 + rem6 + rem8) rem10).trans
                        (add_le_add
                          ((abs_add_le (remJ2 + rem6) rem8).trans
                            (add_le_add
                              ((abs_add_le remJ2 rem6).trans (add_le_add hremJ2_bound hrem6_c))
                              hrem8_c))
                          hrem10_c))
                      hrem12_c))
                  hrem14_c))
              hrem16_c))
          hrem18_c)
      have hsum_c20 := (abs_add_le (remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16 + rem18) rem20).trans
        (add_le_add hsum_c18 hrem20_c)
      have hsum_c := (abs_add_le (remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16 + rem18 + rem20) rem22).trans
        (add_le_add hsum_c20 hrem22_c)
      refine hsum_c.trans_eq ?_
      ring
  exact ⟨hrem4_bound, hremInit_bound⟩

/-- **Soundness of `checkMidpointAt24D` on `[(t0Num - hNum) / 65536, (t0Num + hNum) / 65536]`**. -/
theorem checkMidpointAt24D_sound {cert : GlobalCert24D}
    (hcert : checkGlobalCert24D cert = true) {t0Num hNum : Nat}
    (hmid : checkMidpointAt24D cert t0Num hNum = true)
    {t : ℝ} (ht_lo : ((t0Num : ℝ) - (hNum : ℝ)) / 65536 ≤ t)
    (ht_hi : t ≤ ((t0Num : ℝ) + (hNum : ℝ)) / 65536) :
    0 ≤ cert.toDualProfile t := by
  rcases checkGlobalCert24D_unpack hcert with
    ⟨_, htTail_max, hrads, _, _, _, _, _, _, _, herrG_le, herrL_le, _⟩
  unfold checkMidpointAt24D checkMidpointWith24D at hmid
  dsimp only at hmid
  by_cases hguard :
      (Nat.ble 1 hNum && Nat.ble (Nat.add T_HALF hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul (Nat.mul cert.sTail cert.sTail) T_GRID)) = true
  · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def, nat_mul_def] at hguard
    rcases hguard with ⟨⟨_, htLo_ge⟩, htHi_le⟩
    have hTG : T_GRID = 65536 := rfl
    have hTH : T_HALF = 32768 := rfl
    rw [hTH] at htLo_ge
    rw [hTG] at htHi_le
    set tLoNum : Nat := Nat.sub t0Num hNum
    have htLoHalf : 32768 ≤ tLoNum := by dsimp only [tLoNum]; simp only [nat_sub_def]; omega
    have ht0_max : t0Num ≤ T_TAIL_MAX_NUM := by
      unfold T_TAIL_MAX at htTail_max
      unfold T_TAIL_MAX_NUM
      omega
    have hu_sound : ∀ {ok_u : Bool} {j1_u j2_u om4_u om6_u om8_u om10_u om12_u om14_u om16_u om18_u om20_u om22_u : SInt},
        evalUnitBessel24D t0Num = (ok_u, j1_u, j2_u, om4_u, om6_u, om8_u, om10_u, om12_u, om14_u, om16_u, om18_u, om20_u, om22_u) →
        ok_u = true →
        |j1_u.toReal - (B_EVAL : ℝ) * besselJ 1 ((t0Num : ℝ) / 65536)| ≤ 84000 ∧
        |j2_u.toReal - (B_EVAL : ℝ) * besselJ 2 ((t0Num : ℝ) / 65536)| ≤ 448000 ∧
        |om4_u.toReal - (B_EVAL : ℝ) * omega4 ((t0Num : ℝ) / 65536)| ≤ 5440 ∧
        |om6_u.toReal - (B_EVAL : ℝ) * omega6 ((t0Num : ℝ) / 65536)| ≤ 2000 ∧
        |om8_u.toReal - (B_EVAL : ℝ) * omega8 ((t0Num : ℝ) / 65536)| ≤ 120 ∧
        |om10_u.toReal - (B_EVAL : ℝ) * omega10 ((t0Num : ℝ) / 65536)| ≤ 70 ∧
        |om12_u.toReal - (B_EVAL : ℝ) * omega12 ((t0Num : ℝ) / 65536)| ≤ 16 ∧
        |om14_u.toReal - (B_EVAL : ℝ) * omega14 ((t0Num : ℝ) / 65536)| ≤ 12 ∧
        |om16_u.toReal - (B_EVAL : ℝ) * omega16 ((t0Num : ℝ) / 65536)| ≤ 8 ∧
        |om18_u.toReal - (B_EVAL : ℝ) * omega18 ((t0Num : ℝ) / 65536)| ≤ 8 ∧
        |om20_u.toReal - (B_EVAL : ℝ) * omega20 ((t0Num : ℝ) / 65536)| ≤ 8 ∧
        |om22_u.toReal - (B_EVAL : ℝ) * omega22 ((t0Num : ℝ) / 65536)| ≤ 8 :=
      fun h hok => evalUnitBessel24D_sound ht0_max h hok
    generalize evalUnitBessel24D t0Num = uRes at hu_sound hmid
    rcases uRes with ⟨uOk, j1Val, j2Val, om4Val, om6Val, om8Val, om10Val, om12Val, om14Val, om16Val, om18Val, om20Val, om22Val⟩
    dsimp only at hmid
    by_cases huOk : uOk = true
    · simp only [huOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
      rcases hu_sound rfl huOk with
        ⟨hj1_err, hj2_err, hom4_err, hom6_err, hom8_err, hom10_err, hom12_err, hom14_err, hom16_err, hom18_err, hom20_err, hom22_err⟩
      set t₀ : ℝ := (t0Num : ℝ) / 65536
      set t_lo : ℝ := (tLoNum : ℝ) / 65536
      set h : ℝ := (hNum : ℝ) / 65536
      have ht_lo_eq : ((t0Num : ℝ) - (hNum : ℝ)) / 65536 = t_lo := by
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
        have : (32768 : ℝ) ≤ (tLoNum : ℝ) := by exact_mod_cast htLoHalf
        linarith
      have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ht_lo_pos ht0_lo
      have ht₀_le_max : t₀ ≤ 4096 := by
        dsimp only [t₀]
        have hcast : (t0Num : ℝ) ≤ 268435456 := by
          unfold T_TAIL_MAX_NUM at ht0_max
          exact_mod_cast ht0_max
        linarith
      have habs_dt : |t - t₀| ≤ h := by
        dsimp only [t₀, h]
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      rcases unitInit_err24D cert t0Num j1Val j2Val om4Val om6Val om8Val om10Val om12Val om14Val om16Val om18Val om20Val om22Val
        ht₀_pos ht₀_le_max hj1_err hj2_err hom4_err hom6_err hom8_err hom10_err hom12_err hom14_err hom16_err hom18_err hom20_err hom22_err with
        ⟨hgInit_err, hlInit_err⟩
      rcases unitTaylor_rem_bound24D cert t0Num tLoNum t htLoHalf ht_lo' ht0_lo with
        ⟨hrem4_bound, hremInit_bound⟩
      set sLo : Nat := Nat.sqrt (Nat.div tLoNum T_GRID)
      set cJ2Scaled : SInt := sMulNat cert.cBesselTwo 2
      set cFourScaled : SInt := sMulNat cert.cFour 2
      set cSixScaled : SInt := sMulNat cert.cSix 2
      set cEightScaled : SInt := sMulNat cert.cEight 2
      set cTenScaled : SInt := sMulNat cert.cTen 2
      set cTwelveScaled : SInt := sMulNat cert.cTwelve 2
      set cFourteenScaled : SInt := sMulNat cert.cFourteen 2
      set cSixteenScaled : SInt := sMulNat cert.cSixteen 2
      set cEighteenScaled : SInt := sMulNat cert.cEighteen 2
      set cTwentyScaled : SInt := sMulNat cert.cTwenty 2
      set cTwentyTwoScaled : SInt := sMulNat cert.cTwentyTwo 2
      set gInit : SInt :=
        sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
          (sAdd (sMul cJ2Scaled j2Val)
            (sAdd (sMul cFourScaled om4Val)
              (sAdd (sMul cSixScaled om6Val)
                (sAdd (sMul cEightScaled om8Val)
                  (sAdd (sMul cTenScaled om10Val)
                    (sAdd (sMul cTwelveScaled om12Val)
                      (sAdd (sMul cFourteenScaled om14Val)
                        (sAdd (sMul cSixteenScaled om16Val)
                          (sAdd (sMul cEighteenScaled om18Val)
                            (sAdd (sMul cTwentyScaled om20Val)
                                  (sMul cTwentyTwoScaled om22Val)))))))))))
      set tj1 : SInt := sTdivNat (sMulNat j1Val t0Num) T_GRID
      set lJ2 : SInt := sAdd tj1 (sNeg (sMulNat j2Val 2))
      set lInit : SInt :=
        sAdd (sMul cJ2Scaled lJ2)
          (sAdd (sMul (sNeg (sMulNat cFourScaled 2)) j2Val)
            (sAdd (sMul (sMulNat cSixScaled 4) (sAdd om4Val (sNeg om6Val)))
              (sAdd (sMul (sMulNat cEightScaled 6) (sAdd om6Val (sNeg om8Val)))
                (sAdd (sMul (sMulNat cTenScaled 8) (sAdd om8Val (sNeg om10Val)))
                  (sAdd (sMul (sMulNat cTwelveScaled 10) (sAdd om10Val (sNeg om12Val)))
                    (sAdd (sMul (sMulNat cFourteenScaled 12) (sAdd om12Val (sNeg om14Val)))
                      (sAdd (sMul (sMulNat cSixteenScaled 14) (sAdd om14Val (sNeg om16Val)))
                        (sAdd (sMul (sMulNat cEighteenScaled 16) (sAdd om16Val (sNeg om18Val)))
                          (sAdd (sMul (sMulNat cTwentyScaled 18) (sAdd om18Val (sNeg om20Val)))
                                (sMul (sMulNat cTwentyTwoScaled 20) (sAdd om20Val (sNeg om22Val))))))))))))
      set gBase0 : ℝ :=
        (cert.zZeroScaled : ℝ) +
        (2 * cert.cBesselTwo.toReal) * besselJ 2 t₀ +
        (2 * cert.cFour.toReal) * omega4 t₀ +
        (2 * cert.cSix.toReal) * omega6 t₀ +
        (2 * cert.cEight.toReal) * omega8 t₀ +
        (2 * cert.cTen.toReal) * omega10 t₀ +
        (2 * cert.cTwelve.toReal) * omega12 t₀ +
        (2 * cert.cFourteen.toReal) * omega14 t₀ +
        (2 * cert.cSixteen.toReal) * omega16 t₀ +
        (2 * cert.cEighteen.toReal) * omega18 t₀ +
        (2 * cert.cTwenty.toReal) * omega20 t₀ +
        (2 * cert.cTwentyTwo.toReal) * omega22 t₀
      set lBase0 : ℝ :=
        (2 * cert.cBesselTwo.toReal) * (t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) -
        2 * (2 * cert.cFour.toReal) * besselJ 2 t₀ +
        4 * (2 * cert.cSix.toReal) * (omega4 t₀ - omega6 t₀) +
        6 * (2 * cert.cEight.toReal) * (omega6 t₀ - omega8 t₀) +
        8 * (2 * cert.cTen.toReal) * (omega8 t₀ - omega10 t₀) +
        10 * (2 * cert.cTwelve.toReal) * (omega10 t₀ - omega12 t₀) +
        12 * (2 * cert.cFourteen.toReal) * (omega12 t₀ - omega14 t₀) +
        14 * (2 * cert.cSixteen.toReal) * (omega14 t₀ - omega16 t₀) +
        16 * (2 * cert.cEighteen.toReal) * (omega16 t₀ - omega18 t₀) +
        18 * (2 * cert.cTwenty.toReal) * (omega18 t₀ - omega20 t₀) +
        20 * (2 * cert.cTwentyTwo.toReal) * (omega20 t₀ - omega22 t₀)
      set j2Curv : Nat :=
        if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
          cdivNat (Nat.mul 5 cJ2Scaled.mag) (Nat.mul 8 sLo)
        else cdivNat cJ2Scaled.mag 2
      set om4Curv : Nat :=
        if Nat.ble (Nat.mul 4 T_GRID) tLoNum then
          cdivNat (Nat.mul (Nat.mul T_GRID cFourScaled.mag) (Nat.add tLoNum (Nat.mul 3 T_GRID)))
                  (Nat.mul sLo (Nat.mul tLoNum tLoNum))
        else cdivNat cFourScaled.mag 8
      set initConst : Nat :=
        Nat.add j2Curv
          (if Nat.ble (Nat.mul 16 T_GRID) tLoNum then 0
           else Nat.add (cdivNat cSixScaled.mag 4)
                  (Nat.add (cdivNat cEightScaled.mag 4)
                    (Nat.add (cdivNat cTenScaled.mag 4)
                      (Nat.add (cdivNat cTwelveScaled.mag 4)
                        (Nat.add (cdivNat cFourteenScaled.mag 4)
                          (Nat.add (cdivNat cSixteenScaled.mag 4)
                            (Nat.add (cdivNat cEighteenScaled.mag 4)
                              (Nat.add (cdivNat cTwentyScaled.mag 4)
                                       (cdivNat cTwentyTwoScaled.mag 4)))))))))
      set initDecay : Nat :=
        if Nat.ble (Nat.mul 16 T_GRID) tLoNum then
          Nat.add (Nat.mul 2 cSixScaled.mag)
            (Nat.add cEightScaled.mag
              (Nat.add cTenScaled.mag
                (Nat.add cTwelveScaled.mag
                  (Nat.add (Nat.mul 2 cFourteenScaled.mag)
                    (Nat.add (Nat.mul 2 cSixteenScaled.mag)
                      (Nat.add (Nat.mul 2 cEighteenScaled.mag)
                        (Nat.add (Nat.mul 2 cTwentyScaled.mag)
                                 (Nat.mul 3 cTwentyTwoScaled.mag))))))))
        else 0
      set remJ2 : ℝ := (2 * cert.cBesselTwo.toReal) *
        (besselJ 2 t - (besselJ 2 t₀ + ((t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) / t₀) * (t - t₀)))
      set rem4 : ℝ := (2 * cert.cFour.toReal) *
        (omega4 t - (omega4 t₀ + ((-2 * besselJ 2 t₀) / t₀) * (t - t₀)))
      set rem6 : ℝ := (2 * cert.cSix.toReal) *
        (omega6 t - (omega6 t₀ + (4 * (omega4 t₀ - omega6 t₀) / t₀) * (t - t₀)))
      set rem8 : ℝ := (2 * cert.cEight.toReal) *
        (omega8 t - (omega8 t₀ + (6 * (omega6 t₀ - omega8 t₀) / t₀) * (t - t₀)))
      set rem10 : ℝ := (2 * cert.cTen.toReal) *
        (omega10 t - (omega10 t₀ + (8 * (omega8 t₀ - omega10 t₀) / t₀) * (t - t₀)))
      set rem12 : ℝ := (2 * cert.cTwelve.toReal) *
        (omega12 t - (omega12 t₀ + (10 * (omega10 t₀ - omega12 t₀) / t₀) * (t - t₀)))
      set rem14 : ℝ := (2 * cert.cFourteen.toReal) *
        (omega14 t - (omega14 t₀ + (12 * (omega12 t₀ - omega14 t₀) / t₀) * (t - t₀)))
      set rem16 : ℝ := (2 * cert.cSixteen.toReal) *
        (omega16 t - (omega16 t₀ + (14 * (omega14 t₀ - omega16 t₀) / t₀) * (t - t₀)))
      set rem18 : ℝ := (2 * cert.cEighteen.toReal) *
        (omega18 t - (omega18 t₀ + (16 * (omega16 t₀ - omega18 t₀) / t₀) * (t - t₀)))
      set rem20 : ℝ := (2 * cert.cTwenty.toReal) *
        (omega20 t - (omega20 t₀ + (18 * (omega18 t₀ - omega20 t₀) / t₀) * (t - t₀)))
      set rem22 : ℝ := (2 * cert.cTwentyTwo.toReal) *
        (omega22 t - (omega22 t₀ + (20 * (omega20 t₀ - omega22 t₀) / t₀) * (t - t₀)))
      have hacc := accumRadiiMidpoint24D_induct ht0_max htLoHalf ht_lo' ht0_lo
        cert.rads gInit lInit initConst initDecay gBase0 lBase0
        (448000 * (cJ2Scaled.mag : ℝ) + 5440 * (cFourScaled.mag : ℝ) +
          2000 * (cSixScaled.mag : ℝ) + 120 * (cEightScaled.mag : ℝ) +
          70 * (cTenScaled.mag : ℝ) + 16 * (cTwelveScaled.mag : ℝ) +
          12 * (cFourteenScaled.mag : ℝ) + 8 * (cSixteenScaled.mag : ℝ) +
          8 * (cEighteenScaled.mag : ℝ) + 8 * (cTwentyScaled.mag : ℝ) + 8 * (cTwentyTwoScaled.mag : ℝ))
        (345600000 * (cJ2Scaled.mag : ℝ) + 896000 * (cFourScaled.mag : ℝ) +
          29760 * (cSixScaled.mag : ℝ) + 12720 * (cEightScaled.mag : ℝ) +
          1520 * (cTenScaled.mag : ℝ) + 860 * (cTwelveScaled.mag : ℝ) +
          336 * (cFourteenScaled.mag : ℝ) + 280 * (cSixteenScaled.mag : ℝ) +
          256 * (cEighteenScaled.mag : ℝ) + 288 * (cTwentyScaled.mag : ℝ) + 320 * (cTwentyTwoScaled.mag : ℝ))
        (remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16 + rem18 + rem20 + rem22)
        hrads hgInit_err hlInit_err hremInit_bound
      dsimp only at hacc
      generalize accumRadiiMidpoint24D t0Num tLoNum cert.rads gInit lInit initConst initDecay =
        accRes at hacc hmid
      rcases accRes with ⟨radsOk, gApp, lApp, constCurv, decayCurv⟩
      dsimp only at hmid
      by_cases hrad_guard : (!radsOk || gApp.neg) = true
      · rw [hrad_guard] at hmid; simp at hmid
      · have hrad_gf : (!radsOk || gApp.neg) = false := Bool.eq_false_iff.mpr hrad_guard
        rw [hrad_gf] at hmid
        simp only [Bool.false_eq_true, ↓reduceIte] at hmid
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hrad_gf
        rcases hrad_gf with ⟨hradsOk, hgNeg_false⟩
        rcases hacc hradsOk with ⟨hgApp_err, hlApp_err, hremAll_bound⟩
        have hg_ident :
            gBase0 + (cert.rads.map fun r => r.alpha.toReal * omega24 (radToReal r * t₀)).sum =
              cert.scaledRadial t₀ := rfl
        have hl_ident :
            lBase0 + (cert.rads.map fun r =>
              22 * r.alpha.toReal * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀))).sum =
              cert.scaledRadialSlope t₀ := rfl
        rw [hg_ident] at hgApp_err
        rw [hl_ident] at hlApp_err
        have hgErr_cert : |gApp.toReal - (B_EVAL : ℝ) * cert.scaledRadial t₀| ≤ (cert.errG : ℝ) :=
          hgApp_err.trans (by exact_mod_cast herrG_le)
        have hlErr_cert : |lApp.toReal - (B_EVAL : ℝ) * cert.scaledRadialSlope t₀| ≤ (cert.errL : ℝ) :=
          hlApp_err.trans (by exact_mod_cast herrL_le)
        set mEff : Nat := Nat.add om4Curv
          (Nat.add constCurv
            (cdivNat (Nat.mul (Nat.mul T_GRID T_GRID) decayCurv) (Nat.mul tLoNum tLoNum)))
        have hsum_split :
            (cert.rads.map fun r => r.alpha.toReal * omega24 (radToReal r * t)).sum -
              ((cert.rads.map fun r => r.alpha.toReal * omega24 (radToReal r * t₀)).sum +
                ((cert.rads.map fun r =>
                  22 * r.alpha.toReal * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀))).sum /
                  t₀) * (t - t₀)) =
            (cert.rads.map fun r =>
              r.alpha.toReal *
                (omega24 (radToReal r * t) -
                  (omega24 (radToReal r * t₀) +
                    (22 * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)) / t₀) *
                      (t - t₀)))).sum := by
          induction cert.rads with
          | nil => simp
          | cons r rest ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [add_div, add_mul]
            have hterm :
                (22 * r.alpha.toReal * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)) / t₀) *
                  (t - t₀) =
                r.alpha.toReal *
                  ((22 * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)) / t₀) * (t - t₀)) := by
              ring
            linarith [ih, hterm]
        have hG_taylor_id :
            cert.scaledRadial t -
              (cert.scaledRadial t₀ + (cert.scaledRadialSlope t₀ / t₀) * (t - t₀)) =
            rem4 + ((remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16 + rem18 + rem20 + rem22) + (cert.rads.map fun r =>
              r.alpha.toReal *
                (omega24 (radToReal r * t) -
                  (omega24 (radToReal r * t₀) +
                    (22 * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)) / t₀) *
                      (t - t₀)))).sum) := by
          unfold GlobalCert24D.scaledRadial GlobalCert24D.scaledRadialSlope
          dsimp only [remJ2, rem4, rem6, rem8, rem10, rem12, rem14, rem16, rem18, rem20, rem22]
          have hlin :
              (((2 * cert.cBesselTwo.toReal) * (t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) -
                2 * (2 * cert.cFour.toReal) * besselJ 2 t₀ +
                4 * (2 * cert.cSix.toReal) * (omega4 t₀ - omega6 t₀) +
                6 * (2 * cert.cEight.toReal) * (omega6 t₀ - omega8 t₀) +
                8 * (2 * cert.cTen.toReal) * (omega8 t₀ - omega10 t₀) +
                10 * (2 * cert.cTwelve.toReal) * (omega10 t₀ - omega12 t₀) +
                12 * (2 * cert.cFourteen.toReal) * (omega12 t₀ - omega14 t₀) +
                14 * (2 * cert.cSixteen.toReal) * (omega14 t₀ - omega16 t₀) +
                16 * (2 * cert.cEighteen.toReal) * (omega16 t₀ - omega18 t₀) +
                18 * (2 * cert.cTwenty.toReal) * (omega18 t₀ - omega20 t₀) +
                20 * (2 * cert.cTwentyTwo.toReal) * (omega20 t₀ - omega22 t₀) +
                (cert.rads.map fun r =>
                  22 * r.alpha.toReal * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀))).sum) /
                t₀) * (t - t₀) =
              (2 * cert.cBesselTwo.toReal) * (((t₀ * besselJ 1 t₀ - 2 * besselJ 2 t₀) / t₀) * (t - t₀)) +
              (2 * cert.cFour.toReal) * (((-2 * besselJ 2 t₀) / t₀) * (t - t₀)) +
              (2 * cert.cSix.toReal) * ((4 * (omega4 t₀ - omega6 t₀) / t₀) * (t - t₀)) +
              (2 * cert.cEight.toReal) * ((6 * (omega6 t₀ - omega8 t₀) / t₀) * (t - t₀)) +
              (2 * cert.cTen.toReal) * ((8 * (omega8 t₀ - omega10 t₀) / t₀) * (t - t₀)) +
              (2 * cert.cTwelve.toReal) * ((10 * (omega10 t₀ - omega12 t₀) / t₀) * (t - t₀)) +
              (2 * cert.cFourteen.toReal) * ((12 * (omega12 t₀ - omega14 t₀) / t₀) * (t - t₀)) +
              (2 * cert.cSixteen.toReal) * ((14 * (omega14 t₀ - omega16 t₀) / t₀) * (t - t₀)) +
              (2 * cert.cEighteen.toReal) * ((16 * (omega16 t₀ - omega18 t₀) / t₀) * (t - t₀)) +
              (2 * cert.cTwenty.toReal) * ((18 * (omega18 t₀ - omega20 t₀) / t₀) * (t - t₀)) +
              (2 * cert.cTwentyTwo.toReal) * ((20 * (omega20 t₀ - omega22 t₀) / t₀) * (t - t₀)) +
              ((cert.rads.map fun r =>
                22 * r.alpha.toReal * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀))).sum /
                t₀) * (t - t₀) := by
            ring
          rw [hlin]
          linarith [hsum_split]
        have hmEff_ge :
            (om4Curv : ℝ) + ((constCurv : ℝ) + (decayCurv : ℝ) / t_lo ^ 2) ≤ (mEff : ℝ) := by
          dsimp only [mEff]
          simp only [nat_add_def, nat_mul_def, Nat.cast_add]
          have htLoNum_pos : (0 : ℝ) < (tLoNum : ℝ) := by
            have : 1 ≤ tLoNum := by omega
            exact_mod_cast (Nat.succ_le_iff.mp this)
          have hdec_eq : (decayCurv : ℝ) / t_lo ^ 2 =
              (((T_GRID * T_GRID) * decayCurv : Nat) : ℝ) / ((tLoNum * tLoNum : Nat) : ℝ) := by
            dsimp only [t_lo]; unfold T_GRID; push_cast; field_simp [htLoNum_pos.ne']; ring
          rw [hdec_eq]
          have hcdiv := div_le_cdivNat ((T_GRID * T_GRID) * decayCurv) (tLoNum * tLoNum)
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
          calc |rem4 + ((remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16 + rem18 + rem20 + rem22) + (cert.rads.map fun r =>
                  r.alpha.toReal *
                    (omega24 (radToReal r * t) -
                      (omega24 (radToReal r * t₀) +
                        (22 * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)) / t₀) *
                          (t - t₀)))).sum)|
            _ ≤ |rem4| + |(remJ2 + rem6 + rem8 + rem10 + rem12 + rem14 + rem16 + rem18 + rem20 + rem22) + (cert.rads.map fun r =>
                  r.alpha.toReal *
                    (omega24 (radToReal r * t) -
                      (omega24 (radToReal r * t₀) +
                        (22 * (omega22 (radToReal r * t₀) - omega24 (radToReal r * t₀)) / t₀) *
                          (t - t₀)))).sum| := abs_add_le _ _
            _ ≤ (om4Curv : ℝ) * (t - t₀) ^ 2 +
                  ((constCurv : ℝ) + (decayCurv : ℝ) / t_lo ^ 2) * (t - t₀) ^ 2 :=
                add_le_add hrem4_bound hremAll_bound
            _ = ((om4Curv : ℝ) + ((constCurv : ℝ) + (decayCurv : ℝ) / t_lo ^ 2)) * (t - t₀) ^ 2 := by
                ring
            _ ≤ (mEff : ℝ) * (t - t₀) ^ 2 :=
                mul_le_mul_of_nonneg_right hmEff_ge (sq_nonneg _)
            _ ≤ (mEff : ℝ) * h ^ 2 :=
                mul_le_mul_of_nonneg_left hdt_sq (Nat.cast_nonneg _)
        simp only [Nat.ble_eq, nat_add_def, nat_mul_def] at hmid
        have hmidR :
            (t0Num : ℝ) * (cert.errG : ℝ) +
              ((hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) +
                (cdivNat ((((B_EVAL * t0Num) * mEff) * hNum) * hNum) (T_GRID * T_GRID) : ℝ)) ≤
            (t0Num : ℝ) * (gApp.mag : ℝ) := by
          exact_mod_cast hmid
        have hgApp_pos_eq : gApp.toReal = (gApp.mag : ℝ) := by
          unfold SInt.toReal; simp [hgNeg_false]
        have hg_lo : (gApp.mag : ℝ) - (cert.errG : ℝ) ≤ (B_EVAL : ℝ) * cert.scaledRadial t₀ := by
          have := (abs_le.mp hgErr_cert).2
          linarith [hgApp_pos_eq]
        have hl_abs : |(B_EVAL : ℝ) * cert.scaledRadialSlope t₀| ≤ (lApp.mag : ℝ) + (cert.errL : ℝ) := by
          have htri : |(B_EVAL : ℝ) * cert.scaledRadialSlope t₀| ≤
              |lApp.toReal| + |(B_EVAL : ℝ) * cert.scaledRadialSlope t₀ - lApp.toReal| := by
            have := abs_add_le lApp.toReal ((B_EVAL : ℝ) * cert.scaledRadialSlope t₀ - lApp.toReal)
            simpa using this
          rw [abs_sInt_toReal, abs_sub_comm] at htri
          linarith [hlErr_cert]
        have hBEVAL_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
        have ht0Num_pos : (0 : ℝ) < (t0Num : ℝ) := by
          have : 1 ≤ t0Num := by omega
          exact_mod_cast (Nat.succ_le_iff.mp this)
        have hquad_le :
            (t0Num : ℝ) * ((B_EVAL : ℝ) * ((mEff : ℝ) * h ^ 2)) ≤
              (cdivNat ((((B_EVAL * t0Num) * mEff) * hNum) * hNum) (T_GRID * T_GRID) : ℝ) := by
          have hid_q :
              (t0Num : ℝ) * ((B_EVAL : ℝ) * ((mEff : ℝ) * h ^ 2)) =
              (((((B_EVAL * t0Num) * mEff) * hNum) * hNum : Nat) : ℝ) /
                ((T_GRID * T_GRID : Nat) : ℝ) := by
            dsimp only [h]; unfold T_GRID; push_cast; ring
          rw [hid_q]
          exact div_le_cdivNat _ _ (by unfold T_GRID; omega)
        have hlin_abs :
            |(t0Num : ℝ) * ((B_EVAL : ℝ) * ((cert.scaledRadialSlope t₀ / t₀) * (t - t₀)))| ≤
              (hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) := by
          have hid_l :
              (t0Num : ℝ) * ((B_EVAL : ℝ) * ((cert.scaledRadialSlope t₀ / t₀) * (t - t₀))) =
              ((B_EVAL : ℝ) * cert.scaledRadialSlope t₀) * (65536 * (t - t₀)) := by
            dsimp only [t₀]; field_simp [ht0Num_pos.ne']
          rw [hid_l, abs_mul ((B_EVAL : ℝ) * cert.scaledRadialSlope t₀), abs_mul (65536 : ℝ),
            abs_of_pos (by norm_num : (0 : ℝ) < 65536)]
          have hgrid : 65536 * |t - t₀| ≤ (hNum : ℝ) := by dsimp only [h] at habs_dt; linarith
          calc |(B_EVAL : ℝ) * cert.scaledRadialSlope t₀| * (65536 * |t - t₀|)
            _ ≤ ((lApp.mag : ℝ) + (cert.errL : ℝ)) * (hNum : ℝ) :=
                mul_le_mul hl_abs hgrid (by positivity) (by positivity)
            _ = (hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) := mul_comm _ _
        have hprod_nn : 0 ≤ (t0Num : ℝ) * ((B_EVAL : ℝ) * cert.scaledRadial t) := by
          have htay_lo := (abs_le.mp hG_taylor_err).1
          have hmul_tay := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htay_lo hBEVAL_pos.le) ht0Num_pos.le
          have hmul_g0 := mul_le_mul_of_nonneg_left hg_lo ht0Num_pos.le
          have hlin_lo := (abs_le.mp hlin_abs).1
          linarith
        have hsc_nn : 0 ≤ cert.scaledRadial t :=
          nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hprod_nn ht0Num_pos) hBEVAL_pos
        rw [scaledRadial_eq_mul_toDualProfile hcert t] at hsc_nn
        exact nonneg_of_mul_nonneg_right hsc_nn (by unfold W2_DEN; positivity)
    · have huFalse : uOk = false := Bool.eq_false_iff.mpr huOk
      simp [huFalse] at hmid
  · have hgf :
        (Nat.ble 1 hNum && Nat.ble (Nat.add T_HALF hNum) t0Num &&
         Nat.ble (Nat.add t0Num hNum) (Nat.mul (Nat.mul cert.sTail cert.sTail) T_GRID)) = false :=
      Bool.eq_false_iff.mpr hguard
    rw [hgf] at hmid
    simp at hmid

/-- **Soundness of `checkBandChain24D` on `[cur / 65536, targetEnd / 65536)`**. -/
theorem checkBandChain24D_sound {cert : GlobalCert24D}
    (hcert : checkGlobalCert24D cert = true) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      checkBandChain24D cert cur targetEnd hs = true →
      ∀ {t : ℝ}, (cur : ℝ) / 65536 ≤ t → t < (targetEnd : ℝ) / 65536 →
        0 ≤ cert.toDualProfile t := by
  intro cur targetEnd hs
  induction hs generalizing cur with
  | nil =>
    intro hchain t hlo hhi
    unfold checkBandChain24D at hchain
    simp only [nat_beq_def, beq_iff_eq] at hchain
    subst hchain
    linarith
  | cons h rest ih =>
    intro hchain t hlo hhi
    unfold checkBandChain24D at hchain
    simp only [Bool.and_eq_true, nat_add_def, nat_mul_def] at hchain
    rcases hchain with ⟨⟨_, hmid⟩, hrest⟩
    rcases le_or_gt t (((cur + 2 * h : Nat) : ℝ) / 65536) with hle | hgt
    · refine checkMidpointAt24D_sound hcert hmid ?_ ?_
      · push_cast; linarith
      · push_cast at hle ⊢; linarith
    · exact ih (cur + 2 * h) hrest hgt.le hhi

/-- Compositional interval gluing for contiguous verified bands `[a / 65536, b / 65536)` and
`[b / 65536, c / 65536)`. -/
theorem glue_band_nonneg {P : ℝ → Prop} {a b c : Nat}
    (hFirst : ∀ {t : ℝ}, (a : ℝ) / 65536 ≤ t → t < (b : ℝ) / 65536 → P t)
    (hSecond : ∀ {t : ℝ}, (b : ℝ) / 65536 ≤ t → t < (c : ℝ) / 65536 → P t) :
    ∀ {t : ℝ}, (a : ℝ) / 65536 ≤ t → t < (c : ℝ) / 65536 → P t := by
  intro t ha hc
  rcases lt_or_ge t ((b : ℝ) / 65536) with htb | htb
  · exact hFirst ha htb
  · exact hSecond htb hc

/-- **Master Covered-Interval Certificate Soundness Theorem in `ℝ²⁴`**:
Given `checkGlobalCert24D cert = true` and certified nonnegativity of `cert.toDualProfile` across
`[32768 / 65536, (cert.sTail² * 65536) / 65536)`, the dual profile satisfies `1 ≤ cert.toDualProfile 0`
and `0 ≤ cert.toDualProfile t` for all `t > 0`, yielding the unconditional supreme density bound
`unitDistanceSupremeDensity ≤ cert.bBoundNum / W_DEN`. -/
theorem unitDistanceSupremeDensity_le_of_covered {cert : GlobalCert24D}
    (hg : checkGlobalCert24D cert = true)
    (hmid : ∀ {t : ℝ}, (32768 : ℝ) / 65536 ≤ t →
      t < (((cert.sTail * cert.sTail) * 65536 : Nat) : ℝ) / 65536 →
      0 ≤ cert.toDualProfile t) :
    unitDistanceSupremeDensity ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by
  have hB_nn : 0 ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by unfold W_DEN; positivity
  refine unitDistanceSupremeDensity_le_of_dualProfile hB_nn
    (cert.cTwentyFour.toReal / (W_DEN : ℝ))
    (cert.cTwentyTwo.toReal / (W_DEN : ℝ))
    (cert.cTwenty.toReal / (W_DEN : ℝ))
    (cert.cEighteen.toReal / (W_DEN : ℝ))
    (cert.cSixteen.toReal / (W_DEN : ℝ))
    (cert.cFourteen.toReal / (W_DEN : ℝ))
    (cert.cTwelve.toReal / (W_DEN : ℝ))
    (cert.cTen.toReal / (W_DEN : ℝ))
    (cert.cEight.toReal / (W_DEN : ℝ))
    (cert.cSix.toReal / (W_DEN : ℝ))
    (cert.cFour.toReal / (W_DEN : ℝ))
    (cert.cBesselTwo.toReal / (W_DEN : ℝ))
    (cert.cuts.map toPlanarCut24D)
    (toDualProfile_zero_ge_one hg) ?_
  intro t ht
  change 0 ≤ cert.toDualProfile t
  rcases le_or_gt t (1 / 2) with htHalf | ht_gtHalf
  · exact toDualProfile_nonneg_near_origin hg ht htHalf
  · rcases lt_or_ge t ((cert.sTail * cert.sTail : Nat) : ℝ) with ht_lt_tail | ht_ge_tail
    · refine hmid (by linarith) ?_
      push_cast at ht_lt_tail ⊢; linarith
    · exact toDualProfile_nonneg_tail hg ht_ge_tail

/-- **Measurable Set Upper Density Companion Bound in `ℝ²⁴`**:
For any null-measurable unit-distance-avoiding set `A ⊆ ℝ²⁴`,
`upperCubeDensity A ≤ cert.bBoundNum / W_DEN`. -/
theorem upperCubeDensity_le_of_covered {cert : GlobalCert24D}
    (hg : checkGlobalCert24D cert = true)
    (hmid : ∀ {t : ℝ}, (32768 : ℝ) / 65536 ≤ t →
      t < (((cert.sTail * cert.sTail) * 65536 : Nat) : ℝ) / 65536 →
      0 ≤ cert.toDualProfile t)
    {A : Set Space24} (hA_meas : MeasureTheory.NullMeasurableSet A MeasureTheory.volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by
  have hB_nn : 0 ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by unfold W_DEN; positivity
  refine upperCubeDensity_le_of_dualProfile hB_nn
    (cert.cTwentyFour.toReal / (W_DEN : ℝ))
    (cert.cTwentyTwo.toReal / (W_DEN : ℝ))
    (cert.cTwenty.toReal / (W_DEN : ℝ))
    (cert.cEighteen.toReal / (W_DEN : ℝ))
    (cert.cSixteen.toReal / (W_DEN : ℝ))
    (cert.cFourteen.toReal / (W_DEN : ℝ))
    (cert.cTwelve.toReal / (W_DEN : ℝ))
    (cert.cTen.toReal / (W_DEN : ℝ))
    (cert.cEight.toReal / (W_DEN : ℝ))
    (cert.cSix.toReal / (W_DEN : ℝ))
    (cert.cFour.toReal / (W_DEN : ℝ))
    (cert.cBesselTwo.toReal / (W_DEN : ℝ))
    (cert.cuts.map toPlanarCut24D)
    (toDualProfile_zero_ge_one hg) ?_ hA_meas hA_avoid
  intro t ht
  change 0 ≤ cert.toDualProfile t
  rcases le_or_gt t (1 / 2) with htHalf | ht_gtHalf
  · exact toDualProfile_nonneg_near_origin hg ht htHalf
  · rcases lt_or_ge t ((cert.sTail * cert.sTail : Nat) : ℝ) with ht_lt_tail | ht_ge_tail
    · refine hmid (by linarith) ?_
      push_cast at ht_lt_tail ⊢; linarith
    · exact toDualProfile_nonneg_tail hg ht_ge_tail

end

end TruthMines.UnitDistanceDensity24D
