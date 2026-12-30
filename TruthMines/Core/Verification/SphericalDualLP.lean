module

public import TruthMines.Core.Verification.SphericalBesselChecker
public import TruthMines.Core.Geometry.TorusSpectralDual
public import TruthMines.Core.Verification.BesselIntervalSoundness
public import TruthMines.Core.Verification.TrigHornerSoundness
public import TruthMines.Core.Verification.KernelFixedPoint

/-!
# Dimension-Generic Spherical Radial Dual LP & Planar Hypermetric Cut Soundness

Real-analytic soundness infrastructure bridging the zero-Mathlib `RationalRadius` and
`RawPlanarCut` verifiers in `TruthMines.Core.Verification.SphericalBesselChecker` to
`TruthMines.Core.Geometry.TorusSpectralDual.PlanarHypermetricCut` for any radial Fourier kernel
`ω : ℝ → ℝ`:

1. **Rational radius table soundness**: `radToReal`, `radValueAt`, `checkRationalRadius_unpack`,
   `checkRationalRadius_bounds`, `sumAlpha_toReal`.
2. **Exact integer-grid planar hypermetric cut soundness & multiplier aggregation**: `ptAt`, `bAt`,
   `toPlanarCut`, `aggregatedRadii_eq_unit_sub_planarCuts`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.SphericalDualLP

open TruthMines.Core.Verification.SphericalBesselChecker
open TruthMines.Core.Geometry.TorusSpectralDual (PlanarHypermetricCut)
open TruthMines.Core.Verification.BesselIntervalSoundness (listNthNat_zero)
open TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

/-! ### 1. Rational Radius Table & Planar Cut Embedding -/

/-- Real value `rNum / rDen` of a rational radius record. -/
abbrev radToReal (r : RationalRadius) : ℝ :=
  (r.rNum : ℝ) / (r.rDen : ℝ)

/-- Radius lookup at index `idx` (`0` for `idx = 0`, `rads[idx - 1]` for `idx ≥ 1`). -/
def radValueAt (rads : List RationalRadius) (idx : Nat) : ℝ :=
  if idx = 0 then 0
  else match rads[idx - 1]? with
    | some r => radToReal r
    | none => 0

/-- Planar coordinate `i` of a `RawPlanarCut` in `ℝ × ℝ`. -/
def ptAt (c : RawPlanarCut) (i : Nat) : ℝ × ℝ :=
  let p := c.pts.getD i (sZero, sZero)
  (p.1.toReal / (c.coordDen : ℝ), p.2.toReal / (c.coordDen : ℝ))

/-- Hypermetric weight `i` of a `RawPlanarCut` in `ℤ`. -/
def bAt (c : RawPlanarCut) (i : Nat) : ℤ :=
  (c.bs.getD i sZero).toInt

/-- Real-analytic `TorusSpectralDual.PlanarHypermetricCut` corresponding to `c : RawPlanarCut`. -/
def toPlanarCut (c : RawPlanarCut) : PlanarHypermetricCut where
  arity := c.arity
  pts := fun i => ptAt c i.val
  b := fun i => bAt c i.val
  weight := (c.weightNum : ℝ) / (W_DEN : ℝ)
  weight_nonneg := by unfold W_DEN; positivity

theorem checkRationalRadius_unpack {r : RationalRadius} (h : checkRationalRadius r = true) :
    1 ≤ r.rNum ∧ 1 ≤ r.rDen ∧ 1 ≤ r.rHi ∧
    r.rHi * r.rDen ≤ B_HI * r.rNum ∧ B_HI * r.rNum ≤ (r.rHi + 1) * r.rDen := by
  unfold checkRationalRadius at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_mul_def, nat_add_def] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem checkRationalRadius_bounds {r : RationalRadius} (h : checkRationalRadius r = true) :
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

/-- Euclidean distance between two `SInt × SInt` grid points scaled by `1 / coordDen`. -/
private def ptPairDist (coordDen : Nat) (pi pj : SInt × SInt) : ℝ :=
  Real.sqrt
    ((pj.1.toReal / (coordDen : ℝ) - pi.1.toReal / (coordDen : ℝ)) ^ 2 +
     (pj.2.toReal / (coordDen : ℝ) - pi.2.toReal / (coordDen : ℝ)) ^ 2)

private theorem checkCutPairDist_sound {coordDen : Nat} (hcd : 1 ≤ coordDen)
    (pi pj : SInt × SInt) (rIdx : Nat) {rads : List RationalRadius}
    (hrads : checkAllRadii rads = true)
    (h : checkCutPairDist coordDen pi pj rIdx rads = true) :
    rIdx < rads.length + 1 ∧ ptPairDist coordDen pi pj = radValueAt rads rIdx := by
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
    unfold ptPairDist radValueAt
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
      unfold ptPairDist radValueAt radToReal
      rw [hsum_sq, hsq_eq, Real.sqrt_sq hr_nn]; simp [hr0, hget]

/-! ### 2. Planar Cut Response & Multiplier Aggregation Identities -/

private theorem cutRowSum_weighted_sum (ω : ℝ → ℝ) (weightNum i coordDen : Nat) (hcd : 1 ≤ coordDen)
    (bi : SInt) (pi : SInt × SInt) {rads : List RationalRadius}
    (hrads : checkAllRadii rads = true) (t : ℝ) :
    ∀ (j : Nat) (pList : List (SInt × SInt)) (bList : List SInt) (rList : List Nat),
      pList.length = bList.length →
      checkCutRowGeom coordDen pi rads pList rList = true →
      (∑ idx ∈ Finset.range (rads.length + 1),
        (cutRowSum weightNum i bi idx j bList rList).toReal *
          ω (radValueAt rads idx * t)) =
      -(weightNum : ℝ) *
        ∑ k ∈ Finset.range bList.length,
          (twoCoeffSInt i (j + k) bi (bList.getD k sZero)).toReal *
            ω (ptPairDist coordDen pi (pList.getD k (sZero, sZero)) * t) := by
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
        obtain ⟨hrIdx_lt, hdist_eq⟩ := checkCutPairDist_sound hcd pi pj rIdx hrads hgeom.1
        have hlen' : pRest.length = bRest.length := by simpa using hlen
        have hstep : ∀ idx : Nat,
            (cutRowSum weightNum i bi idx j (bj :: bRest) (rIdx :: idxRest)).toReal *
              ω (radValueAt rads idx * t) =
            (if rIdx = idx then
              -((twoCoeffSInt i j bi bj).toReal * (weightNum : ℝ)) *
                ω (radValueAt rads idx * t)
             else 0) +
            (cutRowSum weightNum i bi idx (j + 1) bRest idxRest).toReal *
              ω (radValueAt rads idx * t) := by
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
                ω (ptPairDist coordDen pi (pRest.getD k (sZero, sZero)) * t)) =
            (∑ k ∈ Finset.range bRest.length,
              (twoCoeffSInt i (j + 1 + k) bi (bRest.getD k sZero)).toReal *
                ω (ptPairDist coordDen pi (pRest.getD k (sZero, sZero)) * t)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show j + (k + 1) = j + 1 + k by omega]
        rw [hshift, hdist_eq]
        ring

private theorem cutMatSum_weighted_sum (ω : ℝ → ℝ) (weightNum coordDen : Nat) (hcd : 1 ≤ coordDen)
    (allPts : List (SInt × SInt)) (allBs : List SInt) (hall : allPts.length = allBs.length)
    {rads : List RationalRadius} (hrads : checkAllRadii rads = true) (t : ℝ) :
    ∀ (i : Nat) (pOuter : List (SInt × SInt)) (bOuter : List SInt) (mList : List (List Nat)),
      pOuter.length = bOuter.length →
      checkCutMatGeom coordDen allPts rads pOuter mList = true →
      (∑ idx ∈ Finset.range (rads.length + 1),
        (cutMatSum weightNum allBs idx i bOuter mList).toReal *
          ω (radValueAt rads idx * t)) =
      -(weightNum : ℝ) *
        ∑ r ∈ Finset.range bOuter.length,
          ∑ k ∈ Finset.range allBs.length,
            (twoCoeffSInt (i + r) k (bOuter.getD r sZero) (allBs.getD k sZero)).toReal *
              ω (ptPairDist coordDen (pOuter.getD r (sZero, sZero))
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
              ω (radValueAt rads idx * t) =
            (cutRowSum weightNum i bi idx 0 allBs row).toReal *
              ω (radValueAt rads idx * t) +
            (cutMatSum weightNum allBs idx (i + 1) bRest mRest).toReal *
              ω (radValueAt rads idx * t) := by
          intro idx
          dsimp only [cutMatSum]
          simp only [sAdd_toReal, nat_add_def]
          ring
        simp_rw [hstep]
        rw [Finset.sum_add_distrib,
          cutRowSum_weighted_sum ω weightNum i coordDen hcd bi pi hrads t 0 allPts allBs row hall hgeom.1,
          ih (i + 1) bRest mRest hlen' hgeom.2]
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.zero_add]
        have hshift :
            (∑ r ∈ Finset.range bRest.length,
              ∑ k ∈ Finset.range allBs.length,
                (twoCoeffSInt (i + (r + 1)) k (bRest.getD r sZero) (allBs.getD k sZero)).toReal *
                  ω (ptPairDist coordDen (pRest.getD r (sZero, sZero))
                    (allPts.getD k (sZero, sZero)) * t)) =
            (∑ r ∈ Finset.range bRest.length,
              ∑ k ∈ Finset.range allBs.length,
                (twoCoeffSInt (i + 1 + r) k (bRest.getD r sZero) (allBs.getD k sZero)).toReal *
                  ω (ptPairDist coordDen (pRest.getD r (sZero, sZero))
                    (allPts.getD k (sZero, sZero)) * t)) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
          rw [show i + (r + 1) = i + 1 + r by omega]
        rw [hshift]
        ring

private theorem listLenNat_eq {α : Type} (xs : List α) (acc : Nat) :
    listLenNat xs acc = xs.length + acc := by
  induction xs generalizing acc with
  | nil => simp [listLenNat]
  | cons _ rest ih =>
    simp only [listLenNat, ih, List.length_cons, nat_add_def]
    omega

/-- Dimension-generic weighted sum identity for a single `RawPlanarCut` and any kernel `ω`. -/
private theorem singlePlanarCut_weighted_sum (ω : ℝ → ℝ) {rads : List RationalRadius}
    (hrads : checkAllRadii rads = true) {c : RawPlanarCut}
    (hc : checkSinglePlanarCut rads c = true) (t : ℝ) :
    (∑ idx ∈ Finset.range (rads.length + 1),
      (cutMatSum c.weightNum c.bs idx 0 c.bs c.distIdxMat).toReal *
        ω (radValueAt rads idx * t)) =
    -(W2_DEN : ℝ) * ((toPlanarCut c).weight * (toPlanarCut c).responseOf ω t) := by
  unfold checkSinglePlanarCut at hc
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_beq_def, beq_iff_eq, listLenNat_eq,
    Nat.add_zero] at hc
  rcases hc with ⟨⟨⟨⟨hcd, hpts_len⟩, hbs_len⟩, _⟩, hgeom⟩
  have hall : c.pts.length = c.bs.length := hpts_len.trans hbs_len.symm
  rw [cutMatSum_weighted_sum ω c.weightNum c.coordDen hcd c.pts c.bs hall hrads t
        0 c.pts c.bs c.distIdxMat hall hgeom]
  simp only [Nat.zero_add]
  have hresp :
      2 * (toPlanarCut c).responseOf ω t =
        ∑ r ∈ Finset.range c.bs.length,
          ∑ k ∈ Finset.range c.bs.length,
            (twoCoeffSInt r k (c.bs.getD r sZero) (c.bs.getD k sZero)).toReal *
              ω (ptPairDist c.coordDen (c.pts.getD r (sZero, sZero))
                (c.pts.getD k (sZero, sZero)) * t) := by
    have hterm : ∀ (i j : Fin c.arity),
        2 * ((toPlanarCut c).coeff i j * ω ((toPlanarCut c).pairDist i j * t)) =
        (twoCoeffSInt i.val j.val (c.bs.getD i.val sZero) (c.bs.getD j.val sZero)).toReal *
          ω (ptPairDist c.coordDen (c.pts.getD i.val (sZero, sZero))
            (c.pts.getD j.val (sZero, sZero)) * t) := by
      intro i j
      have hpd : (toPlanarCut c).pairDist i j =
          ptPairDist c.coordDen (c.pts.getD i.val (sZero, sZero))
            (c.pts.getD j.val (sZero, sZero)) := rfl
      have hcf : 2 * (toPlanarCut c).coeff i j =
          (twoCoeffSInt i.val j.val (c.bs.getD i.val sZero) (c.bs.getD j.val sZero)).toReal := by
        unfold PlanarHypermetricCut.coeff twoCoeffSInt toPlanarCut bAt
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
        2 * (∑ j : Fin c.arity, (toPlanarCut c).coeff i j *
            ω ((toPlanarCut c).pairDist i j * t)) =
        ∑ k ∈ Finset.range c.arity,
          (twoCoeffSInt i.val k (c.bs.getD i.val sZero) (c.bs.getD k sZero)).toReal *
            ω (ptPairDist c.coordDen (c.pts.getD i.val (sZero, sZero))
              (c.pts.getD k (sZero, sZero)) * t) := by
      intro i
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => hterm i j
    rw [hbs_len]
    unfold PlanarHypermetricCut.responseOf
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => hinner i
  rw [← hresp]
  unfold toPlanarCut W2_DEN W_DEN
  push_cast
  ring

/-- Dimension-generic weighted sum identity over all planar cuts `cuts` and any kernel `ω`. -/
private theorem allCutsSumAt_weighted_sum (ω : ℝ → ℝ) {rads : List RationalRadius}
    (hrads : checkAllRadii rads = true) {cuts : List RawPlanarCut}
    (hcuts : checkAllPlanarCuts rads cuts = true) (t : ℝ) :
    (∑ idx ∈ Finset.range (rads.length + 1),
      (allCutsSumAt idx cuts).toReal * ω (radValueAt rads idx * t)) =
    -(W2_DEN : ℝ) * ((cuts.map fun c => (toPlanarCut c).weight * (toPlanarCut c).responseOf ω t).sum) := by
  induction cuts with
  | nil => simp [allCutsSumAt]
  | cons c rest ih =>
    unfold checkAllPlanarCuts at hcuts
    rw [Bool.and_eq_true] at hcuts
    have hstep : ∀ idx : Nat,
        (allCutsSumAt idx (c :: rest)).toReal * ω (radValueAt rads idx * t) =
        (cutMatSum c.weightNum c.bs idx 0 c.bs c.distIdxMat).toReal *
          ω (radValueAt rads idx * t) +
        (allCutsSumAt idx rest).toReal * ω (radValueAt rads idx * t) := by
      intro idx; dsimp only [allCutsSumAt]; rw [sAdd_toReal]; ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, singlePlanarCut_weighted_sum ω hrads hcuts.1 t, ih hcuts.2]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- Default unit-radius placeholder record for `List.getD` indexing. -/
private def defaultRadius : RationalRadius := ⟨1, 1, 1, sZero⟩

/-- Dimension-generic radius-table aggregation identity (`checkRadiiAggregation`). -/
private theorem checkRadiiAggregation_sum_eq (ω : ℝ → ℝ) (cdScaled : SInt) (cuts : List RawPlanarCut) (t : ℝ) :
    ∀ (startIdx : Nat) (rs : List RationalRadius),
      checkAllRadii rs = true →
      checkRadiiAggregation cdScaled cuts startIdx rs = true →
      (rs.map fun r => r.alpha.toReal * ω (radToReal r * t)).sum =
        (countUnitRadii rs : ℝ) * (cdScaled.toReal * ω t) +
        ∑ k ∈ Finset.range rs.length,
          (allCutsSumAt (startIdx + k + 1) cuts).toReal *
            ω (radToReal (rs.getD k defaultRadius) * t) := by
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
            ω (radToReal (rest.getD k defaultRadius) * t)) =
        (∑ k ∈ Finset.range rest.length,
          (allCutsSumAt (startIdx + (k + 1) + 1) cuts).toReal *
            ω (radToReal (rest.getD k defaultRadius) * t)) := by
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

/-- Master dimension-generic radial multiplier aggregation identity for any normalized kernel
`ω : ℝ → ℝ` (`ω 0 = 1`), bridging `checkRadiiAggregation` and `checkAllPlanarCuts` to the sum of
`PlanarHypermetricCut.responseOf ω` responses. -/
theorem aggregatedRadii_eq_unit_sub_planarCuts (ω : ℝ → ℝ) (hω0 : ω 0 = 1)
    (cdScaled : SInt) {rads : List RationalRadius} {cuts : List RawPlanarCut}
    (hrads : checkAllRadii rads = true) (hunit : countUnitRadii rads = 1)
    (hcuts : checkAllPlanarCuts rads cuts = true)
    (hagg : checkRadiiAggregation cdScaled cuts 0 rads = true) (t : ℝ) :
    (rads.map fun r => r.alpha.toReal * ω (radToReal r * t)).sum =
      cdScaled.toReal * ω t - (allCutsSumAt 0 cuts).toReal -
      (W2_DEN : ℝ) *
        ((cuts.map fun c => (toPlanarCut c).weight * (toPlanarCut c).responseOf ω t).sum) := by
  have hrad_sum := checkRadiiAggregation_sum_eq ω cdScaled cuts t 0 rads hrads hagg
  rw [hunit, Nat.cast_one, one_mul] at hrad_sum
  simp only [Nat.zero_add] at hrad_sum
  have hall_sum := allCutsSumAt_weighted_sum ω hrads hcuts t
  have hr0_val : radValueAt rads 0 = 0 := rfl
  rw [Finset.sum_range_succ', hr0_val, zero_mul, hω0, mul_one] at hall_sum
  have hmatch :
      (∑ k ∈ Finset.range rads.length,
        (allCutsSumAt (k + 1) cuts).toReal * ω (radValueAt rads (k + 1) * t)) =
      (∑ k ∈ Finset.range rads.length,
        (allCutsSumAt (k + 1) cuts).toReal *
          ω (radToReal (rads.getD k defaultRadius) * t)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < rads.length := Finset.mem_range.mp hk
    have hrad_val : radValueAt rads (k + 1) = radToReal (rads.getD k defaultRadius) := by
      unfold radValueAt
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
    rw [hrad_val]
  rw [hmatch] at hall_sum
  linarith only [hrad_sum, hall_sum]

/-- Exact real evaluation of `sumAlpha rs`. -/
theorem sumAlpha_toReal (rs : List RationalRadius) :
    (sumAlpha rs).toReal = (rs.map fun r => r.alpha.toReal).sum := by
  induction rs with
  | nil => simp [sumAlpha]
  | cons r rest ih => simp [sumAlpha, sAdd_toReal, ih]

end

end TruthMines.Core.Verification.SphericalDualLP

end
