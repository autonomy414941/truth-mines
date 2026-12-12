import TruthMines.UnitDistanceDensity11D.SpectralDual
import TruthMines.UnitDistanceDensity11D.TrigHornerSoundness

/-!
# Soundness of `checkGlobalCert11D` and `checkBandChain` for the 11D Spectral Dual Profile

Bridges the pure-`Nat`/`Bool` certificate verifiers in `IntervalChecker.lean` to the real-analytic
`PlanarHypermetricCut` and `dualProfile` structures in `SpectralDual.lean`:

1. Exact correspondence between each `RawPlanarCut` certified by `checkSinglePlanarCut` and its
   `PlanarHypermetricCut`, verifying rational pairwise distances `(dx² + dy²) * rDen² = coordDen² * rNum²`.
2. Exact multiplier aggregation expressing `W2_DEN * cert.toDualProfile t` as `cert.scaledRadial t`.
3. Zero-frequency bound `1 ≤ cert.toDualProfile 0`, near-origin positivity on `(0, 1]`, asymptotic
   tail positivity on `[cert.tTail, ∞)` (combining `|Ω₁₁| ≤ 1` and `abs_omega11_le_tail`), and
   midpoint 2nd-order Taylor interval positivity across every verified `checkBandChain` using the
   minimum `mEff = minNat mDecay cert.mQuadUb` of global and scale-invariant `1 / t_lo²` curvature.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity11D

noncomputable section

/-! ### List Indexing and `SInt` / Real Interpretation Helpers -/

theorem listLenNat_eq {α : Type} (xs : List α) (acc : Nat) :
    listLenNat xs acc = xs.length + acc := by
  induction xs generalizing acc with
  | nil => simp [listLenNat]
  | cons _ rest ih =>
    simp only [listLenNat, ih, List.length_cons, nat_add_def]
    omega

theorem listNthNat_eq_getElem? {α : Type} (xs : List α) (cur target : Nat) (hle : cur ≤ target) :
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

theorem listNthNat_zero {α : Type} (xs : List α) (i : Nat) :
    listNthNat xs 0 i = xs[i]? := by
  simpa using listNthNat_eq_getElem? xs 0 i (Nat.zero_le i)

/-- Real value `rNum / rDen` of a rational radius record. -/
def RationalRadius.toReal (r : RationalRadius) : ℝ :=
  (r.rNum : ℝ) / (r.rDen : ℝ)

def defaultRadius : RationalRadius := ⟨1, 1, 1, sZero⟩

/-- Radius lookup at index `idx` (`0` for `idx = 0`, `rads[idx - 1].toReal` for `idx ≥ 1`). -/
def radValueAt (rads : List RationalRadius) (idx : Nat) : ℝ :=
  if idx = 0 then 0
  else match rads[idx - 1]? with
    | some r => r.toReal
    | none => 0

/-- Planar coordinate `i` of a `RawPlanarCut` in `ℝ × ℝ`. -/
def RawPlanarCut.ptAt (c : RawPlanarCut) (i : Nat) : ℝ × ℝ :=
  let p := c.pts.getD i (sZero, sZero)
  (p.1.toReal / (c.coordDen : ℝ), p.2.toReal / (c.coordDen : ℝ))

/-- Hypermetric weight `i` of a `RawPlanarCut` in `ℤ`. -/
def RawPlanarCut.bAt (c : RawPlanarCut) (i : Nat) : ℤ :=
  (c.bs.getD i sZero).toInt

/-- Real-analytic `PlanarHypermetricCut` corresponding to `c : RawPlanarCut`. -/
def RawPlanarCut.toPlanarCut (c : RawPlanarCut) : PlanarHypermetricCut where
  arity := c.arity
  pts := fun i => c.ptAt i.val
  b := fun i => c.bAt i.val
  weight := (c.weightNum : ℝ) / (W_DEN : ℝ)
  weight_nonneg := by unfold W_DEN; positivity

/-- Dual spectral profile `H(t)` associated to `cert : GlobalCert11D`. -/
def GlobalCert11D.toDualProfile (cert : GlobalCert11D) (t : ℝ) : ℝ :=
  dualProfile
    ((cert.bBoundNum : ℝ) / (W_DEN : ℝ))
    (cert.c11.toReal / (W_DEN : ℝ))
    (cert.c9.toReal / (W_DEN : ℝ))
    (cert.c7.toReal / (W_DEN : ℝ))
    (cert.c5.toReal / (W_DEN : ℝ))
    (cert.c3.toReal / (W_DEN : ℝ))
    0
    (cert.cuts.map RawPlanarCut.toPlanarCut)
    t

/-- Exact `W2_DEN`-scaled aggregated radial expression `G(t) = W2_DEN * H(t)`. -/
def GlobalCert11D.scaledRadial (cert : GlobalCert11D) (t : ℝ) : ℝ :=
  (cert.z0_2 : ℝ) +
  (2 * cert.c3.toReal) * Real.sinc t +
  (2 * cert.c5.toReal) * omega5 t +
  (2 * cert.c7.toReal) * omega7 t +
  (2 * cert.c9.toReal) * omega9 t +
  (cert.rads.map fun r => r.alpha.toReal * omega11 (r.toReal * t)).sum

/-- Scaled radial slope `L(t₀) = t₀ * G'(t₀)`. -/
def GlobalCert11D.scaledRadialSlope (cert : GlobalCert11D) (t₀ : ℝ) : ℝ :=
  (2 * cert.c3.toReal) * (Real.cos t₀ - Real.sinc t₀) +
  3 * (2 * cert.c5.toReal) * (Real.sinc t₀ - omega5 t₀) +
  5 * (2 * cert.c7.toReal) * (omega5 t₀ - omega7 t₀) +
  7 * (2 * cert.c9.toReal) * (omega7 t₀ - omega9 t₀) +
  (cert.rads.map fun r => 9 * r.alpha.toReal * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀))).sum

/-! ### Radius Table and Planar Cut Geometry Soundness -/

theorem checkRationalRadius_unpack {r : RationalRadius} (h : checkRationalRadius r = true) :
    1 ≤ r.rNum ∧ 1 ≤ r.rDen ∧ 1 ≤ r.rHi ∧
    r.rHi * r.rDen ≤ B_HI * r.rNum ∧ B_HI * r.rNum ≤ (r.rHi + 1) * r.rDen := by
  unfold checkRationalRadius at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_mul_def, nat_add_def] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem checkAllRadii11D_getElem? {rads : List RationalRadius}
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

def ptPairDist (coordDen : Nat) (pi pj : SInt × SInt) : ℝ :=
  Real.sqrt
    ((pj.1.toReal / (coordDen : ℝ) - pi.1.toReal / (coordDen : ℝ)) ^ 2 +
     (pj.2.toReal / (coordDen : ℝ) - pi.2.toReal / (coordDen : ℝ)) ^ 2)

theorem checkCutPairDist_sound {coordDen : Nat} (hcd : 1 ≤ coordDen)
    (pi pj : SInt × SInt) (rIdx : Nat) {rads : List RationalRadius}
    (hrads : checkAllRadii11D rads = true)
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
  have hcdR : (0 : ℝ) < (coordDen : ℝ) := by exact_mod_cast hcd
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
      have hr_ok := checkRationalRadius_unpack (checkAllRadii11D_getElem? hrads hget)
      have hrDenR : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast hr_ok.2.1
      have hr_nn : 0 ≤ (r.rNum : ℝ) / (r.rDen : ℝ) := by positivity
      have hcast : (sqd : ℝ) * ((r.rDen : ℝ) * (r.rDen : ℝ)) =
          ((coordDen : ℝ) * (coordDen : ℝ)) * ((r.rNum : ℝ) * (r.rNum : ℝ)) := by
        exact_mod_cast h
      have hsq_eq : (sqd : ℝ) / (coordDen : ℝ) ^ 2 = ((r.rNum : ℝ) / (r.rDen : ℝ)) ^ 2 := by
        field_simp [hcdR.ne', hrDenR.ne']
        linarith only [hcast]
      refine ⟨by omega, ?_⟩
      unfold ptPairDist radValueAt RationalRadius.toReal
      rw [hsum_sq, hsq_eq, Real.sqrt_sq hr_nn]; simp [hr0, hget]

/-! ### Exact Radial Aggregation Identity (`cert.scaledRadial t = W2_DEN * cert.toDualProfile t`) -/

private theorem cutRowSum_weighted_sum (weightNum i coordDen : Nat) (hcd : 1 ≤ coordDen)
    (bi : SInt) (pi : SInt × SInt) {rads : List RationalRadius}
    (hrads : checkAllRadii11D rads = true) (t : ℝ) :
    ∀ (j : Nat) (pList : List (SInt × SInt)) (bList : List SInt) (rList : List Nat),
      pList.length = bList.length →
      checkCutRowGeom coordDen pi rads pList rList = true →
      (∑ idx ∈ Finset.range (rads.length + 1),
        (cutRowSum weightNum i bi idx j bList rList).toReal *
          omega11 (radValueAt rads idx * t)) =
      -(weightNum : ℝ) *
        ∑ k ∈ Finset.range bList.length,
          (twoCoeffSInt i (j + k) bi (bList.getD k sZero)).toReal *
            omega11 (ptPairDist coordDen pi (pList.getD k (sZero, sZero)) * t) := by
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
              omega11 (radValueAt rads idx * t) =
            (if rIdx = idx then
              -((twoCoeffSInt i j bi bj).toReal * (weightNum : ℝ)) *
                omega11 (radValueAt rads idx * t)
             else 0) +
            (cutRowSum weightNum i bi idx (j + 1) bRest idxRest).toReal *
              omega11 (radValueAt rads idx * t) := by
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
                omega11 (ptPairDist coordDen pi (pRest.getD k (sZero, sZero)) * t)) =
            (∑ k ∈ Finset.range bRest.length,
              (twoCoeffSInt i (j + 1 + k) bi (bRest.getD k sZero)).toReal *
                omega11 (ptPairDist coordDen pi (pRest.getD k (sZero, sZero)) * t)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show j + (k + 1) = j + 1 + k by omega]
        rw [hshift, hdist_eq]
        ring

private theorem cutMatSum_weighted_sum (weightNum coordDen : Nat) (hcd : 1 ≤ coordDen)
    (allPts : List (SInt × SInt)) (allBs : List SInt) (hall : allPts.length = allBs.length)
    {rads : List RationalRadius} (hrads : checkAllRadii11D rads = true) (t : ℝ) :
    ∀ (i : Nat) (pOuter : List (SInt × SInt)) (bOuter : List SInt) (mList : List (List Nat)),
      pOuter.length = bOuter.length →
      checkCutMatGeom coordDen allPts rads pOuter mList = true →
      (∑ idx ∈ Finset.range (rads.length + 1),
        (cutMatSum weightNum allBs idx i bOuter mList).toReal *
          omega11 (radValueAt rads idx * t)) =
      -(weightNum : ℝ) *
        ∑ r ∈ Finset.range bOuter.length,
          ∑ k ∈ Finset.range allBs.length,
            (twoCoeffSInt (i + r) k (bOuter.getD r sZero) (allBs.getD k sZero)).toReal *
              omega11 (ptPairDist coordDen (pOuter.getD r (sZero, sZero))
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
              omega11 (radValueAt rads idx * t) =
            (cutRowSum weightNum i bi idx 0 allBs row).toReal *
              omega11 (radValueAt rads idx * t) +
            (cutMatSum weightNum allBs idx (i + 1) bRest mRest).toReal *
              omega11 (radValueAt rads idx * t) := by
          intro idx
          dsimp only [cutMatSum]
          simp only [sAdd_toReal, nat_add_def]
          ring
        simp_rw [hstep]
        rw [Finset.sum_add_distrib,
          cutRowSum_weighted_sum weightNum i coordDen hcd bi pi hrads t 0 allPts allBs row hall hgeom.1,
          ih (i + 1) bRest mRest hlen' hgeom.2]
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.zero_add]
        have hshift :
            (∑ r ∈ Finset.range bRest.length,
              ∑ k ∈ Finset.range allBs.length,
                (twoCoeffSInt (i + (r + 1)) k (bRest.getD r sZero) (allBs.getD k sZero)).toReal *
                  omega11 (ptPairDist coordDen (pRest.getD r (sZero, sZero))
                    (allPts.getD k (sZero, sZero)) * t)) =
            (∑ r ∈ Finset.range bRest.length,
              ∑ k ∈ Finset.range allBs.length,
                (twoCoeffSInt (i + 1 + r) k (bRest.getD r sZero) (allBs.getD k sZero)).toReal *
                  omega11 (ptPairDist coordDen (pRest.getD r (sZero, sZero))
                    (allPts.getD k (sZero, sZero)) * t)) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
          rw [show i + (r + 1) = i + 1 + r by omega]
        rw [hshift]
        ring

theorem singlePlanarCut_weighted_sum {rads : List RationalRadius}
    (hrads : checkAllRadii11D rads = true) {c : RawPlanarCut}
    (hc : checkSinglePlanarCut rads c = true) (t : ℝ) :
    (∑ idx ∈ Finset.range (rads.length + 1),
      (cutMatSum c.weightNum c.bs idx 0 c.bs c.distIdxMat).toReal *
        omega11 (radValueAt rads idx * t)) =
    -(W2_DEN : ℝ) * (c.toPlanarCut.weight * c.toPlanarCut.response t) := by
  unfold checkSinglePlanarCut at hc
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_beq_def, beq_iff_eq, listLenNat_eq,
    Nat.add_zero] at hc
  rcases hc with ⟨⟨⟨⟨hcd, hpts_len⟩, hbs_len⟩, _⟩, hgeom⟩
  have hall : c.pts.length = c.bs.length := hpts_len.trans hbs_len.symm
  rw [cutMatSum_weighted_sum c.weightNum c.coordDen hcd c.pts c.bs hall hrads t
        0 c.pts c.bs c.distIdxMat hall hgeom]
  simp only [Nat.zero_add]
  have hresp :
      2 * c.toPlanarCut.response t =
        ∑ r ∈ Finset.range c.bs.length,
          ∑ k ∈ Finset.range c.bs.length,
            (twoCoeffSInt r k (c.bs.getD r sZero) (c.bs.getD k sZero)).toReal *
              omega11 (ptPairDist c.coordDen (c.pts.getD r (sZero, sZero))
                (c.pts.getD k (sZero, sZero)) * t) := by
    have hterm : ∀ (i j : Fin c.arity),
        2 * (c.toPlanarCut.coeff i j * omega11 (c.toPlanarCut.pairDist i j * t)) =
        (twoCoeffSInt i.val j.val (c.bs.getD i.val sZero) (c.bs.getD j.val sZero)).toReal *
          omega11 (ptPairDist c.coordDen (c.pts.getD i.val (sZero, sZero))
            (c.pts.getD j.val (sZero, sZero)) * t) := by
      intro i j
      have hpd : c.toPlanarCut.pairDist i j =
          ptPairDist c.coordDen (c.pts.getD i.val (sZero, sZero))
            (c.pts.getD j.val (sZero, sZero)) := rfl
      have hcf : 2 * c.toPlanarCut.coeff i j =
          (twoCoeffSInt i.val j.val (c.bs.getD i.val sZero) (c.bs.getD j.val sZero)).toReal := by
        unfold PlanarHypermetricCut.coeff twoCoeffSInt RawPlanarCut.toPlanarCut RawPlanarCut.bAt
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
        2 * (∑ j : Fin c.arity, c.toPlanarCut.coeff i j * omega11 (c.toPlanarCut.pairDist i j * t)) =
        ∑ k ∈ Finset.range c.arity,
          (twoCoeffSInt i.val k (c.bs.getD i.val sZero) (c.bs.getD k sZero)).toReal *
            omega11 (ptPairDist c.coordDen (c.pts.getD i.val (sZero, sZero))
              (c.pts.getD k (sZero, sZero)) * t) := by
      intro i
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => hterm i j
    rw [hbs_len]
    unfold PlanarHypermetricCut.response
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => hinner i
  rw [← hresp]
  unfold RawPlanarCut.toPlanarCut W2_DEN W_DEN
  push_cast
  ring

theorem allCutsSumAt_weighted_sum {rads : List RationalRadius}
    (hrads : checkAllRadii11D rads = true) {cuts : List RawPlanarCut}
    (hcuts : checkAllPlanarCuts rads cuts = true) (t : ℝ) :
    (∑ idx ∈ Finset.range (rads.length + 1),
      (allCutsSumAt idx cuts).toReal * omega11 (radValueAt rads idx * t)) =
    -(W2_DEN : ℝ) * ((cuts.map fun c => c.toPlanarCut.weight * c.toPlanarCut.response t).sum) := by
  induction cuts with
  | nil => simp [allCutsSumAt]
  | cons c rest ih =>
    unfold checkAllPlanarCuts at hcuts
    rw [Bool.and_eq_true] at hcuts
    have hstep : ∀ idx : Nat,
        (allCutsSumAt idx (c :: rest)).toReal * omega11 (radValueAt rads idx * t) =
        (cutMatSum c.weightNum c.bs idx 0 c.bs c.distIdxMat).toReal *
          omega11 (radValueAt rads idx * t) +
        (allCutsSumAt idx rest).toReal * omega11 (radValueAt rads idx * t) := by
      intro idx; dsimp only [allCutsSumAt]; rw [sAdd_toReal]; ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, singlePlanarCut_weighted_sum hrads hcuts.1 t, ih hcuts.2]
    simp only [List.map_cons, List.sum_cons]
    ring

private theorem checkRadiiAggregation_sum_eq (c11_2 : SInt) (cuts : List RawPlanarCut) (t : ℝ) :
    ∀ (startIdx : Nat) (rs : List RationalRadius),
      checkAllRadii11D rs = true →
      checkRadiiAggregation c11_2 cuts startIdx rs = true →
      (rs.map fun r => r.alpha.toReal * omega11 (r.toReal * t)).sum =
        (countUnitRadii11D rs : ℝ) * (c11_2.toReal * omega11 t) +
        ∑ k ∈ Finset.range rs.length,
          (allCutsSumAt (startIdx + k + 1) cuts).toReal *
            omega11 ((rs.getD k defaultRadius).toReal * t) := by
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
            omega11 ((rest.getD k defaultRadius).toReal * t)) =
        (∑ k ∈ Finset.range rest.length,
          (allCutsSumAt (startIdx + (k + 1) + 1) cuts).toReal *
            omega11 ((rest.getD k defaultRadius).toReal * t)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show startIdx + 1 + k + 1 = startIdx + (k + 1) + 1 by omega]
    rw [hshift]
    dsimp only [countUnitRadii11D]
    by_cases hunit : r.rNum = r.rDen
    · have hr_one : r.toReal = 1 := by
        unfold RationalRadius.toReal
        rw [hunit]
        have hrDen_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast hr_ok.2.1
        exact div_self hrDen_pos.ne'
      simp only [nat_beq_def, hunit, beq_self_eq_true, ↓reduceIte, nat_add_def, Nat.cast_add,
        Nat.cast_one, hr_one, one_mul]
      ring
    · have hbeq : (r.rNum == r.rDen) = false := beq_false_of_ne hunit
      simp only [nat_beq_def, hbeq, Bool.false_eq_true, ↓reduceIte, nat_add_def, Nat.zero_add,
        sZero_toReal]
      ring

theorem checkGlobalCert11D_unpack {cert : GlobalCert11D} (h : checkGlobalCert11D cert = true) :
    1 ≤ cert.tTail ∧ cert.tTail ≤ T_TAIL_MAX ∧
    checkAllRadii11D cert.rads = true ∧ countUnitRadii11D cert.rads = 1 ∧
    checkAllPlanarCuts cert.rads cert.cuts = true ∧
    (2 * (cert.bBoundNum : ℝ)) + (allCutsSumAt 0 cert.cuts).toReal = (cert.z0_2 : ℝ) ∧
    checkRadiiAggregation (sMulNat cert.c11 2) cert.cuts 0 cert.rads = true ∧
    (W2_DEN : ℝ) ≤ (sAdd (sOfNat cert.z0_2)
      (sAdd (sMulNat cert.c3 2)
        (sAdd (sMulNat cert.c5 2)
          (sAdd (sMulNat cert.c7 2)
            (sAdd (sMulNat cert.c9 2) (sumAlpha cert.rads)))))).toReal ∧
    calcMQuadUb (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag
      (sMulNat cert.c7 2).mag (sMulNat cert.c9 2).mag cert.rads ≤ cert.mQuadUb ∧
    cert.mQuadUb ≤ W2_DEN ∧
    15 * (sMulNat cert.c5 2).mag + 45 * (sMulNat cert.c7 2).mag +
      91 * (sMulNat cert.c9 2).mag + 153 * sumAlphaMag cert.rads ≤ cert.mDecayC2 ∧
    6 * (sMulNat cert.c3 2).mag + 290 * (sMulNat cert.c5 2).mag +
      90 * (sMulNat cert.c7 2).mag + 20 * (sMulNat cert.c9 2).mag +
      45 * sumAlphaMag cert.rads ≤ cert.errG ∧
    11 * (sMulNat cert.c3 2).mag + 888 * (sMulNat cert.c5 2).mag +
      1900 * (sMulNat cert.c7 2).mag + 770 * (sMulNat cert.c9 2).mag +
      585 * sumAlphaMag cert.rads ≤ cert.errL ∧
    calcTailUb (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag
      (sMulNat cert.c7 2).mag (sMulNat cert.c9 2).mag cert.tTail cert.rads ≤ cert.z0_2 := by
  unfold checkGlobalCert11D at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_beq_def, beq_iff_eq, and_assoc] at h
  rcases h with ⟨ht1, ht2, hr1, hr2, hcuts, hz0, hagg, hh0, hq1, hq2, hdec, heg, hel, htail⟩
  have hz0_eq := sEq_sound hz0
  simp only [sAdd_toReal, sOfNat_toReal, nat_mul_def, Nat.cast_mul, Nat.cast_ofNat] at hz0_eq
  have hh0_le := sGeNat_sound hh0
  simp only [nat_add_def, nat_mul_def] at hdec heg hel
  exact ⟨ht1, ht2, hr1, hr2, hcuts, hz0_eq, hagg, hh0_le, hq1, hq2,
    by omega, by omega, by omega, htail⟩

/-- **Exact Scaled Radial Profile Formula**:
Whenever `checkGlobalCert11D cert = true`, `cert.scaledRadial t = W2_DEN * cert.toDualProfile t`
for every `t : ℝ`. -/
theorem scaledRadial_eq_mul_toDualProfile {cert : GlobalCert11D}
    (h : checkGlobalCert11D cert = true) (t : ℝ) :
    cert.scaledRadial t = (W2_DEN : ℝ) * cert.toDualProfile t := by
  rcases checkGlobalCert11D_unpack h with
    ⟨_, _, hrads, hunit1, hcuts, hz0_eq, hagg, _, _, _, _, _, _, _⟩
  have hrad_sum := checkRadiiAggregation_sum_eq (sMulNat cert.c11 2) cert.cuts t 0 cert.rads hrads hagg
  rw [hunit1, Nat.cast_one, one_mul, sMulNat_toReal] at hrad_sum
  simp only [Nat.zero_add, Nat.cast_ofNat] at hrad_sum
  have hall_sum := allCutsSumAt_weighted_sum hrads hcuts t
  have hr0_val : radValueAt cert.rads 0 = 0 := rfl
  rw [Finset.sum_range_succ', hr0_val, zero_mul, omega11_zero, mul_one] at hall_sum
  have hmatch :
      (∑ k ∈ Finset.range cert.rads.length,
        (allCutsSumAt (k + 1) cert.cuts).toReal * omega11 (radValueAt cert.rads (k + 1) * t)) =
      (∑ k ∈ Finset.range cert.rads.length,
        (allCutsSumAt (k + 1) cert.cuts).toReal *
          omega11 ((cert.rads.getD k defaultRadius).toReal * t)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < cert.rads.length := Finset.mem_range.mp hk
    have hrad_val : radValueAt cert.rads (k + 1) = (cert.rads.getD k defaultRadius).toReal := by
      unfold radValueAt
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
    rw [hrad_val]
  rw [hmatch] at hall_sum
  unfold GlobalCert11D.scaledRadial GlobalCert11D.toDualProfile dualProfile
  rw [hrad_sum]
  have hmap : (cert.cuts.map RawPlanarCut.toPlanarCut).map
      (fun C => C.weight * C.response t) =
      cert.cuts.map (fun c => c.toPlanarCut.weight * c.toPlanarCut.response t) := by
    rw [List.map_map]; rfl
  rw [hmap]
  unfold W2_DEN at hall_sum
  unfold W2_DEN W_DEN
  push_cast at hall_sum ⊢
  linarith only [hz0_eq, hall_sum]

/-! ### Zero-Frequency, Near-Origin `(0, 1]`, and Asymptotic Tail `[tTail, ∞)` Soundness -/

private theorem sumAlpha_toReal (rs : List RationalRadius) :
    (sumAlpha rs).toReal = (rs.map fun r => r.alpha.toReal).sum := by
  induction rs with
  | nil => simp [sumAlpha]
  | cons r rest ih => simp [sumAlpha, sAdd_toReal, ih]

theorem toDualProfile_zero_ge_one {cert : GlobalCert11D} (h : checkGlobalCert11D cert = true) :
    1 ≤ cert.toDualProfile 0 := by
  rcases checkGlobalCert11D_unpack h with ⟨_, _, _, _, _, _, _, hh0, _, _, _, _, _, _⟩
  have hsc := scaledRadial_eq_mul_toDualProfile h 0
  have hg0 : cert.scaledRadial 0 =
      (sAdd (sOfNat cert.z0_2)
        (sAdd (sMulNat cert.c3 2)
          (sAdd (sMulNat cert.c5 2)
            (sAdd (sMulNat cert.c7 2)
              (sAdd (sMulNat cert.c9 2) (sumAlpha cert.rads)))))).toReal := by
    unfold GlobalCert11D.scaledRadial
    have hom5_0 : omega5 0 = 1 := by simp [omega5]
    have hom7_0 : omega7 0 = 1 := by simp [omega7]
    simp only [Real.sinc_zero, hom5_0, hom7_0, omega9_zero, mul_zero, omega11_zero, mul_one,
      sAdd_toReal, sOfNat_toReal, sMulNat_toReal, Nat.cast_ofNat, sumAlpha_toReal]
    ring
  rw [← hg0, hsc] at hh0
  have hw2 : (0 : ℝ) < (W2_DEN : ℝ) := by unfold W2_DEN; positivity
  nlinarith

private theorem sumRadiiQuadUb_bound (rs : List RationalRadius)
    (hrs : checkAllRadii11D rs = true) (t : ℝ) :
    |(rs.map fun r => r.alpha.toReal * (omega11 (r.toReal * t) - 1)).sum| ≤
      (sumRadiiQuadUb rs : ℝ) * t ^ 2 := by
  induction rs with
  | nil => simp [sumRadiiQuadUb]
  | cons r rest ih =>
    unfold checkAllRadii11D at hrs; rw [Bool.and_eq_true] at hrs
    have hr_ok := checkRationalRadius_unpack hrs.1
    simp only [List.map_cons, List.sum_cons, sumRadiiQuadUb, nat_add_def, nat_mul_def,
      Nat.cast_add]
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih hrs.2))
    rw [abs_mul, abs_sInt_toReal]
    have hom11_1 : |omega11 (r.toReal * t) - 1| ≤ (r.toReal * t) ^ 2 / 22 := by
      have hlo := (omega11_quadratic_quartic_bounds (r.toReal * t)).1
      have hhi := (abs_le.mp (abs_omega11_le_one (r.toReal * t))).2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (r.toReal * t)]
    calc (r.alpha.mag : ℝ) * |omega11 (r.toReal * t) - 1|
      _ ≤ (r.alpha.mag : ℝ) * ((r.toReal * t) ^ 2 / 22) :=
          mul_le_mul_of_nonneg_left hom11_1 (Nat.cast_nonneg _)
      _ = (((r.alpha.mag * (r.rNum * r.rNum) : Nat) : ℝ) /
            ((22 * (r.rDen * r.rDen) : Nat) : ℝ)) * t ^ 2 := by
          unfold RationalRadius.toReal; push_cast; ring
      _ ≤ (cdivNat (r.alpha.mag * (r.rNum * r.rNum)) (22 * (r.rDen * r.rDen)) : ℝ) * t ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
          exact div_le_cdivNat _ _ (Nat.mul_pos (by norm_num) (Nat.mul_pos hr_ok.2.1 hr_ok.2.1))

theorem toDualProfile_nonneg_near_origin {cert : GlobalCert11D}
    (h : checkGlobalCert11D cert = true) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ cert.toDualProfile t := by
  rcases checkGlobalCert11D_unpack h with
    ⟨_, _, hrads, _, _, _, _, _, hq1, hq2, _, _, _, _⟩
  have hsc_t := scaledRadial_eq_mul_toDualProfile h t
  have hsc_0 := scaledRadial_eq_mul_toDualProfile h 0
  have hg0_ge : (W2_DEN : ℝ) ≤ cert.scaledRadial 0 := by
    rw [hsc_0]
    have := toDualProfile_zero_ge_one h
    have hw2 : (0 : ℝ) ≤ (W2_DEN : ℝ) := by unfold W2_DEN; positivity
    exact le_mul_of_one_le_right hw2 this
  have hdiff_eq :
      cert.scaledRadial t - cert.scaledRadial 0 =
        (2 * cert.c3.toReal) * (Real.sinc t - 1) +
        ((2 * cert.c5.toReal) * (omega5 t - 1) +
         ((2 * cert.c7.toReal) * (omega7 t - 1) +
          ((2 * cert.c9.toReal) * (omega9 t - 1) +
           (cert.rads.map fun r => r.alpha.toReal * (omega11 (r.toReal * t) - 1)).sum))) := by
    unfold GlobalCert11D.scaledRadial
    have hom5_0 : omega5 0 = 1 := by simp [omega5]
    have hom7_0 : omega7 0 = 1 := by simp [omega7]
    simp only [Real.sinc_zero, hom5_0, hom7_0, omega9_zero, mul_zero, omega11_zero, mul_one]
    have hlist :
        (cert.rads.map fun r => r.alpha.toReal * omega11 (r.toReal * t)).sum -
          (cert.rads.map fun r => r.alpha.toReal).sum =
        (cert.rads.map fun r => r.alpha.toReal * (omega11 (r.toReal * t) - 1)).sum := by
      induction cert.rads with
      | nil => simp
      | cons r rest ih => simp only [List.map_cons, List.sum_cons]; linarith
    linarith
  have hsinc_1 : |Real.sinc t - 1| ≤ t ^ 2 / 6 := by
    have hlo := (sinc_quadratic_quartic_bounds t).1
    have hhi := (abs_le.mp (Real.abs_sinc_le_one t)).2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  have hom5_1 : |omega5 t - 1| ≤ t ^ 2 / 10 := by
    have hlo := (omega5_quadratic_quartic_bounds t).1
    have hhi := (abs_le.mp (abs_omega5_le_one t)).2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  have hom7_1 : |omega7 t - 1| ≤ t ^ 2 / 14 := by
    have hlo := (omega7_quadratic_quartic_bounds t).1
    have hhi := (abs_le.mp (abs_omega7_le_one t)).2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  have hom9_1 : |omega9 t - 1| ≤ t ^ 2 / 18 := by
    have hlo := (omega9_quadratic_quartic_bounds t).1
    have hhi := (abs_le.mp (abs_omega9_le_one t)).2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  have hc3_mag : |2 * cert.c3.toReal| = ((sMulNat cert.c3 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc5_mag : |2 * cert.c5.toReal| = ((sMulNat cert.c5 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc7_mag : |2 * cert.c7.toReal| = ((sMulNat cert.c7 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc9_mag : |2 * cert.c9.toReal| = ((sMulNat cert.c9 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hdev :
      |cert.scaledRadial t - cert.scaledRadial 0| ≤
        (calcMQuadUb (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag
          (sMulNat cert.c7 2).mag (sMulNat cert.c9 2).mag cert.rads : ℝ) * t ^ 2 := by
    rw [hdiff_eq]
    unfold calcMQuadUb
    simp only [nat_add_def, Nat.cast_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, hc3_mag]
      calc ((sMulNat cert.c3 2).mag : ℝ) * |Real.sinc t - 1|
        _ ≤ ((sMulNat cert.c3 2).mag : ℝ) * (t ^ 2 / 6) :=
            mul_le_mul_of_nonneg_left hsinc_1 (Nat.cast_nonneg _)
        _ = (((sMulNat cert.c3 2).mag : ℝ) / (6 : Nat)) * t ^ 2 := by norm_num; ring
        _ ≤ (cdivNat (sMulNat cert.c3 2).mag 6 : ℝ) * t ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_cdivNat _ 6 (by norm_num)) (sq_nonneg t)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, hc5_mag]
        calc ((sMulNat cert.c5 2).mag : ℝ) * |omega5 t - 1|
          _ ≤ ((sMulNat cert.c5 2).mag : ℝ) * (t ^ 2 / 10) :=
              mul_le_mul_of_nonneg_left hom5_1 (Nat.cast_nonneg _)
          _ = (((sMulNat cert.c5 2).mag : ℝ) / (10 : Nat)) * t ^ 2 := by norm_num; ring
          _ ≤ (cdivNat (sMulNat cert.c5 2).mag 10 : ℝ) * t ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_cdivNat _ 10 (by norm_num)) (sq_nonneg t)
      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, hc7_mag]
          calc ((sMulNat cert.c7 2).mag : ℝ) * |omega7 t - 1|
            _ ≤ ((sMulNat cert.c7 2).mag : ℝ) * (t ^ 2 / 14) :=
                mul_le_mul_of_nonneg_left hom7_1 (Nat.cast_nonneg _)
            _ = (((sMulNat cert.c7 2).mag : ℝ) / (14 : Nat)) * t ^ 2 := by norm_num; ring
            _ ≤ (cdivNat (sMulNat cert.c7 2).mag 14 : ℝ) * t ^ 2 :=
                mul_le_mul_of_nonneg_right (div_le_cdivNat _ 14 (by norm_num)) (sq_nonneg t)
        · refine (abs_add_le _ _).trans (add_le_add ?_ (sumRadiiQuadUb_bound cert.rads hrads t))
          rw [abs_mul, hc9_mag]
          calc ((sMulNat cert.c9 2).mag : ℝ) * |omega9 t - 1|
            _ ≤ ((sMulNat cert.c9 2).mag : ℝ) * (t ^ 2 / 18) :=
                mul_le_mul_of_nonneg_left hom9_1 (Nat.cast_nonneg _)
            _ = (((sMulNat cert.c9 2).mag : ℝ) / (18 : Nat)) * t ^ 2 := by norm_num; ring
            _ ≤ (cdivNat (sMulNat cert.c9 2).mag 18 : ℝ) * t ^ 2 :=
                mul_le_mul_of_nonneg_right (div_le_cdivNat _ 18 (by norm_num)) (sq_nonneg t)
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith
  have hq1R : (calcMQuadUb (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag
      (sMulNat cert.c7 2).mag (sMulNat cert.c9 2).mag cert.rads : ℝ) ≤
      (cert.mQuadUb : ℝ) := by exact_mod_cast hq1
  have hq2R : (cert.mQuadUb : ℝ) ≤ (W2_DEN : ℝ) := by exact_mod_cast hq2
  have hdev_w2 : |cert.scaledRadial t - cert.scaledRadial 0| ≤ (W2_DEN : ℝ) := by
    calc |cert.scaledRadial t - cert.scaledRadial 0|
      _ ≤ _ * t ^ 2 := hdev
      _ ≤ (cert.mQuadUb : ℝ) * 1 :=
          mul_le_mul hq1R ht2_le (sq_nonneg t) (Nat.cast_nonneg _)
      _ ≤ (W2_DEN : ℝ) := by linarith
  have hsc_nn : 0 ≤ cert.scaledRadial t := by
    have := (abs_le.mp hdev_w2).1
    linarith only [this, hg0_ge]
  rw [hsc_t] at hsc_nn
  exact nonneg_of_mul_nonneg_right hsc_nn (by unfold W2_DEN; positivity)

private theorem sumRadiiTailUb_bound {tTail : Nat} (ht1 : 1 ≤ tTail)
    (rs : List RationalRadius) (hrs : checkAllRadii11D rs = true)
    {t : ℝ} (ht_ge : (tTail : ℝ) ≤ t) :
    |(rs.map fun r => r.alpha.toReal * omega11 (r.toReal * t)).sum| ≤
      (sumRadiiTailUb tTail rs : ℝ) := by
  induction rs with
  | nil => simp [sumRadiiTailUb]
  | cons r rest ih =>
    unfold checkAllRadii11D at hrs; rw [Bool.and_eq_true] at hrs
    have hr_ok := checkRationalRadius_unpack hrs.1
    simp only [List.map_cons, List.sum_cons, sumRadiiTailUb, nat_add_def, nat_mul_def,
      Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih hrs.2))
    rw [abs_mul, abs_sInt_toReal]
    let pt : Nat := r.rNum * tTail
    let q : Nat := r.rDen
    let q2 : Nat := q * q
    let q3 : Nat := q2 * q
    let q4 : Nat := q2 * q2
    let q5 : Nat := q4 * q
    let pt2 : Nat := pt * pt
    let pt3 : Nat := pt2 * pt
    let pt4 : Nat := pt2 * pt2
    let poly : Nat := pt4 + (10 * (pt3 * q) + (45 * (pt2 * q2) + (105 * (pt * q3) + 105 * q4)))
    let num : Nat := r.alpha.mag * (945 * q5 * poly)
    let den : Nat := pt4 * pt4 * pt
    change (r.alpha.mag : ℝ) * |omega11 (r.toReal * t)| ≤ (minNat r.alpha.mag (cdivNat num den) : ℝ)
    unfold minNat
    by_cases hcmp : r.alpha.mag ≤ cdivNat num den
    · simp only [Nat.ble_eq.mpr hcmp, ↓reduceIte]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_omega11_le_one _)
    · have hble_f : Nat.ble r.alpha.mag (cdivNat num den) = false :=
        Bool.eq_false_iff.mpr (fun h => hcmp (Nat.ble_eq.mp h))
      simp only [hble_f, Bool.false_eq_true, ↓reduceIte]
      have hr_pos : 0 < r.toReal := by
        unfold RationalRadius.toReal
        exact div_pos (by exact_mod_cast hr_ok.1) (by exact_mod_cast hr_ok.2.1)
      have htTailR_pos : (0 : ℝ) < (tTail : ℝ) := by exact_mod_cast ht1
      have hrt_le : r.toReal * (tTail : ℝ) ≤ r.toReal * t :=
        mul_le_mul_of_nonneg_left ht_ge hr_pos.le
      have hrt0_pos : 0 < r.toReal * (tTail : ℝ) := mul_pos hr_pos htTailR_pos
      have hrt_pos : 0 < r.toReal * t := lt_of_lt_of_le hrt0_pos hrt_le
      have htail11 : |omega11 (r.toReal * t)| ≤
          945 / (r.toReal * t) ^ 5 + 9450 / (r.toReal * t) ^ 6 + 42525 / (r.toReal * t) ^ 7 +
          99225 / (r.toReal * t) ^ 8 + 99225 / (r.toReal * t) ^ 9 := by
        refine (abs_omega11_le_tail hrt_pos).trans_eq ?_
        field_simp [hrt_pos.ne']; ring
      have hm5 : 945 / (r.toReal * t) ^ 5 ≤ 945 / (r.toReal * (tTail : ℝ)) ^ 5 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hrt0_pos 5)
          (pow_le_pow_left₀ hrt0_pos.le hrt_le 5)
      have hm6 : 9450 / (r.toReal * t) ^ 6 ≤ 9450 / (r.toReal * (tTail : ℝ)) ^ 6 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hrt0_pos 6)
          (pow_le_pow_left₀ hrt0_pos.le hrt_le 6)
      have hm7 : 42525 / (r.toReal * t) ^ 7 ≤ 42525 / (r.toReal * (tTail : ℝ)) ^ 7 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hrt0_pos 7)
          (pow_le_pow_left₀ hrt0_pos.le hrt_le 7)
      have hm8 : 99225 / (r.toReal * t) ^ 8 ≤ 99225 / (r.toReal * (tTail : ℝ)) ^ 8 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hrt0_pos 8)
          (pow_le_pow_left₀ hrt0_pos.le hrt_le 8)
      have hm9 : 99225 / (r.toReal * t) ^ 9 ≤ 99225 / (r.toReal * (tTail : ℝ)) ^ 9 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos hrt0_pos 9)
          (pow_le_pow_left₀ hrt0_pos.le hrt_le 9)
      have hom11_le : |omega11 (r.toReal * t)| ≤
          945 / (r.toReal * (tTail : ℝ)) ^ 5 + 9450 / (r.toReal * (tTail : ℝ)) ^ 6 +
          42525 / (r.toReal * (tTail : ℝ)) ^ 7 + 99225 / (r.toReal * (tTail : ℝ)) ^ 8 +
          99225 / (r.toReal * (tTail : ℝ)) ^ 9 :=
        htail11.trans (add_le_add (add_le_add (add_le_add (add_le_add hm5 hm6) hm7) hm8) hm9)
      have hpt_pos : 1 ≤ pt := Nat.mul_pos hr_ok.1 ht1
      have hpt2_pos : 1 ≤ pt2 := Nat.mul_pos hpt_pos hpt_pos
      have hpt4_pos : 1 ≤ pt4 := Nat.mul_pos hpt2_pos hpt2_pos
      have hden_pos : 1 ≤ den := Nat.mul_pos (Nat.mul_pos hpt4_pos hpt4_pos) hpt_pos
      have hptR : (0 : ℝ) < (pt : ℝ) := by exact_mod_cast hpt_pos
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hr_ok.2.1
      have hident :
          (r.alpha.mag : ℝ) *
            (945 / (r.toReal * (tTail : ℝ)) ^ 5 + 9450 / (r.toReal * (tTail : ℝ)) ^ 6 +
             42525 / (r.toReal * (tTail : ℝ)) ^ 7 + 99225 / (r.toReal * (tTail : ℝ)) ^ 8 +
             99225 / (r.toReal * (tTail : ℝ)) ^ 9) =
          (num : ℝ) / (den : ℝ) := by
        unfold RationalRadius.toReal
        have hrt_eq : ((r.rNum : ℝ) / (r.rDen : ℝ)) * (tTail : ℝ) = (pt : ℝ) / (q : ℝ) := by
          dsimp [pt, q]; push_cast; ring
        rw [hrt_eq]
        dsimp only [num, den, poly, q2, q3, q4, q5, pt2, pt3, pt4]
        push_cast
        field_simp [hptR.ne', hqR.ne']
        ring
      calc (r.alpha.mag : ℝ) * |omega11 (r.toReal * t)|
        _ ≤ (r.alpha.mag : ℝ) * _ := mul_le_mul_of_nonneg_left hom11_le (Nat.cast_nonneg _)
        _ = (num : ℝ) / (den : ℝ) := hident
        _ ≤ (cdivNat num den : ℝ) := div_le_cdivNat num den hden_pos

theorem toDualProfile_nonneg_tail {cert : GlobalCert11D}
    (h : checkGlobalCert11D cert = true) {t : ℝ} (ht_ge : (cert.tTail : ℝ) ≤ t) :
    0 ≤ cert.toDualProfile t := by
  rcases checkGlobalCert11D_unpack h with
    ⟨ht1, _, hrads, _, _, _, _, _, _, _, _, _, _, htail_ub⟩
  have hsc_t := scaledRadial_eq_mul_toDualProfile h t
  have htTail_pos : (0 : ℝ) < (cert.tTail : ℝ) := by exact_mod_cast ht1
  have ht_pos : 0 < t := lt_of_lt_of_le htTail_pos ht_ge
  have hsinc_tail : |Real.sinc t| ≤ 1 / (cert.tTail : ℝ) :=
    (abs_sinc_le_inv ht_pos).trans
      (div_le_div_of_nonneg_left zero_le_one htTail_pos ht_ge)
  have hom5_tail0 : |omega5 t| ≤ 3 / t ^ 2 + 3 / t ^ 3 := by
    refine (abs_omega5_le_tail ht_pos).trans_eq ?_
    field_simp [ht_pos.ne']
  have hom5_tail : |omega5 t| ≤ 3 / (cert.tTail : ℝ) ^ 2 + 3 / (cert.tTail : ℝ) ^ 3 :=
    hom5_tail0.trans
      (add_le_add
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos htTail_pos 2)
          (pow_le_pow_left₀ htTail_pos.le ht_ge 2))
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos htTail_pos 3)
          (pow_le_pow_left₀ htTail_pos.le ht_ge 3)))
  have hom7_tail0 : |omega7 t| ≤ 15 / t ^ 3 + 45 / t ^ 4 + 45 / t ^ 5 := by
    refine (abs_omega7_le_tail ht_pos).trans_eq ?_
    field_simp [ht_pos.ne']; ring
  have hom7_tail : |omega7 t| ≤
      15 / (cert.tTail : ℝ) ^ 3 + 45 / (cert.tTail : ℝ) ^ 4 + 45 / (cert.tTail : ℝ) ^ 5 :=
    hom7_tail0.trans
      (add_le_add
        (add_le_add
          (div_le_div_of_nonneg_left (by norm_num) (pow_pos htTail_pos 3)
            (pow_le_pow_left₀ htTail_pos.le ht_ge 3))
          (div_le_div_of_nonneg_left (by norm_num) (pow_pos htTail_pos 4)
            (pow_le_pow_left₀ htTail_pos.le ht_ge 4)))
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos htTail_pos 5)
          (pow_le_pow_left₀ htTail_pos.le ht_ge 5)))
  have hom9_tail0 : |omega9 t| ≤ 105 / t ^ 4 + 630 / t ^ 5 + 1575 / t ^ 6 + 1575 / t ^ 7 := by
    refine (abs_omega9_le_tail ht_pos).trans_eq ?_
    field_simp [ht_pos.ne']; ring
  have hom9_tail : |omega9 t| ≤
      105 / (cert.tTail : ℝ) ^ 4 + 630 / (cert.tTail : ℝ) ^ 5 +
      1575 / (cert.tTail : ℝ) ^ 6 + 1575 / (cert.tTail : ℝ) ^ 7 :=
    hom9_tail0.trans
      (add_le_add
        (add_le_add
          (add_le_add
            (div_le_div_of_nonneg_left (by norm_num) (pow_pos htTail_pos 4)
              (pow_le_pow_left₀ htTail_pos.le ht_ge 4))
            (div_le_div_of_nonneg_left (by norm_num) (pow_pos htTail_pos 5)
              (pow_le_pow_left₀ htTail_pos.le ht_ge 5)))
          (div_le_div_of_nonneg_left (by norm_num) (pow_pos htTail_pos 6)
            (pow_le_pow_left₀ htTail_pos.le ht_ge 6)))
        (div_le_div_of_nonneg_left (by norm_num) (pow_pos htTail_pos 7)
          (pow_le_pow_left₀ htTail_pos.le ht_ge 7)))
  have hc3_mag : |2 * cert.c3.toReal| = ((sMulNat cert.c3 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc5_mag : |2 * cert.c5.toReal| = ((sMulNat cert.c5 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc7_mag : |2 * cert.c7.toReal| = ((sMulNat cert.c7 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc9_mag : |2 * cert.c9.toReal| = ((sMulNat cert.c9 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have ht2_pos : 1 ≤ cert.tTail * cert.tTail := Nat.mul_pos ht1 ht1
  have ht3_pos : 1 ≤ cert.tTail * cert.tTail * cert.tTail := Nat.mul_pos ht2_pos ht1
  have ht5_pos : 1 ≤ cert.tTail * cert.tTail * cert.tTail * (cert.tTail * cert.tTail) :=
    Nat.mul_pos ht3_pos ht2_pos
  have ht7_pos : 1 ≤ cert.tTail * cert.tTail * cert.tTail * (cert.tTail * cert.tTail) *
      (cert.tTail * cert.tTail) := Nat.mul_pos ht5_pos ht2_pos
  have hrem_le :
      |cert.scaledRadial t - (cert.z0_2 : ℝ)| ≤
        (calcTailUb (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag
          (sMulNat cert.c7 2).mag (sMulNat cert.c9 2).mag cert.tTail cert.rads : ℝ) := by
    unfold GlobalCert11D.scaledRadial calcTailUb
    have hsub :
        (cert.z0_2 : ℝ) + 2 * cert.c3.toReal * Real.sinc t + 2 * cert.c5.toReal * omega5 t +
          2 * cert.c7.toReal * omega7 t + 2 * cert.c9.toReal * omega9 t +
          (cert.rads.map fun r => r.alpha.toReal * omega11 (r.toReal * t)).sum - (cert.z0_2 : ℝ) =
        2 * cert.c3.toReal * Real.sinc t +
          (2 * cert.c5.toReal * omega5 t +
            (2 * cert.c7.toReal * omega7 t +
              (2 * cert.c9.toReal * omega9 t +
                (cert.rads.map fun r => r.alpha.toReal * omega11 (r.toReal * t)).sum))) := by ring
    rw [hsub]
    simp only [nat_add_def, nat_mul_def, Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, hc3_mag]
      calc ((sMulNat cert.c3 2).mag : ℝ) * |Real.sinc t|
        _ ≤ ((sMulNat cert.c3 2).mag : ℝ) * (1 / (cert.tTail : ℝ)) :=
            mul_le_mul_of_nonneg_left hsinc_tail (Nat.cast_nonneg _)
        _ = ((sMulNat cert.c3 2).mag : ℝ) / (cert.tTail : ℝ) := by ring
        _ ≤ (cdivNat (sMulNat cert.c3 2).mag cert.tTail : ℝ) := div_le_cdivNat _ _ ht1
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, hc5_mag]
        calc ((sMulNat cert.c5 2).mag : ℝ) * |omega5 t|
          _ ≤ ((sMulNat cert.c5 2).mag : ℝ) *
                (3 / (cert.tTail : ℝ) ^ 2 + 3 / (cert.tTail : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hom5_tail (Nat.cast_nonneg _)
          _ = ((((sMulNat cert.c5 2).mag * (3 * (cert.tTail + 1))) : Nat) : ℝ) /
                (((cert.tTail * cert.tTail * cert.tTail) : Nat) : ℝ) := by
              push_cast; field_simp [htTail_pos.ne']
          _ ≤ _ := div_le_cdivNat _ _ ht3_pos
      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, hc7_mag]
          calc ((sMulNat cert.c7 2).mag : ℝ) * |omega7 t|
            _ ≤ ((sMulNat cert.c7 2).mag : ℝ) *
                  (15 / (cert.tTail : ℝ) ^ 3 + 45 / (cert.tTail : ℝ) ^ 4 +
                   45 / (cert.tTail : ℝ) ^ 5) :=
                mul_le_mul_of_nonneg_left hom7_tail (Nat.cast_nonneg _)
            _ = ((((sMulNat cert.c7 2).mag *
                    (15 * (cert.tTail * cert.tTail + (3 * cert.tTail + 3)))) : Nat) : ℝ) /
                  (((cert.tTail * cert.tTail * cert.tTail * (cert.tTail * cert.tTail)) : Nat) : ℝ) := by
                push_cast; field_simp [htTail_pos.ne']; ring
            _ ≤ _ := div_le_cdivNat _ _ ht5_pos
        · refine (abs_add_le _ _).trans
            (add_le_add ?_ (sumRadiiTailUb_bound ht1 cert.rads hrads ht_ge))
          rw [abs_mul, hc9_mag]
          calc ((sMulNat cert.c9 2).mag : ℝ) * |omega9 t|
            _ ≤ ((sMulNat cert.c9 2).mag : ℝ) *
                  (105 / (cert.tTail : ℝ) ^ 4 + 630 / (cert.tTail : ℝ) ^ 5 +
                   1575 / (cert.tTail : ℝ) ^ 6 + 1575 / (cert.tTail : ℝ) ^ 7) :=
                mul_le_mul_of_nonneg_left hom9_tail (Nat.cast_nonneg _)
            _ = ((((sMulNat cert.c9 2).mag *
                    (105 * (cert.tTail * cert.tTail * cert.tTail +
                      (6 * (cert.tTail * cert.tTail) + (15 * cert.tTail + 15))))) : Nat) : ℝ) /
                  (((cert.tTail * cert.tTail * cert.tTail * (cert.tTail * cert.tTail) *
                    (cert.tTail * cert.tTail)) : Nat) : ℝ) := by
                push_cast; field_simp [htTail_pos.ne']; ring
            _ ≤ _ := div_le_cdivNat _ _ ht7_pos
  have htailR :
      (calcTailUb (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag
        (sMulNat cert.c7 2).mag (sMulNat cert.c9 2).mag cert.tTail cert.rads : ℝ) ≤
        (cert.z0_2 : ℝ) := by exact_mod_cast htail_ub
  have hsc_nn : 0 ≤ cert.scaledRadial t := by
    have := (abs_le.mp (hrem_le.trans htailR)).1
    linarith
  rw [hsc_t] at hsc_nn
  exact nonneg_of_mul_nonneg_right hsc_nn (by unfold W2_DEN; positivity)

/-! ### Global and Decaying Second-Order Taylor Remainder Bounds & Midpoint Soundness -/

private theorem scaledRadial_taylor1_split (cert : GlobalCert11D) (t₀ t : ℝ) :
    cert.scaledRadial t - (cert.scaledRadial t₀ + cert.scaledRadialSlope t₀ * ((t - t₀) / t₀)) =
      (2 * cert.c3.toReal) *
        (Real.sinc t - (Real.sinc t₀ + ((Real.cos t₀ - Real.sinc t₀) / t₀) * (t - t₀))) +
      ((2 * cert.c5.toReal) *
        (omega5 t - (omega5 t₀ + (3 * (Real.sinc t₀ - omega5 t₀) / t₀) * (t - t₀))) +
       ((2 * cert.c7.toReal) *
         (omega7 t - (omega7 t₀ + (5 * (omega5 t₀ - omega7 t₀) / t₀) * (t - t₀))) +
        ((2 * cert.c9.toReal) *
          (omega9 t - (omega9 t₀ + (7 * (omega7 t₀ - omega9 t₀) / t₀) * (t - t₀))) +
         (cert.rads.map fun r =>
           r.alpha.toReal *
             (omega11 (r.toReal * t) -
               (omega11 (r.toReal * t₀) +
                 9 * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀)) * ((t - t₀) / t₀)))).sum))) := by
  have hlist :
      ∀ (rs : List RationalRadius),
        (rs.map fun r => r.alpha.toReal * omega11 (r.toReal * t)).sum -
          ((rs.map fun r => r.alpha.toReal * omega11 (r.toReal * t₀)).sum +
           (rs.map fun r => 9 * r.alpha.toReal *
             (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀))).sum * ((t - t₀) / t₀)) =
        (rs.map fun r =>
          r.alpha.toReal *
            (omega11 (r.toReal * t) -
              (omega11 (r.toReal * t₀) +
                9 * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀)) * ((t - t₀) / t₀)))).sum := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rest ih => simp only [List.map_cons, List.sum_cons]; linarith
  unfold GlobalCert11D.scaledRadial GlobalCert11D.scaledRadialSlope
  have hl := hlist cert.rads
  have hd1 : ((Real.cos t₀ - Real.sinc t₀) / t₀) * (t - t₀) =
      (Real.cos t₀ - Real.sinc t₀) * ((t - t₀) / t₀) := by ring
  have hd2 : (3 * (Real.sinc t₀ - omega5 t₀) / t₀) * (t - t₀) =
      3 * (Real.sinc t₀ - omega5 t₀) * ((t - t₀) / t₀) := by ring
  have hd3 : (5 * (omega5 t₀ - omega7 t₀) / t₀) * (t - t₀) =
      5 * (omega5 t₀ - omega7 t₀) * ((t - t₀) / t₀) := by ring
  have hd4 : (7 * (omega7 t₀ - omega9 t₀) / t₀) * (t - t₀) =
      7 * (omega7 t₀ - omega9 t₀) * ((t - t₀) / t₀) := by ring
  rw [hd1, hd2, hd3, hd4]
  linarith only [hl]

private theorem scaledRadial_taylor1_sub_le_quad (cert : GlobalCert11D)
    (hrads : checkAllRadii11D cert.rads = true) {t₀ : ℝ} (ht₀ : 0 < t₀) (t : ℝ) :
    |cert.scaledRadial t - (cert.scaledRadial t₀ + cert.scaledRadialSlope t₀ * ((t - t₀) / t₀))| ≤
      (calcMQuadUb (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag
        (sMulNat cert.c7 2).mag (sMulNat cert.c9 2).mag cert.rads : ℝ) * (t - t₀) ^ 2 := by
  have hc3_mag : |2 * cert.c3.toReal| = ((sMulNat cert.c3 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc5_mag : |2 * cert.c5.toReal| = ((sMulNat cert.c5 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc7_mag : |2 * cert.c7.toReal| = ((sMulNat cert.c7 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc9_mag : |2 * cert.c9.toReal| = ((sMulNat cert.c9 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hrads_tay :
      ∀ (rs : List RationalRadius),
        checkAllRadii11D rs = true →
        |(rs.map fun r =>
            r.alpha.toReal *
              (omega11 (r.toReal * t) -
                (omega11 (r.toReal * t₀) +
                  9 * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀)) * ((t - t₀) / t₀)))).sum| ≤
          (sumRadiiQuadUb rs : ℝ) * (t - t₀) ^ 2 := by
    intro rs
    induction rs with
    | nil => intro _; simp [sumRadiiQuadUb]
    | cons r rest ih =>
      intro hrs
      unfold checkAllRadii11D at hrs; rw [Bool.and_eq_true] at hrs
      have hr_ok := checkRationalRadius_unpack hrs.1
      have hr_pos : 0 < r.toReal := by
        unfold RationalRadius.toReal
        exact div_pos (by exact_mod_cast hr_ok.1) (by exact_mod_cast hr_ok.2.1)
      have hry0 : r.toReal * t₀ ≠ 0 := (mul_pos hr_pos ht₀).ne'
      have ht11 := abs_omega11_taylor1_sub_le hry0 (r.toReal * t)
      have hslope_eq :
          (9 * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀)) / (r.toReal * t₀)) *
            (r.toReal * t - r.toReal * t₀) =
          9 * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀)) * ((t - t₀) / t₀) := by
        field_simp [hr_pos.ne', ht₀.ne']
      rw [hslope_eq, ← sub_add_eq_sub_sub] at ht11
      simp only [List.map_cons, List.sum_cons, sumRadiiQuadUb, nat_add_def, nat_mul_def,
        Nat.cast_add, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih hrs.2))
      rw [abs_mul, abs_sInt_toReal]
      calc (r.alpha.mag : ℝ) * _
        _ ≤ (r.alpha.mag : ℝ) * ((r.toReal * t - r.toReal * t₀) ^ 2 / 22) :=
            mul_le_mul_of_nonneg_left ht11 (Nat.cast_nonneg _)
        _ = (((r.alpha.mag * (r.rNum * r.rNum) : Nat) : ℝ) /
              ((22 * (r.rDen * r.rDen) : Nat) : ℝ)) * (t - t₀) ^ 2 := by
            unfold RationalRadius.toReal; push_cast; ring
        _ ≤ (cdivNat (r.alpha.mag * (r.rNum * r.rNum)) (22 * (r.rDen * r.rDen)) : ℝ) *
              (t - t₀) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (div_le_cdivNat _ _ (Nat.mul_pos (by norm_num) (Nat.mul_pos hr_ok.2.1 hr_ok.2.1)))
              (sq_nonneg _)
  rw [scaledRadial_taylor1_split]
  unfold calcMQuadUb
  simp only [nat_add_def, Nat.cast_add, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, hc3_mag, sub_add_eq_sub_sub]
    calc ((sMulNat cert.c3 2).mag : ℝ) * _
      _ ≤ ((sMulNat cert.c3 2).mag : ℝ) * ((t - t₀) ^ 2 / 6) :=
          mul_le_mul_of_nonneg_left (abs_sinc_taylor1_sub_le ht₀.ne' t) (Nat.cast_nonneg _)
      _ = (((sMulNat cert.c3 2).mag : ℝ) / (6 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
      _ ≤ (cdivNat (sMulNat cert.c3 2).mag 6 : ℝ) * (t - t₀) ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_cdivNat _ 6 (by norm_num)) (sq_nonneg _)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, hc5_mag, sub_add_eq_sub_sub]
      calc ((sMulNat cert.c5 2).mag : ℝ) * _
        _ ≤ ((sMulNat cert.c5 2).mag : ℝ) * ((t - t₀) ^ 2 / 10) :=
            mul_le_mul_of_nonneg_left (abs_omega5_taylor1_sub_le ht₀.ne' t) (Nat.cast_nonneg _)
        _ = (((sMulNat cert.c5 2).mag : ℝ) / (10 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
        _ ≤ (cdivNat (sMulNat cert.c5 2).mag 10 : ℝ) * (t - t₀) ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_cdivNat _ 10 (by norm_num)) (sq_nonneg _)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, hc7_mag, sub_add_eq_sub_sub]
        calc ((sMulNat cert.c7 2).mag : ℝ) * _
          _ ≤ ((sMulNat cert.c7 2).mag : ℝ) * ((t - t₀) ^ 2 / 14) :=
              mul_le_mul_of_nonneg_left (abs_omega7_taylor1_sub_le ht₀.ne' t) (Nat.cast_nonneg _)
          _ = (((sMulNat cert.c7 2).mag : ℝ) / (14 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
          _ ≤ (cdivNat (sMulNat cert.c7 2).mag 14 : ℝ) * (t - t₀) ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_cdivNat _ 14 (by norm_num)) (sq_nonneg _)
      · refine (abs_add_le _ _).trans (add_le_add ?_ (hrads_tay cert.rads hrads))
        rw [abs_mul, hc9_mag, sub_add_eq_sub_sub]
        calc ((sMulNat cert.c9 2).mag : ℝ) * _
          _ ≤ ((sMulNat cert.c9 2).mag : ℝ) * ((t - t₀) ^ 2 / 18) :=
              mul_le_mul_of_nonneg_left (abs_omega9_taylor1_sub_le ht₀.ne' t) (Nat.cast_nonneg _)
          _ = (((sMulNat cert.c9 2).mag : ℝ) / (18 : Nat)) * (t - t₀) ^ 2 := by norm_num; ring
          _ ≤ (cdivNat (sMulNat cert.c9 2).mag 18 : ℝ) * (t - t₀) ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_cdivNat _ 18 (by norm_num)) (sq_nonneg _)

private theorem scaledRadial_taylor1_sub_le_decay (cert : GlobalCert11D)
    (hrads : checkAllRadii11D cert.rads = true)
    (hdec : 15 * (sMulNat cert.c5 2).mag + 45 * (sMulNat cert.c7 2).mag +
      91 * (sMulNat cert.c9 2).mag + 153 * sumAlphaMag cert.rads ≤ cert.mDecayC2)
    {tLoNum : Nat} (htLo1 : 1 ≤ tLoNum)
    {t₀ t : ℝ} (ht₀_ge : (tLoNum : ℝ) / 1024 ≤ t₀) (ht_ge : (tLoNum : ℝ) / 1024 ≤ t) :
    |cert.scaledRadial t - (cert.scaledRadial t₀ + cert.scaledRadialSlope t₀ * ((t - t₀) / t₀))| ≤
      (cdivNat
        (T_GRID * (sMulNat cert.c3 2).mag * (tLoNum + 4 * T_GRID) +
         2 * (T_GRID * T_GRID) * cert.mDecayC2)
        (2 * (tLoNum * tLoNum)) : ℝ) * (t - t₀) ^ 2 := by
  let t_lo : ℝ := (tLoNum : ℝ) / 1024
  have htLoR_pos : (0 : ℝ) < (tLoNum : ℝ) := by exact_mod_cast htLo1
  have ht_lo_pos : 0 < t_lo := by dsimp [t_lo]; positivity
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ht_lo_pos ht₀_ge
  have hc3_mag : |2 * cert.c3.toReal| = ((sMulNat cert.c3 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc5_mag : |2 * cert.c5.toReal| = ((sMulNat cert.c5 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc7_mag : |2 * cert.c7.toReal| = ((sMulNat cert.c7 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hc9_mag : |2 * cert.c9.toReal| = ((sMulNat cert.c9 2).mag : ℝ) := by
    rw [← abs_sInt_toReal, sMulNat_toReal, Nat.cast_ofNat]; congr 1; ring
  have hrads_decay :
      ∀ (rs : List RationalRadius),
        checkAllRadii11D rs = true →
        |(rs.map fun r =>
            r.alpha.toReal *
              (omega11 (r.toReal * t) -
                (omega11 (r.toReal * t₀) +
                  9 * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀)) * ((t - t₀) / t₀)))).sum| ≤
          ((153 * (sumAlphaMag rs : ℝ)) / t_lo ^ 2) * (t - t₀) ^ 2 := by
    intro rs
    induction rs with
    | nil => intro _; simp [sumAlphaMag]
    | cons r rest ih =>
      intro hrs
      unfold checkAllRadii11D at hrs; rw [Bool.and_eq_true] at hrs
      have hr_ok := checkRationalRadius_unpack hrs.1
      have hr_pos : 0 < r.toReal := by
        unfold RationalRadius.toReal
        exact div_pos (by exact_mod_cast hr_ok.1) (by exact_mod_cast hr_ok.2.1)
      have hry_lo : 0 < r.toReal * t_lo := mul_pos hr_pos ht_lo_pos
      have hry₀ : r.toReal * t_lo ≤ r.toReal * t₀ :=
        mul_le_mul_of_nonneg_left ht₀_ge hr_pos.le
      have hry : r.toReal * t_lo ≤ r.toReal * t :=
        mul_le_mul_of_nonneg_left ht_ge hr_pos.le
      have ht11 := abs_omega11_taylor1_sub_le_decay hry_lo hry₀ hry
      have hslope_eq :
          (9 * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀)) / (r.toReal * t₀)) *
            (r.toReal * t - r.toReal * t₀) =
          9 * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀)) * ((t - t₀) / t₀) := by
        field_simp [hr_pos.ne', ht₀_pos.ne']
      have hscale_cancel :
          (153 / (r.toReal * t_lo) ^ 2) * (r.toReal * t - r.toReal * t₀) ^ 2 =
            (153 / t_lo ^ 2) * (t - t₀) ^ 2 := by
        field_simp [hr_pos.ne', ht_lo_pos.ne']
      rw [hslope_eq, hscale_cancel, ← sub_add_eq_sub_sub] at ht11
      simp only [List.map_cons, List.sum_cons, sumAlphaMag, nat_add_def, Nat.cast_add]
      have hsplit_rhs :
          (153 * ((r.alpha.mag : ℝ) + (sumAlphaMag rest : ℝ))) / t_lo ^ 2 * (t - t₀) ^ 2 =
          (r.alpha.mag : ℝ) * ((153 / t_lo ^ 2) * (t - t₀) ^ 2) +
            ((153 * (sumAlphaMag rest : ℝ)) / t_lo ^ 2) * (t - t₀) ^ 2 := by ring
      rw [hsplit_rhs]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih hrs.2))
      rw [abs_mul, abs_sInt_toReal]
      exact mul_le_mul_of_nonneg_left ht11 (Nat.cast_nonneg _)
  have hsinc_d := abs_sinc_taylor1_sub_le_decay ht_lo_pos ht₀_ge ht_ge
  have hom5_d := abs_omega5_taylor1_sub_le_decay ht_lo_pos ht₀_ge ht_ge
  have hom7_d := abs_omega7_taylor1_sub_le_decay ht_lo_pos ht₀_ge ht_ge
  have hom9_d := abs_omega9_taylor1_sub_le_decay ht_lo_pos ht₀_ge ht_ge
  rw [scaledRadial_taylor1_split]
  have hraw :
      |(2 * cert.c3.toReal) *
          (Real.sinc t - (Real.sinc t₀ + ((Real.cos t₀ - Real.sinc t₀) / t₀) * (t - t₀))) +
        ((2 * cert.c5.toReal) *
          (omega5 t - (omega5 t₀ + (3 * (Real.sinc t₀ - omega5 t₀) / t₀) * (t - t₀))) +
         ((2 * cert.c7.toReal) *
           (omega7 t - (omega7 t₀ + (5 * (omega5 t₀ - omega7 t₀) / t₀) * (t - t₀))) +
          ((2 * cert.c9.toReal) *
            (omega9 t - (omega9 t₀ + (7 * (omega7 t₀ - omega9 t₀) / t₀) * (t - t₀))) +
           (cert.rads.map fun r =>
             r.alpha.toReal *
               (omega11 (r.toReal * t) -
                 (omega11 (r.toReal * t₀) +
                   9 * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀)) * ((t - t₀) / t₀)))).sum)))| ≤
      (((sMulNat cert.c3 2).mag : ℝ) * ((t_lo + 4) / (2 * t_lo ^ 2)) +
        ((15 * ((sMulNat cert.c5 2).mag : ℝ) + 45 * ((sMulNat cert.c7 2).mag : ℝ) +
          91 * ((sMulNat cert.c9 2).mag : ℝ) + 153 * (sumAlphaMag cert.rads : ℝ)) / t_lo ^ 2)) *
        (t - t₀) ^ 2 := by
    have hrhs_eq :
        (((sMulNat cert.c3 2).mag : ℝ) * ((t_lo + 4) / (2 * t_lo ^ 2)) +
          ((15 * ((sMulNat cert.c5 2).mag : ℝ) + 45 * ((sMulNat cert.c7 2).mag : ℝ) +
            91 * ((sMulNat cert.c9 2).mag : ℝ) + 153 * (sumAlphaMag cert.rads : ℝ)) / t_lo ^ 2)) *
          (t - t₀) ^ 2 =
        ((sMulNat cert.c3 2).mag : ℝ) * (((t_lo + 4) / (2 * t_lo ^ 2)) * (t - t₀) ^ 2) +
        (((sMulNat cert.c5 2).mag : ℝ) * ((15 / t_lo ^ 2) * (t - t₀) ^ 2) +
         (((sMulNat cert.c7 2).mag : ℝ) * ((45 / t_lo ^ 2) * (t - t₀) ^ 2) +
          (((sMulNat cert.c9 2).mag : ℝ) * ((91 / t_lo ^ 2) * (t - t₀) ^ 2) +
           ((153 * (sumAlphaMag cert.rads : ℝ)) / t_lo ^ 2) * (t - t₀) ^ 2))) := by ring
    rw [hrhs_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, hc3_mag, sub_add_eq_sub_sub]
      exact mul_le_mul_of_nonneg_left hsinc_d (Nat.cast_nonneg _)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, hc5_mag, sub_add_eq_sub_sub]
        exact mul_le_mul_of_nonneg_left hom5_d (Nat.cast_nonneg _)
      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, hc7_mag, sub_add_eq_sub_sub]
          exact mul_le_mul_of_nonneg_left hom7_d (Nat.cast_nonneg _)
        · refine (abs_add_le _ _).trans (add_le_add ?_ (hrads_decay cert.rads hrads))
          rw [abs_mul, hc9_mag, sub_add_eq_sub_sub]
          exact mul_le_mul_of_nonneg_left hom9_d (Nat.cast_nonneg _)
  have hdecR :
      15 * ((sMulNat cert.c5 2).mag : ℝ) + 45 * ((sMulNat cert.c7 2).mag : ℝ) +
        91 * ((sMulNat cert.c9 2).mag : ℝ) + 153 * (sumAlphaMag cert.rads : ℝ) ≤
        (cert.mDecayC2 : ℝ) := by exact_mod_cast hdec
  have hcoeff_le :
      ((sMulNat cert.c3 2).mag : ℝ) * ((t_lo + 4) / (2 * t_lo ^ 2)) +
        ((15 * ((sMulNat cert.c5 2).mag : ℝ) + 45 * ((sMulNat cert.c7 2).mag : ℝ) +
          91 * ((sMulNat cert.c9 2).mag : ℝ) + 153 * (sumAlphaMag cert.rads : ℝ)) / t_lo ^ 2) ≤
      (cdivNat
        (T_GRID * (sMulNat cert.c3 2).mag * (tLoNum + 4 * T_GRID) +
         2 * (T_GRID * T_GRID) * cert.mDecayC2)
        (2 * (tLoNum * tLoNum)) : ℝ) := by
    have hstep1 :
        ((sMulNat cert.c3 2).mag : ℝ) * ((t_lo + 4) / (2 * t_lo ^ 2)) +
          ((15 * ((sMulNat cert.c5 2).mag : ℝ) + 45 * ((sMulNat cert.c7 2).mag : ℝ) +
            91 * ((sMulNat cert.c9 2).mag : ℝ) + 153 * (sumAlphaMag cert.rads : ℝ)) / t_lo ^ 2) ≤
        ((sMulNat cert.c3 2).mag : ℝ) * ((t_lo + 4) / (2 * t_lo ^ 2)) +
          (cert.mDecayC2 : ℝ) / t_lo ^ 2 :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hdecR (sq_nonneg t_lo))
    have hident :
        ((sMulNat cert.c3 2).mag : ℝ) * ((t_lo + 4) / (2 * t_lo ^ 2)) +
          (cert.mDecayC2 : ℝ) / t_lo ^ 2 =
        (((T_GRID * (sMulNat cert.c3 2).mag * (tLoNum + 4 * T_GRID) +
           2 * (T_GRID * T_GRID) * cert.mDecayC2) : Nat) : ℝ) /
          (((2 * (tLoNum * tLoNum)) : Nat) : ℝ) := by
      dsimp [t_lo]; unfold T_GRID
      push_cast
      field_simp [htLoR_pos.ne']
      ring
    have hden_pos : 1 ≤ 2 * (tLoNum * tLoNum) :=
      Nat.mul_pos (by norm_num) (Nat.mul_pos htLo1 htLo1)
    exact hstep1.trans (hident.le.trans (div_le_cdivNat _ _ hden_pos))
  exact hraw.trans (mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _))

private theorem accumRadiiMidpoint11D_sound {t0Num : Nat}
    (ht0_lo : 1 ≤ t0Num) (ht0_hi : t0Num ≤ T_TAIL_MAX_NUM) :
    let t₀ : ℝ := (t0Num : ℝ) / 1024
    ∀ (rs : List RationalRadius) (gAcc lAcc gOut lOut : SInt) (G0 L0 Eg El : ℝ),
      checkAllRadii11D rs = true →
      |gAcc.toReal - (B_LO : ℝ) * G0| ≤ Eg →
      |lAcc.toReal - (B_LO : ℝ) * L0| ≤ El →
      accumRadiiMidpoint11D t0Num rs gAcc lAcc = (true, gOut, lOut) →
      |gOut.toReal - (B_LO : ℝ) *
          (G0 + (rs.map fun r => r.alpha.toReal * omega11 (r.toReal * t₀)).sum)| ≤
        Eg + 45 * (sumAlphaMag rs : ℝ) ∧
      |lOut.toReal - (B_LO : ℝ) *
          (L0 + (rs.map fun r => 9 * r.alpha.toReal *
            (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀))).sum)| ≤
        El + 585 * (sumAlphaMag rs : ℝ) := by
  intro t₀ rs
  induction rs with
  | nil =>
    intro gAcc lAcc gOut lOut G0 L0 Eg El _ hg hl hacc
    simp only [accumRadiiMidpoint11D, Prod.mk.injEq] at hacc
    rcases hacc with ⟨_, rfl, rfl⟩
    simpa [sumAlphaMag] using And.intro hg hl
  | cons r rest ih =>
    intro gAcc lAcc gOut lOut G0 L0 Eg El hrs hg hl hacc
    unfold checkAllRadii11D at hrs; rw [Bool.and_eq_true] at hrs
    have hr_ok := checkRationalRadius_unpack hrs.1
    unfold accumRadiiMidpoint11D at hacc
    cases hev : evalOm9Om11Nat r.rNum r.rDen r.rHi t0Num with
    | mk ok pair =>
      rcases pair with ⟨om9, om11⟩
      rw [hev] at hacc
      cases ok with
      | false => simp at hacc
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
        have hom := evalOm9Om11Nat_sound hr_ok.1 hr_ok.2.1 hr_ok.2.2.2.1 hr_ok.2.2.2.2 ht0_lo ht0_hi
        dsimp only at hom
        rw [hev] at hom
        rcases hom rfl with ⟨hom9_err, hom11_err⟩
        let gNext := sAdd gAcc (sMul r.alpha om11)
        let lNext := sAdd lAcc (sMul (sMulNat r.alpha 9) (sAdd om9 (sNeg om11)))
        have hgNext :
            |gNext.toReal - (B_LO : ℝ) * (G0 + r.alpha.toReal * omega11 (r.toReal * t₀))| ≤
              Eg + 45 * (r.alpha.mag : ℝ) := by
          have hrew :
              gNext.toReal - (B_LO : ℝ) * (G0 + r.alpha.toReal * omega11 (r.toReal * t₀)) =
              (gAcc.toReal - (B_LO : ℝ) * G0) +
                r.alpha.toReal * (om11.toReal - (B_LO : ℝ) * omega11 (r.toReal * t₀)) := by
            dsimp [gNext]; simp only [sAdd_toReal, sMul_toReal]; ring
          rw [hrew]
          refine (abs_add_le _ _).trans (add_le_add hg ?_)
          rw [abs_mul, abs_sInt_toReal, mul_comm 45]
          exact mul_le_mul_of_nonneg_left hom11_err (Nat.cast_nonneg _)
        have hlNext :
            |lNext.toReal - (B_LO : ℝ) *
                (L0 + 9 * r.alpha.toReal * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀)))| ≤
              El + 585 * (r.alpha.mag : ℝ) := by
          have hrew :
              lNext.toReal - (B_LO : ℝ) *
                  (L0 + 9 * r.alpha.toReal * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀))) =
              (lAcc.toReal - (B_LO : ℝ) * L0) +
                9 * r.alpha.toReal *
                  ((om9.toReal - (B_LO : ℝ) * omega9 (r.toReal * t₀)) -
                   (om11.toReal - (B_LO : ℝ) * omega11 (r.toReal * t₀))) := by
            dsimp [lNext]
            simp only [sAdd_toReal, sMul_toReal, sMulNat_toReal, sNeg_toReal, Nat.cast_ofNat]
            ring
          rw [hrew]
          refine (abs_add_le _ _).trans (add_le_add hl ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9), abs_sInt_toReal]
          have hsub65 :
              |(om9.toReal - (B_LO : ℝ) * omega9 (r.toReal * t₀)) -
               (om11.toReal - (B_LO : ℝ) * omega11 (r.toReal * t₀))| ≤ 65 :=
            (abs_sub _ _).trans ((add_le_add hom9_err hom11_err).trans (by norm_num))
          calc 9 * (r.alpha.mag : ℝ) * _
            _ ≤ 9 * (r.alpha.mag : ℝ) * 65 :=
                mul_le_mul_of_nonneg_left hsub65 (by positivity)
            _ = 585 * (r.alpha.mag : ℝ) := by ring
        have hrec := ih gNext lNext gOut lOut
          (G0 + r.alpha.toReal * omega11 (r.toReal * t₀))
          (L0 + 9 * r.alpha.toReal * (omega9 (r.toReal * t₀) - omega11 (r.toReal * t₀)))
          (Eg + 45 * (r.alpha.mag : ℝ)) (El + 585 * (r.alpha.mag : ℝ))
          hrs.2 hgNext hlNext hacc
        simp only [List.map_cons, List.sum_cons, sumAlphaMag, nat_add_def, Nat.cast_add,
          ← add_assoc] at hrec ⊢
        exact ⟨by linarith only [hrec.1], by linarith only [hrec.2]⟩

theorem checkMidpointAt_sound {cert : GlobalCert11D}
    (hcert : checkGlobalCert11D cert = true) {t0Num hNum : Nat}
    (hmid : checkMidpointAt cert t0Num hNum = true)
    {t : ℝ}
    (ht_lo : ((t0Num : ℝ) - (hNum : ℝ)) / 1024 ≤ t)
    (ht_hi : t ≤ ((t0Num : ℝ) + (hNum : ℝ)) / 1024) :
    0 ≤ cert.toDualProfile t := by
  rcases checkGlobalCert11D_unpack hcert with
    ⟨_, htTail_max, hrads, _, _, _, _, _, hq1, _, hdec, heg, hel, _⟩
  unfold checkMidpointAt at hmid
  by_cases hguard :
      (Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
       Nat.ble (Nat.add t0Num hNum) (Nat.mul cert.tTail T_GRID)) = true
  · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def, nat_mul_def] at hguard
    rcases hguard with ⟨⟨hh1, ht0_lo_grid⟩, ht0_tail⟩
    have ht0_grid : T_GRID ≤ t0Num := by omega
    have ht0_1 : 1 ≤ t0Num := (by unfold T_GRID; norm_num : 1 ≤ T_GRID).trans ht0_grid
    have htLo_grid : T_GRID ≤ t0Num - hNum := by omega
    have htLo1 : 1 ≤ t0Num - hNum := (by unfold T_GRID; norm_num : 1 ≤ T_GRID).trans htLo_grid
    have ht0_max : t0Num ≤ T_TAIL_MAX_NUM := by
      have hm : cert.tTail * T_GRID ≤ T_TAIL_MAX * T_GRID :=
        Nat.mul_le_mul_right T_GRID htTail_max
      unfold T_TAIL_MAX T_GRID at hm
      unfold T_GRID at ht0_tail
      unfold T_TAIL_MAX_NUM
      omega
    generalize hsc1 : evalSinCosNat B_HI t0Num = sc1 at hmid
    cases hsc1_ok : sc1.ok with
    | false => simp [hsc1_ok] at hmid
    | true =>
      simp only [hsc1_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
      cases hev57 : evalOm5Om7Nat 1 1 B_HI t0Num with
      | mk om57Ok pair57 =>
        rcases pair57 with ⟨om5_1, om7_1⟩
        rw [hev57] at hmid
        cases om57Ok with
        | false => simp at hmid
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
          cases hev911 : evalOm9Om11Nat 1 1 B_HI t0Num with
          | mk om911Ok pair911 =>
            rcases pair911 with ⟨om9_1, om11_1_unused⟩
            rw [hev911] at hmid
            cases om911Ok with
            | false => simp at hmid
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
              let tLoNum := Nat.sub t0Num hNum
              let s1 := sSigned (!sc1.sinNeg) sc1.sinMag
              let c1 := sSigned (!sc1.cosNeg) sc1.cosMag
              let sinc1 := sTdivNat (sMulNat s1 T_GRID) t0Num
              let c3_2 := sMulNat cert.c3 2
              let c5_2 := sMulNat cert.c5 2
              let c7_2 := sMulNat cert.c7 2
              let c9_2 := sMulNat cert.c9 2
              let gInit := sAdd (sOfNat (Nat.mul cert.z0_2 B_LO))
                             (sAdd (sMul c3_2 sinc1)
                               (sAdd (sMul c5_2 om5_1)
                                 (sAdd (sMul c7_2 om7_1) (sMul c9_2 om9_1))))
              let lInit := sAdd (sMul c3_2 (sAdd c1 (sNeg sinc1)))
                             (sAdd (sMul (sMulNat c5_2 3) (sAdd sinc1 (sNeg om5_1)))
                               (sAdd (sMul (sMulNat c7_2 5) (sAdd om5_1 (sNeg om7_1)))
                                     (sMul (sMulNat c9_2 7) (sAdd om7_1 (sNeg om9_1)))))
              cases hacc : accumRadiiMidpoint11D t0Num cert.rads gInit lInit with
              | mk radsOk pairApp =>
                rcases pairApp with ⟨gApp, lApp⟩
                change (let (radsOk, gApp, lApp) := accumRadiiMidpoint11D t0Num cert.rads gInit lInit
                  if (!radsOk || gApp.neg) = true then false else _) = true at hmid
                rw [hacc] at hmid
                dsimp only at hmid
                by_cases hbad : (!radsOk || gApp.neg) = true
                · simp [hbad] at hmid
                · have hbad_f : (!radsOk || gApp.neg) = false := Bool.eq_false_iff.mpr hbad
                  rw [hbad_f] at hmid
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq, nat_add_def,
                    nat_mul_def, nat_sub_def] at hmid
                  have hradsOk : radsOk = true := by
                    cases radsOk <;> simp at hbad ⊢
                  have hgApp_neg : gApp.neg = false := by
                    cases hgn : gApp.neg
                    · rfl
                    · exfalso; apply hbad; simp [hgn]
                  subst hradsOk
                  let t₀ : ℝ := (t0Num : ℝ) / 1024
                  let hR : ℝ := (hNum : ℝ) / 1024
                  have ht₀_ge1 : 1 ≤ t₀ := by
                    dsimp [t₀]; unfold T_GRID at ht0_grid
                    have : (1024 : ℝ) ≤ (t0Num : ℝ) := by exact_mod_cast ht0_grid
                    linarith
                  have ht₀_pos : 0 < t₀ := by linarith
                  have ht0NumR_pos : (0 : ℝ) < (t0Num : ℝ) := by exact_mod_cast ht0_1
                  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
                  -- Trigonometric & Bessel bounds at `r = 1`:
                  have htrig1 := evalSinCosNat_sound (rHi := B_HI) (t0Num := t0Num) (r := 1)
                    (by simp) (by linarith) ht0_max (by rw [hsc1]; exact hsc1_ok)
                  dsimp only at htrig1
                  rw [hsc1, one_mul] at htrig1
                  rcases htrig1 with ⟨_, _, hs1_err, hc1_err⟩
                  have hom57 := evalOm5Om7Nat_sound (rNum := 1) (rDen := 1) (rHi := B_HI)
                    le_rfl le_rfl (by simp) (by omega) ht0_1 ht0_max
                  dsimp only at hom57; rw [hev57] at hom57
                  have hom5_1_err : |om5_1.toReal - (B_LO : ℝ) * omega5 t₀| ≤ 290 := by
                    simpa [t₀] using (hom57 rfl).1
                  have hom7_1_err : |om7_1.toReal - (B_LO : ℝ) * omega7 t₀| ≤ 90 := by
                    simpa [t₀] using (hom57 rfl).2
                  have hom911 := evalOm9Om11Nat_sound (rNum := 1) (rDen := 1) (rHi := B_HI)
                    le_rfl le_rfl (by simp) (by omega) ht0_1 ht0_max
                  dsimp only at hom911; rw [hev911] at hom911
                  have hom9_1_err : |om9_1.toReal - (B_LO : ℝ) * omega9 t₀| ≤ 20 := by
                    simpa [t₀] using (hom911 rfl).1
                  have hsinc1_err : |sinc1.toReal - (B_LO : ℝ) * Real.sinc t₀| ≤ 6 := by
                    have htdiv := abs_sTdivNat_sub_div_le (sMulNat s1 T_GRID) ht0_1
                    have hgridR : (T_GRID : ℝ) = 1024 := by unfold T_GRID; norm_num
                    have hsinc_def : Real.sinc t₀ = (Real.sin t₀ * 1024) / (t0Num : ℝ) := by
                      rw [Real.sinc_of_ne_zero ht₀_pos.ne']; dsimp [t₀]; ring
                    have hprop :
                        |(sMulNat s1 T_GRID).toReal / (t0Num : ℝ) - (B_LO : ℝ) * Real.sinc t₀| ≤ 5 := by
                      rw [sMulNat_toReal, hgridR, hsinc_def]
                      have : (s1.toReal * 1024) / (t0Num : ℝ) -
                          (B_LO : ℝ) * ((Real.sin t₀ * 1024) / (t0Num : ℝ)) =
                          ((s1.toReal - (B_LO : ℝ) * Real.sin t₀) * 1024) / (t0Num : ℝ) := by ring
                      rw [this, abs_div, abs_mul, abs_of_pos ht0NumR_pos,
                        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1024), div_le_iff₀ ht0NumR_pos]
                      have ht0_1024 : (1024 : ℝ) ≤ (t0Num : ℝ) := by
                        unfold T_GRID at ht0_grid; exact_mod_cast ht0_grid
                      nlinarith only [hs1_err, ht0_1024]
                    calc |sinc1.toReal - (B_LO : ℝ) * Real.sinc t₀|
                      _ ≤ |sinc1.toReal - (sMulNat s1 T_GRID).toReal / (t0Num : ℝ)| +
                          |(sMulNat s1 T_GRID).toReal / (t0Num : ℝ) - (B_LO : ℝ) * Real.sinc t₀| := by
                          simpa [sinc1] using abs_add_le
                            (sinc1.toReal - (sMulNat s1 T_GRID).toReal / (t0Num : ℝ))
                            ((sMulNat s1 T_GRID).toReal / (t0Num : ℝ) - (B_LO : ℝ) * Real.sinc t₀)
                      _ ≤ 1 + 5 := add_le_add htdiv hprop
                      _ = 6 := by norm_num
                  -- Error bounds on `gInit` and `lInit`:
                  let G_init : ℝ := (cert.z0_2 : ℝ) +
                    (2 * cert.c3.toReal) * Real.sinc t₀ +
                    (2 * cert.c5.toReal) * omega5 t₀ +
                    (2 * cert.c7.toReal) * omega7 t₀ +
                    (2 * cert.c9.toReal) * omega9 t₀
                  let L_init : ℝ :=
                    (2 * cert.c3.toReal) * (Real.cos t₀ - Real.sinc t₀) +
                    3 * (2 * cert.c5.toReal) * (Real.sinc t₀ - omega5 t₀) +
                    5 * (2 * cert.c7.toReal) * (omega5 t₀ - omega7 t₀) +
                    7 * (2 * cert.c9.toReal) * (omega7 t₀ - omega9 t₀)
                  have hc3_2_real : c3_2.toReal = 2 * cert.c3.toReal := by
                    dsimp [c3_2]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
                  have hc5_2_real : c5_2.toReal = 2 * cert.c5.toReal := by
                    dsimp [c5_2]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
                  have hc7_2_real : c7_2.toReal = 2 * cert.c7.toReal := by
                    dsimp [c7_2]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
                  have hc9_2_real : c9_2.toReal = 2 * cert.c9.toReal := by
                    dsimp [c9_2]; rw [sMulNat_toReal, Nat.cast_ofNat]; ring
                  have hgInit_err :
                      |gInit.toReal - (B_LO : ℝ) * G_init| ≤
                        6 * (c3_2.mag : ℝ) + 290 * (c5_2.mag : ℝ) +
                        90 * (c7_2.mag : ℝ) + 20 * (c9_2.mag : ℝ) := by
                    have hrew : gInit.toReal - (B_LO : ℝ) * G_init =
                        c3_2.toReal * (sinc1.toReal - (B_LO : ℝ) * Real.sinc t₀) +
                        (c5_2.toReal * (om5_1.toReal - (B_LO : ℝ) * omega5 t₀) +
                         (c7_2.toReal * (om7_1.toReal - (B_LO : ℝ) * omega7 t₀) +
                          c9_2.toReal * (om9_1.toReal - (B_LO : ℝ) * omega9 t₀))) := by
                      dsimp [gInit, G_init]
                      simp only [sAdd_toReal, sOfNat_toReal, sMul_toReal, Nat.cast_mul,
                        hc3_2_real, hc5_2_real, hc7_2_real, hc9_2_real]
                      ring
                    have hrhs_assoc :
                        6 * (c3_2.mag : ℝ) + 290 * (c5_2.mag : ℝ) +
                          90 * (c7_2.mag : ℝ) + 20 * (c9_2.mag : ℝ) =
                        6 * (c3_2.mag : ℝ) +
                          (290 * (c5_2.mag : ℝ) + (90 * (c7_2.mag : ℝ) + 20 * (c9_2.mag : ℝ))) := by
                      ring
                    rw [hrew, hrhs_assoc]
                    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                    · rw [abs_mul, abs_sInt_toReal, mul_comm 6]
                      exact mul_le_mul_of_nonneg_left hsinc1_err (Nat.cast_nonneg _)
                    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                      · rw [abs_mul, abs_sInt_toReal, mul_comm 290]
                        exact mul_le_mul_of_nonneg_left hom5_1_err (Nat.cast_nonneg _)
                      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                        · rw [abs_mul, abs_sInt_toReal, mul_comm 90]
                          exact mul_le_mul_of_nonneg_left hom7_1_err (Nat.cast_nonneg _)
                        · rw [abs_mul, abs_sInt_toReal, mul_comm 20]
                          exact mul_le_mul_of_nonneg_left hom9_1_err (Nat.cast_nonneg _)
                  have hlInit_err :
                      |lInit.toReal - (B_LO : ℝ) * L_init| ≤
                        11 * (c3_2.mag : ℝ) + 888 * (c5_2.mag : ℝ) +
                        1900 * (c7_2.mag : ℝ) + 770 * (c9_2.mag : ℝ) := by
                    have hrew : lInit.toReal - (B_LO : ℝ) * L_init =
                        c3_2.toReal * ((c1.toReal - (B_LO : ℝ) * Real.cos t₀) -
                          (sinc1.toReal - (B_LO : ℝ) * Real.sinc t₀)) +
                        (3 * c5_2.toReal * ((sinc1.toReal - (B_LO : ℝ) * Real.sinc t₀) -
                          (om5_1.toReal - (B_LO : ℝ) * omega5 t₀)) +
                         (5 * c7_2.toReal * ((om5_1.toReal - (B_LO : ℝ) * omega5 t₀) -
                           (om7_1.toReal - (B_LO : ℝ) * omega7 t₀)) +
                          7 * c9_2.toReal * ((om7_1.toReal - (B_LO : ℝ) * omega7 t₀) -
                           (om9_1.toReal - (B_LO : ℝ) * omega9 t₀)))) := by
                      dsimp [lInit, L_init]
                      simp only [sAdd_toReal, sMul_toReal, sMulNat_toReal, sNeg_toReal,
                        Nat.cast_ofNat, hc3_2_real, hc5_2_real, hc7_2_real, hc9_2_real]
                      ring
                    have hrhs_assoc :
                        11 * (c3_2.mag : ℝ) + 888 * (c5_2.mag : ℝ) +
                          1900 * (c7_2.mag : ℝ) + 770 * (c9_2.mag : ℝ) =
                        11 * (c3_2.mag : ℝ) +
                          (888 * (c5_2.mag : ℝ) + (1900 * (c7_2.mag : ℝ) + 770 * (c9_2.mag : ℝ))) := by
                      ring
                    rw [hrew, hrhs_assoc]
                    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                    · rw [abs_mul, abs_sInt_toReal]
                      have h11 : |(c1.toReal - (B_LO : ℝ) * Real.cos t₀) -
                          (sinc1.toReal - (B_LO : ℝ) * Real.sinc t₀)| ≤ 11 :=
                        (abs_sub _ _).trans ((add_le_add hc1_err hsinc1_err).trans (by norm_num))
                      calc (c3_2.mag : ℝ) * _ ≤ (c3_2.mag : ℝ) * 11 :=
                          mul_le_mul_of_nonneg_left h11 (Nat.cast_nonneg _)
                        _ = 11 * (c3_2.mag : ℝ) := by ring
                    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                      · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_sInt_toReal]
                        have h296 : |(sinc1.toReal - (B_LO : ℝ) * Real.sinc t₀) -
                            (om5_1.toReal - (B_LO : ℝ) * omega5 t₀)| ≤ 296 :=
                          (abs_sub _ _).trans ((add_le_add hsinc1_err hom5_1_err).trans (by norm_num))
                        calc 3 * (c5_2.mag : ℝ) * _ ≤ 3 * (c5_2.mag : ℝ) * 296 :=
                            mul_le_mul_of_nonneg_left h296 (by positivity)
                          _ = 888 * (c5_2.mag : ℝ) := by ring
                      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                        · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), abs_sInt_toReal]
                          have h380 : |(om5_1.toReal - (B_LO : ℝ) * omega5 t₀) -
                              (om7_1.toReal - (B_LO : ℝ) * omega7 t₀)| ≤ 380 :=
                            (abs_sub _ _).trans ((add_le_add hom5_1_err hom7_1_err).trans (by norm_num))
                          calc 5 * (c7_2.mag : ℝ) * _ ≤ 5 * (c7_2.mag : ℝ) * 380 :=
                              mul_le_mul_of_nonneg_left h380 (by positivity)
                            _ = 1900 * (c7_2.mag : ℝ) := by ring
                        · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7), abs_sInt_toReal]
                          have h110 : |(om7_1.toReal - (B_LO : ℝ) * omega7 t₀) -
                              (om9_1.toReal - (B_LO : ℝ) * omega9 t₀)| ≤ 110 :=
                            (abs_sub _ _).trans ((add_le_add hom7_1_err hom9_1_err).trans (by norm_num))
                          calc 7 * (c9_2.mag : ℝ) * _ ≤ 7 * (c9_2.mag : ℝ) * 110 :=
                              mul_le_mul_of_nonneg_left h110 (by positivity)
                            _ = 770 * (c9_2.mag : ℝ) := by ring
                  have ⟨hgApp_err0, hlApp_err0⟩ :=
                    accumRadiiMidpoint11D_sound ht0_1 ht0_max cert.rads gInit lInit gApp lApp
                      G_init L_init
                      (6 * (c3_2.mag : ℝ) + 290 * (c5_2.mag : ℝ) +
                        90 * (c7_2.mag : ℝ) + 20 * (c9_2.mag : ℝ))
                      (11 * (c3_2.mag : ℝ) + 888 * (c5_2.mag : ℝ) +
                        1900 * (c7_2.mag : ℝ) + 770 * (c9_2.mag : ℝ))
                      hrads hgInit_err hlInit_err hacc
                  have hgApp_err : |gApp.toReal - (B_LO : ℝ) * cert.scaledRadial t₀| ≤ (cert.errG : ℝ) := by
                    have hegR : 6 * (c3_2.mag : ℝ) + 290 * (c5_2.mag : ℝ) +
                        90 * (c7_2.mag : ℝ) + 20 * (c9_2.mag : ℝ) +
                        45 * (sumAlphaMag cert.rads : ℝ) ≤ (cert.errG : ℝ) := by exact_mod_cast heg
                    exact hgApp_err0.trans hegR
                  have hlApp_err : |lApp.toReal - (B_LO : ℝ) * cert.scaledRadialSlope t₀| ≤ (cert.errL : ℝ) := by
                    have helR : 11 * (c3_2.mag : ℝ) + 888 * (c5_2.mag : ℝ) +
                        1900 * (c7_2.mag : ℝ) + 770 * (c9_2.mag : ℝ) +
                        585 * (sumAlphaMag cert.rads : ℝ) ≤ (cert.errL : ℝ) := by exact_mod_cast hel
                    exact hlApp_err0.trans helR
                  have hgApp_mag : gApp.toReal = (gApp.mag : ℝ) := by
                    unfold SInt.toReal; simp [hgApp_neg]
                  have hg_lower : (gApp.mag : ℝ) - (cert.errG : ℝ) ≤ (B_LO : ℝ) * cert.scaledRadial t₀ := by
                    have := (abs_le.mp hgApp_err).2
                    linarith only [this, hgApp_mag]
                  have hl_upper : (B_LO : ℝ) * |cert.scaledRadialSlope t₀| ≤
                      (lApp.mag : ℝ) + (cert.errL : ℝ) := by
                    have h1 : |(B_LO : ℝ) * cert.scaledRadialSlope t₀| ≤
                        |lApp.toReal| + |lApp.toReal - (B_LO : ℝ) * cert.scaledRadialSlope t₀| := by
                      have : (B_LO : ℝ) * cert.scaledRadialSlope t₀ =
                          lApp.toReal - (lApp.toReal - (B_LO : ℝ) * cert.scaledRadialSlope t₀) := by ring
                      conv_lhs => rw [this]
                      exact abs_sub _ _
                    rw [abs_mul, abs_of_pos hBLO_pos, abs_sInt_toReal] at h1
                    exact h1.trans (add_le_add le_rfl hlApp_err)
                  -- Effective 2nd-order Taylor curvature `mEff = minNat mDecay cert.mQuadUb`:
                  let mDecay : Nat := cdivNat
                    (T_GRID * c3_2.mag * ((t0Num - hNum) + 4 * T_GRID) +
                     2 * (T_GRID * T_GRID) * cert.mDecayC2)
                    (2 * ((t0Num - hNum) * (t0Num - hNum)))
                  let mEff : Nat := minNat mDecay cert.mQuadUb
                  have ht_abs : |t - t₀| ≤ hR := by
                    dsimp [t₀, hR]; rw [abs_le]
                    constructor <;> linarith only [ht_lo, ht_hi]
                  have ht_sq : (t - t₀) ^ 2 ≤ hR ^ 2 :=
                    sq_le_sq.mpr (by rwa [abs_of_nonneg (by dsimp [hR]; positivity : 0 ≤ hR)])
                  have htay :
                      |cert.scaledRadial t -
                        (cert.scaledRadial t₀ + cert.scaledRadialSlope t₀ * ((t - t₀) / t₀))| ≤
                      (mEff : ℝ) * hR ^ 2 := by
                    dsimp only [mEff]
                    unfold minNat
                    by_cases hcmp : mDecay ≤ cert.mQuadUb
                    · simp only [Nat.ble_eq.mpr hcmp, ↓reduceIte]
                      have hle_t0 : hNum ≤ t0Num := by omega
                      have ht₀_ge_lo : ((t0Num - hNum : Nat) : ℝ) / 1024 ≤ t₀ := by
                        dsimp [t₀]; rw [Nat.cast_sub hle_t0]; linarith [Nat.cast_nonneg (α := ℝ) hNum]
                      have ht_ge_lo : ((t0Num - hNum : Nat) : ℝ) / 1024 ≤ t := by
                        rw [Nat.cast_sub hle_t0]; exact ht_lo
                      exact (scaledRadial_taylor1_sub_le_decay cert hrads hdec htLo1 ht₀_ge_lo ht_ge_lo).trans
                        (mul_le_mul_of_nonneg_left ht_sq (Nat.cast_nonneg _))
                    · have hble_f : Nat.ble mDecay cert.mQuadUb = false :=
                        Bool.eq_false_iff.mpr (fun h => hcmp (Nat.ble_eq.mp h))
                      simp only [hble_f, Bool.false_eq_true, ↓reduceIte]
                      have hq1R :
                          (calcMQuadUb c3_2.mag c5_2.mag c7_2.mag c9_2.mag cert.rads : ℝ) ≤
                            (cert.mQuadUb : ℝ) := by exact_mod_cast hq1
                      exact (scaledRadial_taylor1_sub_le_quad cert hrads ht₀_pos t).trans
                        (mul_le_mul hq1R ht_sq (sq_nonneg _) (Nat.cast_nonneg _))
                  have hsl_abs :
                      |cert.scaledRadialSlope t₀ * ((t - t₀) / t₀)| ≤
                        |cert.scaledRadialSlope t₀| * ((hNum : ℝ) / (t0Num : ℝ)) := by
                    rw [abs_mul, abs_div, abs_of_pos ht₀_pos]
                    have hratio : hR / t₀ = (hNum : ℝ) / (t0Num : ℝ) := by
                      dsimp [hR, t₀]; field_simp [ht0NumR_pos.ne']
                    rw [← hratio]
                    exact mul_le_mul_of_nonneg_left
                      (div_le_div_of_nonneg_right ht_abs ht₀_pos.le) (abs_nonneg _)
                  have hG_lower :
                      cert.scaledRadial t₀ - |cert.scaledRadialSlope t₀| * ((hNum : ℝ) / (t0Num : ℝ)) -
                        (mEff : ℝ) * hR ^ 2 ≤ cert.scaledRadial t := by
                    have htay_lo := (abs_le.mp htay).1
                    have hsl_lo := (abs_le.mp hsl_abs).1
                    linarith
                  -- Multiply by `(B_LO : ℝ) * (t0Num : ℝ) > 0`:
                  have hmul_pos : 0 < (B_LO : ℝ) * (t0Num : ℝ) := mul_pos hBLO_pos ht0NumR_pos
                  have hquad_cdiv :
                      (B_LO : ℝ) * (t0Num : ℝ) * ((mEff : ℝ) * hR ^ 2) ≤
                        (cdivNat (B_LO * t0Num * mEff * hNum * hNum) (T_GRID * T_GRID) : ℝ) := by
                    have heq_q :
                        (B_LO : ℝ) * (t0Num : ℝ) * ((mEff : ℝ) * hR ^ 2) =
                          (((B_LO * t0Num * mEff * hNum * hNum) : Nat) : ℝ) /
                            (((T_GRID * T_GRID) : Nat) : ℝ) := by
                      dsimp [hR]; unfold T_GRID; push_cast; ring
                    rw [heq_q]
                    exact div_le_cdivNat _ _ (by unfold T_GRID; norm_num)
                  have hmidR :
                      (t0Num : ℝ) * (cert.errG : ℝ) +
                        ((hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) +
                          (cdivNat (B_LO * t0Num * mEff * hNum * hNum) (T_GRID * T_GRID) : ℝ)) ≤
                        (t0Num : ℝ) * (gApp.mag : ℝ) := by exact_mod_cast hmid
                  have hscaled_prod_nn : 0 ≤ (B_LO : ℝ) * (t0Num : ℝ) * cert.scaledRadial t := by
                    have hterm1 :
                        (t0Num : ℝ) * ((gApp.mag : ℝ) - (cert.errG : ℝ)) ≤
                          (B_LO : ℝ) * (t0Num : ℝ) * cert.scaledRadial t₀ := by
                      have := mul_le_mul_of_nonneg_left hg_lower ht0NumR_pos.le
                      linarith
                    have hterm2 :
                        (B_LO : ℝ) * (t0Num : ℝ) *
                          (|cert.scaledRadialSlope t₀| * ((hNum : ℝ) / (t0Num : ℝ))) ≤
                        (hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) := by
                      have hid :
                          (B_LO : ℝ) * (t0Num : ℝ) *
                            (|cert.scaledRadialSlope t₀| * ((hNum : ℝ) / (t0Num : ℝ))) =
                          (hNum : ℝ) * ((B_LO : ℝ) * |cert.scaledRadialSlope t₀|) := by
                        field_simp [ht0NumR_pos.ne']
                      rw [hid]
                      exact mul_le_mul_of_nonneg_left hl_upper (Nat.cast_nonneg _)
                    have hprod_lo := mul_le_mul_of_nonneg_left hG_lower hmul_pos.le
                    linarith only [hmidR, hterm1, hterm2, hquad_cdiv, hprod_lo]
                  have hsc_nn : 0 ≤ cert.scaledRadial t :=
                    nonneg_of_mul_nonneg_right hscaled_prod_nn hmul_pos
                  rw [scaledRadial_eq_mul_toDualProfile hcert t] at hsc_nn
                  exact nonneg_of_mul_nonneg_right hsc_nn (by unfold W2_DEN; positivity)
  · have hgf : (Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
        Nat.ble (Nat.add t0Num hNum) (Nat.mul cert.tTail T_GRID)) = false :=
      Bool.eq_false_iff.mpr hguard
    rw [hgf] at hmid
    simp at hmid

/-- **Soundness of `checkBandChain` on `[cur / 1024, targetEnd / 1024)`**. -/
theorem checkBandChain_sound {cert : GlobalCert11D}
    (hcert : checkGlobalCert11D cert = true) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      checkBandChain cert cur targetEnd hs = true →
      ∀ {t : ℝ}, (cur : ℝ) / 1024 ≤ t → t < (targetEnd : ℝ) / 1024 →
        0 ≤ cert.toDualProfile t := by
  intro cur targetEnd hs
  induction hs generalizing cur with
  | nil =>
    intro hchain t hlo hhi
    unfold checkBandChain at hchain
    simp only [nat_beq_def, beq_iff_eq] at hchain
    subst hchain
    linarith
  | cons h rest ih =>
    intro hchain t hlo hhi
    unfold checkBandChain at hchain
    simp only [Bool.and_eq_true, nat_add_def, nat_mul_def] at hchain
    rcases hchain with ⟨⟨_, hmid⟩, hrest⟩
    rcases le_or_gt t (((cur + 2 * h : Nat) : ℝ) / 1024) with hle | hgt
    · refine checkMidpointAt_sound hcert hmid ?_ ?_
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

/-- **Master Covered-Interval Certificate Soundness Theorem in `ℝ¹¹`**:
Given `checkGlobalCert11D cert = true` and certified nonnegativity of `cert.toDualProfile` across
`[1024 / 1024, (cert.tTail * 1024) / 1024)`, the dual profile satisfies `1 ≤ cert.toDualProfile 0`
and `0 ≤ cert.toDualProfile t` for all `t > 0`, yielding the unconditional measurable upper density
bound `unitDistanceSupremeDensity ≤ cert.bBoundNum / W_DEN`. -/
theorem unitDistanceSupremeDensity_le_of_covered {cert : GlobalCert11D}
    (hg : checkGlobalCert11D cert = true)
    (hmid : ∀ {t : ℝ}, (1024 : ℝ) / 1024 ≤ t → t < ((cert.tTail * 1024 : Nat) : ℝ) / 1024 →
      0 ≤ cert.toDualProfile t) :
    unitDistanceSupremeDensity ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by
  have hB_nn : 0 ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by unfold W_DEN; positivity
  refine unitDistanceSupremeDensity_le_of_dualProfile hB_nn
    (cert.c11.toReal / (W_DEN : ℝ))
    (cert.c9.toReal / (W_DEN : ℝ))
    (cert.c7.toReal / (W_DEN : ℝ))
    (cert.c5.toReal / (W_DEN : ℝ))
    (cert.c3.toReal / (W_DEN : ℝ))
    0
    (cert.cuts.map RawPlanarCut.toPlanarCut)
    (toDualProfile_zero_ge_one hg) ?_
  intro t ht
  change 0 ≤ cert.toDualProfile t
  rcases le_or_gt t 1 with ht1 | ht_gt1
  · exact toDualProfile_nonneg_near_origin hg ht ht1
  · rcases lt_or_ge t (cert.tTail : ℝ) with ht_lt_tail | ht_ge_tail
    · refine hmid (by linarith) ?_
      push_cast; linarith
    · exact toDualProfile_nonneg_tail hg ht_ge_tail

/-- **Measurable Set Upper Density Companion Bound in `ℝ¹¹`**:
For any null-measurable unit-distance-avoiding set `A ⊆ ℝ¹¹`,
`upperCubeDensity A ≤ cert.bBoundNum / W_DEN`. -/
theorem upperCubeDensity_le_of_covered {cert : GlobalCert11D}
    (hg : checkGlobalCert11D cert = true)
    (hmid : ∀ {t : ℝ}, (1024 : ℝ) / 1024 ≤ t → t < ((cert.tTail * 1024 : Nat) : ℝ) / 1024 →
      0 ≤ cert.toDualProfile t)
    {A : Set Space11} (hA_meas : MeasureTheory.NullMeasurableSet A MeasureTheory.volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by
  have hB_nn : 0 ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) := by unfold W_DEN; positivity
  refine upperCubeDensity_le_of_dualProfile hB_nn
    (cert.c11.toReal / (W_DEN : ℝ))
    (cert.c9.toReal / (W_DEN : ℝ))
    (cert.c7.toReal / (W_DEN : ℝ))
    (cert.c5.toReal / (W_DEN : ℝ))
    (cert.c3.toReal / (W_DEN : ℝ))
    0
    (cert.cuts.map RawPlanarCut.toPlanarCut)
    (toDualProfile_zero_ge_one hg) ?_ hA_meas hA_avoid
  intro t ht
  change 0 ≤ cert.toDualProfile t
  rcases le_or_gt t 1 with ht1 | ht_gt1
  · exact toDualProfile_nonneg_near_origin hg ht ht1
  · rcases lt_or_ge t (cert.tTail : ℝ) with ht_lt_tail | ht_ge_tail
    · refine hmid (by linarith) ?_
      push_cast; linarith
    · exact toDualProfile_nonneg_tail hg ht_ge_tail

end

end TruthMines.UnitDistanceDensity11D
