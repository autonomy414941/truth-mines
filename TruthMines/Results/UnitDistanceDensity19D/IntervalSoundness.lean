module

public import TruthMines.Core.Verification.TrigHornerSoundness
public import TruthMines.Core.Verification.BesselIntervalSoundness
public import TruthMines.Results.UnitDistanceDensity19D.IntervalChecker
public import TruthMines.Results.UnitDistanceDensity19D.SphericalProfiles
public import TruthMines.Results.UnitDistanceDensity19D.SpectralDual

/-!
# Soundness of the 19D Fixed-Point Spherical Bessel and Hypermetric Interval Verifier

Bridges the pure-`Nat` / `Bool` / `SInt` checks of `IntervalChecker.lean` to the real-analytic
19D dual profile `dualProfile19D` of `SpectralDual.lean`:

1. `realG_eq_w2_mul_realDual19D`: when `checkGlobalCert19D cert = true`, the doubled-scale radial
   sum `realG cert t` equals `2 * 10¹² * realDual19D cert t`.
2. Zero-frequency normalization `1 ≤ realDual19D cert 0`, near-origin positivity on `(0, 1]`,
   monotone polynomial tail bounds `omUb19D_sound`, and `[tTail, ∞)` asymptotic tail positivity.
3. Fixed-point evaluation error `≤ 35` ulps at scale `B_EVAL = 2^37` for `evalOmPair19D` across
   both the `(0, 11)` 30-term Horner regime and the `[11, ∞)` range-reduced trigonometric regime.
4. Second-order Lagrange Taylor midpoint soundness `checkMidpointAt19D_sound`, band chaining
   `checkBandChain19D_sound`, and the global density theorem
   `unitDistanceSupremeDensity_le_of_covered19D`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity19D

noncomputable section

open MeasureTheory
open TruthMines.Core.Verification.KernelFixedPoint
open TruthMines.Core.Geometry.TorusSpectralDual
open TruthMines.Core.Geometry.SphericalRotationalAverage
open TruthMines.Core.Verification.BesselIntervalSoundness

private theorem abs_sum9_le (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ) :
    |x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9| ≤
      |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| + |x9| := by
  linarith [abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) x9,
    abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7) x8,
    abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7,
    abs_add_le (x1 + x2 + x3 + x4 + x5) x6,
    abs_add_le (x1 + x2 + x3 + x4) x5,
    abs_add_le (x1 + x2 + x3) x4,
    abs_add_le (x1 + x2) x3,
    abs_add_le x1 x2]

/-! ## Section 1: Real Semantics and `checkGlobalCert19D` Aggregation Bridge -/

/-- Real collinear planar hypermetric cut corresponding to `c : CollinearTripleCut`. -/
def toRealCut (c : CollinearTripleCut) : PlanarHypermetricCut :=
  mkCollinearCut
    ((c.iNum : ℝ) / (c.coordDen : ℝ))
    ((c.jNum : ℝ) / (c.coordDen : ℝ))
    ((c.weightNum : ℝ) / (W_DEN : ℝ))
    (by unfold W_DEN; positivity)

/-- Real hypermetric cut list corresponding to `cuts : List CollinearTripleCut`. -/
def realCuts (cuts : List CollinearTripleCut) : List PlanarHypermetricCut :=
  cuts.map toRealCut

/-- Real 19D dual profile associated with `cert : GlobalCert19D`. -/
def realDual19D (cert : GlobalCert19D) (t : ℝ) : ℝ :=
  dualProfile19D
    ((cert.bBoundNum : ℝ) / (W_DEN : ℝ))
    (cert.c19.toReal / (W_DEN : ℝ))
    (cert.c17.toReal / (W_DEN : ℝ))
    (cert.c15.toReal / (W_DEN : ℝ))
    (cert.c13.toReal / (W_DEN : ℝ))
    (cert.c11.toReal / (W_DEN : ℝ))
    (cert.c9.toReal / (W_DEN : ℝ))
    (cert.c7.toReal / (W_DEN : ℝ))
    (cert.c5.toReal / (W_DEN : ℝ))
    (cert.c3.toReal / (W_DEN : ℝ))
    (realCuts cert.cuts) t

/-- Aggregated `Ω₁₉` sum over `rads` at doubled scale `W2_DEN = 2 * W_DEN`. -/
def realRadiiSum (rads : List RationalRadius) (t : ℝ) : ℝ :=
  match rads with
  | [] => 0
  | r :: rs =>
    r.alpha.toReal * sphericalOmega 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t) +
      realRadiiSum rs t

/-- Doubled-scale (`W2_DEN = 2 * 10¹²`) real radial profile `G(t) = 2 * 10¹² * H(t)`. -/
def realG (cert : GlobalCert19D) (t : ℝ) : ℝ :=
  (cert.zZeroScaled : ℝ) +
    (sMulNat cert.c3 2).toReal * sphericalOmega 3 t +
    (sMulNat cert.c5 2).toReal * sphericalOmega 5 t +
    (sMulNat cert.c7 2).toReal * sphericalOmega 7 t +
    (sMulNat cert.c9 2).toReal * sphericalOmega 9 t +
    (sMulNat cert.c11 2).toReal * sphericalOmega 11 t +
    (sMulNat cert.c13 2).toReal * sphericalOmega 13 t +
    (sMulNat cert.c15 2).toReal * sphericalOmega 15 t +
    (sMulNat cert.c17 2).toReal * sphericalOmega 17 t +
    realRadiiSum cert.rads t

theorem checkRationalRadius_sound {r : RationalRadius} (h : checkRationalRadius r = true) :
    1 ≤ r.rNum ∧ 1 ≤ r.rDen ∧ 1 ≤ r.rHi ∧
    0 < ((r.rNum : ℝ) / (r.rDen : ℝ)) ∧
    (r.rHi : ℝ) ≤ (B_HI : ℝ) * ((r.rNum : ℝ) / (r.rDen : ℝ)) ∧
    (B_HI : ℝ) * ((r.rNum : ℝ) / (r.rDen : ℝ)) ≤ (r.rHi : ℝ) + 1 := by
  unfold checkRationalRadius at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_mul_def, nat_add_def] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have hnum_pos : (0 : ℝ) < (r.rNum : ℝ) := by exact_mod_cast h1
  have hden_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast h2
  have h4r : (r.rHi : ℝ) * (r.rDen : ℝ) ≤ (B_HI : ℝ) * (r.rNum : ℝ) := by exact_mod_cast h4
  have h5r : (B_HI : ℝ) * (r.rNum : ℝ) ≤ ((r.rHi : ℝ) + 1) * (r.rDen : ℝ) := by exact_mod_cast h5
  refine ⟨h1, h2, h3, div_pos hnum_pos hden_pos, ?_, ?_⟩
  · rw [mul_div_assoc', le_div_iff₀ hden_pos]; exact h4r
  · rw [mul_div_assoc', div_le_iff₀ hden_pos]; exact h5r

theorem checkAllRadii_mem {rads : List RationalRadius} (h : checkAllRadii rads = true) :
    ∀ r ∈ rads, checkRationalRadius r = true := by
  induction rads with
  | nil => intro _ hm; simp at hm
  | cons r rs ih =>
    unfold checkAllRadii at h
    rw [Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact h.1
    · exact ih h.2 x hrest

def unitBaseSum (val t : ℝ) : List RationalRadius → ℝ
  | [] => 0
  | r :: rs =>
    (if r.rNum = r.rDen then val * sphericalOmega 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t)
     else 0) + unitBaseSum val t rs

private theorem unitBaseSum_eq_zero_of_count_zero (val t : ℝ) :
    ∀ (rs : List RationalRadius), countUnitRadii rs = 0 → unitBaseSum val t rs = 0
  | [], _ => rfl
  | r :: rs, hc => by
    unfold countUnitRadii at hc
    simp only [nat_add_def] at hc
    by_cases heq : r.rNum = r.rDen
    · simp [heq] at hc
    · have hbeq : Nat.beq r.rNum r.rDen = false :=
        Bool.eq_false_iff.mpr (fun h => heq (Nat.beq_eq.mp h))
      rw [hbeq] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hc
      simp [unitBaseSum, heq, unitBaseSum_eq_zero_of_count_zero val t rs hc]

private theorem unitBaseSum_eq_of_count_one (val t : ℝ) :
    ∀ (rs : List RationalRadius),
      checkAllRadii rs = true → countUnitRadii rs = 1 →
      unitBaseSum val t rs = val * sphericalOmega 19 t
  | [], _, hc => by simp [countUnitRadii] at hc
  | r :: rs, hall, hc => by
    unfold checkAllRadii at hall
    rw [Bool.and_eq_true] at hall
    unfold countUnitRadii at hc
    simp only [nat_add_def] at hc
    by_cases heq : r.rNum = r.rDen
    · have hbeq : Nat.beq r.rNum r.rDen = true := Nat.beq_eq.mpr heq
      rw [hbeq] at hc
      simp only [↓reduceIte] at hc
      have hc0 : countUnitRadii rs = 0 := by omega
      have hden1 : 1 ≤ r.rDen := (checkRationalRadius_sound hall.1).2.1
      have hden_ne : (r.rDen : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast hden1
        exact this.ne'
      simp only [unitBaseSum, heq, ↓reduceIte, div_self hden_ne, one_mul,
        unitBaseSum_eq_zero_of_count_zero val t rs hc0, add_zero]
    · have hbeq : Nat.beq r.rNum r.rDen = false :=
        Bool.eq_false_iff.mpr (fun h => heq (Nat.beq_eq.mp h))
      rw [hbeq] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hc
      simp only [unitBaseSum, heq, ↓reduceIte, zero_add]
      exact unitBaseSum_eq_of_count_one val t rs hall.2 hc

def indexedDeltaSum (targetIdx : Nat) (val t : ℝ) :
    Nat → List RationalRadius → ℝ
  | _, [] => 0
  | idx, r :: rs =>
    (if idx = targetIdx then val * sphericalOmega 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t)
     else 0) + indexedDeltaSum targetIdx val t (idx + 1) rs

private theorem indexedDeltaSum_eq_zero_of_gt (targetIdx : Nat) (val t : ℝ) :
    ∀ (rs : List RationalRadius) (idx : Nat),
      targetIdx < idx → indexedDeltaSum targetIdx val t idx rs = 0
  | [], _, _ => rfl
  | r :: rs, idx, hgt => by
    have hne : idx ≠ targetIdx := Nat.ne_of_gt hgt
    simp [indexedDeltaSum, hne,
      indexedDeltaSum_eq_zero_of_gt targetIdx val t rs (idx + 1) (by omega)]

private theorem indexedDeltaSum_eq_of_getElem? (targetIdx : Nat) (val t : ℝ) :
    ∀ (rs : List RationalRadius) (idx : Nat) {r₀ : RationalRadius},
      idx ≤ targetIdx → rs[targetIdx - idx]? = some r₀ →
      indexedDeltaSum targetIdx val t idx rs =
        val * sphericalOmega 19 (((r₀.rNum : ℝ) / (r₀.rDen : ℝ)) * t)
  | [], idx, _, _, hget => by simp at hget
  | r :: rs, idx, r₀, hle, hget => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [Nat.sub_self] at hget
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [indexedDeltaSum, indexedDeltaSum_eq_zero_of_gt idx val t rs (idx + 1) (by omega)]
    · have hne : idx ≠ targetIdx := Nat.ne_of_lt hlt
      have hsub : targetIdx - idx = (targetIdx - (idx + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ] at hget
      simp only [indexedDeltaSum, hne, ↓reduceIte, zero_add]
      exact indexedDeltaSum_eq_of_getElem? targetIdx val t rs (idx + 1) (by omega) hget

private theorem checkRadiusMatch_eval {rads : List RationalRadius}
    (hall : checkAllRadii rads = true) {idx num den : Nat} (hden : 1 ≤ den)
    (hm : checkRadiusMatch rads idx num den = true) (val t : ℝ) :
    indexedDeltaSum idx val t 0 rads =
      val * sphericalOmega 19 (((num : ℝ) / (den : ℝ)) * t) := by
  unfold checkRadiusMatch at hm
  rw [listNthNat_zero] at hm
  cases hget : rads[idx]? with
  | none => rw [hget] at hm; simp at hm
  | some r₀ =>
    rw [hget] at hm
    dsimp only at hm
    rw [Nat.beq_eq, nat_mul_def] at hm
    have hmem : r₀ ∈ rads := List.mem_of_getElem? hget
    have hr₀ := checkRationalRadius_sound (checkAllRadii_mem hall r₀ hmem)
    have hrDen_pos : (0 : ℝ) < (r₀.rDen : ℝ) := by exact_mod_cast hr₀.2.1
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
    have hm_real : (r₀.rNum : ℝ) * (den : ℝ) = (num : ℝ) * (r₀.rDen : ℝ) := by exact_mod_cast hm
    have hratio : (r₀.rNum : ℝ) / (r₀.rDen : ℝ) = (num : ℝ) / (den : ℝ) := by
      rw [div_eq_div_iff hrDen_pos.ne' hden_pos.ne']
      linarith
    have heval := indexedDeltaSum_eq_of_getElem? idx val t rads 0 (Nat.zero_le idx)
      (by simpa using hget)
    rwa [hratio] at heval

def cutsIndexedSum (t : ℝ) (idx : Nat) (rs : List RationalRadius) :
    List CollinearTripleCut → ℝ
  | [] => 0
  | c :: cs =>
    let w2 : ℝ := (2 * c.weightNum : Nat)
    (indexedDeltaSum c.idx1 w2 t idx rs +
      indexedDeltaSum c.idx2 w2 t idx rs +
      indexedDeltaSum c.idxSum (-w2) t idx rs) +
    cutsIndexedSum t idx rs cs

private theorem allCutsAlpha2At_toReal_mul (idx : Nat) (x : ℝ) :
    ∀ (cuts : List CollinearTripleCut),
      (allCutsAlpha2At idx cuts).toReal * x =
        match cuts with
        | [] => 0
        | c :: cs =>
          let w2 : ℝ := (2 * c.weightNum : Nat)
          ((if idx = c.idx1 then w2 * x else 0) +
            (if idx = c.idx2 then w2 * x else 0) +
            (if idx = c.idxSum then (-w2) * x else 0)) +
          (allCutsAlpha2At idx cs).toReal * x
  | [] => by simp [allCutsAlpha2At]
  | c :: cs => by
    simp only [allCutsAlpha2At, cutAlpha2At, sAdd_toReal, add_mul]
    congr 1
    have h1 : (if Nat.beq idx c.idx1 then sOfNat (Nat.mul 2 c.weightNum) else sZero).toReal * x =
        if idx = c.idx1 then ((2 * c.weightNum : Nat) : ℝ) * x else 0 := by
      by_cases h : idx = c.idx1 <;> simp [h]
    have h2 : (if Nat.beq idx c.idx2 then sOfNat (Nat.mul 2 c.weightNum) else sZero).toReal * x =
        if idx = c.idx2 then ((2 * c.weightNum : Nat) : ℝ) * x else 0 := by
      by_cases h : idx = c.idx2 <;> simp [h]
    have h3 : (if Nat.beq idx c.idxSum then sNegNat (Nat.mul 2 c.weightNum) else sZero).toReal * x =
        if idx = c.idxSum then (-((2 * c.weightNum : Nat) : ℝ)) * x else 0 := by
      by_cases h : idx = c.idxSum <;> simp [h]
    rw [h1, h2, h3]
    ring

private theorem cutsIndexedSum_cons (t : ℝ) (idx : Nat) (r : RationalRadius)
    (rs : List RationalRadius) :
    ∀ (cuts : List CollinearTripleCut),
      cutsIndexedSum t idx (r :: rs) cuts =
        (allCutsAlpha2At idx cuts).toReal *
          sphericalOmega 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t) +
        cutsIndexedSum t (idx + 1) rs cuts
  | [] => by simp [cutsIndexedSum, allCutsAlpha2At]
  | c :: cs => by
    rw [allCutsAlpha2At_toReal_mul idx _ (c :: cs)]
    simp only [cutsIndexedSum, indexedDeltaSum, cutsIndexedSum_cons t idx r rs cs]
    ring

private theorem checkRadiiAggregation_sound (c19Scaled : SInt)
    (cuts : List CollinearTripleCut) (t : ℝ) :
    ∀ (rs : List RationalRadius) (idx : Nat),
      checkRadiiAggregation c19Scaled cuts idx rs = true →
      realRadiiSum rs t =
        unitBaseSum c19Scaled.toReal t rs + cutsIndexedSum t idx rs cuts
  | [], idx, _ => by
    have hz : ∀ cs, cutsIndexedSum t idx [] cs = 0 := by
      intro cs; induction cs with
      | nil => rfl
      | cons c rest ih => simp [cutsIndexedSum, indexedDeltaSum, ih]
    simp [realRadiiSum, unitBaseSum, hz]
  | r :: rs, idx, hagg => by
    unfold checkRadiiAggregation at hagg
    rw [Bool.and_eq_true] at hagg
    have heq := (sEq_sound hagg.1).symm
    rw [sAdd_toReal] at heq
    have hbase : (if Nat.beq r.rNum r.rDen then c19Scaled else sZero).toReal *
        sphericalOmega 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t) =
        if r.rNum = r.rDen then
          c19Scaled.toReal * sphericalOmega 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t)
        else 0 := by
      by_cases h : r.rNum = r.rDen <;> simp [h]
    have ih := checkRadiiAggregation_sound c19Scaled cuts t rs (idx + 1) hagg.2
    simp only [realRadiiSum, heq, add_mul, hbase, ih, unitBaseSum,
      cutsIndexedSum_cons t idx r rs cuts]
    ring

private theorem cutsIndexedSum_eval {rads : List RationalRadius}
    (hall : checkAllRadii rads = true) (t : ℝ) :
    ∀ (cuts : List CollinearTripleCut),
      checkAllCollinearCuts rads cuts = true →
      (sumCutsWeight2 cuts : ℝ) - cutsIndexedSum t 0 rads cuts =
        (W2_DEN : ℝ) *
          ((realCuts cuts).map fun C => C.weight * C.responseOf (sphericalOmega 19) t).sum
  | [], _ => by simp [sumCutsWeight2, cutsIndexedSum, realCuts]
  | c :: cs, hcuts => by
    unfold checkAllCollinearCuts at hcuts
    rw [Bool.and_eq_true] at hcuts
    have ih := cutsIndexedSum_eval hall t cs hcuts.2
    unfold checkSingleCollinearCut at hcuts
    rcases hcuts with ⟨hc_raw, _⟩
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def] at hc_raw
    rcases hc_raw with ⟨⟨⟨⟨⟨hi1, hj1⟩, hden1⟩, hm1⟩, hm2⟩, hms⟩
    let w2 : ℝ := 2 * (c.weightNum : ℝ)
    have he1 := checkRadiusMatch_eval hall hden1 hm1 w2 t
    have he2 := checkRadiusMatch_eval hall hden1 hm2 w2 t
    have hes := checkRadiusMatch_eval hall hden1 hms (-w2) t
    have hr1_nn : 0 ≤ (c.iNum : ℝ) / (c.coordDen : ℝ) := by positivity
    have hr2_nn : 0 ≤ (c.jNum : ℝ) / (c.coordDen : ℝ) := by positivity
    have hw_nn : 0 ≤ (c.weightNum : ℝ) / (W_DEN : ℝ) := by unfold W_DEN; positivity
    have hresp := mkCollinearCut_responseOf hr1_nn hr2_nn hw_nn t
    have hsum_cast : ((c.iNum + c.jNum : Nat) : ℝ) / (c.coordDen : ℝ) =
        (c.iNum : ℝ) / (c.coordDen : ℝ) + (c.jNum : ℝ) / (c.coordDen : ℝ) := by
      push_cast; ring
    rw [hsum_cast] at hes
    simp only [sumCutsWeight2, nat_add_def, nat_mul_def, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, cutsIndexedSum, realCuts, List.map_cons, List.sum_cons]
    dsimp only [w2] at he1 he2 hes ⊢
    rw [he1, he2, hes]
    have hw2_eq : (W2_DEN : ℝ) = 2 * (W_DEN : ℝ) := by unfold W2_DEN W_DEN; norm_num
    have hW_ne : (W_DEN : ℝ) ≠ 0 := by unfold W_DEN; norm_num
    have hCr : toRealCut c = mkCollinearCut ((c.iNum : ℝ) / (c.coordDen : ℝ))
        ((c.jNum : ℝ) / (c.coordDen : ℝ)) ((c.weightNum : ℝ) / (W_DEN : ℝ)) hw_nn := rfl
    have hCw : (mkCollinearCut ((c.iNum : ℝ) / (c.coordDen : ℝ))
        ((c.jNum : ℝ) / (c.coordDen : ℝ)) ((c.weightNum : ℝ) / (W_DEN : ℝ)) hw_nn).weight =
        (c.weightNum : ℝ) / (W_DEN : ℝ) := rfl
    rw [hCr, hCw, hresp]
    unfold realCuts at ih
    rw [mul_add]
    have hhead :
        2 * (c.weightNum : ℝ) -
          (2 * (c.weightNum : ℝ) *
              sphericalOmega 19 (((c.iNum : ℝ) / (c.coordDen : ℝ)) * t) +
            2 * (c.weightNum : ℝ) *
              sphericalOmega 19 (((c.jNum : ℝ) / (c.coordDen : ℝ)) * t) +
            (-(2 * (c.weightNum : ℝ))) *
              sphericalOmega 19
                (((c.iNum : ℝ) / (c.coordDen : ℝ) + (c.jNum : ℝ) / (c.coordDen : ℝ)) * t)) =
        (W2_DEN : ℝ) * (((c.weightNum : ℝ) / (W_DEN : ℝ)) *
          (1 - sphericalOmega 19 (((c.iNum : ℝ) / (c.coordDen : ℝ)) * t) -
            sphericalOmega 19 (((c.jNum : ℝ) / (c.coordDen : ℝ)) * t) +
            sphericalOmega 19
              (((c.iNum : ℝ) / (c.coordDen : ℝ) + (c.jNum : ℝ) / (c.coordDen : ℝ)) * t))) := by
      rw [hw2_eq]
      field_simp [hW_ne]
      ring
    linarith [ih, hhead]

private theorem unpack_checkGlobalCert19D {cert : GlobalCert19D}
    (hg : checkGlobalCert19D cert = true) :
    1 ≤ cert.tTail ∧
    cert.tTail ≤ T_TAIL_MAX ∧
    checkAllRadii cert.rads = true ∧
    countUnitRadii cert.rads = 1 ∧
    checkAllCollinearCuts cert.rads cert.cuts = true ∧
    cert.zZeroScaled + sumCutsWeight2 cert.cuts = 2 * cert.bBoundNum ∧
    checkRadiiAggregation (sMulNat cert.c19 2) cert.cuts 0 cert.rads = true ∧
    sGeNat (sAdd (sOfNat cert.zZeroScaled)
      (sAdd (sMulNat cert.c17 2) (sAdd (sMulNat cert.c15 2)
        (sAdd (sMulNat cert.c13 2) (sAdd (sMulNat cert.c11 2) (sAdd (sMulNat cert.c9 2)
          (sAdd (sMulNat cert.c7 2) (sAdd (sMulNat cert.c5 2)
            (sAdd (sMulNat cert.c3 2) (sumAlpha cert.rads)))))))))) W2_DEN = true ∧
    calcMQuadUb19D (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
      (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
      (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag cert.rads ≤ cert.mQuadUb ∧
    cert.mQuadUb ≤ W2_DEN ∧
    calcSmallRQuad2 cert.rads ≤ cert.smallRQuad2 ∧
    calcUnitA2Mag cert.rads ≤ cert.unitA2Mag ∧
    Nat.mul 35 (Nat.add (sMulNat cert.c3 2).mag (Nat.add (sMulNat cert.c5 2).mag
      (Nat.add (sMulNat cert.c7 2).mag (Nat.add (sMulNat cert.c9 2).mag
        (Nat.add (sMulNat cert.c11 2).mag (Nat.add (sMulNat cert.c13 2).mag
          (Nat.add (sMulNat cert.c15 2).mag (Nat.add (sMulNat cert.c17 2).mag
            (sumAlphaMag cert.rads))))))))) ≤ cert.errG ∧
    Nat.add (Nat.mul 355 (sMulNat cert.c3 2).mag)
      (Nat.add (Nat.mul 210 (sMulNat cert.c5 2).mag)
        (Nat.add (Nat.mul 350 (sMulNat cert.c7 2).mag)
          (Nat.add (Nat.mul 490 (sMulNat cert.c9 2).mag)
            (Nat.add (Nat.mul 630 (sMulNat cert.c11 2).mag)
              (Nat.add (Nat.mul 770 (sMulNat cert.c13 2).mag)
                (Nat.add (Nat.mul 910 (sMulNat cert.c15 2).mag)
                  (Nat.add (Nat.mul 1050 (sMulNat cert.c17 2).mag)
                           (Nat.mul 1190 (sumAlphaMag cert.rads))))))))) ≤ cert.errL ∧
    calcTailUb19D (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
      (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
      (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag
      cert.tTail cert.rads ≤ cert.zZeroScaled := by
  unfold checkGlobalCert19D at hg
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hg
  rcases hg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  simp only [nat_add_def, nat_mul_def] at h6
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem realG_eq_w2_mul_realDual19D {cert : GlobalCert19D}
    (hg : checkGlobalCert19D cert = true) (t : ℝ) :
    realG cert t = (W2_DEN : ℝ) * realDual19D cert t := by
  rcases unpack_checkGlobalCert19D hg with
    ⟨_, _, hall, hunit, hcuts, hz0, hagg, _, _, _, _, _, _, _, _⟩
  have hz0_real : (cert.zZeroScaled : ℝ) + (sumCutsWeight2 cert.cuts : ℝ) =
      2 * (cert.bBoundNum : ℝ) := by exact_mod_cast hz0
  have hrads := checkRadiiAggregation_sound (sMulNat cert.c19 2) cert.cuts t cert.rads 0 hagg
  have hbase := unitBaseSum_eq_of_count_one (sMulNat cert.c19 2).toReal t cert.rads hall hunit
  have hcuts_eval := cutsIndexedSum_eval hall t cert.cuts hcuts
  unfold realG realDual19D
  rw [dualProfile19D_eq, hrads, hbase]
  simp only [sMulNat_toReal, Nat.cast_ofNat]
  have hw2_eq : (W2_DEN : ℝ) = 2 * (W_DEN : ℝ) := by unfold W2_DEN W_DEN; norm_num
  have hW_ne : (W_DEN : ℝ) ≠ 0 := by unfold W_DEN; norm_num
  have hlin :
      (W2_DEN : ℝ) *
        ((cert.bBoundNum : ℝ) / (W_DEN : ℝ) +
          cert.c19.toReal / (W_DEN : ℝ) * sphericalOmega 19 t +
          cert.c17.toReal / (W_DEN : ℝ) * sphericalOmega 17 t +
          cert.c15.toReal / (W_DEN : ℝ) * sphericalOmega 15 t +
          cert.c13.toReal / (W_DEN : ℝ) * sphericalOmega 13 t +
          cert.c11.toReal / (W_DEN : ℝ) * sphericalOmega 11 t +
          cert.c9.toReal / (W_DEN : ℝ) * sphericalOmega 9 t +
          cert.c7.toReal / (W_DEN : ℝ) * sphericalOmega 7 t +
          cert.c5.toReal / (W_DEN : ℝ) * sphericalOmega 5 t +
          cert.c3.toReal / (W_DEN : ℝ) * sphericalOmega 3 t -
          ((realCuts cert.cuts).map fun C => C.weight * C.responseOf (sphericalOmega 19) t).sum) =
      2 * (cert.bBoundNum : ℝ) +
        cert.c19.toReal * 2 * sphericalOmega 19 t +
        cert.c17.toReal * 2 * sphericalOmega 17 t +
        cert.c15.toReal * 2 * sphericalOmega 15 t +
        cert.c13.toReal * 2 * sphericalOmega 13 t +
        cert.c11.toReal * 2 * sphericalOmega 11 t +
        cert.c9.toReal * 2 * sphericalOmega 9 t +
        cert.c7.toReal * 2 * sphericalOmega 7 t +
        cert.c5.toReal * 2 * sphericalOmega 5 t +
        cert.c3.toReal * 2 * sphericalOmega 3 t -
        (W2_DEN : ℝ) *
          ((realCuts cert.cuts).map fun C => C.weight * C.responseOf (sphericalOmega 19) t).sum := by
    rw [hw2_eq]; field_simp [hW_ne]
  linarith [hz0_real, hcuts_eval, hlin]

/-! ## Section 2: Zero-Frequency `H(0) ≥ 1`, Near-Origin `(0, 1]`, and `[tTail, ∞)` Tail Bounds -/

private theorem realRadiiSum_zero :
    ∀ (rs : List RationalRadius), realRadiiSum rs 0 = (sumAlpha rs).toReal
  | [] => by simp [realRadiiSum, sumAlpha]
  | r :: rs => by
    simp [realRadiiSum, sumAlpha, sAdd_toReal, sphericalOmega_zero, realRadiiSum_zero rs]

theorem realG_zero_ge {cert : GlobalCert19D} (hg : checkGlobalCert19D cert = true) :
    (W2_DEN : ℝ) ≤ realG cert 0 := by
  rcases unpack_checkGlobalCert19D hg with
    ⟨_, _, _, _, _, _, _, hg0, _, _, _, _, _, _, _⟩
  have hge := sGeNat_sound hg0
  simp only [sAdd_toReal, sOfNat_toReal] at hge
  unfold realG
  simp only [sphericalOmega_zero, mul_one, realRadiiSum_zero]
  linarith

theorem realDual19D_zero_ge_one {cert : GlobalCert19D} (hg : checkGlobalCert19D cert = true) :
    1 ≤ realDual19D cert 0 := by
  have h1 := realG_zero_ge hg
  rw [realG_eq_w2_mul_realDual19D hg 0] at h1
  have hw2 : (0 : ℝ) < (W2_DEN : ℝ) := by unfold W2_DEN; positivity
  nlinarith

private theorem sumRadiiQuadUb19D_sound {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∀ (rs : List RationalRadius),
      checkAllRadii rs = true →
      |realRadiiSum rs t - realRadiiSum rs 0| ≤ (sumRadiiQuadUb19D rs : ℝ)
  | [], _ => by simp [realRadiiSum, sumRadiiQuadUb19D]
  | r :: rs, hall => by
    unfold checkAllRadii at hall
    rw [Bool.and_eq_true] at hall
    have hr := checkRationalRadius_sound hall.1
    have ih := sumRadiiQuadUb19D_sound ht0 ht1 rs hall.2
    simp only [realRadiiSum, mul_zero, sphericalOmega_zero, mul_one, sumRadiiQuadUb19D,
      nat_add_def, nat_mul_def, Nat.cast_add]
    have hsplit :
        (r.alpha.toReal * sphericalOmega 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t) + realRadiiSum rs t) -
          (r.alpha.toReal + realRadiiSum rs 0) =
        r.alpha.toReal * (sphericalOmega 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t) - 1) +
          (realRadiiSum rs t - realRadiiSum rs 0) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_sInt_toReal]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hom := abs_sphericalOmega_sub_one_le (d := 19) (by omega) (((r.rNum : ℝ) / (r.rDen : ℝ)) * t)
    have hden_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast hr.2.1
    have hden_nat : 1 ≤ 38 * (r.rDen * r.rDen) :=
      Nat.mul_pos (by omega) (Nat.mul_pos hr.2.1 hr.2.1)
    calc (r.alpha.mag : ℝ) * |sphericalOmega 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t) - 1|
      _ ≤ (r.alpha.mag : ℝ) * ((((r.rNum : ℝ) / (r.rDen : ℝ)) * t) ^ 2 / (2 * (19 : ℝ))) :=
          mul_le_mul_of_nonneg_left hom (Nat.cast_nonneg _)
      _ = ((r.alpha.mag : ℝ) * ((r.rNum : ℝ) * (r.rNum : ℝ)) * t ^ 2) /
            (38 * ((r.rDen : ℝ) * (r.rDen : ℝ))) := by
          field_simp [hden_pos.ne']; ring
      _ ≤ ((r.alpha.mag : ℝ) * ((r.rNum : ℝ) * (r.rNum : ℝ)) * 1) /
            (38 * ((r.rDen : ℝ) * (r.rDen : ℝ))) := by
          gcongr
      _ = ((r.alpha.mag * (r.rNum * r.rNum) : Nat) : ℝ) /
            ((38 * (r.rDen * r.rDen) : Nat) : ℝ) := by push_cast; ring
      _ ≤ (cdivNat (r.alpha.mag * (r.rNum * r.rNum)) (38 * (r.rDen * r.rDen)) : ℝ) :=
          div_le_cdivNat _ _ hden_nat

theorem realG_nonneg_near_origin {cert : GlobalCert19D} (hg : checkGlobalCert19D cert = true)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 ≤ realG cert t := by
  have hg0 := realG_zero_ge hg
  rcases unpack_checkGlobalCert19D hg with
    ⟨_, _, hall, _, _, _, _, _, hm1, hm2, _, _, _, _, _⟩
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have rung_bound : ∀ (a : SInt) (d : Nat), 2 ≤ d →
      |a.toReal * sphericalOmega d t - a.toReal * sphericalOmega d 0| ≤
        (cdivNat a.mag (2 * d) : ℝ) := by
    intro a d hd
    have hsub1 : a.toReal * sphericalOmega d t - a.toReal * sphericalOmega d 0 =
        a.toReal * (sphericalOmega d t - 1) := by rw [sphericalOmega_zero]; ring
    rw [hsub1, abs_mul, abs_sInt_toReal]
    have hom := abs_sphericalOmega_sub_one_le hd t
    have hd_pos : 1 ≤ 2 * d := by omega
    calc (a.mag : ℝ) * |sphericalOmega d t - 1|
      _ ≤ (a.mag : ℝ) * (t ^ 2 / (2 * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hom (Nat.cast_nonneg _)
      _ ≤ (a.mag : ℝ) * (1 / (2 * (d : ℝ))) := by gcongr
      _ = (a.mag : ℝ) / ((2 * d : Nat) : ℝ) := by push_cast; ring
      _ ≤ (cdivNat a.mag (2 * d) : ℝ) := div_le_cdivNat _ _ hd_pos
  have hb3 := rung_bound (sMulNat cert.c3 2) 3 (by omega)
  have hb5 := rung_bound (sMulNat cert.c5 2) 5 (by omega)
  have hb7 := rung_bound (sMulNat cert.c7 2) 7 (by omega)
  have hb9 := rung_bound (sMulNat cert.c9 2) 9 (by omega)
  have hb11 := rung_bound (sMulNat cert.c11 2) 11 (by omega)
  have hb13 := rung_bound (sMulNat cert.c13 2) 13 (by omega)
  have hb15 := rung_bound (sMulNat cert.c15 2) 15 (by omega)
  have hb17 := rung_bound (sMulNat cert.c17 2) 17 (by omega)
  have hbr := sumRadiiQuadUb19D_sound ht0 ht1 cert.rads hall
  have hdiff :
      realG cert t - realG cert 0 =
        ((sMulNat cert.c3 2).toReal * sphericalOmega 3 t -
          (sMulNat cert.c3 2).toReal * sphericalOmega 3 0) +
        ((sMulNat cert.c5 2).toReal * sphericalOmega 5 t -
          (sMulNat cert.c5 2).toReal * sphericalOmega 5 0) +
        ((sMulNat cert.c7 2).toReal * sphericalOmega 7 t -
          (sMulNat cert.c7 2).toReal * sphericalOmega 7 0) +
        ((sMulNat cert.c9 2).toReal * sphericalOmega 9 t -
          (sMulNat cert.c9 2).toReal * sphericalOmega 9 0) +
        ((sMulNat cert.c11 2).toReal * sphericalOmega 11 t -
          (sMulNat cert.c11 2).toReal * sphericalOmega 11 0) +
        ((sMulNat cert.c13 2).toReal * sphericalOmega 13 t -
          (sMulNat cert.c13 2).toReal * sphericalOmega 13 0) +
        ((sMulNat cert.c15 2).toReal * sphericalOmega 15 t -
          (sMulNat cert.c15 2).toReal * sphericalOmega 15 0) +
        ((sMulNat cert.c17 2).toReal * sphericalOmega 17 t -
          (sMulNat cert.c17 2).toReal * sphericalOmega 17 0) +
        (realRadiiSum cert.rads t - realRadiiSum cert.rads 0) := by
    unfold realG; ring
  have habs : |realG cert t - realG cert 0| ≤
      (calcMQuadUb19D (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
        (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
        (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag cert.rads : ℝ) := by
    rw [hdiff]
    unfold calcMQuadUb19D
    simp only [nat_add_def, Nat.cast_add]
    have h6 : 2 * 3 = 6 := rfl
    have h10 : 2 * 5 = 10 := rfl
    have h14 : 2 * 7 = 14 := rfl
    have h18 : 2 * 9 = 18 := rfl
    have h22 : 2 * 11 = 22 := rfl
    have h26 : 2 * 13 = 26 := rfl
    have h30 : 2 * 15 = 30 := rfl
    have h34 : 2 * 17 = 34 := rfl
    rw [h6] at hb3; rw [h10] at hb5; rw [h14] at hb7; rw [h18] at hb9
    rw [h22] at hb11; rw [h26] at hb13; rw [h30] at hb15; rw [h34] at hb17
    exact (abs_sum9_le ..).trans (by linarith)
  have hm_cast :
      (calcMQuadUb19D (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
        (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
        (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag cert.rads : ℝ) ≤
      (W2_DEN : ℝ) := by exact_mod_cast (hm1.trans hm2)
  have hlo := (abs_le.mp (habs.trans hm_cast)).1
  linarith

/-! ### Monotone Polynomial Tail Envelopes (`omUb19D_sound` and `realG_nonneg_tail`) -/

private theorem inv_pow_le_of_le {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) (m : Nat) :
    1 / x ^ m ≤ 1 / y ^ m :=
  one_div_le_one_div_of_le (pow_pos hy m) (pow_le_pow_left₀ hy.le hyx m)

private theorem abs_om3_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 3 x| ≤ 1 / y :=
  (abs_sphericalOmega_3_le (hy.trans_le hyx)).trans (one_div_le_one_div_of_le hy hyx)

private theorem abs_om5_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 5 x| ≤ 3 * (y + 1) / y ^ 3 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_5_le hx).trans ?_
  have h1 : 3 * (x + 1) / x ^ 3 = 3 * (1 / x ^ 2 + 1 / x ^ 3) := by field_simp [hx.ne']
  have h2 : 3 * (y + 1) / y ^ 3 = 3 * (1 / y ^ 2 + 1 / y ^ 3) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 2, inv_pow_le_of_le hy hyx 3]

private theorem abs_om7_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 7 x| ≤ 15 * (y ^ 2 + 3 * y + 3) / y ^ 5 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_7_le hx).trans ?_
  have h1 : 15 * (x ^ 2 + 3 * x + 3) / x ^ 5 =
      15 * (1 / x ^ 3 + 3 * (1 / x ^ 4) + 3 * (1 / x ^ 5)) := by field_simp [hx.ne']
  have h2 : 15 * (y ^ 2 + 3 * y + 3) / y ^ 5 =
      15 * (1 / y ^ 3 + 3 * (1 / y ^ 4) + 3 * (1 / y ^ 5)) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 3, inv_pow_le_of_le hy hyx 4, inv_pow_le_of_le hy hyx 5]

private theorem abs_om9_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 9 x| ≤ 105 * (y ^ 3 + 6 * y ^ 2 + 15 * y + 15) / y ^ 7 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_9_le hx).trans ?_
  have h1 : 105 * (x ^ 3 + 6 * x ^ 2 + 15 * x + 15) / x ^ 7 =
      105 * (1 / x ^ 4 + 6 * (1 / x ^ 5) + 15 * (1 / x ^ 6) + 15 * (1 / x ^ 7)) := by
    field_simp [hx.ne']
  have h2 : 105 * (y ^ 3 + 6 * y ^ 2 + 15 * y + 15) / y ^ 7 =
      105 * (1 / y ^ 4 + 6 * (1 / y ^ 5) + 15 * (1 / y ^ 6) + 15 * (1 / y ^ 7)) := by
    field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 4, inv_pow_le_of_le hy hyx 5,
    inv_pow_le_of_le hy hyx 6, inv_pow_le_of_le hy hyx 7]

private theorem abs_om11_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 11 x| ≤
      945 * (y ^ 4 + 10 * y ^ 3 + 45 * y ^ 2 + 105 * y + 105) / y ^ 9 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_11_le hx).trans ?_
  have h1 : 945 * (x ^ 4 + 10 * x ^ 3 + 45 * x ^ 2 + 105 * x + 105) / x ^ 9 =
      945 * (1 / x ^ 5 + 10 * (1 / x ^ 6) + 45 * (1 / x ^ 7) +
        105 * (1 / x ^ 8) + 105 * (1 / x ^ 9)) := by field_simp [hx.ne']
  have h2 : 945 * (y ^ 4 + 10 * y ^ 3 + 45 * y ^ 2 + 105 * y + 105) / y ^ 9 =
      945 * (1 / y ^ 5 + 10 * (1 / y ^ 6) + 45 * (1 / y ^ 7) +
        105 * (1 / y ^ 8) + 105 * (1 / y ^ 9)) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 5, inv_pow_le_of_le hy hyx 6,
    inv_pow_le_of_le hy hyx 7, inv_pow_le_of_le hy hyx 8, inv_pow_le_of_le hy hyx 9]

private theorem abs_om13_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 13 x| ≤
      10395 * (y ^ 5 + 15 * y ^ 4 + 105 * y ^ 3 + 420 * y ^ 2 + 945 * y + 945) / y ^ 11 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_13_le hx).trans ?_
  have h1 : 10395 * (x ^ 5 + 15 * x ^ 4 + 105 * x ^ 3 + 420 * x ^ 2 + 945 * x + 945) / x ^ 11 =
      10395 * (1 / x ^ 6 + 15 * (1 / x ^ 7) + 105 * (1 / x ^ 8) +
        420 * (1 / x ^ 9) + 945 * (1 / x ^ 10) + 945 * (1 / x ^ 11)) := by field_simp [hx.ne']
  have h2 : 10395 * (y ^ 5 + 15 * y ^ 4 + 105 * y ^ 3 + 420 * y ^ 2 + 945 * y + 945) / y ^ 11 =
      10395 * (1 / y ^ 6 + 15 * (1 / y ^ 7) + 105 * (1 / y ^ 8) +
        420 * (1 / y ^ 9) + 945 * (1 / y ^ 10) + 945 * (1 / y ^ 11)) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 6, inv_pow_le_of_le hy hyx 7,
    inv_pow_le_of_le hy hyx 8, inv_pow_le_of_le hy hyx 9,
    inv_pow_le_of_le hy hyx 10, inv_pow_le_of_le hy hyx 11]

private theorem abs_om15_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 15 x| ≤
      135135 * (y ^ 6 + 21 * y ^ 5 + 210 * y ^ 4 + 1260 * y ^ 3 +
        4725 * y ^ 2 + 10395 * y + 10395) / y ^ 13 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_15_le hx).trans ?_
  have h1 : 135135 * (x ^ 6 + 21 * x ^ 5 + 210 * x ^ 4 + 1260 * x ^ 3 +
        4725 * x ^ 2 + 10395 * x + 10395) / x ^ 13 =
      135135 * (1 / x ^ 7 + 21 * (1 / x ^ 8) + 210 * (1 / x ^ 9) +
        1260 * (1 / x ^ 10) + 4725 * (1 / x ^ 11) +
        10395 * (1 / x ^ 12) + 10395 * (1 / x ^ 13)) := by field_simp [hx.ne']
  have h2 : 135135 * (y ^ 6 + 21 * y ^ 5 + 210 * y ^ 4 + 1260 * y ^ 3 +
        4725 * y ^ 2 + 10395 * y + 10395) / y ^ 13 =
      135135 * (1 / y ^ 7 + 21 * (1 / y ^ 8) + 210 * (1 / y ^ 9) +
        1260 * (1 / y ^ 10) + 4725 * (1 / y ^ 11) +
        10395 * (1 / y ^ 12) + 10395 * (1 / y ^ 13)) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 7, inv_pow_le_of_le hy hyx 8,
    inv_pow_le_of_le hy hyx 9, inv_pow_le_of_le hy hyx 10,
    inv_pow_le_of_le hy hyx 11, inv_pow_le_of_le hy hyx 12, inv_pow_le_of_le hy hyx 13]

private theorem abs_om17_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 17 x| ≤
      2027025 * (y ^ 7 + 28 * y ^ 6 + 378 * y ^ 5 + 3150 * y ^ 4 +
        17325 * y ^ 3 + 62370 * y ^ 2 + 135135 * y + 135135) / y ^ 15 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_17_le hx).trans ?_
  have h1 : 2027025 * (x ^ 7 + 28 * x ^ 6 + 378 * x ^ 5 + 3150 * x ^ 4 +
        17325 * x ^ 3 + 62370 * x ^ 2 + 135135 * x + 135135) / x ^ 15 =
      2027025 * (1 / x ^ 8 + 28 * (1 / x ^ 9) + 378 * (1 / x ^ 10) +
        3150 * (1 / x ^ 11) + 17325 * (1 / x ^ 12) + 62370 * (1 / x ^ 13) +
        135135 * (1 / x ^ 14) + 135135 * (1 / x ^ 15)) := by field_simp [hx.ne']
  have h2 : 2027025 * (y ^ 7 + 28 * y ^ 6 + 378 * y ^ 5 + 3150 * y ^ 4 +
        17325 * y ^ 3 + 62370 * y ^ 2 + 135135 * y + 135135) / y ^ 15 =
      2027025 * (1 / y ^ 8 + 28 * (1 / y ^ 9) + 378 * (1 / y ^ 10) +
        3150 * (1 / y ^ 11) + 17325 * (1 / y ^ 12) + 62370 * (1 / y ^ 13) +
        135135 * (1 / y ^ 14) + 135135 * (1 / y ^ 15)) := by field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 8, inv_pow_le_of_le hy hyx 9,
    inv_pow_le_of_le hy hyx 10, inv_pow_le_of_le hy hyx 11,
    inv_pow_le_of_le hy hyx 12, inv_pow_le_of_le hy hyx 13,
    inv_pow_le_of_le hy hyx 14, inv_pow_le_of_le hy hyx 15]

private theorem abs_om19_le_of_ge {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    |sphericalOmega 19 x| ≤
      34459425 * (y ^ 8 + 36 * y ^ 7 + 630 * y ^ 6 + 6930 * y ^ 5 + 51975 * y ^ 4 +
        270270 * y ^ 3 + 945945 * y ^ 2 + 2027025 * y + 2027025) / y ^ 17 := by
  have hx : 0 < x := hy.trans_le hyx
  refine (abs_sphericalOmega_19_le hx).trans ?_
  have h1 : 34459425 * (x ^ 8 + 36 * x ^ 7 + 630 * x ^ 6 + 6930 * x ^ 5 + 51975 * x ^ 4 +
        270270 * x ^ 3 + 945945 * x ^ 2 + 2027025 * x + 2027025) / x ^ 17 =
      34459425 * (1 / x ^ 9 + 36 * (1 / x ^ 10) + 630 * (1 / x ^ 11) +
        6930 * (1 / x ^ 12) + 51975 * (1 / x ^ 13) + 270270 * (1 / x ^ 14) +
        945945 * (1 / x ^ 15) + 2027025 * (1 / x ^ 16) + 2027025 * (1 / x ^ 17)) := by
    field_simp [hx.ne']
  have h2 : 34459425 * (y ^ 8 + 36 * y ^ 7 + 630 * y ^ 6 + 6930 * y ^ 5 + 51975 * y ^ 4 +
        270270 * y ^ 3 + 945945 * y ^ 2 + 2027025 * y + 2027025) / y ^ 17 =
      34459425 * (1 / y ^ 9 + 36 * (1 / y ^ 10) + 630 * (1 / y ^ 11) +
        6930 * (1 / y ^ 12) + 51975 * (1 / y ^ 13) + 270270 * (1 / y ^ 14) +
        945945 * (1 / y ^ 15) + 2027025 * (1 / y ^ 16) + 2027025 * (1 / y ^ 17)) := by
    field_simp [hy.ne']
  rw [h1, h2]
  linarith [inv_pow_le_of_le hy hyx 9, inv_pow_le_of_le hy hyx 10,
    inv_pow_le_of_le hy hyx 11, inv_pow_le_of_le hy hyx 12,
    inv_pow_le_of_le hy hyx 13, inv_pow_le_of_le hy hyx 14,
    inv_pow_le_of_le hy hyx 15, inv_pow_le_of_le hy hyx 16, inv_pow_le_of_le hy hyx 17]

theorem omUb19D_sound (mag k : Nat) (hk : 1 ≤ k) {t : ℝ} (hkt : (k : ℝ) ≤ t) :
    ∀ d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21] : List Nat),
      (mag : ℝ) * |sphericalOmega d t| ≤ (omUb19D mag d k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ht_pos : (0 : ℝ) < t := hk_pos.trans_le hkt
  have hmag_le : ∀ d : Nat, (mag : ℝ) * |sphericalOmega d t| ≤ (mag : ℝ) := fun d =>
    mul_le_of_le_one_right (Nat.cast_nonneg mag) (abs_sphericalOmega_le_one d t)
  let k2 := k * k; let k3 := k2 * k; let k4 := k2 * k2; let k5 := k3 * k2
  let k6 := k3 * k3; let k7 := k5 * k2; let k8 := k4 * k4
  let k9 := k7 * k2; let k11 := k9 * k2; let k13 := k11 * k2
  let k15 := k13 * k2; let k17 := k15 * k2
  have h17 : (mag : ℝ) * |sphericalOmega 17 t| ≤ (omUb19D mag 17 k : ℝ) := by
    unfold omUb19D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 17) ?_
    have hden : 0 < k15 := by positivity
    calc (mag : ℝ) * |sphericalOmega 17 t|
      _ ≤ (mag : ℝ) *
            (2027025 * ((k : ℝ) ^ 7 + 28 * (k : ℝ) ^ 6 + 378 * (k : ℝ) ^ 5 +
              3150 * (k : ℝ) ^ 4 + 17325 * (k : ℝ) ^ 3 + 62370 * (k : ℝ) ^ 2 +
              135135 * (k : ℝ) + 135135) / (k : ℝ) ^ 15) :=
          mul_le_mul_of_nonneg_left (abs_om17_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (2027025 * (k7 + (28 * k6 + (378 * k5 + (3150 * k4 +
            (17325 * k3 + (62370 * k2 + (135135 * k + 135135)))))))) : Nat) : ℝ) /
            ((k15 : Nat) : ℝ) := by
          dsimp only [k2, k3, k4, k5, k6, k7, k9, k11, k13, k15]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  have h19 : (mag : ℝ) * |sphericalOmega 19 t| ≤ (omUb19D mag 19 k : ℝ) := by
    unfold omUb19D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 19) ?_
    have hden : 0 < k17 := by positivity
    calc (mag : ℝ) * |sphericalOmega 19 t|
      _ ≤ (mag : ℝ) *
            (34459425 * ((k : ℝ) ^ 8 + 36 * (k : ℝ) ^ 7 + 630 * (k : ℝ) ^ 6 +
              6930 * (k : ℝ) ^ 5 + 51975 * (k : ℝ) ^ 4 + 270270 * (k : ℝ) ^ 3 +
              945945 * (k : ℝ) ^ 2 + 2027025 * (k : ℝ) + 2027025) / (k : ℝ) ^ 17) :=
          mul_le_mul_of_nonneg_left (abs_om19_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (34459425 * (k8 + (36 * k7 + (630 * k6 + (6930 * k5 +
            (51975 * k4 + (270270 * k3 + (945945 * k2 + (2027025 * k + 2027025))))))))) : Nat) : ℝ) /
            ((k17 : Nat) : ℝ) := by
          dsimp only [k2, k3, k4, k5, k6, k7, k8, k9, k11, k13, k15, k17]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold omUb19D
    simp only [nat_beq_def, beq_iff_eq, ↓reduceIte]
    refine le_minNat_of_le (hmag_le 3) ?_
    calc (mag : ℝ) * |sphericalOmega 3 t|
      _ ≤ (mag : ℝ) * (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_om3_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = (mag : ℝ) / (k : ℝ) := by ring
      _ ≤ (cdivNat mag k : ℝ) := div_le_cdivNat mag k hk
  · unfold omUb19D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 5) ?_
    have hden : 0 < k3 := by positivity
    calc (mag : ℝ) * |sphericalOmega 5 t|
      _ ≤ (mag : ℝ) * (3 * ((k : ℝ) + 1) / (k : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (abs_om5_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (3 * (k + 1)) : Nat) : ℝ) / ((k3 : Nat) : ℝ) := by dsimp [k2, k3]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb19D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 7) ?_
    have hden : 0 < k5 := by positivity
    calc (mag : ℝ) * |sphericalOmega 7 t|
      _ ≤ (mag : ℝ) * (15 * ((k : ℝ) ^ 2 + 3 * (k : ℝ) + 3) / (k : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left (abs_om7_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (15 * (k2 + (3 * k + 3))) : Nat) : ℝ) / ((k5 : Nat) : ℝ) := by
          dsimp [k2, k3, k5]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb19D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 9) ?_
    have hden : 0 < k7 := by positivity
    calc (mag : ℝ) * |sphericalOmega 9 t|
      _ ≤ (mag : ℝ) *
            (105 * ((k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 + 15 * (k : ℝ) + 15) / (k : ℝ) ^ 7) :=
          mul_le_mul_of_nonneg_left (abs_om9_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (105 * (k3 + (6 * k2 + (15 * k + 15)))) : Nat) : ℝ) / ((k7 : Nat) : ℝ) := by
          dsimp [k2, k3, k5, k7]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb19D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 11) ?_
    have hden : 0 < k9 := by positivity
    calc (mag : ℝ) * |sphericalOmega 11 t|
      _ ≤ (mag : ℝ) *
            (945 * ((k : ℝ) ^ 4 + 10 * (k : ℝ) ^ 3 + 45 * (k : ℝ) ^ 2 +
              105 * (k : ℝ) + 105) / (k : ℝ) ^ 9) :=
          mul_le_mul_of_nonneg_left (abs_om11_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (945 * (k4 + (10 * k3 + (45 * k2 + (105 * k + 105))))) : Nat) : ℝ) /
            ((k9 : Nat) : ℝ) := by
          dsimp [k2, k3, k4, k5, k7, k9]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb19D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 13) ?_
    have hden : 0 < k11 := by positivity
    calc (mag : ℝ) * |sphericalOmega 13 t|
      _ ≤ (mag : ℝ) *
            (10395 * ((k : ℝ) ^ 5 + 15 * (k : ℝ) ^ 4 + 105 * (k : ℝ) ^ 3 +
              420 * (k : ℝ) ^ 2 + 945 * (k : ℝ) + 945) / (k : ℝ) ^ 11) :=
          mul_le_mul_of_nonneg_left (abs_om13_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (10395 * (k5 + (15 * k4 + (105 * k3 + (420 * k2 + (945 * k + 945)))))) : Nat) : ℝ) /
            ((k11 : Nat) : ℝ) := by
          dsimp [k2, k3, k4, k5, k7, k9, k11]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · unfold omUb19D
    simp only [nat_beq_def, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, nat_mul_def, nat_add_def]
    refine le_minNat_of_le (hmag_le 15) ?_
    have hden : 0 < k13 := by positivity
    calc (mag : ℝ) * |sphericalOmega 15 t|
      _ ≤ (mag : ℝ) *
            (135135 * ((k : ℝ) ^ 6 + 21 * (k : ℝ) ^ 5 + 210 * (k : ℝ) ^ 4 +
              1260 * (k : ℝ) ^ 3 + 4725 * (k : ℝ) ^ 2 + 10395 * (k : ℝ) + 10395) /
              (k : ℝ) ^ 13) :=
          mul_le_mul_of_nonneg_left (abs_om15_le_of_ge hk_pos hkt) (Nat.cast_nonneg _)
      _ = ((mag * (135135 * (k6 + (21 * k5 + (210 * k4 + (1260 * k3 +
            (4725 * k2 + (10395 * k + 10395))))))) : Nat) : ℝ) /
            ((k13 : Nat) : ℝ) := by
          dsimp [k2, k3, k4, k5, k6, k7, k9, k11, k13]; push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden
  · exact h17
  · exact h19
  · have h21_eq : omUb19D mag 21 k =
        minNat mag (cdivNat (323 * (omUb19D mag 19 k + omUb19D mag 17 k)) (k * k)) := rfl
    rw [h21_eq]
    refine le_minNat_of_le (hmag_le 21) ?_
    have hden : 1 ≤ k * k := Nat.mul_pos hk hk
    have hinv2 : 1 / t ^ 2 ≤ 1 / (k : ℝ) ^ 2 := inv_pow_le_of_le hk_pos hkt 2
    calc (mag : ℝ) * |sphericalOmega 21 t|
      _ ≤ (mag : ℝ) * (323 * (|sphericalOmega 19 t| + |sphericalOmega 17 t|) / t ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_sphericalOmega_21_le ht_pos) (Nat.cast_nonneg _)
      _ = 323 * ((mag : ℝ) * |sphericalOmega 19 t| + (mag : ℝ) * |sphericalOmega 17 t|) *
            (1 / t ^ 2) := by ring
      _ ≤ 323 * ((omUb19D mag 19 k : ℝ) + (omUb19D mag 17 k : ℝ)) * (1 / (k : ℝ) ^ 2) := by
          have hsum : (mag : ℝ) * |sphericalOmega 19 t| + (mag : ℝ) * |sphericalOmega 17 t| ≤
              (omUb19D mag 19 k : ℝ) + (omUb19D mag 17 k : ℝ) := add_le_add h19 h17
          exact mul_le_mul (by linarith) hinv2 (by positivity) (by positivity)
      _ = ((323 * (omUb19D mag 19 k + omUb19D mag 17 k) : Nat) : ℝ) / ((k * k : Nat) : ℝ) := by
          push_cast; ring
      _ ≤ _ := div_le_cdivNat _ _ hden

private theorem sumRadiiTailUb19D_sound {tTail : Nat} (ht1 : 1 ≤ tTail) {t : ℝ}
    (ht : (tTail : ℝ) ≤ t) :
    ∀ (rs : List RationalRadius),
      checkAllRadii rs = true →
      |realRadiiSum rs t| ≤ (sumRadiiTailUb19D tTail rs : ℝ)
  | [], _ => by simp [realRadiiSum, sumRadiiTailUb19D]
  | r :: rs, hall => by
    unfold checkAllRadii at hall
    rw [Bool.and_eq_true] at hall
    have hr := checkRationalRadius_sound hall.1
    have ih := sumRadiiTailUb19D_sound ht1 ht rs hall.2
    simp only [realRadiiSum, sumRadiiTailUb19D, nat_add_def, nat_mul_def, Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_sInt_toReal]
    refine le_minNat_of_le
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_sphericalOmega_le_one 19 _)) ?_
    let pt : Nat := r.rNum * tTail
    let q : Nat := r.rDen
    have hpt1 : 1 ≤ pt := Nat.mul_pos hr.1 ht1
    have hq1 : 1 ≤ q := hr.2.1
    have hpt_pos : (0 : ℝ) < (pt : ℝ) := by exact_mod_cast hpt1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    let y : ℝ := (pt : ℝ) / (q : ℝ)
    have hy_pos : 0 < y := div_pos hpt_pos hq_pos
    have hy_le : y ≤ ((r.rNum : ℝ) / (r.rDen : ℝ)) * t := by
      dsimp only [y, pt, q]
      push_cast
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left ht hr.2.2.2.1.le
    have hom := abs_om19_le_of_ge hy_pos hy_le
    let p2 := pt * pt; let p3 := p2 * pt; let p4 := p2 * p2; let p5 := p4 * pt
    let p6 := p3 * p3; let p7 := p6 * pt; let p8 := p4 * p4
    let q2 := q * q; let q3 := q2 * q; let q4 := q2 * q2; let q5 := q4 * q
    let q6 := q3 * q3; let q7 := q6 * q; let q8 := q4 * q4; let q9 := q8 * q
    have hden_nat : 0 < p8 * p8 * pt := by positivity
    calc (r.alpha.mag : ℝ) * |sphericalOmega 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t)|
      _ ≤ (r.alpha.mag : ℝ) *
            (34459425 * (y ^ 8 + 36 * y ^ 7 + 630 * y ^ 6 + 6930 * y ^ 5 + 51975 * y ^ 4 +
              270270 * y ^ 3 + 945945 * y ^ 2 + 2027025 * y + 2027025) / y ^ 17) :=
          mul_le_mul_of_nonneg_left hom (Nat.cast_nonneg _)
      _ = ((r.alpha.mag * (34459425 * (q9 * (p8 + (36 * (p7 * q) + (630 * (p6 * q2) +
            (6930 * (p5 * q3) + (51975 * (p4 * q4) + (270270 * (p3 * q5) +
              (945945 * (p2 * q6) + (2027025 * (pt * q7) + 2027025 * q8)))))))))) : Nat) : ℝ) /
            ((p8 * p8 * pt : Nat) : ℝ) := by
          dsimp only [y, p2, p3, p4, p5, p6, p7, p8, q2, q3, q4, q5, q6, q7, q8, q9]
          push_cast
          field_simp [hpt_pos.ne', hq_pos.ne']
          ring
      _ ≤ _ := div_le_cdivNat _ _ hden_nat

theorem realG_nonneg_tail {cert : GlobalCert19D} (hg : checkGlobalCert19D cert = true)
    {t : ℝ} (ht : (cert.tTail : ℝ) ≤ t) :
    0 ≤ realG cert t := by
  rcases unpack_checkGlobalCert19D hg with
    ⟨ht1, _, hall, _, _, _, _, _, _, _, _, _, _, _, htail⟩
  have h3 := omUb19D_sound (sMulNat cert.c3 2).mag cert.tTail ht1 ht 3 (by simp)
  have h5 := omUb19D_sound (sMulNat cert.c5 2).mag cert.tTail ht1 ht 5 (by simp)
  have h7 := omUb19D_sound (sMulNat cert.c7 2).mag cert.tTail ht1 ht 7 (by simp)
  have h9 := omUb19D_sound (sMulNat cert.c9 2).mag cert.tTail ht1 ht 9 (by simp)
  have h11 := omUb19D_sound (sMulNat cert.c11 2).mag cert.tTail ht1 ht 11 (by simp)
  have h13 := omUb19D_sound (sMulNat cert.c13 2).mag cert.tTail ht1 ht 13 (by simp)
  have h15 := omUb19D_sound (sMulNat cert.c15 2).mag cert.tTail ht1 ht 15 (by simp)
  have h17 := omUb19D_sound (sMulNat cert.c17 2).mag cert.tTail ht1 ht 17 (by simp)
  have hr := sumRadiiTailUb19D_sound ht1 ht cert.rads hall
  have habs_term : ∀ (a : SInt) (d : Nat),
      |a.toReal * sphericalOmega d t| = (a.mag : ℝ) * |sphericalOmega d t| := by
    intro a d; rw [abs_mul, abs_sInt_toReal]
  have htail_cast :
      (calcTailUb19D (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
        (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
        (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag
        cert.tTail cert.rads : ℝ) ≤ (cert.zZeroScaled : ℝ) := by exact_mod_cast htail
  unfold calcTailUb19D at htail_cast
  simp only [nat_add_def, Nat.cast_add] at htail_cast
  have hrew : realG cert t - (cert.zZeroScaled : ℝ) =
      (sMulNat cert.c3 2).toReal * sphericalOmega 3 t +
      (sMulNat cert.c5 2).toReal * sphericalOmega 5 t +
      (sMulNat cert.c7 2).toReal * sphericalOmega 7 t +
      (sMulNat cert.c9 2).toReal * sphericalOmega 9 t +
      (sMulNat cert.c11 2).toReal * sphericalOmega 11 t +
      (sMulNat cert.c13 2).toReal * sphericalOmega 13 t +
      (sMulNat cert.c15 2).toReal * sphericalOmega 15 t +
      (sMulNat cert.c17 2).toReal * sphericalOmega 17 t +
      realRadiiSum cert.rads t := by unfold realG; ring
  have hrem_abs :
      |realG cert t - (cert.zZeroScaled : ℝ)| ≤
        |(sMulNat cert.c3 2).toReal * sphericalOmega 3 t| +
        |(sMulNat cert.c5 2).toReal * sphericalOmega 5 t| +
        |(sMulNat cert.c7 2).toReal * sphericalOmega 7 t| +
        |(sMulNat cert.c9 2).toReal * sphericalOmega 9 t| +
        |(sMulNat cert.c11 2).toReal * sphericalOmega 11 t| +
        |(sMulNat cert.c13 2).toReal * sphericalOmega 13 t| +
        |(sMulNat cert.c15 2).toReal * sphericalOmega 15 t| +
        |(sMulNat cert.c17 2).toReal * sphericalOmega 17 t| +
        |realRadiiSum cert.rads t| := by
    rw [hrew]; exact abs_sum9_le ..
  rw [habs_term, habs_term, habs_term, habs_term, habs_term, habs_term, habs_term, habs_term]
    at hrem_abs
  have hle_z0 : |realG cert t - (cert.zZeroScaled : ℝ)| ≤ (cert.zZeroScaled : ℝ) := by
    linarith
  linarith [(abs_le.mp hle_z0).1]

/-! ## Section 3: Fixed-Point Evaluator Soundness (`evalOmPair19D_sound`, `≤ 35` ulps) -/

private theorem evenDensOf_eq_from {d : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19] : List Nat)) :
    evenDensOf d = omEvenDensFrom d 0 14 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem oddDensOf_eq_from {d : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19] : List Nat)) :
    oddDensOf d = omOddDensFrom d 0 14 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem allGeOne_evenDensOf {d : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19] : List Nat)) :
    allGeOne (evenDensOf d) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem allGeOne_oddDensOf {d : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19] : List Nat)) :
    allGeOne (oddDensOf d) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem series_err_budget_le {d : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19] : List Nat)) :
    (errUbNat (evenDensOf d) : ℝ) + 1 +
      ((rphUbNat (oddDensOf d) : ℝ) + 64 * (errUbNat (oddDensOf d) : ℝ)) / (d : ℝ) ≤
      (SER_TO_EVAL : ℝ) := by
  have hub : ∀ x ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19] : List Nat),
      Nat.ble
        (x * (errUbNat (evenDensOf x) + 1) +
          (rphUbNat (oddDensOf x) + 64 * errUbNat (oddDensOf x)))
        (x * SER_TO_EVAL) = true := by decide
  have h1 := Nat.ble_eq.mp (hub d hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
  have h1r :
      (d : ℝ) * ((errUbNat (evenDensOf d) : ℝ) + 1) +
        ((rphUbNat (oddDensOf d) : ℝ) + 64 * (errUbNat (oddDensOf d) : ℝ)) ≤
      (d : ℝ) * (SER_TO_EVAL : ℝ) := by exact_mod_cast h1
  rw [add_div_le_iff hd_pos] at *
  · linarith
where
  add_div_le_iff {a b c s : ℝ} (hc : 0 < c) : a + b / c ≤ s ↔ c * a + b ≤ c * s := by
    constructor <;> intro h
    · have hm := mul_le_mul_of_nonneg_left h hc.le
      have hcb : c * (b / c) = b := mul_div_cancel₀ b hc.ne'
      linarith
    · rw [← le_sub_iff_add_le', div_le_iff₀ hc]
      linarith

private theorem evalSeriesEval19D_sound {d n dy : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19] : List Nat))
    (hdy : 1 ≤ dy) (hlt : n < 11 * dy) :
    let u := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 2 (Nat.mul dy dy))
    let w := Nat.div (Nat.mul u u) B_SER
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    |(evalSeriesEval19D d u w).toReal - (B_EVAL : ℝ) * sphericalOmega d y| ≤ 35 := by
  dsimp only
  set u : Nat := Nat.div (Nat.mul B_SER (Nat.mul n n)) (Nat.mul 2 (Nat.mul dy dy))
  set w : Nat := Nat.div (Nat.mul u u) B_SER
  let y : ℝ := (n : ℝ) / (dy : ℝ)
  let z : ℝ := y ^ 2 / 2
  have hd3 : 3 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hdy_pos : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast hdy
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg n) hdy_pos.le
  have hy11 : y ≤ 11 := by
    dsimp [y]; rw [div_le_iff₀ hdy_pos]
    exact_mod_cast hlt.le
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz64 : z ≤ 64 := by dsimp [z]; nlinarith
  have hz2_0 : 0 ≤ z ^ 2 := sq_nonneg z
  have hz2_le : z ^ 2 ≤ 4096 := by nlinarith
  have hBS_pos : (0 : ℝ) < (B_SER : ℝ) := by unfold B_SER; positivity
  have hBS_eq : (B_SER : ℝ) = (SER_TO_EVAL : ℝ) * (B_EVAL : ℝ) := by
    unfold B_SER SER_TO_EVAL B_EVAL; norm_num
  have hSE_pos : (0 : ℝ) < (SER_TO_EVAL : ℝ) := by unfold SER_TO_EVAL; positivity
  have h2dy2_nat : 1 ≤ 2 * (dy * dy) := Nat.mul_pos (by omega) (Nat.mul_pos hdy hdy)
  have hu_div := nat_div_sub_le_one (B_SER * (n * n)) (2 * (dy * dy)) h2dy2_nat
  have hBSz_eq : ((B_SER * (n * n) : Nat) : ℝ) / ((2 * (dy * dy) : Nat) : ℝ) = (B_SER : ℝ) * z := by
    dsimp [z, y]; push_cast; field_simp [hdy_pos.ne']
  have hu_eq : (u : ℝ) = ((B_SER * (n * n) / (2 * (dy * dy)) : Nat) : ℝ) := by
    simp [u, nat_div_def]
  rw [hBSz_eq, ← hu_eq] at hu_div
  have hu_hi : (u : ℝ) ≤ (B_SER : ℝ) * z := by linarith [hu_div.1]
  have hu_lo : (B_SER : ℝ) * z - (u : ℝ) ≤ 1 := hu_div.2
  have hw_div := nat_div_sub_le_one (u * u) B_SER (by unfold B_SER; norm_num)
  have hw_eq : (w : ℝ) = (((u * u) / B_SER : Nat) : ℝ) := by
    simp [w, nat_div_def]
  rw [← hw_eq] at hw_div
  have hu2_le : ((u * u : Nat) : ℝ) ≤ ((B_SER : ℝ) * z) * ((B_SER : ℝ) * z) := by
    push_cast; exact mul_le_mul hu_hi hu_hi (Nat.cast_nonneg u) (mul_nonneg hBS_pos.le hz0)
  have hw_hi : (w : ℝ) ≤ (B_SER : ℝ) * z ^ 2 := by
    have hq : ((u * u : Nat) : ℝ) / (B_SER : ℝ) ≤ (B_SER : ℝ) * z ^ 2 := by
      calc ((u * u : Nat) : ℝ) / (B_SER : ℝ)
        _ ≤ (((B_SER : ℝ) * z) * ((B_SER : ℝ) * z)) / (B_SER : ℝ) :=
            div_le_div_of_nonneg_right hu2_le hBS_pos.le
        _ = (B_SER : ℝ) * z ^ 2 := by field_simp [hBS_pos.ne']
    linarith [hw_div.1, hq]
  have hw_lo : (B_SER : ℝ) * z ^ 2 - (w : ℝ) ≤ 130 := by
    have hdiff_q : (B_SER : ℝ) * z ^ 2 - ((u * u : Nat) : ℝ) / (B_SER : ℝ) ≤ 128 := by
      have hid : (B_SER : ℝ) * z ^ 2 - ((u : ℝ) * (u : ℝ)) / (B_SER : ℝ) =
          (((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * z + (u : ℝ))) / (B_SER : ℝ) := by
        field_simp [hBS_pos.ne']; ring
      push_cast
      rw [hid, div_le_iff₀ hBS_pos]
      have hsum_le : (B_SER : ℝ) * z + (u : ℝ) ≤ 128 * (B_SER : ℝ) := by nlinarith
      have hsum_nn : 0 ≤ (B_SER : ℝ) * z + (u : ℝ) := by positivity
      calc ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * z + (u : ℝ))
        _ ≤ 1 * (128 * (B_SER : ℝ)) := mul_le_mul hu_lo hsum_le hsum_nn zero_le_one
        _ = 128 * (B_SER : ℝ) := one_mul _
    linarith [hw_div.2, hdiff_q]
  have hev_ge1 := allGeOne_sound (allGeOne_evenDensOf hd)
  have hod_ge1 := allGeOne_sound (allGeOne_oddDensOf hd)
  rcases evalPosHorner_sound hz2_0 hz2_le hw_hi hw_lo (evenDensOf d) hev_ge1 with ⟨hev_hi, hev_lo⟩
  rcases evalPosHorner_sound hz2_0 hz2_le hw_hi hw_lo (oddDensOf d) hod_ge1 with ⟨hod0_hi, hod0_lo⟩
  unfold evalSeriesEval19D
  generalize hev_eq : evalPosHorner w (evenDensOf d) = ev at hev_hi hev_lo ⊢
  generalize hod0_eq : evalPosHorner w (oddDensOf d) = od0 at hod0_hi hod0_lo ⊢
  simp only [nat_mul_def, nat_div_def, nat_sub_def]
  set od : Nat := (u * od0) / (d * B_SER)
  have hdBS_nat : 1 ≤ d * B_SER := by unfold B_SER; omega
  have hdiv_od := nat_div_sub_le_one (u * od0) (d * B_SER) hdBS_nat
  change 0 ≤ ((u * od0 : Nat) : ℝ) / ((d * B_SER : Nat) : ℝ) - (od : ℝ) ∧
    ((u * od0 : Nat) : ℝ) / ((d * B_SER : Nat) : ℝ) - (od : ℝ) ≤ 1 at hdiv_od
  have hRodd_nn : 0 ≤ realPosHorner (z ^ 2) (oddDensOf d) := realPosHorner_nonneg hz2_0 _
  have hRodd_le : realPosHorner (z ^ 2) (oddDensOf d) ≤ (rphUbNat (oddDensOf d) : ℝ) :=
    (realPosHorner_mono hz2_0 hz2_le _).trans (realPosHorner_le_rphUbNat _ hod_ge1)
  have hev_err_ub : errPosHorner (evenDensOf d) ≤ (errUbNat (evenDensOf d) : ℝ) :=
    errPosHorner_le_errUbNat _ hev_ge1
  have hod_err_ub : errPosHorner (oddDensOf d) ≤ (errUbNat (oddDensOf d) : ℝ) :=
    errPosHorner_le_errUbNat _ hod_ge1
  have hod_hi : (od : ℝ) ≤ (B_SER : ℝ) * ((z / (d : ℝ)) * realPosHorner (z ^ 2) (oddDensOf d)) := by
    have h1 : (u : ℝ) * (od0 : ℝ) ≤
        ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) (oddDensOf d)) :=
      mul_le_mul hu_hi hod0_hi (Nat.cast_nonneg _) (mul_nonneg hBS_pos.le hz0)
    have h2 : ((u * od0 : Nat) : ℝ) / ((d * B_SER : Nat) : ℝ) ≤
        (B_SER : ℝ) * ((z / (d : ℝ)) * realPosHorner (z ^ 2) (oddDensOf d)) := by
      push_cast
      calc ((u : ℝ) * (od0 : ℝ)) / ((d : ℝ) * (B_SER : ℝ))
        _ ≤ (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) (oddDensOf d))) /
              ((d : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = (B_SER : ℝ) * ((z / (d : ℝ)) * realPosHorner (z ^ 2) (oddDensOf d)) := by
            field_simp [hBS_pos.ne', hd_pos.ne']
    linarith [hdiv_od.1, h2]
  have hod_lo :
      (B_SER : ℝ) * ((z / (d : ℝ)) * realPosHorner (z ^ 2) (oddDensOf d)) - (od : ℝ) ≤
        1 + ((rphUbNat (oddDensOf d) : ℝ) + 64 * (errUbNat (oddDensOf d) : ℝ)) / (d : ℝ) := by
    have hid :
        ((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) (oddDensOf d)) -
          (u : ℝ) * (od0 : ℝ) =
        ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * realPosHorner (z ^ 2) (oddDensOf d)) +
          (u : ℝ) * ((B_SER : ℝ) * realPosHorner (z ^ 2) (oddDensOf d) - (od0 : ℝ)) := by ring
    have ht1 :
        ((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * realPosHorner (z ^ 2) (oddDensOf d)) ≤
          1 * ((B_SER : ℝ) * (rphUbNat (oddDensOf d) : ℝ)) :=
      mul_le_mul hu_lo (mul_le_mul_of_nonneg_left hRodd_le hBS_pos.le)
        (mul_nonneg hBS_pos.le hRodd_nn) zero_le_one
    have hu64 : (u : ℝ) ≤ (B_SER : ℝ) * 64 := by nlinarith
    have ht2 :
        (u : ℝ) * ((B_SER : ℝ) * realPosHorner (z ^ 2) (oddDensOf d) - (od0 : ℝ)) ≤
          ((B_SER : ℝ) * 64) * (errUbNat (oddDensOf d) : ℝ) :=
      mul_le_mul hu64 (hod0_lo.trans hod_err_ub) (by linarith) (by positivity)
    have hq :
        (B_SER : ℝ) * ((z / (d : ℝ)) * realPosHorner (z ^ 2) (oddDensOf d)) -
          ((u * od0 : Nat) : ℝ) / ((d * B_SER : Nat) : ℝ) ≤
        ((rphUbNat (oddDensOf d) : ℝ) + 64 * (errUbNat (oddDensOf d) : ℝ)) / (d : ℝ) := by
      push_cast
      have hrew :
          (B_SER : ℝ) * ((z / (d : ℝ)) * realPosHorner (z ^ 2) (oddDensOf d)) -
            ((u : ℝ) * (od0 : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) =
          (((B_SER : ℝ) * z) * ((B_SER : ℝ) * realPosHorner (z ^ 2) (oddDensOf d)) -
            (u : ℝ) * (od0 : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) := by
        field_simp [hBS_pos.ne', hd_pos.ne']
      rw [hrew, hid]
      calc (((B_SER : ℝ) * z - (u : ℝ)) * ((B_SER : ℝ) * realPosHorner (z ^ 2) (oddDensOf d)) +
              (u : ℝ) * ((B_SER : ℝ) * realPosHorner (z ^ 2) (oddDensOf d) - (od0 : ℝ))) /
            ((d : ℝ) * (B_SER : ℝ))
        _ ≤ (1 * ((B_SER : ℝ) * (rphUbNat (oddDensOf d) : ℝ)) +
              ((B_SER : ℝ) * 64) * (errUbNat (oddDensOf d) : ℝ)) / ((d : ℝ) * (B_SER : ℝ)) :=
            div_le_div_of_nonneg_right (add_le_add ht1 ht2) (by positivity)
        _ = ((rphUbNat (oddDensOf d) : ℝ) + 64 * (errUbNat (oddDensOf d) : ℝ)) / (d : ℝ) := by
            field_simp [hBS_pos.ne', hd_pos.ne']
    linarith [hdiv_od.2, hq]
  let H30 : ℝ :=
    realPosHorner (z ^ 2) (evenDensOf d) - (z / (d : ℝ)) * realPosHorner (z ^ 2) (oddDensOf d)
  have hdiff_bser : |((ev : ℝ) - (od : ℝ)) - (B_SER : ℝ) * H30| ≤ (SER_TO_EVAL : ℝ) := by
    have hbud := series_err_budget_le hd
    dsimp only [H30]
    rw [abs_le]
    constructor <;> linarith [hev_hi, hev_lo, hev_err_ub, hod_hi, hod_lo, hbud]
  have hhorner_eval :
      |(if Nat.ble od ev then sOfNat ((ev - od) / SER_TO_EVAL)
        else ⟨true, (od - ev) / SER_TO_EVAL⟩).toReal - (B_EVAL : ℝ) * H30| ≤ 2 := by
    have hSE_nat : 1 ≤ SER_TO_EVAL := by unfold SER_TO_EVAL; norm_num
    have hquot : |((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) - (B_EVAL : ℝ) * H30| ≤ 1 := by
      have hrew : ((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ) - (B_EVAL : ℝ) * H30 =
          (((ev : ℝ) - (od : ℝ)) - (B_SER : ℝ) * H30) / (SER_TO_EVAL : ℝ) := by
        rw [hBS_eq]; field_simp [hSE_pos.ne']
      rw [hrew, abs_div, abs_of_pos hSE_pos, div_le_one hSE_pos]
      exact hdiff_bser
    by_cases hle : od ≤ ev
    · have hble : Nat.ble od ev = true := Nat.ble_eq.mpr hle
      rw [hble]
      simp only [↓reduceIte, sOfNat_toReal]
      have hd1 := nat_div_sub_le_one (ev - od) SER_TO_EVAL hSE_nat
      rw [Nat.cast_sub hle] at hd1
      have hq := abs_le.mp hquot
      rw [abs_le]; constructor <;> linarith [hd1.1, hd1.2, hq.1, hq.2]
    · have hble : Nat.ble od ev = false :=
        Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
      have hle' : ev ≤ od := Nat.le_of_not_le hle
      rw [hble]
      simp only [Bool.false_eq_true, SInt.toReal, ↓reduceIte]
      have hd1 := nat_div_sub_le_one (od - ev) SER_TO_EVAL hSE_nat
      rw [Nat.cast_sub hle'] at hd1
      have hq := abs_le.mp hquot
      have hneg_q : ((od : ℝ) - (ev : ℝ)) / (SER_TO_EVAL : ℝ) =
          -(((ev : ℝ) - (od : ℝ)) / (SER_TO_EVAL : ℝ)) := by ring
      rw [abs_le]; constructor <;> linarith [hd1.1, hd1.2, hq.1, hq.2, hneg_q]
  have htrunc : |(B_EVAL : ℝ) * H30 - (B_EVAL : ℝ) * sphericalOmega d y| ≤ 1 := by
    dsimp only [H30, z]
    rw [evenDensOf_eq_from hd, oddDensOf_eq_from hd, ← mul_sub, abs_mul,
      abs_of_pos (by unfold B_EVAL; positivity), abs_sub_comm]
    have ht30 := abs_sphericalOmega_sub_horner30_le hd3 hy0 hy11
    calc (B_EVAL : ℝ) * |sphericalOmega d y -
            (realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 14) -
              ((y ^ 2 / 2) / (d : ℝ)) * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 14))|
      _ ≤ (B_EVAL : ℝ) * (1 / 2 ^ 60) :=
          mul_le_mul_of_nonneg_left ht30 (by unfold B_EVAL; positivity)
      _ ≤ 1 := by unfold B_EVAL; norm_num
  calc |(if Nat.ble od ev then sOfNat ((ev - od) / SER_TO_EVAL)
          else ⟨true, (od - ev) / SER_TO_EVAL⟩).toReal - (B_EVAL : ℝ) * sphericalOmega d y|
    _ ≤ |(if Nat.ble od ev then sOfNat ((ev - od) / SER_TO_EVAL)
            else ⟨true, (od - ev) / SER_TO_EVAL⟩).toReal - (B_EVAL : ℝ) * H30| +
          |(B_EVAL : ℝ) * H30 - (B_EVAL : ℝ) * sphericalOmega d y| := by
        simpa using abs_add_le
          ((if Nat.ble od ev then sOfNat ((ev - od) / SER_TO_EVAL)
            else ⟨true, (od - ev) / SER_TO_EVAL⟩).toReal - (B_EVAL : ℝ) * H30)
          ((B_EVAL : ℝ) * H30 - (B_EVAL : ℝ) * sphericalOmega d y)
    _ ≤ 2 + 1 := add_le_add hhorner_eval htrunc
    _ ≤ 35 := by norm_num

private theorem lin_err_le_32 {A B ds dc C den : ℝ}
    (hds : |ds| ≤ 5) (hdc : |dc| ≤ 5) (hC : 0 ≤ C) (hden : 0 < den)
    (hsens : C * (|A| + |B|) / den ≤ 1 / 10) :
    |64 * C * (ds * A - dc * B) / den| ≤ 32 := by
  rw [abs_div, abs_of_pos hden, abs_mul, abs_mul, show |(64 : ℝ)| = 64 by norm_num,
    abs_of_nonneg hC]
  have hab : |ds * A - dc * B| ≤ 5 * (|A| + |B|) := by
    calc |ds * A - dc * B|
      _ ≤ |ds * A| + |dc * B| := abs_sub _ _
      _ = |ds| * |A| + |dc| * |B| := by rw [abs_mul, abs_mul]
      _ ≤ 5 * |A| + 5 * |B| :=
          add_le_add (mul_le_mul_of_nonneg_right hds (abs_nonneg A))
            (mul_le_mul_of_nonneg_right hdc (abs_nonneg B))
      _ = 5 * (|A| + |B|) := by ring
  calc 64 * C * |ds * A - dc * B| / den
    _ ≤ 64 * C * (5 * (|A| + |B|)) / den := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hab (by positivity)) hden.le
    _ = 320 * (C * (|A| + |B|) / den) := by ring
    _ ≤ 320 * (1 / 10) := mul_le_mul_of_nonneg_left hsens (by norm_num)
    _ = 32 := by norm_num

private theorem evalOmegaLarge19D_sound {d n dy : Nat} {sVal cVal : SInt}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19] : List Nat))
    (hdy : 1 ≤ dy) (h11 : 11 * dy ≤ n)
    (hs : |sVal.toReal - (B_LO : ℝ) * Real.sin ((n : ℝ) / (dy : ℝ))| ≤ 5)
    (hc : |cVal.toReal - (B_LO : ℝ) * Real.cos ((n : ℝ) / (dy : ℝ))| ≤ 5) :
    |(evalOmegaLarge19D d n dy sVal cVal).toReal -
      (B_EVAL : ℝ) * sphericalOmega d ((n : ℝ) / (dy : ℝ))| ≤ 35 := by
  let y : ℝ := (n : ℝ) / (dy : ℝ)
  have hdyR : (0 : ℝ) < (dy : ℝ) := by exact_mod_cast hdy
  have h11R : 11 * (dy : ℝ) ≤ (n : ℝ) := by exact_mod_cast h11
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_pos : 0 < y := div_pos hnR hdyR
  let ds : ℝ := sVal.toReal - (B_LO : ℝ) * Real.sin y
  let dc : ℝ := cVal.toReal - (B_LO : ℝ) * Real.cos y
  have hds : |ds| ≤ 5 := hs
  have hdc : |dc| ≤ 5 := hc
  have hs_eq : sVal.toReal = (B_LO : ℝ) * Real.sin y + ds := by dsimp [ds]; ring
  have hc_eq : cVal.toReal = (B_LO : ℝ) * Real.cos y + dc := by dsimp [dc]; ring
  have hBE_eq : (B_EVAL : ℝ) = 64 * (B_LO : ℝ) := by unfold B_EVAL B_LO; norm_num
  have hLO_eq : (LO_TO_EVAL : ℝ) = 64 := by unfold LO_TO_EVAL; norm_num
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change |(sTdivNat (sMulNat sVal (Nat.mul dy LO_TO_EVAL)) n).toReal -
        (B_EVAL : ℝ) * sphericalOmega 3 y| ≤ 35
    have ht := abs_sTdivNat_sub_div_le (sMulNat sVal (Nat.mul dy LO_TO_EVAL)) hn1
    have hq :
        ((sMulNat sVal (Nat.mul dy LO_TO_EVAL)).toReal / (n : ℝ)) -
          (B_EVAL : ℝ) * sphericalOmega 3 y =
        64 * 1 * (ds * (dy : ℝ) - dc * 0) / (n : ℝ) := by
      simp only [sMulNat_toReal, nat_mul_def, Nat.cast_mul, hLO_eq, hs_eq, hBE_eq,
        sphericalOmega_3_eq hy_pos.ne']
      dsimp [y]; field_simp [hnR.ne', hdyR.ne']; ring
    have he := lin_err_le_32 (A := (dy : ℝ)) (B := 0) (C := 1) (den := (n : ℝ))
      hds hdc zero_le_one hnR (by
        rw [abs_of_pos hdyR, abs_zero, add_zero, one_mul]
        exact homog_omega_3_sens_le hdyR h11R)
    rw [← hq] at he
    linarith [abs_sub_le
      ((sTdivNat (sMulNat sVal (Nat.mul dy LO_TO_EVAL)) n).toReal)
      ((sMulNat sVal (Nat.mul dy LO_TO_EVAL)).toReal / (n : ℝ))
      ((B_EVAL : ℝ) * sphericalOmega 3 y), ht, he]
  · have hden1 : 1 ≤ Nat.mul (Nat.mul n n) n := Nat.mul_pos (Nat.mul_pos hn1 hn1) hn1
    set term := sMulNat (sSub (sMulNat sVal dy) (sMulNat cVal n))
      (Nat.mul 3 (Nat.mul (Nat.mul dy dy) LO_TO_EVAL))
    change |(sTdivNat term (Nat.mul (Nat.mul n n) n)).toReal -
        (B_EVAL : ℝ) * sphericalOmega 5 y| ≤ 35
    have ht := abs_sTdivNat_sub_div_le term hden1
    have hq :
        term.toReal / ((Nat.mul (Nat.mul n n) n : Nat) : ℝ) -
          (B_EVAL : ℝ) * sphericalOmega 5 y =
        64 * (3 * (dy : ℝ) ^ 2) * (ds * (dy : ℝ) - dc * (n : ℝ)) / (n : ℝ) ^ 3 := by
      dsimp only [term]
      simp only [sMulNat_toReal, sSub_toReal, nat_mul_def, Nat.cast_mul, Nat.cast_ofNat,
        hLO_eq, hs_eq, hc_eq, hBE_eq, sphericalOmega_5_eq hy_pos.ne']
      dsimp [y]; field_simp [hnR.ne', hdyR.ne']; ring
    have hC : (0 : ℝ) ≤ 3 * (dy : ℝ) ^ 2 := by positivity
    have he := lin_err_le_32 (A := (dy : ℝ)) (B := (n : ℝ)) (C := 3 * (dy : ℝ) ^ 2)
      (den := (n : ℝ) ^ 3) hds hdc hC (pow_pos hnR 3) (by
        rw [abs_of_pos hdyR, abs_of_pos hnR]
        exact homog_omega_5_sens_le hdyR h11R)
    rw [← hq] at he
    linarith [abs_sub_le
      ((sTdivNat term (Nat.mul (Nat.mul n n) n)).toReal)
      (term.toReal / ((Nat.mul (Nat.mul n n) n : Nat) : ℝ))
      ((B_EVAL : ℝ) * sphericalOmega 5 y), ht, he]
  · let denN := Nat.mul (Nat.mul (Nat.mul n n) (Nat.mul n n)) n
    have hden1 : 1 ≤ denN :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn1 hn1) (Nat.mul_pos hn1 hn1)) hn1
    set term := sMulNat
      (sSub (sMul (sMulNat sVal dy) (sDiffNat (Nat.mul 3 (Nat.mul dy dy)) (Nat.mul n n)))
            (sMulNat cVal (Nat.mul 3 (Nat.mul n (Nat.mul dy dy)))))
      (Nat.mul 15 (Nat.mul (Nat.mul dy dy) LO_TO_EVAL))
    change |(sTdivNat term denN).toReal - (B_EVAL : ℝ) * sphericalOmega 7 y| ≤ 35
    have ht := abs_sTdivNat_sub_div_le term hden1
    have hq :
        term.toReal / (denN : ℝ) - (B_EVAL : ℝ) * sphericalOmega 7 y =
        64 * (15 * (dy : ℝ) ^ 2) *
          (ds * ((dy : ℝ) * (3 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2)) -
            dc * (3 * (n : ℝ) * (dy : ℝ) ^ 2)) / (n : ℝ) ^ 5 := by
      dsimp only [term, denN]
      simp only [sMulNat_toReal, sSub_toReal, sMul_toReal, sDiffNat_toReal,
        nat_mul_def, Nat.cast_mul, Nat.cast_ofNat, hLO_eq, hs_eq, hc_eq, hBE_eq,
        sphericalOmega_7_eq hy_pos.ne']
      dsimp [y]; field_simp [hnR.ne', hdyR.ne']; ring
    have hC : (0 : ℝ) ≤ 15 * (dy : ℝ) ^ 2 := by positivity
    have he := lin_err_le_32
      (A := (dy : ℝ) * (3 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2))
      (B := 3 * (n : ℝ) * (dy : ℝ) ^ 2)
      (C := 15 * (dy : ℝ) ^ 2) (den := (n : ℝ) ^ 5)
      hds hdc hC (pow_pos hnR 5) (by
        rw [abs_mul, abs_of_pos hdyR, abs_of_pos (by positivity : 0 < 3 * (n : ℝ) * (dy : ℝ) ^ 2)]
        exact homog_omega_7_sens_le hdyR h11R)
    rw [← hq] at he
    linarith [abs_sub_le
      ((sTdivNat term denN).toReal)
      (term.toReal / (denN : ℝ))
      ((B_EVAL : ℝ) * sphericalOmega 7 y), ht, he]
  · let n2 := Nat.mul n n; let n4 := Nat.mul n2 n2
    let dy2 := Nat.mul dy dy; let dy4 := Nat.mul dy2 dy2
    let denN := Nat.mul (Nat.mul n4 n2) n
    have hn2 : 1 ≤ n2 := Nat.mul_pos hn1 hn1
    have hn4 : 1 ≤ n4 := Nat.mul_pos hn2 hn2
    have hden1 : 1 ≤ denN := Nat.mul_pos (Nat.mul_pos hn4 hn2) hn1
    set term := sMulNat
      (sSub (sMul (sMulNat sVal dy) (sDiffNat (Nat.mul 15 dy2) (Nat.mul 6 n2)))
            (sMul (sMulNat cVal n) (sDiffNat (Nat.mul 15 dy2) n2)))
      (Nat.mul 105 (Nat.mul dy4 LO_TO_EVAL))
    change |(sTdivNat term denN).toReal - (B_EVAL : ℝ) * sphericalOmega 9 y| ≤ 35
    have ht := abs_sTdivNat_sub_div_le term hden1
    have hq :
        term.toReal / (denN : ℝ) - (B_EVAL : ℝ) * sphericalOmega 9 y =
        64 * (105 * (dy : ℝ) ^ 4) *
          (ds * ((dy : ℝ) * (15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2)) -
            dc * ((n : ℝ) * (15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2))) / (n : ℝ) ^ 7 := by
      dsimp only [term, denN, n4, n2, dy4, dy2]
      simp only [sMulNat_toReal, sSub_toReal, sMul_toReal, sDiffNat_toReal,
        nat_mul_def, Nat.cast_mul, Nat.cast_ofNat, hLO_eq, hs_eq, hc_eq, hBE_eq,
        sphericalOmega_9_eq hy_pos.ne']
      dsimp [y]; field_simp [hnR.ne', hdyR.ne']; ring
    have hC : (0 : ℝ) ≤ 105 * (dy : ℝ) ^ 4 := by positivity
    have he := lin_err_le_32
      (A := (dy : ℝ) * (15 * (dy : ℝ) ^ 2 - 6 * (n : ℝ) ^ 2))
      (B := (n : ℝ) * (15 * (dy : ℝ) ^ 2 - (n : ℝ) ^ 2))
      (C := 105 * (dy : ℝ) ^ 4) (den := (n : ℝ) ^ 7)
      hds hdc hC (pow_pos hnR 7) (by
        rw [abs_mul (dy : ℝ), abs_of_pos hdyR, abs_mul (n : ℝ), abs_of_pos hnR]
        exact homog_omega_9_sens_le hdyR h11R)
    rw [← hq] at he
    linarith [abs_sub_le
      ((sTdivNat term denN).toReal)
      (term.toReal / (denN : ℝ))
      ((B_EVAL : ℝ) * sphericalOmega 9 y), ht, he]
  · let n2 := Nat.mul n n; let n4 := Nat.mul n2 n2
    let dy2 := Nat.mul dy dy; let dy4 := Nat.mul dy2 dy2
    let denN := Nat.mul (Nat.mul n4 n4) n
    have hn2 : 1 ≤ n2 := Nat.mul_pos hn1 hn1
    have hn4 : 1 ≤ n4 := Nat.mul_pos hn2 hn2
    have hden1 : 1 ≤ denN := Nat.mul_pos (Nat.mul_pos hn4 hn4) hn1
    set term := sMulNat
      (sSub (sMul sVal (sDiffNat (Nat.add (Nat.mul 105 dy4) n4) (Nat.mul 45 (Nat.mul n2 dy2))))
            (sMul (sMulNat cVal (Nat.mul n dy)) (sDiffNat (Nat.mul 105 dy2) (Nat.mul 10 n2))))
      (Nat.mul 945 (Nat.mul (Nat.mul dy4 dy) LO_TO_EVAL))
    change |(sTdivNat term denN).toReal - (B_EVAL : ℝ) * sphericalOmega 11 y| ≤ 35
    have ht := abs_sTdivNat_sub_div_le term hden1
    have hq :
        term.toReal / (denN : ℝ) - (B_EVAL : ℝ) * sphericalOmega 11 y =
        64 * (945 * (dy : ℝ) ^ 5) *
          (ds * (105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2) -
            dc * ((n : ℝ) * (dy : ℝ) * (105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2))) / (n : ℝ) ^ 9 := by
      dsimp only [term, denN, n4, n2, dy4, dy2]
      simp only [sMulNat_toReal, sSub_toReal, sMul_toReal, sDiffNat_toReal,
        nat_mul_def, nat_add_def, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        hLO_eq, hs_eq, hc_eq, hBE_eq, sphericalOmega_11_eq hy_pos.ne']
      dsimp [y]; field_simp [hnR.ne', hdyR.ne']; ring
    have hC : (0 : ℝ) ≤ 945 * (dy : ℝ) ^ 5 := by positivity
    have he := lin_err_le_32
      (A := 105 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 45 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2)
      (B := (n : ℝ) * (dy : ℝ) * (105 * (dy : ℝ) ^ 2 - 10 * (n : ℝ) ^ 2))
      (C := 945 * (dy : ℝ) ^ 5) (den := (n : ℝ) ^ 9)
      hds hdc hC (pow_pos hnR 9) (by
        rw [abs_mul ((n : ℝ) * (dy : ℝ)), abs_of_pos (mul_pos hnR hdyR)]
        exact homog_omega_11_sens_le hdyR h11R)
    rw [← hq] at he
    linarith [abs_sub_le
      ((sTdivNat term denN).toReal)
      (term.toReal / (denN : ℝ))
      ((B_EVAL : ℝ) * sphericalOmega 11 y), ht, he]
  · let n2 := Nat.mul n n; let n4 := Nat.mul n2 n2; let n6 := Nat.mul n4 n2
    let dy2 := Nat.mul dy dy; let dy4 := Nat.mul dy2 dy2; let dy6 := Nat.mul dy4 dy2
    let denN := Nat.mul (Nat.mul n6 n4) n
    have hn2 : 1 ≤ n2 := Nat.mul_pos hn1 hn1
    have hn4 : 1 ≤ n4 := Nat.mul_pos hn2 hn2
    have hn6 : 1 ≤ n6 := Nat.mul_pos hn4 hn2
    have hden1 : 1 ≤ denN := Nat.mul_pos (Nat.mul_pos hn6 hn4) hn1
    set term := sMulNat
      (sSub (sMul (sMulNat sVal dy)
              (sDiffNat (Nat.add (Nat.mul 945 dy4) (Nat.mul 15 n4)) (Nat.mul 420 (Nat.mul n2 dy2))))
            (sMul (sMulNat cVal n)
              (sDiffNat (Nat.add (Nat.mul 945 dy4) n4) (Nat.mul 105 (Nat.mul n2 dy2)))))
      (Nat.mul 10395 (Nat.mul dy6 LO_TO_EVAL))
    change |(sTdivNat term denN).toReal - (B_EVAL : ℝ) * sphericalOmega 13 y| ≤ 35
    have ht := abs_sTdivNat_sub_div_le term hden1
    have hq :
        term.toReal / (denN : ℝ) - (B_EVAL : ℝ) * sphericalOmega 13 y =
        64 * (10395 * (dy : ℝ) ^ 6) *
          (ds * ((dy : ℝ) * (945 * (dy : ℝ) ^ 4 + 15 * (n : ℝ) ^ 4 - 420 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2)) -
            dc * ((n : ℝ) * (945 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 105 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2))) /
          (n : ℝ) ^ 11 := by
      dsimp only [term, denN, n6, n4, n2, dy6, dy4, dy2]
      simp only [sMulNat_toReal, sSub_toReal, sMul_toReal, sDiffNat_toReal,
        nat_mul_def, nat_add_def, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        hLO_eq, hs_eq, hc_eq, hBE_eq, sphericalOmega_13_eq hy_pos.ne']
      dsimp [y]; field_simp [hnR.ne', hdyR.ne']; ring
    have hC : (0 : ℝ) ≤ 10395 * (dy : ℝ) ^ 6 := by positivity
    have he := lin_err_le_32
      (A := (dy : ℝ) * (945 * (dy : ℝ) ^ 4 + 15 * (n : ℝ) ^ 4 - 420 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2))
      (B := (n : ℝ) * (945 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 4 - 105 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2))
      (C := 10395 * (dy : ℝ) ^ 6) (den := (n : ℝ) ^ 11)
      hds hdc hC (pow_pos hnR 11) (by
        rw [abs_mul (dy : ℝ), abs_of_pos hdyR, abs_mul (n : ℝ), abs_of_pos hnR]
        exact homog_omega_13_sens_le hdyR h11R)
    rw [← hq] at he
    linarith [abs_sub_le
      ((sTdivNat term denN).toReal)
      (term.toReal / (denN : ℝ))
      ((B_EVAL : ℝ) * sphericalOmega 13 y), ht, he]
  · let n2 := Nat.mul n n; let n4 := Nat.mul n2 n2; let n6 := Nat.mul n4 n2
    let dy2 := Nat.mul dy dy; let dy4 := Nat.mul dy2 dy2; let dy6 := Nat.mul dy4 dy2
    let denN := Nat.mul (Nat.mul n6 n6) n
    have hn2 : 1 ≤ n2 := Nat.mul_pos hn1 hn1
    have hn4 : 1 ≤ n4 := Nat.mul_pos hn2 hn2
    have hn6 : 1 ≤ n6 := Nat.mul_pos hn4 hn2
    have hden1 : 1 ≤ denN := Nat.mul_pos (Nat.mul_pos hn6 hn6) hn1
    set term := sMulNat
      (sSub (sMul sVal
              (sDiffNat (Nat.add (Nat.mul 10395 dy6) (Nat.mul 210 (Nat.mul n4 dy2)))
                        (Nat.add (Nat.mul 4725 (Nat.mul n2 dy4)) n6)))
            (sMul (sMulNat cVal (Nat.mul n dy))
              (sDiffNat (Nat.add (Nat.mul 10395 dy4) (Nat.mul 21 n4))
                        (Nat.mul 1260 (Nat.mul n2 dy2)))))
      (Nat.mul 135135 (Nat.mul (Nat.mul dy6 dy) LO_TO_EVAL))
    change |(sTdivNat term denN).toReal - (B_EVAL : ℝ) * sphericalOmega 15 y| ≤ 35
    have ht := abs_sTdivNat_sub_div_le term hden1
    have hq :
        term.toReal / (denN : ℝ) - (B_EVAL : ℝ) * sphericalOmega 15 y =
        64 * (135135 * (dy : ℝ) ^ 7) *
          (ds * ((10395 * (dy : ℝ) ^ 6 + 210 * (n : ℝ) ^ 4 * (dy : ℝ) ^ 2) -
              (4725 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 6)) -
            dc * ((n : ℝ) * (dy : ℝ) *
              ((10395 * (dy : ℝ) ^ 4 + 21 * (n : ℝ) ^ 4) - 1260 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2))) /
          (n : ℝ) ^ 13 := by
      dsimp only [term, denN, n6, n4, n2, dy6, dy4, dy2]
      simp only [sMulNat_toReal, sSub_toReal, sMul_toReal, sDiffNat_toReal,
        nat_mul_def, nat_add_def, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        hLO_eq, hs_eq, hc_eq, hBE_eq, sphericalOmega_15_eq hy_pos.ne']
      dsimp [y]; field_simp [hnR.ne', hdyR.ne']; ring
    have hC : (0 : ℝ) ≤ 135135 * (dy : ℝ) ^ 7 := by positivity
    have he := lin_err_le_32
      (A := (10395 * (dy : ℝ) ^ 6 + 210 * (n : ℝ) ^ 4 * (dy : ℝ) ^ 2) -
        (4725 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 6))
      (B := (n : ℝ) * (dy : ℝ) *
        ((10395 * (dy : ℝ) ^ 4 + 21 * (n : ℝ) ^ 4) - 1260 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 2))
      (C := 135135 * (dy : ℝ) ^ 7) (den := (n : ℝ) ^ 13)
      hds hdc hC (pow_pos hnR 13) (by
        rw [abs_mul ((n : ℝ) * (dy : ℝ)), abs_of_pos (mul_pos hnR hdyR)]
        exact homog_omega_15_sens_le hdyR h11R)
    rw [← hq] at he
    linarith [abs_sub_le
      ((sTdivNat term denN).toReal)
      (term.toReal / (denN : ℝ))
      ((B_EVAL : ℝ) * sphericalOmega 15 y), ht, he]
  · let n2 := Nat.mul n n; let n4 := Nat.mul n2 n2; let n6 := Nat.mul n4 n2; let n8 := Nat.mul n4 n4
    let dy2 := Nat.mul dy dy; let dy4 := Nat.mul dy2 dy2; let dy6 := Nat.mul dy4 dy2; let dy8 := Nat.mul dy4 dy4
    let denN := Nat.mul (Nat.mul n8 n6) n
    have hn2 : 1 ≤ n2 := Nat.mul_pos hn1 hn1
    have hn4 : 1 ≤ n4 := Nat.mul_pos hn2 hn2
    have hn6 : 1 ≤ n6 := Nat.mul_pos hn4 hn2
    have hn8 : 1 ≤ n8 := Nat.mul_pos hn4 hn4
    have hden1 : 1 ≤ denN := Nat.mul_pos (Nat.mul_pos hn8 hn6) hn1
    set term := sMulNat
      (sSub (sMul (sMulNat sVal dy)
              (sDiffNat (Nat.add (Nat.mul 135135 dy6) (Nat.mul 3150 (Nat.mul n4 dy2)))
                        (Nat.add (Nat.mul 62370 (Nat.mul n2 dy4)) (Nat.mul 28 n6))))
            (sMul (sMulNat cVal n)
              (sDiffNat (Nat.add (Nat.mul 135135 dy6) (Nat.mul 378 (Nat.mul n4 dy2)))
                        (Nat.add (Nat.mul 17325 (Nat.mul n2 dy4)) n6))))
      (Nat.mul 2027025 (Nat.mul dy8 LO_TO_EVAL))
    change |(sTdivNat term denN).toReal - (B_EVAL : ℝ) * sphericalOmega 17 y| ≤ 35
    have ht := abs_sTdivNat_sub_div_le term hden1
    have hq :
        term.toReal / (denN : ℝ) - (B_EVAL : ℝ) * sphericalOmega 17 y =
        64 * (2027025 * (dy : ℝ) ^ 8) *
          (ds * ((dy : ℝ) * ((135135 * (dy : ℝ) ^ 6 + 3150 * (n : ℝ) ^ 4 * (dy : ℝ) ^ 2) -
              (62370 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 4 + 28 * (n : ℝ) ^ 6))) -
            dc * ((n : ℝ) * ((135135 * (dy : ℝ) ^ 6 + 378 * (n : ℝ) ^ 4 * (dy : ℝ) ^ 2) -
              (17325 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 6)))) /
          (n : ℝ) ^ 15 := by
      dsimp only [term, denN, n8, n6, n4, n2, dy8, dy6, dy4, dy2]
      simp only [sMulNat_toReal, sSub_toReal, sMul_toReal, sDiffNat_toReal,
        nat_mul_def, nat_add_def, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        hLO_eq, hs_eq, hc_eq, hBE_eq, sphericalOmega_17_eq hy_pos.ne']
      dsimp [y]; field_simp [hnR.ne', hdyR.ne']; ring
    have hC : (0 : ℝ) ≤ 2027025 * (dy : ℝ) ^ 8 := by positivity
    have he := lin_err_le_32
      (A := (dy : ℝ) * ((135135 * (dy : ℝ) ^ 6 + 3150 * (n : ℝ) ^ 4 * (dy : ℝ) ^ 2) -
        (62370 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 4 + 28 * (n : ℝ) ^ 6)))
      (B := (n : ℝ) * ((135135 * (dy : ℝ) ^ 6 + 378 * (n : ℝ) ^ 4 * (dy : ℝ) ^ 2) -
        (17325 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 6)))
      (C := 2027025 * (dy : ℝ) ^ 8) (den := (n : ℝ) ^ 15)
      hds hdc hC (pow_pos hnR 15) (by
        rw [abs_mul (dy : ℝ), abs_of_pos hdyR, abs_mul (n : ℝ), abs_of_pos hnR]
        exact homog_omega_17_sens_le hdyR h11R)
    rw [← hq] at he
    linarith [abs_sub_le
      ((sTdivNat term denN).toReal)
      (term.toReal / (denN : ℝ))
      ((B_EVAL : ℝ) * sphericalOmega 17 y), ht, he]
  · let n2 := Nat.mul n n; let n4 := Nat.mul n2 n2; let n6 := Nat.mul n4 n2; let n8 := Nat.mul n4 n4
    let dy2 := Nat.mul dy dy; let dy4 := Nat.mul dy2 dy2; let dy6 := Nat.mul dy4 dy2; let dy8 := Nat.mul dy4 dy4
    let denN := Nat.mul (Nat.mul n8 n8) n
    have hn2 : 1 ≤ n2 := Nat.mul_pos hn1 hn1
    have hn4 : 1 ≤ n4 := Nat.mul_pos hn2 hn2
    have hn8 : 1 ≤ n8 := Nat.mul_pos hn4 hn4
    have hden1 : 1 ≤ denN := Nat.mul_pos (Nat.mul_pos hn8 hn8) hn1
    set term := sMulNat
      (sSub (sMul sVal
              (sDiffNat (Nat.add (Nat.mul 2027025 dy8)
                          (Nat.add (Nat.mul 51975 (Nat.mul n4 dy4)) n8))
                        (Nat.add (Nat.mul 945945 (Nat.mul n2 dy6)) (Nat.mul 630 (Nat.mul n6 dy2)))))
            (sMul (sMulNat cVal (Nat.mul n dy))
              (sDiffNat (Nat.add (Nat.mul 2027025 dy6) (Nat.mul 6930 (Nat.mul n4 dy2)))
                        (Nat.add (Nat.mul 270270 (Nat.mul n2 dy4)) (Nat.mul 36 n6)))))
      (Nat.mul 34459425 (Nat.mul (Nat.mul dy8 dy) LO_TO_EVAL))
    change |(sTdivNat term denN).toReal - (B_EVAL : ℝ) * sphericalOmega 19 y| ≤ 35
    have ht := abs_sTdivNat_sub_div_le term hden1
    have hq :
        term.toReal / (denN : ℝ) - (B_EVAL : ℝ) * sphericalOmega 19 y =
        64 * (34459425 * (dy : ℝ) ^ 9) *
          (ds * ((2027025 * (dy : ℝ) ^ 8 + 51975 * (n : ℝ) ^ 4 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 8) -
              (945945 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 6 + 630 * (n : ℝ) ^ 6 * (dy : ℝ) ^ 2)) -
            dc * ((n : ℝ) * (dy : ℝ) *
              ((2027025 * (dy : ℝ) ^ 6 + 6930 * (n : ℝ) ^ 4 * (dy : ℝ) ^ 2) -
                (270270 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 4 + 36 * (n : ℝ) ^ 6)))) /
          (n : ℝ) ^ 17 := by
      dsimp only [term, denN, n8, n6, n4, n2, dy8, dy6, dy4, dy2]
      simp only [sMulNat_toReal, sSub_toReal, sMul_toReal, sDiffNat_toReal,
        nat_mul_def, nat_add_def, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        hLO_eq, hs_eq, hc_eq, hBE_eq, sphericalOmega_19_eq hy_pos.ne']
      dsimp [y]; field_simp [hnR.ne', hdyR.ne']; ring
    have hC : (0 : ℝ) ≤ 34459425 * (dy : ℝ) ^ 9 := by positivity
    have he := lin_err_le_32
      (A := (2027025 * (dy : ℝ) ^ 8 + 51975 * (n : ℝ) ^ 4 * (dy : ℝ) ^ 4 + (n : ℝ) ^ 8) -
        (945945 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 6 + 630 * (n : ℝ) ^ 6 * (dy : ℝ) ^ 2))
      (B := (n : ℝ) * (dy : ℝ) *
        ((2027025 * (dy : ℝ) ^ 6 + 6930 * (n : ℝ) ^ 4 * (dy : ℝ) ^ 2) -
          (270270 * (n : ℝ) ^ 2 * (dy : ℝ) ^ 4 + 36 * (n : ℝ) ^ 6)))
      (C := 34459425 * (dy : ℝ) ^ 9) (den := (n : ℝ) ^ 17)
      hds hdc hC (pow_pos hnR 17) (by
        rw [abs_mul ((n : ℝ) * (dy : ℝ)), abs_of_pos (mul_pos hnR hdyR)]
        exact homog_omega_19_sens_le hdyR h11R)
    rw [← hq] at he
    linarith [abs_sub_le
      ((sTdivNat term denN).toReal)
      (term.toReal / (denN : ℝ))
      ((B_EVAL : ℝ) * sphericalOmega 19 y), ht, he]

theorem evalOmPair19D_sound {dLo dHi rNum rDen rHi t0Num : Nat} {vLo vHi : SInt}
    (hdLo : dLo ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19] : List Nat))
    (hdHi : dHi ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19] : List Nat))
    (hrDen : 1 ≤ rDen)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)))
    (hr_hi : (B_HI : ℝ) * ((rNum : ℝ) / (rDen : ℝ)) ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ 26213 * T_GRID)
    (heval : evalOmPair19D dLo dHi rNum rDen rHi t0Num = (true, vLo, vHi)) :
    let θ : ℝ := ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / (T_GRID : ℝ))
    |vLo.toReal - (B_EVAL : ℝ) * sphericalOmega dLo θ| ≤ 35 ∧
    |vHi.toReal - (B_EVAL : ℝ) * sphericalOmega dHi θ| ≤ 35 := by
  dsimp only
  unfold evalOmPair19D at heval
  dsimp only at heval
  have hdy : 1 ≤ Nat.mul T_GRID rDen := Nat.mul_pos (by unfold T_GRID; omega) hrDen
  have hθ_eq : ((rNum : ℝ) / (rDen : ℝ)) * ((t0Num : ℝ) / (T_GRID : ℝ)) =
      ((Nat.mul rNum t0Num : Nat) : ℝ) / ((Nat.mul T_GRID rDen : Nat) : ℝ) := by
    simp only [nat_mul_def, Nat.cast_mul]; ring
  rw [hθ_eq]
  by_cases h11 : Nat.mul 11 (Nat.mul T_GRID rDen) ≤ Nat.mul rNum t0Num
  · have hble : Nat.ble (Nat.mul 11 (Nat.mul T_GRID rDen)) (Nat.mul rNum t0Num) = true :=
      Nat.ble_eq.mpr h11
    rw [hble] at heval
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    cases hok : (evalSinCosNat T_GRID rHi t0Num).ok
    · rw [hok] at heval; simp at heval
    · rw [hok] at heval
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heval
      rcases heval with ⟨_, rfl, rfl⟩
      have hsc := evalSinCosNat_sound (tGrid := T_GRID) (by unfold T_GRID; norm_num)
        hr_lo hr_hi ht0 hok
      dsimp only at hsc
      rw [hθ_eq] at hsc
      have h11' : 11 * Nat.mul T_GRID rDen ≤ Nat.mul rNum t0Num := by simpa [nat_mul_def] using h11
      exact ⟨evalOmegaLarge19D_sound hdLo hdy h11' hsc.2.2.1 hsc.2.2.2,
        evalOmegaLarge19D_sound hdHi hdy h11' hsc.2.2.1 hsc.2.2.2⟩
  · have hble : Nat.ble (Nat.mul 11 (Nat.mul T_GRID rDen)) (Nat.mul rNum t0Num) = false :=
      Bool.eq_false_iff.mpr (fun h => h11 (Nat.ble_eq.mp h))
    rw [hble] at heval
    simp only [Bool.not_false, ↓reduceIte, Prod.mk.injEq] at heval
    rcases heval with ⟨_, rfl, rfl⟩
    have hlt : Nat.mul rNum t0Num < 11 * Nat.mul T_GRID rDen := by
      have : ¬ (11 * Nat.mul T_GRID rDen ≤ Nat.mul rNum t0Num) := by simpa [nat_mul_def] using h11
      omega
    exact ⟨evalSeriesEval19D_sound hdLo hdy hlt, evalSeriesEval19D_sound hdHi hdy hlt⟩

/-! ## Section 4: Second-Order Taylor Midpoint Soundness and Global Coverage Bridge -/

private theorem quadratic_taylor_abs_le {G G' G'' : ℝ → ℝ}
    (hd1 : ∀ u, HasDerivAt G (G' u) u)
    (hd2 : ∀ u, HasDerivAt G' (G'' u) u)
    {t0 h M : ℝ} (hh : 0 ≤ h)
    (hM : ∀ u ∈ Set.Icc (t0 - h) (t0 + h), |G'' u| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - h) (t0 + h)) :
    |G t - G t0 - G' t0 * (t - t0)| ≤ (M / 2) * (t - t0) ^ 2 := by
  let R : ℝ → ℝ := fun u => G u - G t0 - G' t0 * (u - t0)
  let R' : ℝ → ℝ := fun u => G' u - G' t0
  let E : ℝ → ℝ := fun u => (M / 2) * (u - t0) ^ 2
  let E' : ℝ → ℝ := fun u => M * (u - t0)
  have hdR : ∀ u, HasDerivAt R (R' u) u := fun u => by
    have hlin : HasDerivAt (fun s : ℝ => G' t0 * (s - t0)) (G' t0) u := by
      simpa using ((hasDerivAt_id' u).sub_const t0).const_mul (G' t0)
    have h1 := ((hd1 u).sub_const (G t0)).sub hlin
    have hfn : ((fun x => G x - G t0) - fun s => G' t0 * (s - t0)) = R := rfl
    rwa [hfn] at h1
  have hdR' : ∀ u, HasDerivAt R' (G'' u) u := fun u => by
    simpa [R'] using (hd2 u).sub_const (G' t0)
  have hdE : ∀ u, HasDerivAt E (E' u) u := fun u => by
    have hsq : HasDerivAt (fun s : ℝ => (s - t0) ^ 2) (2 * (u - t0)) u := by
      have h1 := ((hasDerivAt_id' u).sub_const t0).pow 2
      have hfn : ((fun x => x - t0) ^ 2) = (fun s : ℝ => (s - t0) ^ 2) := rfl
      rw [hfn] at h1
      simpa using h1
    refine (hsq.const_mul (M / 2)).congr_deriv ?_
    dsimp [E']; ring
  have hdE' : ∀ u, HasDerivAt E' M u := fun u => by
    simpa [E'] using ((hasDerivAt_id' u).sub_const t0).const_mul M
  have hRt0 : R t0 = 0 := by simp [R]
  have hR't0 : R' t0 = 0 := by simp [R']
  have hEt0 : E t0 = 0 := by simp [E]
  have hE't0 : E' t0 = 0 := by simp [E']
  have half_bound : ∀ s : ℝ, (s = 1 ∨ s = -1) → s * R t ≤ E t := by
    intro s hs
    let U : ℝ → ℝ := fun u => E u - s * R u
    let U' : ℝ → ℝ := fun u => E' u - s * R' u
    have hdU : ∀ u, HasDerivAt U (U' u) u := fun u => by
      have h1 := (hdE u).sub ((hdR u).const_mul s)
      have hfn : (E - fun x => s * R x) = U := rfl
      rwa [hfn] at h1
    have hdU' : ∀ u, HasDerivAt U' (M - s * G'' u) u := fun u => by
      have h1 := (hdE' u).sub ((hdR' u).const_mul s)
      have hfn : (E' - fun x => s * R' x) = U' := rfl
      rwa [hfn] at h1
    have hU_diff : Differentiable ℝ U := fun u => (hdU u).differentiableAt
    have hU'_diff : Differentiable ℝ U' := fun u => (hdU' u).differentiableAt
    have hUt0 : U t0 = 0 := by simp [U, hEt0, hRt0]
    have hU't0 : U' t0 = 0 := by simp [U', hE't0, hR't0]
    have hU''_nn : ∀ u ∈ Set.Icc (t0 - h) (t0 + h), 0 ≤ M - s * G'' u := by
      intro u hu
      have habs := abs_le.mp (hM u hu)
      rcases hs with rfl | rfl <;> linarith [habs.1, habs.2]
    rcases le_or_gt t0 t with hge | hlt
    · have hsub : Set.Icc t0 t ⊆ Set.Icc (t0 - h) (t0 + h) := fun u hu =>
        ⟨by linarith [hu.1, hh], by linarith [hu.2, ht.2]⟩
      have hmono' : MonotoneOn U' (Set.Icc t0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t0 t)
          hU'_diff.continuous.continuousOn hU'_diff.differentiableOn ?_
        intro u hu; rw [(hdU' u).deriv]
        exact hU''_nn u (hsub (interior_subset hu))
      have hU'_nn : ∀ u ∈ Set.Icc t0 t, 0 ≤ U' u := fun u hu => by
        rw [← hU't0]; exact hmono' ⟨le_rfl, hge⟩ hu hu.1
      have hmono : MonotoneOn U (Set.Icc t0 t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t0 t)
          hU_diff.continuous.continuousOn hU_diff.differentiableOn ?_
        intro u hu; rw [(hdU u).deriv]
        exact hU'_nn u (interior_subset hu)
      have h0 : U t0 ≤ U t := hmono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
      rw [hUt0] at h0; dsimp [U] at h0; linarith
    · have hle : t ≤ t0 := hlt.le
      have hsub : Set.Icc t t0 ⊆ Set.Icc (t0 - h) (t0 + h) := fun u hu =>
        ⟨by linarith [hu.1, ht.1], by linarith [hu.2, hh]⟩
      have hmono' : MonotoneOn U' (Set.Icc t t0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t t0)
          hU'_diff.continuous.continuousOn hU'_diff.differentiableOn ?_
        intro u hu; rw [(hdU' u).deriv]
        exact hU''_nn u (hsub (interior_subset hu))
      have hU'_np : ∀ u ∈ Set.Icc t t0, U' u ≤ 0 := fun u hu => by
        rw [← hU't0]; exact hmono' hu ⟨hle, le_rfl⟩ hu.2
      have hanti : AntitoneOn U (Set.Icc t t0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t t0)
          hU_diff.continuous.continuousOn hU_diff.differentiableOn ?_
        intro u hu; rw [(hdU u).deriv]
        exact hU'_np u (interior_subset hu)
      have h0 : U t0 ≤ U t := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      rw [hUt0] at h0; dsimp [U] at h0; linarith
  have hp := half_bound 1 (Or.inl rfl)
  have hn := half_bound (-1) (Or.inr rfl)
  change |R t| ≤ E t
  rw [abs_le]; constructor <;> linarith

/-- First derivative of `realRadiiSum`. -/
def realRadiiDeriv1 (rads : List RationalRadius) (t : ℝ) : ℝ :=
  match rads with
  | [] => 0
  | r :: rs =>
    let ρ : ℝ := (r.rNum : ℝ) / (r.rDen : ℝ)
    r.alpha.toReal * ρ * sphericalOmegaDeriv 19 (ρ * t) + realRadiiDeriv1 rs t

/-- Second derivative of `realRadiiSum`. -/
def realRadiiDeriv2 (rads : List RationalRadius) (t : ℝ) : ℝ :=
  match rads with
  | [] => 0
  | r :: rs =>
    let ρ : ℝ := (r.rNum : ℝ) / (r.rDen : ℝ)
    r.alpha.toReal * ρ ^ 2 * sphericalOmegaDeriv2 19 (ρ * t) + realRadiiDeriv2 rs t

private theorem hasDerivAt_realRadiiSum :
    ∀ (rs : List RationalRadius) (t : ℝ),
      HasDerivAt (realRadiiSum rs) (realRadiiDeriv1 rs t) t
  | [], t => by
    have hfn : realRadiiSum [] = fun _ => (0 : ℝ) := rfl
    rw [hfn]; exact hasDerivAt_const t 0
  | r :: rs, t => by
    let ρ : ℝ := (r.rNum : ℝ) / (r.rDen : ℝ)
    have hlin : HasDerivAt (fun u : ℝ => ρ * u) ρ t := by
      simpa using (hasDerivAt_id' t).const_mul ρ
    have h1 := ((hasDerivAt_sphericalOmega 19 (ρ * t)).comp t hlin).const_mul r.alpha.toReal
    have h2 := hasDerivAt_realRadiiSum rs t
    have hfn : realRadiiSum (r :: rs) =
        fun u => r.alpha.toReal * sphericalOmega 19 (ρ * u) + realRadiiSum rs u := rfl
    rw [hfn]
    have hsum := h1.add h2
    have hfn2 : ((fun x => r.alpha.toReal * (sphericalOmega 19 ∘ fun u => ρ * u) x) + realRadiiSum rs) =
        (fun u => r.alpha.toReal * sphericalOmega 19 (ρ * u) + realRadiiSum rs u) := rfl
    rw [hfn2] at hsum
    refine hsum.congr_deriv ?_
    simp only [realRadiiDeriv1]; ring

private theorem hasDerivAt_realRadiiDeriv1 :
    ∀ (rs : List RationalRadius) (t : ℝ),
      HasDerivAt (realRadiiDeriv1 rs) (realRadiiDeriv2 rs t) t
  | [], t => by
    have hfn : realRadiiDeriv1 [] = fun _ => (0 : ℝ) := rfl
    rw [hfn]; exact hasDerivAt_const t 0
  | r :: rs, t => by
    let ρ : ℝ := (r.rNum : ℝ) / (r.rDen : ℝ)
    have hlin : HasDerivAt (fun u : ℝ => ρ * u) ρ t := by
      simpa using (hasDerivAt_id' t).const_mul ρ
    have h1 := ((hasDerivAt_sphericalOmegaDeriv 19 (ρ * t)).comp t hlin).const_mul
      (r.alpha.toReal * ρ)
    have h2 := hasDerivAt_realRadiiDeriv1 rs t
    have hfn : realRadiiDeriv1 (r :: rs) =
        fun u => (r.alpha.toReal * ρ) * sphericalOmegaDeriv 19 (ρ * u) + realRadiiDeriv1 rs u := rfl
    rw [hfn]
    have hsum := h1.add h2
    have hfn2 : ((fun x => (r.alpha.toReal * ρ) * (sphericalOmegaDeriv 19 ∘ fun u => ρ * u) x) +
        realRadiiDeriv1 rs) =
        (fun u => (r.alpha.toReal * ρ) * sphericalOmegaDeriv 19 (ρ * u) + realRadiiDeriv1 rs u) := rfl
    rw [hfn2] at hsum
    refine hsum.congr_deriv ?_
    simp only [realRadiiDeriv2]; ring

/-- First derivative of `realG cert`. -/
def realGDeriv1 (cert : GlobalCert19D) (t : ℝ) : ℝ :=
  (sMulNat cert.c3 2).toReal * sphericalOmegaDeriv 3 t +
    (sMulNat cert.c5 2).toReal * sphericalOmegaDeriv 5 t +
    (sMulNat cert.c7 2).toReal * sphericalOmegaDeriv 7 t +
    (sMulNat cert.c9 2).toReal * sphericalOmegaDeriv 9 t +
    (sMulNat cert.c11 2).toReal * sphericalOmegaDeriv 11 t +
    (sMulNat cert.c13 2).toReal * sphericalOmegaDeriv 13 t +
    (sMulNat cert.c15 2).toReal * sphericalOmegaDeriv 15 t +
    (sMulNat cert.c17 2).toReal * sphericalOmegaDeriv 17 t +
    realRadiiDeriv1 cert.rads t

/-- Second derivative of `realG cert`. -/
def realGDeriv2 (cert : GlobalCert19D) (t : ℝ) : ℝ :=
  (sMulNat cert.c3 2).toReal * sphericalOmegaDeriv2 3 t +
    (sMulNat cert.c5 2).toReal * sphericalOmegaDeriv2 5 t +
    (sMulNat cert.c7 2).toReal * sphericalOmegaDeriv2 7 t +
    (sMulNat cert.c9 2).toReal * sphericalOmegaDeriv2 9 t +
    (sMulNat cert.c11 2).toReal * sphericalOmegaDeriv2 11 t +
    (sMulNat cert.c13 2).toReal * sphericalOmegaDeriv2 13 t +
    (sMulNat cert.c15 2).toReal * sphericalOmegaDeriv2 15 t +
    (sMulNat cert.c17 2).toReal * sphericalOmegaDeriv2 17 t +
    realRadiiDeriv2 cert.rads t

private theorem hasDerivAt_realG (cert : GlobalCert19D) (t : ℝ) :
    HasDerivAt (realG cert) (realGDeriv1 cert t) t := by
  have h0 : HasDerivAt (fun _ : ℝ => (cert.zZeroScaled : ℝ)) 0 t := hasDerivAt_const t _
  have h3 := (hasDerivAt_sphericalOmega 3 t).const_mul (sMulNat cert.c3 2).toReal
  have h5 := (hasDerivAt_sphericalOmega 5 t).const_mul (sMulNat cert.c5 2).toReal
  have h7 := (hasDerivAt_sphericalOmega 7 t).const_mul (sMulNat cert.c7 2).toReal
  have h9 := (hasDerivAt_sphericalOmega 9 t).const_mul (sMulNat cert.c9 2).toReal
  have h11 := (hasDerivAt_sphericalOmega 11 t).const_mul (sMulNat cert.c11 2).toReal
  have h13 := (hasDerivAt_sphericalOmega 13 t).const_mul (sMulNat cert.c13 2).toReal
  have h15 := (hasDerivAt_sphericalOmega 15 t).const_mul (sMulNat cert.c15 2).toReal
  have h17 := (hasDerivAt_sphericalOmega 17 t).const_mul (sMulNat cert.c17 2).toReal
  have hr := hasDerivAt_realRadiiSum cert.rads t
  have hsum := ((((((((h0.add h3).add h5).add h7).add h9).add h11).add h13).add h15).add h17).add hr
  have hfn :
      (((((((((fun _ : ℝ => (cert.zZeroScaled : ℝ)) +
        fun y => (sMulNat cert.c3 2).toReal * sphericalOmega 3 y) +
        fun y => (sMulNat cert.c5 2).toReal * sphericalOmega 5 y) +
        fun y => (sMulNat cert.c7 2).toReal * sphericalOmega 7 y) +
        fun y => (sMulNat cert.c9 2).toReal * sphericalOmega 9 y) +
        fun y => (sMulNat cert.c11 2).toReal * sphericalOmega 11 y) +
        fun y => (sMulNat cert.c13 2).toReal * sphericalOmega 13 y) +
        fun y => (sMulNat cert.c15 2).toReal * sphericalOmega 15 y) +
        fun y => (sMulNat cert.c17 2).toReal * sphericalOmega 17 y) +
        realRadiiSum cert.rads = realG cert := rfl
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  unfold realGDeriv1; ring

private theorem hasDerivAt_realGDeriv1 (cert : GlobalCert19D) (t : ℝ) :
    HasDerivAt (realGDeriv1 cert) (realGDeriv2 cert t) t := by
  have h3 := (hasDerivAt_sphericalOmegaDeriv 3 t).const_mul (sMulNat cert.c3 2).toReal
  have h5 := (hasDerivAt_sphericalOmegaDeriv 5 t).const_mul (sMulNat cert.c5 2).toReal
  have h7 := (hasDerivAt_sphericalOmegaDeriv 7 t).const_mul (sMulNat cert.c7 2).toReal
  have h9 := (hasDerivAt_sphericalOmegaDeriv 9 t).const_mul (sMulNat cert.c9 2).toReal
  have h11 := (hasDerivAt_sphericalOmegaDeriv 11 t).const_mul (sMulNat cert.c11 2).toReal
  have h13 := (hasDerivAt_sphericalOmegaDeriv 13 t).const_mul (sMulNat cert.c13 2).toReal
  have h15 := (hasDerivAt_sphericalOmegaDeriv 15 t).const_mul (sMulNat cert.c15 2).toReal
  have h17 := (hasDerivAt_sphericalOmegaDeriv 17 t).const_mul (sMulNat cert.c17 2).toReal
  have hr := hasDerivAt_realRadiiDeriv1 cert.rads t
  have hsum := (((((((h3.add h5).add h7).add h9).add h11).add h13).add h15).add h17).add hr
  have hfn :
      ((((((((fun y => (sMulNat cert.c3 2).toReal * sphericalOmegaDeriv 3 y) +
        fun y => (sMulNat cert.c5 2).toReal * sphericalOmegaDeriv 5 y) +
        fun y => (sMulNat cert.c7 2).toReal * sphericalOmegaDeriv 7 y) +
        fun y => (sMulNat cert.c9 2).toReal * sphericalOmegaDeriv 9 y) +
        fun y => (sMulNat cert.c11 2).toReal * sphericalOmegaDeriv 11 y) +
        fun y => (sMulNat cert.c13 2).toReal * sphericalOmegaDeriv 13 y) +
        fun y => (sMulNat cert.c15 2).toReal * sphericalOmegaDeriv 15 y) +
        fun y => (sMulNat cert.c17 2).toReal * sphericalOmegaDeriv 17 y) +
        realRadiiDeriv1 cert.rads = realGDeriv1 cert := rfl
  rw [hfn] at hsum
  exact hsum

private theorem curvTerm19D_sound {mag d k : Nat}
    (hd : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19] : List Nat))
    (hk : 1 ≤ k) {t : ℝ} (hkt : (k : ℝ) ≤ t) :
    (mag : ℝ) * |sphericalOmegaDeriv2 d t| ≤ (curvTerm19D mag d k : ℝ) := by
  have hd2 : 2 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hd1 : 1 ≤ d := by omega
  have hd2_mem : d + 2 ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hd_mem : d ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  unfold curvTerm19D
  simp only [nat_add_def]
  refine le_minNat_of_le ?_ ?_
  · calc (mag : ℝ) * |sphericalOmegaDeriv2 d t|
      _ ≤ (mag : ℝ) * (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_sphericalOmegaDeriv2_le hd2 t) (Nat.cast_nonneg _)
      _ = (mag : ℝ) / (d : ℝ) := by ring
      _ ≤ (cdivNat mag d : ℝ) := div_le_cdivNat mag d hd1
  · push_cast
    calc (mag : ℝ) * |sphericalOmegaDeriv2 d t|
      _ ≤ (mag : ℝ) * (|sphericalOmega d t| + |sphericalOmega (d + 2) t|) :=
          mul_le_mul_of_nonneg_left (abs_sphericalOmegaDeriv2_le_sum hd2 t) (Nat.cast_nonneg _)
      _ = (mag : ℝ) * |sphericalOmega d t| + (mag : ℝ) * |sphericalOmega (d + 2) t| :=
          mul_add _ _ _
      _ ≤ (omUb19D mag d k : ℝ) + (omUb19D mag (d + 2) k : ℝ) :=
          add_le_add (omUb19D_sound mag k hk hkt d hd_mem)
            (omUb19D_sound mag k hk hkt (d + 2) hd2_mem)

private theorem realRadiiDeriv2_bound (t : ℝ) :
    ∀ (rs : List RationalRadius),
      checkAllRadii rs = true →
      |realRadiiDeriv2 rs t| ≤
        (calcSmallRQuad2 rs : ℝ) + (calcUnitA2Mag rs : ℝ) * |sphericalOmegaDeriv2 19 t|
  | [], _ => by simp [realRadiiDeriv2, calcSmallRQuad2, calcUnitA2Mag]
  | r :: rs, hall => by
    unfold checkAllRadii at hall
    rw [Bool.and_eq_true] at hall
    have hr := checkRationalRadius_sound hall.1
    have ih := realRadiiDeriv2_bound t rs hall.2
    simp only [realRadiiDeriv2, calcSmallRQuad2, calcUnitA2Mag, nat_add_def, Nat.cast_add]
    have hhead :
        |r.alpha.toReal * ((r.rNum : ℝ) / (r.rDen : ℝ)) ^ 2 *
          sphericalOmegaDeriv2 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t)| ≤
        ((if Nat.beq r.rNum r.rDen then 0
          else cdivNat (Nat.mul r.alpha.mag (Nat.mul r.rNum r.rNum))
                       (Nat.mul 19 (Nat.mul r.rDen r.rDen)) : Nat) : ℝ) +
        ((if Nat.beq r.rNum r.rDen then r.alpha.mag else 0 : Nat) : ℝ) *
          |sphericalOmegaDeriv2 19 t| := by
      by_cases heq : r.rNum = r.rDen
      · have hbeq : Nat.beq r.rNum r.rDen = true := Nat.beq_eq.mpr heq
        have hden_ne : (r.rDen : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast hr.2.1
          exact this.ne'
        rw [hbeq]
        simp only [↓reduceIte, Nat.cast_zero, zero_add, heq, div_self hden_ne, one_pow,
          mul_one, one_mul, abs_mul, abs_sInt_toReal, le_rfl]
      · have hbeq : Nat.beq r.rNum r.rDen = false :=
          Bool.eq_false_iff.mpr (fun h => heq (Nat.beq_eq.mp h))
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, nat_mul_def]
        rw [abs_mul, abs_mul, abs_sInt_toReal, abs_of_nonneg (sq_nonneg _)]
        have hom2 := abs_sphericalOmegaDeriv2_le (d := 19) (by omega)
          (((r.rNum : ℝ) / (r.rDen : ℝ)) * t)
        have hden_pos : (0 : ℝ) < (r.rDen : ℝ) := by exact_mod_cast hr.2.1
        have hden_nat : 1 ≤ 19 * (r.rDen * r.rDen) :=
          Nat.mul_pos (by omega) (Nat.mul_pos hr.2.1 hr.2.1)
        calc (r.alpha.mag : ℝ) * ((r.rNum : ℝ) / (r.rDen : ℝ)) ^ 2 *
              |sphericalOmegaDeriv2 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t)|
          _ ≤ (r.alpha.mag : ℝ) * ((r.rNum : ℝ) / (r.rDen : ℝ)) ^ 2 * (1 / (19 : ℝ)) :=
              mul_le_mul_of_nonneg_left hom2 (by positivity)
          _ = ((r.alpha.mag * (r.rNum * r.rNum) : Nat) : ℝ) /
                ((19 * (r.rDen * r.rDen) : Nat) : ℝ) := by
              push_cast; field_simp [hden_pos.ne']
          _ ≤ _ := div_le_cdivNat _ _ hden_nat
    have htri := abs_add_le
      (r.alpha.toReal * ((r.rNum : ℝ) / (r.rDen : ℝ)) ^ 2 *
        sphericalOmegaDeriv2 19 (((r.rNum : ℝ) / (r.rDen : ℝ)) * t))
      (realRadiiDeriv2 rs t)
    linarith [htri, hhead, ih]

private theorem mSecondDerivUb19D_sound {cert : GlobalCert19D}
    (hg : checkGlobalCert19D cert = true) {tLoNum : Nat} (htLo : T_GRID ≤ tLoNum)
    {t : ℝ} (ht : (tLoNum : ℝ) / (T_GRID : ℝ) ≤ t) :
    |realGDeriv2 cert t| ≤
      (mSecondDerivUb19D cert
        (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
        (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
        (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag tLoNum : ℝ) := by
  rcases unpack_checkGlobalCert19D hg with
    ⟨_, _, hall, _, _, _, _, _, _, _, hsmall, hunitA, _, _, _⟩
  let k : Nat := Nat.div tLoNum T_GRID
  have hTG1 : 1 ≤ T_GRID := by unfold T_GRID; norm_num
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le (by unfold T_GRID; norm_num)).mpr (by simpa using htLo)
  have hkt : (k : ℝ) ≤ t := by
    have hd := (nat_div_sub_le_one tLoNum T_GRID hTG1).1
    have hkeq : (k : ℝ) = ((tLoNum / T_GRID : Nat) : ℝ) := rfl
    linarith
  have hc3 := curvTerm19D_sound (mag := (sMulNat cert.c3 2).mag) (d := 3) (by simp) hk1 hkt
  have hc5 := curvTerm19D_sound (mag := (sMulNat cert.c5 2).mag) (d := 5) (by simp) hk1 hkt
  have hc7 := curvTerm19D_sound (mag := (sMulNat cert.c7 2).mag) (d := 7) (by simp) hk1 hkt
  have hc9 := curvTerm19D_sound (mag := (sMulNat cert.c9 2).mag) (d := 9) (by simp) hk1 hkt
  have hc11 := curvTerm19D_sound (mag := (sMulNat cert.c11 2).mag) (d := 11) (by simp) hk1 hkt
  have hc13 := curvTerm19D_sound (mag := (sMulNat cert.c13 2).mag) (d := 13) (by simp) hk1 hkt
  have hc15 := curvTerm19D_sound (mag := (sMulNat cert.c15 2).mag) (d := 15) (by simp) hk1 hkt
  have hc17 := curvTerm19D_sound (mag := (sMulNat cert.c17 2).mag) (d := 17) (by simp) hk1 hkt
  have hc19 := curvTerm19D_sound (mag := cert.unitA2Mag) (d := 19) (by simp) hk1 hkt
  have hr2 := realRadiiDeriv2_bound t cert.rads hall
  have hsmR : (calcSmallRQuad2 cert.rads : ℝ) ≤ (cert.smallRQuad2 : ℝ) := by exact_mod_cast hsmall
  have hunR : (calcUnitA2Mag cert.rads : ℝ) ≤ (cert.unitA2Mag : ℝ) := by exact_mod_cast hunitA
  have hr2' : |realRadiiDeriv2 cert.rads t| ≤
      (cert.smallRQuad2 : ℝ) + (curvTerm19D cert.unitA2Mag 19 k : ℝ) := by
    have hm19 : (calcUnitA2Mag cert.rads : ℝ) * |sphericalOmegaDeriv2 19 t| ≤
        (cert.unitA2Mag : ℝ) * |sphericalOmegaDeriv2 19 t| :=
      mul_le_mul_of_nonneg_right hunR (abs_nonneg _)
    linarith
  unfold realGDeriv2 mSecondDerivUb19D
  change |(sMulNat cert.c3 2).toReal * sphericalOmegaDeriv2 3 t +
      (sMulNat cert.c5 2).toReal * sphericalOmegaDeriv2 5 t +
      (sMulNat cert.c7 2).toReal * sphericalOmegaDeriv2 7 t +
      (sMulNat cert.c9 2).toReal * sphericalOmegaDeriv2 9 t +
      (sMulNat cert.c11 2).toReal * sphericalOmegaDeriv2 11 t +
      (sMulNat cert.c13 2).toReal * sphericalOmegaDeriv2 13 t +
      (sMulNat cert.c15 2).toReal * sphericalOmegaDeriv2 15 t +
      (sMulNat cert.c17 2).toReal * sphericalOmegaDeriv2 17 t +
      realRadiiDeriv2 cert.rads t| ≤
    (Nat.add cert.smallRQuad2
      (Nat.add (curvTerm19D (sMulNat cert.c3 2).mag 3 k)
        (Nat.add (curvTerm19D (sMulNat cert.c5 2).mag 5 k)
          (Nat.add (curvTerm19D (sMulNat cert.c7 2).mag 7 k)
            (Nat.add (curvTerm19D (sMulNat cert.c9 2).mag 9 k)
              (Nat.add (curvTerm19D (sMulNat cert.c11 2).mag 11 k)
                (Nat.add (curvTerm19D (sMulNat cert.c13 2).mag 13 k)
                  (Nat.add (curvTerm19D (sMulNat cert.c15 2).mag 15 k)
                    (Nat.add (curvTerm19D (sMulNat cert.c17 2).mag 17 k)
                             (curvTerm19D cert.unitA2Mag 19 k))))))))) : ℝ)
  simp only [nat_add_def, Nat.cast_add]
  have habs_term : ∀ (a : SInt) (d : Nat),
      |a.toReal * sphericalOmegaDeriv2 d t| = (a.mag : ℝ) * |sphericalOmegaDeriv2 d t| := by
    intro a d; rw [abs_mul, abs_sInt_toReal]
  have htri := abs_sum9_le
    ((sMulNat cert.c3 2).toReal * sphericalOmegaDeriv2 3 t)
    ((sMulNat cert.c5 2).toReal * sphericalOmegaDeriv2 5 t)
    ((sMulNat cert.c7 2).toReal * sphericalOmegaDeriv2 7 t)
    ((sMulNat cert.c9 2).toReal * sphericalOmegaDeriv2 9 t)
    ((sMulNat cert.c11 2).toReal * sphericalOmegaDeriv2 11 t)
    ((sMulNat cert.c13 2).toReal * sphericalOmegaDeriv2 13 t)
    ((sMulNat cert.c15 2).toReal * sphericalOmegaDeriv2 15 t)
    ((sMulNat cert.c17 2).toReal * sphericalOmegaDeriv2 17 t)
    (realRadiiDeriv2 cert.rads t)
  rw [habs_term, habs_term, habs_term, habs_term, habs_term, habs_term, habs_term, habs_term] at htri
  linarith

private theorem accumRadiiMidpoint19D_sound {t0Num : Nat} (ht0 : t0Num ≤ 26213 * T_GRID) :
    ∀ (rs : List RationalRadius) (gAcc lAcc gOut lOut : SInt),
      checkAllRadii rs = true →
      accumRadiiMidpoint19D t0Num rs gAcc lAcc = (true, gOut, lOut) →
      let t0 : ℝ := (t0Num : ℝ) / (T_GRID : ℝ)
      |gOut.toReal - (gAcc.toReal + (B_EVAL : ℝ) * realRadiiSum rs t0)| ≤
        35 * (sumAlphaMag rs : ℝ) ∧
      |lOut.toReal - (lAcc.toReal + (B_EVAL : ℝ) * (t0 * realRadiiDeriv1 rs t0))| ≤
        1190 * (sumAlphaMag rs : ℝ)
  | [], gAcc, lAcc, gOut, lOut, _, hacc => by
    unfold accumRadiiMidpoint19D at hacc
    simp only [Prod.mk.injEq, true_and] at hacc
    rcases hacc with ⟨rfl, rfl⟩
    simp [realRadiiSum, realRadiiDeriv1, sumAlphaMag]
  | r :: rs, gAcc, lAcc, gOut, lOut, hall, hacc => by
    unfold checkAllRadii at hall
    rw [Bool.and_eq_true] at hall
    have hr := checkRationalRadius_sound hall.1
    unfold accumRadiiMidpoint19D at hacc
    rcases hev : evalOmPair19D 17 19 r.rNum r.rDen r.rHi t0Num with ⟨_ | _, om17, om19⟩
    · rw [hev] at hacc; simp at hacc
    · rw [hev] at hacc
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
      rcases evalOmPair19D_sound (by simp) (by simp) hr.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2 ht0 hev
        with ⟨he17, he19⟩
      dsimp only at he17 he19 ⊢
      let t0 : ℝ := (t0Num : ℝ) / (T_GRID : ℝ)
      let ρ : ℝ := (r.rNum : ℝ) / (r.rDen : ℝ)
      have ih := accumRadiiMidpoint19D_sound ht0 rs
        (sAdd gAcc (sMul r.alpha om19))
        (sAdd lAcc (sMul (sMulNat r.alpha 17) (sSub om17 om19)))
        gOut lOut hall.2 hacc
      dsimp only at ih
      simp only [realRadiiSum, realRadiiDeriv1, sumAlphaMag, nat_add_def, Nat.cast_add,
        sAdd_toReal, sMul_toReal, sMulNat_toReal, sSub_toReal, Nat.cast_ofNat] at ih ⊢
      have hg_step :
          |r.alpha.toReal * om19.toReal - (B_EVAL : ℝ) * (r.alpha.toReal * sphericalOmega 19 (ρ * t0))| ≤
            35 * (r.alpha.mag : ℝ) := by
        have hrew : r.alpha.toReal * om19.toReal -
            (B_EVAL : ℝ) * (r.alpha.toReal * sphericalOmega 19 (ρ * t0)) =
            r.alpha.toReal * (om19.toReal - (B_EVAL : ℝ) * sphericalOmega 19 (ρ * t0)) := by ring
        rw [hrew, abs_mul, abs_sInt_toReal, mul_comm (35 : ℝ)]
        exact mul_le_mul_of_nonneg_left he19 (Nat.cast_nonneg _)
      have hl_id : t0 * (r.alpha.toReal * ρ * sphericalOmegaDeriv 19 (ρ * t0)) =
          (r.alpha.toReal * 17) * (sphericalOmega 17 (ρ * t0) - sphericalOmega 19 (ρ * t0)) := by
        have hm := mul_sphericalOmegaDeriv (d := 19) (by omega) (ρ * t0)
        norm_num at hm
        calc t0 * (r.alpha.toReal * ρ * sphericalOmegaDeriv 19 (ρ * t0))
          _ = r.alpha.toReal * ((ρ * t0) * sphericalOmegaDeriv 19 (ρ * t0)) := by ring
          _ = r.alpha.toReal * (17 * (sphericalOmega 17 (ρ * t0) - sphericalOmega 19 (ρ * t0))) := by
              rw [hm]
          _ = _ := by ring
      have hl_step :
          |(r.alpha.toReal * 17) * (om17.toReal - om19.toReal) -
              (B_EVAL : ℝ) * (t0 * (r.alpha.toReal * ρ * sphericalOmegaDeriv 19 (ρ * t0)))| ≤
            1190 * (r.alpha.mag : ℝ) := by
        rw [hl_id]
        have hrew :
            (r.alpha.toReal * 17) * (om17.toReal - om19.toReal) -
              (B_EVAL : ℝ) * ((r.alpha.toReal * 17) *
                (sphericalOmega 17 (ρ * t0) - sphericalOmega 19 (ρ * t0))) =
            r.alpha.toReal * (17 * ((om17.toReal - (B_EVAL : ℝ) * sphericalOmega 17 (ρ * t0)) -
              (om19.toReal - (B_EVAL : ℝ) * sphericalOmega 19 (ρ * t0)))) := by ring
        rw [hrew, abs_mul, abs_sInt_toReal, abs_mul, show |(17 : ℝ)| = 17 by norm_num]
        have hdiff70 :
            |(om17.toReal - (B_EVAL : ℝ) * sphericalOmega 17 (ρ * t0)) -
              (om19.toReal - (B_EVAL : ℝ) * sphericalOmega 19 (ρ * t0))| ≤ 70 :=
          (abs_sub _ _).trans (by linarith [he17, he19])
        calc (r.alpha.mag : ℝ) * (17 * |(om17.toReal - (B_EVAL : ℝ) * sphericalOmega 17 (ρ * t0)) -
                (om19.toReal - (B_EVAL : ℝ) * sphericalOmega 19 (ρ * t0))|)
          _ ≤ (r.alpha.mag : ℝ) * (17 * 70) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
          _ = 1190 * (r.alpha.mag : ℝ) := by ring
      refine ⟨?_, ?_⟩
      · have hsplit :
            gOut.toReal - (gAcc.toReal + (B_EVAL : ℝ) *
              (r.alpha.toReal * sphericalOmega 19 (ρ * t0) + realRadiiSum rs t0)) =
            (gOut.toReal - (gAcc.toReal + r.alpha.toReal * om19.toReal +
              (B_EVAL : ℝ) * realRadiiSum rs t0)) +
            (r.alpha.toReal * om19.toReal -
              (B_EVAL : ℝ) * (r.alpha.toReal * sphericalOmega 19 (ρ * t0))) := by ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (by linarith [ih.1, hg_step])
      · have hsplit :
            lOut.toReal - (lAcc.toReal + (B_EVAL : ℝ) *
              (t0 * (r.alpha.toReal * ρ * sphericalOmegaDeriv 19 (ρ * t0) +
                realRadiiDeriv1 rs t0))) =
            (lOut.toReal - (lAcc.toReal +
              r.alpha.toReal * 17 * (om17.toReal - om19.toReal) +
              (B_EVAL : ℝ) * (t0 * realRadiiDeriv1 rs t0))) +
            ((r.alpha.toReal * 17) * (om17.toReal - om19.toReal) -
              (B_EVAL : ℝ) * (t0 * (r.alpha.toReal * ρ * sphericalOmegaDeriv 19 (ρ * t0)))) := by
          ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (by linarith [ih.2, hl_step])

private theorem midpoint_g_err_le (cert : GlobalCert19D) (t0 : ℝ)
    (om3Val om5Val om7Val om9Val om11Val om13Val om15Val om17Val gInit gApp : SInt)
    (herrG : Nat.mul 35 (Nat.add (sMulNat cert.c3 2).mag (Nat.add (sMulNat cert.c5 2).mag
      (Nat.add (sMulNat cert.c7 2).mag (Nat.add (sMulNat cert.c9 2).mag
        (Nat.add (sMulNat cert.c11 2).mag (Nat.add (sMulNat cert.c13 2).mag
          (Nat.add (sMulNat cert.c15 2).mag (Nat.add (sMulNat cert.c17 2).mag
            (sumAlphaMag cert.rads))))))))) ≤ cert.errG)
    (hgInit : gInit = sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
      (sAdd (sMul (sMulNat cert.c3 2) om3Val)
        (sAdd (sMul (sMulNat cert.c5 2) om5Val)
          (sAdd (sMul (sMulNat cert.c7 2) om7Val)
            (sAdd (sMul (sMulNat cert.c9 2) om9Val)
              (sAdd (sMul (sMulNat cert.c11 2) om11Val)
                (sAdd (sMul (sMulNat cert.c13 2) om13Val)
                  (sAdd (sMul (sMulNat cert.c15 2) om15Val)
                        (sMul (sMulNat cert.c17 2) om17Val)))))))))
    (ho3 : |om3Val.toReal - (B_EVAL : ℝ) * sphericalOmega 3 t0| ≤ 35)
    (ho5 : |om5Val.toReal - (B_EVAL : ℝ) * sphericalOmega 5 t0| ≤ 35)
    (ho7 : |om7Val.toReal - (B_EVAL : ℝ) * sphericalOmega 7 t0| ≤ 35)
    (ho9 : |om9Val.toReal - (B_EVAL : ℝ) * sphericalOmega 9 t0| ≤ 35)
    (ho11 : |om11Val.toReal - (B_EVAL : ℝ) * sphericalOmega 11 t0| ≤ 35)
    (ho13 : |om13Val.toReal - (B_EVAL : ℝ) * sphericalOmega 13 t0| ≤ 35)
    (ho15 : |om15Val.toReal - (B_EVAL : ℝ) * sphericalOmega 15 t0| ≤ 35)
    (ho17 : |om17Val.toReal - (B_EVAL : ℝ) * sphericalOmega 17 t0| ≤ 35)
    (hrG : |gApp.toReal - (gInit.toReal + (B_EVAL : ℝ) * realRadiiSum cert.rads t0)| ≤
      35 * (sumAlphaMag cert.rads : ℝ)) :
    |gApp.toReal - (B_EVAL : ℝ) * realG cert t0| ≤ (cert.errG : ℝ) := by
  have herrG_r :
      35 * (((sMulNat cert.c3 2).mag : ℝ) + ((sMulNat cert.c5 2).mag : ℝ) +
        ((sMulNat cert.c7 2).mag : ℝ) + ((sMulNat cert.c9 2).mag : ℝ) +
        ((sMulNat cert.c11 2).mag : ℝ) + ((sMulNat cert.c13 2).mag : ℝ) +
        ((sMulNat cert.c15 2).mag : ℝ) + ((sMulNat cert.c17 2).mag : ℝ) +
        (sumAlphaMag cert.rads : ℝ)) ≤ (cert.errG : ℝ) := by
    simp only [nat_mul_def, nat_add_def] at herrG
    have hcast : (((35 * ((sMulNat cert.c3 2).mag + ((sMulNat cert.c5 2).mag +
        ((sMulNat cert.c7 2).mag + ((sMulNat cert.c9 2).mag +
        ((sMulNat cert.c11 2).mag + ((sMulNat cert.c13 2).mag +
        ((sMulNat cert.c15 2).mag + ((sMulNat cert.c17 2).mag +
          sumAlphaMag cert.rads))))))))) : Nat) : ℝ) ≤ (cert.errG : ℝ) := by exact_mod_cast herrG
    push_cast at hcast; linarith
  have term_g : ∀ (a v : SInt) (d : Nat),
      |v.toReal - (B_EVAL : ℝ) * sphericalOmega d t0| ≤ 35 →
      |a.toReal * v.toReal - (B_EVAL : ℝ) * (a.toReal * sphericalOmega d t0)| ≤
        35 * (a.mag : ℝ) := by
    intro a v d hv
    have hrew : a.toReal * v.toReal - (B_EVAL : ℝ) * (a.toReal * sphericalOmega d t0) =
        a.toReal * (v.toReal - (B_EVAL : ℝ) * sphericalOmega d t0) := by ring
    rw [hrew, abs_mul, abs_sInt_toReal, mul_comm (35 : ℝ)]
    exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
  have hg3 := term_g (sMulNat cert.c3 2) om3Val 3 ho3
  have hg5 := term_g (sMulNat cert.c5 2) om5Val 5 ho5
  have hg7 := term_g (sMulNat cert.c7 2) om7Val 7 ho7
  have hg9 := term_g (sMulNat cert.c9 2) om9Val 9 ho9
  have hg11 := term_g (sMulNat cert.c11 2) om11Val 11 ho11
  have hg13 := term_g (sMulNat cert.c13 2) om13Val 13 ho13
  have hg15 := term_g (sMulNat cert.c15 2) om15Val 15 ho15
  have hg17 := term_g (sMulNat cert.c17 2) om17Val 17 ho17
  have hgInit_eq : gInit.toReal =
      (cert.zZeroScaled : ℝ) * (B_EVAL : ℝ) +
      (sMulNat cert.c3 2).toReal * om3Val.toReal + (sMulNat cert.c5 2).toReal * om5Val.toReal +
      (sMulNat cert.c7 2).toReal * om7Val.toReal + (sMulNat cert.c9 2).toReal * om9Val.toReal +
      (sMulNat cert.c11 2).toReal * om11Val.toReal + (sMulNat cert.c13 2).toReal * om13Val.toReal +
      (sMulNat cert.c15 2).toReal * om15Val.toReal + (sMulNat cert.c17 2).toReal * om17Val.toReal := by
    rw [hgInit]
    simp only [sAdd_toReal, sOfNat_toReal, sMul_toReal, nat_mul_def, Nat.cast_mul]
    ring
  have hdecomp :
      gApp.toReal - (B_EVAL : ℝ) * realG cert t0 =
      (gApp.toReal - (gInit.toReal + (B_EVAL : ℝ) * realRadiiSum cert.rads t0)) +
      ((sMulNat cert.c3 2).toReal * om3Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c3 2).toReal * sphericalOmega 3 t0)) +
      ((sMulNat cert.c5 2).toReal * om5Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c5 2).toReal * sphericalOmega 5 t0)) +
      ((sMulNat cert.c7 2).toReal * om7Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c7 2).toReal * sphericalOmega 7 t0)) +
      ((sMulNat cert.c9 2).toReal * om9Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c9 2).toReal * sphericalOmega 9 t0)) +
      ((sMulNat cert.c11 2).toReal * om11Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c11 2).toReal * sphericalOmega 11 t0)) +
      ((sMulNat cert.c13 2).toReal * om13Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c13 2).toReal * sphericalOmega 13 t0)) +
      ((sMulNat cert.c15 2).toReal * om15Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c15 2).toReal * sphericalOmega 15 t0)) +
      ((sMulNat cert.c17 2).toReal * om17Val.toReal -
        (B_EVAL : ℝ) * ((sMulNat cert.c17 2).toReal * sphericalOmega 17 t0)) := by
    rw [hgInit_eq]; unfold realG; ring
  rw [hdecomp]
  exact (abs_sum9_le ..).trans (by linarith)

private theorem midpoint_l_err_le (cert : GlobalCert19D) (t0 : ℝ)
    (c1Eval om3Val om5Val om7Val om9Val om11Val om13Val om15Val om17Val lInit lApp : SInt)
    (herrL : Nat.add (Nat.mul 355 (sMulNat cert.c3 2).mag)
      (Nat.add (Nat.mul 210 (sMulNat cert.c5 2).mag)
        (Nat.add (Nat.mul 350 (sMulNat cert.c7 2).mag)
          (Nat.add (Nat.mul 490 (sMulNat cert.c9 2).mag)
            (Nat.add (Nat.mul 630 (sMulNat cert.c11 2).mag)
              (Nat.add (Nat.mul 770 (sMulNat cert.c13 2).mag)
                (Nat.add (Nat.mul 910 (sMulNat cert.c15 2).mag)
                  (Nat.add (Nat.mul 1050 (sMulNat cert.c17 2).mag)
                           (Nat.mul 1190 (sumAlphaMag cert.rads))))))))) ≤ cert.errL)
    (hlInit : lInit = sAdd (sMul (sMulNat cert.c3 2) (sSub c1Eval om3Val))
      (sAdd (sMul (sMulNat (sMulNat cert.c5 2) 3) (sSub om3Val om5Val))
        (sAdd (sMul (sMulNat (sMulNat cert.c7 2) 5) (sSub om5Val om7Val))
          (sAdd (sMul (sMulNat (sMulNat cert.c9 2) 7) (sSub om7Val om9Val))
            (sAdd (sMul (sMulNat (sMulNat cert.c11 2) 9) (sSub om9Val om11Val))
              (sAdd (sMul (sMulNat (sMulNat cert.c13 2) 11) (sSub om11Val om13Val))
                (sAdd (sMul (sMulNat (sMulNat cert.c15 2) 13) (sSub om13Val om15Val))
                      (sMul (sMulNat (sMulNat cert.c17 2) 15) (sSub om15Val om17Val)))))))))
    (hc1 : |c1Eval.toReal - (B_EVAL : ℝ) * Real.cos t0| ≤ 320)
    (ho3 : |om3Val.toReal - (B_EVAL : ℝ) * sphericalOmega 3 t0| ≤ 35)
    (ho5 : |om5Val.toReal - (B_EVAL : ℝ) * sphericalOmega 5 t0| ≤ 35)
    (ho7 : |om7Val.toReal - (B_EVAL : ℝ) * sphericalOmega 7 t0| ≤ 35)
    (ho9 : |om9Val.toReal - (B_EVAL : ℝ) * sphericalOmega 9 t0| ≤ 35)
    (ho11 : |om11Val.toReal - (B_EVAL : ℝ) * sphericalOmega 11 t0| ≤ 35)
    (ho13 : |om13Val.toReal - (B_EVAL : ℝ) * sphericalOmega 13 t0| ≤ 35)
    (ho15 : |om15Val.toReal - (B_EVAL : ℝ) * sphericalOmega 15 t0| ≤ 35)
    (ho17 : |om17Val.toReal - (B_EVAL : ℝ) * sphericalOmega 17 t0| ≤ 35)
    (hrL : |lApp.toReal - (lInit.toReal + (B_EVAL : ℝ) * (t0 * realRadiiDeriv1 cert.rads t0))| ≤
      1190 * (sumAlphaMag cert.rads : ℝ)) :
    |lApp.toReal - (B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0)| ≤ (cert.errL : ℝ) := by
  have herrL_r :
      355 * ((sMulNat cert.c3 2).mag : ℝ) + 210 * ((sMulNat cert.c5 2).mag : ℝ) +
        350 * ((sMulNat cert.c7 2).mag : ℝ) + 490 * ((sMulNat cert.c9 2).mag : ℝ) +
        630 * ((sMulNat cert.c11 2).mag : ℝ) + 770 * ((sMulNat cert.c13 2).mag : ℝ) +
        910 * ((sMulNat cert.c15 2).mag : ℝ) + 1050 * ((sMulNat cert.c17 2).mag : ℝ) +
        1190 * (sumAlphaMag cert.rads : ℝ) ≤ (cert.errL : ℝ) := by
    simp only [nat_mul_def, nat_add_def] at herrL
    have hcast : (((355 * (sMulNat cert.c3 2).mag + (210 * (sMulNat cert.c5 2).mag +
        (350 * (sMulNat cert.c7 2).mag + (490 * (sMulNat cert.c9 2).mag +
        (630 * (sMulNat cert.c11 2).mag + (770 * (sMulNat cert.c13 2).mag +
        (910 * (sMulNat cert.c15 2).mag + (1050 * (sMulNat cert.c17 2).mag +
          1190 * sumAlphaMag cert.rads)))))))) : Nat) : ℝ) ≤ (cert.errL : ℝ) := by
      exact_mod_cast herrL
    push_cast at hcast; linarith
  have hl3 :
      |(sMulNat cert.c3 2).toReal * (c1Eval.toReal - om3Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c3 2).toReal * (t0 * sphericalOmegaDeriv 3 t0))| ≤
      355 * ((sMulNat cert.c3 2).mag : ℝ) := by
    rw [mul_sphericalOmegaDeriv_3 t0]
    have hrew :
        (sMulNat cert.c3 2).toReal * (c1Eval.toReal - om3Val.toReal) -
          (B_EVAL : ℝ) * ((sMulNat cert.c3 2).toReal * (Real.cos t0 - sphericalOmega 3 t0)) =
        (sMulNat cert.c3 2).toReal * ((c1Eval.toReal - (B_EVAL : ℝ) * Real.cos t0) -
          (om3Val.toReal - (B_EVAL : ℝ) * sphericalOmega 3 t0)) := by ring
    rw [hrew, abs_mul, abs_sInt_toReal, mul_comm (355 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith [hc1, ho3])) (Nat.cast_nonneg _)
  have term_l : ∀ (a vPrev vCur : SInt) (d : Nat), 4 ≤ d →
      |vPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) t0| ≤ 35 →
      |vCur.toReal - (B_EVAL : ℝ) * sphericalOmega d t0| ≤ 35 →
      |(a.toReal * ((d - 2 : Nat) : ℝ)) * (vPrev.toReal - vCur.toReal) -
          (B_EVAL : ℝ) * (a.toReal * (t0 * sphericalOmegaDeriv d t0))| ≤
        (70 * ((d - 2 : Nat) : ℝ)) * (a.mag : ℝ) := by
    intro a vPrev vCur d hd4 hp hc
    rw [mul_sphericalOmegaDeriv hd4 t0]
    have hrew :
        (a.toReal * ((d - 2 : Nat) : ℝ)) * (vPrev.toReal - vCur.toReal) -
          (B_EVAL : ℝ) * (a.toReal * (((d - 2 : Nat) : ℝ) *
            (sphericalOmega (d - 2) t0 - sphericalOmega d t0))) =
        a.toReal * (((d - 2 : Nat) : ℝ) *
          ((vPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) t0) -
            (vCur.toReal - (B_EVAL : ℝ) * sphericalOmega d t0))) := by ring
    rw [hrew, abs_mul, abs_sInt_toReal, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h70 :
        |(vPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) t0) -
          (vCur.toReal - (B_EVAL : ℝ) * sphericalOmega d t0)| ≤ 70 :=
      (abs_sub _ _).trans (by linarith [hp, hc])
    calc (a.mag : ℝ) * (((d - 2 : Nat) : ℝ) *
            |(vPrev.toReal - (B_EVAL : ℝ) * sphericalOmega (d - 2) t0) -
              (vCur.toReal - (B_EVAL : ℝ) * sphericalOmega d t0)|)
      _ ≤ (a.mag : ℝ) * (((d - 2 : Nat) : ℝ) * 70) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h70 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = (70 * ((d - 2 : Nat) : ℝ)) * (a.mag : ℝ) := by ring
  have hl5 := term_l (sMulNat cert.c5 2) om3Val om5Val 5 (by omega) ho3 ho5
  have hl7 := term_l (sMulNat cert.c7 2) om5Val om7Val 7 (by omega) ho5 ho7
  have hl9 := term_l (sMulNat cert.c9 2) om7Val om9Val 9 (by omega) ho7 ho9
  have hl11 := term_l (sMulNat cert.c11 2) om9Val om11Val 11 (by omega) ho9 ho11
  have hl13 := term_l (sMulNat cert.c13 2) om11Val om13Val 13 (by omega) ho11 ho13
  have hl15 := term_l (sMulNat cert.c15 2) om13Val om15Val 15 (by omega) ho13 ho15
  have hl17 := term_l (sMulNat cert.c17 2) om15Val om17Val 17 (by omega) ho15 ho17
  norm_num at hl5 hl7 hl9 hl11 hl13 hl15 hl17
  have hlInit_eq : lInit.toReal =
      (sMulNat cert.c3 2).toReal * (c1Eval.toReal - om3Val.toReal) +
      ((sMulNat cert.c5 2).toReal * 3) * (om3Val.toReal - om5Val.toReal) +
      ((sMulNat cert.c7 2).toReal * 5) * (om5Val.toReal - om7Val.toReal) +
      ((sMulNat cert.c9 2).toReal * 7) * (om7Val.toReal - om9Val.toReal) +
      ((sMulNat cert.c11 2).toReal * 9) * (om9Val.toReal - om11Val.toReal) +
      ((sMulNat cert.c13 2).toReal * 11) * (om11Val.toReal - om13Val.toReal) +
      ((sMulNat cert.c15 2).toReal * 13) * (om13Val.toReal - om15Val.toReal) +
      ((sMulNat cert.c17 2).toReal * 15) * (om15Val.toReal - om17Val.toReal) := by
    rw [hlInit]
    simp only [sAdd_toReal, sMul_toReal, sMulNat_toReal, sSub_toReal, Nat.cast_ofNat]
    ring
  have hdecomp :
      lApp.toReal - (B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0) =
      (lApp.toReal - (lInit.toReal + (B_EVAL : ℝ) * (t0 * realRadiiDeriv1 cert.rads t0))) +
      ((sMulNat cert.c3 2).toReal * (c1Eval.toReal - om3Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c3 2).toReal * (t0 * sphericalOmegaDeriv 3 t0))) +
      (((sMulNat cert.c5 2).toReal * 3) * (om3Val.toReal - om5Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c5 2).toReal * (t0 * sphericalOmegaDeriv 5 t0))) +
      (((sMulNat cert.c7 2).toReal * 5) * (om5Val.toReal - om7Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c7 2).toReal * (t0 * sphericalOmegaDeriv 7 t0))) +
      (((sMulNat cert.c9 2).toReal * 7) * (om7Val.toReal - om9Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c9 2).toReal * (t0 * sphericalOmegaDeriv 9 t0))) +
      (((sMulNat cert.c11 2).toReal * 9) * (om9Val.toReal - om11Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c11 2).toReal * (t0 * sphericalOmegaDeriv 11 t0))) +
      (((sMulNat cert.c13 2).toReal * 11) * (om11Val.toReal - om13Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c13 2).toReal * (t0 * sphericalOmegaDeriv 13 t0))) +
      (((sMulNat cert.c15 2).toReal * 13) * (om13Val.toReal - om15Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c15 2).toReal * (t0 * sphericalOmegaDeriv 15 t0))) +
      (((sMulNat cert.c17 2).toReal * 15) * (om15Val.toReal - om17Val.toReal) -
        (B_EVAL : ℝ) * ((sMulNat cert.c17 2).toReal * (t0 * sphericalOmegaDeriv 17 t0))) := by
    rw [hlInit_eq]; unfold realGDeriv1; ring
  rw [hdecomp]
  exact (abs_sum9_le ..).trans (by linarith)

theorem checkMidpointAt19D_sound {cert : GlobalCert19D}
    (hg : checkGlobalCert19D cert = true) {t0Num hNum : Nat}
    (hmid : checkMidpointAt19D cert t0Num hNum = true) :
    ∀ {t : ℝ},
      ((t0Num - hNum : Nat) : ℝ) / (T_GRID : ℝ) ≤ t →
      t ≤ ((t0Num + hNum : Nat) : ℝ) / (T_GRID : ℝ) →
      0 ≤ realG cert t := by
  have hg_save := hg
  rcases unpack_checkGlobalCert19D hg with
    ⟨_, htTailMax, hall, _, _, _, _, _, _, _, _, _, herrG, herrL, _⟩
  unfold checkMidpointAt19D at hmid
  dsimp only at hmid
  cases hguard : (Nat.ble 1 hNum && Nat.ble (Nat.add T_GRID hNum) t0Num &&
      Nat.ble (Nat.add t0Num hNum) (Nat.mul cert.tTail T_GRID))
  · rw [hguard] at hmid; simp at hmid
  · rw [hguard] at hmid
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def, nat_mul_def] at hguard
    rcases hguard with ⟨⟨hh1, hlo_ok⟩, hhi_ok⟩
    have ht0_bound : t0Num ≤ 26213 * T_GRID := by
      have : T_TAIL_MAX ≤ 26213 := by unfold T_TAIL_MAX; omega
      have : cert.tTail * T_GRID ≤ 26213 * T_GRID := Nat.mul_le_mul_right T_GRID (htTailMax.trans this)
      omega
    generalize hsc1_eq : evalSinCosNat T_GRID B_HI t0Num = sc1 at hmid
    cases hsc1_ok : sc1.ok
    · rw [hsc1_ok] at hmid; simp at hmid
    · rw [hsc1_ok] at hmid
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
      rcases he35 : evalOmPair19D 3 5 1 1 B_HI t0Num with ⟨_ | _, om3Val, om5Val⟩
      · rw [he35] at hmid; simp at hmid
      rcases he79 : evalOmPair19D 7 9 1 1 B_HI t0Num with ⟨_ | _, om7Val, om9Val⟩
      · rw [he35, he79] at hmid; simp at hmid
      rcases he1113 : evalOmPair19D 11 13 1 1 B_HI t0Num with ⟨_ | _, om11Val, om13Val⟩
      · rw [he35, he79, he1113] at hmid; simp at hmid
      rcases he1517 : evalOmPair19D 15 17 1 1 B_HI t0Num with ⟨_ | _, om15Val, om17Val⟩
      · rw [he35, he79, he1113, he1517] at hmid; simp at hmid
      rw [he35, he79, he1113, he1517] at hmid
      simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmid
      generalize hgInit_eq :
        sAdd (sOfNat (Nat.mul cert.zZeroScaled B_EVAL))
          (sAdd (sMul (sMulNat cert.c3 2) om3Val)
            (sAdd (sMul (sMulNat cert.c5 2) om5Val)
              (sAdd (sMul (sMulNat cert.c7 2) om7Val)
                (sAdd (sMul (sMulNat cert.c9 2) om9Val)
                  (sAdd (sMul (sMulNat cert.c11 2) om11Val)
                    (sAdd (sMul (sMulNat cert.c13 2) om13Val)
                      (sAdd (sMul (sMulNat cert.c15 2) om15Val)
                            (sMul (sMulNat cert.c17 2) om17Val)))))))) = gInit at hmid
      generalize hlInit_eq :
        sAdd (sMul (sMulNat cert.c3 2) (sSub (sMulNat (sSigned (!sc1.cosNeg) sc1.cosMag) LO_TO_EVAL) om3Val))
          (sAdd (sMul (sMulNat (sMulNat cert.c5 2) 3) (sSub om3Val om5Val))
            (sAdd (sMul (sMulNat (sMulNat cert.c7 2) 5) (sSub om5Val om7Val))
              (sAdd (sMul (sMulNat (sMulNat cert.c9 2) 7) (sSub om7Val om9Val))
                (sAdd (sMul (sMulNat (sMulNat cert.c11 2) 9) (sSub om9Val om11Val))
                  (sAdd (sMul (sMulNat (sMulNat cert.c13 2) 11) (sSub om11Val om13Val))
                    (sAdd (sMul (sMulNat (sMulNat cert.c15 2) 13) (sSub om13Val om15Val))
                          (sMul (sMulNat (sMulNat cert.c17 2) 15) (sSub om15Val om17Val)))))))) = lInit at hmid
      rcases hacc : accumRadiiMidpoint19D t0Num cert.rads gInit lInit with ⟨_ | _, gApp, lApp⟩
      · rw [hacc] at hmid; simp at hmid
      · rw [hacc] at hmid
        dsimp only at hmid
        cases hgneg : gApp.neg
        · rw [hgneg] at hmid
          simp only [Bool.false_eq_true, Bool.or_false, Bool.not_true, ↓reduceIte,
            Nat.ble_eq, nat_sub_def, nat_add_def, nat_mul_def] at hmid
          intro t ht_lo ht_hi
          let t0 : ℝ := (t0Num : ℝ) / (T_GRID : ℝ)
          let h : ℝ := (hNum : ℝ) / (T_GRID : ℝ)
          have hTG_pos : (0 : ℝ) < (T_GRID : ℝ) := by unfold T_GRID; positivity
          have hBE_pos : (0 : ℝ) < (B_EVAL : ℝ) := by unfold B_EVAL; positivity
          have ht0_pos : (0 : ℝ) < (t0Num : ℝ) := by
            have : 1 ≤ t0Num := by unfold T_GRID at hlo_ok; omega
            exact_mod_cast this
          have hh_nn : 0 ≤ h := by dsimp [h]; positivity
          have hle_t0 : hNum ≤ t0Num := by omega
          have ht_mem : t ∈ Set.Icc (t0 - h) (t0 + h) := by
            dsimp [t0, h]
            constructor
            · have : (t0Num : ℝ) / (T_GRID : ℝ) - (hNum : ℝ) / (T_GRID : ℝ) =
                  ((t0Num - hNum : Nat) : ℝ) / (T_GRID : ℝ) := by
                rw [Nat.cast_sub hle_t0]; ring
              linarith
            · have : (t0Num : ℝ) / (T_GRID : ℝ) + (hNum : ℝ) / (T_GRID : ℝ) =
                  ((t0Num + hNum : Nat) : ℝ) / (T_GRID : ℝ) := by
                push_cast; ring
              linarith
          have hr1_lo : (B_HI : ℝ) ≤ (B_HI : ℝ) * (((1 : Nat) : ℝ) / ((1 : Nat) : ℝ)) := by norm_num
          have hr1_hi : (B_HI : ℝ) * (((1 : Nat) : ℝ) / ((1 : Nat) : ℝ)) ≤ (B_HI : ℝ) + 1 := by norm_num
          have hsc1_ok' : (evalSinCosNat T_GRID B_HI t0Num).ok = true := by rwa [hsc1_eq]
          have hsc1 := evalSinCosNat_sound (tGrid := T_GRID) (by unfold T_GRID; norm_num)
            (r := 1) (by norm_num) (by norm_num) ht0_bound hsc1_ok'
          dsimp only at hsc1
          rw [one_mul, hsc1_eq] at hsc1
          have hc1_err :
              |(sMulNat (sSigned (!sc1.cosNeg) sc1.cosMag) LO_TO_EVAL).toReal -
                (B_EVAL : ℝ) * Real.cos t0| ≤ 320 := by
            dsimp only [t0]
            rw [sMulNat_toReal]
            have hBE_eq : (B_EVAL : ℝ) = (B_LO : ℝ) * (LO_TO_EVAL : ℝ) := by
              unfold B_EVAL B_LO LO_TO_EVAL; norm_num
            have hLO_eq : (LO_TO_EVAL : ℝ) = 64 := by unfold LO_TO_EVAL; norm_num
            rw [hBE_eq, hLO_eq]
            have hrew : (sSigned (!sc1.cosNeg) sc1.cosMag).toReal * 64 -
                (B_LO : ℝ) * 64 * Real.cos ((t0Num : ℝ) / (T_GRID : ℝ)) =
                64 * ((sSigned (!sc1.cosNeg) sc1.cosMag).toReal -
                  (B_LO : ℝ) * Real.cos ((t0Num : ℝ) / (T_GRID : ℝ))) := by ring
            rw [hrew, abs_mul, show |(64 : ℝ)| = 64 by norm_num]
            linarith [hsc1.2.2.2]
          rcases evalOmPair19D_sound (by simp) (by simp) (by omega) hr1_lo hr1_hi ht0_bound he35
            with ⟨ho3, ho5⟩
          rcases evalOmPair19D_sound (by simp) (by simp) (by omega) hr1_lo hr1_hi ht0_bound he79
            with ⟨ho7, ho9⟩
          rcases evalOmPair19D_sound (by simp) (by simp) (by omega) hr1_lo hr1_hi ht0_bound he1113
            with ⟨ho11, ho13⟩
          rcases evalOmPair19D_sound (by simp) (by simp) (by omega) hr1_lo hr1_hi ht0_bound he1517
            with ⟨ho15, ho17⟩
          have h11_one : ((1 : Nat) : ℝ) / ((1 : Nat) : ℝ) * ((t0Num : ℝ) / (T_GRID : ℝ)) = t0 := by
            dsimp [t0]; norm_num
          rw [h11_one] at ho3 ho5 ho7 ho9 ho11 ho13 ho15 ho17
          rcases accumRadiiMidpoint19D_sound ht0_bound cert.rads gInit lInit gApp lApp hall hacc
            with ⟨hrG, hrL⟩
          change |gApp.toReal - (gInit.toReal + (B_EVAL : ℝ) * realRadiiSum cert.rads t0)| ≤
            35 * (sumAlphaMag cert.rads : ℝ) at hrG
          change |lApp.toReal - (lInit.toReal + (B_EVAL : ℝ) * (t0 * realRadiiDeriv1 cert.rads t0))| ≤
            1190 * (sumAlphaMag cert.rads : ℝ) at hrL
          have hgApp_eq : gApp.toReal = (gApp.mag : ℝ) := by
            unfold SInt.toReal; simp [hgneg]
          have hg_err := midpoint_g_err_le cert t0
            om3Val om5Val om7Val om9Val om11Val om13Val om15Val om17Val gInit gApp
            herrG hgInit_eq.symm ho3 ho5 ho7 ho9 ho11 ho13 ho15 ho17 hrG
          have hl_err := midpoint_l_err_le cert t0
            (sMulNat (sSigned (!sc1.cosNeg) sc1.cosMag) LO_TO_EVAL)
            om3Val om5Val om7Val om9Val om11Val om13Val om15Val om17Val lInit lApp
            herrL hlInit_eq.symm hc1_err ho3 ho5 ho7 ho9 ho11 ho13 ho15 ho17 hrL
          generalize hm2_eq :
            mSecondDerivUb19D cert
              (sMulNat cert.c3 2).mag (sMulNat cert.c5 2).mag (sMulNat cert.c7 2).mag
              (sMulNat cert.c9 2).mag (sMulNat cert.c11 2).mag (sMulNat cert.c13 2).mag
              (sMulNat cert.c15 2).mag (sMulNat cert.c17 2).mag (t0Num - hNum) = m2Ub at hmid
          have htLo_ge : T_GRID ≤ t0Num - hNum := by omega
          have hm2_bound : ∀ u ∈ Set.Icc (t0 - h) (t0 + h), |realGDeriv2 cert u| ≤ (m2Ub : ℝ) := by
            intro u hu
            rw [← hm2_eq]
            exact mSecondDerivUb19D_sound hg_save htLo_ge (by
              have : (t0 - h) = ((t0Num - hNum : Nat) : ℝ) / (T_GRID : ℝ) := by
                dsimp [t0, h]; rw [Nat.cast_sub hle_t0]; ring
              linarith [hu.1])
          have htay := quadratic_taylor_abs_le (hasDerivAt_realG cert) (hasDerivAt_realGDeriv1 cert)
            hh_nn hm2_bound ht_mem
          have hdt_le : |t - t0| ≤ h := by
            rw [abs_le]; constructor <;> linarith [ht_mem.1, ht_mem.2]
          have hdt2_le : (t - t0) ^ 2 ≤ h ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hdt_le 2
          have hl_abs : |(B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0)| ≤
              (lApp.mag : ℝ) + (cert.errL : ℝ) := by
            have h1 := abs_sub_abs_le_abs_sub ((B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0)) lApp.toReal
            rw [abs_sub_comm, abs_sInt_toReal] at h1
            linarith [h1, hl_err]
          have hlin_term :
              (B_EVAL : ℝ) * (t0Num : ℝ) * |realGDeriv1 cert t0 * (t - t0)| ≤
                (hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) := by
            have ht0_pos' : 0 < t0 := div_pos ht0_pos hTG_pos
            have hrew : (B_EVAL : ℝ) * (t0Num : ℝ) * |realGDeriv1 cert t0 * (t - t0)| =
                |(B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0)| * ((T_GRID : ℝ) * |t - t0|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hBE_pos, abs_of_pos ht0_pos']
              dsimp [t0]
              field_simp [hTG_pos.ne']
            rw [hrew]
            have htg_dt : (T_GRID : ℝ) * |t - t0| ≤ (hNum : ℝ) := by
              have hm := mul_le_mul_of_nonneg_left hdt_le hTG_pos.le
              dsimp [h] at hm
              rwa [mul_div_cancel₀ _ hTG_pos.ne'] at hm
            calc |(B_EVAL : ℝ) * (t0 * realGDeriv1 cert t0)| * ((T_GRID : ℝ) * |t - t0|)
              _ ≤ ((lApp.mag : ℝ) + (cert.errL : ℝ)) * (hNum : ℝ) :=
                  mul_le_mul hl_abs htg_dt (by positivity) (by positivity)
              _ = (hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) := mul_comm _ _
          have hquad_term :
              (B_EVAL : ℝ) * (t0Num : ℝ) * (((m2Ub : ℝ) / 2) * (t - t0) ^ 2) ≤
                (cdivNat (B_EVAL * t0Num * m2Ub * hNum * hNum) (2 * (T_GRID * T_GRID)) : ℝ) := by
            have hden1 : 1 ≤ 2 * (T_GRID * T_GRID) := by unfold T_GRID; norm_num
            calc (B_EVAL : ℝ) * (t0Num : ℝ) * (((m2Ub : ℝ) / 2) * (t - t0) ^ 2)
              _ ≤ (B_EVAL : ℝ) * (t0Num : ℝ) * (((m2Ub : ℝ) / 2) * h ^ 2) := by gcongr
              _ = ((B_EVAL * t0Num * m2Ub * hNum * hNum : Nat) : ℝ) /
                    ((2 * (T_GRID * T_GRID) : Nat) : ℝ) := by
                  dsimp [h]; push_cast; field_simp [hTG_pos.ne']
              _ ≤ _ := div_le_cdivNat _ _ hden1
          have hg0_lo :
              (t0Num : ℝ) * (gApp.mag : ℝ) - (t0Num : ℝ) * (cert.errG : ℝ) ≤
                (B_EVAL : ℝ) * (t0Num : ℝ) * realG cert t0 := by
            have hlo := (abs_le.mp hg_err).2
            rw [hgApp_eq] at hlo
            nlinarith
          have htay_lo :
              (B_EVAL : ℝ) * (t0Num : ℝ) * realG cert t0 -
                (B_EVAL : ℝ) * (t0Num : ℝ) * |realGDeriv1 cert t0 * (t - t0)| -
                (B_EVAL : ℝ) * (t0Num : ℝ) * (((m2Ub : ℝ) / 2) * (t - t0) ^ 2) ≤
              (B_EVAL : ℝ) * (t0Num : ℝ) * realG cert t := by
            have h1 : realG cert t0 - |realGDeriv1 cert t0 * (t - t0)| -
                ((m2Ub : ℝ) / 2) * (t - t0) ^ 2 ≤ realG cert t := by
              linarith [(abs_le.mp htay).1, le_abs_self (realGDeriv1 cert t0 * (t - t0)),
                neg_le_abs (realGDeriv1 cert t0 * (t - t0))]
            have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos hBE_pos ht0_pos).le
            linarith
          have hmid_r :
              (t0Num : ℝ) * (cert.errG : ℝ) +
                ((hNum : ℝ) * ((lApp.mag : ℝ) + (cert.errL : ℝ)) +
                  (cdivNat (B_EVAL * t0Num * m2Ub * hNum * hNum) (2 * (T_GRID * T_GRID)) : ℝ)) ≤
              (t0Num : ℝ) * (gApp.mag : ℝ) := by exact_mod_cast hmid
          have hprod_nn : 0 ≤ (B_EVAL : ℝ) * (t0Num : ℝ) * realG cert t := by
            linarith [hg0_lo, htay_lo, hlin_term, hquad_term, hmid_r]
          exact nonneg_of_mul_nonneg_right hprod_nn (mul_pos hBE_pos ht0_pos)
        · rw [hgneg] at hmid; simp at hmid

theorem checkBandChain19D_sound {cert : GlobalCert19D}
    (hg : checkGlobalCert19D cert = true) :
    ∀ (cur targetEnd : Nat) (hs : List Nat),
      checkBandChain19D cert cur targetEnd hs = true →
      ∀ {t : ℝ}, (cur : ℝ) / (T_GRID : ℝ) ≤ t → t < (targetEnd : ℝ) / (T_GRID : ℝ) →
        0 ≤ realG cert t
  | cur, targetEnd, [], hchain => by
    unfold checkBandChain19D at hchain
    rw [Nat.beq_eq] at hchain
    subst hchain
    intro h1 h2; linarith
  | cur, targetEnd, h :: hs, hchain => by
    unfold checkBandChain19D at hchain
    simp only [Bool.and_eq_true, Nat.ble_eq] at hchain
    rcases hchain with ⟨⟨_, hmid⟩, hrest⟩
    refine glue_band_nonneg (T_GRID : ℝ) (b := Nat.add cur (Nat.mul 2 h))
      (fun {t} hlo hhi => ?_)
      (checkBandChain19D_sound hg _ targetEnd hs hrest)
    have hsub : Nat.add cur h - h = cur := by change cur + h - h = cur; omega
    have hadd : Nat.add cur h + h = Nat.add cur (Nat.mul 2 h) := by
      change cur + h + h = cur + 2 * h; omega
    refine checkMidpointAt19D_sound hg hmid ?_ ?_
    · rwa [hsub]
    · rw [hadd]; exact hhi.le

theorem realDual19D_nonneg_of_covered {cert : GlobalCert19D}
    (hg : checkGlobalCert19D cert = true)
    (hcover : ∀ {t : ℝ}, (T_GRID : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) → 0 ≤ realG cert t)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ realDual19D cert t := by
  have hw2 : (0 : ℝ) < (W2_DEN : ℝ) := by unfold W2_DEN; positivity
  suffices hG : 0 ≤ realG cert t by
    rw [realG_eq_w2_mul_realDual19D hg t] at hG
    exact nonneg_of_mul_nonneg_right hG hw2
  rcases le_or_gt t 1 with ht1 | ht1
  · exact realG_nonneg_near_origin hg ht ht1
  · rcases lt_or_ge t (cert.tTail : ℝ) with htt | htt
    · have hTG_ne : (T_GRID : ℝ) ≠ 0 := by unfold T_GRID; norm_num
      have h1 : (T_GRID : ℝ) / (T_GRID : ℝ) ≤ t := by rw [div_self hTG_ne]; exact ht1.le
      have h2 : t < ((cert.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) := by
        push_cast; rw [mul_div_cancel_right₀ _ hTG_ne]; exact htt
      exact hcover h1 h2
    · exact realG_nonneg_tail hg htt

theorem compact_volume_le_of_covered19D {cert : GlobalCert19D}
    (hg : checkGlobalCert19D cert = true)
    (hcover : ∀ {t : ℝ}, (T_GRID : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) → 0 ≤ realG cert t)
    {L : ℝ} (hL : 0 < L) {K : Set Space19}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L)
    (hK_avoid : IsUnitDistanceAvoiding K) :
    (volume K).toReal ≤ ((cert.bBoundNum : ℝ) / (W_DEN : ℝ)) * (L + 2) ^ 19 :=
  compact_volume_le_of_dualProfile19D (by unfold W_DEN; positivity)
    (cert.c19.toReal / (W_DEN : ℝ)) (cert.c17.toReal / (W_DEN : ℝ))
    (cert.c15.toReal / (W_DEN : ℝ)) (cert.c13.toReal / (W_DEN : ℝ))
    (cert.c11.toReal / (W_DEN : ℝ)) (cert.c9.toReal / (W_DEN : ℝ))
    (cert.c7.toReal / (W_DEN : ℝ)) (cert.c5.toReal / (W_DEN : ℝ))
    (cert.c3.toReal / (W_DEN : ℝ)) (realCuts cert.cuts)
    (realDual19D_zero_ge_one hg)
    (fun _ ht => realDual19D_nonneg_of_covered hg hcover ht)
    hL hK_comp hK_cube hK_avoid

theorem upperCubeDensity_le_of_covered19D {cert : GlobalCert19D}
    (hg : checkGlobalCert19D cert = true)
    (hcover : ∀ {t : ℝ}, (T_GRID : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) → 0 ≤ realG cert t)
    {A : Set Space19} (hA_meas : NullMeasurableSet A volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) :=
  upperCubeDensity_le_of_dualProfile19D (by unfold W_DEN; positivity)
    (cert.c19.toReal / (W_DEN : ℝ)) (cert.c17.toReal / (W_DEN : ℝ))
    (cert.c15.toReal / (W_DEN : ℝ)) (cert.c13.toReal / (W_DEN : ℝ))
    (cert.c11.toReal / (W_DEN : ℝ)) (cert.c9.toReal / (W_DEN : ℝ))
    (cert.c7.toReal / (W_DEN : ℝ)) (cert.c5.toReal / (W_DEN : ℝ))
    (cert.c3.toReal / (W_DEN : ℝ)) (realCuts cert.cuts)
    (realDual19D_zero_ge_one hg)
    (fun _ ht => realDual19D_nonneg_of_covered hg hcover ht)
    hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_covered19D {cert : GlobalCert19D}
    (hg : checkGlobalCert19D cert = true)
    (hcover : ∀ {t : ℝ}, (T_GRID : ℝ) / (T_GRID : ℝ) ≤ t →
      t < ((cert.tTail * T_GRID : Nat) : ℝ) / (T_GRID : ℝ) → 0 ≤ realG cert t) :
    unitDistanceSupremeDensity ≤ (cert.bBoundNum : ℝ) / (W_DEN : ℝ) :=
  unitDistanceSupremeDensity_le_of_dualProfile19D (by unfold W_DEN; positivity)
    (cert.c19.toReal / (W_DEN : ℝ)) (cert.c17.toReal / (W_DEN : ℝ))
    (cert.c15.toReal / (W_DEN : ℝ)) (cert.c13.toReal / (W_DEN : ℝ))
    (cert.c11.toReal / (W_DEN : ℝ)) (cert.c9.toReal / (W_DEN : ℝ))
    (cert.c7.toReal / (W_DEN : ℝ)) (cert.c5.toReal / (W_DEN : ℝ))
    (cert.c3.toReal / (W_DEN : ℝ)) (realCuts cert.cuts)
    (realDual19D_zero_ge_one hg)
    (fun _ ht => realDual19D_nonneg_of_covered hg hcover ht)

end

end TruthMines.Results.UnitDistanceDensity19D
