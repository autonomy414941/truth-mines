/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.CompactifiedAffineX
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.AffineTranslation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Addition in the ordinary topology of an elliptic point group

A reciprocal abscissa controls the normalized coordinates at the point
at infinity. A reciprocal slope controls convergence at inverse pairs,
including a vertical tangent. Fixed translations then reduce joint
continuity to one pair with distinct abscissas.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped Topology Classical

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

private theorem tendsto_zero_of_small_quadratic {K α : Type*} [NormedField K]
    {l : Filter α} {v b c : α → K}
    (hb : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 0))
    (he : ∀ᶠ a in l, v a ^ 2 + b a * v a = c a) : Tendsto v l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hb (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hc (ε ^ 2 / 2) (half_pos (sq_pos_of_pos hε)), he] with a hba hca hea
  simp only [dist_zero_right] at hba hca ⊢
  by_contra! hv
  have hv' : 0 < ‖v a‖ := hε.trans_le hv
  have hmain : ‖v a‖ ^ 2 ≤ ‖c a‖ + ‖b a‖ * ‖v a‖ := by
    rw [← norm_pow, eq_sub_of_add_eq hea, ← norm_mul]
    exact norm_sub_le _ _
  have hc' : ε ^ 2 ≤ ‖v a‖ ^ 2 := sq_le_sq' (by linarith) hv
  have hm := mul_lt_mul_of_pos_right hba hv'
  have hma := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv (by norm_num : 0 ≤ (2 : ℝ))) hv'.le
  nlinarith

private theorem tendsto_zero_of_tendsto_sq {K α : Type*} [NormedField K]
    {l : Filter α} {v : α → K}
    (h : Tendsto (fun a ↦ v a ^ 2) l (𝓝 0)) : Tendsto v l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 h (ε ^ 2) (sq_pos_of_pos hε)] with a ha
  simp only [dist_zero_right, norm_pow] at ha ⊢
  by_contra! hv
  exact (not_lt_of_ge (sq_le_sq' (by linarith [norm_nonneg (v a)]) hv)) ha


private theorem arch_native_infinity_limits {K : Type*} [NontriviallyNormedField K]
    [ProperSpace K] (W : WeierstrassCurve K) [W.IsElliptic] :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    Tendsto (nativeZ W) (𝓝 0) (𝓝 0) ∧
      Tendsto (nativeSecantInfinityUnit W) (𝓝 0) (𝓝 1) := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let R : G → K := nativePointReciprocalX W
  let V (P : G) := (nativeAffineCoordinates W P).2 * R P ^ 2
  let B (P : G) := W.a₁ * R P + W.a₃ * R P ^ 2
  let C (P : G) := R P + W.a₂ * R P ^ 2 + W.a₄ * R P ^ 3 + W.a₆ * R P ^ 4
  let U (P : G) := 1 + W.a₂ * R P + W.a₄ * R P ^ 2 + W.a₆ * R P ^ 3 -
    (W.a₁ + W.a₃ * R P) * V P
  have h0 : R (0 : G) = 0 := by change (0 : K) / 1 = 0; simp
  have hR : Tendsto R (𝓝 (0 : G)) (𝓝 0) := by
    simpa only [← h0] using (nativePointReciprocalX_continuousAt_zero W).tendsto
  have hB : Tendsto B (𝓝 (0 : G)) (𝓝 0) := by
    simpa [B] using (hR.const_mul W.a₁).add ((hR.pow 2).const_mul W.a₃)
  have hC : Tendsto C (𝓝 (0 : G)) (𝓝 0) := by
    simpa [C] using ((hR.add ((hR.pow 2).const_mul W.a₂)).add
      ((hR.pow 3).const_mul W.a₄)).add ((hR.pow 4).const_mul W.a₆)
  have he : ∀ᶠ P in 𝓝 (0 : G), V P ^ 2 + B P * V P = C P := by
    filter_upwards [nativePoint_eventually_xRep0_ne_zero W] with P hP
    cases P with
    | zero =>
      change V (0 : G) ^ 2 + B (0 : G) * V (0 : G) = C (0 : G)
      simp [V, B, C, h0]
    | some x y h =>
      change x ≠ 0 at hP
      have hcurve := ((Affine.equation_iff x y).mp h.1)
      change (y * (1 / x)^2)^2 + (W.a₁ * (1 / x) + W.a₃ * (1 / x)^2) *
          (y * (1 / x)^2) =
        1 / x + W.a₂ * (1 / x)^2 + W.a₄ * (1 / x)^3 + W.a₆ * (1 / x)^4
      field_simp [hP]
      linear_combination hcurve
  have hV : Tendsto V (𝓝 (0 : G)) (𝓝 0) := tendsto_zero_of_small_quadratic hB hC he
  have hU : Tendsto U (𝓝 (0 : G)) (𝓝 1) := by
    have ht : Tendsto (fun P ↦ W.a₁ + W.a₃ * R P) (𝓝 (0 : G)) (𝓝 W.a₁) := by
      simpa using tendsto_const_nhds.add (hR.const_mul W.a₃)
    simpa [U] using (((tendsto_const_nhds.add (hR.const_mul W.a₂)).add
      ((hR.pow 2).const_mul W.a₄)).add ((hR.pow 3).const_mul W.a₆)).sub (ht.mul hV)
  have hUn : ∀ᶠ P in 𝓝 (0 : G), U P ≠ 0 :=
    hU.eventually (isOpen_compl_singleton.mem_nhds (by simp))
  have hunorm : U =ᶠ[𝓝 (0 : G)] nativeSecantInfinityUnit W := by
    filter_upwards [nativePoint_eventually_xRep0_ne_zero W] with P hP
    cases P with
    | zero =>
      change U (0 : G) = 1
      simp [U, V, h0]
    | some x y h =>
      change x ≠ 0 at hP
      have hcurve := (Affine.equation_iff x y).mp h.1
      change 1 + W.a₂ * (1 / x) + W.a₄ * (1 / x)^2 + W.a₆ * (1 / x)^3 -
        (W.a₁ + W.a₃ * (1 / x)) * (y * (1 / x)^2) = y^2 / x^3
      field_simp [hP]
      linear_combination -hcurve
  have hT : (fun P ↦ nativeZ W P ^ 2) =ᶠ[𝓝 (0 : G)] (fun P ↦ R P / U P) := by
    filter_upwards [nativePoint_eventually_xRep0_ne_zero W, hUn, hunorm] with P hP hU' hnorm
    cases P with
    | zero =>
      change (0 : K) ^ 2 = R (0 : G) / U (0 : G)
      simp [h0]
    | some x y h =>
      change x ≠ 0 at hP
      have hUy : U (Affine.Point.some x y h) = y ^ 2 / x ^ 3 := hnorm
      have hyn : y ≠ 0 := by
        intro hy
        apply hU'
        simp [hUy, hy]
      rw [hUy]
      change (-(x / y))^2 = (1 / x) / (y ^ 2 / x ^ 3)
      field_simp [hP, hyn]
  have hTR : Tendsto (fun P ↦ R P / U P) (𝓝 (0 : G)) (𝓝 0) := by
    change Tendsto (R / U) (𝓝 (0 : G)) (𝓝 0)
    simpa using hR.div hU one_ne_zero
  exact ⟨tendsto_zero_of_tendsto_sq (hTR.congr' hT.symm), hU.congr' hunorm⟩

/-- Translation from the identity is continuous in the ordinary
compactification, without a residue chart or integral model. -/
theorem nativePointTranslate_continuousAt_zero {K : Type*}
    [NontriviallyNormedField K] [ProperSpace K] (W : WeierstrassCurve K)
    [W.IsElliptic] (P : W.toAffine.Point) :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    ContinuousAt (fun Q : W.toAffine.Point ↦ P + Q) 0 := by
  let : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
  cases P with
  | zero =>
    rw [show (fun Q : W.toAffine.Point ↦ (Affine.Point.zero : W.toAffine.Point) + Q) = id from
      funext (fun Q ↦ zero_add Q)]
    exact continuous_id.continuousAt
  | some x y h =>
    obtain ⟨hZ, hU⟩ := arch_native_infinity_limits W
    obtain ⟨hLim, hNear⟩ := nativeAffineTranslate_tendsto_of_infinity_unit W h
      (Q := id) (nativePoint_eventually_xRep0_ne_zero W) hZ hU
    exact nativePoint_tendsto_of_affineCoordinates W (by intro hzero; cases hzero) hNear hLim


private def nativeAddChartPair {K : Type*} [Field K] (W : WeierstrassCurve K)
    (P : W.toAffine.Point × W.toAffine.Point) (m : K) : K × K :=
  let A := nativeAffineCoordinates W P.1
  let B := nativeAffineCoordinates W P.2
  (W.toAffine.addX A.1 B.1 m, W.toAffine.addY A.1 B.1 A.2 m)

private def HasAffineSlope {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
    (P : W.toAffine.Point × W.toAffine.Point) (m : K) : Prop :=
  ∃ (x y z v : K) (hP : W.toAffine.Nonsingular x y) (hQ : W.toAffine.Nonsingular z v),
    P.1 = .some x y hP ∧ P.2 = .some z v hQ ∧
      W.toAffine.slope x z y v = m ∧ ¬(x = z ∧ y = W.toAffine.negY z v)

private theorem hasAffineSlope_coords {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] {P : W.toAffine.Point × W.toAffine.Point}
    {m : K} (h : HasAffineSlope W P m) :
    P.1 + P.2 ≠ 0 ∧ nativeAffineCoordinates W (P.1 + P.2) = nativeAddChartPair W P m := by
  obtain ⟨P, Q⟩ := P
  obtain ⟨x, y, z, v, hP, hQ, rfl, rfl, hm, hn⟩ := h
  change Affine.Point.some x y hP + Affine.Point.some z v hQ ≠ 0 ∧ _
  rw [Affine.Point.add_some hn]
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · cases hzero
  · simp only [nativeAffineCoordinates, nativeAddChartPair, hm]

private theorem nativePointAdd_continuousAt_of_slope {K : Type*} [NontriviallyNormedField K]
    [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point × W.toAffine.Point)
    (m : W.toAffine.Point × W.toAffine.Point → K) :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    ContinuousAt m P →
    (∀ᶠ p in 𝓝 P, HasAffineSlope W p (m p)) →
    ContinuousAt (fun p : W.toAffine.Point × W.toAffine.Point ↦ p.1 + p.2) P := by
  let : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
  intro hm hNear
  have hbase := hNear.self_of_nhds
  have hOut := hasAffineSlope_coords W hbase
  obtain ⟨x, y, z, v, hx, hz, hP₁, hP₂, _, _⟩ := hbase
  have hn₁ : P.1 ≠ 0 := by
    rw [hP₁]
    intro hzero
    cases hzero
  have hn₂ : P.2 ≠ 0 := by
    rw [hP₂]
    intro hzero
    cases hzero
  have ha : ContinuousAt (fun p : W.toAffine.Point × W.toAffine.Point ↦
      nativeAffineCoordinates W p.1) P :=
    (nativeAffineCoordinates_continuousAt W P.1 hn₁).comp continuous_fst.continuousAt
  have hb : ContinuousAt (fun p : W.toAffine.Point × W.toAffine.Point ↦
      nativeAffineCoordinates W p.2) P :=
    (nativeAffineCoordinates_continuousAt W P.2 hn₂).comp continuous_snd.continuousAt
  have hF : ContinuousAt (fun p ↦ nativeAddChartPair W p (m p)) P := by
    let F (q : (K × K) × ((K × K) × K)) : K × K :=
      (W.toAffine.addX q.1.1 q.2.1.1 q.2.2, W.toAffine.addY q.1.1 q.2.1.1 q.1.2 q.2.2)
    have hF : Continuous F := by
      unfold F Affine.addY Affine.negAddY Affine.negY Affine.addX
      fun_prop
    exact hF.continuousAt.comp (ha.prodMk (hb.prodMk hm))
  have hFin : ∀ᶠ p in 𝓝 P, p.1 + p.2 ≠ 0 :=
    hNear.mono fun _ h ↦ (hasAffineSlope_coords W h).1
  have hCoords : Tendsto (fun p : W.toAffine.Point × W.toAffine.Point ↦
      nativeAffineCoordinates W (p.1 + p.2)) (𝓝 P)
      (𝓝 (nativeAffineCoordinates W (P.1 + P.2))) := by
    rw [hOut.2]
    exact hF.tendsto.congr' (hNear.mono fun _ h ↦ (hasAffineSlope_coords W h).2.symm)
  exact nativePoint_tendsto_of_affineCoordinates W hOut.1 hFin hCoords

/-- Addition is continuous in the ordinary topology at affine pairs of
distinct abscissas. -/
theorem nativePointAdd_continuousAt_of_distinct_abscissas {K : Type*}
    [NontriviallyNormedField K] (W : WeierstrassCurve K) [W.IsElliptic]
    {x y z v : K} (hA : W.toAffine.Nonsingular x y) (hB : W.toAffine.Nonsingular z v)
    (hxz : x ≠ z) :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    ContinuousAt (fun p : W.toAffine.Point × W.toAffine.Point ↦ p.1 + p.2)
      (.some x y hA, .some z v hB) := by
  classical
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let A : G := .some x y hA
  let B : G := .some z v hB
  let c₁ (p : G × G) := nativeAffineCoordinates W p.1
  let c₂ (p : G × G) := nativeAffineCoordinates W p.2
  let m (p : G × G) := ((c₁ p).2 - (c₂ p).2) / ((c₁ p).1 - (c₂ p).1)
  have ha0 : A ≠ 0 := by
    change Affine.Point.some x y hA ≠ Affine.Point.zero
    intro h
    cases h
  have hb0 : B ≠ 0 := by
    change Affine.Point.some z v hB ≠ Affine.Point.zero
    intro h
    cases h
  have ha : ContinuousAt c₁ (A, B) := by
    change ContinuousAt (nativeAffineCoordinates W ∘ Prod.fst) (A, B)
    exact (nativeAffineCoordinates_continuousAt W A ha0).comp continuous_fst.continuousAt
  have hb : ContinuousAt c₂ (A, B) := by
    change ContinuousAt (nativeAffineCoordinates W ∘ Prod.snd) (A, B)
    exact (nativeAffineCoordinates_continuousAt W B hb0).comp continuous_snd.continuousAt
  have hD : (c₁ (A, B)).1 - (c₂ (A, B)).1 ≠ 0 := sub_ne_zero.mpr hxz
  have hm : ContinuousAt m (A, B) := (ha.snd.sub hb.snd).div (ha.fst.sub hb.fst) hD
  refine nativePointAdd_continuousAt_of_slope W (A, B) m hm ?_
  have ht₁ : Tendsto (Prod.fst : G × G → G) (𝓝 (A, B)) (𝓝 A) :=
    continuous_fst.continuousAt.tendsto
  have ht₂ : Tendsto (Prod.snd : G × G → G) (𝓝 (A, B)) (𝓝 B) :=
    continuous_snd.continuousAt.tendsto
  have h₁ : ∀ᶠ p in 𝓝 (A, B), p.1 ≠ 0 :=
    ht₁.eventually (nativePoint_eventually_ne_identity W A ha0)
  have h₂ : ∀ᶠ p in 𝓝 (A, B), p.2 ≠ 0 :=
    ht₂.eventually (nativePoint_eventually_ne_identity W B hb0)
  have hd : ∀ᶠ p in 𝓝 (A, B), (c₁ p).1 - (c₂ p).1 ≠ 0 :=
    (ha.fst.sub hb.fst).tendsto.eventually (isOpen_compl_singleton.mem_nhds hD)
  filter_upwards [h₁, h₂, hd] with p h₁ h₂ hd
  obtain ⟨P, Q⟩ := p
  cases P with
  | zero => exact (h₁ rfl).elim
  | some a b hp =>
    cases Q with
    | zero => exact (h₂ rfl).elim
    | some c d hq =>
      have hne : a ≠ c := sub_ne_zero.mp hd
      exact ⟨a, b, c, d, hp, hq, rfl, rfl, by simp [m, c₁, c₂,
        nativeAffineCoordinates, Affine.slope, hne], fun h ↦ hne h.1⟩


private theorem affineChord_identity {K : Type*} [Field K] (W : WeierstrassCurve K)
    {x y z v : K} (hA : W.toAffine.Equation x y) (hB : W.toAffine.Equation z v) :
    (v-y) * (v + y + W.a₁*z + W.a₃) =
      (z-x) * (z^2+z*x+x^2+W.a₂*(z+x)+W.a₄-W.a₁*y) := by
  have e₁ := (Affine.equation_iff x y).mp hA
  have e₂ := (Affine.equation_iff z v).mp hB
  change y^2 + W.a₁ * x * y + W.a₃ * y = x^3 + W.a₂ * x^2 + W.a₄ * x + W.a₆ at e₁
  change v^2 + W.a₁ * z * v + W.a₃ * v = z^3 + W.a₂ * z^2 + W.a₄ * z + W.a₆ at e₂
  linear_combination e₂ - e₁

private theorem affine_slope_of_nonvertical_denominator {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) {x y z v : K}
    (hA : W.toAffine.Equation x y) (hB : W.toAffine.Equation z v)
    (hd : v + y + W.a₁ * z + W.a₃ ≠ 0) :
    W.toAffine.slope x z y v =
      (z ^ 2 + z * x + x ^ 2 + W.a₂ * (z + x) + W.a₄ - W.a₁ * y) /
        (v + y + W.a₁ * z + W.a₃) ∧ ¬(x = z ∧ y = W.toAffine.negY z v) := by
  have hex := affineChord_identity W hA hB
  have hn : ¬(x = z ∧ y = W.toAffine.negY z v) := by
    rintro ⟨_, hy⟩
    apply hd
    rw [hy]
    change v + (-v - W.a₁ * z - W.a₃) + W.a₁ * z + W.a₃ = 0
    ring
  refine ⟨?_, hn⟩
  by_cases hz : x = z
  · subst z
    rw [sub_self, zero_mul] at hex
    have hv : v = y := sub_eq_zero.mp ((mul_eq_zero.mp hex).resolve_right hd)
    subst v
    rw [Affine.slope_of_Y_ne rfl (fun h ↦ hn ⟨rfl, h⟩)]
    unfold Affine.negY
    congr 1 <;> ring
  · rw [Affine.slope_of_X_ne hz]
    rw [show (y-v)/(x-z) = (v-y)/(z-x) by
      rw [show y-v = -(v-y) by abel, show x-z = -(z-x) by abel, neg_div_neg_eq]]
    exact (div_eq_div_iff (sub_ne_zero.mpr (Ne.symm hz)) hd).2 (by simpa [mul_comm] using hex)

/-- The extended chord slope is continuous at every affine pair with
nonzero complementary denominator, including each regular tangent. -/
theorem nativePointAdd_continuousAt_of_nonvertical_denominator {K : Type*}
    [NontriviallyNormedField K] (W : WeierstrassCurve K) [W.IsElliptic]
    {x y z v : K} (hA : W.toAffine.Nonsingular x y) (hB : W.toAffine.Nonsingular z v)
    (hd : v + y + W.a₁ * z + W.a₃ ≠ 0) :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    ContinuousAt (fun p : W.toAffine.Point × W.toAffine.Point ↦ p.1 + p.2)
      (.some x y hA, .some z v hB) := by
  classical
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let A : G := .some x y hA
  let B : G := .some z v hB
  let c₁ (p : G × G) := nativeAffineCoordinates W p.1
  let c₂ (p : G × G) := nativeAffineCoordinates W p.2
  let D (p : G × G) := (c₂ p).2 + (c₁ p).2 + W.a₁ * (c₂ p).1 + W.a₃
  let N (p : G × G) := (c₂ p).1 ^ 2 + (c₂ p).1 * (c₁ p).1 + (c₁ p).1 ^ 2 +
    W.a₂ * ((c₂ p).1 + (c₁ p).1) + W.a₄ - W.a₁ * (c₁ p).2
  let m (p : G × G) := N p / D p
  have ha0 : A ≠ 0 := by
    change Affine.Point.some x y hA ≠ Affine.Point.zero
    intro h
    cases h
  have hb0 : B ≠ 0 := by
    change Affine.Point.some z v hB ≠ Affine.Point.zero
    intro h
    cases h
  have ha : ContinuousAt c₁ (A, B) := by
    change ContinuousAt (nativeAffineCoordinates W ∘ Prod.fst) (A, B)
    exact (nativeAffineCoordinates_continuousAt W A ha0).comp continuous_fst.continuousAt
  have hb : ContinuousAt c₂ (A, B) := by
    change ContinuousAt (nativeAffineCoordinates W ∘ Prod.snd) (A, B)
    exact (nativeAffineCoordinates_continuousAt W B hb0).comp continuous_snd.continuousAt
  have hD : D (A, B) ≠ 0 := hd
  have hDc : ContinuousAt D (A, B) := by
    unfold D
    fun_prop
  have hNc : ContinuousAt N (A, B) := by
    unfold N
    fun_prop
  refine nativePointAdd_continuousAt_of_slope W (A, B) m (hNc.div hDc hD) ?_
  have ht₁ : Tendsto (Prod.fst : G × G → G) (𝓝 (A, B)) (𝓝 A) :=
    continuous_fst.continuousAt.tendsto
  have ht₂ : Tendsto (Prod.snd : G × G → G) (𝓝 (A, B)) (𝓝 B) :=
    continuous_snd.continuousAt.tendsto
  have h₁ : ∀ᶠ p in 𝓝 (A, B), p.1 ≠ 0 :=
    ht₁.eventually (nativePoint_eventually_ne_identity W A ha0)
  have h₂ : ∀ᶠ p in 𝓝 (A, B), p.2 ≠ 0 :=
    ht₂.eventually (nativePoint_eventually_ne_identity W B hb0)
  have hdn : ∀ᶠ p in 𝓝 (A, B), D p ≠ 0 :=
    hDc.tendsto.eventually (isOpen_compl_singleton.mem_nhds hD)
  filter_upwards [h₁, h₂, hdn] with p h₁ h₂ hdn
  obtain ⟨P, Q⟩ := p
  cases P with
  | zero => exact (h₁ rfl).elim
  | some a b hp =>
    cases Q with
    | zero => exact (h₂ rfl).elim
    | some c d hq =>
      obtain ⟨hm, hn⟩ := affine_slope_of_nonvertical_denominator W hp.1 hq.1 hdn
      exact ⟨a, b, c, d, hp, hq, rfl, rfl, hm, hn⟩


/-- A vanishing reciprocal secant slope proves convergence to the identity,
including the vertical points where the sum is exactly the identity. -/
private theorem nativePoint_tendsto_of_opposite_scale {K α : Type*}
    [NontriviallyNormedField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    {x y : K} (hP : W.toAffine.Nonsingular x y) {l : Filter α}
    {Q : α → W.toAffine.Point} {r : α → K}
    (hr : Tendsto r l (𝓝 0))
    (hx : Tendsto (fun a ↦ (nativeAffineCoordinates W (Q a)).1) l (𝓝 x))
    (hNear : ∀ᶠ a in l, ∃ (z v : K) (hV : W.toAffine.Nonsingular z v),
      Q a = .some z v hV ∧
        ((z = x ∧ v = W.toAffine.negY x y ∧ r a = 0) ∨
        (z ≠ x ∧ r a ≠ 0 ∧ (v-y) * r a = z-x))) :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    Tendsto (fun a ↦ Affine.Point.some x y hP + Q a) l (𝓝 0) := by
  let : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
  let P : W.toAffine.Point := .some x y hP
  let H (a : α) := 1 + W.a₁ * r a -
    (W.a₂ + x + (nativeAffineCoordinates W (Q a)).1) * (r a)^2
  have hH : Tendsto H l (𝓝 1) := by
    simpa [H] using (tendsto_const_nhds.add (hr.const_mul W.a₁)).sub
      ((tendsto_const_nhds.add hx).mul (hr.pow 2))
  have hN : ∀ᶠ a in l, H a ≠ 0 :=
    hH.eventually (isOpen_compl_singleton.mem_nhds (by simp))
  have hOut : ∀ᶠ a in l, (P + Q a).xRep 0 ≠ 0 ∧
      nativePointReciprocalX W (P + Q a) = (r a)^2 / H a := by
    filter_upwards [hNear, hN] with a ⟨z, v, hV, he, hh⟩ ha
    rcases hh with ⟨hz, hv, hr0⟩ | ⟨hz, hrN, hmul⟩
    · have hy : y = W.toAffine.negY z v := by
        rw [hz, hv, Affine.negY_negY]
      rw [he, show P = Affine.Point.some x y hP from rfl, Affine.Point.add_of_Y_eq hz.symm hy]
      change (1 : K) ≠ 0 ∧ (0 : K) / 1 = (r a)^2 / H a
      simp [hr0]
    · have hm : W.toAffine.slope x z y v = (r a)⁻¹ := by
        rw [Affine.slope_of_X_ne (Ne.symm hz)]
        have hz' : z - x ≠ 0 := sub_ne_zero.mpr hz
        rw [show y-v = -(v-y) by abel, show x-z = -(z-x) by abel, neg_div_neg_eq]
        field_simp [hz', hrN]
        simpa [mul_comm] using hmul
      have hX : W.toAffine.addX x z (W.toAffine.slope x z y v) = H a / (r a)^2 := by
        rw [hm]
        unfold H
        rw [he]
        change W.toAffine.addX x z (r a)⁻¹ =
          (1 + W.a₁ * r a - (W.a₂ + x + z) * (r a)^2) / (r a)^2
        unfold Affine.addX
        field_simp [hrN]
        ring
      have hn : ¬(x=z ∧ y=W.toAffine.negY z v) := fun heq ↦ hz heq.1.symm
      rw [he, show P = Affine.Point.some x y hP from rfl, Affine.Point.add_some hn]
      change W.toAffine.addX x z (W.toAffine.slope x z y v) ≠ 0 ∧
        1 / W.toAffine.addX x z (W.toAffine.slope x z y v) = (r a)^2 / H a
      rw [hX]
      exact ⟨div_ne_zero ha (pow_ne_zero 2 hrN), by rw [one_div_div]⟩
  have hRec : Tendsto (fun a ↦ (r a)^2 / H a) l (𝓝 0) := by
    change Tendsto ((fun a : α ↦ (r a)^2) / H) l (𝓝 0)
    simpa using (hr.pow 2).div hH one_ne_zero
  exact nativePoint_tendsto_zero_of_reciprocalX W
    (hOut.mono (fun _ h ↦ h.1))
    (hRec.congr' (hOut.mono (fun _ h ↦ h.2.symm)))

/-- Translating by an affine point extends continuously across its inverse.
This includes the vertical tangent at every two-torsion point. -/
theorem nativePointTranslate_continuousAt_opposite {K : Type*}
    [NontriviallyNormedField K] (W : WeierstrassCurve K) [W.IsElliptic]
    {x y : K} (hP : W.toAffine.Nonsingular x y) :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    ContinuousAt (fun Q : W.toAffine.Point ↦ Affine.Point.some x y hP + Q)
      (-(Affine.Point.some x y hP : W.toAffine.Point)) := by
  classical
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let P : G := .some x y hP
  let L := -P
  let X (Q : G) := (nativeAffineCoordinates W Q).1
  let Y (Q : G) := (nativeAffineCoordinates W Q).2
  have hP0 : P ≠ 0 := by
    change Affine.Point.some x y hP ≠ Affine.Point.zero
    intro h
    cases h
  have hL0 : L ≠ 0 := neg_ne_zero.mpr hP0
  have hXL : X L = x := rfl
  have hYL : Y L = W.toAffine.negY x y := rfl
  have hX : ContinuousAt X L := (nativeAffineCoordinates_continuousAt W L hL0).fst
  have hY : ContinuousAt Y L := (nativeAffineCoordinates_continuousAt W L hL0).snd
  have hlimX : Tendsto X (𝓝 L) (𝓝 x) := by rw [← hXL]; exact hX.tendsto
  have hNear := nativePoint_eventually_ne_identity W L hL0
  change Tendsto (fun Q : G ↦ P + Q) (𝓝 L) (𝓝 (P + L))
  rw [show P + L = 0 from add_neg_cancel P]
  by_cases h2 : y = W.toAffine.negY x y
  · have hD0 : affineGradientY W x y = 0 := by
      change y = -y - W.a₁*x - W.a₃ at h2
      unfold affineGradientY
      linear_combination h2
    have hnX : affineGradientX W x y ≠ 0 :=
      ((Affine.nonsingular_iff' x y).mp hP).2.resolve_right (fun h ↦ h hD0)
    let D (Q : G) := affineGradientX W x y + W.a₁ * (Y Q - y) -
      (3*x + W.a₂) * (X Q - x) - (X Q - x)^2
    let r (Q : G) := -(Y Q - y) / D Q
    have hYL0 : Y L = y := hYL.trans h2.symm
    have hDL : D L = affineGradientX W x y := by simp [D, hXL, hYL0]
    have hDLn : D L ≠ 0 := by rwa [hDL]
    have hDc : ContinuousAt D L := by unfold D; fun_prop
    have hrc : ContinuousAt r L := ((hY.sub continuous_const.continuousAt).neg).div hDc hDLn
    have hrl : Tendsto r (𝓝 L) (𝓝 0) := by
      have hr0 : r L = 0 := by simp [r, hYL0]
      simpa only [hr0] using hrc.tendsto
    refine nativePoint_tendsto_of_opposite_scale W hP hrl hlimX ?_
    have hd : ∀ᶠ Q in 𝓝 L, D Q ≠ 0 :=
      hDc.tendsto.eventually (isOpen_compl_singleton.mem_nhds hDLn)
    filter_upwards [hNear, hd] with Q hQ hqD
    cases Q with
    | zero => exact (hQ rfl).elim
    | some z v hV =>
      have ep := (Affine.equation_iff x y).mp hP.1
      have eq := (Affine.equation_iff z v).mp hV.1
      change y^2 + W.a₁*x*y + W.a₃*y = x^3+W.a₂*x^2+W.a₄*x+W.a₆ at ep
      change v^2 + W.a₁*z*v + W.a₃*v = z^3+W.a₂*z^2+W.a₄*z+W.a₆ at eq
      have hrel : (v-y)^2 + (z-x) * D (.some z v hV) = 0 := by
        unfold D X Y nativeAffineCoordinates affineGradientX
        unfold affineGradientY at hD0
        linear_combination eq - ep - (v-y)*hD0
      refine ⟨z, v, hV, rfl, ?_⟩
      by_cases hz : z=x
      · have hsq : (v-y)^2 = 0 := by simpa [hz] using hrel
        have hv : v-y = 0 := by
          by_contra hh
          exact (pow_ne_zero _ hh) hsq
        have hv' : v=y := sub_eq_zero.mp hv
        exact Or.inl ⟨hz, hv'.trans h2, by simp [r, Y, nativeAffineCoordinates, hv']⟩
      · have hv : v-y ≠ 0 := by
          intro hh
          have hp : (z-x) * D (.some z v hV) = 0 := by simpa [hh] using hrel
          exact (mul_ne_zero (sub_ne_zero.mpr hz) hqD) hp
        have hrn : r (.some z v hV) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hv) hqD
        refine Or.inr ⟨hz, hrn, ?_⟩
        change (v-y) * (-(v-y) / D (.some z v hV)) = z-x
        field_simp [hqD]
        linear_combination -hrel
  · let r (Q : G) := (X Q - x) / (Y Q - y)
    have hYL' : Y L - y ≠ 0 := by rw [hYL]; exact sub_ne_zero.mpr (Ne.symm h2)
    have hrc : ContinuousAt r L :=
      (hX.sub continuous_const.continuousAt).div (hY.sub continuous_const.continuousAt) hYL'
    have hrl : Tendsto r (𝓝 L) (𝓝 0) := by
      have hr0 : r L = 0 := by simp [r, hXL]
      simpa only [hr0] using hrc.tendsto
    refine nativePoint_tendsto_of_opposite_scale W hP hrl hlimX ?_
    have hd : ∀ᶠ Q in 𝓝 L, Y Q - y ≠ 0 :=
      (hY.sub continuous_const.continuousAt).tendsto.eventually
        (isOpen_compl_singleton.mem_nhds hYL')
    filter_upwards [hNear, hd] with Q hQ hq
    cases Q with
    | zero => exact (hQ rfl).elim
    | some z v hV =>
      have hN : v-y ≠ 0 := hq
      refine ⟨z, v, hV, rfl, ?_⟩
      by_cases hz : z=x
      · have he := affineChord_identity W hP.1 hV.1
        rw [hz, sub_self, zero_mul] at he
        have hd : v + y + W.a₁*x + W.a₃ = 0 := (mul_eq_zero.mp he).resolve_left hN
        have hv : v = W.toAffine.negY x y := by
          change v = -y - W.a₁*x - W.a₃
          linear_combination hd
        exact Or.inl ⟨hz, hv, by simp [r, X, nativeAffineCoordinates, hz]⟩
      · have hzN : z-x ≠ 0 := sub_ne_zero.mpr hz
        refine Or.inr ⟨hz, div_ne_zero hzN hN, ?_⟩
        change (v-y) * ((z-x)/(v-y)) = z-x
        field_simp [hN]

/-- Every translation of the genuine point group is continuous in the
ordinary affine one-point compactification. -/
theorem nativePointTranslate_continuous {K : Type*}
    [NontriviallyNormedField K] [ProperSpace K] (W : WeierstrassCurve K)
    [W.IsElliptic] (P : W.toAffine.Point) :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    Continuous (fun Q : W.toAffine.Point ↦ P + Q) := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  rw [continuous_iff_continuousAt]
  intro Q
  cases Q with
  | zero => exact nativePointTranslate_continuousAt_zero W P
  | some z v hQ =>
    cases P with
    | zero =>
      rw [show (fun Q : G ↦ (Affine.Point.zero : G) + Q) = id from
        funext (fun Q ↦ zero_add Q)]
      exact continuous_id.continuousAt
    | some x y hP =>
      have hf : ContinuousAt (fun R : G ↦ (Affine.Point.some x y hP, R))
          (Affine.Point.some z v hQ) :=
        (continuous_const.prodMk continuous_id).continuousAt
      by_cases hx : x = z
      · by_cases hy : y = W.toAffine.negY z v
        · subst z
          have he : (Affine.Point.some x v hQ : G) = -Affine.Point.some x y hP := by
            rw [Affine.Point.neg_some]
            have hv : v = W.toAffine.negY x y := by rw [hy, Affine.negY_negY]
            cases hv
            rfl
          rw [he]
          exact nativePointTranslate_continuousAt_opposite W hP
        · have hd : v + y + W.a₁ * z + W.a₃ ≠ 0 := by
            intro he
            apply hy
            change y = -v - W.a₁ * z - W.a₃
            linear_combination he
          exact (nativePointAdd_continuousAt_of_nonvertical_denominator W hP hQ hd).comp hf
      · exact (nativePointAdd_continuousAt_of_distinct_abscissas W hP hQ hx).comp hf

/-- Inversion is continuous for the same native point topology. -/
theorem nativePointNeg_continuous {K : Type*} [NontriviallyNormedField K]
    [ProperSpace K] (W : WeierstrassCurve K) [W.IsElliptic] :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    Continuous (fun Q : W.toAffine.Point ↦ -Q) := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  rw [continuous_iff_continuousAt]
  intro Q
  cases Q with
  | zero =>
    have hx (R : G) : (-R).xRep 0 = R.xRep 0 := by cases R <;> rfl
    have hr (R : G) : nativePointReciprocalX W (-R) = nativePointReciprocalX W R := by
      cases R <;> rfl
    change Tendsto (fun R : G ↦ -R) (𝓝 0) (𝓝 (-(0 : G)))
    rw [neg_zero]
    apply nativePoint_tendsto_zero_of_reciprocalX W
    · simpa only [hx] using nativePoint_eventually_xRep0_ne_zero W
    · have h := (nativePointReciprocalX_continuousAt_zero W).tendsto
      have hz : nativePointReciprocalX W (0 : G) = 0 := by
        show (0 : K) / 1 = 0
        exact zero_div 1
      simpa only [hr, hz] using h
  | some x y h =>
    let P : G := .some x y h
    have hp : P ≠ 0 := by
      change (Affine.Point.some x y h : G) ≠ Affine.Point.zero
      intro he
      cases he
    have hc := nativeAffineCoordinates_continuousAt W P hp
    have hnear := nativePoint_eventually_ne_identity W P hp
    let F (z : K × K) := (z.1, W.toAffine.negY z.1 z.2)
    have hF : Continuous F := by
      unfold F Affine.negY
      fun_prop
    have hcp := (hF.continuousAt.comp hc).tendsto
    change Tendsto (fun R : G ↦ -R) (𝓝 P) (𝓝 (-P))
    apply nativePoint_tendsto_of_affineCoordinates W (neg_ne_zero.mpr hp)
    · exact hnear.mono fun _ hn ↦ neg_ne_zero.mpr hn
    · have he : ∀ᶠ R in 𝓝 P, F (nativeAffineCoordinates W R) =
          nativeAffineCoordinates W (-R) := hnear.mono fun R hn ↦ by
        cases R with
        | zero => exact (hn rfl).elim
        | some z v hV => rfl
      exact hcp.congr' he

/-- Joint continuity follows by moving any pair, by two fixed translations,
to a single pair of affine points with distinct abscissas. -/
theorem nativePointAdd_continuous_of_distinct_abscissas {K : Type*}
    [NontriviallyNormedField K] [ProperSpace K] (W : WeierstrassCurve K)
    [W.IsElliptic] {x y z v : K} (hA : W.toAffine.Nonsingular x y)
    (hB : W.toAffine.Nonsingular z v) (hx : x ≠ z) :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    Continuous (fun p : W.toAffine.Point × W.toAffine.Point ↦ p.1 + p.2) := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let A : G := .some x y hA
  let B : G := .some z v hB
  rw [continuous_iff_continuousAt]
  intro p
  let r := A - p.1
  let s := B - p.2
  let F (q : G × G) : G × G := (r + q.1, s + q.2)
  let T (Q : G) := -(r+s) + Q
  have hF₁ : Continuous (fun q : G × G ↦ r + q.1) :=
    (nativePointTranslate_continuous W r).comp continuous_fst
  have hF₂ : Continuous (fun q : G × G ↦ s + q.2) :=
    (nativePointTranslate_continuous W s).comp continuous_snd
  have hF : Continuous F := hF₁.prodMk hF₂
  have hFp : F p = (A, B) := by
    dsimp [F, r, s]
    simp
  let plus (q : G × G) := q.1 + q.2
  have hAdd : ContinuousAt plus (F p) := by
    rw [hFp]
    exact nativePointAdd_continuousAt_of_distinct_abscissas W hA hB hx
  have hT : Continuous T := nativePointTranslate_continuous W (-(r + s))
  have hComp : ContinuousAt (T ∘ (plus ∘ F)) p :=
    hT.continuousAt.comp (hAdd.comp hF.continuousAt)
  have he : (T ∘ (plus ∘ F)) = plus := by
    funext q
    simp only [Function.comp_apply, T, F, plus]
    abel
  rw [he] at hComp
  exact hComp

/-- Over a proper normed field the compactified affine point topology is Hausdorff. -/
theorem nativePointAffineCompactification_t2Space {K : Type*}
    [NontriviallyNormedField K] [ProperSpace K] (W : WeierstrassCurve K) [W.IsElliptic] :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    T2Space W.toAffine.Point := by
  let : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
  let : LocallyCompactSpace (NativeAffineLocus W) := (nativeAffineLocus_isClosed W).locallyCompactSpace
  exact (nativePointAffineCompactificationHomeomorph W).symm.t2Space

/-- Two distinct abscissas give the topological additive-group structure for the
native compactification. The field-specific use only has to supply the two points. -/
theorem nativePointTopologicalAddGroup_of_distinct_abscissas {K : Type*}
    [NontriviallyNormedField K] [ProperSpace K] (W : WeierstrassCurve K)
    [W.IsElliptic] {x y z v : K} (hA : W.toAffine.Nonsingular x y)
    (hB : W.toAffine.Nonsingular z v) (hx : x ≠ z) :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    IsTopologicalAddGroup W.toAffine.Point := by
  let : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
  exact
    { continuous_add := nativePointAdd_continuous_of_distinct_abscissas W hA hB hx
      continuous_neg := nativePointNeg_continuous W }

end TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
