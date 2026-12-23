module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeight
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local height in a centered multiplicative Weierstrass model

The homogeneous quartic Kummer lift of a model with vanishing linear
terms gives an exact tent map on the depth above the node. Its bounded
quadratic potential telescopes to the existing normalized local height.
-/

@[expose] public section

set_option autoImplicit false

open Filter WeierstrassCurve IsUltrametricDist
open scoped Classical Matrix Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open TateKummer

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

private def nodalNumer (b d x : K) : K := x ^ 4 - 8 * d * x - b * d
private def nodalDenom (b d x : K) : K := 4 * x ^ 3 + b * x ^ 2 + 4 * d

private theorem nodal_norms_small (b d x : K)
    (hb : ‖b‖ = 1) (hd : 0 < ‖d‖) (hx : ‖x‖ < 1) :
    (‖x‖ ^ 4 < ‖d‖ → ‖nodalNumer b d x‖ = ‖d‖) ∧
    (‖x‖ ^ 4 = ‖d‖ → ‖nodalNumer b d x‖ ≤ ‖d‖) ∧
    (‖d‖ < ‖x‖ ^ 4 → ‖nodalNumer b d x‖ = ‖x‖ ^ 4) ∧
    ‖nodalDenom b d x‖ ≤ max (‖x‖ ^ 2) ‖d‖ ∧
    (‖d‖ < ‖x‖ ^ 2 → ‖nodalDenom b d x‖ = ‖x‖ ^ 2) := by
  let E : K := -(8 * d * x) - b * d
  let F : K := 4 * x ^ 3 + 4 * d
  have h₈ : ‖(8 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 8
  have h₄ : ‖(4 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 4
  have hbd : ‖b * d‖ = ‖d‖ := by rw [norm_mul, hb, one_mul]
  have hbx : ‖b * x ^ 2‖ = ‖x‖ ^ 2 := by rw [norm_mul, hb, one_mul, norm_pow]
  have hdx : ‖8 * d * x‖ < ‖d‖ := by
    rw [norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hd.le h₈) (norm_nonneg x)).trans_lt
      (mul_lt_of_lt_one_right hd hx)
  have hE : ‖E‖ = ‖d‖ := by
    have h : ‖-(8 * d * x)‖ < ‖-(b * d)‖ := by simpa only [norm_neg, hbd] using hdx
    unfold E
    rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le, norm_neg, hbd]
  have hU : nodalNumer b d x = x ^ 4 + E := by unfold nodalNumer E; ring
  have hV : nodalDenom b d x = b * x ^ 2 + F := by unfold nodalDenom F; ring
  have hFX : ‖4 * x ^ 3‖ ≤ ‖x‖ ^ 3 := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) _) h₄
  have hFD : ‖4 * d‖ ≤ ‖d‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg d) h₄
  have hF : ‖F‖ ≤ max (‖x‖ ^ 3) ‖d‖ := (norm_add_le_max _ _).trans (max_le_max hFX hFD)
  have hpow : ‖x‖ ^ 3 ≤ ‖x‖ ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hx.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hh : ‖x ^ 4‖ < ‖E‖ := by rwa [norm_pow, hE]
    rw [hU, norm_add_eq_max_of_norm_ne_norm hh.ne, max_eq_right hh.le, hE]
  · intro h
    rw [hU]
    exact (norm_add_le_max _ _).trans (by rw [norm_pow, hE, h, max_self])
  · intro h
    have hh : ‖E‖ < ‖x ^ 4‖ := by rwa [norm_pow, hE]
    rw [hU, norm_add_eq_max_of_norm_ne_norm hh.ne.symm, max_eq_left hh.le, norm_pow]
  · rw [hV]
    exact (norm_add_le_max _ _).trans (by
      rw [hbx]
      exact max_le (le_max_left _ _) (hF.trans (max_le_max hpow le_rfl)))
  · intro h
    have hp : ‖x‖ ^ 3 < ‖x‖ ^ 2 := by
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (hd.trans h) hx
    have hh : ‖F‖ < ‖b*x^2‖ := by
      rw [hbx]
      exact hF.trans_lt (max_lt hp h)
    rw [hV, norm_add_eq_max_of_norm_ne_norm hh.ne.symm, max_eq_left hh.le, hbx]

private theorem nodal_norms_large (b d x : K)
    (hb : ‖b‖ = 1) (hd : ‖d‖ < 1) (hx : 1 ≤ ‖x‖) :
    ‖nodalNumer b d x‖ = ‖x‖ ^ 4 ∧ ‖nodalDenom b d x‖ ≤ ‖x‖ ^ 4 := by
  let r := ‖x‖
  have hr0 : 0 < r := zero_lt_one.trans_le hx
  have h₈ : ‖(8 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 8
  have h₄ : ‖(4 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 4
  have hbd : ‖b * d‖ = ‖d‖ := by rw [norm_mul, hb, one_mul]
  have hbx : ‖b * x ^ 2‖ = r ^ 2 := by rw [norm_mul, hb, one_mul, norm_pow]
  have hrpow (n : ℕ) (hn : n ≤ 4) : r ^ n ≤ r ^ 4 := pow_le_pow_right₀ hx hn
  have h1 : 1 ≤ r ^ 4 := by simpa using hrpow 0 (by decide : 0 ≤ 4)
  have hdx : ‖8*d*x‖ < r ^ 4 := by
    rw [norm_mul, norm_mul]
    have h8d : ‖(8:K)‖ * ‖d‖ < 1 := (mul_le_of_le_one_left (norm_nonneg d) h₈).trans_lt hd
    exact ((mul_lt_mul_of_pos_right h8d hr0).trans_le (by simpa using hrpow 1 (by decide : 1 ≤ 4)))
  have hU : nodalNumer b d x = x ^ 4 + (-(8*d*x) + -(b*d)) := by unfold nodalNumer; ring
  have hE : ‖-(8*d*x) + -(b*d)‖ < ‖x ^ 4‖ := by
    rw [norm_pow]
    exact (norm_add_le_max _ _).trans_lt (by
      rw [norm_neg, norm_neg, hbd]
      exact max_lt hdx (hd.trans_le h1))
  refine ⟨by rw [hU, norm_add_eq_max_of_norm_ne_norm hE.ne.symm, max_eq_left hE.le, norm_pow], ?_⟩
  unfold nodalDenom
  have hFX : ‖4 * x ^ 3‖ ≤ r ^ 4 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) _) h₄).trans (hrpow 3 (by decide))
  have hFD : ‖4*d‖ ≤ r ^ 4 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg d) h₄).trans (hd.le.trans h1)
  exact (norm_add_le_max _ _).trans (max_le
    ((norm_add_le_max _ _).trans (max_le hFX (hbx.trans_le (hrpow 2 (by decide))))) hFD)

private def clipRadius (q r : ℝ) : ℝ := min 1 (max r (Real.sqrt q))

private theorem clipRadius_bounds {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (r : ℝ) :
    0 < clipRadius q r ∧ clipRadius q r ≤ 1 ∧ Real.sqrt q ≤ clipRadius q r := by
  have hs := Real.sqrt_pos.2 hq
  have hs₁ : Real.sqrt q ≤ 1 := (sq_le_sq₀ hs.le zero_le_one).mp (by
    simpa only [Real.sq_sqrt hq.le, one_pow] using hq₁.le)
  exact ⟨lt_min zero_lt_one (hs.trans_le (le_max_right _ _)), min_le_left _ _,
    le_min hs₁ (le_max_right _ _)⟩

private theorem clipRadius_of_one_le {q r : ℝ} (hr : 1 ≤ r) : clipRadius q r = 1 :=
  min_eq_left (hr.trans (le_max_left _ _))

private theorem real_nodal_orbit_small {q r u v : ℝ}
    (hq : 0 < q) (hq₁ : q < 1) (hr : 0 ≤ r) (hr₁ : r < 1) (hv : 0 ≤ v)
    (hU₀ : r ^ 4 < q → u = q) (hU₁ : r ^ 4 = q → u ≤ q)
    (hU₂ : q < r ^ 4 → u = r ^ 4) (hV₀ : v ≤ max (r ^ 2) q) (hV₂ : q < r ^ 2 → v = r ^ 2) :
    max u v = (clipRadius q r) ^ 2 ∧
      (if v = 0 then 1 else clipRadius q (u / v)) =
        max ((clipRadius q r) ^ 2) (q / (clipRadius q r) ^ 2) := by
  let s := Real.sqrt q
  have hs : 0 < s := Real.sqrt_pos.2 hq
  have hs₂ : s ^ 2 = q := Real.sq_sqrt hq.le
  have hs₁ : s ≤ 1 := (sq_le_sq₀ hs.le zero_le_one).mp (by simpa [hs₂] using hq₁.le)
  have hr₂ : r ^ 2 ≤ 1 := by simpa using (sq_le_sq₀ hr zero_le_one).2 hr₁.le
  have h4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
  change max u v = (min 1 (max r s)) ^ 2 ∧
    (if v = 0 then 1 else clipRadius q (u/v)) =
      max ((min 1 (max r s)) ^ 2) (q / (min 1 (max r s)) ^ 2)
  rw [min_eq_right (max_le hr₁.le hs₁)]
  by_cases h : r ^ 2 ≤ q
  · have hrs : r ≤ s := (sq_le_sq₀ hr hs.le).1 (by rwa [hs₂])
    rw [max_eq_right hrs, hs₂]
    have h4q : r ^ 4 < q := by
      rw [h4]
      exact ((sq_le_sq₀ (sq_nonneg r) hq.le).2 h).trans_lt
        (by simpa only [pow_two] using mul_lt_of_lt_one_right hq hq₁)
    have hu := hU₀ h4q
    have hvq := hV₀.trans_eq (max_eq_right h)
    refine ⟨by rw [hu, max_eq_left hvq], ?_⟩
    rw [div_self hq.ne', max_eq_right hq₁.le]
    by_cases hv₀ : v = 0
    · simp [hv₀]
    · rw [ite_eq_right hv₀, hu, clipRadius_of_one_le ((one_le_div₀ (lt_of_le_of_ne hv (Ne.symm hv₀))).2 hvq)]
  · have hq₂ := lt_of_not_ge h
    have hsr : s ≤ r := (sq_le_sq₀ hs.le hr).1 (by rw [hs₂]; exact hq₂.le)
    have hv₂ := hV₂ hq₂
    have hp : 0 < r ^ 2 := hq.trans hq₂
    rw [max_eq_left hsr, hv₂, ite_eq_right hp.ne']
    rcases lt_trichotomy (r ^ 4) q with h4q | h4q | h4q
    · have hu := hU₀ h4q
      rw [hu, max_eq_right hq₂.le]
      have hqdiv : r^2 ≤ q / r^2 := (le_div_iff₀ hp).2 (by nlinarith [h4q, h4])
      rw [max_eq_right hqdiv]
      have hsr₂ : r^2 ≤ s := (sq_le_sq₀ hp.le hs.le).1 (by rw [hs₂, ← h4]; exact h4q.le)
      have hsqdiv : s ≤ q / r^2 := (le_div_iff₀ hp).2 (by
        calc
          s * r ^ 2 ≤ s * s := mul_le_mul_of_nonneg_left hsr₂ hs.le
          _ = q := by rw [← hs₂, pow_two])
      have hbound : q / r^2 ≤ 1 := (div_le_one₀ hp).2 hq₂.le
      exact ⟨rfl, by rw [clipRadius, max_eq_left hsqdiv, min_eq_right hbound]⟩
    · have hh : r ^ 2 = s := le_antisymm
          ((sq_le_sq₀ hp.le hs.le).1 (by rw [hs₂, ← h4, h4q]))
          ((sq_le_sq₀ hs.le hp.le).1 (by rw [hs₂, ← h4, h4q]))
      have hqdiv : q / r ^ 2 = r ^ 2 := (div_eq_iff hp.ne').2 (by nlinarith [h4q, h4])
      have hu := (hU₁ h4q).trans hq₂.le
      have hsu : u / r ^ 2 ≤ s := by
        rw [← hh]
        exact (div_le_iff₀ hp).2 (by nlinarith [hU₁ h4q, h4q, h4])
      exact ⟨max_eq_right hu, by rw [clipRadius, max_eq_right hsu, min_eq_right hs₁,
        hqdiv, max_self, hh]⟩
    · have hu := hU₂ h4q
      rw [hu, max_eq_right (by rw [h4, pow_two]; exact mul_le_of_le_one_right hp.le hr₂)]
      have hqdiv : q / r ^ 2 ≤ r ^ 2 := (div_le_iff₀ hp).2 (by nlinarith [h4q, h4])
      have hsq : s ≤ r ^ 2 := (sq_le_sq₀ hs.le hp.le).1 (by rw [hs₂, ← h4]; exact h4q.le)
      have hratio : r ^ 4 / r ^ 2 = r ^ 2 := (div_eq_iff hp.ne').2 (by rw [h4, pow_two])
      exact ⟨rfl, by rw [clipRadius, hratio, max_eq_left hsq, min_eq_right hr₂, max_eq_left hqdiv]⟩

omit [IsUltrametricDist K] in
private theorem nodalCoefficients (W : WeierstrassCurve K) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) :
    W.b₄ = 0 ∧ W.b₆ = 4 * W.a₆ ∧ W.b₈ = W.b₂ * W.a₆ := by
  simp [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.b₂, h₃, h₄]
  ring

omit [IsUltrametricDist K] in
private theorem nodalDupl (W : WeierstrassCurve K) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (x : K) :
    duplicationLift W ![x, 1] =
      ![nodalNumer W.b₂ W.a₆ x, nodalDenom W.b₂ W.a₆ x] := by
  obtain ⟨hb₄, hb₆, hb₈⟩ := nodalCoefficients W h₃ h₄
  rw [duplicationLift_eq, hb₄, hb₆, hb₈]
  ext i : 1
  fin_cases i
  · change x^4 - 0*x^2*1^2 - 2*(4*W.a₆)*x*1^3 - W.b₂*W.a₆*1^4 = nodalNumer W.b₂ W.a₆ x
    unfold nodalNumer
    ring
  · change 4*x^3*1 + W.b₂*x^2*1^2 + 2*0*x*1^3 + 4*W.a₆*1^4 = nodalDenom W.b₂ W.a₆ x
    unfold nodalDenom
    ring

private def centeredRadius (W : WeierstrassCurve K) (P : W.toAffine.Point) : ℝ :=
  clipRadius ‖W.a₆‖ ‖P.xRep 0‖

omit [IsUltrametricDist K] in
private theorem centeredRadius_zero (W : WeierstrassCurve K) :
    centeredRadius W 0 = 1 := by
  apply clipRadius_of_one_le
  simp

private theorem centeredOrbit (W : WeierstrassCurve K)
    (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (hb : ‖W.b₂‖ = 1)
    (hq : 0 < ‖W.a₆‖) (hq₁ : ‖W.a₆‖ < 1) (P : W.toAffine.Point) :
    let R := centeredRadius W P
    logDuplicationRatio (NormedField.toAbsoluteValue K) W P = 2 * Real.log R ∧
      centeredRadius W ((2 : ℕ) • P) = max (R ^ 2) (‖W.a₆‖ / R ^ 2) := by
  cases P with
  | zero =>
    change logDuplicationRatio (NormedField.toAbsoluteValue K) W 0 =
      2 * Real.log (centeredRadius W 0) ∧
      centeredRadius W ((2 : ℕ) • (0 : W.toAffine.Point)) =
        max ((centeredRadius W 0)^2) (‖W.a₆‖ / (centeredRadius W 0)^2)
    simpa only [nsmul_zero, centeredRadius_zero, logDuplicationRatio_zero, Real.log_one,
      mul_zero, one_pow, div_one, max_eq_left hq₁.le] using
      (show (0:ℝ) = 0 ∧ (1:ℝ) = 1 from ⟨rfl,rfl⟩)
  | some x y h =>
    let P := Affine.Point.some x y h
    let U := nodalNumer W.b₂ W.a₆ x
    let V := nodalDenom W.b₂ W.a₆ x
    let q := ‖W.a₆‖
    let r := ‖x‖
    have he : duplicationLift W P.xRep = ![U,V] := nodalDupl W h₃ h₄ x
    obtain ⟨c, hc, hscale⟩ := duplicationLift_eq_smul_xRep P
    have hu : U = c * ((2 : ℕ) • P).xRep 0 := by
      simpa [he, Pi.smul_apply, smul_eq_mul] using congrFun hscale (0 : Fin 2)
    have hv : V = c * ((2 : ℕ) • P).xRep 1 := by
      simpa [he, Pi.smul_apply, smul_eq_mul] using congrFun hscale (1 : Fin 2)
    have hRnext : centeredRadius W ((2 : ℕ) • P) =
        if ‖V‖ = 0 then 1 else clipRadius q (‖U‖ / ‖V‖) := by
      by_cases hd : (2 : ℕ) • P = 0
      · have hz : V = 0 := by simpa [hd] using hv
        simp [hd,hz,centeredRadius_zero]
      · have hcV : V = c := by simpa only [xRep_snd_of_ne_zero hd, mul_one] using hv
        have hcv : ‖V‖ ≠ 0 := by rw [hcV]; exact norm_ne_zero_iff.mpr hc
        have hquot : ‖U‖ / ‖V‖ = ‖((2 : ℕ) • P).xRep 0‖ := by
          rw [hu,hcV,norm_mul]
          field_simp [norm_ne_zero_iff.mpr hc]
        rw [ite_eq_right hcv,hquot]
        rfl
    have hRatio : logDuplicationRatio (NormedField.toAbsoluteValue K) W P =
        Real.log (max ‖U‖ ‖V‖) - 4 * Real.log (max r 1) := by
      rw [logDuplicationRatio_eq_log_radius_duplicationLift, he, radius_fin_two, radius_fin_two]
      change Real.log (max ‖U‖ ‖V‖) - 4 * Real.log (max ‖x‖ ‖(1:K)‖) = _
      rw [norm_one]
    change logDuplicationRatio (NormedField.toAbsoluteValue K) W P =
      2 * Real.log (clipRadius q r) ∧ centeredRadius W ((2 : ℕ) • P) =
        max ((clipRadius q r) ^ 2) (q / (clipRadius q r) ^ 2)
    rw [hRatio,hRnext]
    by_cases hr : r < 1
    · obtain ⟨hU₀,hU₁,hU₂,hV₀,hV₂⟩ := nodal_norms_small W.b₂ W.a₆ x hb hq hr
      obtain ⟨hMax,hNext⟩ := real_nodal_orbit_small hq hq₁ (norm_nonneg x) hr
        (norm_nonneg V) hU₀ hU₁ hU₂ hV₀ hV₂
      refine ⟨?_,hNext⟩
      rw [hMax, max_eq_right hr.le, Real.log_one, mul_zero, sub_zero, Real.log_pow]
      simp [q,r]
    · have hr₁ := not_lt.mp hr
      obtain ⟨hU,hV⟩ := nodal_norms_large W.b₂ W.a₆ x hb hq₁ hr₁
      rw [clipRadius_of_one_le hr₁, max_eq_left hr₁, max_eq_left (hV.trans_eq hU.symm), hU]
      constructor
      · rw [Real.log_pow]
        simp [r]
      · have hqle : q ≤ 1 := hq₁.le
        simp only [one_pow, div_one, max_eq_left hqle]
        split_ifs with hzero
        · rfl
        · exact clipRadius_of_one_le
            ((one_le_div₀ (lt_of_le_of_ne (norm_nonneg V) (Ne.symm hzero))).2 hV)

private def centeredDepth (W : WeierstrassCurve K) (P : W.toAffine.Point) : ℝ :=
  -Real.log (centeredRadius W P)

private def centeredOrder (W : WeierstrassCurve K) : ℝ := -Real.log ‖W.a₆‖

private def centeredPotential (W : WeierstrassCurve K) (P : W.toAffine.Point) : ℝ :=
  centeredDepth W P * (centeredOrder W - centeredDepth W P) / centeredOrder W

omit [IsUltrametricDist K] in
private theorem centeredDepth_bounds (W : WeierstrassCurve K) (P : W.toAffine.Point)
    (hq : 0 < ‖W.a₆‖) (hq₁ : ‖W.a₆‖ < 1) :
    0 ≤ centeredDepth W P ∧ centeredDepth W P ≤ centeredOrder W / 2 := by
  obtain ⟨hr,hr₁,hr₂⟩ := clipRadius_bounds hq hq₁ ‖P.xRep 0‖
  have hp := Real.log_le_log (Real.sqrt_pos.2 hq) hr₂
  rw [Real.log_sqrt hq.le] at hp
  exact ⟨neg_nonneg.mpr (Real.log_nonpos hr.le hr₁), by
    unfold centeredDepth centeredOrder centeredRadius; linarith⟩

omit [IsUltrametricDist K] in
private theorem centeredDepth_double (W : WeierstrassCurve K) (P : W.toAffine.Point)
    (hq : 0 < ‖W.a₆‖) (hq₁ : ‖W.a₆‖ < 1)
    (hR : centeredRadius W ((2 : ℕ) • P) =
      max ((centeredRadius W P)^2) (‖W.a₆‖ / (centeredRadius W P)^2)) :
    centeredDepth W ((2 : ℕ) • P) =
      min (2 * centeredDepth W P) (centeredOrder W - 2 * centeredDepth W P) := by
  let R := centeredRadius W P
  have hR₀ : 0 < R := (clipRadius_bounds hq hq₁ _).1
  have hR₂ : 0 < R^2 := pow_pos hR₀ _
  have hquot : 0 < ‖W.a₆‖ / R^2 := div_pos hq hR₂
  have hmax : Real.log (max (R^2) (‖W.a₆‖ / R^2)) =
      max (Real.log (R^2)) (Real.log (‖W.a₆‖ / R^2)) := by
    rcases le_total (R^2) (‖W.a₆‖ / R^2) with h | h
    · rw [max_eq_right h, max_eq_right (Real.log_le_log hR₂ h)]
    · rw [max_eq_left h, max_eq_left (Real.log_le_log hquot h)]
  have hneg (a b : ℝ) : -max a b = min (-a) (-b) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
    · rw [max_eq_left h, min_eq_left (neg_le_neg h)]
  unfold centeredDepth centeredOrder
  rw [hR, hmax, hneg, Real.log_div hq.ne' hR₂.ne', Real.log_pow]
  simp only [Nat.cast_ofNat]
  dsimp only [R]
  congr 1 <;> ring

omit [IsUltrametricDist K] in
private theorem centeredPotential_bound (W : WeierstrassCurve K) (P : W.toAffine.Point)
    (hq : 0 < ‖W.a₆‖) (hq₁ : ‖W.a₆‖ < 1) : |centeredPotential W P| ≤ centeredOrder W := by
  have hp : 0 < centeredOrder W := neg_pos.mpr (Real.log_neg hq hq₁)
  obtain ⟨hn₀,hn₂⟩ := centeredDepth_bounds W P hq hq₁
  have hn : centeredDepth W P ≤ centeredOrder W := by linarith
  unfold centeredPotential
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ hp).2 (mul_le_mul hn (sub_le_self _ hn₀) (sub_nonneg.mpr hn) hp.le)

private theorem centeredPotential_step (W : WeierstrassCurve K)
    (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (hb : ‖W.b₂‖ = 1)
    (hq : 0 < ‖W.a₆‖) (hq₁ : ‖W.a₆‖ < 1) (P : W.toAffine.Point) :
    logDuplicationRatio (NormedField.toAbsoluteValue K) W P =
      centeredPotential W ((2 : ℕ) • P) - 4 * centeredPotential W P := by
  obtain ⟨hRatio,hR⟩ := centeredOrbit W h₃ h₄ hb hq hq₁ P
  have hp : 0 < centeredOrder W := neg_pos.mpr (Real.log_neg hq hq₁)
  have hdepth := centeredDepth_double W P hq hq₁ hR
  have hlog : 2 * Real.log (centeredRadius W P) = -2 * centeredDepth W P := by
    unfold centeredDepth
    ring
  rw [hRatio, hlog]
  unfold centeredPotential
  rw [hdepth]
  by_cases h : 2 * centeredDepth W P ≤ centeredOrder W - 2 * centeredDepth W P
  · rw [min_eq_left h]
    field_simp [hp.ne']
    ring
  · rw [min_eq_right (le_of_not_ge h)]
    field_simp [hp.ne']
    ring

private theorem tateSeries_eq_neg_centeredPotential (W : WeierstrassCurve K) [W.IsElliptic]
    (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (hb : ‖W.b₂‖ = 1)
    (hq : 0 < ‖W.a₆‖) (hq₁ : ‖W.a₆‖ < 1) (P : W.toAffine.Point) :
    (∑' n, localTateSeriesTerm (NormedField.toAbsoluteValue K) W P n) = -centeredPotential W P := by
  let v := NormedField.toAbsoluteValue K
  let B (n : ℕ) := (1/4 : ℝ)^n * centeredPotential W ((2^n : ℕ) • P)
  have hTel (n : ℕ) :
      (∑ j ∈ Finset.range n, localTateSeriesTerm v W P j) = B n - centeredPotential W P := by
    induction n with
    | zero => simp [B]
    | succ n ih =>
      have hs : (2 : ℕ) • (2^n : ℕ) • P = (2^(n+1) : ℕ) • P := by
        rw [smul_smul, pow_succ']
      rw [Finset.sum_range_succ, ih, localTateSeriesTerm,
        centeredPotential_step W h₃ h₄ hb hq hq₁, hs]
      dsimp [B]
      rw [pow_succ (1/4 : ℝ)]
      ring
  have hGeo : Tendsto (fun n : ℕ ↦ (1/4 : ℝ)^n * centeredOrder W) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (1/4:ℝ) < 1)).mul_const (centeredOrder W)
  have hB : Tendsto B atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hGeo
    dsimp only [B]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (centeredPotential_bound W _ hq hq₁) (by positivity)
  have hL := (summable_localTateSeriesTerm v W P).hasSum.tendsto_sum_nat
  have hR := hB.sub_const (centeredPotential W P)
  simp_rw [hTel] at hL
  exact tendsto_nhds_unique hL (by simpa only [zero_sub] using hR)

/-- The discriminant and the constant have the same norm in the nodal chart. -/
theorem norm_discriminant_centeredMultiplicative (W : WeierstrassCurve K) [W.IsElliptic]
    (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (hb : ‖W.b₂‖ = 1) (hq₁ : ‖W.a₆‖ < 1) :
    ‖W.Δ‖ = ‖W.a₆‖ := by
  obtain ⟨h4,h6,h8⟩ := nodalCoefficients W h₃ h₄
  have hf : W.Δ = -(W.b₂^3 * W.a₆) + -(432 * W.a₆^2) := by
    rw [WeierstrassCurve.Δ,h4,h6,h8]
    ring
  have hq : 0 < ‖W.a₆‖ := by
    apply norm_pos_iff.mpr
    intro hz
    exact W.isUnit_Δ.ne_zero (by simp [hf,hz])
  have hmain : ‖-(W.b₂^3 * W.a₆)‖ = ‖W.a₆‖ := by
    rw [norm_neg,norm_mul,norm_pow,hb,one_pow,one_mul]
  have htail : ‖-(432 * W.a₆^2)‖ < ‖W.a₆‖ := by
    rw [norm_neg,norm_mul,norm_pow]
    have h432 : ‖(432:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 432
    exact (mul_le_of_le_one_left (sq_nonneg _) h432).trans_lt
      (by simpa only [pow_two] using mul_lt_of_lt_one_right hq hq₁)
  have hc : ‖-(432 * W.a₆^2)‖ < ‖-(W.b₂^3 * W.a₆)‖ := by rwa [hmain]
  rw [hf, norm_add_eq_max_of_norm_ne_norm hc.ne.symm, max_eq_left hc.le,hmain]

/-- Identify the clipped diameter in Silverman's actual nodal formula. -/
theorem centeredMultiplicative_clipped_radius_eq (W : WeierstrassCurve K) [W.IsElliptic]
    (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (hb : ‖W.b₂‖ = 1) (hq₁ : ‖W.a₆‖ < 1)
    {x y : K} (h : W.toAffine.Nonsingular x y) (hx : ‖x‖ < 1) :
    max ‖2*y+W.a₁*x+W.a₃‖ (Real.sqrt ‖W.Δ‖) = max ‖x‖ (Real.sqrt ‖W.a₆‖) := by
  let q := ‖W.a₆‖
  let r := ‖x‖
  let z := ‖2*y+W.a₁*x+W.a₃‖
  let s := Real.sqrt q
  have hΔ := norm_discriminant_centeredMultiplicative W h₃ h₄ hb hq₁
  have hq : 0 < q := by
    change 0 < ‖W.a₆‖
    rw [← hΔ]
    exact norm_pos_iff.mpr W.isUnit_Δ.ne_zero
  rw [hΔ]
  change max z s = max r s
  obtain ⟨h4,h6,_⟩ := nodalCoefficients W h₃ h₄
  have hV := Affine.den_duplication_eq h.1
  rw [h4,h6] at hV
  simp only [mul_zero,zero_mul,add_zero] at hV
  have hVz : ‖nodalDenom W.b₂ W.a₆ x‖ = z^2 := by
    rw [show nodalDenom W.b₂ W.a₆ x = (2*y+W.a₁*x+W.a₃)^2 from hV,norm_pow]
  obtain ⟨_,_,_,hV₀,hV₂⟩ := nodal_norms_small W.b₂ W.a₆ x hb hq hx
  have hs₂ : s^2 = q := Real.sq_sqrt hq.le
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg q
  by_cases hz : q < r^2
  · have hzr : z^2 = r^2 := hVz.symm.trans (hV₂ hz)
    have eq : z = r := le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hzr.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hzr.ge)
    rw [eq]
  · have hrq : r^2 ≤ q := not_lt.mp hz
    have hzq : z^2 ≤ q := hVz.symm.le.trans (hV₀.trans_eq (max_eq_right hrq))
    rw [max_eq_right ((sq_le_sq₀ (norm_nonneg _) hs₀).1 (by rwa [hs₂])),
      max_eq_right ((sq_le_sq₀ (norm_nonneg _) hs₀).1 (by rwa [hs₂]))]

/-- Although the clipped nodal diameter involves a square root, it is
the norm of an actual coordinate of the centered point. -/
theorem exists_norm_eq_centeredMultiplicative_clipped_radius (W : WeierstrassCurve K)
    [W.IsElliptic] (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (hb : ‖W.b₂‖ = 1)
    (hq₁ : ‖W.a₆‖ < 1) (ha₁ : ‖W.a₁‖ ≤ 1) (ha₂ : ‖W.a₂‖ ≤ 1)
    {x y : K} (h : W.toAffine.Nonsingular x y) (hx : ‖x‖ < 1) :
    ∃ k : K, ‖k‖ = max ‖2*y+W.a₁*x+W.a₃‖ (Real.sqrt ‖W.Δ‖) := by
  rw [centeredMultiplicative_clipped_radius_eq W h₃ h₄ hb hq₁ h hx]
  by_cases hs : Real.sqrt ‖W.a₆‖ ≤ ‖x‖
  · exact ⟨x,(max_eq_left hs).symm⟩
  have hxR := lt_of_not_ge hs
  have hx2 : ‖x‖^2 < ‖W.a₆‖ := by
    rw [← Real.sq_sqrt (norm_nonneg W.a₆)]
    exact pow_lt_pow_left₀ hxR (norm_nonneg _) (by decide)
  have hS : ‖x^3+W.a₂*x^2‖ < ‖W.a₆‖ := by
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    apply max_lt
    · rw [norm_pow, show (3 : ℕ) = 2+1 by decide, pow_succ]
      exact (mul_le_of_le_one_right (sq_nonneg _) hx.le).trans_lt hx2
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) ha₂).trans_lt hx2
  have hR : ‖x^3+W.a₂*x^2+W.a₆‖ = ‖W.a₆‖ := by
    rw [norm_add_eq_max_of_norm_ne_norm hS.ne, max_eq_right hS.le]
  have hEq : y^2+W.a₁*x*y = x^3+W.a₂*x^2+W.a₆ := by
    simpa only [h₃,h₄,zero_mul,add_zero] using (Affine.equation_iff _ _).mp h.1
  have hL : ‖y^2+W.a₁*x*y‖ = ‖W.a₆‖ := by rw [hEq,hR]
  have hMix : ‖W.a₁*x*y‖ ≤ ‖x‖*‖y‖ := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) ha₁) (norm_nonneg _)
  have hyx : ‖x‖ < ‖y‖ := by
    by_contra! hy
    have hh : ‖y^2+W.a₁*x*y‖ ≤ ‖x‖^2 := by
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_pow]
      refine max_le (pow_le_pow_left₀ (norm_nonneg _) hy 2) ?_
      exact hMix.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    exact hx2.not_ge (hL ▸ hh)
  have hDominates : ‖W.a₁*x*y‖ < ‖y^2‖ := by
    rw [norm_pow,sq]
    exact hMix.trans_lt (mul_lt_mul_of_pos_right hyx ((norm_nonneg _).trans_lt hyx))
  rw [norm_add_eq_max_of_norm_ne_norm hDominates.ne.symm, max_eq_left hDominates.le,
    norm_pow] at hL
  have hy : ‖y‖ = Real.sqrt ‖W.a₆‖ := by
    rw [← hL, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact ⟨y,hy.trans (max_eq_right hxR.le).symm⟩

/-- The explicit normalized finite local height in critical-point
coordinates of a multiplicative Weierstrass model. This is the core
calculation for Silverman's coordinate formula, using the actual Tate
height, not a separate height function. -/
theorem localNeronHeight_eq_of_centeredMultiplicative (W : WeierstrassCurve K) [W.IsElliptic]
    (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0) (hb : ‖W.b₂‖ = 1) (hq₁ : ‖W.a₆‖ < 1)
    {x y : K} (h : W.toAffine.Nonsingular x y) (hx : ‖x‖ < 1) :
    let M := -Real.log ‖W.Δ‖
    let n := -Real.log (max ‖2*y+W.a₁*x+W.a₃‖ (Real.sqrt ‖W.Δ‖))
    localNeronHeight (NormedField.toAbsoluteValue K) W ⟨Affine.Point.some x y h, by simp⟩ =
      M/12 - n*(M-n)/(2*M) := by
  let P := Affine.Point.some x y h
  let q := ‖W.a₆‖
  let r := ‖x‖
  let z := ‖2*y+W.a₁*x+W.a₃‖
  let s := Real.sqrt q
  have hΔ := norm_discriminant_centeredMultiplicative W h₃ h₄ hb hq₁
  have hq : 0 < q := by
    change 0 < ‖W.a₆‖
    rw [← hΔ]
    exact norm_pos_iff.mpr W.isUnit_Δ.ne_zero
  have hs₂ : s^2 = q := Real.sq_sqrt hq.le
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg q
  have hs₁ : s ≤ 1 := (sq_le_sq₀ hs₀ zero_le_one).mp (by simpa [hs₂] using hq₁.le)
  have hzs : max z s = max r s := by
    have ho := centeredMultiplicative_clipped_radius_eq W h₃ h₄ hb hq₁ h hx
    rw [hΔ] at ho
    exact ho
  have hn : centeredDepth W P = -Real.log (max z s) := by
    change -Real.log (clipRadius q r) = _
    rw [clipRadius, min_eq_right (max_le hx.le hs₁), hzs]
  have hsum := tateSeries_eq_neg_centeredPotential W h₃ h₄ hb hq hq₁ P
  have hp : 0 < centeredOrder W := neg_pos.mpr (Real.log_neg hq hq₁)
  dsimp only
  rw [hΔ]
  unfold localNeronHeight localNumberFieldNeronTateHeight
  rw [show (NormedField.toAbsoluteValue K) W.Δ = ‖W.Δ‖ from rfl, hΔ]
  change (1 / 2 : ℝ) * (Real.log (radius (NormedField.toAbsoluteValue K) P.xRep) +
    (∑' n, localTateSeriesTerm (NormedField.toAbsoluteValue K) W P n)) - Real.log q / 12 =
      centeredOrder W / 12 -
        (-Real.log (max z s)) * (centeredOrder W - -Real.log (max z s)) / (2 * centeredOrder W)
  have hRad : radius (NormedField.toAbsoluteValue K) P.xRep = 1 := by
    rw [radius_fin_two]
    change max r ‖(1:K)‖ = 1
    rw [norm_one, max_eq_right hx.le]
  rw [hRad,Real.log_one,zero_add,hsum,← hn]
  have hlog : Real.log q = -centeredOrder W := by simp [centeredOrder,q]
  rw [hlog]
  unfold centeredPotential
  field_simp [hp.ne']
  ring

end

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
