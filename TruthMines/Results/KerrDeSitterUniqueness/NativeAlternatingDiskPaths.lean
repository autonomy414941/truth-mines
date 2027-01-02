/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Topology.BrouwerDegree.BrouwerDegree
public import Mathlib.Topology.Path
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Interlacing paths in the closed unit disk

The planar crosscut lemma needed in the critical-point argument. The four
endpoints are in strict cyclic order. No simplicity of either path is required.
We deform both paths to their chords and apply the homotopy invariance and
linear-map normalization of the continuous Brouwer degree to their difference.
-/

@[expose] public noncomputable section

open Set Bornology
open scoped Classical Topology
open TruthMines.Core.Topology.BrouwerDegree

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The point of angle `θ` on the Euclidean unit circle. -/
def circleRay (θ : ℝ) : E := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem norm_circleRay (θ : ℝ) : ‖circleRay θ‖ = 1 := by
  have h : ‖circleRay θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [circleRay, Fin.sum_univ_two]
  nlinarith [norm_nonneg (circleRay θ)]

private def diskArea (x y : E) : ℝ := x 0 * y 1 - x 1 * y 0

private theorem diskArea_sub_right (x y z : E) :
    diskArea x (y - z) = diskArea x y - diskArea x z := by
  simp only [diskArea, PiLp.sub_apply]
  ring

private theorem diskArea_flip (x y : E) :
    diskArea x y = -diskArea y x := by
  unfold diskArea
  ring

private theorem diskArea_neg_left (x y : E) :
    diskArea (-x) y = -diskArea x y := by
  simp only [diskArea, PiLp.neg_apply]
  ring

private theorem diskOrientation (a b c : ℝ) :
    diskArea (circleRay b - circleRay a) (circleRay c - circleRay a) =
      4 * Real.sin ((b-a)/2) * Real.sin ((c-a)/2) * Real.sin ((c-b)/2) := by
  simp only [diskArea, PiLp.sub_apply, circleRay, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cos_sub_cos, Real.sin_sub_sin, Real.cos_sub_cos, Real.sin_sub_sin]
  rw [show (c-b)/2 = (c+a)/2 - (b+a)/2 by ring, Real.sin_sub]
  ring

private theorem diskOrientation_pos {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hca : c < a + 2 * Real.pi) :
    0 < diskArea (circleRay b - circleRay a) (circleRay c - circleRay a) := by
  rw [diskOrientation]
  have h₁ := Real.sin_pos_of_pos_of_lt_pi (x := (b-a)/2) (by linarith) (by linarith)
  have h₂ := Real.sin_pos_of_pos_of_lt_pi (x := (c-a)/2) (by linarith) (by linarith)
  have h₃ := Real.sin_pos_of_pos_of_lt_pi (x := (c-b)/2) (by linarith) (by linarith)
  positivity

private theorem circleRay_distinct {a b : ℝ} (hab : a < b) (hba : b < a + 2 * Real.pi) :
    circleRay a ≠ circleRay b := by
  intro h
  have hp := diskOrientation_pos (a := a) (b := (a+b)/2) (c := b) (by linarith)
    (by linarith) hba
  rw [← h, sub_self] at hp
  simp [diskArea] at hp

private theorem strict_chord_crossing {e f q : E}
    (h₀ : diskArea e q < 0) (h₁ : 0 < diskArea e (q + f))
    (h₂ : 0 < diskArea f (-q)) (h₃ : diskArea f (e - q) < 0) :
    0 < diskArea e f ∧
      ∃ s t : ℝ, s ∈ Ioo 0 1 ∧ t ∈ Ioo 0 1 ∧ s • e - t • f = q := by
  have h₁' : diskArea e (q + f) = diskArea e q + diskArea e f := by
    simp only [diskArea, PiLp.add_apply]; ring
  rw [h₁'] at h₁
  have hfq : diskArea f (-q) = diskArea q f := by
    simp only [diskArea, PiLp.neg_apply]; ring
  rw [hfq] at h₂
  rw [diskArea_sub_right, diskArea_flip f e, diskArea_flip f q] at h₃
  have hD : 0 < diskArea e f := by linarith
  refine ⟨hD, diskArea q f / diskArea e f, -diskArea e q / diskArea e f,
    ⟨div_pos h₂ hD, (div_lt_one₀ hD).2 (by linarith)⟩,
    ⟨div_pos (neg_pos.mpr h₀) hD, (div_lt_one₀ hD).2 (by linarith)⟩, ?_⟩
  have hDn := hD.ne'
  ext i
  fin_cases i
  · change diskArea q f / diskArea e f * e 0 -
      (-diskArea e q / diskArea e f) * f 0 = q 0
    generalize hd : diskArea e f = D at hDn ⊢
    field_simp [hDn]
    rw [← hd]
    unfold diskArea
    ring
  · change diskArea q f / diskArea e f * e 1 -
      (-diskArea e q / diskArea e f) * f 1 = q 1
    generalize hd : diskArea e f = D at hDn ⊢
    field_simp [hDn]
    rw [← hd]
    unfold diskArea
    ring

private def diskDifferenceLinear (e f : E) : E →L[ℝ] E :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight e -
    (EuclideanSpace.proj (1 : Fin 2)).smulRight f

private theorem diskDifferenceLinear_apply (e f x : E) :
    diskDifferenceLinear e f x = x 0 • e - x 1 • f := rfl

private theorem diskDifferenceLinear_det_ne_zero {e f : E} (hf : diskArea e f ≠ 0) :
    (diskDifferenceLinear e f).det ≠ 0 := by
  have hi : Function.Injective (diskDifferenceLinear e f) := by
    intro x y hxy
    have hzero : diskDifferenceLinear e f (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 := congrArg (fun v : E => v 0) hzero
    have h1 := congrArg (fun v : E => v 1) hzero
    simp only [diskDifferenceLinear_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at h0 h1
    have hfirst : (x 0 - y 0) * diskArea e f = 0 := by
      unfold diskArea
      linear_combination f 1 * h0 - f 0 * h1
    have hsecond : (x 1 - y 1) * diskArea e f = 0 := by
      unfold diskArea
      linear_combination e 1 * h0 - e 0 * h1
    ext i
    have hfirst' := sub_eq_zero.mp ((mul_eq_zero.mp hfirst).resolve_right hf)
    have hsecond' := sub_eq_zero.mp ((mul_eq_zero.mp hsecond).resolve_right hf)
    fin_cases i
    · exact hfirst'
    · exact hsecond'
  intro hd
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
    (LinearMap.ker_eq_bot.mpr hi)

private def openParameterSquare : Set E := {z | z 0 ∈ Ioo 0 1 ∧ z 1 ∈ Ioo 0 1}

private theorem openParameterSquare_open : IsOpen openParameterSquare :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

private theorem openParameterSquare_bounded : IsBounded openParameterSquare := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2, fun z hz => ?_⟩
  have h0 : z 0 ∈ Ioo (0 : ℝ) 1 := hz.1
  have h1 : z 1 ∈ Ioo (0 : ℝ) 1 := hz.2
  have hh : ‖z‖ ^ 2 = (z 0)^2 + (z 1)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  refine (sq_le_sq₀ (norm_nonneg z) (by norm_num : 0 ≤ (2 : ℝ))).mp ?_
  nlinarith [h0.2,h1.2,mul_nonneg h0.1.le (sub_nonneg.mpr h0.2.le),
    mul_nonneg h1.1.le (sub_nonneg.mpr h1.2.le)]

private theorem openParameterSquare_closure {z : E} (hz : z ∈ closure openParameterSquare) :
    z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1 := by
  have hclosed : IsClosed {z : E | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1} :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hsub : openParameterSquare ⊆
      {z : E | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1} := by
    intro x hx
    exact ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  exact closure_minimal hsub hclosed hz

private theorem parameter_boundary {z : E} (hz : z ∈ frontier openParameterSquare) :
    z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1 ∧
    (z 0 = 0 ∨ z 0 = 1 ∨ z 1 = 0 ∨ z 1 = 1) := by
  have h := openParameterSquare_closure hz.1
  refine ⟨h.1, h.2, ?_⟩
  by_contra hn
  push Not at hn
  apply hz.2
  rw [openParameterSquare_open.interior_eq]
  exact ⟨⟨lt_of_le_of_ne h.1.1 (Ne.symm hn.1), lt_of_le_of_ne h.1.2 hn.2.1⟩,
    ⟨lt_of_le_of_ne h.2.1 (Ne.symm hn.2.2.1), lt_of_le_of_ne h.2.2 hn.2.2.2⟩⟩

private def diskChord (a b : E) (s : ℝ) : E := (1-s) • a + s • b

private def diskDeform {a b : E} (γ : Path a b) (u s : ℝ) : E :=
  (1-u) • diskChord a b s + u • γ.extend s

private theorem diskDeform_continuous {a b : E} (γ : Path a b) :
    Continuous (fun p : ℝ × ℝ => diskDeform γ p.1 p.2) := by
  unfold diskDeform diskChord
  exact ((continuous_const.sub continuous_fst).smul
    (((continuous_const.sub continuous_snd).smul continuous_const).add
      (continuous_snd.smul continuous_const))).add
        (continuous_fst.smul (γ.continuous_extend.comp continuous_snd))

private theorem diskChord_eq (a b : E) (s : ℝ) :
    diskChord a b s = a + s • (b-a) := by
  unfold diskChord
  rw [sub_smul, one_smul, smul_sub]
  abel

private theorem diskDeform_zero {a b : E} (γ : Path a b) (u : ℝ) :
    diskDeform γ u 0 = a := by
  simp only [diskDeform, diskChord, sub_zero, one_smul, zero_smul, add_zero, γ.extend_zero,
    ← add_smul]
  ring_nf
  simp

private theorem diskDeform_one {a b : E} (γ : Path a b) (u : ℝ) :
    diskDeform γ u 1 = b := by
  simp only [diskDeform, diskChord, sub_self, zero_smul, one_smul, zero_add, γ.extend_one,
    ← add_smul]
  ring_nf
  simp

private theorem diskDeform_interior {a b : E} (γ : Path a b)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (hγ : ∀ t : unitInterval, 0 < t.val → t.val < 1 → ‖γ t‖ < 1)
    {u s : ℝ} (hu : u ∈ Icc 0 1) (hs : s ∈ Ioo 0 1) :
    ‖diskDeform γ u s‖ < 1 := by
  have hc : ‖diskChord a b s‖ < 1 :=
    norm_combo_lt_of_ne ha.le hb.le hab (by linarith [hs.2]) hs.1 (by ring)
  have hp : ‖γ.extend s‖ < 1 := by
    rw [γ.extend_apply (Ioo_subset_Icc_self hs)]
    exact hγ ⟨s, Ioo_subset_Icc_self hs⟩ hs.1 hs.2
  have hu' : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  calc
    ‖diskDeform γ u s‖ ≤ (1-u) * ‖diskChord a b s‖ + u * ‖γ.extend s‖ := by
      unfold diskDeform
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu', abs_of_nonneg hu.1]
        using norm_add_le ((1-u) • diskChord a b s) (u • γ.extend s)
    _ < 1 := by
      by_cases h : u = 0
      · simpa [h] using hc
      · have hpositive := lt_of_le_of_ne hu.1 (Ne.symm h)
        have hle := mul_le_mul_of_nonneg_left hc.le hu'
        have hlt := mul_lt_mul_of_pos_left hp hpositive
        linarith

private theorem diskDeform_ne_boundary {a b c d : E} (γ : Path a c) (η : Path b d)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hγ : ∀ t : unitInterval, 0 < t.val → t.val < 1 → ‖γ t‖ < 1)
    (hη : ∀ t : unitInterval, 0 < t.val → t.val < 1 → ‖η t‖ < 1)
    {u : ℝ} (hu : u ∈ Icc 0 1) {z : E} (hz : z ∈ frontier openParameterSquare) :
    diskDeform γ u (z 0) ≠ diskDeform η u (z 1) := by
  obtain ⟨h0,h1,he⟩ := parameter_boundary hz
  have hg := diskDeform_interior γ ha hc hac hγ (s := z 0) hu
  have hh := diskDeform_interior η hb hd hbd hη (s := z 1) hu
  rcases he with e | e | e | e
  · rw [e, diskDeform_zero]
    by_cases h : z 1 = 0
    · rw [h, diskDeform_zero]; exact hab
    by_cases h' : z 1 = 1
    · rw [h', diskDeform_one]; exact had
    intro eq
    have hlt := hh ⟨lt_of_le_of_ne h1.1 (Ne.symm h), lt_of_le_of_ne h1.2 h'⟩
    rw [← eq, ha] at hlt
    exact lt_irrefl _ hlt
  · rw [e, diskDeform_one]
    by_cases h : z 1 = 0
    · rw [h, diskDeform_zero]; exact hbc.symm
    by_cases h' : z 1 = 1
    · rw [h', diskDeform_one]; exact hcd
    intro eq
    have hlt := hh ⟨lt_of_le_of_ne h1.1 (Ne.symm h), lt_of_le_of_ne h1.2 h'⟩
    rw [← eq, hc] at hlt
    exact lt_irrefl _ hlt
  · rw [e, diskDeform_zero]
    by_cases h : z 0 = 0
    · rw [h, diskDeform_zero]; exact hab
    by_cases h' : z 0 = 1
    · rw [h', diskDeform_one]; exact hbc.symm
    intro eq
    have hlt := hg ⟨lt_of_le_of_ne h0.1 (Ne.symm h), lt_of_le_of_ne h0.2 h'⟩
    rw [eq, hb] at hlt
    exact lt_irrefl _ hlt
  · rw [e, diskDeform_one]
    by_cases h : z 0 = 0
    · rw [h, diskDeform_zero]; exact had
    by_cases h' : z 0 = 1
    · rw [h', diskDeform_one]; exact hcd
    intro eq
    have hlt := hg ⟨lt_of_le_of_ne h0.1 (Ne.symm h), lt_of_le_of_ne h0.2 h'⟩
    rw [eq, hd] at hlt
    exact lt_irrefl _ hlt

/-- Paths joining strictly alternating points on the unit circle, with all
other path points in the open disk, meet at interior parameter values. -/
theorem alternatingDiskPaths_intersect {θ₀ θ₁ θ₂ θ₃ : ℝ}
    (h01 : θ₀ < θ₁) (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃)
    (h30 : θ₃ < θ₀ + 2 * Real.pi)
    (γ : Path (circleRay θ₀) (circleRay θ₂))
    (η : Path (circleRay θ₁) (circleRay θ₃))
    (hγ : ∀ t : unitInterval, 0 < t.val → t.val < 1 → ‖γ t‖ < 1)
    (hη : ∀ t : unitInterval, 0 < t.val → t.val < 1 → ‖η t‖ < 1) :
    ∃ s t : unitInterval, 0 < s.val ∧ s.val < 1 ∧ 0 < t.val ∧ t.val < 1 ∧ γ s = η t := by
  let a := circleRay θ₀
  let b := circleRay θ₁
  let c := circleRay θ₂
  let d := circleRay θ₃
  have h₀ : diskArea (c-a) (b-a) < 0 := by
    rw [diskArea_flip (c-a) (b-a)]
    exact neg_neg_of_pos (diskOrientation_pos h01 h12 (by linarith))
  have h₁ : 0 < diskArea (c-a) ((b-a)+(d-b)) := by
    rw [show (b-a)+(d-b)=d-a by abel]
    exact diskOrientation_pos (lt_trans h01 h12) h23 h30
  have h₂ : 0 < diskArea (d-b) (-(b-a)) := by
    rw [show -(b-a)=a-b by abel]
    have hpos : 0 < diskArea (b-a) (d-a) :=
      diskOrientation_pos h01 (lt_trans h12 h23) h30
    rw [diskArea_flip (d-b) (a-b), show a-b = -(b-a) by abel]
    have heq : diskArea (-(b-a)) (d-b) = -diskArea (b-a) (d-a) := by
      rw [diskArea_neg_left, show d-b = (d-a)-(b-a) by abel, diskArea_sub_right]
      have hz : diskArea (b-a) (b-a) = 0 := by unfold diskArea; ring
      rw [hz, sub_zero]
    rw [heq, neg_neg]
    exact hpos
  have h₃ : diskArea (d-b) ((c-a)-(b-a)) < 0 := by
    rw [show (c-a)-(b-a)=c-b by abel, diskArea_flip (d-b) (c-b)]
    exact neg_neg_of_pos (diskOrientation_pos h12 h23 (by linarith))
  obtain ⟨hD,s,t,hs,ht,hst⟩ := strict_chord_crossing h₀ h₁ h₂ h₃
  let A : E →L[ℝ] E := diskDifferenceLinear (c-a) (d-b)
  have hA : A.det ≠ 0 := diskDifferenceLinear_det_ne_zero hD.ne'
  let q : E := b-a
  have hq : q ∈ A '' openParameterSquare := by
    refine ⟨WithLp.toLp 2 ![s,t], ⟨hs,ht⟩, ?_⟩
    exact hst
  let H : ℝ × E → E := fun p =>
    diskDeform γ p.1 (p.2 0) - diskDeform η p.1 (p.2 1) + q
  have hH : Continuous H := by
    exact (((diskDeform_continuous γ).comp
      (continuous_fst.prodMk ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd))).sub
      ((diskDeform_continuous η).comp
      (continuous_fst.prodMk ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd)))).add
      continuous_const
  have hHb : ∀ u ∈ Icc (0:ℝ) 1, q ∉ (fun x => H (u,x)) '' frontier openParameterSquare := by
    intro u hu
    rintro ⟨z,hz,heq⟩
    have hneq := diskDeform_ne_boundary γ η (norm_circleRay θ₀) (norm_circleRay θ₁)
      (norm_circleRay θ₂) (norm_circleRay θ₃) (circleRay_distinct h01 (by linarith))
      (circleRay_distinct (lt_trans h01 h12) (by linarith))
      (circleRay_distinct (by linarith) h30) (circleRay_distinct h12 (by linarith))
      (circleRay_distinct (lt_trans h12 h23) (by linarith)) (circleRay_distinct h23 (by linarith))
      hγ hη hu hz
    apply hneq
    change diskDeform γ u (z 0) - diskDeform η u (z 1) + q = q at heq
    exact sub_eq_zero.mp (add_right_cancel (heq.trans (zero_add q).symm))
  have hH0 : (fun z => H (0,z)) = A := by
    funext z
    simp only [H, diskDeform, sub_zero, one_smul, zero_smul, add_zero, diskChord_eq,
      A, diskDifferenceLinear_apply, q]
    abel
  have hH1 : ∀ z, H (1,z) = γ.extend (z 0) - η.extend (z 1) + q := by
    intro z
    simp [H, diskDeform]
  have hdeg := brouwerDegree_homotopy (H := H) (Ω := openParameterSquare) (y := q)
    openParameterSquare_open openParameterSquare_bounded hH.continuousOn hHb
  rw [hH0, brouwerDegree_continuousLinearMap A hA openParameterSquare_open
    openParameterSquare_bounded hq] at hdeg
  have hn : detSign A ≠ 0 := by
    rcases lt_or_gt_of_ne hA with h | h
    · simp [detSign_of_neg h]
    · simp [detSign_of_pos h]
  obtain ⟨z,hz,heq⟩ := exists_eq_of_brouwerDegree_ne_zero
    openParameterSquare_open openParameterSquare_bounded
    (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
    (hHb 1 (by simp)) (hdeg ▸ hn)
  have hz0 : z 0 ∈ Ioo (0 : ℝ) 1 := hz.1
  have hz1 : z 1 ∈ Ioo (0 : ℝ) 1 := hz.2
  refine ⟨⟨z 0,Ioo_subset_Icc_self hz0⟩,⟨z 1,Ioo_subset_Icc_self hz1⟩,
    hz0.1,hz0.2,hz1.1,hz1.2,?_⟩
  change H (1,z) = q at heq
  rw [hH1, γ.extend_apply (Ioo_subset_Icc_self hz0), η.extend_apply (Ioo_subset_Icc_self hz1)] at heq
  exact sub_eq_zero.mp (add_right_cancel (heq.trans (zero_add q).symm))

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
