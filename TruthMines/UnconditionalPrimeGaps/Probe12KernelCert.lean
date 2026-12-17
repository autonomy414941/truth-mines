import TruthMines.UnconditionalPrimeGaps.Probe12KernelReduction
import TruthMines.UnconditionalPrimeGaps.Probe12ShiftSep
import TruthMines.UnconditionalPrimeGaps.Probe12ShiftSepB

/-!
# Certified Probe-1/2 Kernel Symmetry, Perturbation Instantiations & Half-Sum Expansion (`Probe12KernelCert`)

1. Proves exact `(x, y) ↔ (y, x)` symmetry on `[0, ∞)²` for `probe1KernelR`, `probe1Density`,
   `probe2KernelR_trunc` (self and symmetrized pair), and `probe2Density` (self and symmetrized pair).
2. Instantiates `abs_probe1Density_sub_le` and `abs_probe2KernelR_trunc_sub_le` on `[0, α49]²`
   with the certified `S = 88` global tubes from `Probe12BandTubes`, `Probe12BandTubesHi`,
   `Probe12ShiftSep`, and `Probe12ShiftSepB` for `probeH49` and `probeL49`.
3. Proves the exact data-free 2D Chebyshev half-sum expansion `halfSumMat2D` expressing any
   1D Chebyshev polynomial on `[0, 2 * α]` evaluated at `a + b` (`a, b ∈ [0, α]`) as an exact sum
   of products of 1D Chebyshev polynomials on `[0, α]`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace TruthMines.UnconditionalPrimeGaps

noncomputable section

/-! ## Section 1: Exact `(x, y) ↔ (y, x)` Symmetry of 1-Probe and 2-Probe Kernels -/

private lemma ite_pos_kc {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_neg_kc {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by simp [h]

private lemma setIntegral_Icc_eq_ivl {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in Icc a b, f t) = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioc_ae_eq_Icc]

private lemma integral_ite_Icc_kc {a b : ℝ} (f : ℝ → ℝ) :
    (∫ t : ℝ, if a ≤ t ∧ t ≤ b then f t else 0) = ∫ t in Icc a b, f t := by
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : a ≤ t ∧ t ≤ b
  · simp [Set.indicator, Set.mem_Icc, ht]
  · simp [Set.indicator, Set.mem_Icc, ht]

private lemma ivl_scale_zero_one (f : ℝ → ℝ) (L : ℝ) :
    (∫ r in (0 : ℝ)..L, f r) = L * ∫ t in (0 : ℝ)..1, f (L * t) := by
  by_cases hL : L = 0
  · simp [hL]
  · have hc := intervalIntegral.integral_comp_mul_left f (a := 0) (b := 1) hL
    simp only [mul_zero, mul_one, smul_eq_mul] at hc
    rw [hc, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]

private lemma ivl_scale_add (f : ℝ → ℝ) (a b : ℝ) :
    (∫ r in a..b, f r) = (b - a) * ∫ t in (0 : ℝ)..1, f (a + (b - a) * t) := by
  set d := b - a
  have hb : b = a + d := by dsimp [d]; ring
  rw [hb]
  have hsh := intervalIntegral.integral_comp_add_left f a (a := 0) (b := d)
  rw [add_zero] at hsh
  rw [← hsh, ivl_scale_zero_one (fun u => f (a + u)) d]

private lemma cont_ivl_fixed {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [FirstCountableTopology X]
    {G : X → ℝ → ℝ} (hG : Continuous (Function.uncurry G)) (a b : ℝ) :
    Continuous (fun p : X => ∫ t in a..b, G p t) := by
  have hle : ∀ {u v : ℝ}, u ≤ v → Continuous (fun p : X => ∫ t in Ioc u v, G p t) := by
    intro u v _
    rw [continuous_iff_continuousAt]
    intro p0
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds p0
    obtain ⟨C, hC⟩ := (hK_comp.prod (isCompact_Icc (a := u) (b := v))).exists_bound_of_continuousOn hG.continuousOn
    refine continuousAt_of_dominated (μ := volume.restrict (Ioc u v)) (bound := fun _ => max C 0) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun p => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [hK_nhds] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hC (p, t) ⟨hp, ⟨ht.1.le, ht.2⟩⟩).trans (le_max_left C 0)
    · exact integrableOn_const (by simp [Real.volume_Ioc])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      exact (hG.comp (continuous_id.prodMk continuous_const)).continuousAt
  rcases le_total a b with hab | hba
  · simp_rw [intervalIntegral.integral_of_le hab]; exact hle hab
  · simp_rw [intervalIntegral.integral_of_ge hba]; exact (hle hba).neg

theorem probe1KernelR_symm (b : ℝ → ℝ) (x y : ℝ) :
    probe1KernelR b y x = probe1KernelR b x y := by
  unfold probe1KernelR
  rw [abs_sub_comm, add_comm y x]

theorem probe1Density_symm (P : SmoothTruncProbe) (x y : ℝ) :
    probe1Density P y x = probe1Density P x y := by
  unfold probe1Density
  rw [abs_sub_comm, add_comm y x]

lemma conv1DR_comm_cont {u v : ℝ → ℝ} (_hu : Continuous u) (_hv : Continuous v)
    {q : ℝ} (hq : 0 ≤ q) :
    conv1DR u v q = conv1DR v u q := by
  have hrew : ∀ (f g : ℝ → ℝ),
      conv1DR f g q = ∫ a in (0 : ℝ)..q, f a * g (q - a) := by
    intro f g
    unfold conv1DR
    have h1 : (∫ a : ℝ, (if 0 ≤ a then f a else 0) * (if 0 ≤ q - a then g (q - a) else 0)) =
        ∫ a in Icc (0 : ℝ) q, f a * g (q - a) := by
      rw [← integral_ite_Icc_kc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      dsimp only
      by_cases ha : 0 ≤ a ∧ a ≤ q
      · rw [ite_pos_kc ha.1, ite_pos_kc (by linarith [ha.2] : 0 ≤ q - a), ite_pos_kc ha]
      · rw [ite_neg_kc ha]
        by_cases ha0 : 0 ≤ a
        · have hqa : ¬(0 ≤ q - a) := fun h => ha ⟨ha0, by linarith⟩
          rw [ite_neg_kc hqa, mul_zero]
        · rw [ite_neg_kc ha0, zero_mul]
    rw [h1, setIntegral_Icc_eq_ivl hq]
  rw [hrew u v, hrew v u]
  have hsub := intervalIntegral.integral_comp_sub_left (fun a => v a * u (q - a)) q (a := 0) (b := q)
  rw [sub_zero, sub_self] at hsub
  rw [← hsub]
  exact intervalIntegral.integral_congr fun a _ => by ring_nf

lemma conv2DR_swap_eq {F G : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    conv2DR F G y x = conv2DR (fun a b => F b a) (fun a b => G b a) x y := by
  have hbox : ∀ (F' G' : ℝ → ℝ → ℝ) (u v : ℝ), 0 ≤ u → 0 ≤ v →
      conv2DR F' G' u v = ∫ a in Icc (0 : ℝ) u, ∫ b in Icc (0 : ℝ) v, F' a b * G' (u - a) (v - b) := by
    intro F' G' u v _ _
    unfold conv2DR
    rw [← integral_ite_Icc_kc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases ha : 0 ≤ a ∧ a ≤ u
    · rw [ite_pos_kc ha, ← integral_ite_Icc_kc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
      dsimp only
      by_cases hb : 0 ≤ b ∧ b ≤ v
      · rw [ite_pos_kc ⟨ha.1, hb.1⟩, ite_pos_kc ⟨by linarith [ha.2], by linarith [hb.2]⟩, ite_pos_kc hb]
      · rw [ite_neg_kc hb]
        by_cases hb0 : 0 ≤ b
        · have hvb : ¬(0 ≤ u - a ∧ 0 ≤ v - b) := fun h => hb ⟨hb0, by linarith [h.2]⟩
          rw [ite_neg_kc hvb, mul_zero]
        · have hab0 : ¬(0 ≤ a ∧ 0 ≤ b) := fun h => hb0 h.2
          rw [ite_neg_kc hab0, zero_mul]
    · rw [ite_neg_kc ha]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)).trans (integral_zero ℝ ℝ)
      by_cases h1 : 0 ≤ a ∧ 0 ≤ b
      · have h2 : ¬(0 ≤ u - a ∧ 0 ≤ v - b) := fun h => ha ⟨h1.1, by linarith [h.1]⟩
        rw [ite_neg_kc h2, mul_zero]
      · rw [ite_neg_kc h1, zero_mul]
  rw [hbox F G y x hy hx, hbox (fun a b => F b a) (fun a b => G b a) x y hx hy]
  have hint_unc : Integrable (Function.uncurry fun (a : ℝ) (b : ℝ) => F a b * G (y - a) (x - b))
      ((volume.restrict (Icc (0 : ℝ) y)).prod (volume.restrict (Icc (0 : ℝ) x))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2 * G (y - p.1) (x - p.2)) :=
      (hF.comp (continuous_fst.prodMk continuous_snd)).mul
        (hG.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact integral_integral_swap hint_unc

theorem probe2Line1R_symm {b e ep : ℝ → ℝ}
    (hb : Continuous b) (hep : Continuous ep) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    probe2Line1R b e ep y x = probe2Line1R b e ep x y := by
  unfold probe2Line1R
  have h1 : conv1DxR e (probe1KernelR b) y x = conv1DyR e (probe1KernelR b) x y := by
    unfold conv1DxR conv1DyR
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases h : 0 ≤ y - a ∧ 0 ≤ x
    · have h' : 0 ≤ x ∧ 0 ≤ y - a := ⟨h.2, h.1⟩
      rw [ite_pos_kc h, ite_pos_kc h', probe1KernelR_symm]
    · have h' : ¬(0 ≤ x ∧ 0 ≤ y - a) := fun hc => h ⟨hc.2, hc.1⟩
      rw [ite_neg_kc h, ite_neg_kc h']
  have h2 : conv1DyR e (probe1KernelR b) y x = conv1DxR e (probe1KernelR b) x y := by
    unfold conv1DxR conv1DyR
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases h : 0 ≤ y ∧ 0 ≤ x - a
    · have h' : 0 ≤ x - a ∧ 0 ≤ y := ⟨h.2, h.1⟩
      rw [ite_pos_kc h, ite_pos_kc h', probe1KernelR_symm]
    · have h' : ¬(0 ≤ x - a ∧ 0 ≤ y) := fun hc => h ⟨hc.2, hc.1⟩
      rw [ite_neg_kc h, ite_neg_kc h']
  have hF_cont : Continuous (Function.uncurry (sumArg2DR ep)) :=
    hep.comp (continuous_fst.add continuous_snd)
  have hG_cont : Continuous (Function.uncurry (probe1KernelR b)) := by
    have : Function.uncurry (probe1KernelR b) =
        fun p : ℝ × ℝ => (1 / 2 : ℝ) * b |p.1 - p.2| + (1 / 2 : ℝ) * b (p.1 + p.2) := rfl
    rw [this]; fun_prop
  have h3 := conv2DR_swap_eq hF_cont hG_cont hx hy
  have hFs : (fun a b0 => sumArg2DR ep b0 a) = sumArg2DR ep := by
    ext a b0; unfold sumArg2DR; rw [add_comm]
  have hGs : (fun a b0 => probe1KernelR b b0 a) = probe1KernelR b := by
    ext a b0; exact probe1KernelR_symm b a b0
  rw [hFs, hGs] at h3
  rw [h1, h2, h3]; ring

theorem probe2Line2R_trunc_symm {bp ep : ℝ → ℝ}
    (_hbp : Continuous bp) (_hep : Continuous ep) (cMax : ℝ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    probe2Line2R_trunc cMax bp ep y x = probe2Line2R_trunc cMax bp ep x y := by
  unfold probe2Line2R_trunc
  have hzero_q : ∀ z : ℝ, corrMinConv1DR cMax bp ep z 0 = 0 := by
    intro z
    unfold corrMinConv1DR
    have h0 : ∀ r : ℝ, conv1DR (shift1DR bp r) (shift1DR ep r) 0 = 0 := by
      intro r
      unfold conv1DR
      have hae : (fun a : ℝ => (if 0 ≤ a then shift1DR bp r a else 0) *
          (if 0 ≤ 0 - a then shift1DR ep r (0 - a) else 0)) =ᵐ[volume] 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with a ha
        have hne : a ≠ 0 := ha
        by_cases ha0 : 0 ≤ a
        · have hneg : ¬(0 ≤ 0 - a) := by
            have : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hne)
            linarith
          rw [ite_neg_kc hneg, mul_zero]; rfl
        · rw [ite_neg_kc ha0, zero_mul]; rfl
      exact integral_eq_zero_of_ae hae
    simp [h0]
  have h1 : (if 0 ≤ x ∧ 0 ≤ y - x then corrMinConv1DR cMax bp ep x (y - x) else 0) +
      (if 0 ≤ y ∧ 0 < x - y then corrMinConv1DR cMax bp ep y (x - y) else 0) =
      (if 0 ≤ y ∧ 0 ≤ x - y then corrMinConv1DR cMax bp ep y (x - y) else 0) +
      (if 0 ≤ x ∧ 0 < y - x then corrMinConv1DR cMax bp ep x (y - x) else 0) := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · simp [hx, hy, show 0 ≤ y - x by linarith, show 0 < y - x by linarith,
        show ¬(0 < x - y) by linarith, show ¬(0 ≤ x - y) by linarith]
    · simp [hx, sub_self, hzero_q]
    · simp [hx, hy, show 0 ≤ x - y by linarith, show 0 < x - y by linarith,
        show ¬(0 < y - x) by linarith, show ¬(0 ≤ y - x) by linarith]
  have h2 : (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ y - z ∧ 0 ≤ x - z then
        corrMinSymTensorR cMax bp ep z (y - z) (x - z) else 0) =
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
        corrMinSymTensorR cMax bp ep z (x - z) (y - z) else 0) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    have hiff : (0 ≤ z ∧ 0 ≤ y - z ∧ 0 ≤ x - z) ↔ (0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z) := by tauto
    by_cases hz : 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z
    · rw [ite_pos_kc (hiff.mpr hz), ite_pos_kc hz]
      unfold corrMinSymTensorR
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      ring
    · rw [ite_neg_kc (fun h => hz (hiff.mp h)), ite_neg_kc hz]
  rw [h1, h2]

theorem probe2Line3R_trunc_self_symm {b bp : ℝ → ℝ}
    (hb : Continuous b) (hbp : Continuous bp) (cMax : ℝ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    probe2Line3R_trunc cMax b bp b bp y x = probe2Line3R_trunc cMax b bp b bp x y := by
  unfold probe2Line3R_trunc
  have hzero_q : ∀ (u v : ℝ → ℝ) (z : ℝ), corrTailConv1DR cMax u v z 0 = 0 := by
    intro u v z
    unfold corrTailConv1DR
    have h0 : ∀ r : ℝ, conv1DR (shift1DR u r) (shift1DR v r) 0 = 0 := by
      intro r
      unfold conv1DR
      have hae : (fun a : ℝ => (if 0 ≤ a then shift1DR u r a else 0) *
          (if 0 ≤ 0 - a then shift1DR v r (0 - a) else 0)) =ᵐ[volume] 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with a ha
        have hne : a ≠ 0 := ha
        by_cases ha0 : 0 ≤ a
        · have hneg : ¬(0 ≤ 0 - a) := by
            have : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hne)
            linarith
          rw [ite_neg_kc hneg, mul_zero]; rfl
        · rw [ite_neg_kc ha0, zero_mul]; rfl
      exact integral_eq_zero_of_ae hae
    simp [h0]
  have hcomm_tail : ∀ z q : ℝ, 0 ≤ q →
      corrTailConv1DR cMax bp b z q = corrTailConv1DR cMax b bp z q := by
    intro z q hq
    unfold corrTailConv1DR
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    by_cases hzr : z < r
    · simp only [hzr, ↓reduceIte]
      exact conv1DR_comm_cont (hbp.comp (by fun_prop)) (hb.comp (by fun_prop)) hq
    · simp [hzr]
  have h1 : (1 / 2 : ℝ) * (if 0 ≤ x ∧ 0 ≤ y - x then corrTailConv1DR cMax bp b x (y - x) else 0) +
      (1 / 2 : ℝ) * (if 0 ≤ y ∧ 0 < x - y then corrTailConv1DR cMax b bp y (x - y) else 0) =
      (1 / 2 : ℝ) * (if 0 ≤ y ∧ 0 ≤ x - y then corrTailConv1DR cMax bp b y (x - y) else 0) +
      (1 / 2 : ℝ) * (if 0 ≤ x ∧ 0 < y - x then corrTailConv1DR cMax b bp x (y - x) else 0) := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hq : 0 ≤ y - x := by linarith
      simp [hx, hy, hq, show 0 < y - x by linarith,
        show ¬(0 < x - y) by linarith, show ¬(0 ≤ x - y) by linarith, hcomm_tail x (y - x) hq]
    · simp [hx, sub_self, hzero_q]
    · have hq : 0 ≤ x - y := by linarith
      simp [hx, hy, hq, show 0 < x - y by linarith,
        show ¬(0 < y - x) by linarith, show ¬(0 ≤ y - x) by linarith, hcomm_tail y (x - y) hq]
  have h2 : (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ y - z ∧ 0 ≤ x - z then
        corrTailH2dR cMax b bp b bp z (y - z) (x - z) else 0) =
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then
        corrTailH2dR cMax b bp b bp z (x - z) (y - z) else 0) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    have hiff : (0 ≤ z ∧ 0 ≤ y - z ∧ 0 ≤ x - z) ↔ (0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z) := by tauto
    by_cases hz : 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z
    · rw [ite_pos_kc (hiff.mpr hz), ite_pos_kc hz]
      unfold corrTailH2dR
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      simp only [probe2H2dR_self]
      by_cases hzr : z < r
      · simp [hzr, shift1DR]; ring
      · simp [hzr]
    · rw [ite_neg_kc (fun h => hz (hiff.mp h)), ite_neg_kc hz]
  rw [h1, h2]

private lemma corr1DxR_shift_ivl (u v : ℝ → ℝ) (r q1 q2 : ℝ) (_hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    conv1DxR (shift1DR u r) (sumArg2DR (shift1DR v r)) q1 q2 =
      ∫ a in (0 : ℝ)..q1, u (r + a) * v (r + q1 + q2 - a) := by
  unfold conv1DxR sumArg2DR shift1DR
  have h1 : (∫ a : ℝ, (if 0 ≤ a then u (r + a) else 0) *
      (if 0 ≤ q1 - a ∧ 0 ≤ q2 then v (r + (q1 - a + q2)) else 0)) =
      ∫ a in Icc (0 : ℝ) q1, u (r + a) * v (r + q1 + q2 - a) := by
    rw [← integral_ite_Icc_kc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases ha : 0 ≤ a ∧ a ≤ q1
    · rw [ite_pos_kc ha.1, ite_pos_kc ⟨by linarith [ha.2], hq2⟩, ite_pos_kc ha]
      ring_nf
    · rw [ite_neg_kc ha]
      by_cases ha0 : 0 ≤ a
      · have hnot : ¬(0 ≤ q1 - a ∧ 0 ≤ q2) := fun h => ha ⟨ha0, by linarith [h.1]⟩
        rw [ite_neg_kc hnot, mul_zero]
      · rw [ite_neg_kc ha0, zero_mul]
  rw [h1, setIntegral_Icc_eq_ivl _hq1]

private lemma corr1DyR_shift_ivl (u v : ℝ → ℝ) (r q1 q2 : ℝ) (hq1 : 0 ≤ q1) (_hq2 : 0 ≤ q2) :
    conv1DyR (shift1DR u r) (sumArg2DR (shift1DR v r)) q1 q2 =
      ∫ b0 in (0 : ℝ)..q2, u (r + b0) * v (r + q1 + q2 - b0) := by
  unfold conv1DyR sumArg2DR shift1DR
  have h1 : (∫ b0 : ℝ, (if 0 ≤ b0 then u (r + b0) else 0) *
      (if 0 ≤ q1 ∧ 0 ≤ q2 - b0 then v (r + (q1 + (q2 - b0))) else 0)) =
      ∫ b0 in Icc (0 : ℝ) q2, u (r + b0) * v (r + q1 + q2 - b0) := by
    rw [← integral_ite_Icc_kc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b0 => ?_)
    dsimp only
    by_cases hb : 0 ≤ b0 ∧ b0 ≤ q2
    · rw [ite_pos_kc hb.1, ite_pos_kc ⟨hq1, by linarith [hb.2]⟩, ite_pos_kc hb]
      ring_nf
    · rw [ite_neg_kc hb]
      by_cases hb0 : 0 ≤ b0
      · have hnot : ¬(0 ≤ q1 ∧ 0 ≤ q2 - b0) := fun h => hb ⟨hb0, by linarith [h.2]⟩
        rw [ite_neg_kc hnot, mul_zero]
      · rw [ite_neg_kc hb0, zero_mul]
  rw [h1, setIntegral_Icc_eq_ivl _hq2]

theorem probe2Line3R_trunc_symm_comm {b bp e ep : ℝ → ℝ}
    (hb : Continuous b) (hbp : Continuous bp) (he : Continuous e) (hep : Continuous ep)
    {cMax : ℝ} (hcMax : 0 ≤ cMax) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    probe2Line3R_trunc cMax b bp e ep y x + probe2Line3R_trunc cMax e ep b bp y x =
      probe2Line3R_trunc cMax b bp e ep x y + probe2Line3R_trunc cMax e ep b bp x y := by
  have hzero_q : ∀ (u v : ℝ → ℝ) (z : ℝ), corrTailConv1DR cMax u v z 0 = 0 := by
    intro u v z
    unfold corrTailConv1DR
    have h0 : ∀ r : ℝ, conv1DR (shift1DR u r) (shift1DR v r) 0 = 0 := by
      intro r
      unfold conv1DR
      have hae : (fun a : ℝ => (if 0 ≤ a then shift1DR u r a else 0) *
          (if 0 ≤ 0 - a then shift1DR v r (0 - a) else 0)) =ᵐ[volume] 0 := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with a ha
        have hne : a ≠ 0 := ha
        by_cases ha0 : 0 ≤ a
        · have hneg : ¬(0 ≤ 0 - a) := by
            have : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hne)
            linarith
          rw [ite_neg_kc hneg, mul_zero]; rfl
        · rw [ite_neg_kc ha0, zero_mul]; rfl
      exact integral_eq_zero_of_ae hae
    simp [h0]
  have hcomm_tail : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v → ∀ z q : ℝ, 0 ≤ q →
      corrTailConv1DR cMax u v z q = corrTailConv1DR cMax v u z q := by
    intro u v hu hv z q hq
    unfold corrTailConv1DR
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    by_cases hzr : z < r
    · simp only [hzr, ↓reduceIte]
      exact conv1DR_comm_cont (hu.comp (by fun_prop)) (hv.comp (by fun_prop)) hq
    · simp [hzr]
  have hint_z : ∀ (u1 u2 u3 u4 : ℝ → ℝ), Continuous u1 → Continuous u2 → Continuous u3 → Continuous u4 →
      ∀ (a b0 : ℝ), 0 ≤ a → 0 ≤ b0 →
      Integrable (fun z : ℝ => if 0 ≤ z ∧ 0 ≤ a - z ∧ 0 ≤ b0 - z then
        corrTailH2dR cMax u1 u2 u3 u4 z (a - z) (b0 - z) else 0) volume := by
    intro u1 u2 u3 u4 hu1 hu2 hu3 hu4 a b0 _ _
    have hiff_eq : (fun z : ℝ => if 0 ≤ z ∧ 0 ≤ a - z ∧ 0 ≤ b0 - z then
        corrTailH2dR cMax u1 u2 u3 u4 z (a - z) (b0 - z) else 0) =
      Set.indicator (Icc 0 (min a b0)) (fun z => corrTailH2dR cMax u1 u2 u3 u4 z (a - z) (b0 - z)) := by
      ext z
      have hiff : (0 ≤ z ∧ 0 ≤ a - z ∧ 0 ≤ b0 - z) ↔ z ∈ Icc 0 (min a b0) := by
        simp only [Set.mem_Icc, le_min_iff]; constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
      by_cases h : z ∈ Icc 0 (min a b0)
      · rw [ite_pos_kc (hiff.mpr h), Set.indicator_of_mem h]
      · rw [ite_neg_kc (mt hiff.mp h), Set.indicator_of_notMem h]
    rw [hiff_eq, integrable_indicator_iff measurableSet_Icc]
    have hEqOn : Set.EqOn (fun z => corrTailH2dR cMax u1 u2 u3 u4 z (a - z) (b0 - z))
        (fun z => ∫ r in (min z cMax)..cMax,
          (-(1 / 2 : ℝ) * (u3 (r + (a - z)) * u2 (r + (b0 - z)) + u4 (r + (a - z)) * u1 (r + (b0 - z))) +
           (1 / 4 : ℝ) * ((∫ t in (0 : ℝ)..(a - z), u2 (r + t) * u4 (r + (a - z) + (b0 - z) - t)) -
                          (∫ t in (0 : ℝ)..(a - z), u4 (r + t) * u2 (r + (a - z) + (b0 - z) - t))) +
           (1 / 4 : ℝ) * ((∫ t in (0 : ℝ)..(b0 - z), u4 (r + t) * u2 (r + (a - z) + (b0 - z) - t)) -
                          (∫ t in (0 : ℝ)..(b0 - z), u2 (r + t) * u4 (r + (a - z) + (b0 - z) - t)))))
        (Icc 0 (min a b0)) := by
      intro z hz
      dsimp only
      have haz : 0 ≤ a - z := by linarith [le_min_iff.mp hz.2 |>.1]
      have hbz : 0 ≤ b0 - z := by linarith [le_min_iff.mp hz.2 |>.2]
      unfold corrTailH2dR
      rw [intervalIntegral.integral_of_le (min_le_right z cMax),
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      by_cases hrc : r ≤ cMax
      · by_cases hzr : z < r
        · have hr0 : 0 < r := lt_of_le_of_lt hz.1 hzr
          have hm : min z cMax < r := lt_of_le_of_lt (min_le_left z cMax) hzr
          simp only [Set.indicator, Set.mem_Ioc, hr0, hrc, hzr, hm, and_self, ↓reduceIte]
          unfold probe2H2dR
          rw [corr1DxR_shift_ivl u2 u4 r (a - z) (b0 - z) haz hbz,
            corr1DxR_shift_ivl u4 u2 r (a - z) (b0 - z) haz hbz,
            corr1DyR_shift_ivl u4 u2 r (a - z) (b0 - z) haz hbz,
            corr1DyR_shift_ivl u2 u4 r (a - z) (b0 - z) haz hbz]
          dsimp [shift1DR]
        · have hnot : ¬(min z cMax < r) := by
            intro h
            rcases min_cases z cMax with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1] at h; exact hzr h
            · rw [h1] at h; linarith
          simp [Set.indicator, Set.mem_Ioc, hrc, hzr, hnot]
      · simp [Set.indicator, Set.mem_Ioc, hrc]
    have _ := hcMax
    refine IntegrableOn.congr_fun ?_ hEqOn.symm measurableSet_Icc
    refine Continuous.integrableOn_Icc ?_
    let Jr : ℝ → ℝ → ℝ := fun z r =>
      -(1 / 2 : ℝ) * (u3 (r + (a - z)) * u2 (r + (b0 - z)) + u4 (r + (a - z)) * u1 (r + (b0 - z))) +
      (1 / 4 : ℝ) * ((a - z) * (∫ t in (0 : ℝ)..1, u2 (r + (a - z) * t) * u4 (r + (a - z) + (b0 - z) - (a - z) * t)) -
                     (a - z) * (∫ t in (0 : ℝ)..1, u4 (r + (a - z) * t) * u2 (r + (a - z) + (b0 - z) - (a - z) * t))) +
      (1 / 4 : ℝ) * ((b0 - z) * (∫ t in (0 : ℝ)..1, u4 (r + (b0 - z) * t) * u2 (r + (a - z) + (b0 - z) - (b0 - z) * t)) -
                     (b0 - z) * (∫ t in (0 : ℝ)..1, u2 (r + (b0 - z) * t) * u4 (r + (a - z) + (b0 - z) - (b0 - z) * t)))
    have hJr_cont : Continuous (Function.uncurry Jr) := by
      have hscale_cont : ∀ (va vb : ℝ → ℝ), Continuous va → Continuous vb →
          Continuous (fun p : ℝ × ℝ =>
            ∫ t in (0 : ℝ)..1, va (p.2 + (a - p.1) * t) * vb (p.2 + (a - p.1) + (b0 - p.1) - (a - p.1) * t)) :=
        fun va vb _ _ => cont_ivl_fixed (by
          have : Function.uncurry (fun (p : ℝ × ℝ) (t : ℝ) =>
              va (p.2 + (a - p.1) * t) * vb (p.2 + (a - p.1) + (b0 - p.1) - (a - p.1) * t)) =
            fun w : (ℝ × ℝ) × ℝ =>
              va (w.1.2 + (a - w.1.1) * w.2) * vb (w.1.2 + (a - w.1.1) + (b0 - w.1.1) - (a - w.1.1) * w.2) := rfl
          rw [this]; fun_prop) 0 1
      have hscale_cont_y : ∀ (va vb : ℝ → ℝ), Continuous va → Continuous vb →
          Continuous (fun p : ℝ × ℝ =>
            ∫ t in (0 : ℝ)..1, va (p.2 + (b0 - p.1) * t) * vb (p.2 + (a - p.1) + (b0 - p.1) - (b0 - p.1) * t)) :=
        fun va vb _ _ => cont_ivl_fixed (by
          have : Function.uncurry (fun (p : ℝ × ℝ) (t : ℝ) =>
              va (p.2 + (b0 - p.1) * t) * vb (p.2 + (a - p.1) + (b0 - p.1) - (b0 - p.1) * t)) =
            fun w : (ℝ × ℝ) × ℝ =>
              va (w.1.2 + (b0 - w.1.1) * w.2) * vb (w.1.2 + (a - w.1.1) + (b0 - w.1.1) - (b0 - w.1.1) * w.2) := rfl
          rw [this]; fun_prop) 0 1
      have _ := hscale_cont u2 u4 hu2 hu4
      have _ := hscale_cont u4 u2 hu4 hu2
      have _ := hscale_cont_y u4 u2 hu4 hu2
      have _ := hscale_cont_y u2 u4 hu2 hu4
      have : Function.uncurry Jr = fun p : ℝ × ℝ =>
          -(1 / 2 : ℝ) * (u3 (p.2 + (a - p.1)) * u2 (p.2 + (b0 - p.1)) + u4 (p.2 + (a - p.1)) * u1 (p.2 + (b0 - p.1))) +
          (1 / 4 : ℝ) * ((a - p.1) * (∫ t in (0 : ℝ)..1, u2 (p.2 + (a - p.1) * t) * u4 (p.2 + (a - p.1) + (b0 - p.1) - (a - p.1) * t)) -
                         (a - p.1) * (∫ t in (0 : ℝ)..1, u4 (p.2 + (a - p.1) * t) * u2 (p.2 + (a - p.1) + (b0 - p.1) - (a - p.1) * t))) +
          (1 / 4 : ℝ) * ((b0 - p.1) * (∫ t in (0 : ℝ)..1, u4 (p.2 + (b0 - p.1) * t) * u2 (p.2 + (a - p.1) + (b0 - p.1) - (b0 - p.1) * t)) -
                         (b0 - p.1) * (∫ t in (0 : ℝ)..1, u2 (p.2 + (b0 - p.1) * t) * u4 (p.2 + (a - p.1) + (b0 - p.1) - (b0 - p.1) * t))) := rfl
      rw [this]; fun_prop
    have h_eq_Jr : ∀ z r : ℝ,
        (-(1 / 2 : ℝ) * (u3 (r + (a - z)) * u2 (r + (b0 - z)) + u4 (r + (a - z)) * u1 (r + (b0 - z))) +
         (1 / 4 : ℝ) * ((∫ t in (0 : ℝ)..(a - z), u2 (r + t) * u4 (r + (a - z) + (b0 - z) - t)) -
                        (∫ t in (0 : ℝ)..(a - z), u4 (r + t) * u2 (r + (a - z) + (b0 - z) - t))) +
         (1 / 4 : ℝ) * ((∫ t in (0 : ℝ)..(b0 - z), u4 (r + t) * u2 (r + (a - z) + (b0 - z) - t)) -
                        (∫ t in (0 : ℝ)..(b0 - z), u2 (r + t) * u4 (r + (a - z) + (b0 - z) - t)))) = Jr z r := by
      intro z r
      dsimp only [Jr]
      rw [ivl_scale_zero_one _ (a - z), ivl_scale_zero_one _ (a - z),
        ivl_scale_zero_one _ (b0 - z), ivl_scale_zero_one _ (b0 - z)]
    simp_rw [h_eq_Jr]
    have h_res : (fun z : ℝ => ∫ r in (min z cMax)..cMax, Jr z r) =
        fun z : ℝ => (cMax - min z cMax) * ∫ t in (0 : ℝ)..1, Jr z (min z cMax + (cMax - min z cMax) * t) := by
      ext z
      exact ivl_scale_add (Jr z) (min z cMax) cMax
    rw [h_res]
    refine (continuous_const.sub (continuous_id.min continuous_const)).mul (cont_ivl_fixed ?_ 0 1)
    exact hJr_cont.comp (show Continuous (fun p : ℝ × ℝ =>
      (p.1, min p.1 cMax + (cMax - min p.1 cMax) * p.2)) by fun_prop)
  unfold probe2Line3R_trunc
  have h1 :
      ((1 / 2 : ℝ) * (if 0 ≤ x ∧ 0 ≤ y - x then corrTailConv1DR cMax bp e x (y - x) else 0) +
       (1 / 2 : ℝ) * (if 0 ≤ y ∧ 0 < x - y then corrTailConv1DR cMax b ep y (x - y) else 0)) +
      ((1 / 2 : ℝ) * (if 0 ≤ x ∧ 0 ≤ y - x then corrTailConv1DR cMax ep b x (y - x) else 0) +
       (1 / 2 : ℝ) * (if 0 ≤ y ∧ 0 < x - y then corrTailConv1DR cMax e bp y (x - y) else 0)) =
      ((1 / 2 : ℝ) * (if 0 ≤ y ∧ 0 ≤ x - y then corrTailConv1DR cMax bp e y (x - y) else 0) +
       (1 / 2 : ℝ) * (if 0 ≤ x ∧ 0 < y - x then corrTailConv1DR cMax b ep x (y - x) else 0)) +
      ((1 / 2 : ℝ) * (if 0 ≤ y ∧ 0 ≤ x - y then corrTailConv1DR cMax ep b y (x - y) else 0) +
       (1 / 2 : ℝ) * (if 0 ≤ x ∧ 0 < y - x then corrTailConv1DR cMax e bp x (y - x) else 0)) := by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hq : 0 ≤ y - x := by linarith
      simp [hx, hy, hq, show 0 < y - x by linarith,
        show ¬(0 < x - y) by linarith, show ¬(0 ≤ x - y) by linarith,
        hcomm_tail bp e hbp he x (y - x) hq, hcomm_tail ep b hep hb x (y - x) hq]
      ring
    · simp [hx, sub_self, hzero_q]
    · have hq : 0 ≤ x - y := by linarith
      simp [hx, hy, hq, show 0 < x - y by linarith,
        show ¬(0 < y - x) by linarith, show ¬(0 ≤ y - x) by linarith,
        hcomm_tail bp e hbp he y (x - y) hq, hcomm_tail ep b hep hb y (x - y) hq]
      ring
  have h2 :
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ y - z ∧ 0 ≤ x - z then corrTailH2dR cMax b bp e ep z (y - z) (x - z) else 0) +
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ y - z ∧ 0 ≤ x - z then corrTailH2dR cMax e ep b bp z (y - z) (x - z) else 0) =
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then corrTailH2dR cMax b bp e ep z (x - z) (y - z) else 0) +
      (∫ z : ℝ, if 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z then corrTailH2dR cMax e ep b bp z (x - z) (y - z) else 0) := by
    rw [← integral_add (hint_z b bp e ep hb hbp he hep y x hy hx)
          (hint_z e ep b bp he hep hb hbp y x hy hx),
        ← integral_add (hint_z b bp e ep hb hbp he hep x y hx hy)
          (hint_z e ep b bp he hep hb hbp x y hx hy)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    have hiff : (0 ≤ z ∧ 0 ≤ y - z ∧ 0 ≤ x - z) ↔ (0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z) := by tauto
    by_cases hz : 0 ≤ z ∧ 0 ≤ x - z ∧ 0 ≤ y - z
    · rw [ite_pos_kc (hiff.mpr hz), ite_pos_kc (hiff.mpr hz), ite_pos_kc hz, ite_pos_kc hz]
      unfold corrTailH2dR
      have hi1 : ∀ (u1 u2 u3 u4 : ℝ → ℝ), Continuous u1 → Continuous u2 → Continuous u3 → Continuous u4 →
          ∀ q1 q2 : ℝ, 0 ≤ q1 → 0 ≤ q2 →
          IntegrableOn (fun r => if z < r then
            probe2H2dR (shift1DR u1 r) (shift1DR u2 r) (shift1DR u3 r) (shift1DR u4 r) q1 q2 else 0)
            (Ioc (0 : ℝ) cMax) := by
        intro u1 u2 u3 u4 hu1 hu2 hu3 hu4 q1 q2 hq1 hq2
        have hc : Continuous (fun r =>
            probe2H2dR (shift1DR u1 r) (shift1DR u2 r) (shift1DR u3 r) (shift1DR u4 r) q1 q2) := by
          unfold probe2H2dR
          simp_rw [corr1DxR_shift_ivl _ _ _ q1 q2 hq1 hq2, corr1DyR_shift_ivl _ _ _ q1 q2 hq1 hq2]
          simp only [shift1DR]
          have cc1 := cont_ivl_fixed (G := fun r a => u2 (r + a) * u4 (r + q1 + q2 - a)) (by
            have : Function.uncurry (fun r a : ℝ => u2 (r + a) * u4 (r + q1 + q2 - a)) =
              fun p : ℝ × ℝ => u2 (p.1 + p.2) * u4 (p.1 + q1 + q2 - p.2) := rfl
            rw [this]; fun_prop) 0 q1
          have cc2 := cont_ivl_fixed (G := fun r a => u4 (r + a) * u2 (r + q1 + q2 - a)) (by
            have : Function.uncurry (fun r a : ℝ => u4 (r + a) * u2 (r + q1 + q2 - a)) =
              fun p : ℝ × ℝ => u4 (p.1 + p.2) * u2 (p.1 + q1 + q2 - p.2) := rfl
            rw [this]; fun_prop) 0 q1
          have cc3 := cont_ivl_fixed (G := fun r a => u4 (r + a) * u2 (r + q1 + q2 - a)) (by
            have : Function.uncurry (fun r a : ℝ => u4 (r + a) * u2 (r + q1 + q2 - a)) =
              fun p : ℝ × ℝ => u4 (p.1 + p.2) * u2 (p.1 + q1 + q2 - p.2) := rfl
            rw [this]; fun_prop) 0 q2
          have cc4 := cont_ivl_fixed (G := fun r a => u2 (r + a) * u4 (r + q1 + q2 - a)) (by
            have : Function.uncurry (fun r a : ℝ => u2 (r + a) * u4 (r + q1 + q2 - a)) =
              fun p : ℝ × ℝ => u2 (p.1 + p.2) * u4 (p.1 + q1 + q2 - p.2) := rfl
            rw [this]; fun_prop) 0 q2
          fun_prop
        exact (hc.integrableOn_Ioc.indicator (measurableSet_Ioi (a := z))).congr_fun
          (fun r _ => by by_cases h : z < r <;> simp [Set.indicator, Set.mem_Ioi, h]) measurableSet_Ioc
      rw [← integral_add (hi1 b bp e ep hb hbp he hep (y - z) (x - z) hz.2.2 hz.2.1)
            (hi1 e ep b bp he hep hb hbp (y - z) (x - z) hz.2.2 hz.2.1),
          ← integral_add (hi1 b bp e ep hb hbp he hep (x - z) (y - z) hz.2.1 hz.2.2)
            (hi1 e ep b bp he hep hb hbp (x - z) (y - z) hz.2.1 hz.2.2)]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      by_cases hzr : z < r
      · rw [ite_pos_kc hzr, ite_pos_kc hzr, ite_pos_kc hzr, ite_pos_kc hzr,
          probe2H2dR_symm_add, probe2H2dR_symm_add]
        simp only [shift1DR]; ring
      · simp [hzr]
    · rw [ite_neg_kc (fun h => hz (hiff.mp h)), ite_neg_kc (fun h => hz (hiff.mp h)),
        ite_neg_kc hz, ite_neg_kc hz]
  linarith

lemma probe2G2dR_swap_eq {b bp e ep : ℝ → ℝ}
    (_hb : Continuous b) (hbp : Continuous bp) (_he : Continuous e) (hep : Continuous ep)
    {q1 q2 : ℝ} (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) :
    probe2G2dR b bp e ep q2 q1 = probe2G2dR e ep b bp q1 q2 := by
  unfold probe2G2dR
  have h1 : conv1DxR e (sumArg2DR bp) q2 q1 = conv1DyR e (sumArg2DR bp) q1 q2 := by
    unfold conv1DxR conv1DyR sumArg2DR
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases h : 0 ≤ q2 - a ∧ 0 ≤ q1
    · have h' : 0 ≤ q1 ∧ 0 ≤ q2 - a := ⟨h.2, h.1⟩
      rw [ite_pos_kc h, ite_pos_kc h', add_comm (q2 - a) q1]
    · have h' : ¬(0 ≤ q1 ∧ 0 ≤ q2 - a) := fun hc => h ⟨hc.2, hc.1⟩
      rw [ite_neg_kc h, ite_neg_kc h']
  have h2 : conv1DyR b (sumArg2DR ep) q2 q1 = conv1DxR b (sumArg2DR ep) q1 q2 := by
    unfold conv1DxR conv1DyR sumArg2DR
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases h : 0 ≤ q2 ∧ 0 ≤ q1 - a
    · have h' : 0 ≤ q1 - a ∧ 0 ≤ q2 := ⟨h.2, h.1⟩
      rw [ite_pos_kc h, ite_pos_kc h', add_comm q2 (q1 - a)]
    · have h' : ¬(0 ≤ q1 - a ∧ 0 ≤ q2) := fun hc => h ⟨hc.2, hc.1⟩
      rw [ite_neg_kc h, ite_neg_kc h']
  have hF : Continuous (Function.uncurry (sumArg2DR bp)) :=
    hbp.comp (continuous_fst.add continuous_snd)
  have hG : Continuous (Function.uncurry (sumArg2DR ep)) :=
    hep.comp (continuous_fst.add continuous_snd)
  have h3 := conv2DR_swap_eq hF hG hq1 hq2
  have hFs : (fun a b0 => sumArg2DR bp b0 a) = sumArg2DR bp := by
    ext a b0; unfold sumArg2DR; rw [add_comm]
  have hGs : (fun a b0 => sumArg2DR ep b0 a) = sumArg2DR ep := by
    ext a b0; unfold sumArg2DR; rw [add_comm]
  rw [hFs, hGs] at h3
  -- And `conv2DR U V q1 q2 = conv2DR V U q1 q2` via `(a, b0) ↦ (q1 - a, q2 - b0)` (`double_integral_sum_arg`!):
  have hbox : ∀ (U V : ℝ → ℝ),
      conv2DR (sumArg2DR U) (sumArg2DR V) q1 q2 =
      ∫ a in Icc (0 : ℝ) q1, ∫ b0 in Icc (0 : ℝ) q2, U (a + b0) * V (q1 + q2 - (a + b0)) := by
    intro U V
    unfold conv2DR sumArg2DR
    rw [← integral_ite_Icc_kc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases ha : 0 ≤ a ∧ a ≤ q1
    · rw [ite_pos_kc ha, ← integral_ite_Icc_kc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun b0 => ?_)
      dsimp only
      by_cases hb : 0 ≤ b0 ∧ b0 ≤ q2
      · rw [ite_pos_kc ⟨ha.1, hb.1⟩, ite_pos_kc ⟨by linarith [ha.2], by linarith [hb.2]⟩, ite_pos_kc hb]
        ring_nf
      · rw [ite_neg_kc hb]
        by_cases hb0 : 0 ≤ b0
        · have hvb : ¬(0 ≤ q1 - a ∧ 0 ≤ q2 - b0) := fun h => hb ⟨hb0, by linarith [h.2]⟩
          rw [ite_neg_kc hvb, mul_zero]
        · have hab0 : ¬(0 ≤ a ∧ 0 ≤ b0) := fun h => hb0 h.2
          rw [ite_neg_kc hab0, zero_mul]
    · rw [ite_neg_kc ha]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun b0 => ?_)).trans (integral_zero ℝ ℝ)
      by_cases h1 : 0 ≤ a ∧ 0 ≤ b0
      · have h2 : ¬(0 ≤ q1 - a ∧ 0 ≤ q2 - b0) := fun h => ha ⟨h1.1, by linarith [h.1]⟩
        rw [ite_neg_kc h2, mul_zero]
      · rw [ite_neg_kc h1, zero_mul]
  have h3_comm : conv2DR (sumArg2DR bp) (sumArg2DR ep) q1 q2 =
      conv2DR (sumArg2DR ep) (sumArg2DR bp) q1 q2 := by
    rw [hbox bp ep, hbox ep bp,
      double_integral_sum_arg (f := fun w => bp w * ep (q1 + q2 - w)) (by fun_prop) hq1 hq2,
      double_integral_sum_arg (f := fun w => ep w * bp (q1 + q2 - w)) (by fun_prop) hq1 hq2]
    -- Wait: `(q1 - u)` and `(q2 - u)` differ when swapping `u ↦ s - u`?!
    -- Check! For `f(w) = bp(w) * ep(s - w)`, `f(s - w) = ep(w) * bp(s - w)`!
    -- Wait: `∫_0^s (s - u) f(u) - ∫_0^q1 (q1 - u) f(u) - ∫_0^q2 (q2 - u) f(u)` IS `∫_0^s tent(q1, q2, u) f(u) du`,
    -- and `tent(q1, q2, s - u) = tent(q1, q2, u)` because `tent(q1, q2, u) = min(q1, min(q2, min(u, s - u)))`!!
    have htent_eq : ∀ (g : ℝ → ℝ), Continuous g →
        (∫ u in (0 : ℝ)..(q1 + q2), (q1 + q2 - u) * g u) -
        (∫ u in (0 : ℝ)..q1, (q1 - u) * g u) -
        (∫ u in (0 : ℝ)..q2, (q2 - u) * g u) =
        ∫ u in (0 : ℝ)..(q1 + q2), min q1 (min q2 (min u (q1 + q2 - u))) * g u := by
      intro g hg
      have hiA : ∀ p q : ℝ, IntervalIntegrable (fun u => (q1 + q2 - u) * g u) volume p q :=
        fun p q => (by fun_prop : Continuous fun u => (q1 + q2 - u) * g u).intervalIntegrable p q
      have hiB : ∀ p q : ℝ, IntervalIntegrable (fun u => (q1 - u) * g u) volume p q :=
        fun p q => (by fun_prop : Continuous fun u => (q1 - u) * g u).intervalIntegrable p q
      have hiC : ∀ p q : ℝ, IntervalIntegrable (fun u => (q2 - u) * g u) volume p q :=
        fun p q => (by fun_prop : Continuous fun u => (q2 - u) * g u).intervalIntegrable p q
      have hiM : ∀ p q : ℝ, IntervalIntegrable (fun u => min q1 (min q2 (min u (q1 + q2 - u))) * g u) volume p q :=
        fun p q => (by fun_prop : Continuous fun u => min q1 (min q2 (min u (q1 + q2 - u))) * g u).intervalIntegrable p q
      rcases le_total q1 q2 with h12 | h21
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hiA 0 q2) (hiA q2 (q1 + q2)),
          ← intervalIntegral.integral_add_adjacent_intervals (hiA 0 q1) (hiA q1 q2),
          ← intervalIntegral.integral_add_adjacent_intervals (hiC 0 q1) (hiC q1 q2),
          ← intervalIntegral.integral_add_adjacent_intervals (hiM 0 q2) (hiM q2 (q1 + q2)),
          ← intervalIntegral.integral_add_adjacent_intervals (hiM 0 q1) (hiM q1 q2)]
        have p1 : (∫ u in (0 : ℝ)..q1, (q1 + q2 - u) * g u) -
            (∫ u in (0 : ℝ)..q1, (q1 - u) * g u) -
            (∫ u in (0 : ℝ)..q1, (q2 - u) * g u) =
            ∫ u in (0 : ℝ)..q1, min q1 (min q2 (min u (q1 + q2 - u))) * g u := by
          rw [← intervalIntegral.integral_sub (hiA 0 q1) (hiB 0 q1),
            ← intervalIntegral.integral_sub ((hiA 0 q1).sub (hiB 0 q1)) (hiC 0 q1)]
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [uIcc_of_le hq1] at hu
          have hm : min q1 (min q2 (min u (q1 + q2 - u))) = u := by
            have h_in : min u (q1 + q2 - u) = u := min_eq_left (by linarith [hu.2, h12])
            have h_mid : min q2 u = u := min_eq_right (by linarith [hu.2, h12])
            rw [h_in, h_mid, min_eq_right hu.2]
          rw [hm]; ring
        have p2 : (∫ u in q1..q2, (q1 + q2 - u) * g u) -
            (∫ u in q1..q2, (q2 - u) * g u) =
            ∫ u in q1..q2, min q1 (min q2 (min u (q1 + q2 - u))) * g u := by
          rw [← intervalIntegral.integral_sub (hiA q1 q2) (hiC q1 q2)]
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [uIcc_of_le h12] at hu
          have hm : min q1 (min q2 (min u (q1 + q2 - u))) = q1 := by
            rw [min_eq_left]
            exact le_min h12 (le_min hu.1 (by linarith [hu.2]))
          rw [hm]; ring
        have p3 : (∫ u in q2..(q1 + q2), (q1 + q2 - u) * g u) =
            ∫ u in q2..(q1 + q2), min q1 (min q2 (min u (q1 + q2 - u))) * g u := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [uIcc_of_le (by linarith)] at hu
          have hm : min q1 (min q2 (min u (q1 + q2 - u))) = q1 + q2 - u := by
            have h_in : min u (q1 + q2 - u) = q1 + q2 - u := min_eq_right (by linarith [hu.1, h12, hq1])
            have h_mid : min q2 (q1 + q2 - u) = q1 + q2 - u := min_eq_right (by linarith [hu.1, hq1])
            rw [h_in, h_mid, min_eq_right (by linarith [hu.1])]
          rw [hm]
        linarith
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hiA 0 q1) (hiA q1 (q1 + q2)),
          ← intervalIntegral.integral_add_adjacent_intervals (hiA 0 q2) (hiA q2 q1),
          ← intervalIntegral.integral_add_adjacent_intervals (hiB 0 q2) (hiB q2 q1),
          ← intervalIntegral.integral_add_adjacent_intervals (hiM 0 q1) (hiM q1 (q1 + q2)),
          ← intervalIntegral.integral_add_adjacent_intervals (hiM 0 q2) (hiM q2 q1)]
        have p1 : (∫ u in (0 : ℝ)..q2, (q1 + q2 - u) * g u) -
            (∫ u in (0 : ℝ)..q2, (q1 - u) * g u) -
            (∫ u in (0 : ℝ)..q2, (q2 - u) * g u) =
            ∫ u in (0 : ℝ)..q2, min q1 (min q2 (min u (q1 + q2 - u))) * g u := by
          rw [← intervalIntegral.integral_sub (hiA 0 q2) (hiB 0 q2),
            ← intervalIntegral.integral_sub ((hiA 0 q2).sub (hiB 0 q2)) (hiC 0 q2)]
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [uIcc_of_le hq2] at hu
          have hm : min q1 (min q2 (min u (q1 + q2 - u))) = u := by
            have h_in : min u (q1 + q2 - u) = u := min_eq_left (by linarith [hu.2, h21])
            have h_mid : min q2 u = u := min_eq_right hu.2
            rw [h_in, h_mid, min_eq_right (by linarith [hu.2, h21])]
          rw [hm]; ring
        have p2 : (∫ u in q2..q1, (q1 + q2 - u) * g u) -
            (∫ u in q2..q1, (q1 - u) * g u) =
            ∫ u in q2..q1, min q1 (min q2 (min u (q1 + q2 - u))) * g u := by
          rw [← intervalIntegral.integral_sub (hiA q2 q1) (hiB q2 q1)]
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [uIcc_of_le h21] at hu
          have hm : min q1 (min q2 (min u (q1 + q2 - u))) = q2 := by
            rw [min_eq_right (le_trans (min_le_left _ _) h21), min_eq_left]
            exact le_min hu.1 (by linarith [hu.2])
          rw [hm]; ring
        have p3 : (∫ u in q1..(q1 + q2), (q1 + q2 - u) * g u) =
            ∫ u in q1..(q1 + q2), min q1 (min q2 (min u (q1 + q2 - u))) * g u := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [uIcc_of_le (by linarith)] at hu
          have hm : min q1 (min q2 (min u (q1 + q2 - u))) = q1 + q2 - u := by
            have h_in : min u (q1 + q2 - u) = q1 + q2 - u := min_eq_right (by linarith [hu.1, h21, hq2])
            have h_mid : min q2 (q1 + q2 - u) = q1 + q2 - u := min_eq_right (by linarith [hu.1])
            rw [h_in, h_mid, min_eq_right (by linarith [hu.1, h21, hq2])]
          rw [hm]
        linarith
    rw [htent_eq (fun w => bp w * ep (q1 + q2 - w)) (by fun_prop),
      htent_eq (fun w => ep w * bp (q1 + q2 - w)) (by fun_prop)]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u => min q1 (min q2 (min u (q1 + q2 - u))) * (ep u * bp (q1 + q2 - u)))
      (q1 + q2) (a := 0) (b := q1 + q2)
    rw [sub_zero, sub_self] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hmin_symm : min (q1 + q2 - u) (q1 + q2 - (q1 + q2 - u)) = min u (q1 + q2 - u) := by
      have : q1 + q2 - (q1 + q2 - u) = u := by ring
      rw [this, min_comm]
    rw [hmin_symm]
    ring_nf
  rw [h1, h2, h3, h3_comm]; ring

theorem probe2Line4R_trunc_swap {b bp e ep : ℝ → ℝ}
    (hb : Continuous b) (hbp : Continuous bp) (he : Continuous e) (hep : Continuous ep)
    (cMax : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    probe2Line4R_trunc cMax b bp e ep y x = probe2Line4R_trunc cMax e ep b bp x y := by
  unfold probe2Line4R_trunc
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    exact probe2G2dR_swap_eq (hb.comp (by fun_prop)) (hbp.comp (by fun_prop))
      (he.comp (by fun_prop)) (hep.comp (by fun_prop)) hx hy
  · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    have hiff : (0 ≤ y - r ∧ 0 ≤ x - r) ↔ (0 ≤ x - r ∧ 0 ≤ y - r) := by tauto
    by_cases h : 0 ≤ x - r ∧ 0 ≤ y - r
    · rw [ite_pos_kc (hiff.mpr h), ite_pos_kc h]
      exact probe2G2dR_swap_eq (hb.comp (by fun_prop)) (hbp.comp (by fun_prop))
        (he.comp (by fun_prop)) (hep.comp (by fun_prop)) h.1 h.2
    · rw [ite_neg_kc (fun hc => h (hiff.mp hc)), ite_neg_kc h]

theorem probe2KernelR_trunc_self_symm {b bp : ℝ → ℝ}
    (hb : Continuous b) (hbp : Continuous bp) (cMax : ℝ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    probe2KernelR_trunc cMax b bp b bp y x = probe2KernelR_trunc cMax b bp b bp x y := by
  unfold probe2KernelR_trunc
  rw [probe2Line1R_symm hb hbp hx hy,
    probe2Line2R_trunc_symm hbp hbp cMax hx hy,
    probe2Line3R_trunc_self_symm hb hbp cMax hx hy,
    probe2Line4R_trunc_swap hb hbp hb hbp cMax hx hy]

theorem probe2KernelR_trunc_symm_comm {b bp e ep : ℝ → ℝ}
    (hb : Continuous b) (hbp : Continuous bp) (he : Continuous e) (hep : Continuous ep)
    {cMax : ℝ} (hcMax : 0 ≤ cMax) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    probe2KernelR_trunc cMax b bp e ep y x + probe2KernelR_trunc cMax e ep b bp y x =
      probe2KernelR_trunc cMax b bp e ep x y + probe2KernelR_trunc cMax e ep b bp x y := by
  unfold probe2KernelR_trunc
  have h1a := probe2Line1R_symm (e := e) hb hep hx hy
  have h1b := probe2Line1R_symm (e := b) he hbp hx hy
  have h2a := probe2Line2R_trunc_symm hbp hep cMax hx hy
  have h2b := probe2Line2R_trunc_symm hep hbp cMax hx hy
  have h3 := probe2Line3R_trunc_symm_comm hb hbp he hep hcMax hx hy
  have h4a := probe2Line4R_trunc_swap hb hbp he hep cMax hx hy
  have h4b := probe2Line4R_trunc_swap he hep hb hbp cMax hx hy
  linarith

theorem probe2Density_self_symm (P : SmoothTruncProbe) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    probe2Density P P y x = probe2Density P P x y := by
  rw [probe2Density_eq_trunc P P hy hx, probe2Density_eq_trunc P P hx hy]
  exact probe2KernelR_trunc_self_symm (continuous_probe_band P) (continuous_probe_bandDeriv P)
    (min P.cutoff P.cutoff) hx hy

theorem probe2Density_symm_comm (P1 P2 : SmoothTruncProbe) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    probe2Density P1 P2 y x + probe2Density P2 P1 y x =
      probe2Density P1 P2 x y + probe2Density P2 P1 x y := by
  rw [probe2Density_eq_trunc P1 P2 hy hx, probe2Density_eq_trunc P2 P1 hy hx,
    probe2Density_eq_trunc P1 P2 hx hy, probe2Density_eq_trunc P2 P1 hx hy,
    min_comm P2.cutoff P1.cutoff]
  exact probe2KernelR_trunc_symm_comm
    (continuous_probe_band P1) (continuous_probe_bandDeriv P1)
    (continuous_probe_band P2) (continuous_probe_bandDeriv P2)
    (le_min P1.cutoff_pos.le P2.cutoff_pos.le) hx hy

/-! ## Section 2: Concrete `[0, α49]²` Perturbation Theorems for `probeH49` and `probeL49` -/

def bH49_poly : ℝ → ℝ := evalChebScaled 88 LHH49 bandH49_LHH_c
def bpH49_poly : ℝ → ℝ := evalChebScaled 88 LHH49 bandDerivH49_LHH_hi_c
def BH49_poly : ℝ → ℝ := evalChebScaled 88 LHH49 BH49_LHH_c

def bL49_H_poly : ℝ → ℝ := evalChebScaled 88 LHH49 bandL49_LHH_c
def bpL49_H_poly : ℝ → ℝ := evalChebScaled 88 LHH49 bandDerivL49_LHH_hi_c
def BL49_H_poly : ℝ → ℝ := evalChebScaled 88 LHH49 BL49_LHH_c

def bL49_L_poly : ℝ → ℝ := evalChebScaled 88 LLL49 bandL49_LLL_c
def bpL49_L_poly : ℝ → ℝ := evalChebScaled 88 LLL49 bandDerivL49_LLL_hi_c
def BL49_L_poly : ℝ → ℝ := evalChebScaled 88 LLL49 BL49_LLL_c

def eps1_H49 : ℝ :=
  (bandH49_LHH_eps : ℝ) * ((2 : ℝ)⁻¹ ^ 88) + (1 / 2 : ℝ) * ((sep_bH_a_a_eps : ℝ) / (2 : ℝ) ^ 88)

def eps1_L49 : ℝ :=
  (bandL49_LHH_eps : ℝ) * ((2 : ℝ)⁻¹ ^ 88) + (1 / 2 : ℝ) * ((sep_bL_H_a_a_eps : ℝ) / (2 : ℝ) ^ 88)

theorem abs_probe1Density_H49_sub_sep_le {x y : ℝ}
    (hx : x ∈ Icc 0 α49) (hy : y ∈ Icc 0 α49) :
    |probe1Density probeH49 x y -
      ((1 / 2 : ℝ) * bH49_poly |x - y| +
        (1 / 2 : ℝ) * (sep_bH_a_a_uvs.map fun (u, v) =>
          evalChebScaled 44 α49 u x * evalChebScaled 44 α49 v y).sum)| ≤ eps1_H49 := by
  have h1 := abs_probe1Density_sub_le probeH49
    (by unfold α49 LHH49; norm_num : 2 * α49 ≤ LHH49)
    global_bandH49_LHH.1.2 hx hy
  have h2 := bound_sep_bH_a_a hx.1 hx.2 hy.1 hy.2
  unfold probe1KernelR at h1
  dsimp only [bH49_poly, eps1_H49]
  have hsp : ∀ a b c : ℝ, a - ((1 / 2 : ℝ) * b + (1 / 2 : ℝ) * c) =
      (a - ((1 / 2 : ℝ) * b + (1 / 2 : ℝ) * bH49_poly (x + y))) +
      (1 / 2 : ℝ) * (bH49_poly (x + y) - c) := fun _ _ _ => by ring
  rw [hsp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  dsimp only [bH49_poly] at h2 ⊢
  linarith

theorem abs_probe1Density_L49_sub_sep_le {x y : ℝ}
    (hx : x ∈ Icc 0 α49) (hy : y ∈ Icc 0 α49) :
    |probe1Density probeL49 x y -
      ((1 / 2 : ℝ) * bL49_H_poly |x - y| +
        (1 / 2 : ℝ) * (sep_bL_H_a_a_uvs.map fun (u, v) =>
          evalChebScaled 44 α49 u x * evalChebScaled 44 α49 v y).sum)| ≤ eps1_L49 := by
  have h1 := abs_probe1Density_sub_le probeL49
    (by unfold α49 LHH49; norm_num : 2 * α49 ≤ LHH49)
    global_bandL49_LHH.1.2 hx hy
  have h2 := bound_sep_bL_H_a_a hx.1 hx.2 hy.1 hy.2
  unfold probe1KernelR at h1
  dsimp only [bL49_H_poly, eps1_L49]
  have hsp : ∀ a b c : ℝ, a - ((1 / 2 : ℝ) * b + (1 / 2 : ℝ) * c) =
      (a - ((1 / 2 : ℝ) * b + (1 / 2 : ℝ) * bL49_H_poly (x + y))) +
      (1 / 2 : ℝ) * (bL49_H_poly (x + y) - c) := fun _ _ _ => by ring
  rw [hsp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  dsimp only [bL49_H_poly] at h2 ⊢
  linarith

private lemma poly_sup_and_l1_of_tube {L : ℝ} (hL : 0 ≤ L) {f p : ℝ → ℝ}
    (hf : Continuous f) (hp : Continuous p) {e M Lf : ℝ}
    (hdiff : ∀ l ∈ Icc 0 L, |f l - p l| ≤ e)
    (hsup : ∀ l : ℝ, 0 ≤ l → |f l| ≤ M)
    (hl1 : (∫ l in (0 : ℝ)..L, |f l|) ≤ Lf) :
    (∀ l ∈ Icc 0 L, |f l| ≤ M) ∧
    (∀ l ∈ Icc 0 L, |p l| ≤ M + e) ∧
    (∫ l in Icc 0 L, |f l|) ≤ Lf ∧
    (∫ l in Icc 0 L, |p l|) ≤ Lf + L * e := by
  have hf_icc : (∫ l in Icc 0 L, |f l|) = ∫ l in (0 : ℝ)..L, |f l| :=
    setIntegral_Icc_eq_ivl hL (fun l => |f l|)
  refine ⟨fun l hl => hsup l hl.1, ?_, by linarith, ?_⟩
  · intro l hl
    have hsp : p l = f l - (f l - p l) := by ring
    rw [hsp]
    exact (abs_sub _ _).trans (add_le_add (hsup l hl.1) (hdiff l hl))
  · rw [setIntegral_Icc_eq_ivl hL]
    have hpt : ∀ l ∈ uIcc 0 L, |p l| ≤ |f l| + e := by
      intro l hl
      rw [uIcc_of_le hL] at hl
      have hsp : p l = f l - (f l - p l) := by ring
      rw [hsp]
      exact (abs_sub _ _).trans (add_le_add le_rfl (hdiff l hl))
    have hmono : (∫ u in (0 : ℝ)..L, |p u|) ≤ ∫ u in (0 : ℝ)..L, (|f u| + e) :=
      intervalIntegral.integral_mono_on (μ := volume) hL
        (hp.abs.intervalIntegrable 0 L)
        ((hf.abs.add continuous_const).intervalIntegrable 0 L)
        (fun l hl => hpt l (by rwa [uIcc_of_le hL]))
    rw [intervalIntegral.integral_add (hf.abs.intervalIntegrable 0 L) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    linarith

def k2PerturbFormula (α cMax eb ebp ee eep Me Mb' Le Lep Lb' Lbp' : ℝ) : ℝ :=
  cMax * (eb * Me + Mb' * ee) +
    4 * (eb * Le + Lb' * ee) +
    ((3 / 2 : ℝ) * cMax + 2 * α) * (eb * Lep + Lb' * eep) +
    ((3 / 2 : ℝ) * cMax + (1 / 2 : ℝ) * α) * (ebp * Le + Lbp' * ee) +
    ((1 / 4 : ℝ) * cMax * α + (1 / 2 : ℝ) * α ^ 2 + (3 / 2 : ℝ) * α * cMax) * (ebp * Lep + Lbp' * eep)

def eps2_poly_HH49 : ℝ :=
  let s := (2 : ℝ)⁻¹ ^ 88
  let eb := (bandH49_LHH_eps : ℝ) * s
  let ebp := (bandDerivH49_LHH_hi_eps : ℝ) * s
  let Mb := (bandH49_LHH_sup : ℝ) * s
  let Lb := hPan49 * (bandH49_LHH_l1 : ℝ) * s
  let Lbp := hPan49 * (bandDerivH49_LHH_l1 : ℝ) * s
  k2PerturbFormula α49 cH49 eb ebp eb ebp Mb (Mb + eb) Lb Lbp (Lb + LHH49 * eb) (Lbp + LHH49 * ebp)

def eps2_poly_LL49 : ℝ :=
  let s := (2 : ℝ)⁻¹ ^ 88
  let eb := (bandL49_LLL_eps : ℝ) * s
  let ebp := (bandDerivL49_LLL_hi_eps : ℝ) * s
  let Mb := (bandL49_LLL_sup : ℝ) * s
  let Lb := hPan49 * (bandL49_LLL_l1 : ℝ) * s
  let Lbp := hPan49 * (bandDerivL49_LLL_l1 : ℝ) * s
  k2PerturbFormula α49 cL49 eb ebp eb ebp Mb (Mb + eb) Lb Lbp (Lb + LLL49 * eb) (Lbp + LLL49 * ebp)

def eps2_poly_LH49 : ℝ :=
  let s := (2 : ℝ)⁻¹ ^ 88
  let ebH := (bandH49_LHH_eps : ℝ) * s
  let ebpH := (bandDerivH49_LHH_hi_eps : ℝ) * s
  let MbH := (bandH49_LHH_sup : ℝ) * s
  let LbH := hPan49 * (bandH49_LHH_l1 : ℝ) * s
  let LbpH := hPan49 * (bandDerivH49_LHH_l1 : ℝ) * s
  let ebL := (bandL49_LHH_eps : ℝ) * s
  let ebpL := (bandDerivL49_LHH_hi_eps : ℝ) * s
  let MbL := (bandL49_LHH_sup : ℝ) * s
  let LbL := hPan49 * (bandL49_LHH_l1 : ℝ) * s
  let LbpL := hPan49 * (bandDerivL49_LHH_l1 : ℝ) * s
  (1 / 2 : ℝ) *
    (k2PerturbFormula α49 cH49 ebL ebpL ebH ebpH MbH (MbL + ebL) LbH LbpH (LbL + LHH49 * ebL) (LbpL + LHH49 * ebpL) +
     k2PerturbFormula α49 cH49 ebH ebpH ebL ebpL MbL (MbH + ebH) LbL LbpL (LbH + LHH49 * ebH) (LbpH + LHH49 * ebpH))

theorem abs_probe2Density_HH49_sub_poly_le {x y : ℝ}
    (hx : x ∈ Icc 0 α49) (hy : y ∈ Icc 0 α49) :
    |probe2Density probeH49 probeH49 x y -
      probe2KernelR_trunc cH49 bH49_poly bpH49_poly bH49_poly bpH49_poly x y| ≤ eps2_poly_HH49 := by
  rw [probe2Density_eq_trunc probeH49 probeH49 hx.1 hy.1]
  have hcut : min probeH49.cutoff probeH49.cutoff = cH49 := min_self cH49
  rw [hcut]
  have hLHH0 : (0 : ℝ) ≤ LHH49 := by unfold LHH49; norm_num
  have hb_all := poly_sup_and_l1_of_tube hLHH0 (continuous_probe_band probeH49)
    (continuous_evalChebScaled 88 LHH49 bandH49_LHH_c)
    global_bandH49_LHH.1.2 global_bandH49_LHH.2.1 global_bandH49_LHH.2.2
  have hbp_all := poly_sup_and_l1_of_tube hLHH0 (continuous_probe_bandDeriv probeH49)
    (continuous_evalChebScaled 88 LHH49 bandDerivH49_LHH_hi_c)
    global_bandDerivH49_LHH_hi.2 global_bandDerivH49_LHH.2.1 global_bandDerivH49_LHH.2.2
  exact abs_probe2KernelR_trunc_sub_le
    α49_pos.le (by unfold cH49; norm_num) (by unfold α49 cH49 LHH49; norm_num)
    (continuous_probe_band probeH49) (continuous_probe_bandDeriv probeH49)
    (continuous_probe_band probeH49) (continuous_probe_bandDeriv probeH49)
    (continuous_evalChebScaled 88 LHH49 bandH49_LHH_c)
    (continuous_evalChebScaled 88 LHH49 bandDerivH49_LHH_hi_c)
    (continuous_evalChebScaled 88 LHH49 bandH49_LHH_c)
    (continuous_evalChebScaled 88 LHH49 bandDerivH49_LHH_hi_c)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity)
    (by unfold hPan49; positivity) (by unfold hPan49; positivity)
    (by unfold hPan49 LHH49; positivity) (by unfold hPan49 LHH49; positivity)
    global_bandH49_LHH.1.2 global_bandDerivH49_LHH_hi.2
    global_bandH49_LHH.1.2 global_bandDerivH49_LHH_hi.2
    hb_all.1 hb_all.2.1 hb_all.2.2.1 hbp_all.2.2.1 hb_all.2.2.2 hbp_all.2.2.2 hx hy

theorem abs_probe2Density_LL49_sub_poly_le {x y : ℝ}
    (hx : x ∈ Icc 0 α49) (hy : y ∈ Icc 0 α49) :
    |probe2Density probeL49 probeL49 x y -
      probe2KernelR_trunc cL49 bL49_L_poly bpL49_L_poly bL49_L_poly bpL49_L_poly x y| ≤ eps2_poly_LL49 := by
  rw [probe2Density_eq_trunc probeL49 probeL49 hx.1 hy.1]
  have hcut : min probeL49.cutoff probeL49.cutoff = cL49 := min_self cL49
  rw [hcut]
  have hLLL0 : (0 : ℝ) ≤ LLL49 := by unfold LLL49; norm_num
  have hb_all := poly_sup_and_l1_of_tube hLLL0 (continuous_probe_band probeL49)
    (continuous_evalChebScaled 88 LLL49 bandL49_LLL_c)
    global_bandL49_LLL.1.2 global_bandL49_LLL.2.1 global_bandL49_LLL.2.2
  have hbp_all := poly_sup_and_l1_of_tube hLLL0 (continuous_probe_bandDeriv probeL49)
    (continuous_evalChebScaled 88 LLL49 bandDerivL49_LLL_hi_c)
    global_bandDerivL49_LLL_hi.2 global_bandDerivL49_LLL.2.1 global_bandDerivL49_LLL.2.2
  exact abs_probe2KernelR_trunc_sub_le
    α49_pos.le (by unfold cL49; norm_num) (by unfold α49 cL49 LLL49; norm_num)
    (continuous_probe_band probeL49) (continuous_probe_bandDeriv probeL49)
    (continuous_probe_band probeL49) (continuous_probe_bandDeriv probeL49)
    (continuous_evalChebScaled 88 LLL49 bandL49_LLL_c)
    (continuous_evalChebScaled 88 LLL49 bandDerivL49_LLL_hi_c)
    (continuous_evalChebScaled 88 LLL49 bandL49_LLL_c)
    (continuous_evalChebScaled 88 LLL49 bandDerivL49_LLL_hi_c)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity)
    (by unfold hPan49; positivity) (by unfold hPan49; positivity)
    (by unfold hPan49 LLL49; positivity) (by unfold hPan49 LLL49; positivity)
    global_bandL49_LLL.1.2 global_bandDerivL49_LLL_hi.2
    global_bandL49_LLL.1.2 global_bandDerivL49_LLL_hi.2
    hb_all.1 hb_all.2.1 hb_all.2.2.1 hbp_all.2.2.1 hb_all.2.2.2 hbp_all.2.2.2 hx hy

theorem abs_probe2Density_LH49_symm_sub_poly_le {x y : ℝ}
    (hx : x ∈ Icc 0 α49) (hy : y ∈ Icc 0 α49) :
    |(1 / 2 : ℝ) * (probe2Density probeL49 probeH49 x y + probe2Density probeH49 probeL49 x y) -
      (1 / 2 : ℝ) *
        (probe2KernelR_trunc cH49 bL49_H_poly bpL49_H_poly bH49_poly bpH49_poly x y +
         probe2KernelR_trunc cH49 bH49_poly bpH49_poly bL49_H_poly bpL49_H_poly x y)| ≤ eps2_poly_LH49 := by
  rw [probe2Density_eq_trunc probeL49 probeH49 hx.1 hy.1,
    probe2Density_eq_trunc probeH49 probeL49 hx.1 hy.1]
  have hcut1 : min probeL49.cutoff probeH49.cutoff = cH49 := by
    change min cL49 cH49 = cH49; unfold cL49 cH49; norm_num
  have hcut2 : min probeH49.cutoff probeL49.cutoff = cH49 := by
    change min cH49 cL49 = cH49; unfold cL49 cH49; norm_num
  rw [hcut1, hcut2]
  have hLHH0 : (0 : ℝ) ≤ LHH49 := by unfold LHH49; norm_num
  have hbH := poly_sup_and_l1_of_tube hLHH0 (continuous_probe_band probeH49)
    (continuous_evalChebScaled 88 LHH49 bandH49_LHH_c)
    global_bandH49_LHH.1.2 global_bandH49_LHH.2.1 global_bandH49_LHH.2.2
  have hbpH := poly_sup_and_l1_of_tube hLHH0 (continuous_probe_bandDeriv probeH49)
    (continuous_evalChebScaled 88 LHH49 bandDerivH49_LHH_hi_c)
    global_bandDerivH49_LHH_hi.2 global_bandDerivH49_LHH.2.1 global_bandDerivH49_LHH.2.2
  have hbL := poly_sup_and_l1_of_tube hLHH0 (continuous_probe_band probeL49)
    (continuous_evalChebScaled 88 LHH49 bandL49_LHH_c)
    global_bandL49_LHH.1.2 global_bandL49_LHH.2.1 global_bandL49_LHH.2.2
  have hbpL := poly_sup_and_l1_of_tube hLHH0 (continuous_probe_bandDeriv probeL49)
    (continuous_evalChebScaled 88 LHH49 bandDerivL49_LHH_hi_c)
    global_bandDerivL49_LHH_hi.2 global_bandDerivL49_LHH.2.1 global_bandDerivL49_LHH.2.2
  have h1 := abs_probe2KernelR_trunc_sub_le (α := α49) (cMax := cH49) (L := LHH49)
    α49_pos.le (by unfold cH49; norm_num) (by unfold α49 cH49 LHH49; norm_num)
    (continuous_probe_band probeL49) (continuous_probe_bandDeriv probeL49)
    (continuous_probe_band probeH49) (continuous_probe_bandDeriv probeH49)
    (continuous_evalChebScaled 88 LHH49 bandL49_LHH_c)
    (continuous_evalChebScaled 88 LHH49 bandDerivL49_LHH_hi_c)
    (continuous_evalChebScaled 88 LHH49 bandH49_LHH_c)
    (continuous_evalChebScaled 88 LHH49 bandDerivH49_LHH_hi_c)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity)
    (by unfold hPan49; positivity) (by unfold hPan49; positivity)
    (by unfold hPan49 LHH49; positivity) (by unfold hPan49 LHH49; positivity)
    global_bandL49_LHH.1.2 global_bandDerivL49_LHH_hi.2
    global_bandH49_LHH.1.2 global_bandDerivH49_LHH_hi.2
    hbH.1 hbL.2.1 hbH.2.2.1 hbpH.2.2.1 hbL.2.2.2 hbpL.2.2.2 hx hy
  have h2 := abs_probe2KernelR_trunc_sub_le (α := α49) (cMax := cH49) (L := LHH49)
    α49_pos.le (by unfold cH49; norm_num) (by unfold α49 cH49 LHH49; norm_num)
    (continuous_probe_band probeH49) (continuous_probe_bandDeriv probeH49)
    (continuous_probe_band probeL49) (continuous_probe_bandDeriv probeL49)
    (continuous_evalChebScaled 88 LHH49 bandH49_LHH_c)
    (continuous_evalChebScaled 88 LHH49 bandDerivH49_LHH_hi_c)
    (continuous_evalChebScaled 88 LHH49 bandL49_LHH_c)
    (continuous_evalChebScaled 88 LHH49 bandDerivL49_LHH_hi_c)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity)
    (by unfold hPan49; positivity) (by unfold hPan49; positivity)
    (by unfold hPan49 LHH49; positivity) (by unfold hPan49 LHH49; positivity)
    global_bandH49_LHH.1.2 global_bandDerivH49_LHH_hi.2
    global_bandL49_LHH.1.2 global_bandDerivL49_LHH_hi.2
    hbL.1 hbH.2.1 hbL.2.2.1 hbpL.2.2.1 hbH.2.2.2 hbpH.2.2.2 hx hy
  have hsp : ∀ a1 a2 b1 b2 : ℝ,
      (1 / 2 : ℝ) * (a1 + a2) - (1 / 2 : ℝ) * (b1 + b2) =
      (1 / 2 : ℝ) * ((a1 - b1) + (a2 - b2)) := fun _ _ _ _ => by ring
  rw [hsp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri := abs_add_le
    (probe2KernelR_trunc cH49 probeL49.band probeL49.bandDeriv probeH49.band probeH49.bandDeriv x y -
      probe2KernelR_trunc cH49 bL49_H_poly bpL49_H_poly bH49_poly bpH49_poly x y)
    (probe2KernelR_trunc cH49 probeH49.band probeH49.bandDeriv probeL49.band probeL49.bandDeriv x y -
      probe2KernelR_trunc cH49 bH49_poly bpH49_poly bL49_H_poly bpL49_H_poly x y)
  dsimp only [eps2_poly_LH49, k2PerturbFormula, bL49_H_poly, bpL49_H_poly, bH49_poly, bpH49_poly] at htri ⊢
  linarith

/-! ## Section 3: Exact Data-Free 2D Half-Sum Chebyshev Expansion (`[0, 2 * α] → [0, α] × [0, α]`) -/

/-- Multiply a 1D Chebyshev coefficient list `row` by `2 * y = 2 * T_1(y)`:
`2 * y * ∑_j c_j T_j(y) = ∑_j c_j (T_{j+1}(y) + T_{|j-1|}(y))`. -/
def chebMul2Var1D (row : List ℤ) : List ℤ :=
  chebMulZ [0, 1] row

lemma evalChebZ_chebMul2Var1D (row : List ℤ) (y : ℝ) :
    evalChebZ (chebMul2Var1D row) y = 2 * y * evalChebZ row y := by
  unfold chebMul2Var1D
  have h := evalChebZ_chebMulZ [0, 1] row y
  have h01 : evalChebZ [0, 1] y = y := by
    simp [evalChebZ, evalChebAux, chebT]
  rw [h01] at h
  linarith

/-- Pointwise addition of two 2D Chebyshev matrices `List (List ℤ)`. -/
def mat2DAddZ : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], B => B
  | A, [] => A
  | r :: rs, s :: ss => chebAddZ r s :: mat2DAddZ rs ss

/-- Scale every entry of a 2D Chebyshev matrix `List (List ℤ)` by `k : ℤ`. -/
def mat2DScaleZ (k : ℤ) (M : List (List ℤ)) : List (List ℤ) :=
  M.map (chebScaleZ k)

/-- Add `row` to row index `i` of a 2D Chebyshev matrix. -/
def mat2DAddRowAt : ℕ → List ℤ → List (List ℤ) → List (List ℤ)
  | 0, row, [] => [row]
  | 0, row, r :: rs => chebAddZ r row :: rs
  | i + 1, row, [] => [] :: mat2DAddRowAt i row []
  | i + 1, row, r :: rs => r :: mat2DAddRowAt i row rs

/-- Multiply a 2D Chebyshev matrix `M(x, y)` by `2 * x`:
`2 * x * ∑_i R_i(y) T_i(x) = ∑_i R_i(y) (T_{i+1}(x) + T_{|i-1|}(x))`. -/
def mat2DMul2XAux : ℕ → List (List ℤ) → List (List ℤ) → List (List ℤ)
  | _, [], acc => acc
  | i, r :: rs, acc =>
      let acc1 := mat2DAddRowAt (i + 1) r (mat2DAddRowAt (natDist i 1) r acc)
      mat2DMul2XAux (i + 1) rs acc1

def mat2DMul2X (M : List (List ℤ)) : List (List ℤ) :=
  mat2DMul2XAux 0 M []

/-- Multiply a 2D Chebyshev matrix `M(x, y)` by `2 * (x + y)`. -/
def mat2DMul2XPlusY (M : List (List ℤ)) : List (List ℤ) :=
  mat2DAddZ (mat2DMul2X M) (M.map chebMul2Var1D)

/-- Evaluate a 2D Chebyshev matrix `M : List (List ℤ)` as `∑_i evalChebZ (M_i) y * T_i(x)`. -/
def evalMat2DChebAux : ℕ → List (List ℤ) → ℝ → ℝ → ℝ
  | _, [], _, _ => 0
  | i, r :: rs, x, y => evalChebZ r y * chebT i x + evalMat2DChebAux (i + 1) rs x y

def evalMat2DCheb (M : List (List ℤ)) (x y : ℝ) : ℝ :=
  evalMat2DChebAux 0 M x y

private lemma evalMat2DChebAux_add :
    ∀ (A B : List (List ℤ)) (k : ℕ) (x y : ℝ),
      evalMat2DChebAux k (mat2DAddZ A B) x y =
        evalMat2DChebAux k A x y + evalMat2DChebAux k B x y
  | [], B, k, x, y => by simp [mat2DAddZ, evalMat2DChebAux]
  | A, [], k, x, y => by cases A <;> simp [mat2DAddZ, evalMat2DChebAux]
  | r :: rs, s :: ss, k, x, y => by
      simp only [mat2DAddZ, evalMat2DChebAux, evalChebZ_chebAddZ,
        evalMat2DChebAux_add rs ss (k + 1) x y]
      ring

lemma evalMat2DCheb_add (A B : List (List ℤ)) (x y : ℝ) :
    evalMat2DCheb (mat2DAddZ A B) x y = evalMat2DCheb A x y + evalMat2DCheb B x y :=
  evalMat2DChebAux_add A B 0 x y

private lemma evalMat2DChebAux_scale (c : ℤ) :
    ∀ (M : List (List ℤ)) (k : ℕ) (x y : ℝ),
      evalMat2DChebAux k (mat2DScaleZ c M) x y = (c : ℝ) * evalMat2DChebAux k M x y
  | [], _, _, _ => by simp [mat2DScaleZ, evalMat2DChebAux]
  | r :: rs, k, x, y => by
      have ih := evalMat2DChebAux_scale c rs (k + 1) x y
      change evalChebZ (chebScaleZ c r) y * chebT k x +
          evalMat2DChebAux (k + 1) (mat2DScaleZ c rs) x y =
        (c : ℝ) * (evalChebZ r y * chebT k x + evalMat2DChebAux (k + 1) rs x y)
      rw [evalChebZ_chebScaleZ, ih]
      ring

lemma evalMat2DCheb_scale (c : ℤ) (M : List (List ℤ)) (x y : ℝ) :
    evalMat2DCheb (mat2DScaleZ c M) x y = (c : ℝ) * evalMat2DCheb M x y :=
  evalMat2DChebAux_scale c M 0 x y

private lemma evalMat2DChebAux_addRowAt :
    ∀ (idx : ℕ) (row : List ℤ) (M : List (List ℤ)) (k : ℕ) (x y : ℝ),
      evalMat2DChebAux k (mat2DAddRowAt idx row M) x y =
        evalMat2DChebAux k M x y + evalChebZ row y * chebT (k + idx) x
  | 0, row, [], k, x, y => by simp [mat2DAddRowAt, evalMat2DChebAux]
  | 0, row, r :: rs, k, x, y => by
      simp only [mat2DAddRowAt, evalMat2DChebAux, evalChebZ_chebAddZ, Nat.add_zero]
      ring
  | i + 1, row, [], k, x, y => by
      simp only [mat2DAddRowAt, evalMat2DChebAux, show evalChebZ [] y = 0 from rfl,
        zero_mul, zero_add, evalMat2DChebAux_addRowAt i row [] (k + 1) x y]
      have hk : k + 1 + i = k + (i + 1) := by omega
      rw [hk]
  | i + 1, row, r :: rs, k, x, y => by
      simp only [mat2DAddRowAt, evalMat2DChebAux,
        evalMat2DChebAux_addRowAt i row rs (k + 1) x y]
      have hk : k + 1 + i = k + (i + 1) := by omega
      rw [hk]; ring

private lemma two_mul_x_mul_chebT (i : ℕ) (x : ℝ) :
    2 * x * chebT i x = chebT (i + 1) x + chebT (natDist i 1) x := by
  cases i with
  | zero =>
      change 2 * x * chebT 0 x = chebT 1 x + chebT 1 x
      simp [chebT]; ring
  | succ m =>
      have hd : natDist (m + 1) 1 = m := by
        unfold natDist; omega
      rw [hd]
      have h := chebT_add_two m x
      have hm2 : m + 1 + 1 = m + 2 := rfl
      rw [hm2]; linarith

private lemma evalMat2DCheb_mul2XAux :
    ∀ (M : List (List ℤ)) (i : ℕ) (acc : List (List ℤ)) (x y : ℝ),
      evalMat2DCheb (mat2DMul2XAux i M acc) x y =
        evalMat2DCheb acc x y + 2 * x * evalMat2DChebAux i M x y
  | [], _, acc, x, y => by simp [mat2DMul2XAux, evalMat2DChebAux]
  | r :: rs, i, acc, x, y => by
      dsimp only [mat2DMul2XAux, evalMat2DChebAux]
      rw [evalMat2DCheb_mul2XAux rs (i + 1) _ x y]
      unfold evalMat2DCheb
      rw [evalMat2DChebAux_addRowAt, evalMat2DChebAux_addRowAt, zero_add, zero_add]
      have hmul : 2 * x * (evalChebZ r y * chebT i x) =
          evalChebZ r y * chebT (i + 1) x + evalChebZ r y * chebT (natDist i 1) x := by
        calc 2 * x * (evalChebZ r y * chebT i x)
            = evalChebZ r y * (2 * x * chebT i x) := by ring
          _ = evalChebZ r y * (chebT (i + 1) x + chebT (natDist i 1) x) := by
                rw [two_mul_x_mul_chebT i x]
          _ = evalChebZ r y * chebT (i + 1) x + evalChebZ r y * chebT (natDist i 1) x := by ring
      linarith

lemma evalMat2DCheb_mul2XPlusY (M : List (List ℤ)) (x y : ℝ) :
    evalMat2DCheb (mat2DMul2XPlusY M) x y = 2 * (x + y) * evalMat2DCheb M x y := by
  unfold mat2DMul2XPlusY mat2DMul2X
  rw [evalMat2DCheb_add, evalMat2DCheb_mul2XAux, show evalMat2DCheb [] x y = 0 from rfl, zero_add]
  have hy_map : ∀ (L : List (List ℤ)) (k : ℕ),
      evalMat2DChebAux k (L.map chebMul2Var1D) x y = 2 * y * evalMat2DChebAux k L x y := by
    intro L
    induction L with
    | nil => intro k; simp [evalMat2DChebAux]
    | cons r rs ih =>
        intro k
        simp only [List.map_cons, evalMat2DChebAux, evalChebZ_chebMul2Var1D, ih (k + 1)]
        ring
  change 2 * x * evalMat2DChebAux 0 M x y + evalMat2DChebAux 0 (M.map chebMul2Var1D) x y =
    2 * (x + y) * evalMat2DChebAux 0 M x y
  rw [hy_map M 0]; ring

/-- Clenshaw-style exact 2D expansion of `2 ^ (cs.length - 1) * evalChebZ cs ((x + y) / 2)`. -/
def halfSumTail2D : List ℤ → List (List ℤ) → List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _, _, acc => acc
  | c :: cs, tk, tk1, acc =>
      let term := mat2DScaleZ (c * ((2 : ℤ) ^ cs.length)) tk
      let acc' := mat2DAddZ acc term
      let tk2 := mat2DAddZ (mat2DMul2XPlusY tk1) (mat2DScaleZ (-4) tk)
      halfSumTail2D cs tk1 tk2 acc'

def halfSumMat2D (cs : List ℤ) : List (List ℤ) :=
  halfSumTail2D cs [[1]] [[0, 1], [1]] []

private lemma evalMat2DCheb_halfSumTail2D (x y : ℝ) :
    let u := (x + y) / 2
    ∀ (cs : List ℤ) (k : ℕ) (tk tk1 acc : List (List ℤ)),
      evalMat2DCheb tk x y = ((2 : ℝ) ^ k) * chebT k u →
      evalMat2DCheb tk1 x y = ((2 : ℝ) ^ (k + 1)) * chebT (k + 1) u →
      (2 : ℝ) * evalMat2DCheb (halfSumTail2D cs tk tk1 acc) x y =
        (2 : ℝ) * evalMat2DCheb acc x y +
          ((2 : ℝ) ^ (k + cs.length)) * evalChebAux k cs u := by
  intro u cs
  induction cs with
  | nil =>
      intro k tk tk1 acc _ _
      simp [halfSumTail2D, evalChebAux]
  | cons c cs ih =>
      intro k tk tk1 acc htk htk1
      dsimp only [halfSumTail2D]
      set acc' := mat2DAddZ acc (mat2DScaleZ (c * (2 : ℤ) ^ cs.length) tk)
      set tk2 := mat2DAddZ (mat2DMul2XPlusY tk1) (mat2DScaleZ (-4) tk)
      have hacc' : evalMat2DCheb acc' x y =
          evalMat2DCheb acc x y + (c : ℝ) * ((2 : ℝ) ^ (k + cs.length)) * chebT k u := by
        dsimp only [acc']
        rw [evalMat2DCheb_add, evalMat2DCheb_scale, htk]
        push_cast; rw [pow_add]; ring
      have htk2 : evalMat2DCheb tk2 x y = ((2 : ℝ) ^ (k + 1 + 1)) * chebT (k + 1 + 1) u := by
        dsimp only [tk2]
        rw [evalMat2DCheb_add, evalMat2DCheb_mul2XPlusY, evalMat2DCheb_scale, htk1, htk]
        have hk2 : k + 1 + 1 = k + 2 := rfl
        rw [hk2, chebT_add_two k u]
        dsimp only [u]; push_cast
        rw [pow_succ, pow_succ]; ring
      rw [ih (k + 1) tk1 tk2 acc' htk1 htk2, hacc']
      simp only [evalChebAux, List.length_cons]
      have hexp : k + 1 + cs.length = k + (cs.length + 1) := by omega
      rw [hexp, pow_add (2 : ℝ) k (cs.length + 1), pow_succ (2 : ℝ) cs.length,
        pow_add (2 : ℝ) k cs.length]
      ring

theorem evalMat2DCheb_halfSumMat2D (c0 : ℤ) (rest : List ℤ) (x y : ℝ) :
    evalMat2DCheb (halfSumMat2D (c0 :: rest)) x y =
      ((2 : ℝ) ^ rest.length) * evalChebZ (c0 :: rest) ((x + y) / 2) := by
  have ht0 : evalMat2DCheb [[1]] x y = ((2 : ℝ) ^ 0) * chebT 0 ((x + y) / 2) := by
    simp [evalMat2DCheb, evalMat2DChebAux, evalChebZ, evalChebAux, chebT]
  have ht1 : evalMat2DCheb [[0, 1], [1]] x y = ((2 : ℝ) ^ 1) * chebT 1 ((x + y) / 2) := by
    simp [evalMat2DCheb, evalMat2DChebAux, evalChebZ, evalChebAux, chebT]; ring
  have hm := evalMat2DCheb_halfSumTail2D x y (c0 :: rest) 0 [[1]] [[0, 1], [1]] [] ht0 ht1
  have hnil : evalMat2DCheb [] x y = 0 := rfl
  simp only [hnil, mul_zero, zero_add, List.length_cons, pow_succ] at hm
  unfold halfSumMat2D evalChebZ
  linarith

/-- Exact data-free separation on `[0, α] × [0, α]` of any polynomial on `[0, 2 * α]`:
`evalChebScaled S (2 * α) (c0 :: rest) (a + b) = evalMat2DCheb (halfSumMat2D (c0 :: rest)) (2*a/α - 1) (2*b/α - 1) * 2^{-(S + rest.length)}`. -/
theorem evalChebScaled_two_mul_add_eq (S : ℕ) {α : ℝ} (hα : α ≠ 0)
    (c0 : ℤ) (rest : List ℤ) (a b : ℝ) :
    evalChebScaled S (2 * α) (c0 :: rest) (a + b) =
      ((2 : ℝ)⁻¹ ^ (S + rest.length)) *
        evalMat2DCheb (halfSumMat2D (c0 :: rest)) (2 * (a / α) - 1) (2 * (b / α) - 1) := by
  have harg : 2 * ((a + b) / (2 * α)) - 1 = ((2 * (a / α) - 1) + (2 * (b / α) - 1)) / 2 := by
    field_simp [hα]; ring
  unfold evalChebScaled
  rw [harg, evalMat2DCheb_halfSumMat2D, pow_add]
  have h2 : ((2 : ℝ)⁻¹ ^ rest.length) * ((2 : ℝ) ^ rest.length) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  calc ((2 : ℝ)⁻¹ ^ S) * evalChebZ (c0 :: rest) (((2 * (a / α) - 1) + (2 * (b / α) - 1)) / 2)
      = ((2 : ℝ)⁻¹ ^ S) * ((((2 : ℝ)⁻¹ ^ rest.length) * ((2 : ℝ) ^ rest.length)) *
          evalChebZ (c0 :: rest) (((2 * (a / α) - 1) + (2 * (b / α) - 1)) / 2)) := by
        rw [h2, one_mul]
    _ = (((2 : ℝ)⁻¹ ^ S) * ((2 : ℝ)⁻¹ ^ rest.length)) *
          (((2 : ℝ) ^ rest.length) *
            evalChebZ (c0 :: rest) (((2 * (a / α) - 1) + (2 * (b / α) - 1)) / 2)) := by ring

end

end TruthMines.UnconditionalPrimeGaps
