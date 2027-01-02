module

public import TruthMines.Probability.EwensOscillation.Statement
import TruthMines.Probability.EwensOscillation.Proof.Model
import TruthMines.Probability.EwensOscillation.Proof.Compactness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
The frequencies in the holomorphic extension all belong to a single
translate of the integers. Translation by 2πi detects the translate.
-/

noncomputable section
namespace TruthMines.Probability.EwensOscillation

open Filter Set
open scoped Topology

def strip (a b : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b}

theorem strip_open (a b : ℝ) : IsOpen (strip a b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem strip_connected (a b : ℝ) : IsPreconnected (strip a b) := by
  have hr : IsLinearMap ℝ Complex.re :=
    ⟨fun x y ↦ by simp, fun t x ↦ by simp⟩
  exact ((convex_halfSpace_gt hr a).inter (convex_halfSpace_lt hr b)).isPreconnected

def wave (k m : ℕ) (z : ℂ) : ℂ :=
  coeff k m * Complex.exp (((m : ℝ) - level k : ℝ) * z)

def extension (k : ℕ) (z : ℂ) : ℂ := ∑' m, wave k m z

theorem extension_real (k : ℕ) (s : ℝ) : extension k s = transform k s := by
  unfold extension transform
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun m ↦ by simp [term, wave, Complex.ofReal_exp]

theorem wave_le (k m : ℕ) {a b : ℝ} {z : ℂ} (hz : z ∈ strip a b) :
    ‖wave k m z‖ ≤ term k m a + term k m b := by
  unfold wave
  rw [norm_mul, Complex.norm_of_nonneg (coeff_nn k m), Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rcases le_total (m : ℝ) (level k) with h | h
  · apply le_add_of_le_of_nonneg _ (term_nn k m b)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hz.1.le (sub_nonpos.mpr h))) (coeff_nn k m)
  · apply le_add_of_nonneg_of_le (term_nn k m a)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hz.2.le (sub_nonneg.mpr h))) (coeff_nn k m)

theorem extension_diff (k : ℕ) (a b : ℝ) :
    DifferentiableOn ℂ (extension k) (strip a b) :=
  Complex.differentiableOn_tsum_of_summable_norm (F := wave k)
    ((term_summable k a).add (term_summable k b))
    (fun m ↦ by unfold wave; fun_prop) (strip_open a b) (fun m _ ↦ wave_le k m)

theorem extension_bound (k : ℕ) {a b : ℝ} {z : ℂ} (hz : z ∈ strip a b) :
    ‖extension k z‖ ≤ transform k a + transform k b := by
  have hs := (term_summable k a).add (term_summable k b)
  have hn := Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ wave_le k m hz) hs
  unfold transform
  rw [← (term_summable k a).tsum_add (term_summable k b)]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun m ↦ wave_le k m hz) hs)

def shift : ℂ := 2 * Real.pi * Complex.I

theorem shift_mem {a b : ℝ} {z : ℂ} (hz : z ∈ strip a b) : z + shift ∈ strip a b := by
  simpa [shift, strip] using hz

def phase (k : ℕ) : ℂ := Complex.exp (-(level k : ℂ) * shift)

theorem extension_shift (k : ℕ) (z : ℂ) :
    extension k (z + shift) = phase k * extension k z := by
  unfold extension
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  unfold wave phase
  rw [Complex.ofReal_sub, Complex.ofReal_natCast,
    show ((m : ℂ) - level k) * (z + shift) =
      -(level k : ℂ) * shift + m * shift + (m - (level k : ℂ)) * z by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, show Complex.exp shift = 1 from
      Complex.exp_two_pi_mul_I, one_pow, mul_one]
  ring

theorem phase_pow (n : ℕ) : phase (2 ^ n) = 1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : level (2 ^ n) = n := by
    simp [level, Real.log_pow, h2.ne']
  rw [phase, h, neg_mul, Complex.exp_neg, Complex.ofReal_natCast, Complex.exp_nat_mul,
    show Complex.exp shift = 1 from Complex.exp_two_pi_mul_I, one_pow, inv_one]

theorem phase_triple (n : ℕ) : phase (3 * 2 ^ n) = phase 3 := by
  have h : level (3 * 2 ^ n) = level 3 + level (2 ^ n) := by
    unfold level
    rw [Nat.cast_mul, Real.log_mul (by norm_num) (by positivity), add_div]
  rw [phase, h, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]
  change phase 3 * phase (2 ^ n) = phase 3
  rw [phase_pow, mul_one]

theorem phase_three_ne : phase 3 ≠ 1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 1 < level 3 := by
    rw [level, lt_div_iff₀ h2, one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hu : level 3 < 2 := by
    rw [level, div_lt_iff₀ h2]
    have hm := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 2 ^ 2)
    rw [Real.log_pow] at hm
    norm_num at hm ⊢
    exact hm
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hshift : shift ≠ 0 := by
    unfold shift
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hn' : -(level 3 : ℂ) = n := mul_right_cancel₀ hshift hn
  have hreal : -level 3 = (n : ℝ) := by exact_mod_cast hn'
  have : -2 < n := by exact_mod_cast (show (-2 : ℝ) < n by linarith)
  have : n < -1 := by exact_mod_cast (show (n : ℝ) < -1 by linarith)
  omega


private theorem sequence_limit {a b : ℝ} (ha : BddAbove (range (scaled a)))
    (hb : BddAbove (range (scaled b))) (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (p : ℂ) (hp : ∀ j, phase (r j) = p) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (strip a b) ∧
      (∀ z ∈ strip a b, f (z + shift) = p * f z) ∧
      ∀ s q : ℝ, (s : ℂ) ∈ strip a b → Tendsto (scaled s) atTop (𝓝 q) →
        f s = ((Real.exp (Real.exp s * Real.eulerMascheroniConstant) * q : ℝ) : ℂ) := by
  obtain ⟨A, hA⟩ := transform_bounded ha
  obtain ⟨B, hB⟩ := transform_bounded hb
  obtain ⟨f, hf, hlim⟩ := analytic_limit (strip_open a b) (Ultrafilter.of atTop)
    (fun j ↦ extension (r j)) (fun j ↦ extension_diff (r j) a b) (A + B)
    (fun j _ hz ↦ (extension_bound (r j) hz).trans (add_le_add
      (hA (mem_range_self (r j))) (hB (mem_range_self (r j)))))
  refine ⟨f, hf, ?_, ?_⟩
  · intro z hz
    refine tendsto_nhds_unique_of_eventuallyEq (hlim _ (shift_mem hz))
      (tendsto_const_nhds.mul (hlim z hz)) (Eventually.of_forall fun j ↦ ?_)
    exact (extension_shift _ _).trans (congrArg (· * extension (r j) z) (hp j))
  · intro s q hs hq
    have hc := (((correction_tendsto s).mul hq).ofReal.comp hr).mono_left (Ultrafilter.of_le _)
    refine tendsto_nhds_unique_of_eventuallyEq (hlim s hs) hc
      (Eventually.of_forall fun j ↦ ?_)
    exact (extension_real _ _).trans (congrArg Complex.ofReal (transform_eq s (r j)))

public theorem exceptional_finite_proof : Claim.exceptional_finite := by
  intro a b c d hac hdb ha hb
  by_contra hinf
  have hi := Set.not_finite.mp hinf
  have hd : Tendsto (fun n : ℕ ↦ 2 ^ n : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have ht : Tendsto (fun n : ℕ ↦ 3 * 2 ^ n : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left _ (by decide)) hd
  obtain ⟨f, hf, fshift, fvalue⟩ := sequence_limit ha hb _ hd 1 phase_pow
  obtain ⟨g, hg, gshift, gvalue⟩ := sequence_limit ha hb _ ht (phase 3) phase_triple
  have inside {s : ℝ} (hs : s ∈ Icc c d) : (s : ℂ) ∈ strip a b :=
    ⟨hac.trans_le hs.1, hs.2.trans_lt hdb⟩
  have hi' := hi.image Complex.ofReal_injective.injOn
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hacc⟩ := hi'.exists_accPt_of_subset_isCompact
    ((isCompact_Icc (a := c) (b := d)).image Complex.continuous_ofReal)
    (image_mono inter_subset_right)
  have eq : EqOn f g (strip a b) := by
    refine hf.eqOn_of_preconnected_of_frequently_eq hg (strip_connected a b) (inside hs₀) ?_
    rw [frequently_nhdsWithin_iff]
    apply (accPt_iff_frequently.mp hacc).mono
    rintro _ ⟨hne, s, ⟨⟨q, _, hq⟩, hs⟩, rfl⟩
    exact ⟨(fvalue s q (inside hs) hq).trans (gvalue s q (inside hs) hq).symm, hne⟩
  obtain ⟨s, ⟨q, hq, hl⟩, hs⟩ := hi.nonempty
  have hz := inside hs
  have hn : g s ≠ 0 := by
    rw [gvalue s q hz hl, Complex.ofReal_ne_zero]
    exact (mul_pos (Real.exp_pos _) hq).ne'
  have he := eq (shift_mem hz)
  rw [fshift _ hz, gshift _ hz, eq hz] at he
  exact phase_three_ne (mul_right_cancel₀ hn he.symm)

public theorem exceptional_countable_proof : Claim.exceptional_countable := by
  classical
  let L := {s | IsLeast exceptional s}
  let R := {s | IsGreatest exceptional s}
  have hL : L.Subsingleton := fun _ hx _ hy ↦ IsLeast.unique hx hy
  have hR : R.Subsingleton := fun _ hx _ hy ↦ IsGreatest.unique hx hy
  let P (u v : ℚ) := (∃ x ∈ exceptional, x < u) ∧ (∃ y ∈ exceptional, (v : ℝ) < y)
  let piece (u v : ℚ) := if P u v then exceptional ∩ Icc (u : ℝ) (v : ℝ) else ∅
  have count (u v : ℚ) : (piece u v).Countable := by
    unfold piece
    split
    · rename_i h
      obtain ⟨⟨a, ⟨_, _, ha⟩, hau⟩, ⟨b, ⟨_, _, hb⟩, hvb⟩⟩ := h
      exact (exceptional_finite_proof hau hvb ha.bddAbove_range hb.bddAbove_range).countable
    · exact countable_empty
  refine ((hL.countable.union hR.countable).union
    (countable_iUnion fun u ↦ countable_iUnion (count u))).mono ?_
  intro s hs
  by_cases h : ∃ a ∈ exceptional, a < s
  · obtain ⟨a, ha, has⟩ := h
    by_cases h' : ∃ b ∈ exceptional, s < b
    · obtain ⟨b, hb, hsb⟩ := h'
      obtain ⟨u, hau, hus⟩ := exists_rat_btwn has
      obtain ⟨v, hsv, hvb⟩ := exists_rat_btwn hsb
      have hp : P u v := ⟨⟨a, ha, hau⟩, b, hb, hvb⟩
      right
      exact mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨v, by
        rw [show piece u v = _ from ite_eq_left hp]
        exact ⟨hs, hus.le, hsv.le⟩⟩⟩
    · exact Or.inl (Or.inr ⟨hs, fun b hb ↦ le_of_not_gt fun hsb ↦ h' ⟨b, hb, hsb⟩⟩)
  · exact Or.inl (Or.inl ⟨hs, fun a ha ↦ le_of_not_gt fun has ↦ h ⟨a, ha, has⟩⟩)

end TruthMines.Probability.EwensOscillation
