module

public import TruthMines.Probability.EwensInvariantSets.Statement
import TruthMines.Probability.EwensInvariantSets.Proof.Compactness
import TruthMines.Probability.EwensInvariantSets.Proof.Transform
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Proofs of Oscillation for the Ewens Invariant-Set Problem
-/

open Filter Set
open scoped Topology

namespace TruthMines.Probability.EwensInvariantSets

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

end TruthMines.Probability.EwensInvariantSets
