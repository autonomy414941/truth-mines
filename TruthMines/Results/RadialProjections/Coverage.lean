module

public import TruthMines.Results.RadialProjections.Ladder

/-!
# Detection throughout a finite interval of radii
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n d k p N : ℕ} {S : Set (Space (n+2))} {f : Space (n+2) → ℝ} {a r h t H : ℝ}

lemma dyadic_interval (ha : 1 ≤ a) (hu : a ≤ radius N) :
    ∃ i ∈ range (N+1), radius i ≤ a ∧ a ≤ 2*radius i := by
  induction N with
  | zero =>
    simp [radius] at hu
    exact ⟨0,by simp,by simpa [radius] using ha,by simp [radius]; linarith⟩
  | succ N ih =>
    rcases le_total a (radius N) with he|he
    · obtain ⟨i,hi,hl,hb⟩ := ih he
      exact ⟨i,mem_range.mpr (lt_trans (mem_range.mp hi) (Nat.lt_succ_self _)),hl,hb⟩
    exact ⟨N,by simp,he,hu.trans_eq (by unfold radius; rw [pow_succ',mul_comm 2])⟩

lemma ladder_hit (hf : Detects (sweep S) r f p H) (ht : 0 < t)
    (ha : 1 ≤ a) (hu : a ≤ radius N) {x : Space (n+2)} (hx : x ∈ S) :
    (t/2)^p * a^p ≤ ladder f p t N ((t*a) • x) := by
  obtain ⟨i,hi,hl,hb⟩ := dyadic_interval ha hu
  have hr := radius_pos' i
  have hta : 0 < t*radius i := by positivity
  have he := hf.hit ((t*radius i)⁻¹ • ((t*a) • x))
    ⟨x,hx,a/radius i,⟨(one_le_div hr).mpr hl,(div_le_iff₀ hr).mpr hb⟩,by
      rw [smul_smul,← div_eq_inv_mul,mul_div_mul_left _ _ ht.ne']⟩
  refine le_trans ?_ (single_le_sum (f := fun j => replica f p (t*radius j) ((t*a) • x))
    (fun j _ => mul_nonneg (pow_nonneg (mul_pos ht (radius_pos' j)).le _) (hf.nn _)) hi)
  simp only [replica,Pi.smul_apply,smul_eq_mul]
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by have := zero_le_one.trans ha; positivity)
    (by nlinarith : t/2*a ≤ t*radius i) p).trans (le_mul_of_one_le_right (by positivity) he)

lemma ladder_miss {u : ℝ} (hf : Detects (sweep S) r f p H) (hr : 2*r < u)
    {y : Space (n+2)} (hy : avoids S u y) (ht : 0 < t) (ha : 0 ≤ a) (N : ℕ) :
    ladder f p t N =ᶠ[𝓝 ((t*a) • y)] fun _ => 0 := by
  have he (i : ℕ) (_ : i ∈ range (N+1)) :
      ∀ᶠ x in 𝓝 ((t*a) • y), replica f p (t*radius i) x = 0 := by
    have hu := detector_miss hf hr hy
      (show 0 ≤ (t*radius i)⁻¹*(t*a) by have := radius_pos' i; positivity)
    rw [← smul_smul] at hu
    have hc : Continuous (fun x : Space (n+2) => (t*radius i)⁻¹ • x) := by fun_prop
    filter_upwards [hc.continuousAt.eventually hu] with x hx
    exact mul_eq_zero_of_right _ hx
  filter_upwards [((range (N+1)).eventually_all.mpr he)] with x hx
  exact sum_eq_zero hx

end TruthMines.RadialProjections
