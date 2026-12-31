module

public import TruthMines.Results.Zolotarev.GridPrice

/-!
# Small projection costs for every sufficiently fine scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

theorem scales {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ c C κ : ℝ, 0 < c ∧ 0 < C ∧ 0 < κ ∧ ∀ h : ℝ, 0 < h → h ≤ κ →
      ∃ μ ν : Measure (Space (n+1)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        Inside μ 1 ∧ Inside ν 1 ∧
        Projected μ ν (k+1) (C * h^(((k+1:ℕ):ℝ) + loss (n+1))) ∧
        ∃ f, Smooth f (k+1) 1 ∧ c * h^(k+1) ≤ gap μ ν f := by
  let d := n+1
  let r := k+(d+1)
  obtain ⟨H,hH,hbell⟩ := bell_bound d (k+1)
  obtain ⟨κ,hk,hw,hc⟩ := choose_scale d r (Nat.succ_pos n)
  refine ⟨gain d r (k+1) H,multiplier d n κ,κ,gain_pos _ _ _ hH,
    multiplier_pos _ _ hk,hk,fun h hh hu => ?_⟩
  obtain ⟨m,hm,hl,hr⟩ := last_grid hn hh hu d
  let : NeZero m := ⟨hm.ne'⟩
  have hw' := (mul_le_mul_of_nonneg_left (grid_width hn hh hk hm hl)
    (width_pos d r).le).trans hw
  have hc' := (mul_le_mul_of_nonneg_left hl (crowding_pos d r).le).trans hc
  rw [← factor_count hm n h] at hc'
  obtain ⟨μ,ν,hμ,hν,hi,hj,hs,hf⟩ :=
    family (fun i : Labels n m => grid_normal i) hh hm grid_separated k hw' hc' hH hbell
  exact ⟨μ,ν,hμ,hν,hi,hj,projected_mono hs (grid_price hh hk hm hr _),hf⟩

lemma example_scale {p d : ℕ} (hp : 0 < p) {C D κ : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hk : 0 < κ) (hu : D ≤ C * κ^((p:ℝ) + loss d)) :
    ∃ h : ℝ, 0 < h ∧ h ≤ κ ∧ C * h^((p:ℝ)+loss d) = D ∧
      D^exponent d p / C^exponent d p = h^p := by
  let a := (p:ℝ)+loss d
  have ha : 0 < a := by unfold a loss; positivity
  have ht := div_pos hD hC
  refine ⟨(D/C)^a⁻¹,by positivity,?_,?_,?_⟩
  · have hb : D/C ≤ κ^a := (div_le_iff₀' hC).mpr hu
    exact (Real.rpow_le_rpow ht.le hb (inv_pos.mpr ha).le).trans_eq
      (Real.rpow_rpow_inv hk.le ha.ne')
  · change C * ((D/C)^a⁻¹)^a = D
    rw [Real.rpow_inv_rpow ht.le ha.ne',mul_div_cancel₀ _ hC.ne']
  rw [← Real.div_rpow hD.le hC.le,← Real.rpow_mul_natCast ht.le]
  congr 1
  rw [exponent_eq d hp]
  unfold a loss
  field_simp

end Plates

end TruthMines.Zolotarev
