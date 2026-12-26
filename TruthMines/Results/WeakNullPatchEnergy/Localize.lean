module

public import TruthMines.Results.WeakNullPatchEnergy.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Localizing in the attached chart -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Chart

variable {Y : Chart} {p : Event} {r δ : ℝ}

lemma capped_zero : (0 : Event) ∈ capped := by
  simp [capped, disc, seg]

lemma box_norm (hp : p ∈ box r) : ‖p‖ ≤ r := by
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨hp.1.1, hp.1.2.le.trans (by linarith [hp.1.1, hp.1.2])⟩)
    (max_le (disc_iff.mp hp.2.1) (seg_iff.mp hp.2.2))

lemma box_from_nhds {s : Set Event} (hs : s ∈ 𝓝[capped] (0 : Event)) :
    ∃ d ∈ Ioc (0 : ℝ) 1, box d ⊆ s := by
  obtain ⟨ε, he, h⟩ := Metric.mem_nhdsWithin_iff.mp hs
  refine ⟨min 1 (ε / 2), ⟨by positivity, min_le_left _ _⟩, fun p hp => h ?_⟩
  refine ⟨?_, slab_capped (box_slab (min_le_left _ _) hp)⟩
  rw [mem_ball, dist_zero_right]
  exact (box_norm hp).trans_lt ((min_le_right _ _).trans_lt (by linarith))

def trunc (δ : ℝ) : Set Event :=
  closedBall (0 : Event) (1/2) ∩ {p | p.1 ≤ -δ}

lemma trunc_compact (δ : ℝ) : IsCompact (trunc δ) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_fst continuous_const)

lemma trunc_near (hp : p ∈ trunc δ) : -1 < p.1 := by
  have h : ‖p‖ ≤ 1/2 := by simpa using hp.1
  linarith [(abs_le.mp ((abs_v p).trans h)).1]

lemma trunc_interior (hd : 0 < δ) : trunc δ ⊆ interior slab := by
  intro p hp
  have h : ‖p‖ ≤ 1/2 := by simpa using hp.1
  have hu := abs_le.mp ((abs_u p).trans h)
  rw [mem_interior_iff_mem_nhds]
  refine prod_mem_nhds (Ico_mem_nhds (trunc_near hp) (hp.2.trans_lt (by linarith)))
    (prod_mem_nhds (closedBall_mem_nhds_of_mem ?_) (Icc_mem_nhds (by linarith) (by linarith)))
  rw [mem_ball, dist_zero_right]
  linarith [norm_x p]

/-- A cutoff in the extension chart, pulled back to the source. Its derivative
along the vertical is bounded independently of the size of the transition. -/
structure Marker (Y : Chart) where
  φ : Event → ℝ
  r : ℝ
  B : ℝ
  hr : r ∈ Ioc (0 : ℝ) 1
  hB : 0 ≤ B
  nonneg : ∀ p, 0 ≤ φ p
  upper : ∀ p, φ p ≤ 1
  smooth : ∀ p ∈ slab, ContDiffAt ℝ ∞ φ p
  one : ∀ p ∈ box r, φ p = 1
  zero : ∀ p ∈ slab, p ∉ closedBall (0 : Event) (1/2) → φ =ᶠ[𝓝 p] fun _ => 0
  deriv : ∀ p ∈ slab, fderiv ℝ φ p (vertical Y p) ≤ B

lemma marker_exists (hY : Attached Y) : Nonempty (Marker Y) := by
  let S := capped \ ball (0 : Event) (1/2)
  have hK : IsCompact (Y '' S) :=
    (capped_compact.diff isOpen_ball).image_of_continuousOn
      (hY.continuous.mono sdiff_subset)
  have hz : Y 0 ∉ Y '' S := by
    rintro ⟨p, hp, he⟩
    have h := hY.injective hp.1 capped_zero he
    exact hp.2 (h.symm ▸ mem_ball_self (by norm_num))
  obtain ⟨ε, he, hε⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hK.isClosed.isOpen_compl.mem_nhds hz)
  let f : ContDiffBump (Y 0) := ⟨ε/2, ε, by positivity, by linarith⟩
  obtain ⟨r, hr, hr'⟩ := box_from_nhds
    ((hY.continuous _ capped_zero).preimage_mem_nhdsWithin
      (closedBall_mem_nhds _ f.rIn_pos))
  have hc : ContDiff ℝ ∞ (f : Event → ℝ) := f.contDiff
  have ht : Continuous (fun z => fderiv ℝ (f : Event → ℝ) z ((1, 0, 0) : Event)) :=
    (hc.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  obtain ⟨M, hM⟩ := (capped_compact.image_of_continuousOn hY.continuous).exists_bound_of_continuousOn
    ht.continuousOn
  refine ⟨⟨f ∘ Y, r, |M|, hr, abs_nonneg _, fun _ => f.nonneg, fun _ => f.le_one,
    fun z hz' => hc.contDiffAt.comp z (hY.smooth _ hz'),
    fun z hz' => f.one_of_mem_closedBall (hr' hz'), ?_, ?_⟩⟩
  · intro z hz' hn
    have hzs : z ∈ S := ⟨slab_capped hz', fun h => hn (ball_subset_closedBall h)⟩
    have hyz : Y z ∉ tsupport (f : Event → ℝ) := by
      rw [f.tsupport_eq]
      exact fun h => hε h (mem_image_of_mem Y hzs)
    exact (hY.smooth _ hz').continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hyz)
  · intro p hp
    rw [fderiv_comp _ (hc.differentiable (by simp) _) ((hY.smooth _ hp).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,
      show fderiv ℝ Y p (vertical Y p) = _ from hY.vertical_id hp]
    exact (le_abs_self _).trans ((hM _ (mem_image_of_mem Y (slab_capped hp))).trans (le_abs_self _))


/-- Cut off the face from the past with a favorable sign on every vertical. -/
def mask (δ v : ℝ) : ℝ := Real.smoothTransition ((-v - δ) / δ)

lemma mask_smooth (δ : ℝ) : ContDiff ℝ ∞ (mask δ) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma mask_nonneg (δ v : ℝ) : 0 ≤ mask δ v := Real.smoothTransition.nonneg _
lemma mask_le_one (δ v : ℝ) : mask δ v ≤ 1 := Real.smoothTransition.le_one _

lemma mask_one (hd : 0 < δ) {v : ℝ} (hv : v ≤ -(2*δ)) :
    mask δ v = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))

lemma mask_zero (hd : 0 < δ) {v : ℝ} (hv : -δ ≤ v) : mask δ v = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)

lemma mask_decreasing (hd : 0 < δ) (v : ℝ) : deriv (mask δ) v ≤ 0 := by
  have hm : Antitone (mask δ) := fun x y h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hd.le)
  exact hm.deriv_nonpos

lemma Marker.cutoff_zero (M : Marker Y) (hd : 0 < δ) (hp : p ∈ slab) (hn : p ∉ trunc δ) :
    ∀ᶠ z in 𝓝 p, M.φ z = 0 ∨ mask δ z.1 = 0 := by
  by_cases h : p ∈ closedBall (0 : Event) (1/2)
  · have hh : -δ < p.1 := lt_of_not_ge (fun h' => hn ⟨h, h'⟩)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hh)] with z hz
    exact Or.inr (mask_zero hd (le_of_lt hz))
  filter_upwards [M.zero _ hp h] with z hz
  exact Or.inl hz
end TruthMines.Results.WeakNullPatchEnergy

