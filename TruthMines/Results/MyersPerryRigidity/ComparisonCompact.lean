module
public import TruthMines.Results.MyersPerryRigidity.ComparisonClose
import TruthMines.Results.FiveDimDegenerateHawkingRigidity.PullbackCurvature5
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compact time sections and uniform control of values and radial rates. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open TruthMines.Core.Geometry.Lorentzian Filter Topology Matrix
namespace Comparison

variable {g g₀ : MetricField} {U U₀ : Set E} {x X : E} {R ε δ : ℝ}

def slice (R : ℝ) : Set E := {x | x 0 = 0} ∩ r ⁻¹' Icc 1 R

theorem compact_slice (R : ℝ) : IsCompact (slice R) := by
  have hc : IsClosed (slice R) :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_Icc.preimage Ref.continuous_r)
  refine (isCompact_closedBall (0:E) R).of_isClosed_subset hc ?_
  intro x hx
  have hr : 1 ≤ r x := hx.2.1
  have ht : x 0 = 0 := hx.1
  rw [Metric.mem_closedBall,dist_zero_right]
  apply le_trans _ (show r x ≤ R from hx.2.2)
  refine (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ r x)).mpr fun i => ?_
  simp only [Real.norm_eq_abs]
  have he := Ref.r_sq x
  fin_cases i <;> simp only [Fin.isValue,Fin.reduceFinMk,ht] <;>
    rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3),
      sq_nonneg (x 4)]

def shell (R : ℝ) := slice R ×ˢ Metric.closedBall (0:E) 1

theorem compact_shell (R : ℝ) : IsCompact (shell R) :=
  (compact_slice R).prod (isCompact_closedBall _ _)

theorem mem_shell (hx : x ∈ slice R) (hX : ‖X‖ ≤ 1) : (x,X) ∈ shell R :=
  ⟨hx,by simpa using hX⟩

/-- Uniform tube around the compact set of unperturbed data. -/
theorem uniform {A B : Type} [TopologicalSpace A] [NormedAddCommGroup B]
    {K : Set A} (hk : IsCompact K) (P : A → B → Prop)
    (hp : ∀ z ∈ K, ∀ᶠ p : A × B in 𝓝 (z,0), P p.1 p.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ∀ b, ‖b‖ < ε → P z b := by
  have hs : K ×ˢ ({0} : Set B) ⊆ interior {p : A × B | P p.1 p.2} := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain rfl : b = (0:B) := hb
    exact mem_interior_iff_mem_nhds.mpr (hp _ ha)
  obtain ⟨V,W,_,hw,hV,hW,hall⟩ :=
    generalized_tube_lemma hk isCompact_singleton isOpen_interior hs
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hW (mem_singleton 0)))
  exact ⟨ε,he,fun z hz b hb => (show (z,b) ∈ {p : A × B | P p.1 p.2} from interior_subset (hall
    (show (z,b) ∈ V ×ˢ W from ⟨hV hz,hε (by simpa using hb)⟩)))⟩

private def velocity (v : E × (I → Jet)) : Data := ((v.1,0),∑ i, v.1 i • v.2 i)

private theorem velocity_cont : Continuous velocity := by
  unfold velocity
  fun_prop

theorem rate_cont {p : (E × E) × Full} {f : Data → ℝ} (hf : ContDiffOn ℝ ∞ f good)
    (hp : (p.1,p.2.1) ∈ good) :
    ContinuousAt (fun z : (E × E) × Full => rate f z.1.1 z.1.2 z.2) p := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) good := hf.fderiv_of_isOpen open_good (by simp)
  have hc : ContinuousAt (fun z : (E × E) × Full => fderiv ℝ f (z.1,z.2.1)) p :=
    (hd.continuousOn.continuousAt (open_good.mem_nhds hp)).comp (f := fun z : (E × E) × Full => (z.1,z.2.1))
      (continuous_fst.prodMk continuous_snd.fst).continuousAt
  have hn : ContinuousAt Ref.n p.1.1 :=
    (contDiffOn_pi.mpr Ref.smooth_n).continuousOn.continuousAt (Ref.open_domain.mem_nhds hp.1)
  have hv : ContinuousAt (fun z : (E × E) × Full => velocity (Ref.n z.1.1,z.2.2)) p :=
    velocity_cont.continuousAt.comp ((hn.comp (f := fun z : (E × E) × Full => z.1.1) (continuous_fst.fst.continuousAt)).prodMk
      continuous_snd.snd.continuousAt)
  exact hc.clm_apply hv

private theorem small_error (h₀ : StationaryVacuum g₀ U₀)
    (f : (E × E) × Full → ℝ) (hf : ∀ p, (p.1,p.2.1) ∈ good → ContinuousAt f p)
    (R : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ shell R, ∀ u : Full, ‖u‖ < ε →
      |f (z,full g₀ z.1+u) - f (z,full g₀ z.1)| < δ := by
  refine uniform (compact_shell R)
    (fun z u => |f (z,full g₀ z.1+u) - f (z,full g₀ z.1)| < δ) ?_
  intro z hz
  let p : (E × E) × Full := (z,0)
  have hx : 1 ≤ r z.1 := hz.1.2.1
  have hg : ContinuousAt (fun q : (E × E) × Full => full g₀ q.1.1) p :=
    ((cd_full h₀).continuousOn.continuousAt (h₀.domain.mem_nhds (h₀.covers _ hx))).comp
      (f := fun z : (E × E) × Full => z.1.1) (x := p) (g := full g₀) (continuous_fst.fst.continuousAt)
  have h₁ : ContinuousAt (fun q : (E × E) × Full => f (q.1,full g₀ q.1.1 + q.2)) p := by
    refine ContinuousAt.comp (f := fun q : (E × E) × Full => (q.1,full g₀ q.1.1+q.2))
      (hf _ ?_) (continuous_fst.continuousAt.prodMk (hg.add continuous_snd.continuousAt))
    simp only [p,add_zero]
    exact valid h₀ hx z.2
  have h₂ : ContinuousAt (fun q : (E × E) × Full => f (q.1,full g₀ q.1.1)) p :=
    ContinuousAt.comp (f := fun q : (E × E) × Full => (q.1,full g₀ q.1.1))
      (hf _ (valid h₀ hx z.2)) (continuous_fst.continuousAt.prodMk hg)
  exact (h₁.sub h₂).abs.eventually (Iio_mem_nhds (by simp [p,hδ]))

theorem uniform_value (h₀ : StationaryVacuum g₀ U₀) {f : Data → ℝ}
    (hf : ContDiffOn ℝ ∞ f good) (R : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g U, StationaryVacuum g U → Close g g₀ R ε →
      ∀ x ∈ slice R, ∀ X : E, ‖X‖ ≤ 1 → |f (state g x X) - f (state g₀ x X)| < δ := by
  obtain ⟨e,he,hb⟩ := small_error h₀ (fun p => f (p.1,p.2.1))
    (fun p hp => (hf.continuousOn.continuousAt (open_good.mem_nhds hp)).comp
      (f := fun z : (E × E) × Full => (z.1,z.2.1))
      (continuous_fst.prodMk continuous_snd.fst).continuousAt) R hδ
  refine ⟨e,he,fun g U h hc x hx X hX => ?_⟩
  have hd := close_jet h h₀ he hc hx.2.1 hx.2.2
  have hsmall : ‖(jet g x - jet g₀ x,(0:I → Jet))‖ < e := by
    rw [Prod.norm_def,max_lt_iff,norm_zero]
    exact ⟨hd,he⟩
  have H := hb _ (mem_shell hx hX) _ hsmall
  simp only [full,Prod.fst_add,add_sub_cancel] at H
  exact H

theorem uniform_rate (h₀ : StationaryVacuum g₀ U₀) {f : Data → ℝ}
    (hf : ContDiffOn ℝ ∞ f good) (R : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g U, StationaryVacuum g U → Close g g₀ R ε →
      ∀ x ∈ slice R, r x ≤ 2 → ∀ X : E, ‖X‖ ≤ 1 →
        |rate f x X (full g x) - rate f x X (full g₀ x)| < δ := by
  obtain ⟨e,he,hb⟩ := small_error h₀ (fun p => rate f p.1.1 p.1.2 p.2)
    (fun _ hp => rate_cont hf hp) R hδ
  refine ⟨e,he,fun g U h hc x hx h₂ X hX => ?_⟩
  have hd := close_full h h₀ he hc hx.2.1 hx.2.2 h₂
  have H := hb _ (mem_shell hx hX) _ hd
  dsimp only at H
  rw [add_sub_cancel] at H
  exact H

end Comparison

end TruthMines.Results.MyersPerryRigidity
