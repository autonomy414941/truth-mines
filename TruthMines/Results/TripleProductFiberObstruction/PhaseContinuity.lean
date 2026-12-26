/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.SectionIsometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong continuity for the whole Mellin spectrum

The conductors of the testing characters need not be bounded. Use
dominated convergence in the scalar multiplicity space for each fixed
vector. This gives the required measurable family on the inducing torus.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory Filter
open scoped Topology

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y}

private lemma norm_square (g : Multiplicity ν) :
    ‖g‖^2 = ∫ y, ‖g y‖^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma strong_continuous (m : Label → Y → ℂ)
    (hm : ∀ p, AEStronglyMeasurable (m p) ν) (hn : ∀ p y, ‖m p y‖ = 1)
    (hc : ∀ y, Continuous (fun p => m p y))
    (A : Label → Multiplicity ν →ₗᵢ[ℂ] Multiplicity ν)
    (ha : ∀ p f, ∀ᵐ y ∂ν, A p f y = m p y * f y)
    (f : Multiplicity ν) : Continuous (fun p => A p f) := by
  let F (p : Label × Label) (y : Y) := ‖m p.1 y * f y - m p.2 y * f y‖ ^ 2
  have he (p : Label × Label) :
      dist (A p.1 f) (A p.2 f) ^ 2 = ∫ y, F p y ∂ν := by
    rw [dist_eq_norm, norm_square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A p.1 f) (A p.2 f), ha p.1 f, ha p.2 f] with y h h₁ h₂
    dsimp only [F]
    rw [h, Pi.sub_apply, h₁, h₂]
  have H : Continuous fun p : Label × Label => ∫ y, F p y ∂ν := by
    apply continuous_of_dominated (bound := fun y => 4 * ‖f y‖^2)
    · intro p
      have hf := Lp.aestronglyMeasurable f
      exact (((hm p.1).mul hf).sub ((hm p.2).mul hf)).norm.pow 2
    · intro p
      apply Eventually.of_forall
      intro y
      dsimp [F]
      rw [abs_of_nonneg (sq_nonneg _)]
      have h := norm_sub_le (m p.1 y * f y) (m p.2 y * f y)
      rw [norm_mul,norm_mul,hn,hn,one_mul] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
    · have hf : MemLp (fun y => f y) (↑(2 : ℕ)) ν := by simpa using Lp.memLp f
      exact (hf.integrable_norm_pow (by decide)).const_mul 4
    · apply Eventually.of_forall
      intro y
      exact ((((hc y).comp continuous_fst).mul continuous_const).sub
        (((hc y).comp continuous_snd).mul continuous_const)).norm.pow 2
  rw [continuous_iff_continuous_dist]
  simpa only [← he, Real.sqrt_sq (dist_nonneg)] using H.sqrt

public theorem phase_family {μ : Measure Label} (m : Label → Y → ℂ)
    (hm : ∀ p, AEStronglyMeasurable (m p) ν) (hn : ∀ p y, ‖m p y‖ = 1)
    (hc : ∀ y, Continuous (fun p => m p y)) :
    ∃ T : Sections μ ν →ₗᵢ[ℂ] Sections μ ν,
      ∀ f, ∀ᵐ p ∂μ, ∀ᵐ y ∂ν, T f p y = m p y * f p y := by
  choose A ha using fun p => phase_isometry (m p) (hm p) (hn p)
  have H (f : Sections μ ν) : AEStronglyMeasurable (fun p => A p (f p)) μ := by
    have h : Continuous (Function.uncurry (fun p v => A p v)) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨p,v⟩
      rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
      have hp := ((strong_continuous m hm hn hc A ha v).comp continuous_fst).tendsto
        (p,v)
      have hv := continuous_snd.tendsto (p,v)
      rw [tendsto_iff_dist_tendsto_zero] at hp hv
      apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using hv.add hp)
      rintro ⟨q,w⟩
      exact (dist_triangle (A q w) (A q v) (A p v)).trans_eq
        (by rw [(A q).isometry.dist_eq])
    exact h.comp_aestronglyMeasurable₂ continuous_id.aestronglyMeasurable
      (Lp.aestronglyMeasurable f)
  obtain ⟨T,hT⟩ := fiber_isometry A H
  refine ⟨T,fun f => ?_⟩
  filter_upwards [hT f] with p hp
  rw [hp]
  exact ha p _

end TruthMines.Results.TripleProductFiberObstruction
