module

public import TruthMines.Core.Probability.StatMech.Potts.BoundaryInfluence
public import TruthMines.Core.Probability.StatMech.Potts.PhaseTransition

/-!
# Uniform convergence without spontaneous magnetization

If the spontaneous magnetization of the Potts model vanishes at every site, then the probability of
every local event converges as the volume increases, uniformly in the boundary condition
(`exists_forall_eventually_abs_sub_le`). In this file the spins form an abelian group, and the
magnetization is that of the spin `0`. The general case is in `Potts/GibbsMeasures.lean`.

Reference: M. Aizenman, J. T. Chayes, L. Chayes and C. M. Newman, *J. Phys. A* 20 (1987) L313–L318.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Filter Topology

variable {V S : Type*} {G : SimpleGraph V} [G.LocallyFinite] [Countable V] [Fintype S]
  [MeasurableSpace S] [MeasurableSingletonClass S] {β : ℝ} {A : Set (V → S)}

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem one_lt_card' [Nontrivial S] : (1 : ℝ) < Fintype.card S := by
  exact_mod_cast Fintype.one_lt_card (α := S)

variable [AddCommGroup S] [Nontrivial S]

/-- If the spontaneous magnetization at `x` vanishes, the probability that `x` is joined to the
outside tends to `0`. -/
theorem tendsto_outerMass_div (hβ : 0 ≤ β) {x : V}
    (hM : spontaneousMagnetization G β (0 : S) x = 0) :
    Tendsto (fun Λ : Finset V ↦ outerMass G Λ (Real.exp β - 1) (0 : V → S) x /
      openMass Λ (Real.exp β - 1) (0 : V → S) (edgesMeeting G Λ).powerset) atTop (𝓝 0) := by
  have hq := one_lt_card' (S := S)
  have hq' : (1 : ℝ) - 1 / Fintype.card S ≠ 0 :=
    (sub_pos.2 ((div_lt_one (by linarith)).2 hq)).ne'
  have h := ((tendsto_pottsMeasure (G := G) hβ (0 : S) x).sub_const
    (1 / (Fintype.card S : ℝ))).div_const (1 - 1 / (Fintype.card S : ℝ))
  rw [hM, add_zero, sub_self, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop {x}] with Λ hΛ
  have h₁ := measureReal_pottsMeasure_zero (G := G) (S := S) β (Finset.singleton_subset_iff.1 hΛ)
  change ((pottsMeasure G Λ β (0 : V → S)).real {σ | σ x = 0} - _) / _ = _
  rw [h₁, add_sub_cancel_left, mul_div_cancel_left₀ _ hq']

/-- Without spontaneous magnetization, the means of a character converge, uniformly in the boundary
condition. -/
theorem exists_forall_eventually_norm_sub_le (hβ : 0 ≤ β)
    (hM : ∀ x, spontaneousMagnetization G β (0 : S) x = 0) {Δ : Finset V}
    (ψ : AddChar (Δ → S) ℂ) : ∃ a : ℂ, ∀ δ > 0, ∀ᶠ Λ : Finset V in atTop, ∀ η : V → S,
      ‖openSum Λ (Real.exp β - 1) η (edgesMeeting G Λ).powerset (spinCharacter Δ ψ) /
        openMass Λ (Real.exp β - 1) η (edgesMeeting G Λ).powerset - a‖ ≤ δ := by
  set t := Real.exp β - 1
  have ht : 0 ≤ t := sub_nonneg.2 (Real.one_le_exp hβ)
  obtain ⟨a, ha, hlim⟩ := exists_freeMean_limit G ht ψ
  refine ⟨a, fun δ hδ ↦ ?_⟩
  obtain ⟨Λ₀, hΔ, hL⟩ := hlim (δ / 2) (by positivity)
  have hr := tendsto_finsetSum Λ₀ fun x _ ↦ tendsto_outerMass_div (G := G) hβ (hM x)
  rw [Finset.sum_const_zero] at hr
  filter_upwards [eventually_ge_atTop Λ₀, hr.eventually (gt_mem_nhds (by positivity : 0 < δ / 4))]
    with Λ hΛ hsum η
  have hZ := openMass_pos (G := G) Λ β η
  have hZ₀ := openMass_pos (G := G) Λ β (0 : V → S)
  have h₁ := norm_openSum_sub_le (G := G) ht ψ ha hΔ hΛ (fun W h h' ↦ hL W Λ h h') η
  have h₂ : ∑ x ∈ Λ₀, outerMass G Λ t η x ≤
      (∑ x ∈ Λ₀, outerMass G Λ t (0 : V → S) x /
        openMass Λ t (0 : V → S) (edgesMeeting G Λ).powerset) *
          openMass Λ t η (edgesMeeting G Λ).powerset := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hZ₀]
    exact outerMass_mul_le ht η (hΛ hx)
  have hZ' : (openMass Λ t η (edgesMeeting G Λ).powerset : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hZ.ne'
  rw [div_sub' hZ', norm_div, Complex.norm_of_nonneg hZ.le, div_le_iff₀ hZ, mul_comm _ (a : ℂ)]
  refine h₁.trans ?_
  have h₃ := mul_le_mul_of_nonneg_right hsum.le hZ.le
  linarith

/-- Without spontaneous magnetization, the probabilities of local events converge, uniformly in the
boundary condition. -/
theorem exists_forall_eventually_abs_sub_le (hβ : 0 ≤ β)
    (hM : ∀ x, spontaneousMagnetization G β (0 : S) x = 0) {F : Finset V}
    (hA : DependsOn (· ∈ A) (F : Set V)) :
    ∃ c : ℝ, ∀ ε > 0, ∀ᶠ Λ : Finset V in atTop, ∀ η : V → S,
      |(pottsMeasure G Λ β η).real A - c| ≤ ε := by
  classical
  obtain ⟨b, hb⟩ := exists_pottsMeasure_real_eq_sum (S := S) hA
  choose a ha using fun ψ : AddChar (F → S) ℂ ↦
    exists_forall_eventually_norm_sub_le (G := G) hβ hM ψ
  refine ⟨(∑ ψ, b ψ * a ψ).re, fun ε hε ↦ ?_⟩
  set C := ∑ ψ, ‖b ψ‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  filter_upwards [eventually_all.2 fun ψ ↦ ha ψ (ε / (C + 1)) (by positivity)] with Λ hΛ η
  have h₁ : (pottsMeasure G Λ β η).real A - (∑ ψ, b ψ * a ψ).re =
      (((pottsMeasure G Λ β η).real A : ℂ) - ∑ ψ, b ψ * a ψ).re := by simp
  rw [h₁]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hb, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ ψ, ‖b ψ‖ * (ε / (C + 1)) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ ↦ by
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hΛ ψ η) (norm_nonneg _))
    _ = C * (ε / (C + 1)) := by rw [Finset.sum_mul]
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end TruthMines.Core.Probability.StatMech
