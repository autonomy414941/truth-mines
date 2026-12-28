module

public import TruthMines.Results.FiveBody.CollisionFit

/-!
# One measurable collision cover for all choices of the other pair
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B U D K R : ℝ} {q u : Config ι} {i j : ι}

def collisionCover (hm : ∀ i, 0 < m i) (K R : ℝ) :=
  ⋃ e : Fin 5 ≃ ι, twinWindow hm e K R

lemma measurable_cover (hm : ∀ i, 0 < m i) (K R : ℝ) :
    MeasurableSet (collisionCover hm K R) := by
  classical
  exact MeasurableSet.iUnion fun e => measurable_twinWindow hm e K R

lemma cover_volume (hm : ∀ i, 0 < m i) (hk : 0 < K) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ R : ℝ, 0 < R →
      volume (collisionCover hm K R) ≤ c * ENNReal.ofReal (R^2) := by
  classical
  choose c hc h using fun e => twin_bound hm e hk
  refine ⟨∑ e, c e,ENNReal.sum_ne_top.mpr (fun e _ => hc e),fun R hR => ?_⟩
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype,Finset.sum_mul]
  exact Finset.sum_le_sum fun e _ => h e R hR

lemma Guard.collision (h : Guard hm d B q u) (hu : SpeedCap m B U) (hD : ‖q‖ ≤ D)
    (hf : Fit hm d B U D K) (e : Fin 5 ≃ ι) (hij : i ≠ j) (hr : ‖q j-q i‖ ≤ R)
    (hd : R ≤ d) :
    (q,u) ∈ collisionCover hm K R ∧ ‖u j-u i‖^2 * ‖q j-q i‖ ≤ K^2 := by
  obtain ⟨p,rfl,rfl,ha,hb⟩ := h.order e hij (hr.trans hd)
  obtain ⟨h₁,h₂,h₃⟩ := h.fits hu hD hf hij hr (Or.inl (hr.trans hd))
  obtain ⟨h₄,h₅,_⟩ := h.fits hu hD hf (p.injective.ne (by decide : (3:Fin 5) ≠ 4))
    ((positions_separation hD _ _).trans hf.diam) hb
  refine ⟨mem_iUnion.mpr ⟨p,?_⟩,h₃⟩
  simp only [twinWindow,mem_preimage,mem_prod]
  refine ⟨?_,h₅,h₂⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by linarith [hf.size])).mpr
  intro k
  fin_cases k
  · exact h₁
  · have hh : ‖(q (p 2),u (p 2))‖ ≤ K := by
      rw [Prod.norm_def]
      exact max_le (((norm_le_pi_norm q (p 2)).trans hD).trans hf.pos)
        ((hu.single h (p 2) ha).trans hf.vel)
    exact hh
  · exact h₄

end TruthMines.FiveBody
