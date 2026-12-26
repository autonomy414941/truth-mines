module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereAlgebra

/-!
# Convergence of smooth approximations in the spherical Sobolev scale
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Superposition


variable {ι : Type*} {l : Filter ι} {s r : ℕ} {u v : ι → SmoothSphereFn}

/-- A limit in the completion. No smoothness of the limit is required. -/
def Converges (s : ℕ) (l : Filter ι) (u : ι → SmoothSphereFn) : Prop :=
  ∃ f, Tendsto (fun a => smoothToSphereH s (u a)) l (𝓝 f)

namespace Converges

lemma lower (h : Converges s l u) (hr : r ≤ s) : Converges r l u := by
  obtain ⟨f,hf⟩ := h
  refine ⟨sphereIncl s r hr f, ?_⟩
  simpa only [Function.comp_def, sphereIncl_smooth] using
    ((sphereIncl s r hr).continuous.tendsto f).comp hf

lemma kill (h : Converges (s+1) l u) (j : Fin 3) :
    Converges s l (fun a => killL j (u a)) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨killLH j s f, ?_⟩
  simpa only [Function.comp_def, killLH_smooth] using
    ((killLH j s).continuous.tendsto f).comp hf

lemma mul (h : Converges s l u) (k : Converges s l v) (hs : 3 ≤ s) :
    Converges s l (fun a => u a * v a) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  refine ⟨sphereMulCLM s hs f g, ?_⟩
  have hc : Continuous (fun p : SphereH s × SphereH s => sphereMulCLM s hs p.1 p.2) :=
    ((sphereMulCLM s hs).continuous.comp continuous_fst).clm_apply continuous_snd
  simpa only [Function.comp_def, sphereMulCLM_smooth] using
    (hc.tendsto (f,g)).comp (hf.prodMk_nhds hg)

lemma sum {I : Type*} [Fintype I] {w : ι → I → SmoothSphereFn}
    (h : ∀ i, Converges s l (fun a => w a i)) :
    Converges s l (fun a => ∑ i, w a i) := by
  unfold Converges at h
  choose f hf using h
  refine ⟨∑ i, f i, ?_⟩
  change Tendsto (fun a => smoothToSphereHLM s (∑ i, w a i)) _ _
  simp only [map_sum, smoothToSphereHLM_apply]
  exact tendsto_finsetSum _ fun i _ => hf i

lemma diff_sq (h : Converges s l u) :
    Tendsto (fun p : ι × ι => ‖smoothToSphereH s (u p.1 - u p.2)‖^2)
      (l ×ˢ l) (𝓝 0) := by
  obtain ⟨f,hf⟩ := h
  simpa only [Function.comp_def, smoothToSphereH_sub, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    using (((hf.comp tendsto_fst).sub (hf.comp tendsto_snd)).norm.pow 2)

lemma of_diff_sq [l.NeBot] (h :
    Tendsto (fun p : ι × ι => ‖smoothToSphereH s (u p.1 - u p.2)‖^2)
      (l ×ˢ l) (𝓝 0)) : Converges s l u := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [cauchy_map_iff', Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds (pow_pos hε 2))] with p hp
  simp only [smoothToSphereH_sub] at hp ⊢
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hp

/-- Reassemble one step of the Sobolev norm from the three Killing derivatives. -/
lemma succ [l.NeBot] (h : Converges s l u)
    (k : ∀ j, Converges s l (fun a => killL j (u a))) : Converges (s+1) l u := by
  apply of_diff_sq
  have hk := tendsto_finsetSum (Finset.univ : Finset (Fin 3))
    (fun j _ => (k j).diff_sq)
  simp only [norm_sq_sphereH_succ, sphereIncl_smooth, killLH_smooth, map_sub]
  simpa only [Finset.sum_const_zero, add_zero] using h.diff_sq.add hk

end Converges

end TruthMines.SubextremalKerrHorizonGluing.Superposition
