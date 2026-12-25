module

public import TruthMines.Results.DiffusionSingularity.Positive
public import TruthMines.Results.DiffusionSingularity.Smooth
public import TruthMines.Results.DiffusionSingularity.Differentiate
public import TruthMines.Results.DiffusionSingularity.Statement

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Set Filter Topology Real Site
open scoped ContDiff

theorem trajectory_neumann (n : ℕ) (i : Species) {t x : ℝ} (ht : t < finish)
    (hx : x = -π ∨ x = π) : HasDerivAt (trajectory n i t) 0 x := by
  apply (lifted_space n x (profile i) ht).congr_deriv
  rcases hx with rfl|rfl <;> simp

theorem initial_compatible (n : ℕ) : Compatible (fun i => trajectory n i 0) := by
  exact fun i => ⟨initial_smooth _ _, fun x _ => trajectory_pos n x finish_pos le_rfl i,
    trajectory_neumann n i finish_pos (.inl rfl), trajectory_neumann n i finish_pos (.inr rfl)⟩

theorem trajectory_smooth (n : ℕ) (i : Species) {t x : ℝ} (ht : t < finish) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => trajectory n i q.1 q.2) (t,x) :=
  lifted_smooth _ _ ht

theorem trajectory_classical (n : ℕ) (L : List (Exchange Species))
    (hl : ∀ r ∈ L, r.src.length = order n + 1 ∧ r.dst.length = order n + 1)
    (hf : ∀ p : Coord, p.n = n → ∀ i, field L (fun j => X j p) i = F i p) :
    ClassicalSolution diff L finish (trajectory n) := by
  constructor
  · intro i q hq
    exact (trajectory_smooth n i (x := q.2) hq.1.2).continuousAt.continuousWithinAt
  · exact fun i _ ht _ hx => (trajectory_neumann n i ht.2 hx).hasDerivWithinAt
  · exact fun i _ ht x _ => ⟨(lifted_space n x _ ht.2).differentiableAt,
      (lifted_lap n x _ ht.2).differentiableAt⟩
  · intro i t ht x _
    apply (lifted_time n x (profile i) ht.2).congr_deriv
    have he : field L (state (trajectory n) t x) i =
        amplitude n t x / radius t x * F i (point n t x) := by
      change field L (fun j => amplitude n t x * X j (point n t x)) i = _
      rw [field_scaled hl, homogeneous_factor n x ht.2, hf _ rfl]
    rw [he,trajectory,(lifted_lap n x (profile i) ht.2).deriv]
    simp only [F,Form.residual,Pi.sub_apply,Pi.mul_apply,c_apply]
    ring

/-- At the interior point x = 0 the anchor is exactly the inverse
power of the remaining time. -/
theorem trajectory_blowup (n : ℕ) :
    Tendsto (fun t => trajectory n low t 0) (𝓝[<] finish) atTop := by
  have hr : Tendsto remaining (𝓝[<] finish) (𝓝 0) := by
    change Tendsto (fun t => finish-t) _ _
    simpa using (tendsto_const_nhds (x := finish)).sub
      (show Tendsto (fun x => x) (𝓝[<] finish) (𝓝 finish) from nhdsWithin_le_nhds)
  have he : Tendsto (fun t => (remaining t)^exponent n) (𝓝[<] finish) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hr.rpow_const_nhds_zero (exponent_pos n),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact rpow_pos_of_pos (sub_pos.mpr ht) _
  simpa [trajectory,profile,lifted,amplitude,power,radius,Pi.inv_def] using
    he.inv_tendsto_nhdsGT_zero

end TruthMines.Results.DiffusionSingularity
