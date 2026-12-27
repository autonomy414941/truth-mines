module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FusedSpinNetwork
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Simultaneous conditional minimization with frozen spins

The row bounds are evaluated on the full graph, including the frozen
neighbors. The contraction acts in the sup metric on the free spins.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.FusedSpin

open scoped InnerProductSpace NNReal Classical

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Network.update (M : Network ι E) (A : Set ι) (x z : ι → E) (i : ι) : E :=
  if i ∈ A then dir (M.force z i) else x i

def Params.rate (p : Params) := (1+p.ρ)⁻¹

theorem Params.rate_pos (p : Params) : 0 < p.rate :=
  inv_pos.mpr (add_pos zero_lt_one p.extra)

theorem Params.rate_lt (p : Params) : p.rate < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith only [p.extra])

omit [Fintype ι] in
theorem caps_closed (p : Params) (A : Set ι) (x : ι → E) : IsClosed (caps p A x) := by
  let S (i : ι) : Set (ι → E) := {z | ‖z i‖ = 1} ∩ {z | p.c ≤ ⟪x i,z i⟫_ℝ} ∩
    {z | i ∉ A → z i = x i}
  have he : caps p A x = ⋂ i, S i := by
    ext z
    simp only [caps, S, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, and_assoc]
  rw [he]
  apply isClosed_iInter
  intro i
  refine IsClosed.inter (IsClosed.inter (isClosed_eq (continuous_apply i).norm continuous_const)
    (isClosed_le continuous_const (continuous_const.inner (continuous_apply i)))) ?_
  by_cases hi : i ∈ A
  · simp [hi]
  · simpa [hi] using (isClosed_eq (continuous_apply i) (continuous_const (y := x i)) :
      IsClosed {z : ι → E | z i = x i})

namespace Cert

variable {M : Network ι E} {p : Params} {A : Set ι} {x z u : ι → E} (H : Cert M p A x)

include H

theorem maps : Set.MapsTo (M.update A x) (caps p A x) (caps p A x) := by
  intro z hz i
  by_cases hi : i ∈ A
  · have hl := H.lower hz hi
    have hp : 0 < ‖M.force z i‖ := by nlinarith only [hl, p.mpos, p.extra, M.row_nonneg i]
    rw [Network.update, ite_eq_left hi]
    exact ⟨norm_dir hp, H.dir_cap hz hi, fun f => (f hi).elim⟩
  · rw [Network.update, ite_eq_right hi]
    exact H.mem_caps i

theorem contraction (hz : z ∈ caps p A x) (hu : u ∈ caps p A x) :
    dist (M.update A x z) (M.update A x u) ≤ p.rate * dist z u := by
  apply (dist_pi_le_iff (mul_nonneg p.rate_pos.le dist_nonneg)).mpr
  intro i
  by_cases hi : i ∈ A
  · simp only [Network.update, ite_eq_left hi, dist_eq_norm]
    have hp : 0 < p.m + (1+p.ρ)*M.row i :=
      add_pos_of_pos_of_nonneg p.mpos (mul_nonneg (by linarith only [p.extra]) (M.row_nonneg i))
    have hl := scaled_chord hp (H.lower hz hi) (H.lower hu hi)
    have hb := M.dist_force i z u
    rw [dist_eq_norm, dist_eq_norm] at hb
    refine le_of_mul_le_mul_left ((hl.trans hb).trans ?_) hp
    rw [Params.rate, add_mul, mul_assoc (1+p.ρ), mul_left_comm (M.row i),
      ← mul_assoc (1+p.ρ), mul_inv_cancel₀ (add_pos zero_lt_one p.extra).ne']
    have hn : 0 ≤ p.m * ((1+p.ρ)⁻¹ * ‖z-u‖) :=
      mul_nonneg p.mpos.le (mul_nonneg p.rate_pos.le (norm_nonneg _))
    linarith only [hn]
  · rw [Network.update, Network.update, ite_eq_right hi, ite_eq_right hi, dist_self]
    exact mul_nonneg p.rate_pos.le dist_nonneg

theorem iterate (n : ℕ) (hz : z ∈ caps p A x) :
    (M.update A x)^[n] z ∈ caps p A x :=
  H.maps.iterate n hz

theorem accuracy (n : ℕ) (hz : z ∈ caps p A x) (hfix : M.update A x z = z) :
    dist ((M.update A x)^[n] x) z ≤ 2 * p.rate^n := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one, Function.iterate_zero_apply]
    apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro i
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by rw [H.unit, (hz i).1]; norm_num)
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have h := H.contraction (H.iterate n H.mem_caps) hz
    rw [hfix] at h
    exact h.trans ((mul_le_mul_of_nonneg_left ih p.rate_pos.le).trans (by ring_nf; exact le_rfl))

theorem fixed [CompleteSpace E] : ∃ z ∈ caps p A x, M.update A x z = z := by
  let r : ℝ≥0 := ⟨p.rate,p.rate_pos.le⟩
  have hc : ContractingWith r (H.maps.restrict (M.update A x) (caps p A x) (caps p A x)) := by
    refine ⟨p.rate_lt, LipschitzWith.of_dist_le_mul fun z u => ?_⟩
    exact H.contraction z.property u.property
  obtain ⟨z,hz,hf,_⟩ := ContractingWith.exists_fixedPoint' (caps_closed p A x).isComplete
    H.maps hc H.mem_caps (edist_ne_top _ _)
  exact ⟨z,hz,hf⟩

end Cert

end TruthMines.Core.MeasureTheory.GaugeTheory.FusedSpin
