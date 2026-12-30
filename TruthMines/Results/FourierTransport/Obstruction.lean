module

public import TruthMines.Results.FourierTransport.Mesh
public import TruthMines.Results.FourierTransport.Quadratic

/-!
# A uniform Fourier bound at prescribed accuracy
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTransport

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold

open TruthMines.Core.Probability.ProbabilityMixtures

namespace Sharp

variable {d k : ℕ} {r p D : ℝ} {U : Pair d}

lemma cut {x : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hk : p ≤ k+1) :
    min 1 (x^(k+1)) ≤ x^p := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [Real.zero_rpow hp.ne']
  rcases le_total x 1 with hu|hu
  · refine (min_le_right ..).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx hu (by simpa using hk)
  exact (min_le_left ..).trans (Real.one_le_rpow hu hp.le)

lemma uniform_bound (hp : 0 < p) (hk : p ≤ k+1) (hr : 0 < r)
    (he : ∀ ξ, ‖U.diff ξ‖ ≤ 4 * r^loss d * min 1 ((r*‖ξ‖)^(k+1))) :
    Uniform U.l.μ U.r.μ p (4 * r^(loss d+p)) := by
  refine ⟨by positivity,fun ξ => ?_⟩
  refine (he ξ).trans ((mul_le_mul_of_nonneg_left (cut (by positivity) hp hk)
    (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow hr.le (norm_nonneg _),Real.rpow_add hr]
  ring

def separation (d : ℕ) (p : ℝ) :=
  spacing d ⌈p⌉₊ * (1/4:ℝ)^((loss d+p)⁻¹)

lemma separation_pos (d : ℕ) [NeZero d] (p : ℝ) : 0 < separation d p :=
  mul_pos (spacing_pos ..) (by positivity)

theorem obstruction (d : ℕ) [NeZero d] (hp : 0 < p) (hD : 0 < D) (hu : D ≤ 1) :
    ∃ U : Pair d, Placed U (separation d p * D^((loss d+p)⁻¹)) ∧ Uniform U.l.μ U.r.μ p D := by
  let r := (D/4)^((loss d+p)⁻¹)
  have he : 0 < loss d + p := by unfold loss; positivity
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) (by positivity)
  obtain ⟨U,hU,hF⟩ := mesh d ⌈p⌉₊ hr hr'
  have hc : 4 * r^(loss d+p) = D := by
    unfold r
    rw [Real.rpow_inv_rpow (by positivity) he.ne']
    ring
  have hx : separation d p * D^((loss d+p)⁻¹) = spacing d ⌈p⌉₊ * r := by
    rw [separation,mul_assoc,← Real.mul_rpow (by norm_num) hD.le,
      show 1/4 * D = D/4 by ring]
  refine ⟨U,hx.symm ▸ hU,?_⟩
  have h := uniform_bound hp (by linarith [Nat.le_ceil p] : p ≤ ↑⌈p⌉₊ + (1:ℝ)) hr hF
  rwa [hc] at h

end Sharp

end TruthMines.FourierTransport
