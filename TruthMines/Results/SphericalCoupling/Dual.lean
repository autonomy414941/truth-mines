module

public import TruthMines.Results.SphericalCoupling.EvenEstimate
public import TruthMines.Results.SphericalCoupling.OddEstimate
public import TruthMines.Results.WeakSlicing.Endpoint

/-!
# A dimension-free estimate for spherical transport potentials
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.PhaseOverlap.Frame
open scoped TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

local notation "S" => sphere (0 : E) 1
local notation "O" => E ≃ₗᵢ[ℝ] E

open TruthMines.WeakSlicing
open scoped InnerProductSpace

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def constant := 4096 * max EvenCase.price OddCase.price

lemma constant_pos : 0 < constant := mul_pos (by norm_num) (lt_max_of_lt_left EvenCase.price_pos)

lemma axis_exists {m : ℕ} (hm : d = m+1) :
    ∃ (V : Submodule ℝ (Space d)) (e : Space d), Module.finrank ℝ V = m ∧ Axis V e := by
  have : NeZero d := ⟨by omega⟩
  let e := e0 d
  let W := ℝ ∙ e
  have hu : ‖e‖ = 1 := norm_e0 _
  have hv : Module.finrank ℝ W = 1 := finrank_span_singleton
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  have hs := W.finrank_add_finrank_orthogonal
  rw [hv,finrank_euclideanSpace,Fintype.card_fin] at hs
  exact ⟨Wᗮ,e,Nat.add_left_cancel (hs.trans (hm.trans (Nat.add_comm ..))),hu,
    W.orthogonal_orthogonal⟩

variable {m : ℕ} (J : Chart E d)

include J in
theorem dual (hm : 0 < m) (hd : d = m+1) (hE : Module.finrank ℝ E = m+2) :
    (Profile.moments (S) m (constant^(m+1) * SphericalSlicing.sliced μ ν)).Dual μ ν := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨V,e,hv,ax⟩ := axis_exists hd
  have hs := SphericalSlicing.sliced_nonneg μ ν
  apply Profile.dual_of_positive μ ν Chart.diameter
  intro B hB u v h
  rcases Nat.even_or_odd m with ⟨j,hj⟩|⟨n,rfl⟩
  · have hmj : m = 2*j := by omega
    subst hmj
    let A : Slice d j := ⟨V,by omega,hv,by omega⟩
    refine B.of_power μ ν hB u v h ?_
    intro r s hr
    have hc := EvenCase.price_pos
    refine (Chart.transfer J μ ν A.averages (monomial (2*j))
      (EvenCase.allows μ ν A ax) hE ax.hu (by positivity) r s hr).trans ?_
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)) _) hs
  · let A : Slab d n := ⟨V,hv,e,ax.mem,ax.hu⟩
    have hc := OddCase.price_pos
    refine (Chart.transfer J μ ν A.averages (B.gauge hB)
      (OddCase.allows μ ν A ax B hB) hE ax.hu (by positivity) u v h).trans ?_
    have he := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hc.le (le_max_right EvenCase.price OddCase.price) (2*n+1+1))
        hs) (mul_nonneg hB.le (by positivity : 0 ≤ (4096:ℝ)^(2*n+1+1)))
    rw [constant,mul_pow]
    convert he using 1 <;> ring

end TruthMines.SphericalCoupling
