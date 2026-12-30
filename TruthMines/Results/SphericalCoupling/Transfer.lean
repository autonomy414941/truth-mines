module

public import TruthMines.Results.SphericalCoupling.Weighted

/-!
# Transfer of a chart estimate to arbitrary spherical dual pairs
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

namespace Chart

variable (J : Chart E d)

open TruthMines.SphericalSlicing

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable (A : Averages d) (N : ℕ) {m : ℕ} (P : Gauge)

def Allows (μ ν : Measure (sphere (0:E) 1)) (A : Averages d) (m : ℕ) (P : Gauge)
    (e : Space d) (K : ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :=
  ∀ (T : Chart E d) (F : Envelope d m P) (N : ℕ),
    difference T μ ν (recovery A F N) ≤ K * score T e μ ν

private lemma finite_estimate {e : Space d} {K : ℝ} (ht : Allows μ ν A m P e K)
    (u v : C(S,ℝ)) (h : ∀ x y, u x + v y ≤ P.cost (dist x y))
    {b : S} (hb : ∀ x, v x ≤ v b) :
    value J μ A N ⟨fun x => u x + v b - Averages.errorTerm P N,by fun_prop⟩ +
      value J ν A N ⟨fun x => v x - v b - Averages.errorTerm P N,by fun_prop⟩ ≤
      K * score J e μ ν := by
  obtain ⟨F,hF⟩ := local_pair J A N P u v m b hb h
  refine le_trans ?_ (ht J F N)
  have he := read_int J ν (recovery A F N)
  rw [difference_apply,gap,sub_eq_add_neg, ← integral_neg]
  exact add_le_add (integral_mono (weight_int J μ A N _) (read_int J μ _) fun x => (hF x).1)
    (integral_mono (weight_int J ν A N _) he.neg fun x => (hF x).2)

lemma weighted_estimate {e : Space d} {K : ℝ} (ht : Allows μ ν A m P e K)
    (hd : Module.finrank ℝ E = m+2) (he : ‖e‖ = 1)
    (u v : C(S,ℝ)) (h : ∀ x y, u x + v y ≤ P.cost (dist x y)) :
    ((∫ x, u x ∂μ) + (∫ x, v x ∂ν) - 2 * Averages.errorTerm P N) * mass J A N ≤
      K * SphericalSlicing.sliced μ ν := by
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set (S)).Nonempty from ⟨point J 0,mem_univ _⟩) v.continuous.continuousOn
  let f : C(S,ℝ) := ⟨fun x => u x + v b - Averages.errorTerm P N,by fun_prop⟩
  let g : C(S,ℝ) := ⟨fun x => v x - v b - Averages.errorTerm P N,by fun_prop⟩
  have ha := value_int J μ A N f
  have hc := value_int J ν A N g
  have q := integral_mono (ha.add hc) ((rotated_score_int J e μ ν).const_mul K) fun r =>
    finite_estimate (rotate J r) μ ν A N P ht u v h (b := b) fun x => hb (mem_univ x)
  simp only [Pi.add_apply] at q
  rw [integral_add ha hc,value_mean,value_mean,integral_const_mul,
    score_average J e μ ν hd he] at q
  simp only [f,g,ContinuousMap.coe_mk] at q
  rw [integral_sub (compact_int (f := fun x => u x + v b) (by fun_prop)) (integrable_const _),
    integral_sub (compact_int (f := fun x => v x - v b) (by fun_prop)) (integrable_const _),
    integral_add (compact_int u.continuous) (integrable_const _),
    integral_sub (compact_int v.continuous) (integrable_const _)] at q
  simp only [integral_const,probReal_univ,one_smul] at q
  linarith

lemma mass_scale (hd : Module.finrank ℝ E = m+2) :
    1 ≤ (4096:ℝ)^(m+1) * mass J A N := by
  have hl := mass_lower J A N
  rw [hd,div_pow,one_pow,div_mul_div_comm,div_le_iff₀ (by positivity)] at hl
  have hc : 4 * (32:ℝ)^(m+2) ≤ 4096^(m+1) := by
    rw [pow_succ _ (m+1),pow_succ 32 m,pow_succ 4096 m]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32) (by norm_num : (32:ℝ) ≤ 4096) m]
  linarith [mul_le_mul_of_nonneg_right hc (mass_nn J A N)]

include J in
theorem transfer {e : Space d} {K : ℝ} (ht : Allows μ ν A m P e K)
    (hd : Module.finrank ℝ E = m+2) (he : ‖e‖ = 1) (hK : 0 ≤ K)
    (u v : C(S,ℝ)) (h : ∀ x y, u x + v y ≤ P.cost (dist x y)) :
    (∫ x, u x ∂μ) + (∫ x, v x ∂ν) ≤
      4096^(m+1) * (K * SphericalSlicing.sliced μ ν) := by
  have a (k : ℕ) :
      (∫ x, u x ∂μ) + (∫ x, v x ∂ν) - 2 * Averages.errorTerm P k ≤
        4096^(m+1) * (K * SphericalSlicing.sliced μ ν) := by
    have hm := mass_lower J A k
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (by positivity) hm)
    refine (weighted_estimate J μ ν A k P ht hd he u v h).trans ?_
    rw [mul_right_comm]
    exact le_mul_of_one_le_left (mul_nonneg hK (sliced_nonneg ..)) (mass_scale J A k hd)
  have hn := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub
    ((Averages.error_limit P).const_mul 2)) tendsto_const_nhds (Eventually.of_forall a)
  simpa only [mul_zero,sub_zero] using hn

end Chart

end TruthMines.SphericalCoupling
