module

public import TruthMines.Results.DigitIndependence.Models
public import TruthMines.Results.DigitIndependence.Disjoint
public import TruthMines.Results.DigitIndependence.Exact

/-!
# Algebraic dependence forces exact representation by a rational block

The normalized repetition error can be taken below the fixed precision
needed to extract one coefficient. Converting back to a binomial of
nonpositive real rate restores exactly the cost of the later endpoint.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable [Sampling] {w : Place ℚ} {c d C : ℝ} {x : Limit}

private theorem normalized_gap (hx : x ∈ limits (sums w c))
    (ha : IsAlgebraic (RationalField w c) x) (hC : 0 ≤ C) :
    ∃ r : ℝ, ∀ {t s : ℕ → ℚ} {y : Limit}, t ∈ shifts ℚ → s ∈ shifts ℚ →
      0 ≤ rate realPlace s → rate realPlace s ≤ rate realPlace t → value t ≠ value s →
      InBand w (above c C) y → Small r ((value t - value s)*x-y) → x ∈ blocks := by
  obtain ⟨K,hK,h⟩ := exact_repetitions hx ha
  refine ⟨-(C+K)-1,fun {t s y} ht hs hs' ht' hn hy he => ?_⟩
  let k := C + rate realPlace t
  have hk : 0 ≤ k := add_nonneg hC (hs'.trans ht')
  have hu := inv_shift ht
  have htu := (shifts ℚ).mul_mem hs hu
  have hr : -rate realPlace (s * t⁻¹) ≤ k := by
    rw [shift_rate_mul _ hs hu,inv_rate _ ht]
    unfold k
    linarith
  have hy' : InBand w (fun a _ => -a ≤ k) (y * value t⁻¹) := by
    have hu' : InBand w (fun a _ => a = -rate realPlace t) (value t⁻¹) :=
      ⟨_,Submodule.subset_span ⟨hu,inv_rate _ ht⟩,rfl⟩
    exact hy.mul hu' fun a b u v p q => by unfold k; linarith only [p.2,q]
  have hv : Small (1-rate realPlace t) (value t⁻¹) := by
    rw [value_small hu.1]
    exact ⟨hu.1,fun _ => by rw [inv_rate _ ht]; linarith⟩
  have he' : (1 - value (s * t⁻¹))*x - y * value t⁻¹ =
      ((value t - value s)*x-y) * value t⁻¹ := by
    rw [value_mul hs.1 hu.1,value_inv ht.1]
    field_simp [value_shift_ne ht]
  have he'' := h k hk _ htu hr _ hy' (by
    rw [he']
    exact (he.mul hv).mono (by unfold k; linarith))
  rw [← sub_eq_zero,he'] at he''
  have hex := sub_eq_zero.mp ((mul_eq_zero.mp he'').resolve_right (value_shift_ne hu))
  have hm : value t - value s ∈ blocks :=
    blocks.sub_mem (mem_blocks.mpr ⟨t,ht.1,rfl⟩) (mem_blocks.mpr ⟨s,hs.1,rfl⟩)
  rw [show x = y/(value t-value s) from (eq_div_iff (sub_ne_zero.mpr hn)).mpr
    ((mul_comm ..).trans hex)]
  exact blocks.div_mem hy.block hm

variable {A I : Type} [Fintype A] [Fintype I] {y : A → Limit} {z : I → Limit}
  {v : Limit} {b : I → Limit}

theorem Reduction.rigid (h : Reduction w c y z v C) (hp : Repeats w c y x)
    (hb : ∀ i, b i ∈ limits (sums w c)) (he : ∑ i, z i * b i = v * x)
    (ha : ∀ i, IsAlgebraic (RationalField w c) (b i)) : ∀ i, b i ∈ TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue.blocks := by
  intro i
  obtain ⟨r,hr⟩ := normalized_gap (hb i) (ha i) h.nonneg
  obtain ⟨e,he'⟩ := limit_coordinates (generated_line w c) h.blocks h.independent r
  obtain ⟨f,hf⟩ := bounded v
  obtain ⟨t,s,a,ht,hs,hs',ht',hn,hwrite,herr⟩ := hp (e-f)
  obtain ⟨m,hm,hm'⟩ := hwrite.transform h.transform (above_add c C)
  let u := value t - value s
  have hu : u ∈ sums w c := (sums w c).sub_mem
    ((generated_line _ _).mem.mpr ⟨_,Submodule.subset_span ht,rfl⟩)
    ((generated_line _ _).mem.mpr ⟨_,Submodule.subset_span hs,rfl⟩)
  refine hr ht.1 hs.1 hs' ht' hn (hm i) ?_
  refine he' (fun j => u * b j - m j) (fun j => (limits _).sub_mem
    ((limits _).mul_mem (sums_le_limits _ _ hu) (hb j))
    (sums_le_limits _ _ (mem_sums.mpr ((hm j).mono (fun _ _ h => h.1))))) ?_ i
  simp only [mul_sub,mul_left_comm (z _) u]
  erw [Finset.sum_sub_distrib,← Finset.mul_sum,he,hm']
  rw [show u*(v*x) - v*a = v*(u*x-a) by ring]
  exact (hf.mul herr).mono (by linarith)

theorem rigidity (h : c < d) (hm : Model w c y x) (hp : Repeats w c y x)
    (ha : IsAlgebraic (MixedField w d) x) : x ∈ blocks := by
  obtain ⟨I,hI,z,v,C,hr⟩ := reduction w c hm.blocks
  obtain ⟨b,hb,he⟩ := hr.expand hm
  have hv := (mem_sums.mp hr.mem).block
  have halg : IsAlgebraic (MixedField w d) (∑ i, z i * b i) := by
    rw [he]
    exact (isAlgebraic_algebraMap (⟨v,blocks_le_field w d hv⟩ : MixedField w d)).mul ha
  have ht := hr.rigid hp hb he (descend h hr.blocks hr.independent hb halg)
  have he' : v * x ∈ blocks := by
    rw [← he]
    exact blocks.sum_mem fun i _ => blocks.mul_mem (hr.blocks i) (ht i)
  simpa only [mul_div_cancel_left₀ _ hr.ne] using blocks.div_mem he' hv

end TruthMines.DigitIndependence
