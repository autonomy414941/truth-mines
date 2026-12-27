module

public import TruthMines.Results.RingSpinMoments.Skew
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The necessary proportionality follows from the full physical connection, including a smooth quadratic remainder. -/
@[expose] public noncomputable section
open Matrix Filter
open scoped Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


lemma jet_punctured (n : Vec) {f g : FieldFn}
    (h : ∀ᶠ p in 𝓝[≠] (0 : Point), value p f = value p g) :
    jet n f = jet n g := by
  apply jet_congr
  have hf : ContinuousAt (fun p => value p f) 0 := (val_diff f 0).continuousAt
  have hg : ContinuousAt (fun p => value p g) 0 := (val_diff g 0).continuousAt
  have he : value 0 f = value 0 g := tendsto_nhds_unique
    ((hf.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set Point)ᶜ))).congr' h)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_nhdsWithin_iff.mp h] with p hp
  by_cases e : p = 0
  · exact e.symm ▸ he
  · exact hp e

variable {H : SymmetricField} {B : MatFn} {A : Potential}

lemma SpinEnd.expansion (h : SpinEnd H B A) (τ : Bool) (a b : ℂ) {n : Vec} (hn : Null n) :
    ∃ (L : SymmetricField) (ops : List (Correction B)), ∀ i,
      jet n (focus τ a b (A i)) = jet n (focus τ a b (spinForm H L i)) +
        jet n (focus τ a b (corrections ops i)) := by
  obtain ⟨_, L, ops, R, hform⟩ := h
  refine ⟨L, ops, fun i => ?_⟩
  have he : jet n (focus τ a b (A i)) = jet n (focus τ a b (spinForm H L i) +
      focus τ a b (corrections ops i) + t * focus τ a b (R i)) := by
    apply jet_punctured
    have hh := (metric_regular H).filter_mono
      (nhdsWithin_le_nhds (s := ({0} : Set Point)ᶜ))
    filter_upwards [hform, hh, self_mem_nhdsWithin] with p hp hd hne
    have hz := (hp i).project_zero τ a b
    rw [spin_divide H L hd] at hz
    simp only [map_sub, map_smul,smul_eq_mul] at hz
    simp only [map_add,map_mul,value_focus]
    apply mul_left_cancel₀ (value_t_ne hne)
    unfold atPoint at *
    linear_combination hz
  rw [he,map_add,map_add,map_mul,hn.jet_t,zero_mul,add_zero]

lemma spin_projection {τ : Bool} {a b : ℂ} {u z n m : Vec} (hf : NullFrame u z n m)
    (halt : alternating (planeOne τ a b) (planeTwo τ a b) = alternating u z)
    (H L : SymmetricField) :
    jet n (focus τ a b (along (spinForm H L) z)) =
      (-1/4 : ℂ) • step (jet n (pair H.coeffs z z)) := by
  simp only [along,spinForm,map_sum,map_smul,focus_times,project_bivector,halt,
    projected_form hf, pair]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_neg,smul_neg,← neg_smul]
  simp only [← mul_smul]
  congr 1
  ring

lemma SpinEnd.proportional (h : SpinEnd H B A) (hl : ParallelLine A) :
    ∃ (τ ε : Bool) (r c k : ℂ), c ≠ 0 ∧
      let z := r • direction ε + c • tangent τ ε
      jet (direction ε) (pair H.coeffs z z) = k • jet (direction ε) (pair B z z) := by
  obtain ⟨τ,ε,a,b,u,z,m,r,c,hc,hf,hz,halt,hzero⟩ := select_screen hl h.1
  obtain ⟨L,ops,he⟩ := h.expansion τ a b (direction_null ε)
  obtain ⟨k,hk⟩ := corrections_selected hf halt ops
  have e : jet (direction ε) (focus τ a b (along A z)) =
      jet (direction ε) (focus τ a b (along (spinForm H L) z)) +
        jet (direction ε) (focus τ a b (along (corrections ops) z)) := by
    simp only [along,map_sum,map_smul,he,smul_add,Finset.sum_add_distrib]
  rw [hzero,spin_projection hf halt,hk] at e
  refine ⟨τ,ε,r,c,4*k,hc,?_⟩
  dsimp only
  rw [← hz]
  apply step_injective
  rw [map_smul]
  have ex := congrArg (fun f : Series => (-4 : ℂ) • f) e
  simp only [smul_zero,smul_add,← mul_smul,show (-4 : ℂ)*(-1/4) = 1 by norm_num,
    one_smul, neg_mul, neg_smul, ← sub_eq_add_neg] at ex
  exact sub_eq_zero.mp ex.symm

end Kelvin

end TruthMines.Results.RingSpinMoments
