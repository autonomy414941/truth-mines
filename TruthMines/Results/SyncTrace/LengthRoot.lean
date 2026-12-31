module

public import TruthMines.Results.SyncTrace.Wedge
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Inverting the scalar length law without leaving the disk
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}

open scoped NNReal

def improve (P : Experiment Bits) (q z : ℂ) :=
  ((meanLength P:ℂ)-1+q-remainder P z)/meanLength P

lemma Margin.improve_lip (hm : Margin H δ) (hq : Wedge δ q)
    (hs : second P ≤ H) (hμ : 1 ≤ H*meanLength P)
    (hz : Near (2*H*‖1-q‖) z) (hv : Near (2*H*‖1-q‖) v) :
    ‖improve P q z-improve P q v‖ ≤ (1/2)*‖z-v‖ := by
  have hH := hm.pos
  have hu : 0 < meanLength P := pos_of_mul_pos_right (by linarith : 0 < H*meanLength P) hH.le
  rw [improve,improve,← sub_div,sub_sub_sub_cancel_left,norm_div,norm_sub_rev (remainder P v),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,div_le_iff₀ hu]
  refine (remainder_lip hz hv hs).trans ?_
  have hh : H*(2*H*‖1-q‖) ≤ 1/2*meanLength P := by
    apply le_of_mul_le_mul_right _ hH
    linarith [hm.lip hq]
  linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (z-v))]

lemma Margin.improve_near (hm : Margin H δ) (hq : Wedge δ q)
    (hs : second P ≤ H) (hμ : 1 ≤ H*meanLength P)
    (hz : Near (2*H*‖1-q‖) z) : Near (2*H*‖1-q‖) (improve P q z) := by
  have hH := hm.pos
  have hu : 0 < meanLength P := pos_of_mul_pos_right (by linarith : 0 < H*meanLength P) hH.le
  have hp : (meanLength P:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  constructor
  · rw [improve,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,div_le_one hu]
    refine (norm_sub_le _ _).trans ?_
    linarith only [hm.center hq hμ,(remainder_bound hz hs).trans (hm.decay hq)]
  have he : ‖1-improve P q 1‖ ≤ H*‖1-q‖ := by
    rw [improve,show remainder P 1 = 0 by simp [remainder,pgf_one],sub_zero,
      show 1 - ((meanLength P:ℂ)-1+q)/meanLength P = (1-q)/meanLength P by field_simp; ring,
      norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,div_le_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_right hμ (norm_nonneg (1-q))]
  have hl := hm.improve_lip hq hs hμ (Near.one hz.nonneg) hz
  refine (norm_sub_le_norm_sub_add_norm_sub _ (improve P q 1) _).trans ?_
  linarith only [hz.close,he,hl]

lemma Margin.root (hm : Margin H δ) (hq : Wedge δ q)
    (hs : second P ≤ H) (hμ : 1 ≤ H*meanLength P) :
    ∃ z, Near (2*H*δ) z ∧ pgf P z = q := by
  let V := {z : ℂ | Near (2*H*‖1-q‖) z}
  have hV : IsClosed V := by
    rw [show V = {z : ℂ | ‖z‖ ≤ 1} ∩ {z : ℂ | ‖1-z‖ ≤ 2*H*‖1-q‖} by
      ext z; exact ⟨fun h => ⟨h.unit,h.close⟩,fun h => ⟨h.1,h.2⟩⟩]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hmap : Set.MapsTo (improve P q) V V := fun _ hz => hm.improve_near hq hs hμ hz
  have hc : ContractingWith (1/2) (Set.MapsTo.restrict (improve P q) V V hmap) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    simpa using hm.improve_lip hq hs hμ (z := x.val) (v := y.val) x.property y.property
  have hH := hm.pos
  have hv : (1:ℂ) ∈ V := Near.one (by positivity)
  obtain ⟨z,hz,hf,_⟩ := ContractingWith.exists_fixedPoint' hV.isComplete hmap hc hv
    (edist_ne_top _ _)
  have he : Near (2*H*‖1-q‖) z := hz
  refine ⟨z,he.weaken (mul_le_mul_of_nonneg_left (hq.near hm.positive.le).close
    (by positivity)),?_⟩
  have hu : 0 < meanLength P := pos_of_mul_pos_right (by linarith : 0 < H*meanLength P) hH.le
  change improve P q z = z at hf
  rw [improve,div_eq_iff (Complex.ofReal_ne_zero.mpr hu.ne'),remainder] at hf
  linear_combination -hf

end

end TruthMines.Results.SyncTrace
