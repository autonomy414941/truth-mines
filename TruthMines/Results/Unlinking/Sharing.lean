module

public import TruthMines.Results.Unlinking.Covariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Exclusion of a shared coordinate by the negative moments

Independence gives integrability and factorization of the product. Fubini
converts these to integrability and factorization of the two conditional
means, contradicting their strict covariance. -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace TruthMines.Results.Unlinking


variable {F G : PairFn} {d e : ℕ}

def L (F : PairFn) (d : ℕ) := inverseRoot d ∘ LeftStat F
def R (G : PairFn) (e : ℕ) := inverseRoot e ∘ RightStat G

theorem private_left (h : Integrable (moment F d) (γ.prod γ)) :
    Integrable (L F d) (triple γ) ∧ ∫ p, L F d p ∂triple γ = ∫ s, slice F d s ∂γ := by
  have hm : MeasurePreserving (fun p : Triple => (p.1,p.2.1)) (triple γ) (γ.prod γ) :=
    (MeasurePreserving.id γ).prod measurePreserving_fst
  have hi : Integrable (L F d) (triple γ) := hm.integrable_comp_of_integrable h
  refine ⟨hi, ?_⟩
  rw [triple, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change (∫ p : ℝ × ℝ, moment F d (s,p.1) ∂γ.prod γ) = _
  rw [integral_fun_fst (fun x => moment F d (s,x)), probReal_univ, one_smul]
  rfl

theorem private_right (h : Integrable (moment G e) (γ.prod γ)) :
    Integrable (R G e) (triple γ) ∧ ∫ p, R G e p ∂triple γ = ∫ s, slice G e s ∂γ := by
  have hm : MeasurePreserving (fun p : Triple => (p.1,p.2.2)) (triple γ) (γ.prod γ) :=
    (MeasurePreserving.id γ).prod measurePreserving_snd
  have hi : Integrable (R G e) (triple γ) := hm.integrable_comp_of_integrable h
  refine ⟨hi, ?_⟩
  rw [triple, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  change (∫ p : ℝ × ℝ, moment G e (s,p.2) ∂γ.prod γ) = _
  rw [integral_fun_snd (fun x => moment G e (s,x)), probReal_univ, one_smul]
  rfl

theorem private_product (h : Integrable (L F d * R G e) (triple γ)) :
    Integrable (fun s => slice F d s * slice G e s) γ ∧
      (∫ p, L F d p * R G e p ∂triple γ) = ∫ s, slice F d s * slice G e s ∂γ := by
  have he : (fun s => ∫ q : ℝ × ℝ, (L F d * R G e) (s,q) ∂γ.prod γ) =
      fun s => slice F d s * slice G e s := by
    funext s
    exact integral_prod_mul (μ := γ) (ν := γ) (fun x => moment F d (s,x))
      (fun y => moment G e (s,y))
  rw [← he]
  exact ⟨h.integral_prod_left, integral_prod _ h⟩

theorem cannot_share (hf : Binary F d) (hg : Binary G e)
    (hi : IndepFun (LeftStat F) (RightStat G) (triple γ)) :
    Separate F ∨ Separate G := by
  by_contra! h
  have ha := hf.moment_integrable h.1
  have hb := hg.moment_integrable h.2
  obtain ⟨hl, el⟩ := private_left ha
  obtain ⟨hr, er⟩ := private_right hb
  have h' : IndepFun (L F d) (R G e) (triple γ) :=
    hi.comp (measurable_inverseRoot d) (measurable_inverseRoot e)
  obtain ⟨hab, eab⟩ := private_product (h'.integrable_mul hl hr)
  rw [h'.integral_fun_mul_eq_mul_integral hl.aestronglyMeasurable hr.aestronglyMeasurable,
    el, er] at eab
  exact (strict_covariance ((hf.charts h.1).1.decreases ha) ((hg.charts h.2).1.decreases hb)
    ha.integral_prod_left hb.integral_prod_left hab).ne eab

end TruthMines.Results.Unlinking
