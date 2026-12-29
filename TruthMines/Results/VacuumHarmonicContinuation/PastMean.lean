module

public import TruthMines.Results.VacuumHarmonicContinuation.Statement
public import TruthMines.Results.VacuumShrinkingEndContinuation.PointwiseBootstrap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuous maximal averages taken toward the past -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Past

def avg (f : ℝ → ℝ) (t l : ℝ) := ∫ y in (0:ℝ)..1, f (t-l*y)

def peak (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  sSup ((fun z => avg f t ((t-a)*z)) '' Icc 0 1)

variable {a b t l : ℝ} {f : ℝ → ℝ}

theorem avg_zero (f : ℝ → ℝ) (t : ℝ) : avg f t 0 = f t := by
  simp [avg]

theorem avg_eq (f : ℝ → ℝ) (t : ℝ) (hl : l ≠ 0) :
    avg f t l = l⁻¹ * ∫ u in t-l..t, f u := by
  rw [avg,intervalIntegral.integral_comp_sub_mul _ hl]
  simp [smul_eq_mul]

theorem past_mem (ht : t ∈ Icc a b) {z y : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) : t-(t-a)*z*y ∈ Icc a b := by
  have h := sub_nonneg.mpr ht.1
  have h' := mul_nonneg h hz.1
  constructor
  · linarith [mul_le_of_le_one_right h hz.2,mul_le_of_le_one_right h' hy.2]
  exact (sub_le_self _ (mul_nonneg h' hy.1)).trans ht.2

variable {P : Type*} [MetricSpace P] {K : Set P}
  {F : P → ℝ → ℝ} {u : P → ℝ}

theorem avg_cont (hk : IsCompact K) (hu : ContinuousOn u K)
    (hut : ∀ p ∈ K, u p ∈ Icc a b)
    (hf : ContinuousOn (Function.uncurry F)
      {q | q.1 ∈ K ∧ q.2 ∈ Icc a (u q.1)}) :
    ContinuousOn (fun q : P × ℝ => avg (F q.1) (u q.1) ((u q.1-a)*q.2))
      (K ×ˢ Icc 0 1) := by
  have hu' : ContinuousOn (fun q : (P × ℝ) × ℝ => u q.1.1)
      ((K ×ˢ Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1) :=
    hu.comp (by fun_prop) fun _ h => h.1.1
  apply continuousOn_intervalIntegral_compact (hk.prod isCompact_Icc) zero_le_one
    (F := fun q => F q.1.1 (u q.1.1-(u q.1.1-a)*q.1.2*q.2))
  refine hf.comp (f := fun q : (P × ℝ) × ℝ => (q.1.1,u q.1.1-(u q.1.1-a)*q.1.2*q.2))
    (ContinuousOn.prodMk (by fun_prop) (hu'.sub (((hu'.sub continuousOn_const).mul
      (by fun_prop)).mul continuousOn_snd))) ?_
  exact fun q h => ⟨h.1.1,past_mem ⟨(hut _ h.1.1).1,le_rfl⟩ h.1.2 h.2⟩

theorem peak_joint (hk : IsCompact K) (hu : ContinuousOn u K)
    (hut : ∀ p ∈ K, u p ∈ Icc a b)
    (hf : ContinuousOn (Function.uncurry F)
      {q | q.1 ∈ K ∧ q.2 ∈ Icc a (u q.1)}) :
    ContinuousOn (fun p => peak a (F p) (u p)) K := by
  let g (p : K) (z : Icc (0:ℝ) 1) := avg (F p) (u p) ((u p-a)*z)
  have hg : Continuous (Function.uncurry g) := by
    apply (avg_cont hk hu hut hf).comp_continuous
      (f := fun q : K × Icc (0:ℝ) 1 => ((q.1 : P),(q.2 : ℝ)))
      (by fun_prop) fun q => ⟨q.1.property,q.2.property⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (isCompact_univ.continuous_sSup (f := g) hg).congr ?_
  intro p
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨z,_,rfl⟩
    exact ⟨z,z.property,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨⟨z,hz⟩,mem_univ _,rfl⟩

theorem peak_cont (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (peak a f) (Icc a b) :=
  peak_joint (F := fun _ => f) (u := id) isCompact_Icc continuousOn_id
    (fun _ h => h) (hf.comp continuousOn_snd fun _ h => ⟨h.2.1,h.2.2.trans h.1.2⟩)

end Past

end TruthMines.Results.VacuumHarmonicContinuation
