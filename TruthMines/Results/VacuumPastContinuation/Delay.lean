module

public import TruthMines.Results.VacuumPastContinuation.Statement
public import TruthMines.Results.VacuumShrinkingEndContinuation.CollarReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shifting the time parameter on strips with a one-sided modulus -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Geometry

/-- Large jumps to the right are allowed. Only a drop in value needs
a uniform one-sided estimate on each compact strip. -/
structure Rising (f : ℝ → ℝ) : Prop where
  initial : ∃ C : ℝ, ∀ y ∈ Icc (1/4 : ℝ) 1, f y ≤ C
  slow : ∀ a : ℝ, 0 < a → ∃ δ : ℝ, 0 < δ ∧
    ∀ y ∈ Icc a 1, ∀ z ∈ Icc y 1, z-y < δ → f y ≤ f z + 1

abbrev tail := Ioc (0 : ℝ) (1/2)

structure Delay (f : ℝ → ℝ) where
  u : ℝ → ℝ
  forward : ∀ t ∈ tail, t < u t
  range : MapsTo u tail (Ioc (0 : ℝ) 1)
  smooth : ∀ t ∈ tail, DifferentiableAt ℝ u t
  inc : ∀ t ∈ tail, 1 ≤ deriv u t
  control : ∀ t ∈ tail, ∀ a ∈ Icc t (u t), ∀ b ∈ Icc a (u t), f a ≤ f b + 1

variable {f : ℝ → ℝ}

theorem Rising.delay (h : Rising f) : Nonempty (Delay f) := by
  let R : ℝ := 1/2
  have hr : 0 < R := by norm_num [R]
  let a (n : ℕ) := R * ((1/2 : ℝ)^(n+1))
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  choose c hc hu using fun n => h.slow _ (ha n)
  obtain ⟨w,hw,hp,hb⟩ := exists_smooth_exterior_collar4 hr
    (c := fun n => min R (c n)) (K := fun _ => 1)
    (fun n => lt_min hr (hc n)) (fun _ => le_rfl)
  let u (s : ℝ) := s+w s
  have hd (s : ℝ) (hs : s ∈ tail) : HasDerivAt u (1+deriv w s) s :=
    (hasDerivAt_id' s).add (((hw.contDiffAt
      (isOpen_Ioi.mem_nhds hs.1)).differentiableAt (by simp)).hasDerivAt)
  have ht (t : ℝ) (h : t ∈ tail) : t < u t := lt_add_of_pos_right _ (hp _ h.1).1
  have hm : MapsTo u tail (Ioc (0 : ℝ) 1) := by
    intro t ht'
    obtain ⟨n,hn⟩ := exists_dyadic_index_of_mem_Ioc hr ht'
    have h₁ := (lt_min_iff.mp (hb n t hn).1).1
    exact ⟨ht'.1.trans (ht _ ht'),(add_le_add (show t ≤ R from ht'.2) h₁.le).trans_eq (by norm_num [R])⟩
  refine ⟨u,ht,hm,fun _ hs => (hd _ hs).differentiableAt,?_,?_⟩
  · intro t hs
    rw [(hd _ hs).deriv]
    exact le_add_of_nonneg_right (hp _ hs.1).2.1.le
  intro t hs y hy z hz
  obtain ⟨n,hn⟩ := exists_dyadic_index_of_mem_Ioc hr hs
  refine hu n y ⟨hn.1.trans hy.1,hy.2.trans (hm hs).2⟩ z
    ⟨hz.1,hz.2.trans (hm hs).2⟩ ?_
  have h₁ := (lt_min_iff.mp (hb n t hn).1).2
  have h₂ : z ≤ t + w t := hz.2
  linarith [hy.1]

end Geometry

end TruthMines.Results.VacuumPastContinuation
