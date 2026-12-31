/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.CompactJets
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.Periodic
import Mathlib.Algebra.Ring.Periodic

/-! # Compactness of the actual periodic Hölder ball in the uniform jet topology -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

local notation "Plane" => ℝ × ℝ

variable {m : ℕ} {α : ℝ≥0}

private theorem periodicJet_x (u : EvenPeriodic2 m α) (j : Fin (m+1)) (y : ℝ) :
    Function.Periodic (fun x => u.val.val.1 j (x,y)) (2*Real.pi) := by
  intro x
  have he : (fun z : Plane => u (z+((2*Real.pi),0))) = u := funext fun z => by
    rw [show z+((2*Real.pi),0) = (z.1+2*Real.pi,z.2) by
      apply Prod.ext <;> simp]
    exact u.period_x z.1 z.2
  have hd := congrArg (iteratedFDeriv ℝ j.val) he
  have hd' := congrFun hd (x,y)
  rw [iteratedFDeriv_comp_add_right] at hd'
  rw [← u.val.iteratedFDeriv_eq_jet]
  simpa using hd'

private theorem periodicJet_y (u : EvenPeriodic2 m α) (j : Fin (m+1)) (x : ℝ) :
    Function.Periodic (fun y => u.val.val.1 j (x,y)) (2*Real.pi) := by
  intro y
  have he : (fun z : Plane => u (z+(0,(2*Real.pi)))) = u := funext fun z => by
    rw [show z+((0:ℝ),(2*Real.pi)) = (z.1,z.2+2*Real.pi) by
      apply Prod.ext <;> simp]
    exact u.period_y z.1 z.2
  have hd := congrArg (iteratedFDeriv ℝ j.val) he
  have hd' := congrFun hd (x,y)
  rw [iteratedFDeriv_comp_add_right] at hd'
  rw [← u.val.iteratedFDeriv_eq_jet]
  simpa using hd'

private def angularCell : Set Plane := Icc (0:ℝ) (2*Real.pi) ×ˢ Icc (0:ℝ) (2*Real.pi)

private theorem angularCell_compact : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc

private theorem exists_angularRepresentative (z : Plane) :
    ∃ w ∈ angularCell, ∀ u : EvenPeriodic2 m α, ∀ j : Fin (m+1),
      u.val.val.1 j z = u.val.val.1 j w := by
  let P := 2*Real.pi
  have hP : 0 < P := by dsimp [P]; positivity
  let a := ⌊z.1/P⌋
  let b := ⌊z.2/P⌋
  let w : Plane := (z.1-a*P,z.2-b*P)
  have hw : w ∈ angularCell := by
    refine ⟨⟨Int.sub_floor_div_mul_nonneg _ hP,(Int.sub_floor_div_mul_lt _ hP).le⟩,
      ⟨Int.sub_floor_div_mul_nonneg _ hP,(Int.sub_floor_div_mul_lt _ hP).le⟩⟩
  refine ⟨w,hw,?_⟩
  intro u j
  calc
    _ = u.val.val.1 j (z.1-a*P,z.2) :=
      ((periodicJet_x u j z.2).sub_int_mul_eq a).symm
    _ = u.val.val.1 j w := ((periodicJet_y u j (z.1-a*P)).sub_int_mul_eq b).symm

/-- Uniform convergence of the zeroth stored jets implies pointwise
convergence of the actual functions. -/
theorem tendsto_eval_of_tendsto_jet0 {u : ℕ → BoundedHolder Plane ℝ m α}
    {v : BoundedHolder Plane ℝ m α}
    (h : Tendsto (fun n => (u n).val.1 0) atTop (𝓝 (v.val.1 0))) (x : Plane) :
    Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
  have hh := (continuous_eval_const x).continuousAt.tendsto.comp h
  exact (continuousMultilinearCurryFin0 ℝ Plane ℝ).continuous.continuousAt.tendsto.comp hh

/-- The bounded big-Hölder ball on the even periodic plane is sequentially
compact in the supremum topology of every actual derivative jet; the limit
keeps the reflection/period constraints and its original Hölder bound. -/
theorem exists_subseq_evenPeriodicJets (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : ℕ → EvenPeriodic2 m α) (C : ℝ≥0) (hu : ∀ n, ‖u n‖ ≤ (C:ℝ)) :
    ∃ (v : EvenPeriodic2 m α) (φ : ℕ → ℕ), StrictMono φ ∧ ‖v‖ ≤ (C:ℝ) ∧
      ∀ j : Fin (m+1), Tendsto (fun n => (u (φ n)).val.val.1 j) atTop (𝓝 (v.val.val.1 j)) := by
  have hh : ∀ (a b : ℕ) (j : Fin (m+1)) (x : Plane), ∃ y ∈ angularCell,
      dist ((u a).val.val.1 j x) ((u b).val.val.1 j x) ≤
        dist ((u a).val.val.1 j y) ((u b).val.val.1 j y) := by
    intro a b j x
    obtain ⟨y,hy,he⟩ := exists_angularRepresentative (m := m) (α := α) x
    exact ⟨y,hy,by rw [he (u a) j, he (u b) j]⟩
  obtain ⟨v,φ,hφ,hv,hlim⟩ := exists_subseq_uniformJets hα hα₁
    (fun n => (u n).val) C hu angularCell angularCell_compact hh
  have heval (x : Plane) : Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x)) :=
    tendsto_eval_of_tendsto_jet0 (hlim 0) x
  have hvper : v ∈ evenPeriodicSubmodule2 m α (2*Real.pi) := by
    apply (mem_evenPeriodicSubmodule2_iff _ _).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      exact tendsto_nhds_unique ((heval (x+2*Real.pi,y)).congr'
        (Eventually.of_forall fun n => (u (φ n)).period_x x y)) (heval (x,y))
    · intro x y
      exact tendsto_nhds_unique ((heval (x,y+2*Real.pi)).congr'
        (Eventually.of_forall fun n => (u (φ n)).period_y x y)) (heval (x,y))
    · intro x y
      exact tendsto_nhds_unique ((heval (-x,y)).congr'
        (Eventually.of_forall fun n => (u (φ n)).even_x x y)) (heval (x,y))
    · intro x y
      exact tendsto_nhds_unique ((heval (x,-y)).congr'
        (Eventually.of_forall fun n => (u (φ n)).even_y x y)) (heval (x,y))
  exact ⟨⟨v,hvper⟩,φ,hφ,hv,hlim⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
