/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Closed bounded Hölder balls under uniform convergence of jets

Unlike norm convergence in the big Hölder space, convergence of each
derivative uniformly does not require uniform convergence of its difference
quotient. A uniform bound on those quotients passes to the limit pointwise.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {α : ℝ≥0}

/-- Uniform convergence of the actual derivative data, with a common Hölder
ball bound, yields a genuine limit in that same closed Hölder ball. -/
theorem exists_of_uniformJetLimit (u : ℕ → BoundedHolder E F m α) (C : ℝ≥0)
    (hu : ∀ n, ‖u n‖ ≤ (C:ℝ))
    (J : ∀ j : Fin (m+1), E →ᵇ DerivativeValue E F j.val)
    (hJ : ∀ j, Tendsto (fun n => (u n).val.1 j) atTop (𝓝 (J j))) :
    ∃ v : BoundedHolder E F m α, ‖v‖ ≤ (C:ℝ) ∧ v.val.1 = J := by
  have hnormJ (j : Fin (m+1)) : ‖J j‖ ≤ C := by
    apply (BoundedContinuousFunction.norm_le C.coe_nonneg).2
    intro x
    have hlim := (continuous_eval_const x).continuousAt.tendsto.comp (hJ j)
    apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim)
    exact Eventually.of_forall fun n => by
      change ‖(u n).val.1 j x‖ ≤ _
      rw [← BoundedHolder.iteratedFDeriv_eq_jet]
      exact (((u n).norm_le_iff C).1 (hu n)).1 j.val (by omega) x
  have hcompat (j : Fin m) (x : E) :
      HasFDerivAt (fun y => J j.castSucc y)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val+1) => E) F (J j.succ x)) x := by
    have hh := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hJ j.succ)
    have hs := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hJ j.castSucc)
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val+1) => E) F
    have hh' := L.isometry.uniformContinuous.comp_tendstoUniformly hh
    exact hasFDerivAt_of_tendstoUniformly hh'
      (fun n x => (u n).property.1 j x) (fun y => hs.tendsto_at y) x
  have hquot (z : OffDiagonal E) :
      ‖differenceQuotient E (DerivativeValue E F m) α (fun x => J (Fin.last m) x) z‖ ≤ C := by
    have hx := (continuous_eval_const z.val.1).continuousAt.tendsto.comp (hJ (Fin.last m))
    have hy := (continuous_eval_const z.val.2).continuousAt.tendsto.comp (hJ (Fin.last m))
    have hq := (hx.sub hy).const_smul ((dist z.val.1 z.val.2 ^ (α:ℝ))⁻¹)
    have hq' : Tendsto (fun n => (u n).val.2 z) atTop
        (𝓝 (differenceQuotient E (DerivativeValue E F m) α (fun x => J (Fin.last m) x) z)) := by
      refine hq.congr' (Eventually.of_forall fun n => ?_)
      exact ((u n).property.2 z).symm
    apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hq')
    exact Eventually.of_forall fun n => by
      change ‖(u n).val.2 z‖ ≤ _
      rw [(u n).property.2 z, ← BoundedHolder.iteratedFDeriv_eq_topJet]
      exact (holderWith_iff_differenceQuotient_le C α _).1
        (((u n).norm_le_iff C).1 (hu n)).2 z
  let Q : OffDiagonal E →ᵇ DerivativeValue E F m :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (differenceQuotient E (DerivativeValue E F m) α (fun x => J (Fin.last m) x))
      (continuous_differenceQuotient α (J (Fin.last m)).continuous) C hquot
  let v : BoundedHolder E F m α := ⟨(J,Q), hcompat, fun z => rfl⟩
  refine ⟨v, ?_, rfl⟩
  apply (v.norm_le_iff C).2
  constructor
  · intro n hn x
    let j : Fin (m+1) := ⟨n, by omega⟩
    change ‖iteratedFDeriv ℝ j.val (v : E → F) x‖ ≤ _
    rw [v.iteratedFDeriv_eq_jet j]
    exact (BoundedContinuousFunction.norm_le C.coe_nonneg).1 (hnormJ j) x
  · apply (holderWith_iff_differenceQuotient_le C α _).2
    intro z
    rw [v.iteratedFDeriv_eq_topJet]
    exact hquot z

/-- When the derivative sequence is Cauchy in each supremum norm, the same
bounded Hölder limit exists and all derivative sequences converge to it. -/
theorem exists_of_cauchyJets [CompleteSpace F]
    (u : ℕ → BoundedHolder E F m α) (C : ℝ≥0) (hu : ∀ n, ‖u n‖ ≤ (C:ℝ))
    (hc : ∀ j : Fin (m+1), CauchySeq (fun n => (u n).val.1 j)) :
    ∃ v : BoundedHolder E F m α, ‖v‖ ≤ (C:ℝ) ∧
      ∀ j, Tendsto (fun n => (u n).val.1 j) atTop (𝓝 (v.val.1 j)) := by
  choose J hJ using fun j => cauchySeq_tendsto_of_complete (hc j)
  obtain ⟨v,hv,he⟩ := exists_of_uniformJetLimit u C hu J hJ
  exact ⟨v,hv,fun j => by rw [he]; exact hJ j⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
