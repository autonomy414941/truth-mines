/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Bounded Hölder spaces: the closed jet graph

The global Banach space of bounded `C^{m,α}` maps is represented by all
bounded continuous derivative jets, together with the difference quotient
of the highest jet. Compatibility requires the actual Fréchet derivative,
not merely formal coefficients. Uniform limits of compatible jets remain
compatible, so this is a closed linear subspace of a product of spaces of
bounded continuous functions.

For 0 < α ≤ 1 this is the max-norm convention for `C_b^{m,α}` in
Nenning--Rainer, *On groups of Hölder diffeomorphisms and their
regularity*, §2.1 (on the whole domain). The quotient formula also
defines a norm for other nonnegative exponents; at α = 0 the difference
term measures oscillation. Exponents above one give a degenerate
class, not a notation for higher differentiability.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace TruthMines.Core.Analysis.HolderSpaces

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The space of continuous multilinear maps representing the n'th
Fréchet derivative of a function from E to F. -/
abbrev DerivativeValue (n : ℕ) := E [×n]→L[ℝ] F

/-- Ordered pairs of distinct points, with the subspace topology. -/
abbrev OffDiagonal := { z : E × E // z.1 ≠ z.2 }

/-- The ordinary Hölder difference quotient, on the off-diagonal. -/
def differenceQuotient (α : ℝ≥0) (f : E → F) (z : OffDiagonal E) : F :=
  (dist z.val.1 z.val.2 ^ (α : ℝ))⁻¹ • (f z.val.1 - f z.val.2)

variable {E F}

omit [NormedSpace ℝ E] in
theorem continuous_differenceQuotient (α : ℝ≥0) {f : E → F} (hf : Continuous f) :
    Continuous (differenceQuotient E F α f) := by
  have hdist : Continuous (fun z : OffDiagonal E => dist z.val.1 z.val.2) :=
    continuous_subtype_val.fst.dist continuous_subtype_val.snd
  have hpow : Continuous (fun z : OffDiagonal E => dist z.val.1 z.val.2 ^ (α : ℝ)) :=
    hdist.rpow_const (fun z => Or.inl (dist_ne_zero.mpr z.property))
  exact (hpow.inv₀ (fun z => (Real.rpow_pos_of_pos (dist_pos.mpr z.property) _).ne')).smul
    ((hf.comp continuous_subtype_val.fst).sub (hf.comp continuous_subtype_val.snd))

variable (E F)

/-- All bounded continuous jets up to order m, and the bounded difference
quotient of the top jet. -/
abbrev JetAmbient (m : ℕ) :=
  (Π j : Fin (m + 1), E →ᵇ DerivativeValue E F j.val) ×
    (OffDiagonal E →ᵇ DerivativeValue E F m)

instance instNormedAddCommGroupJetAmbient (m : ℕ) :
    NormedAddCommGroup (JetAmbient E F m) := by
  unfold JetAmbient
  infer_instance

instance instNormedSpaceJetAmbient (m : ℕ) :
    NormedSpace ℝ (JetAmbient E F m) := by
  unfold JetAmbient
  infer_instance

/-- Compatibility in this ambient space: adjacent jets are true
derivatives, and the final component is exactly the difference quotient. -/
def JetCompatible (m : ℕ) (α : ℝ≥0) (u : JetAmbient E F m) : Prop :=
  (∀ j : Fin m, ∀ x : E, HasFDerivAt
    (fun y => u.1 j.castSucc y)
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) => E) F (u.1 j.succ x)) x) ∧
  ∀ z : OffDiagonal E, u.2 z = differenceQuotient E (DerivativeValue E F m) α
    (fun x => u.1 (Fin.last m) x) z

/-- The linear graph of bounded, compatible derivative data and the
highest-order Hölder difference quotient. -/
def holderJetSubmodule (m : ℕ) (α : ℝ≥0) : Submodule ℝ (JetAmbient E F m) where
  carrier := {u | JetCompatible E F m α u}
  zero_mem' := by
    constructor
    · intro j x
      change HasFDerivAt (fun _ : E => (0 : DerivativeValue E F j.val))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) => E) F 0) x
      rw [(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) => E) F).map_zero]
      exact hasFDerivAt_const (0 : DerivativeValue E F j.val) x
    · intro z
      change (0 : DerivativeValue E F m) =
        (dist z.val.1 z.val.2 ^ (α : ℝ))⁻¹ • ((0 : DerivativeValue E F m) - 0)
      simp
  add_mem' := by
    intro u v hu hv
    constructor
    · intro j x
      have h := (hu.1 j x).add (hv.1 j x)
      change HasFDerivAt (fun y => u.1 j.castSucc y + v.1 j.castSucc y)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) => E) F
          (u.1 j.succ x + v.1 j.succ x)) x
      rw [map_add]
      exact h
    · intro z
      change u.2 z + v.2 z = _
      rw [hu.2 z, hv.2 z]
      simp only [differenceQuotient, Prod.fst_add, Pi.add_apply, BoundedContinuousFunction.add_apply]
      rw [← smul_add]
      congr 1
      abel
  smul_mem' := by
    intro c u hu
    constructor
    · intro j x
      have h := (hu.1 j x).const_smul c
      change HasFDerivAt (fun y => c • u.1 j.castSucc y)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) => E) F
          (c • u.1 j.succ x)) x
      rw [map_smul]
      exact h
    · intro z
      change c • u.2 z = _
      rw [hu.2 z]
      simp only [differenceQuotient, Prod.smul_fst, Pi.smul_apply, BoundedContinuousFunction.smul_apply]
      rw [← smul_sub, smul_comm c]

private theorem jet_derivative_limit {m : ℕ} (j : Fin m)
    {u : ℕ → JetAmbient E F m} {v : JetAmbient E F m}
    (hu : ∀ n : ℕ, ∀ x : E, HasFDerivAt (fun y => (u n).1 j.castSucc y)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) => E) F
        ((u n).1 j.succ x)) x)
    (hv : Tendsto u atTop (𝓝 v)) (x : E) :
    HasFDerivAt (fun y => v.1 j.castSucc y)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) => E) F
        (v.1 j.succ x)) x := by
  have hs : Tendsto (fun n => (u n).1 j.succ) atTop (𝓝 (v.1 j.succ)) :=
    ((continuous_apply j.succ).comp continuous_fst).continuousAt.tendsto.comp hv
  have hs' : TendstoUniformly (fun n y => (u n).1 j.succ y) (fun y => v.1 j.succ y) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hs
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) => E) F
  have hs'' : TendstoUniformly (fun n y => C ((u n).1 j.succ y))
      (fun y => C (v.1 j.succ y)) atTop :=
    C.isometry.uniformContinuous.comp_tendstoUniformly hs'
  have hleft : Tendsto (fun n => (u n).1 j.castSucc) atTop (𝓝 (v.1 j.castSucc)) :=
    ((continuous_apply j.castSucc).comp continuous_fst).continuousAt.tendsto.comp hv
  have hleft' : TendstoUniformly (fun n y => (u n).1 j.castSucc y)
      (fun y => v.1 j.castSucc y) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hleft
  exact hasFDerivAt_of_tendstoUniformly hs'' hu hleft'.tendsto_at x

/-- The compatible jet graph is closed. The derivative constraints are
preserved under uniform convergence of adjacent jets, and the final
difference quotient constraint is preserved pointwise. -/
theorem holderJetSubmodule_isClosed (m : ℕ) (α : ℝ≥0) :
    IsClosed (holderJetSubmodule E F m α : Set (JetAmbient E F m)) := by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  change JetCompatible E F m α v
  have hu' (n : ℕ) : JetCompatible E F m α (u n) := hu n
  constructor
  · intro j x
    exact jet_derivative_limit E F j (fun n => (hu' n).1 j) hv x
  · intro z
    have hq : Tendsto (fun n => (u n).2 z) atTop (𝓝 (v.2 z)) :=
      ((continuous_eval_const z).comp continuous_snd).continuousAt.tendsto.comp hv
    have hx : Tendsto (fun n => (u n).1 (Fin.last m) z.val.1) atTop
        (𝓝 (v.1 (Fin.last m) z.val.1)) :=
      ((continuous_eval_const z.val.1).comp
        ((continuous_apply (Fin.last m)).comp continuous_fst)).continuousAt.tendsto.comp hv
    have hy : Tendsto (fun n => (u n).1 (Fin.last m) z.val.2) atTop
        (𝓝 (v.1 (Fin.last m) z.val.2)) :=
      ((continuous_eval_const z.val.2).comp
        ((continuous_apply (Fin.last m)).comp continuous_fst)).continuousAt.tendsto.comp hv
    have hq' : Tendsto (fun n => (u n).2 z) atTop
        (𝓝 (differenceQuotient E (DerivativeValue E F m) α
          (fun x => v.1 (Fin.last m) x) z)) := by
      have hq'' := (hx.sub hy).const_smul ((dist z.val.1 z.val.2 ^ (α : ℝ))⁻¹)
      refine hq''.congr' (Eventually.of_forall fun n => ?_)
      exact ((hu' n).2 z).symm
    exact tendsto_nhds_unique hq hq'

/-- The bounded Hölder space with the max norm on the sup derivative
norms and the top Hölder seminorm. The underlying function is recovered
from its zeroth derivative (see the function interface). -/
abbrev BoundedHolder (m : ℕ) (α : ℝ≥0) := ↥(holderJetSubmodule E F m α)

instance instNormedAddCommGroupBoundedHolder (m : ℕ) (α : ℝ≥0) :
    NormedAddCommGroup (BoundedHolder E F m α) := by
  unfold BoundedHolder
  exact Submodule.normedAddCommGroup (𝕜 := ℝ) (E := JetAmbient E F m)
    (holderJetSubmodule E F m α)

instance instNormedSpaceBoundedHolder (m : ℕ) (α : ℝ≥0) :
    NormedSpace ℝ (BoundedHolder E F m α) := by
  unfold BoundedHolder
  exact Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := JetAmbient E F m)
    (holderJetSubmodule E F m α)

/-- The bounded Hölder space is complete when the codomain is Banach. -/
instance instCompleteSpaceBoundedHolder (m : ℕ) (α : ℝ≥0) [CompleteSpace F] :
    CompleteSpace (BoundedHolder E F m α) :=
  (holderJetSubmodule_isClosed E F m α).completeSpace_coe

end TruthMines.Core.Analysis.HolderSpaces
end
