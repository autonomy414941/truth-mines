-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine with Exponential/PathCharacterObstruction and adapt imports for Lean 4.35.0.
module

public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.Character
public import TruthMines.Core.NumberTheory.Transcendence.Curves.Integrals.Frame
public import TruthMines.Core.NumberTheory.Transcendence.Groups.Motion.Defs
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.Probe.Global
import TruthMines.Core.NumberTheory.Transcendence.Exponential.Displacement.Contradiction
import TruthMines.Core.NumberTheory.Transcendence.Groups.Motion.Power
import TruthMines.Core.NumberTheory.Transcendence.Groups.RSys.Sandwich
import TruthMines.Core.NumberTheory.Arith.Scale.Light
import TruthMines.Core.NumberTheory.Transcendence.Curves.Integrals.Systems
import Mathlib.Analysis.Complex.IsIntegral

/-!
## Path character obstruction

A stronger setting for the loop-system theorem of paper 4.
We need tensor generation from path systems, and only motion
(not bounded index or residual independence).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Transcendence.Exponential

open Matrix Groups Curves

/-- Comparison is generic in its torsor; only characters can explain
exponential dependencies. Both statements for all scales. -/
def PathCharacterObstruction : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (S : Set Nat.Primes)
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : RSys qbar (↥S × ↥(GK K)) ι),
    PathGenerated X → Sᶜ.Finite →
    ∀ G : Subgroup (GL ι ℂ), Motion G S X.T →
      ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
      DefinedOver qbar (G : Set (GL ι ℂ)) →
      TorsorCharObstruction G X.P

end TruthMines.Core.NumberTheory.Transcendence.Exponential

end

/-!
# Cancellation for path-generated systems

We complete this part of the character obstruction proof by
base change and persistence of motion.
-/

namespace TruthMines.Core.NumberTheory.Transcendence

open Groups Matrix Curves Drive Arith Filter

variable {K : IntermediateField ℚ ℂ} {S : Set Nat.Primes}
variable {ι : Type} [DecidableEq ι] [Fintype ι]

public lemma Curves.PathGenerated.T_mul {X : RSys qbar (↥S × ↥(GK K)) ι}
    (h : PathGenerated X) (p : S) (g g' : GK K) :
    X.T (p, g*g') = X.T (p,g) * X.T (p,g') := by
  induction h with
  | of h =>
    cases h with
    | sys F j => exact map_mul ((F.vertex j).galC p) g g'
  | unit => exact (one_mul _).symm
  | sum _ _ ih ij =>
    rw [RSys.sum_T, ih, ij]
    exact map_mul glSum (_,_) (_,_)
  | tens _ _ ih ij =>
    rw [RSys.tens_T, ih, ij]
    exact map_mul glTens (_,_) (_,_)
  | dual _ ih =>
    rw [RSys.dual_T, ih]
    exact map_mul glDual _ _
  | subquotient _ e ih => exact e.T_mul ih

namespace Exponential
open Lens Displacement

open IntermediateField in
private lemma extend (K : IntermediateField ℚ ℂ) [NumberField K] (β : qbar) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ (β : ℂ) ∈ L := by
  have : FiniteDimensional ℚ ℚ⟮(β:ℂ)⟯ := adjoin.finiteDimensional β.property
  have : NumberField ℚ⟮(β:ℂ)⟯ := NumberField.of_module_finite ℚ _
  exact ⟨K ⊔ ℚ⟮(β:ℂ)⟯, inferInstance, le_sup_left,
    (show ℚ⟮(β:ℂ)⟯ ≤ _ from le_sup_right) (mem_adjoin_simple_self ℚ _)⟩

private lemma dense_extension (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ Dense (L : Set ℂ) := by
  obtain ⟨L,hL,h,hi⟩ := extend K ⟨Complex.I, Complex.isIntegral_I ℚ⟩
  refine ⟨L,hL,h,fun z => ?_⟩
  let C := L.toSubfield.topologicalClosure
  have hr (x : ℝ) : (x:ℂ) ∈ C := by
    refine Rat.denseRange_cast.induction_on x ?_ ?_
    · exact L.toSubfield.isClosed_topologicalClosure.preimage Complex.continuous_ofReal
    · intro q
      rw [Complex.ofReal_ratCast]
      exact L.toSubfield.le_topologicalClosure (L.algebraMap_mem q)
  change z ∈ C
  rw [← Complex.re_add_im z]
  exact C.add_mem (hr _) (C.mul_mem (hr _) (L.toSubfield.le_topologicalClosure hi))

private lemma coordination : Witness.LightCoordination := by
  intro σ β T hf ht
  obtain ⟨K,hK,h⟩ := Scale.finite_over hf ht
  obtain ⟨L,hL,ge,hb⟩ := extend K β
  refine ⟨L,σ.Sover L,hL,hb, ?_, fun t hm => σ.Sover_mono ge (h t hm),
    fun _ he => Scale.mem_Sover.mp he⟩
  exact not_countable (α := σ.Sover L)

public theorem PathCharacterObstruction.assemblyStep
    [CurveTopo] [Perfect] [ProGalois] [Shrinking] [FreeCurve]
    [Closure] [CoverReadyQual]
    (ct : CancelToChar) (np : Probe.NoPacket) :
    PathCharacterObstruction := by
  intro K _ S ι _ _ X hx hs G hm hz hc hd
  refine ct _ _ hz hc hd ?_
  obtain ⟨L,hL,e,hl⟩ := dense_extension K
  have he : Extracted L S False (sysBase e X) := by
    refine pathGenerated_le _ (extracted_tensorClosed ..) ?_ _ _ _ _ (hx.base e)
    intro D B β _ _ F j
    exact extracted_sys (CoverReady.ready hl B F j) (F.continuous_gal j) _
  change Cancels G (sysBase e X).P
  refine cancels_of_extracted np coordination he ⟨K, inferInstance, ?_⟩ ?_
  · exact (eventually_cofinite.mpr hs).mono fun _ h _ => h
  · intro F _ ef
    have : (Subgroup.inclusion (GK_antitone (e.trans ef))).range.FiniteIndex := by
      rw [Subgroup.inclusion_range]
      infer_instance
    exact hm.restrict_finiteIndex hc hx.T_mul
      (Subgroup.inclusion (GK_antitone (e.trans ef)))

end Exponential
end TruthMines.Core.NumberTheory.Transcendence
