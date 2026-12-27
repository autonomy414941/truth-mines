/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FlagMeasure

/-!
# Right translation of functions on all six flag quotients

Use openness to descend a continuous nonnegative function before
integrating. This permits arbitrary choices of representatives.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

open TruthMines.Core.MeasureTheory.InverseCoset
open Topology

variable {n : ℕ}

public lemma countableGL : SecondCountableTopology (FinitePlaceGL n v) := by
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) (LocalField v)) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → LocalField v))
  exact (GodementJacquet.matrixVal_isOpenEmbedding v n).isEmbedding.secondCountableTopology

attribute [local instance] countableGL

public lemma countableFlag : SecondCountableTopology (LeftUnipotentQuotient n v) := by
  have h : IsOpenQuotientMap (leftUnipotentProjection (n := n) v) :=
    ⟨inverseCoset_surj _,continuous_inverseCoset _,isOpenMap_inverseCoset _⟩
  exact h.secondCountableTopology

attribute [local instance] countableFlag

private lemma projectTrio (n : ℕ) :
    IsOpenQuotientMap (fun g : B → FinitePlaceGL n v =>
      fun i => leftUnipotentProjection v (g i)) := by
  let p : B → FinitePlaceGL n v → LeftUnipotentQuotient n v :=
    fun _ => leftUnipotentProjection v
  have hs (i) : Function.Surjective (p i) := inverseCoset_surj _
  refine ⟨Function.Surjective.piMap hs,?_,IsOpenMap.piMap
    (f := p) (fun _ => isOpenMap_inverseCoset _) (Filter.Eventually.of_forall hs)⟩
  exact continuous_pi fun i => (continuous_inverseCoset _).comp (continuous_apply i)

public lemma projectOpen : IsOpenQuotientMap (projection v) := by
  have h : IsOpenQuotientMap (id : Multiplicative ℤ → Multiplicative ℤ) :=
    ⟨Function.surjective_id,continuous_id,fun s hs => by simpa only [Set.image_id] using hs⟩
  exact (projectTrio v 3).prodMap ((projectTrio v 2).prodMap h)

public abbrev ShortUppers := B → ↥(Gn.N 2 (LocalField v))

@[expose] public def upper (u : Uppers v) (h : ShortUppers v) : Gamma v :=
  (fun i => (u i).val,fun i => (h i).val,1)

variable {v}

private lemma fibers {g g' : Gamma v} (he : projection v g = projection v g') :
    ∃ (u : Uppers v) (h : ShortUppers v), g' = upper v u h * g := by
  have ht := congrArg (fun a : BaseFlags v => a.2.2) he
  have h₃ := congrArg Prod.fst he
  have h₂ := congrArg (fun a : BaseFlags v => a.2.1) he
  choose u hu using fun i => (inverseCoset_eq_iff _ _ _).mp (congrFun h₃ i)
  choose h hh using fun i => (inverseCoset_eq_iff _ _ _).mp (congrFun h₂ i)
  refine ⟨u,h,Prod.ext (funext hu) (Prod.ext (funext hh) ?_)⟩
  change g'.2.2 = 1 * g.2.2
  rw [one_mul]
  exact ht.symm

public lemma integrate_flag {f : Gamma v → ℝ≥0∞} (hf : Continuous f)
    (hN : ∀ (u : Uppers v) (h : ShortUppers v) g, f (upper v u h * g) = f g)
    (a : Gamma v) :
    (∫⁻ g, f (g*a) ∂flagMeasure v) = ∫⁻ g, f g ∂flagMeasure v := by
  obtain ⟨e,he⟩ := (projectOpen v).surjective.hasRightInverse
  let F := f ∘ e
  have h (g) : F (projection v g) = f g := by
    obtain ⟨u,s,hs⟩ := fibers (he (projection v g)).symm
    exact (congrArg f hs).trans (hN u s g)
  have hc : Continuous F := (projectOpen v).isQuotientMap.continuous_iff.mpr
    (by rw [show F ∘ projection v = f from funext h]; exact hf)
  have hs := (project_shift v a).lintegral_comp hc.measurable
  have ht := (project_shift v 1).lintegral_comp hc.measurable
  simpa only [h,mul_one] using hs.trans ht.symm

end Fourier

end TruthMines.Results.TripleProductBasic
