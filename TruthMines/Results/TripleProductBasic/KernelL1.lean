/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Kernel
public import TruthMines.Results.TripleProductBasic.AverageIntegral

/-!
# Joint integrability before cancellation under the integral

For fixed torus orders and fixed matrices we only need a compact
set, since the Iwasawa factors translate the support by a constant.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

variable {χ : Scale v} {A : Weights} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ (average (balanced v) A) F) (hw : unramified v χ α W)

private def shift (c : Triple v) : Domain v ≃ₜ Domain v :=
  (Homeomorph.refl _).prodCongr ((Homeomorph.addRight c).prodCongr (Homeomorph.refl _))

include h hw

public lemma Lifts.integrable (P : Parameters) (t : Shell) (g : Groups v) :
    Integrable (kernel v χ F P α W t g) (localMeasures v) := by
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  let x := Base.read t.T t.κ m
  by_cases hm : x.diagonal = m
  swap
  · rw [h.kernel_zero P α W t u m k hm]
    exact integrable_zero _ _ _
  rw [← hm]
  let e := shift (lastRoot u)
  let l := onChart v (average (balanced v) A) x ∘ e
  have hl : Continuous l := (average_smooth A (balanced_smooth v) x).continuous.comp e.continuous
  have hs : HasCompactSupport l := (slice_compact x (average_supported A (balanced_support v))).comp_homeomorph e
  let ξ (a : Variables v) := oscillator v χ x t.p a.1 a.2.1 (a.2.2.1 + lastRoot u) a.2.2.2
  have ho : Continuous ξ := by
    have hz : Continuous (fun a : Variables v => a.1.val.val) :=
      Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
    exact (phase_continuous v χ).comp ((continuous_const.mul hz).mul
      ((joint_continuous v x).comp (e.continuous.comp continuous_snd)))
  have he : kernel v χ F P α W t (matrixTuple u x.diagonal k) =
      fun a => prefactor P α W x t.p * (l a.2 * ξ a) :=
    funext fun a => h.kernel_value hw P x t.p u k a
  rw [he]
  let : SecondCountableTopology (Angular v) :=
    (Units.isEmbedding_val₀.comp (Topology.IsEmbedding.subtypeVal
      (p := fun u => u ∈ Place.subgroup (Place.fin v)))).secondCountableTopology
  unfold localMeasures volume tensorHaar angularHaar angles
  apply (continuous_const.mul ((hl.comp continuous_snd).mul ho)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro ((isCompact_univ (X := Angular v)).prod hs.isCompact)
  intro a ha
  have hn : a.2 ∉ tsupport l := fun hl => ha ⟨Set.mem_univ _,hl⟩
  change prefactor P α W x t.p * (l a.2 * ξ a) = 0
  rw [image_eq_zero_of_notMem_tsupport hn,zero_mul,mul_zero]

end TruthMines.Results.TripleProductBasic
