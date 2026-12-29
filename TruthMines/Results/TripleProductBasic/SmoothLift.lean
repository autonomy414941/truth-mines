/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Lift
public import TruthMines.Results.TripleProductBasic.Covariance

/-!
# Joint local constancy on matrices and fiber coordinates

Fixing a representative gives local constancy in the fiber.
The same representative works in a full compact open coset.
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

namespace Lifts

variable {χ : Scale v} {f : Section v} {F : Bundle v} (h : Lifts χ f F)
include h

private lemma fixed (hf : smooth v f) (T κ : Orders) (g : Groups v) :
    IsLocallyConstant (fun z : Angles v × LocalField v => F T κ z.1 z.2 g) := by
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  unfold Lifts at h
  simp only [h,value]
  by_cases hm : (Base.read T κ m).diagonal = m
  · simp only [ite_eq_left hm]
    have hc : Continuous (fun z : Angles v × LocalField v => (z.1,lastRoot u,z.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    exact (IsLocallyConstant.const _).mul ((hf _).comp_continuous hc)
  · simp only [ite_eq_right hm]
    exact IsLocallyConstant.const _

public lemma smoothness (hf : smooth v f) : bundleSmooth v F := by
  intro T κ
  rw [IsLocallyConstant.iff_exists_open]
  rintro ⟨w,d,g⟩
  obtain ⟨U,hU,hwd,hf'⟩ :=
    (IsLocallyConstant.iff_exists_open _).mp (h.fixed hf T κ g) (w,d)
  let R : Set (Groups v) := Set.univ.pi fun _ => (finitePlaceIntegralSubgroup 3 v :
    Set (FinitePlaceGL 3 v))
  have hr : IsOpen R := isOpen_set_pi Set.finite_univ
    (fun _ _ => finitePlaceIntegralSubgroup_isOpen 3 v)
  let map : Angles v × LocalField v × Groups v → (Angles v × LocalField v) × Groups v :=
    fun z => ((z.1,z.2.1),g⁻¹ * z.2.2)
  have hc : Continuous map := (continuous_fst.prodMk continuous_snd.fst).prodMk
    (continuous_const.mul continuous_snd.snd)
  refine ⟨map ⁻¹' (U ×ˢ R),(hU.prod hr).preimage hc,⟨hwd,?_⟩,?_⟩
  · change g⁻¹ * g ∈ R
    rw [inv_mul_cancel]
    exact fun _ _ => (finitePlaceIntegralSubgroup 3 v).one_mem
  · rintro ⟨w',d',g'⟩ ⟨hwd',hg'⟩
    let k : CompactFactors v := fun i => ⟨(g i)⁻¹ * g' i,hg' i (Set.mem_univ _)⟩
    have he : (fun i => g i * (k i).val) = g' := funext fun _ => mul_inv_cancel_left _ _
    exact (show F T κ w' d' g' = F T κ w' d' g by
      simpa only [he] using h.right T κ w' d' g k).trans (hf' _ hwd')

end Lifts

end TruthMines.Results.TripleProductBasic
