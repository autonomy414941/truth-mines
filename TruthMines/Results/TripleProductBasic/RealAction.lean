/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.AntiIsometry
public import TruthMines.Results.TripleProductBasic.StrongAction

/-!
# Real structure on the full spherical summand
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

variable {v} (χ : Scale v)

public lemma preserves_part (x : Space v) (hx : x ∈ sphericalPart χ) :
    anti v x ∈ sphericalPart χ := by
  let N := (sphericalPart χ).comap (anti v).toLinearMap
  have hc : IsClosed (N : Set (Space v)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (anti v).continuous
  have h : sphericalPart χ ≤ N := by
    apply Submodule.topologicalClosure_minimal _ _ hc
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change anti v (family χ a) ∈ sphericalPart χ
    rw [anti_family]
    exact (label χ (partner a)).property
  exact h hx

@[expose] public def realMap :
    sphericalPart χ →SL[starRingEnd ℂ] sphericalPart χ :=
  (anti v).toContinuousLinearMap.restrict (preserves_part χ)

public lemma realMap_label (a : Labels χ) :
    realMap χ (label χ a) = label χ (partner a) := Subtype.ext (anti_family a)

public lemma realMap_twice : Function.Involutive (realMap χ) := by
  let A : sphericalPart χ →L[ℂ] sphericalPart χ := (realMap χ).comp (realMap χ)
  have h : A = ContinuousLinearMap.id ℂ (sphericalPart χ) := by
    apply ContinuousLinearMap.ext_on (label_total χ)
    rintro _ ⟨a,rfl⟩
    change realMap χ (realMap χ (label χ a)) = label χ a
    rw [realMap_label,realMap_label,partner_twice]
  exact fun x => DFunLike.congr_fun h x

variable {χ} {R : Gamma v →* Operators χ}

public lemma rightAction.real_comm (hR : rightAction χ R) (g : Gamma v) (x : sphericalPart χ) :
    realMap χ (R g x) = R g (realMap χ x) := by
  let A := (R g).toLinearIsometry.toContinuousLinearMap
  have he : (realMap χ).comp A = A.comp (realMap χ) := by
    apply ContinuousLinearMap.ext_on (label_total χ)
    rintro _ ⟨a,rfl⟩
    change realMap χ (R g (Fourier.label χ a)) = R g (realMap χ (Fourier.label χ a))
    rw [hR.label,acted,realMap_label,realMap_label,hR.label]
    rfl
  exact DFunLike.congr_fun he x

public lemma rightAction.real_form (hR : rightAction χ R) : RealForm R (realMap χ) where
  twice := realMap_twice χ
  add := map_add _
  smul := map_smulₛₗ _
  inner x y := anti_inner v x.val y.val
  comm := hR.real_comm

end Fourier

end TruthMines.Results.TripleProductBasic
