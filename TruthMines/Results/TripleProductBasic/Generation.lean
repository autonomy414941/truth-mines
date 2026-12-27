/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SphericalAction
public import TruthMines.Results.TripleProductBasic.OrbitGeneration
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Generation by the fixed vectors on the identity slice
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

variable {v} {χ : Scale v} {R : Gamma v →* Operators χ} (hR : rightAction χ R)

include hR in
public lemma rightAction.label (a : Labels χ) (g : Gamma v) :
    R g (Fourier.label χ a) = acted χ g a :=
  Subtype.ext (hR _ a.1.property a.2 _ rfl g)

include hR in
public lemma rightAction.fixed (f : {f : Gamma v → ℂ // Seed χ f}) :
    FixedBy R (pack v) (Fourier.label χ (f,1)) := by
  intro k
  apply Subtype.ext
  rw [hR _ f.property (1 : Gamma v) _ rfl,mul_one]
  change vector v f.val (pack v k) = vector v f.val 1
  have he : shift v f.val (pack v k) = shift v f.val 1 := by
    funext g
    rw [shift,shift,mul_one,f.property.fixed]
  rw [vector,vector,he]

include hR in
public lemma rightAction.generated : Generated R (pack v) := by
  let : CompleteSpace (sphericalPart χ) := complete_part χ
  intro x hx
  have hc := (Submodule.dense_iff_topologicalClosure_eq_top.mp (label_total χ))
  have ho := Submodule.topologicalClosure_eq_top_iff.mp hc
  have h : x ∈ (Submodule.span ℂ (Set.range (Fourier.label χ)))ᗮ := by
    apply orthogonal_range.mpr
    rintro ⟨f,g⟩
    have ht := hx _ (hR.fixed f) g
    rwa [hR.label,acted,mul_one] at ht
  rw [ho] at h
  exact h

end Fourier

end TruthMines.Results.TripleProductBasic
