/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.DualAction
public import TruthMines.Results.TripleProductBasic.SphericalInvolution
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LocalModel

/-!
# Reduction to transpose invariance of the spherical double cosets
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

private lemma inverse_cell {n : ℕ} (g : FinitePlaceGL n v) :
    ∃ k l : ↥(finitePlaceIntegralSubgroup n v), Gn.tinv g = k.val * g⁻¹ * l.val := by
  have h := (Spherical.transpose_fixes_doubleCosets v g⁻¹).symm
  rw [map_inv,inv_inv] at h
  obtain ⟨k,hk,l,hl,he⟩ := DoubleCoset.eq.mp h
  exact ⟨⟨k,hk⟩,⟨l,hl⟩,he⟩

public lemma theta_cell (g : Gamma v) :
    ∃ k l, theta v g = pack v k * g⁻¹ * pack v l := by
  choose k l he using fun i => inverse_cell v (g.1 i)
  choose k' l' he' using fun i => inverse_cell v (g.2.1 i)
  refine ⟨(k,k'),(l,l'),Prod.ext (funext he) (Prod.ext (funext he') ?_)⟩
  change g.2.2⁻¹ = 1 * g.2.2⁻¹ * 1
  simp

public lemma dual_reverses (β : Angles v) : reverses (pack v) (dual v β) := by
  intro g
  obtain ⟨k,l,he⟩ := theta_cell v g
  obtain ⟨a,ha⟩ := twist_compact v β
  refine ⟨a*k,l*a⁻¹,?_⟩
  change dualAction v β g = _
  rw [dualAction,ha,he,pack_mul,pack_mul,pack_inv]
  simp only [mul_assoc]

end Fourier

end TruthMines.Results.TripleProductBasic
