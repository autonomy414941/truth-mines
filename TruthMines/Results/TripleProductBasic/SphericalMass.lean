/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FlagCells

/-!
# Discrete mass formula for spherical waves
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

open scoped Function

variable {v}

public lemma cell_partition (v : FinPlace K) :
    Pairwise (Disjoint on (fun m : Level => m.cell v)) ∧
      (⋃ m : Level, m.cell v) = Set.univ := by
  constructor
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro g ha hb
    obtain ⟨u,h,m,k,rfl⟩ := decompose v g
    exact hab (((m.mem_cell v u h k a).mp ha).symm.trans ((m.mem_cell v u h k b).mp hb))
  · apply Set.eq_univ_of_forall
    intro g
    obtain ⟨u,h,m,k,rfl⟩ := decompose v g
    exact Set.mem_iUnion.mpr ⟨m,(m.mem_cell v u h k m).mpr rfl⟩

public lemma integral_spherical {f : Gamma v → ℝ≥0∞}
    (hN : ∀ (u : Uppers v) (h : ShortUppers v) g, f (upper v u h * g) = f g)
    (hK : ∀ (k : KParts v) g, f (g * pack v k) = f g) :
    (∫⁻ g, f g ∂flagMeasure v) = ∑' m : Level, Q v m.modulus * f (m.torus v) := by
  have h := lintegral_iUnion (μ := flagMeasure v) (fun m => Level.cell_measurable v m)
    (cell_partition v).1 (f := f)
  rw [(cell_partition v).2,Measure.restrict_univ] at h
  refine h.trans (tsum_congr fun m => ?_)
  rw [mul_comm,← m.cell_mass,← setLIntegral_const]
  apply setLIntegral_congr_fun (m.cell_measurable v)
  intro g hg
  obtain ⟨u,s,a,k,rfl⟩ := decompose v g
  obtain rfl := (a.mem_cell v u s k m).mp hg
  rw [hK,hN]

namespace Wave

variable {χ : Scale v} {f : Gamma v → ℂ} (hf : Wave χ f)
  (hk : ∀ (k : KParts v) g, f (g * pack v k) = f g)
include hk

public lemma layer_pack (r : ℤ) (k : KParts v) (g : Gamma v) :
    layer v r f (g * pack v k) = layer v r f g := by
  simp only [layer,grade_mul,grade_pack,add_zero,fiberMass,← mul_assoc,hk]

include hf in
public lemma norm_spherical : squareNorm v f =
    ∑' m : Level, Q v m.modulus * layer v 0 f (m.torus v) := by
  rw [hf.square_formula]
  exact integral_spherical (hf.layer_upper 0) (layer_pack hk 0)

end Wave

end Fourier

end TruthMines.Results.TripleProductBasic
