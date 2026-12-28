/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Cyclic
public import TruthMines.Results.TripleProductBasic.DiagonalAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Twisted inverse transpose on the effective group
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

public lemma axis_mem (a : Angular v) : axis v a ∈ finitePlaceIntegralSubgroup 2 v := by
  apply compact_diagonal
  intro i
  fin_cases i
  · exact norm_one
  · exact (Place.mem_subgroup_fin v a.val).mp a.property

public lemma axis_tinv (a : Angular v) : Gn.tinv (axis v a) = (axis v a)⁻¹ := by
  apply Units.ext
  rw [Gn.val_tinv,axis,← map_inv,Gn.val_diag,Matrix.diagonal_transpose]

public lemma pack_mul (k k' : KParts v) : pack v (k*k') = pack v k * pack v k' :=
  Prod.ext rfl (Prod.ext rfl (one_mul _).symm)

public lemma pack_inv (k : KParts v) : pack v k⁻¹ = (pack v k)⁻¹ :=
  Prod.ext rfl (Prod.ext rfl inv_one.symm)

public lemma twist_compact (β : Angles v) : ∃ k, twist v β = pack v k :=
  ⟨(1,fun i => ⟨axis v (β i),axis_mem v (β i)⟩),rfl⟩

public lemma theta_twist (β : Angles v) : theta v (twist v β) = (twist v β)⁻¹ := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => axis_tinv v _) rfl)
  change Gn.tinv (1 : FinitePlaceGL 3 v) = 1⁻¹
  rw [map_one,inv_one]

public lemma theta_mul (g h : Gamma v) : theta v (g*h) = theta v g * theta v h := by
  refine Prod.ext (funext fun _ => map_mul _ _ _) (Prod.ext (funext fun _ => map_mul _ _ _) ?_)
  change (g.2.2 * h.2.2)⁻¹ = g.2.2⁻¹ * h.2.2⁻¹
  rw [mul_inv_rev,mul_comm]

@[expose] public def dual (β : Angles v) : Gamma v →* Gamma v where
  toFun := dualAction v β
  map_one' := by
    have h : theta v 1 = 1 := by simp [theta,Pi.one_def]
    rw [dualAction,h,mul_one,mul_inv_cancel]
  map_mul' g h := by rw [dualAction,dualAction,dualAction,theta_mul]; group

public lemma dual_twice (β : Angles v) : Function.Involutive (dual v β) := by
  intro g
  have ht : theta v (theta v g) = g :=
    Prod.ext rfl (Prod.ext rfl (inv_inv g.2.2))
  have hi : theta v (twist v β)⁻¹ = twist v β := by
    simp only [theta,twist,Prod.fst_inv,Prod.snd_inv,Pi.inv_apply,Pi.one_def,map_inv,map_one,
      axis_tinv,inv_inv,inv_one]
  change dualAction v β (dualAction v β g) = _
  rw [dualAction,dualAction,theta_mul,theta_mul,theta_twist,hi,ht]
  group

end Fourier

end TruthMines.Results.TripleProductBasic
