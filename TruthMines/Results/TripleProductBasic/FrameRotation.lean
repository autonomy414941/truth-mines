/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.CompactRoots

/-!
# Realization of arbitrary integral row translations and angular parameters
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

namespace Canonical

variable {v}

private lemma one_matrix (u : Angular v) {s : LocalField v} (hs : ‖s‖ ≤ 1) :
    ∃ a : ↥(finitePlaceIntegralSubgroup 2 v), a.val.val 1 0 = 0 ∧ a.val.val 0 0 = 1 ∧
      a.val.val 0 1 = s ∧ a.val.val 1 1 = u.val.val⁻¹ := by
  let t : Fin 2 → (LocalField v)ˣ := ![1,u.val⁻¹]
  have ht : Gn.diag t ∈ finitePlaceIntegralSubgroup 2 v := by
    apply compact_diagonal
    intro i
    fin_cases i
    · exact norm_one
    · change ‖(u.val⁻¹).val‖ = 1
      rw [Units.val_inv_eq_inv_val,norm_inv,(Place.mem_subgroup_fin v _).mp u.property,inv_one]
  have hu : line v s ∈ finitePlaceIntegralSubgroup 2 v :=
    compact_root (by decide : (0 : Fin 2) ≠ 1) hs
  refine ⟨⟨_,Subgroup.mul_mem _ ht hu⟩,?_⟩
  have he (i j) : (Gn.diag t * line v s).val i j =
      (t i).val * Matrix.transvection (0 : Fin 2) 1 s i j :=
    Matrix.diagonal_mul _ _ _ _
  simp [he,t,Matrix.transvection,Units.val_inv_eq_inv_val]

public lemma frame_rotation (u : Angles v) {ε : LocalField v} (he : ‖ε‖ = 1)
    {s : Triple v} (hs : ∀ i, ‖s i‖ ≤ 1) :
    ∃ r : Rotation v, aligned r ∧ epsilon r = ε ∧
      ∀ i, (r.1 i).val.val 0 0 = 1 ∧ (r.1 i).val.val 0 1 = s i ∧
        ((r.1 i).val.val 1 1)⁻¹ = (u i).val.val := by
  choose a ha hb hc hd using fun i => one_matrix (u i) (hs i)
  obtain ⟨z,hz⟩ := unit_angle ε he
  let r : Rotation v := (a,z * ∏ i, u i)
  refine ⟨r,ha,?_,fun i => ⟨hb i,hc i,by simp only [r,hd,inv_inv]⟩⟩
  have hq : (∏ i, u i).val.val = ∏ i, (u i).val.val := by
    simp only [Fin.prod_univ_three,Subgroup.coe_mul,Units.val_mul]
  have hn : (∏ i, (u i).val.val) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => Units.ne_zero _
  simp only [epsilon,r,Subgroup.coe_mul,Units.val_mul,hz,hq,hd,prod_inv_distrib,
    mul_inv_cancel_right₀ hn]

public lemma inverse_first {r : Rotation v} (ha : aligned r) (i : B)
    (hh : (r.1 i).val.val 0 0 = 1) : ((r.1 i)⁻¹).val.val 0 0 = 1 := by
  have ht : ((r.1 i)⁻¹).val.val * (r.1 i).val.val = 1 :=
    congrArg (fun z : FinitePlaceGL 2 v => z.val) (inv_mul_cancel (r.1 i).val)
  have he := congrArg (fun M => M 0 0) ht
  simpa only [Matrix.mul_apply,Fin.sum_univ_two,ha i,hh,mul_one,mul_zero,add_zero,
    Matrix.one_apply_eq] using he

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
