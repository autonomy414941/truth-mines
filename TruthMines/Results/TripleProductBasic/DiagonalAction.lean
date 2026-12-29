/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Unitriangular
public import TruthMines.Results.TripleProductBasic.LocalOrder
public import TruthMines.Core.NumberTheory.Automorphic.LocalIntegralDeterminant

/-!
# Diagonal conjugation and the hyperspecial

Conjugating simple root coordinates gives the exact ambiguity of
an Iwasawa lift at each integer diagonal.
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

public lemma compact_diagonal {n : ℕ} (t : Fin n → (LocalField v)ˣ) (h : ∀ i, ‖(t i).val‖ = 1) :
    Gn.diag t ∈ finitePlaceIntegralSubgroup n v := by
  rw [finitePlaceIntegralSubgroup,integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff]
  have he : ∀ (a : Fin n → (LocalField v)ˣ), (∀ i, ‖(a i).val‖ = 1) →
      ∀ i j, (Gn.diag a).val i j ∈ (Place.fin v).subring := by
    intro a ha i j
    change (Matrix.diagonal (fun i => (a i).val)) i j ∈ (Place.fin v).subring
    rw [Place.mem_subring_fin,Matrix.diagonal_apply]
    split <;> simp [ha]
  refine ⟨he t h,?_⟩
  rw [← map_inv]
  exact he t⁻¹ (by intro i; simp [Units.val_inv_eq_inv_val,h])

namespace Upper

public lemma conjugate_apply (t : B → (LocalField v)ˣ) (u : Upper v) (i j : B) :
    (Gn.diag t * u.val * (Gn.diag t)⁻¹).val i j =
      (t i).val * u.val.val i j * (t j).val⁻¹ := by
  rw [← map_inv]
  change (Matrix.diagonal (fun l => (t l).val) * u.val.val *
    Matrix.diagonal (fun l => ((t l)⁻¹).val)) i j = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Units.val_inv_eq_inv_val]

@[expose] public def conjugate (t : B → (LocalField v)ˣ) (u : Upper v) : Upper v := by
  refine ⟨Gn.diag t * u.val * (Gn.diag t)⁻¹,(Gn.mem_N _).mpr ?_⟩
  intro i j h
  rw [conjugate_apply,lower u h,Matrix.one_apply]
  split
  next he => subst j; simp [(t i).ne_zero]
  next => simp

public lemma conjugate_val (t : B → (LocalField v)ˣ) (u : Upper v) (i j : B) :
    (conjugate t u).val.val i j = (t i).val * u.val.val i j * (t j).val⁻¹ :=
  conjugate_apply t u i j

public lemma conjugate_mul (t : B → (LocalField v)ˣ) (u : Upper v) :
    (conjugate t u).val * Gn.diag t = Gn.diag t * u.val := by
  exact inv_mul_cancel_right _ _

end Upper

public lemma root_ambiguity {u w : Upper v} {k k' : ↥(finitePlaceIntegralSubgroup 3 v)}
    {m : B → ℤ} (h : u.val * iwasawaDiagonal v m * k.val =
      w.val * iwasawaDiagonal v m * k'.val) (i j : B) :
    ‖(u⁻¹ * w).val.val i j‖ ≤ v.step ^ (m j - m i) := by
  let t : B → (LocalField v)ˣ := fun i => v.uniformizer ^ m i
  have he : (Upper.conjugate t⁻¹ (u⁻¹ * w)).val = (k * k'⁻¹).val := by
    change Gn.diag t⁻¹ * (u.val⁻¹ * w.val) * (Gn.diag t⁻¹)⁻¹ = k.val * k'.val⁻¹
    rw [map_inv,inv_inv]
    change _ * iwasawaDiagonal v m = _
    have hw : w.val * iwasawaDiagonal v m =
        u.val * iwasawaDiagonal v m * k.val * k'.val⁻¹ :=
      (eq_mul_inv_iff_mul_eq.mpr h.symm)
    change (iwasawaDiagonal v m)⁻¹ * (u.val⁻¹ * w.val) * iwasawaDiagonal v m = _
    rw [mul_assoc,mul_assoc,hw]
    group
  have hb := finitePlaceIntegralEntryNorm v (k * k'⁻¹).property i j
  rw [← he,Upper.conjugate_val,Pi.inv_apply,Pi.inv_apply,Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val,inv_inv] at hb
  change ‖(power v (m i))⁻¹ * (u⁻¹ * w).val.val i j * power v (m j)‖ ≤ 1 at hb
  rw [norm_mul,norm_mul,norm_inv,norm_power,norm_power,← div_eq_inv_mul,
    zpow_neg v.step (m j),← div_eq_mul_inv,div_le_iff₀ (zpow_pos v.step_pos _),one_mul,
    div_le_iff₀ (zpow_pos v.step_pos _),← zpow_add₀ v.step_pos.ne'] at hb
  exact hb

end TruthMines.Results.TripleProductBasic
