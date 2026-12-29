/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.LocalIntegralDeterminant
public import TruthMines.Results.TripleProductBasic.BallTransform
public import TruthMines.Results.TripleProductBasic.ChartFormulas
public import TruthMines.Results.TripleProductBasic.Statement.Ambient

/-!
# Upper triangular actions on the bundle and the tensor
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Simple-root coordinates and lower-row translations

Use the actual upper unipotent and the integral subgroup of GL₃.
-/

section

variable {v}

namespace Upper

public lemma lower (u : Upper v) {i j : B} (h : j ≤ i) :
    u.val.val i j = if i = j then 1 else 0 := by
  rw [(Gn.mem_N u.val).mp u.property h,Matrix.one_apply]

public lemma first (u w : Upper v) :
    (u*w).val.val 0 1 = u.val.val 0 1 + w.val.val 0 1 := by
  change (u.val.val * w.val.val) 0 1 = _
  rw [Matrix.mul_apply,Fin.sum_univ_three,lower u (by decide : (0 : B) ≤ 0),
    lower w (by decide : (1 : B) ≤ 1),lower w (by decide : (1 : B) ≤ 2)]
  simp [add_comm]

public lemma second (u w : Upper v) :
    (u*w).val.val 1 2 = u.val.val 1 2 + w.val.val 1 2 := by
  change (u.val.val * w.val.val) 1 2 = _
  rw [Matrix.mul_apply,Fin.sum_univ_three,lower u (by decide : (0 : B) ≤ 1),
    lower u (by decide : (1 : B) ≤ 1),lower w (by decide : (2 : B) ≤ 2)]
  simp [add_comm]

public lemma first_inv (u : Upper v) : (u⁻¹).val.val 0 1 = -u.val.val 0 1 := by
  have h := first u⁻¹ u
  rw [inv_mul_cancel] at h
  exact eq_neg_of_add_eq_zero_left (h.symm.trans (Matrix.one_apply_ne (by decide)))

public lemma second_inv (u : Upper v) : (u⁻¹).val.val 1 2 = -u.val.val 1 2 := by
  have h := second u⁻¹ u
  rw [inv_mul_cancel] at h
  exact eq_neg_of_add_eq_zero_left (h.symm.trans (Matrix.one_apply_ne (by decide)))

@[expose] public def translate (y : LocalField v) : Upper v := by
  refine ⟨shear v y,?_⟩
  have h := (Whittaker.Genericity.upperUnipotentRoot (by decide : (1 : B) < 2) y).property
  rw [← Whittaker.Exhaustion.longestInversion_eq_upperUnipotent]
  exact h

public lemma translate_first (y : LocalField v) : (translate y).val.val 0 1 = 0 := by
  change Matrix.transvection (1 : B) 2 y 0 1 = _
  simp [Matrix.transvection]

public lemma translate_second (y : LocalField v) : (translate y).val.val 1 2 = y := by
  change Matrix.transvection (1 : B) 2 y 1 2 = _
  simp [Matrix.transvection]

end Upper

end

/-!
## Diagonal conjugation and the hyperspecial

Conjugating simple root coordinates gives the exact ambiguity of
an Iwasawa lift at each integer diagonal.
-/

section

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

end

/-!
## The compact action on paired rows, tensors and matrix triples

The tensor matrix is a product of three actual entries. Composition
uses the finite product of the three two-term contractions.
-/

section

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

public lemma tensor_mul (r s : Rotation v) :
    tensorMatrix v (r*s) = tensorMatrix v r * tensorMatrix v s := by
  ext a b
  simp only [tensorMatrix,Matrix.of_apply,Prod.fst_mul,Pi.mul_apply,Subgroup.coe_mul,
    Units.val_mul,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

public lemma tensor_one (v : FinPlace K) : tensorMatrix v 1 = 1 := by
  ext a b
  change (∏ i, (1 : Matrix (Fin 2) (Fin 2) (LocalField v)) (a i) (b i)) = _
  simp only [Matrix.one_apply,Fintype.prod_ite_zero,prod_const_one,funext_iff]

public lemma turn_mul (p : Ambient v) (r s : Rotation v) :
    turn v (turn v p r) s = turn v p (r*s) := by
  apply Prod.ext
  · funext i
    simp only [turn,Prod.fst_mul,Pi.mul_apply,_root_.mul_inv_rev,Subgroup.coe_mul,Units.val_mul,
      mulVec_mulVec]
  · simp only [turn,smul_vecMul,vecMul_vecMul,tensor_mul,Prod.snd_mul,Subgroup.coe_mul,
      Units.val_mul,smul_smul,mul_comm]

public lemma turn_one (p : Ambient v) : turn v p 1 = p := by
  apply Prod.ext
  · funext i
    change (1 : Matrix (Fin 2) (Fin 2) (LocalField v)) *ᵥ p.1 i = p.1 i
    rw [one_mulVec]
  · change (1 : LocalField v) • (p.2 ᵥ* tensorMatrix v 1) = p.2
    rw [tensor_one,vecMul_one,one_smul]

public lemma block_mul (r s : Rotation v) : block v (r*s) = block v r * block v s := by
  funext i
  simp only [block,Prod.fst_mul,Pi.mul_apply,Subgroup.coe_mul,map_mul]

public lemma block_one (v : FinPlace K) : block v 1 = 1 := by
  funext i
  exact map_one (Units.map (blockMatrix v))

public lemma block_inv (r : Rotation v) : block v r⁻¹ = (block v r)⁻¹ := by
  funext i
  exact map_inv (Units.map (blockMatrix v)) (r.1 i).val

public lemma turn_row (T κ : Levels) (w : Angles v) (d : LocalField v)
    (r : Rotation v) (i : B) (j : Fin 2) :
    (turn v (coordinates v T κ w d) r).1 i j =
      ((r.1 i)⁻¹).val.val j 0 * power v (T i) := by
  simp [turn,coordinates,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

public lemma turn_tensor (T κ : Levels) (w : Angles v) (d : LocalField v)
    (r : Rotation v) (a : Corner) :
    (turn v (coordinates v T κ w d) r).2 a =
      r.2.val.val * (d * tensorMatrix v r top a +
        ∑ i, entry v (κ i) (w i) * tensorMatrix v r (tip i) a) := by
  simp only [turn,coordinates,add_vecMul,sum_vecMul,single_vecMul,Pi.smul_apply,
    Pi.add_apply,Finset.sum_apply,smul_eq_mul,Matrix.row_apply]

end Geometry

end

end TruthMines.Results.TripleProductBasic
