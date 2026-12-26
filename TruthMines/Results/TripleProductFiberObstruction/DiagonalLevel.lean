/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Whittaker
public import TruthMines.Results.TripleProductFiberObstruction.ChartMatrices

/-!
# An open subgroup containing the last compact torus

Use matrices integral in both directions and diagonal modulo the
maximal ideal. The simple-root character vanishes on the intersection
with the upper unipotent subgroup.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix Filter Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic

variable {n : ℕ}

private def bounds (g : G n) : Prop :=
  ∀ i j, ‖g.val i j‖ ≤ 1 ∧ (i ≠ j → ‖g.val i j‖ < 1)

private lemma bounds_one : bounds (1 : G n) := by
  intro i j
  by_cases h : i = j <;> simp [h]

private lemma bounds_mul {a b : G n} (ha : bounds a) (hb : bounds b) : bounds (a*b) := by
  intro i j
  obtain ⟨l,_,h⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (show (@Finset.univ (Fin n) _).Nonempty from ⟨i,Finset.mem_univ _⟩)
    (fun k => a.val i k * b.val k j)
  rw [norm_mul] at h
  rw [Units.val_mul,Matrix.mul_apply]
  refine ⟨h.trans ((mul_le_of_le_one_left (norm_nonneg _) (ha i l).1).trans (hb l j).1),fun hij => h.trans_lt ?_⟩
  by_cases hil : i = l
  · exact (mul_le_of_le_one_left (norm_nonneg _) (ha i l).1).trans_lt
      ((hb l j).2 (hil ▸ hij))
  · exact (mul_le_of_le_one_right (norm_nonneg _) (hb l j).1).trans_lt ((ha i l).2 hil)

public def diagonalLevel (n : ℕ) : Subgroup (G n) where
  carrier := {g | bounds g ∧ bounds g⁻¹}
  one_mem' := ⟨bounds_one,by rw [inv_one]; exact bounds_one⟩
  inv_mem' {g} h := ⟨h.2,by rw [inv_inv]; exact h.1⟩
  mul_mem' {a b} ha hb :=
    ⟨bounds_mul ha.1 hb.1, by rw [_root_.mul_inv_rev]; exact bounds_mul hb.2 ha.2⟩

public lemma level_nhds : (diagonalLevel n : Set (G n)) ∈ 𝓝 1 := by
  have he : ∀ᶠ g in 𝓝 (1 : G n), bounds g := by
    unfold bounds
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h := ((Units.continuous_val.matrix_elem i j).sub
      (continuous_const (y := (1 : G n).val i j))).norm.tendsto (1 : G n)
    simp only [Pi.sub_apply,sub_self,norm_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with g hg
    refine ⟨?_,fun hij => by simpa [Matrix.one_apply_ne hij] using hg⟩
    calc
      _ = ‖(g.val i j - (1 : G n).val i j) + (1 : G n).val i j‖ := by rw [sub_add_cancel]
      _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (le_of_lt hg) (bounds_one i j).1)
  have hi := continuous_inv.tendsto (1 : G n)
  rw [inv_one] at hi
  exact he.and (hi.eventually he)

public lemma small_roots (u : Gn.N n K) (hu : u.val ∈ diagonalLevel n) :
    ‖globalSimpleRootSum u‖ < 1 := by
  by_cases h : (Finset.univ : Finset (Fin (n-1))).Nonempty
  · obtain ⟨i,_,hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h
      (fun j => u.val.val ⟨j.val,by omega⟩ ⟨j.val+1,by omega⟩)
    exact hi.trans_lt ((hu.1 _ _).2 (by intro e; have := congrArg Fin.val e; simp at this))
  · simp [globalSimpleRootSum,Finset.not_nonempty_iff_eq_empty.mp h]

private lemma arg_diag (t : Kˣ) :
    (argument 1 t).val = diagonal (fun i => if i = 3 then ((t⁻¹ : Kˣ) : K) else 1) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> rfl

private lemma arg_inv (t : Kˣ) : (argument 1 t)⁻¹ = argument 1 t⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul,arg_diag,arg_diag,diagonal_mul_diagonal,Units.val_one]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma bounds_arg {t : Kˣ} (ht : ‖t.val‖ = 1) : bounds (argument 1 t) := by
  intro i j
  rw [arg_diag,Matrix.diagonal_apply]
  split_ifs <;> simp_all [Units.val_inv_eq_inv_val]

public lemma level_arg {t : Kˣ} (ht : ‖t.val‖ = 1) : argument 1 t ∈ diagonalLevel 4 := by
  refine ⟨bounds_arg ht,?_⟩
  rw [arg_inv]
  exact bounds_arg (by rw [Units.val_inv_eq_inv_val,norm_inv,ht,inv_one])

public lemma unit_of_arg {t : Kˣ} {u : Gn.N 4 K}
    (h : u.val⁻¹ * argument 1 t ∈ diagonalLevel 4) : ‖t.val‖ = 1 := by
  have h₁ := (h.1 3 3).1
  have h₂ := (h.2 3 3).1
  have hd (v : Gn.N 4 K) : v.val.val 3 3 = 1 := by
    exact (show (Pattern.full 4).Fits v.val.val from v.property) (i := 3) (j := 3) (by change ¬(3 : Fin 4) < 3; decide)
      |>.trans (Matrix.one_apply_eq _)
  rw [Units.val_mul,arg_diag,Matrix.mul_diagonal, ite_eq_left rfl,
    show u.val⁻¹.val 3 3 = 1 from hd u⁻¹, one_mul,Units.val_inv_eq_inv_val,norm_inv] at h₁
  rw [_root_.mul_inv_rev,inv_inv,arg_inv,Units.val_mul,arg_diag,Matrix.diagonal_mul, ite_eq_left rfl,
    inv_inv,hd,mul_one] at h₂
  exact le_antisymm h₂ ((inv_le_one₀ (norm_pos_iff.mpr t.ne_zero)).mp h₁)

end TruthMines.Results.TripleProductFiberObstruction.Chart
