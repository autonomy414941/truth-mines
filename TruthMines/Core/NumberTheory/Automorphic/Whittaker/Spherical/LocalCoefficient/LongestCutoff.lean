module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.LongestSplit
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RootShell
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Support

/-!
# The cutoff on the actual split longest cell
-/

@[expose] public section

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Exhaustion
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Genericity

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "Nint" => inversionUnipotentIntegers v L
local notation "O" => Place.subring (Place.fin v)
local notation "π" => (v.uniformizer : Fv)

theorem upperUnipotentRoot_mem_integral_iff {i j : Fin n} (h : i < j) (x : Fv) :
    upperUnipotentRoot h x ∈ Nint ↔ ‖x‖ ≤ 1 := by
  change GeneralLinearGroup.transvection i j h.ne x ∈ integralSubgroup n O ↔ _
  refine ⟨?_,fun hx => transvection_mem_integralSubgroup O h.ne (Local.mem_integers.mpr hx)⟩
  intro hx
  rw [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff] at hx
  have he := hx.1 i j
  change Matrix.transvection i j x i j ∈ O at he
  have hval : Matrix.transvection i j x i j = x := by simp [Matrix.transvection,h.ne]
  exact Local.mem_integers.mp (hval ▸ he)

private theorem contraction_simpleRoot {i j : Fin n} (h : IsSimpleRoot i j) (x : Fv) (m : ℕ) :
    contraction v m (upperUnipotentRoot h.lt x) = upperUnipotentRoot h.lt (π^m*x) := by
  let b : Fin n → ℤ := fun k => ((m*k.val : ℕ) : ℤ)
  let d := Gn.diag (diagonalPowers (n := n) v m)
  have he : torusDiagonal v b = d := by
    unfold torusDiagonal
    apply congrArg (Gn.diag : (Fin n → Fvˣ) → _)
    funext k
    change v.uniformizer ^ ((m*k.val : ℕ) : ℤ) = v.uniformizer ^ (m*k.val)
    rw [zpow_natCast]
  have hj : b j-b i = (m : ℤ) := by
    change i.val+1 = j.val at h
    simp only [b,← h,Nat.mul_add,mul_one,Nat.cast_add]
    ring
  apply Subtype.ext
  change (Gn.diag (diagonalPowers v m)⁻¹ * (upperUnipotentRoot h.lt x).val *
    (Gn.diag (diagonalPowers v m)⁻¹)⁻¹) = _
  rw [map_inv]
  change d⁻¹ * (upperUnipotentRoot h.lt x).val * d⁻¹⁻¹ = _
  rw [inv_inv,← he,torusDiagonal_conj_upperRoot v b h.lt x,hj,zpow_natCast]

theorem upperUnipotentRoot_mem_level_iff {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (m : ℕ) :
    upperUnipotentRoot h.lt t ∈ unipotentLevel v m ↔ t ∈ rootCutoff v m := by
  change contraction v m (upperUnipotentRoot h.lt t) ∈ Nint ↔ ‖t‖ ≤ v.step^m
  rw [contraction_simpleRoot v h t m,upperUnipotentRoot_mem_integral_iff,norm_mul,norm_pow]
  have hπ : ‖π‖ = v.step⁻¹ := by
    simpa only [v.ord_uniformizer,_root_.zpow_neg_one] using v.norm_eq v.uniformizer
  rw [hπ,inv_pow,inv_mul_le_iff₀ (pow_pos v.step_pos _),mul_one]

theorem longSplit_level_iff_of_integral_base {i j : Fin n} (h : IsSimpleRoot i j)
    (t : Fv) (z : inversionUnipotent Fv (removeSimple i j))
    (hz : z ∈ inversionUnipotentIntegers v (removeSimple i j)) (m : ℕ) :
    longSplit v h (t,z) ∈ unipotentLevel v m ↔ t ∈ rootCutoff v m := by
  let u₀ := longSplit v h (0,z)
  let e := upperUnipotentRoot h.lt t
  have hU₀ : u₀ ∈ Nint :=
    (longSplit_integral_iff v h 0 z).mpr ⟨(Place.fin v).subring.zero_mem,hz⟩
  have hZ : u₀ ∈ unipotentLevel v 0 := by
    change contraction v 0 u₀ ∈ Nint
    suffices contraction v 0 u₀ = u₀ from this.symm ▸ hU₀
    apply Subtype.ext
    change (Gn.diag (diagonalPowers v 0)⁻¹) * u₀.val * (Gn.diag (diagonalPowers v 0)⁻¹)⁻¹ = _
    have hd : diagonalPowers (n := n) v 0 = 1 := by
      funext i
      simp [diagonalPowers]
    simp only [hd,inv_one,map_one,one_mul,mul_one]
  have hU : u₀ ∈ unipotentLevel v m := unipotentLevel_monotone v (Nat.zero_le m) hZ
  have hsplit : longSplit v h (t,z) = u₀*e := by
    apply Subtype.ext
    change (longSplit v h (t,z)).val = (longSplit v h (0,z)).val * e.val
    rw [longSplit_val,longSplit_val]
    have hy : (upperUnipotentRoot h.lt (0 : Fv)).val = 1 := by
      apply Units.ext
      change Matrix.transvection i j (0 : Fv) = 1
      simp
    rw [hy,mul_one]
  rw [hsplit,← upperUnipotentRoot_mem_level_iff v h t m]
  let J := (unipotentLevel (n := n) v m).toSubgroup
  change u₀*e ∈ J ↔ e∈J
  have hU' : u₀ ∈ J := hU
  constructor
  · intro hmem
    have hh := J.mul_mem (J.inv_mem hU') hmem
    simpa only [inv_mul_cancel_left] using hh
  · exact J.mul_mem hU'

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
