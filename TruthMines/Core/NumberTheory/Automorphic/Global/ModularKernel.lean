/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Positive real characters on rational linear groups

A positive character trivial on the center is trivial: elementary
transvections are conjugate to their inverses, and permutation conjugacy
and the scalar product kill each diagonal coordinate. The logarithmic
target is used to expose its absence of torsion.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {F : Type*} [Field F] {n : ℕ}
private theorem conjCharacter {G : Type*} [Group G] (φ : G →* Multiplicative ℝ)
    (g x : G) : φ (g * x * g⁻¹) = φ x := by simp

private theorem diagCharacter (φ : Gn n F →* Multiplicative ℝ)
    (hs : ∀ u, φ (GeneralLinearGroup.scalar (Fin n) u) = 1)
    (D : Fin n → Fˣ) : φ (Gn.diag D) = 1 := by
  classical
  let ψ := φ.comp Gn.diag
  have coord (i j : Fin n) (a : Fˣ) : ψ (Pi.mulSingle i a) = ψ (Pi.mulSingle j a) := by
    let p := Equiv.swap i j
    have heq : (Pi.mulSingle i a) ∘ p.symm = Pi.mulSingle j a := by
      ext k
      by_cases h : k = j
      · subst k
        simp [p]
      · have hk : p.symm k ≠ i := by
          intro he
          apply h
          calc k = p i := p.symm_apply_eq.mp he
               _ = j := Equiv.swap_apply_left i j
        simp [h, hk]
    have e := conjCharacter φ (Gn.perm F p) (Gn.diag (Pi.mulSingle i a))
    rw [Gn.perm_mul_diag_mul_perm_inv, heq] at e
    exact e.symm
  have single (i : Fin n) (a : Fˣ) : ψ (Pi.mulSingle i a) = 1 := by
    have prod : (∏ j : Fin n, Pi.mulSingle j a) = (fun _ : Fin n => a) := by
      funext k
      simp [Finset.prod_apply, Pi.mulSingle_apply]
    have sc : Gn.diag (fun _ : Fin n => a) = GeneralLinearGroup.scalar (Fin n) a := by
      apply Units.ext
      rfl
    have e := congrArg ψ prod
    rw [map_prod] at e
    simp_rw [← coord i _ a] at e
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
    change _ = φ (Gn.diag _) at e
    rw [sc, hs] at e
    have h := congrArg Multiplicative.toAdd e
    change (n • (ψ (Pi.mulSingle i a)).toAdd : ℝ) = 0 at h
    change (ψ (Pi.mulSingle i a)).toAdd = 0
    rw [nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (Nat.ne_of_gt ((Nat.zero_le i.val).trans_lt i.isLt)))
  have prodD : (∏ i : Fin n, Pi.mulSingle i (D i)) = D := by
    funext j
    simp [Finset.prod_apply, Pi.mulSingle_apply]
  change ψ D = 1
  rw [← prodD, map_prod]
  exact Finset.prod_eq_one fun j _ => single j (D j)

private theorem transvectionCharacter (φ : Gn n F →* Multiplicative ℝ)
    {i j : Fin n} (hij : i ≠ j) (c : F) :
    φ (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c)) = 1 := by
  classical
  let d : Fin n → Fˣ := fun k => if i = k then -1 else 1
  let T (x : F) : Gn n F := SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij x)
  have e : Gn.diag d * T c * (Gn.diag d)⁻¹ = T (-c) := by
    apply Units.ext
    ext k l
    rw [Gn.diag_conj]
    change ((d k / d l : Fˣ) : F) * ((1 : Matrix (Fin n) (Fin n) F) + Matrix.single i j c) k l =
      ((1 : Matrix (Fin n) (Fin n) F) + Matrix.single i j (-c)) k l
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, d]
    split_ifs <;> simp_all
    grind
  have ei : T (-c) = (T c)⁻¹ := by simp [T, ← SpecialLinearGroup.transvection_inv]
  have he := conjCharacter φ (Gn.diag d) (T c)
  rw [e, ei, map_inv] at he
  change (φ (T c)).toAdd = 0
  have h := congrArg Multiplicative.toAdd he
  change -(φ (T c)).toAdd = (φ (T c)).toAdd at h
  linarith

/-- A real logarithmic character of any general linear group over a field
which vanishes on scalar matrices vanishes on the whole group. -/
theorem character_trivial_of_scalar (φ : Gn n F →* Multiplicative ℝ)
    (hs : ∀ u, φ (GeneralLinearGroup.scalar (Fin n) u) = 1) (g : Gn n F) : φ g = 1 := by
  classical
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun A => ∀ x : Gn n F, x.val = A → φ x = 1) g.val g.det_ne_zero ?_ ?_ ?_ g rfl
  · intro D hd x hx
    have hD : ∀ i, D i ≠ 0 := by
      intro i hi
      apply hd
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    let U (i) := Units.mk0 (D i) (hD i)
    have e : x = Gn.diag U := Units.ext hx
    rw [e, diagCharacter φ hs]
  · intro t x hx
    have e : x = SpecialLinearGroup.toGL (SpecialLinearGroup.transvection t.hij t.c) :=
      Units.ext hx
    rw [e, transvectionCharacter]
  · intro A B hA hB h1 h2 x hx
    let a := GeneralLinearGroup.mkOfDetNeZero A hA
    let b := GeneralLinearGroup.mkOfDetNeZero B hB
    have e : x = a*b := Units.ext hx
    rw [e, map_mul, h1 a rfl, h2 b rfl, one_mul]

end TruthMines.Core.NumberTheory.Automorphic.Global
