module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RootExpansion
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Standard
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels

/-!
# A simple-root shift of the actual longest Bruhat cell
-/

@[expose] public section

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Genericity

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

section Algebra

variable {F : Type*} [Field F] {n : ℕ}

private theorem perm_conj_transvection (w : Equiv.Perm (Fin n))
    {i j : Fin n} (h : i ≠ j) (x : F) :
    Gn.perm F w * GeneralLinearGroup.transvection i j h x * (Gn.perm F w)⁻¹ =
      GeneralLinearGroup.transvection (w i) (w j) (fun he => h (w.injective he)) x := by
  apply Units.ext
  ext a b
  rw [Gn.perm_mul_mul_inv]
  change Matrix.transvection i j x (w.symm a) (w.symm b) = Matrix.transvection (w i) (w j) x a b
  have h0 : w.symm a = w.symm b ↔ a = b := w.symm.injective.eq_iff
  have h1 : i = w.symm a ↔ w i = a := by
    rw [← w.injective.eq_iff, w.apply_symm_apply]
  have h2 : j = w.symm b ↔ w j = b := by
    rw [← w.injective.eq_iff, w.apply_symm_apply]
  simp only [Matrix.transvection,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,h0,h1,h2]

theorem rev_simple_root {i j : Fin n} (h : IsSimpleRoot i j) :
    IsSimpleRoot (Fin.rev j) (Fin.rev i) := by
  change i.val+1=j.val at h
  change (Fin.rev j).val+1=(Fin.rev i).val
  simp only [Fin.val_rev]
  omega

private theorem lower_mul_longest {i j : Fin n} (h : IsSimpleRoot i j) (x : F) :
    GeneralLinearGroup.transvection j i h.lt.ne' x * Gn.perm F Fin.revPerm =
      Gn.perm F Fin.revPerm * (upperUnipotentRoot (rev_simple_root h).lt x).val := by
  let w := (Fin.revPerm (n := n))
  let P := Gn.perm F w
  have hc : P * (upperUnipotentRoot (rev_simple_root h).lt x).val * P⁻¹ =
      GeneralLinearGroup.transvection j i h.lt.ne' x := by
    change P * GeneralLinearGroup.transvection (Fin.rev j) (Fin.rev i)
      (rev_simple_root h).lt.ne x * P⁻¹ = _
    exact (perm_conj_transvection w (rev_simple_root h).lt.ne x).trans (by
      congr 1 <;> simp [w])
  calc
    _ = (P * (upperUnipotentRoot (rev_simple_root h).lt x).val * P⁻¹) * P :=
      congrArg (fun g => g*P) hc.symm
    _ = _ := by dsimp [P,w]; group

private theorem upperUnipotentRoot_val_mul {i j : Fin n} (h : i < j) (x y : F) :
    (upperUnipotentRoot h x).val * (upperUnipotentRoot h y).val =
      (upperUnipotentRoot h (x+y)).val := by
  apply Units.ext
  change Matrix.transvection i j x * Matrix.transvection i j y = Matrix.transvection i j (x+y)
  exact Matrix.transvection_mul_transvection_same i j h.ne x y

end Algebra

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "w₀" => Gn.perm Fv (Fin.revPerm (n := n))

/-- The root shift on the genuine longest-cell chart, with the complementary
simple root obtained by reversing the indices. Uses the native rank-one factor. -/
theorem fullSimpleKernel_longest_chart {i j : Fin n} (h : IsSimpleRoot i j)
    (f : Vπ) (z : Gv) (t : Fv) (x : Fvˣ) :
    fullSimpleKernel v α h f (w₀*(upperUnipotentRoot (rev_simple_root h).lt t).val*z) x =
     ((v.asIdeal.absNorm : ℂ)^v.ord x * ((α i : ℂ)/α j)^(-v.ord x)) *
       f.val.val (w₀*(upperUnipotentRoot (rev_simple_root h).lt (x.val⁻¹+t)).val*z) := by
  unfold fullSimpleKernel
  rw [fullSimpleKernel_nonintegral_factor v α h f]
  congr 2
  apply congrArg f.val.val
  let N := fun t : Fv => (upperUnipotentRoot (rev_simple_root h).lt t).val
  let T := GeneralLinearGroup.transvection j i h.lt.ne' x.val⁻¹
  have hT : T*w₀ = w₀*N x.val⁻¹ := lower_mul_longest h x.val⁻¹
  change T * (w₀*N t*z) = w₀*N (x.val⁻¹+t)*z
  calc
    _ = (T*w₀)*N t*z := by group
    _ = w₀*(N x.val⁻¹*N t)*z := by rw [hT,mul_assoc w₀]
    _ = _ := by rw [upperUnipotentRoot_val_mul]

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
