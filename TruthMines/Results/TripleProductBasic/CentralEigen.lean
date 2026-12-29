/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Original
public import TruthMines.Results.TripleProductBasic.WhittakerMatrix
public import TruthMines.Results.TripleProductBasic.Torus

/-!
# Cancellation with the auxiliary inverse central characters

Derive the central character on arbitrary long matrices from the
unramified eigenvalues, without an extra hypothesis on the inputs.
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

namespace Central

open Whittaker.Spherical

variable {v} (a : (LocalField v)ˣ)

private lemma commute (u : FinitePlaceGL 3 v) :
    Gn.diag (fun _ => a) * u = u * Gn.diag (fun _ => a) := by
  apply Units.ext
  ext i j
  rw [Units.val_mul,Units.val_mul,Gn.val_diag,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]

private lemma scalar_diagonal (m : B → ℤ) :
    ∃ k : ↥(finitePlaceIntegralSubgroup 3 v),
      Gn.diag (fun _ => a) * iwasawaDiagonal v m =
        iwasawaDiagonal v (m + fun _ => v.ord a) * k.val := by
  let t : B → (LocalField v)ˣ := fun _ => a / v.uniformizer ^ v.ord a
  have hh (i : B) : ‖(t i).val‖ = 1 := by
    apply (v.ord_eq_zero_iff _).mp
    rw [show t i = a / v.uniformizer ^ v.ord a from rfl,v.ord_div,v.ord_zpow,
      v.ord_uniformizer,mul_one,sub_self]
  refine ⟨⟨_,compact_diagonal t hh⟩,?_⟩
  change Gn.diag _ * Gn.diag _ = Gn.diag _ * Gn.diag t
  rw [← map_mul,← map_mul]
  congr 1
  funext i
  change a * v.uniformizer ^ m i =
    v.uniformizer ^ (m i + v.ord a) * (a / v.uniformizer ^ v.ord a)
  rw [zpow_add,mul_assoc,mul_div_cancel,mul_comm]

private lemma central_pair (α : B → ℂˣ) (m : ℤ) :
    centralMonomial α m * centralMonomial α (-m) = 1 := by
  rw [centralMonomial,centralMonomial,← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rw [← zpow_add₀ (α i).ne_zero,add_neg_cancel,zpow_zero]

variable {χ : Scale v} {α : Satake} {W : Functions v}

public lemma auxiliary (hw : unramified v χ α W) (i : B) (g : FinitePlaceGL 3 v) :
    W i (Gn.diag (fun _ => a) * g) * centralMonomial (α i) (-v.ord a) = W i g := by
  obtain ⟨u,m,k,rfl⟩ := exists_unipotent_diagonal_hyperspecial v g
  obtain ⟨k',hk⟩ := scalar_diagonal a m
  have hh : torusHalf v (m + fun _ => v.ord a) = torusHalf v m := by
    rw [torusHalf_three,torusHalf_three,Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub]
  have ht := (hw i).1
  rw [← mul_assoc,ht.right,← mul_assoc,commute a u.val,mul_assoc,hk,two_roots ht,ht.right,
    eigenTorus_value_eq v (W i),ht.uniform_shift v (α i) (hw i).2,hh,ht.right,
    two_roots ht,eigenTorus_value_eq v (W i)]
  linear_combination
    phase v χ (u.val.val 0 1 + u.val.val 1 2) * torusHalf v m *
      normalizedEigenTorusValue v (W i) m * central_pair (α i) (v.ord a)

end Central

end Fourier

end TruthMines.Results.TripleProductBasic
