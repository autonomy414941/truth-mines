/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Original
public import TruthMines.Results.TripleProductBasic.Torus
public import TruthMines.Results.TripleProductBasic.WhittakerMatrix

/-!
# Central scalars and inverse coordinates in the original period
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open Geometry

/-!
## The invariant quasi-character of the simultaneous central quotient
-/

section

open MeasureTheory Finset
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Central

variable {v} (a : Scalars v) (ε : Angular v) (x : Gamma v)

public lemma short_order (i : B) :
    v.ord (Gn.det ((representative a ε x).h i)) =
      2 * v.ord (a i) + v.ord (Gn.det (x.2.1 i)) := by
  simp only [representative,map_mul,Gn.det_diag,Fin.prod_univ_two,FinPlace.ord_mul,two_mul]

public lemma sum_order :
    (representative a ε x).total = 2 * (∑ i, v.ord (a i)) + order v x := by
  simp only [Arguments.total,short_order,sum_add_distrib,← mul_sum,order]

public lemma scalar_order :
    v.ord (representative a ε x).τ = (∑ i, v.ord (a i)) + x.2.2.toAdd := by
  have hu : v.ord ε.val = 0 :=
    (v.ord_eq_zero_iff _).mpr ((Place.mem_subgroup_fin v _).mp ε.property)
  simp only [representative,Fin.prod_univ_three,Fin.sum_univ_three,FinPlace.ord_mul,
    FinPlace.ord_zpow,FinPlace.ord_uniformizer,hu,mul_one,add_zero]

public lemma invariant (P : Parameters) :
    (representative a ε x).character P = eta v P x := by
  unfold Arguments.character
  dsimp only
  have he : (representative a ε x).aux = ∑ i, v.ord (a i) := rfl
  rw [scalar_order,sum_order,he,eta,grade]
  simp_rw [short_order]
  congr 2
  · congr 1
    ring
  · apply prod_congr rfl
    intro i _
    rw [show (representative a ε x).a i = a i from rfl]
    congr 1
    ring
  · ring

public lemma multiplier :
    v.ord (representative a ε x).τ + (representative a ε x).total -
      3 * (representative a ε x).aux = x.2.2.toAdd + order v x := by
  rw [scalar_order,sum_order]
  change _ + _ - 3 * (∑ i, v.ord (a i)) = _
  ring

end Central

end Fourier

end

/-!
## The original variables and their unique decomposition

Remove simultaneous central scalars first. The remaining scalar has
a unique order and angular part. No roots need to be extracted in
the local field.
-/

section

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}

namespace Fourier

namespace Central

private def residual (r : Arguments v) : Angular v :=
  let t := r.τ / ∏ i, r.a i
  ⟨t / v.uniformizer ^ v.ord t, by
    apply (Place.mem_subgroup_fin v _).mpr
    apply (v.ord_eq_zero_iff _).mp
    rw [v.ord_div,v.ord_zpow,v.ord_uniformizer,mul_one,sub_self]⟩

private def unpack (r : Arguments v) : LiftData v :=
  (r.effective,r.a,residual r)

private lemma order_residual (x : Gamma v) (a : Scalars v) (ε : Angular v) :
    v.ord ((representative a ε x).τ / ∏ i, a i) = x.2.2.toAdd := by
  rw [v.ord_div,scalar_order,Fin.prod_univ_three,Fin.sum_univ_three,
    v.ord_mul,v.ord_mul]
  abel

public lemma effective (x : Gamma v) (a : Scalars v) (ε : Angular v) :
    (representative a ε x).effective = x := by
  refine Prod.ext (funext fun i => inv_mul_cancel_left _ _)
    (Prod.ext (funext fun i => inv_mul_cancel_left _ _) ?_)
  exact congrArg Multiplicative.ofAdd (order_residual x a ε)

private lemma unpack_raw : Function.LeftInverse (unpack (v := v)) raw := by
  rintro ⟨x,a,ε⟩
  refine Prod.ext (effective x a ε) (Prod.ext rfl (Subtype.ext ?_))
  change ((representative a ε x).τ / ∏ i, a i) /
    v.uniformizer ^ v.ord ((representative a ε x).τ / ∏ i, a i) = ε.val
  rw [order_residual]
  unfold representative
  dsimp only
  rw [mul_assoc,mul_div_cancel_left,mul_div_cancel_left]

private lemma raw_unpack : Function.RightInverse (unpack (v := v)) raw := by
  intro r
  let c := ∏ i, r.a i
  have hτ : c * v.uniformizer ^ v.ord (r.τ / c) *
      ((r.τ / c) / v.uniformizer ^ v.ord (r.τ / c)) = r.τ := by
    rw [mul_assoc,mul_div_cancel,mul_div_cancel]
  have hg : (raw (unpack r)).g = r.g := funext fun i => mul_inv_cancel_left _ _
  have hh : (raw (unpack r)).h = r.h := funext fun i => mul_inv_cancel_left _ _
  have ht : (raw (unpack r)).τ = r.τ := hτ
  have ha : (raw (unpack r)).a = r.a := rfl
  change Arguments.mk (raw (unpack r)).g (raw (unpack r)).h (raw (unpack r)).a
    (raw (unpack r)).τ = r
  rw [hg,hh,ha,ht]

public lemma raw_bijective : Function.Bijective (raw (v := v)) :=
  ⟨unpack_raw.injective,raw_unpack.surjective⟩

end Central

end Fourier

end

/-!
## Cancellation with the auxiliary inverse central characters

Derive the central character on arbitrary long matrices from the
unramified eigenvalues, without an extra hypothesis on the inputs.
-/

section

open MeasureTheory Finset
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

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

end

end TruthMines.Results.TripleProductBasic
