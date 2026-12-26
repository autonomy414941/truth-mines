module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.DenseSound
public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.Statement
import Mathlib.Tactic.Ring

/-! The first jet of a product of affine polynomials, including multiplicative
scaling of the roots. These facts require no factor to have nonzero value. -/

@[expose] public section

open Polynomial BigOperators

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

abbrev J := ℂ × ℂ

noncomputable def affine (x : J) : ℂ[X] := C x.1 + C x.2 * X

noncomputable def affineProd (l : List J) : ℂ[X] := (l.map affine).prod

lemma affine_coeff0 (v d : ℂ) : (affine (v,d)).coeff 0 = v := by simp [affine]
lemma affine_coeff1 (v d : ℂ) : (affine (v,d)).coeff 1 = d := by simp [affine]

lemma jet_affine (l : List J) :
    ((affineProd l).coeff 0, (affineProd l).coeff 1) = jet cOps l := by
  induction l with
  | nil => simp [affineProd,jet,cOps,Polynomial.coeff_one]
  | cons x l ih =>
    rcases x with ⟨v,d⟩
    change (((affine (v,d)) * affineProd l).coeff 0, ((affine (v,d)) * affineProd l).coeff 1) = _
    rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one,affine_coeff0,affine_coeff1]
    change (_,_) = (v*(jet cOps l).1,d*(jet cOps l).1+v*(jet cOps l).2)
    rw [← ih]
    exact Prod.ext rfl (add_comm _ _)

lemma first_jet₀ (l : List J) : (affineProd l).coeff 0 = (jet cOps l).1 :=
  congrArg Prod.fst (jet_affine l)
lemma first_jet₁ (l : List J) : (affineProd l).coeff 1 = (jet cOps l).2 :=
  congrArg Prod.snd (jet_affine l)

lemma jet_scale (r s : ℂ) (l : List J) :
    jet cOps (l.map fun v => (r*v.1,r*s*v.2)) =
      (r ^ l.length * (jet cOps l).1, r ^ l.length * s * (jet cOps l).2) := by
  induction l with
  | nil => simp [jet,cOps]
  | cons v l ih =>
    rcases v with ⟨v,d⟩
    simp only [List.map_cons, List.length_cons, jet, ih, pow_succ]
    apply Prod.ext <;> dsimp only [cOps] <;> ring

lemma jet_slopes (s : ℂ) (l : List J) :
    jet cOps (l.map fun v => (v.1,s*v.2)) =
      ((jet cOps l).1,s*(jet cOps l).2) := by simpa using jet_scale 1 s l

noncomputable def rootProd (v : List ℂ) : ℂ[X] := (v.map (fun y => X+C y)).prod

lemma affine_roots (l : List ℂ) :
    affineProd (l.map fun y => (y,1)) = rootProd l := by
  simp [affineProd,rootProd,List.map_map,Function.comp_def,affine,add_comm]

lemma scaled_roots (s : ℂ) (hs : s ≠ 0) (v : List ℂ) :
    (rootProd (v.map (s*·))).coeff 1 = s^v.length * s⁻¹ * (rootProd v).coeff 1 := by
  let l := v.map fun x => (x,(1 : ℂ))
  have hh := congrArg Prod.snd (jet_scale s s⁻¹ l)
  rw [← affine_roots (v.map (s*·)),List.map_map]
  simpa [l,List.map_map,Function.comp_def,mul_inv_cancel₀ hs,← first_jet₁,affine_roots]
    using hh

theorem nearLast_diag_scaled {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℂ) (hs : s ≠ 0) (z : ι → ℂ) :
    nearLast (Matrix.diagonal fun i => s*z i) =
      s ^ Fintype.card ι * s⁻¹ * nearLast (Matrix.diagonal z) := by
  classical
  let ix := (Finset.univ : Finset ι).toList
  have eq (f : ι → ℂ) : nearLast (Matrix.diagonal f) = (rootProd (ix.map f)).coeff 1 := by
    unfold nearLast
    rw [Matrix.diagonal_neg, Matrix.charpoly_diagonal]
    simp only [map_neg,sub_neg_eq_add,rootProd,List.map_map,Function.comp_def]
    congr 1
    simp [ix]
  rw [eq,eq]
  have hh := scaled_roots s hs (ix.map z)
  simpa [ix,List.map_map,Function.comp_def] using hh

lemma unit_power_coeff (v : ℂ) (n : ℕ) :
    ((1 + C v * X)^n).coeff 0 = 1 ∧ ((1 + C v * X)^n).coeff 1 = (n : ℂ)*v := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, Polynomial.mul_coeff_zero,Polynomial.mul_coeff_one]
    simp [ih.1,ih.2, Nat.cast_succ, add_mul,add_comm,Polynomial.coeff_one]

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders
