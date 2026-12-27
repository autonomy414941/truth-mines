/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SpectralRows
public import TruthMines.Results.TripleProductBasic.PeriodCharacter

/-!
# Separating the geometry and the four independent Mellin arguments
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

open Whittaker.Spherical

@[expose] public def monomial (P : Parameters) (s : Label) (n : ℤ) : ℂ :=
  P.X ^ n * ∏ i, P.Y i ^ s.k i

@[expose] public def schursAt (D : Roots) (m : Rows) : ℂ :=
  if h : ∀ i, Antitone (m i) then
    ∏ i, MvPolynomial.eval (D i) (schurPolynomial ⟨m i,h i⟩)
  else 0

@[expose] public def spectrum (P : Parameters) (W : Functions v) (s : Label) (n : ℤ) : ℂ :=
  monomial P s n * schursAt P.D (rows s n) * ∏ i, W i 1

variable (x : Base) (p : ℤ) {P : Parameters}

public lemma monomial_eq {S : ℂ} (hc : P.cone S) (hs : S ≠ 0) :
    monomial P (label x) (frequency x p) * S ^ (-(size x.T : ℤ)) =
    P.X ^ p * ∏ i, P.Y i ^ x.κ i * P.Z S i ^ x.T i := by
  apply mul_right_cancel₀ (zpow_ne_zero (p + (x.mass : ℤ)) hs)
  rw [mul_assoc,← zpow_add₀ hs,show -(size x.T : ℤ) + (p + x.mass) = Level.total x + p by
    simp only [Base.mass_eq,Nat.cast_add,Level.total,size,Nat.cast_sum]; abel]
  exact Level.joint_parameter x p hc hs

public lemma coefficient_eq :
    coefficient v x = (rootQ v : ℂ) ^ (-(size x.T : ℤ)) *
      ∏ i, q v ^ (-(x.a i : ℤ) - 2 * x.b i) := by
  have hs := Complex.ofReal_ne_zero.mpr (root_pos v).ne'
  have ht : index x = -(size x.T : ℤ) + 2 * (-(size x.a : ℤ) - size x.b) := by
    rw [index]
    ring
  rw [coefficient,factor,ht,zpow_add₀ hs,zpow_mul,zpow_ofNat,rootQ_sq,mul_left_comm,
    Fin.prod_univ_three,← zpow_add₀ (q_ne_zero v),← zpow_add₀ (q_ne_zero v),
    ← zpow_add₀ (q_ne_zero v)]
  congr 2
  simp only [size,Fin.sum_univ_three,Nat.cast_add]
  ring

variable {v} {χ : Scale v} {α : Satake} {W : Functions v}

public lemma weight_formula (hc : P.cone (rootQ v))
    (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v χ α W)
    (hi : x.integral) (hd : x.dominant p) :
    weight v P α W x p = spectrum v P W (label x) (frequency x p) * coefficient v x := by
  have hD' (i : B) : (fun j => (α i j : ℂ)⁻¹) = P.D i := funext fun j => (hD i j).symm
  have he : schursAt P.D (rows (label x) (frequency x p)) =
      ∏ i, MvPolynomial.eval (P.D i) (schurPolynomial (Base.partition hi hd i)) := by
    rw [schursAt,dite_eq_left (rows_sorted hi hd)]
    congr 1
    funext i
    have ht : (⟨rows (label x) (frequency x p) i,rows_sorted hi hd i⟩ : SchurPartition 3) =
        Base.partition hi hd i := Subtype.ext (congrFun (rows_highest hi p) i)
    rw [ht]
  rw [weight,spectrum,he,coefficient_eq]
  simp_rw [fun i => radial_value v hw hi hd i (Base.partition hi hd i) rfl,hD']
  rw [prod_mul_distrib,prod_mul_distrib (f := fun i =>
      q v ^ (-(x.a i : ℤ) - 2 * x.b i) * W i 1),prod_mul_distrib (f := fun i =>
      q v ^ (-(x.a i : ℤ) - 2 * x.b i)),← mul_assoc,← monomial_eq x p hc
      (Complex.ofReal_ne_zero.mpr (root_pos v).ne')]
  ring

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
