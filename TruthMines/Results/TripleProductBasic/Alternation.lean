/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Relabel
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.CauchySchur

/-!
# Alternating the nine variables

A permutation acts on the exponents in each of the three blocks.
We use the product of the resulting determinants, including the
singular cases.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

@[expose] public def powers (D : Roots) (m : Rows) : ℂ :=
  ∏ i, ∏ a, D i a ^ m i a

@[expose] public def alt (D : Roots) (m : Rows) : ℂ :=
  ∏ i, (Matrix.of fun a b => D i a ^ m i b).det

@[expose] public def vand (D : Roots) := alt D fun _ => descentExponents

@[expose] public def shuffle (m : Rows) (τ : Weyl) : Rows := fun i a => m i (τ i a)

public lemma alt_sum (D : Roots) (m : Rows) :
    alt D m = ∑ τ : Weyl, parity τ * powers D (shuffle m τ) := by
  have ht (i : B) : (Matrix.of fun a b => D i a ^ m i b).det =
      ∑ σ : Equiv.Perm B, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ a, D i a ^ m i (σ a) := by
    rw [← Matrix.det_transpose,Matrix.det_apply']
    rfl
  simp only [alt,ht,Fintype.prod_sum,Finset.prod_mul_distrib,parity,powers,shuffle]

public lemma alt_shuffle (D : Roots) (m : Rows) (τ : Weyl) :
    alt D (shuffle m τ) = parity τ * alt D m := by
  rw [parity,alt,alt,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact Matrix.det_permute' (τ i) (Matrix.of fun a b => D i a ^ m i b)

public lemma alt_tie (D : Roots) {m : Rows} (h : ¬∀ i, Function.Injective (m i)) :
    alt D m = 0 := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨a,b,he,hne⟩ := hi
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact Matrix.det_zero_of_column_eq hne (fun k => by simp [he])

public lemma vand_eval (D : Roots) :
    vand D = ∏ i, MvPolynomial.eval (D i) (polynomialAlternant 0) := by
  unfold vand alt
  simp only [eval_polynomialAlternant_eq_det,Pi.zero_apply,zero_add]

public lemma vand_ne_zero {D : Roots} (h : ∀ i, Function.Injective (D i)) : vand D ≠ 0 := by
  rw [vand_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [eval_polynomialAlternant_zero_eq_sign_vandermonde]
  exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign (Fin.revPerm (n := 3))).ne_zero)
    (Matrix.det_vandermonde_ne_zero_iff.mpr (h i))

namespace Raw

@[expose] public def schurs (r : Raw) (D : Roots) (h : r.ordered) : ℂ :=
  ∏ i, MvPolynomial.eval (D i) (schurPolynomial (r.partition h i))

public lemma alt_schurs (D : Roots) {r : Raw} (h : r.ordered) :
    alt D r.wt = vand D * r.schurs D h := by
  rw [vand_eval,schurs,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← map_mul,← schurPolynomial_bialternant,eval_polynomialAlternant_eq_det]
  change _ = (Matrix.of fun a b => D i a ^ (r.shape i b + descentExponents b)).det
  simp only [r.shape_spec h]

end Raw

end TruthMines.Results.TripleProductBasic
