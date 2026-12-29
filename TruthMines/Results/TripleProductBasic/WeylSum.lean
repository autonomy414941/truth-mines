/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.CauchySchur
public import TruthMines.Results.TripleProductBasic.Tables
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Alternation and Weyl summation
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)

/-!
## Alternating the nine variables

A permutation acts on the exponents in each of the three blocks.
We use the product of the resulting determinants, including the
singular cases.
-/

section

open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open scoped Classical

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

end

/-!
## Complementation in a rectangle

Reversing the columns of both alternants leaves the same sign.
We cancel at distinct roots only, then use continuity on the torus.
-/

section

open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open Filter Topology

private lemma mirror {m l : B → ℕ} {t : ℕ} (h : ∀ j, m j.rev + l j = t)
    (z : B → ℂ) (hz : ∀ i, z i ≠ 0) :
    MvPolynomial.eval (fun i => (z i)⁻¹) (polynomialAlternant l) =
      (∏ i, (z i)⁻¹ ^ (t+2)) *
      ((((Equiv.Perm.sign (Fin.revPerm (n := 3))) : ℤˣ) : ℤ) *
        MvPolynomial.eval z (polynomialAlternant m)) := by
  rw [eval_polynomialAlternant_eq_det,eval_polynomialAlternant_eq_det,
    ← Matrix.det_permute',← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply,Matrix.submatrix_apply,id_eq,Fin.revPerm_apply]
  have hj : t + 2 = (l j + descentExponents j) + (m j.rev + descentExponents j.rev) := by
    have := h j
    simp only [descentExponents,Fin.val_rev]
    have hj : j.val < 3 := j.isLt
    omega
  rw [hj,pow_add _ (l j + _) (m j.rev + _),inv_pow (z i) (m j.rev + _),mul_assoc,inv_mul_cancel₀
    (pow_ne_zero _ (hz i)),mul_one]

private lemma complement_distinct (m l : SchurPartition 3) (t : ℕ)
    (h : ∀ j, m.val j.rev + l.val j = t)
    (z : B → ℂ) (hz : ∀ i, z i ≠ 0) (hi : Function.Injective z) :
    MvPolynomial.eval (fun i => (z i)⁻¹) (schurPolynomial l) =
      (∏ i, (z i)⁻¹ ^ t) * MvPolynomial.eval z (schurPolynomial m) := by
  have hn : MvPolynomial.eval (fun i => (z i)⁻¹) (polynomialAlternant 0) ≠ 0 := by
    rw [eval_polynomialAlternant_zero_eq_sign_vandermonde]
    exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign (Fin.revPerm (n := 3))).ne_zero)
      (Matrix.det_vandermonde_ne_zero_iff.mpr (inv_injective.comp hi))
  apply mul_left_cancel₀ hn
  rw [← map_mul,← schurPolynomial_bialternant,mirror h z hz,
    mirror (m := 0) (l := 0) (t := 0) (fun _ => rfl) z hz,
    schurPolynomial_bialternant,map_mul]
  simp only [pow_add,Finset.prod_mul_distrib,pow_zero,one_mul]
  ring

public lemma complement (m l : SchurPartition 3) (t : ℕ)
    (h : ∀ j, m.val j.rev + l.val j = t)
    (z : B → ℂ) (hz : ∀ i, z i ≠ 0) :
    MvPolynomial.eval (fun i => (z i)⁻¹) (schurPolynomial l) =
      (∏ i, (z i)⁻¹ ^ t) * MvPolynomial.eval z (schurPolynomial m) := by
  obtain ⟨d,hi,_,hd⟩ := exists_injective_approx z (norm_le_pi_norm z) (lt_add_one _)
  have hc := tendsto_pi_nhds.mp hd
  have he : ∀ᶠ n in atTop, ∀ i, d n i ≠ 0 :=
    eventually_all.mpr fun i => (hc i).eventually_ne (hz i)
  have hv : Tendsto (fun n i => (d n i)⁻¹) atTop (𝓝 fun i => (z i)⁻¹) :=
    tendsto_pi_nhds.mpr fun i => (hc i).inv₀ (hz i)
  have hp : Tendsto (fun n => ∏ i, (d n i)⁻¹ ^ t) atTop (𝓝 (∏ i, (z i)⁻¹ ^ t)) :=
    tendsto_finsetProd _ fun i _ => ((hc i).inv₀ (hz i)).pow t
  exact tendsto_nhds_unique_of_eventuallyEq
    (((MvPolynomial.continuous_eval _).tendsto _).comp hv)
    (hp.mul (((MvPolynomial.continuous_eval _).tendsto _).comp hd))
    (he.mono fun n hn => complement_distinct m l t h (d n) hn (hi n))

end

/-!
## The forty-five geometric progressions

Collect tensor exponents by one-dimensional margins and exterior
exponents by the omitted coordinate. Keep the argument part of the
monomial separate from the polynomial in Satake variables.
-/

section

open Finset
open scoped Classical

@[expose] public def rates {R : Type} (x : R) (y z : B → R) : Letter → R
  | .inl _ => x
  | .inr (.inl p) => y p.1
  | .inr (.inr p) => z p.1

@[expose] public def frequency {R : Type} [CommMonoid R]
    (x : R) (y z : B → R) (t : Table) : R :=
  x ^ t.n * ∏ i, (y i ^ t.k i * z i ^ t.l i)

public lemma prod_rates {R : Type} [CommMonoid R] (x : R) (y z : B → R) (t : Table) :
    ∏ a, rates x y z a ^ t a = frequency x y z t := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
  simp only [rates,frequency,Table.n,Table.k,Table.l,Table.tri,Table.single,Table.pair,
    prod_pow_eq_pow_sum,prod_mul_distrib]

namespace Parameters

variable (P : Parameters) (S : ℂ) (A : Weights)

@[expose] public def variablePart : Letter → ℂ
  | .inl c => ∏ i, P.D i (c i)
  | .inr (.inl p) => P.D p.1 p.2
  | .inr (.inr p) => P.exterior p.1 p.2

@[expose] public def arguments := rates P.X (P.Y * A.standard) (P.Z S * A.rankin)

@[expose] public def letter (a : Letter) := P.arguments S A a * P.variablePart a

@[expose] public def scalar (t : Table) :=
  frequency P.X (P.Y * A.standard) (P.Z S * A.rankin) t

public lemma prod_letter : (∏ a, (1 - P.letter S A a)⁻¹) = P.euler S A := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
  rw [euler,mul_assoc]
  rfl

private lemma triple_margin (t : Table) (i : B) :
    ∏ a, P.D i a ^ t.margin i a = ∏ c, P.D i (c i) ^ t.tri c := by
  simp only [Table.margin,← prod_pow_eq_pow_sum]
  rw [prod_comm]
  apply prod_congr rfl
  intro c _
  rw [← Fintype.prod_ite_eq (c i) (fun a => P.D i a ^ t.tri c)]
  apply prod_congr rfl
  intro a _
  split <;> simp_all

private lemma pair_wedge (t : Table) (i : B) :
    ∏ a, P.D i a ^ t.wedge i a = ∏ b, P.exterior i b ^ t.pair i b := by
  simp only [Table.wedge,← prod_pow_eq_pow_sum]
  rw [prod_comm]
  apply prod_congr rfl
  intro b _
  rw [exterior,← prod_pow,← filter_ne',prod_filter]
  apply prod_congr rfl
  intro a _
  by_cases h : b = a
  · subst b
    simp
  · simp [h,Ne.symm h]

public lemma prod_variables (t : Table) :
    ∏ a, P.variablePart a ^ t a = powers P.D t.count := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
  simp only [variablePart,← prod_pow,powers,Table.count,pow_add,prod_mul_distrib]
  simp_rw [triple_margin,pair_wedge]
  rw [prod_comm (f := fun c : Cell => fun i => P.D i (c i) ^ t (.inl c)),mul_assoc]
  rfl

public lemma table_term (t : Table) :
    ∏ a, P.letter S A a ^ t a = P.scalar S A t * powers P.D t.count := by
  simp only [letter,mul_pow,prod_mul_distrib,prod_variables,arguments,prod_rates,scalar]

end Parameters

end

/-!
## The strictly decreasing chamber

Average first over the simultaneous relabeling of signed tables. A
regular array of exponents has exactly one descending representative.
A singular array contributes zero to the alternant sum.
-/

section

open Raw
open scoped Classical

private lemma sorting (r : Raw) (h : ∀ i, Function.Injective (r.wt i)) :
    ∃! τ : Weyl, (permute τ r).ordered := by
  let σ : Weyl := fun i => Tuple.sort (fun a => OrderDual.toDual (r.wt i a))
  have hs (i : B) : Antitone (r.wt i ∘ σ i) :=
    Tuple.monotone_sort (fun a => OrderDual.toDual (r.wt i a))
  refine ⟨σ,?_,?_⟩
  · intro i
    rw [show (permute σ r).wt i = r.wt i ∘ σ i from funext (permute_wt σ r i)]
    exact (hs i).strictAnti_of_injective ((h i).comp (σ i).injective)
  · intro τ ht
    funext i
    apply Equiv.ext
    intro a
    have hτ := ht i
    rw [show (permute τ r).wt i = r.wt i ∘ τ i from funext (permute_wt τ r i)] at hτ
    exact h i (congrFun (Tuple.unique_antitone hτ.antitone (hs i)) a)

private lemma orbit (r : Raw) (D : Roots) (c : Raw → ℂ)
    (hc : ∀ τ r, c (permute τ r) = c r * parity τ) :
    (∑ τ : Weyl, if (permute τ r).ordered then
      c (permute τ r) * alt D (permute τ r).wt else 0) = c r * alt D r.wt := by
  have he (τ : Weyl) : c (permute τ r) * alt D (permute τ r).wt = c r * alt D r.wt := by
    rw [hc,show (permute τ r).wt = shuffle r.wt τ from
      funext fun i => funext (permute_wt τ r i),alt_shuffle,← mul_assoc,mul_assoc (c r),
      parity_sq,mul_one]
  simp_rw [he]
  by_cases h : ∀ i, Function.Injective (r.wt i)
  · obtain ⟨σ,hσ,hunique⟩ := sorting r h
    rw [Finset.sum_eq_single_of_mem σ (Finset.mem_univ _) (fun τ _ hn =>
      ite_eq_right (fun ht => hn (hunique τ ht))),ite_eq_left hσ]
  · simp [alt_tie D h]

public theorem chamber_sum (D : Roots) (c : Raw → ℂ)
    (hc : ∀ τ r, c (permute τ r) = c r * parity τ) {y : ℂ}
    (hs : HasSum (fun r => c r * powers D r.wt) y) :
    HasSum (fun r => if r.ordered then c r * alt D r.wt else 0) y := by
  let f := fun r : Raw => c r * powers D r.wt
  let g := fun r : Raw => if r.ordered then c r * alt D r.wt else 0
  have ha : HasSum (fun r => c r * alt D r.wt) ((Fintype.card Weyl : ℂ) * y) := by
    have he (r : Raw) : c r * alt D r.wt = ∑ τ, f (permute τ r) := by
      rw [alt_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      unfold f
      rw [hc,mul_assoc,show (permute τ r).wt = shuffle r.wt τ from
        funext fun i => funext (permute_wt τ r i)]
    simp_rw [he]
    simpa only [Function.comp_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      using hasSum_sum (s := Finset.univ) (f := fun τ => f ∘ permute τ)
        (a := fun _ => y) (fun τ _ => (permute τ).hasSum_iff.mpr hs)
  have hg : Summable g := ha.summable.indicator {r | r.ordered}
  have hh : HasSum (fun r => c r * alt D r.wt) ((Fintype.card Weyl : ℂ) * ∑' r, g r) := by
    rw [show (fun r => c r * alt D r.wt) = (fun r => ∑ τ, g (permute τ r))
      from funext fun r => (orbit r D c hc).symm]
    simpa only [Function.comp_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      using hasSum_sum (s := Finset.univ) (f := fun τ => g ∘ permute τ)
        (a := fun _ => ∑' r, g r) (fun τ _ => (permute τ).hasSum_iff.mpr hg.hasSum)
  have hcard : (Fintype.card Weyl : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_left_cancel₀ hcard (hh.unique ha)) ▸ hg.hasSum

end

end TruthMines.Results.TripleProductBasic
