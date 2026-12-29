/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Mellin
public import TruthMines.Results.TripleProductBasic.Torus
public import TruthMines.Results.TripleProductBasic.Orbital

/-!
# One matching of all factors

For each contributing pair the additive volume, the three
parabolic quotient densities and the half moduli cancel
exactly. The auxiliary Euler factors are carried by the same table.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open Finset
open scoped Classical

variable {χ : Scale v} {P : Parameters} {α : Satake} {W : Functions v}
  (A : Weights)

public lemma volume_cancel (r : Raw) :
    (∏ i, q v ^ (-(r.point.a i : ℤ) - 2 * r.point.b i)) *
    (∏ i, q v ^ ((r.point.a i : ℤ) + 2 * r.point.b i - r.J i)) *
    (∏ i, q v ^ r.J i) = 1 := by
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rw [← zpow_add₀ (q_ne_zero v),← zpow_natCast,← zpow_add₀ (q_ne_zero v)]
  convert zpow_zero (q v) using 2
  omega

public lemma match_value (hc : P.cone (rootQ v))
    (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v χ α W)
    {r s : Raw} {p : ℤ} (hr : r.anchor) (hp : r.emits p) (hm : r.Match p s) :
    weight v P α W r.point p * r.outputValue v A p =
      P.summand (rootQ v) A s * ∏ i, W i 1 := by
  have hi := r.integral hr.1
  have hd := Raw.emits_dominant hr hp
  have ho := (hm.dominance hr.1).mp hd
  have hl (i : B) : r.point.highest p i = (s.partition ho i).val := hm.highest hr.1 i
  have hD' (i : B) : (fun j => (α i j : ℂ)⁻¹) = P.D i := funext fun j => (hD i j).symm
  have hs : (rootQ v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne'
  rw [weight,Raw.outputValue,ite_eq_left hp,Raw.amplitude,
    Parameters.summand,dite_eq_left ho,← Raw.argument hc hs hr.1 hm A,Raw.schurs]
  simp_rw [fun i => radial_value v hw hi hd i _ (hl i),hD']
  rw [prod_mul_distrib,prod_mul_distrib (f := fun i =>
      q v ^ (-(r.point.a i : ℤ) - 2 * r.point.b i) * W i 1),
    prod_mul_distrib (f := fun i => q v ^ (-(r.point.a i : ℤ) - 2 * r.point.b i))]
  conv_rhs => rw [← mul_one (_ * ∏ i, W i 1),← volume_cancel v r]
  ring

public theorem zeta_sum (hc : P.cone (rootQ v))
    (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v χ α W) :
    HasSum (zeta v χ (basic v A) P α W) (P.euler (rootQ v) A * ∏ i, W i 1) := by
  let f : (Base × ℤ) × Atom → ℂ := fun t =>
    if t.2 ∈ pool t.1.1 then weight v P α W t.1.1 t.1.2 * t.2.val.outputValue v A t.1.2
    else 0
  have hs (x : Base) (p : ℤ) (a : Atom) (hn : f ((x,p),a) ≠ 0) :
      x = a.val.point ∧ a.val.emits p := by
    simp only [f,mem_pool,Raw.outputValue] at hn
    by_cases hm : a.val.point = x
    · refine ⟨hm.symm,?_⟩
      by_contra hp
      exact hn (by rw [ite_eq_left hm,ite_eq_right hp,mul_zero])
    · exact (hn (ite_eq_right hm)).elim

  have hv (s : Good) : f s.data = P.summand (rootQ v) A s.val * ∏ i, W i 1 := by
    simp only [f,Good.data,mem_pool,ite_true]
    exact match_value v A hc hD hw (s.val.root_anchor s.property.1 s.property.2)
      (s.val.root_emits s.property.1 s.property.2) s.val.root_match
  apply (reassemble A hc _ f hs hv).prod_fiberwise
  rintro ⟨x,p⟩
  change HasSum _ (weight v P α W x p * orbital v χ (basic v A) x p)
  rw [orbital_basic,mul_sum]
  have he : (∑ a ∈ pool x, weight v P α W x p * a.val.outputValue v A p) =
      ∑ a ∈ pool x, f ((x,p),a) := by
    apply sum_congr rfl
    intro a ha
    simp only [f,ite_eq_left ha]
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro a ha
  simp only [f,ite_eq_right ha]

end TruthMines.Results.TripleProductBasic
