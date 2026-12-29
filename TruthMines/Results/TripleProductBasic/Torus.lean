/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Orbital
import Mathlib.Tactic.FinCases

/-!
# Whittaker weights and radial bounds
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## The actual GL₃ modulus and the inverse central character

The radial factor uses the intrinsic Casselman–Shalika formula.
No division by the value at the identity is necessary.
-/

section

public lemma root_order_three (m : B → ℤ) : positiveRootOrderSum m = 2 * (m 2 - m 0) := by
  have hp : positiveRootPairs 3 = {(0,1),(0,2),(1,2)} := by decide
  rw [positiveRootOrderSum,hp]
  simp
  ring

public lemma torusHalf_three (m : B → ℤ) : torusHalf v m = q v ^ (m 2 - m 0) := by
  rw [torusHalf,borelHalfModulus_eq_zpow,borel_diag_orders,root_order_three,Units.val_zpow_eq_zpow_val,
    zpow_mul,zpow_ofNat,residueCardSqrt_sq]
  rfl

namespace Base

variable {x : Base} {p : ℤ}

private lemma descending (hi : x.integral) (hd : x.dominant p) (i : B) :
    Antitone (x.orders p i) := by
  have h₁ := hi i
  have h₂ := hd i
  intro j k hjk
  fin_cases j <;> fin_cases k <;> first
    | exact le_rfl
    | contradiction
    | (simp [orders]; omega)

private lemma dual (hi : x.integral) (hd : x.dominant p) (i : B)
    (l : SchurPartition 3) (hl : x.highest p i = l.val) (α : B → ℂˣ) :
    centralMonomial α (-(x.T i : ℤ)) *
      integralSchur α (x.orders p i) (descending hi hd i) =
      MvPolynomial.eval (fun j => (α j : ℂ)⁻¹) (schurPolynomial l) := by
  have h₁ := hi i
  have h₂ := hd i
  let m := x.orders p i
  let t := ((x.T i : ℤ) - centralShift m).toNat
  have hc : centralShift m = (x.b i : ℤ) - p - x.κ i := rfl
  have ht : (t : ℤ) = (x.T i : ℤ) - centralShift m := by
    dsimp only [t]
    omega
  have h : ∀ j : B, (shiftedPartition m (descending hi hd i)).val j.rev + l.val j = t := by
    intro j
    rw [← hl]
    change (m j.rev - centralShift m).toNat + _ = _
    fin_cases j
    · change (m 2 - centralShift m).toNat + ((x.T i : ℤ) + p + x.κ i - x.b i).toNat = _
      have : m 2 = centralShift m := rfl
      omega
    · change ((x.a i : ℤ) - centralShift m).toNat + (x.T i - x.a i) = _
      omega
    · change ((x.T i : ℤ) - x.a i - x.b i - centralShift m).toNat + (x.a i + x.b i) = _
      omega
  rw [complement _ l t h (fun j => (α j : ℂ)) (fun j => (α j).ne_zero),
    integralSchur,← mul_assoc]
  congr 1
  rw [centralMonomial,centralMonomial,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← zpow_add₀ (α j).ne_zero,inv_pow,← zpow_natCast,← zpow_neg,ht]
  congr 1
  change _ + centralShift m = _
  ring

end Base

public lemma radial_value {χ : Scale v} {α : Satake} {W : Functions v}
    (hw : unramified v χ α W) {x : Base} {p : ℤ} (hi : x.integral) (hd : x.dominant p)
    (i : B) (l : SchurPartition 3) (hl : x.highest p i = l.val) :
    radial v (α i) (W i) x p i =
      q v ^ (-(x.a i : ℤ) - 2 * x.b i) * W i 1 *
        MvPolynomial.eval (fun j => (α i j : ℂ)⁻¹) (schurPolynomial l) := by
  rw [radial,(hw i).1.casselmanShalika v
    (conductorScaledCharacter_isConductorZero v χ.val χ.property) _ (hw i).2,
    dite_eq_left (Base.descending hi hd i),torusHalf_three,← Base.dual hi hd i l hl]
  have he : -3 * ((x.a i : ℤ) + x.b i) + x.a i - x.b i + x.T i + p + x.κ i +
      (x.orders p i 2 - x.orders p i 0) = -(x.a i : ℤ) - 2 * x.b i := by
    simp [Base.orders]
    ring
  rw [← he,zpow_add₀ (q_ne_zero v) _ (x.orders p i 2 - x.orders p i 0)]
  ring

end

/-!
## One matching of all factors

For each contributing pair the additive volume, the three
parabolic quotient densities and the half moduli cancel
exactly. The auxiliary Euler factors are carried by the same table.
-/

section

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

end

/-!
## Control of the full Whittaker weight before any cancellations

A complex-polydisc bound handles arbitrary repeated roots. The
vanishing outside the dominant cone is intrinsic to the function.
-/

section

open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open Finset
open scoped Classical

variable {χ : Scale v} {P : Parameters} {α : Satake} {W : Functions v}

namespace Base

variable {x : Base} {p : ℤ}

@[expose] public def partition (hi : x.integral) (hd : x.dominant p) (i : B) :
    SchurPartition 3 := by
  refine ⟨x.highest p i,Fin.antitone_iff_succ_le.mpr ?_⟩
  intro a
  have := hi i
  have := hd i
  fin_cases a
  · change x.T i - x.a i ≤ ((x.T i : ℤ) + p + x.κ i - x.b i).toNat
    omega
  · change x.a i + x.b i ≤ x.T i - x.a i
    omega

public lemma degree (hi : x.integral) (hd : x.dominant p) (i : B) :
    ((∑ j, (partition hi hd i).val j : ℕ) : ℤ) = p + x.κ i + 2 * x.T i := by
  rw [Fin.sum_univ_three]
  change ((((x.T i : ℤ) + p + x.κ i - x.b i).toNat + (x.T i - x.a i) +
    (x.a i + x.b i) : ℕ) : ℤ) = _
  have := hi i
  have := hd i
  omega

@[expose] public def density (x : Base) : ℝ :=
  ∏ i, ‖q v ^ (-(x.a i : ℤ) - 2 * x.b i)‖

end Base

public lemma weight_support (P : Parameters) (hw : unramified v χ α W)
    {x : Base} {p : ℤ} (hn : weight v P α W x p ≠ 0) : x.dominant p := by
  intro i
  by_contra hi
  have ha : ¬Antitone (x.orders p i) := by
    intro h
    have hb := h (by decide : (1 : B) ≤ 2)
    change (x.b i : ℤ) - p - x.κ i ≤ x.a i at hb
    omega
  apply hn
  rw [weight,mul_eq_zero]
  right
  apply prod_eq_zero (mem_univ i)
  rw [radial,(hw i).1.casselmanShalika v
    (conductorScaledCharacter_isConductorZero v χ.val χ.property) _ (hw i).2,
    dite_eq_right ha,mul_zero,mul_zero]

public lemma radial_bound (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹)
    (hw : unramified v χ α W) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hr : ρ < R)
    (hb : ∀ i j, ‖P.D i j‖ ≤ ρ) :
    ∃ C ≥ 0, ∀ (x : Base) (p : ℤ), x.integral → x.dominant p →
      (∏ i, ‖radial v (α i) (W i) x p i‖) ≤
        C * x.density v * ∏ i, R ^ (p + x.κ i + 2 * x.T i : ℤ) := by
  obtain ⟨c,hc,hs⟩ := schur_uniform_bound (n := 3) hρ hr
  refine ⟨∏ i, ‖W i 1‖ * c,prod_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) hc),?_⟩
  intro x p hi hd
  rw [Base.density,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  have he : (fun j => (α i j : ℂ)⁻¹) = P.D i := funext fun j => (hD i j).symm
  rw [radial_value v hw hi hd i (Base.partition hi hd i) rfl,he,norm_mul,norm_mul,
    ← Base.degree hi hd,zpow_natCast]
  apply (mul_le_mul_of_nonneg_left (hs _ _ (hb i))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
  ring

end

end TruthMines.Results.TripleProductBasic
