/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Slice

/-!
# Counting shifts and proving absolute convergence
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open Finset
open scoped Classical

/-!
## The cone before oscillation

Dominance gives 6p + 2|κ| + |T| ≥ 0, including negative p.
The slack controls all the letters of an anchor, not only the
visible nonnegative scalar orders.
-/

section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

variable {χ : Scale v} {P : Parameters} {α : Satake} {W : Functions v}

namespace Base

variable {x : Base} {p : ℤ}

public lemma mass_eq (x : Base) : x.mass = size x.κ + size x.T :=
  sum_add_distrib

private lemma compensation (hi : x.integral) (hd : x.dominant p) :
    6 * (p.toNat : ℤ) ≤ 6 * p + 2 * size x.κ + size x.T := by
  have hc (i : B) : 2 * (p.toNat : ℤ) ≤ 2 * p + 2 * x.κ i + x.T i := by
    have := hi i
    have := hd i
    omega
  have h := sum_le_sum (s := univ) fun i _ => hc i
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,← mul_sum,card_univ,
    nsmul_eq_mul,nsmul_eq_mul,show Fintype.card B = 3 from rfl] at h
  push_cast at h
  unfold size
  push_cast
  omega

private lemma paid_power {u θ : ℝ} (hu : 0 < u) (hθ : θ < 1) (hs : u ^ 6 ≤ θ)
    (hi : x.integral) (hd : x.dominant p) :
    (u ^ 6) ^ p * u ^ (2 * size x.κ) * u ^ size x.T ≤ θ ^ p.toNat := by
  have h₁ : u < 1 := lt_of_pow_lt_pow_left₀ 6 zero_le_one
    (by simpa only [one_pow] using hs.trans_lt hθ)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hs p.toNat)
  have he := compensation hi hd
  let n := 6 * p + 2 * (size x.κ : ℤ) + size x.T
  have hn : 0 ≤ n := le_trans (by positivity) he
  have hnat : 6 * p.toNat ≤ n.toNat := by omega
  rw [← zpow_ofNat u 6,← zpow_mul,← zpow_natCast u (2 * size x.κ),
    ← zpow_natCast u (size x.T),← zpow_add₀ hu.ne',← zpow_add₀ hu.ne']
  push_cast
  rw [zpow_ofNat u 6,← pow_mul]
  have hcast : u ^ n = u ^ n.toNat := by rw [← zpow_natCast,Int.toNat_of_nonneg hn]
  rw [hcast]
  exact pow_le_pow_of_le_one hu.le h₁.le hnat

end Base

@[expose] public def Table.length (t : Table) := t.n + size t.k + size t.l

private lemma scale_bound {u θ : ℝ} (hu : 0 < u) (ht : 0 < θ) (hθ : θ < 1)
    (hs : u ^ 6 ≤ θ) {r : Raw} {p : ℤ} (ha : r.anchor) (hd : r.point.dominant p) :
    (u ^ 6) ^ p * (∏ i, (θ ^ 3 * u ^ 2) ^ r.point.κ i * (θ ^ 3 * u) ^ r.point.T i) ≤
      θ ^ r.1.length * θ ^ p.natAbs := by
  have he : (∏ i, (θ ^ 3 * u ^ 2) ^ r.point.κ i * (θ ^ 3 * u) ^ r.point.T i) =
      θ ^ (3 * r.point.mass) * u ^ (2 * size r.point.κ) * u ^ size r.point.T := by
    simp only [Base.mass_eq,size,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,pow_mul,pow_add]
    ring
  rw [he]
  have hh := Base.paid_power hu hθ hs (r.integral ha.1) hd
  have hl : r.1.length + p.natAbs ≤ 3 * r.point.mass + p.toNat := by
    have hb := r.anchor_bound ha
    have hm := r.mass ha.1
    have hc := Base.compensation (r.integral ha.1) hd
    have ht' := r.point.mass_eq
    unfold Table.length
    omega
  rw [← pow_add]
  apply le_trans _ (pow_le_pow_of_le_one ht.le hθ.le hl)
  rw [pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (pow_nonneg ht.le _))
  exact le_of_eq (by ring)

public lemma budget_bound {R u θ : ℝ} (hR : 0 < R) (hu : 0 < u)
    (ht : 0 < θ) (hθ : θ < 1) (hs : u ^ 6 ≤ θ)
    (hx : ‖P.X‖ * R ^ 3 = u ^ 6)
    (hy : ∀ i, ‖P.Y i‖ * R ≤ θ ^ 3 * u ^ 2)
    (hz : ∀ i, ‖P.Z (rootQ v) i‖ * rootQ v * R ^ 2 ≤ θ ^ 3 * u)
    {r : Raw} {p : ℤ} (ha : r.anchor) (hd : r.point.dominant p) :
    P.budget v R r.point p ≤ θ ^ r.1.length * θ ^ p.natAbs := by
  rw [Parameters.budget,hx]
  apply le_trans _ (scale_bound hu ht hθ hs ha hd)
  apply mul_le_mul_of_nonneg_left _ (zpow_pos (pow_pos hu _) _).le
  have hq := root_positive v
  apply prod_le_prod₀ (by intros; positivity)
  intro i _
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hy i) _)
    (pow_le_pow_left₀ (by positivity) (hz i) _) (by positivity) (by positivity)

end

/-!
## Geometric summation over all orders

Push forward the product of an absolutely summable table family
and a two-sided geometric progression into the shell decomposition.
-/

section

variable {θ : ℝ}

private lemma length_series (ht : 0 < θ) (hθ : θ < 1) :
    Summable (fun a : Atom => θ ^ a.val.1.length) := by
  have hh (a : Letter) : ‖rates θ (fun _ => θ) (fun _ => θ) a‖ < 1 := by
    rcases a with a | (a|a) <;> simpa [rates,Real.norm_of_nonneg ht.le] using hθ
  have hs : Summable (fun t : Table => θ ^ t.length) := by
    apply (table_sum _ hh).summable.congr
    intro t
    rw [prod_rates,frequency,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,
      Table.length,size,size,pow_add,pow_add,mul_assoc]
  have hw : Summable (fun _ : Weyl => (1 : ℝ)) := (hasSum_fintype _).summable
  have ha : Summable (fun r : Raw => θ ^ r.1.length) := by
    simpa using hs.mul_of_nonneg hw (fun _ => (pow_pos ht _).le) (fun _ => zero_le_one)
  exact ha.comp_injective (Subtype.val_injective (p := Raw.anchor))

public lemma pooled_series (ht : 0 < θ) (hθ : θ < 1) :
    Summable (fun t : Base × ℤ =>
      ∑ a ∈ pool t.1, θ ^ a.val.1.length * θ ^ t.2.natAbs) := by
  have hp : Summable (fun p : ℤ => θ ^ p.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simp only [Int.natAbs_natCast,Int.natAbs_neg,and_self]
    exact summable_geometric_of_lt_one ht.le hθ
  let f : (Base × ℤ) × Atom → ℝ := fun d =>
    if d.2 ∈ pool d.1.1 then θ ^ d.2.val.1.length * θ ^ d.1.2.natAbs else 0
  let g : Atom × ℤ → (Base × ℤ) × Atom := fun d => ((d.1.val.point,d.2),d.1)
  have hg : Function.Injective g := by
    intro a b he
    exact Prod.ext (congrArg (fun t => t.2) he) (congrArg (fun t => t.1.2) he)
  have hf : Summable f := by
    apply (hg.summable_iff _).mp
    · apply ((length_series ht hθ).mul_of_nonneg hp (fun _ => (pow_pos ht _).le)
        (fun _ => (pow_pos ht _).le)).congr
      intro d
      simp only [Function.comp_apply,g,f,mem_pool,ite_true]
    · rintro ⟨⟨x,p⟩,a⟩ hn
      have h : a.val.point ≠ x := fun h => hn ⟨(a,p),Prod.ext
        (Prod.ext h rfl) rfl⟩
      simp only [f,mem_pool,ite_eq_right h]
  apply hf.prod.congr
  intro t
  rw [tsum_eq_sum (s := pool t.1)]
  · apply sum_congr rfl
    intro a ha
    simp only [f,ite_eq_left ha]
  · intro a ha
    simp only [f,ite_eq_right ha]

end

/-!
## Absolute convergence on the full chart

The absolute values precede integration. No estimate relies on the
vanishing of a Fourier integral.
-/

section

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

variable {χ : Scale v} {P : Parameters} {α : Satake} {W : Functions v}

public lemma smaller_cone (hc : P.integralCone (rootQ v)) : P.cone (rootQ v) := by
  obtain ⟨hY,r,R,u,θ,hr,hR,hD,hu,ht,hθ,hs,hx,hy,hz⟩ := hc
  have h₁ : u < 1 := lt_of_pow_lt_pow_left₀ 6 zero_le_one
    (by simpa only [one_pow] using hs.trans_lt hθ)
  have h₂ := pow_le_one₀ (n := 3) ht.le hθ.le
  have hX : P.X ≠ 0 := by
    intro he
    rw [he,norm_zero,zero_mul] at hx
    exact (pow_pos hu 6).ne hx
  refine ⟨hX,hY,r,R,hr,hR,hD,hx.trans_lt (hs.trans_lt hθ),?_,?_⟩
  · intro i
    apply (hy i).trans_lt
    exact (mul_le_of_le_one_left (sq_nonneg _) h₂).trans_lt
      (pow_lt_one₀ hu.le h₁ (by decide))
  · intro i
    have he : ‖P.Z (rootQ v) i‖ ≤ ‖P.Z (rootQ v) i‖ * rootQ v :=
      le_mul_of_one_le_right (norm_nonneg _) (rootQ_pos v).le
    exact ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans (hz i)).trans_lt
      ((mul_le_of_le_one_left hu.le h₂).trans_lt h₁)

public theorem basic_absolute (A : Weights) (hc : P.integralCone (rootQ v))
    (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v χ α W) :
    absolute v (basic v A) P α W := by
  obtain ⟨_,ρ,R,u,θ,hρ,hr,hb,hu,ht,hθ,hs,hx,hy,hz⟩ := hc
  obtain ⟨C,hC,hcost⟩ := expense_bound v hD hw hρ hr hb
  apply Summable.of_nonneg_of_le _ _ ((pooled_series ht hθ).mul_left C)
  · intro t
    exact mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  · rintro ⟨x,p⟩
    apply (mul_le_mul_of_nonneg_left (norm_estimate v A x) (norm_nonneg _)).trans
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro a ha
    have he := (mem_pool x a).mp ha
    subst x
    by_cases hn : weight v P α W a.val.point p = 0
    · rw [hn,norm_zero,zero_mul]
      positivity
    have hd := weight_support v P hw hn
    exact (hcost a.val p A a.property hd).trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (by
          unfold Parameters.budget
          have hR := hρ.trans_lt hr
          have hp := root_positive v
          exact mul_nonneg (zpow_nonneg (by positivity) _) (prod_nonneg (fun _ _ => by positivity)))
        (zpow_le_one_of_nonpos₀ (rootQ_pos v).le (by omega))).trans
        (budget_bound v (hρ.trans_lt hr) hu ht hθ hs hx hy hz a.property hd)) hC)

end

end TruthMines.Results.TripleProductBasic
