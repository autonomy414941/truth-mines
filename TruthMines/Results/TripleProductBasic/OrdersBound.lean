/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.MassBound

/-!
# The cone before oscillation

Dominance gives 6p + 2|κ| + |T| ≥ 0, including negative p.
The slack controls all the letters of an anchor, not only the
visible nonnegative scalar orders.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open Finset
open scoped Classical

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

end TruthMines.Results.TripleProductBasic
