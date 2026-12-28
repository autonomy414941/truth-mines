module

public import TruthMines.Results.MetricVoting.Five.Certificate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation on the frequency cone

A positive cross term can use a quarter of the diagonal slack at each
of its endpoints. There are four other endpoints at each vertex.
The proof by induction on a cover allows arbitrary real frequencies.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

private theorem pair_bound {a b d v w : ℝ} (ha : a ≤ 0) (hd : d ≤ 0)
    (h : b ≤ 0 ∨ 4 * b^2 ≤ a*d) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    4*(v*w*b) ≤ -(v*v*a + w*w*d) := by
  have hn := neg_nonneg.mpr (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv hv) ha)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw hw) hd))
  rcases h with hb | hb
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv hw) hb)) hn
  apply le_of_sq_le_sq _ hn
  nlinarith only [sq_nonneg (v*v*a - w*w*d),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*(v*w)^2 by positivity)]

private theorem quadratic {u : Slot → Slot → ℝ} (h : PairBound u)
    {p : Slot → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∑ i, ∑ j, p i * p j * u i j ≤ 0 := by
  let f (i j) := p i * p j * u i j
  have he (i j) : 4*(f i j + f j i) ≤
      -(f i i + f j j) + if i = j then 10*f i i else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      linarith
    rw [ite_eq_right hij,add_zero]
    unfold f
    rw [mul_comm (p j) (p i),← mul_add]
    exact pair_bound (h.1 _) (h.1 _) (h.2 i j hij) (hp i) (hp j)
  have hs := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => he i j
  simp only [← mul_sum,sum_add_distrib,sum_neg_distrib,Fintype.sum_ite_eq,sum_const,
    card_univ,Slot,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  change ∑ i, ∑ j, f i j ≤ 0
  linarith only [hs,sum_comm (s := univ) (t := univ) (f := f)]

private theorem blend {T : Type} [Fintype T] (p : Slot → ℝ)
    (v : Slot → T → ℝ) (z : T → ℝ) :
    ∑ t, (∑ i, p i * v i t) * z t = ∑ i, p i * ∑ t, v i t * z t := by
  simp only [sum_mul,mul_sum,← mul_assoc]
  exact sum_comm

variable {P : Slot → C → ℕ} {a : C} {R : Generators} {w : Slot → ℝ}

private theorem bilinear (p : Slot → ℝ) (Q : Tickets) (x : C → ℝ)
    (hw : ∀ t, w t = ∑ i, p i * R i t) :
    value P x w (fun c => ∑ j, p j * Q j c) =
      ∑ i, ∑ j, p i * p j * cross P x R Q i j := by
  let z (i : Slot) (c : C) := ∑ t, (R i t : ℝ) * entry 0.5316 (P t) x c
  have he (c) : ∑ t, w t * entry 0.5316 (P t) x c = ∑ i, p i * z i c := by
    simp_rw [hw]
    exact blend p (fun i t => R i t) _
  unfold value
  simp_rw [he]
  rw [blend p (fun j c => Q j c) _,sum_comm (s := univ) (t := univ)
    (f := fun i j => p i * p j * cross P x R Q i j)]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_comm (Q j _ : ℝ) _,blend p z (fun c => Q j c),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold cross value
  unfold z
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun c _ => sum_congr rfl fun t _ => ?_
  ring

private def InCone (w : Slot → ℝ) (R : Generators) : Prop :=
  ∃ p : Slot → ℝ, (∀ i, 0 ≤ p i) ∧ ∀ t, w t = ∑ i, p i * R i t

private theorem leaf_lottery {Q : Tickets} (hq : ∀ i, ∃ c, 0 < Q i c)
    (h : ∀ x, Required P a x → PairBound (cross P x R Q))
    (hw : InCone w R) (hne : ∃ t, 0 < w t) :
    ∃ q : Lottery C, ∀ x, Required P a x → value P x w q.prob ≤ 0 := by
  obtain ⟨p,hp,he⟩ := hw
  obtain ⟨t,ht⟩ := hne
  rw [he] at ht
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ht.ne'
  obtain ⟨c,hc⟩ := hq i
  have hi' := lt_of_le_of_ne (hp i) (mul_ne_zero_iff.mp hi).1.symm
  let q (j : C) := ∑ k, p k * Q k j
  have hn (k j) : 0 ≤ p k * Q k j := mul_nonneg (hp k) (Nat.cast_nonneg _)
  have hq' (j) : 0 ≤ q j := sum_nonneg fun k _ => hn k j
  have hs : 0 < ∑ j, q j := sum_pos' (fun j _ => hq' j)
    ⟨c,mem_univ _,sum_pos' (fun k _ => hn k c)
      ⟨i,mem_univ _,mul_pos hi' (Nat.cast_pos.mpr hc)⟩⟩
  let lottery : Lottery C := ⟨fun j => q j / ∑ k, q k,fun j => div_nonneg (hq' j) hs.le,
    by rw [← sum_div,div_self hs.ne']⟩
  refine ⟨lottery,fun x hx => ?_⟩
  have hv : value P x w q ≤ 0 := (bilinear p Q x he).trans_le (quadratic (h x hx) hp)
  simp only [lottery,value,div_mul_eq_mul_div,← sum_div]
  exact div_nonpos_of_nonpos_of_nonneg hv hs.le

private theorem child {p : Slot → ℝ} (hp : ∀ i, 0 ≤ p i)
    (he : ∀ t, w t = ∑ k, p k * R k t) {i j : Slot} {m : Slot → ℕ}
    (hij : i ≠ j) (hm : ∀ t, 2 * m t = R i t + R j t) (hle : p i ≤ p j) :
    InCone w (Function.update R i m) := by
  let u (k : Slot) := if k = i then 2*p i else if k = j then p j - p i else p k
  refine ⟨u,fun k => ?_,fun t => ?_⟩
  · unfold u
    split
    · exact mul_nonneg (by norm_num) (hp _)
    split
    · exact sub_nonneg.mpr hle
    exact hp k
  have hh (k) : u k * Function.update R i m k t =
      p k * R k t + (if k = i then p i * R j t else 0) -
        (if k = j then p i * R j t else 0) := by
    by_cases h : k = i
    · subst k
      simp [u,hij]
      have h' : (2:ℝ) * m t = R i t + (R j t : ℝ) := by exact_mod_cast hm t
      linear_combination p i * h'
    rw [Function.update_of_ne h]
    by_cases h' : k = j
    · subst k
      simp [u,h,sub_mul]
    simp [u,h,h']
  simp_rw [hh]
  simp [sum_sub_distrib,sum_add_distrib,he]

private theorem Covered.lottery (hc : Covered P a R) (hw : InCone w R) (hne : ∃ t, 0 < w t) :
    ∃ q : Lottery C, ∀ x, Required P a x → value P x w q.prob ≤ 0 := by
  induction hc with
  | leaf R Q hq h => exact leaf_lottery hq h hw hne
  | split R i j m hij hm _ _ left right =>
    obtain ⟨p,hp,he⟩ := hw
    rcases le_total (p i) (p j) with h | h
    · exact left (child hp he hij hm h)
    exact right (child hp he hij.symm (fun t => (hm t).trans (add_comm _ _)) h)

theorem lottery_of_cover (hc : Covered P a root)
    (hw : ∀ i, 0 ≤ w i) (hne : ∃ t, 0 < w t) :
    ∃ q : Lottery C, ∀ x, Required P a x → value P x w q.prob ≤ 0 := by
  apply hc.lottery _ hne
  refine ⟨fun i => w i / 2^19,fun i => div_nonneg (hw i) (by positivity),fun t => ?_⟩
  simp only [root,Nat.cast_ite,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,mul_ite,
    mul_zero,Fintype.sum_ite_eq']
  exact (div_mul_cancel₀ _ (by positivity)).symm

end TruthMines.MetricVoting.Five
