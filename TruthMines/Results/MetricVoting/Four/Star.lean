module

public import TruthMines.Results.MetricVoting.Four.Rows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing all orders for the singleton tests

With weights x ≥ y ≥ z ≥ u, use probabilities p,q,r,s with decreasing ratios
to the weights. Every pair not involving the top name is then maximized by
putting its higher ratio later. The four possible top choices give four
explicit inequalities. Zero weights are allowed to cover subelections.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

open Finset

structure Response (L x y z u p q r s : ℝ) : Prop where
  pn : 0 ≤ p
  qn : 0 ≤ q
  rn : 0 ≤ r
  sn : 0 ≤ s
  total : p + q + r + s = 1
  support₀ : x = 0 → p = 0
  support₁ : y = 0 → q = 0
  support₂ : z = 0 → r = 0
  support₃ : u = 0 → s = 0
  pq : x*q ≤ y*p
  pr : x*r ≤ z*p
  ps : x*s ≤ u*p
  qr : y*r ≤ z*q
  qs : y*s ≤ u*q
  rs : z*s ≤ u*r
  top₀ : x*(q+r+s) + q*(z+u) + r*u + L*x ≤ L
  top₁ : y*(p+r+s) + p*(z+u) + r*u + L*y ≤ L
  top₂ : z*(p+q+s) + p*(y+u) + q*u + L*z ≤ L
  top₃ : u*(p+q+r) + p*(y+z) + q*z + L*u ≤ L

def Responses (L : ℝ) : Prop :=
  ∀ x y z u : ℝ, 0 ≤ u → u ≤ z → z ≤ y → y ≤ x → x+y+z+u = 1 →
    ∃ p q r s, Response L x y z u p q r s

private noncomputable def pair (v : Rank) (i j : C) (x y p q : ℝ) : ℝ :=
  (if v i < v j then x*q else 0) + (if v j < v i then y*p else 0)

private theorem pair_le (v : Rank) (i j : C) {x y p q : ℝ}
    (h : x*q ≤ y*p) (hh : 0 ≤ y*p) : pair v i j x y p q ≤ y*p := by
  unfold pair
  split_ifs <;> first | omega | linarith

private theorem pair_left {v : Rank} {i j : C} (h : v i < v j) (x y p q : ℝ) :
    pair v i j x y p q = x*q := by simp [pair,h,h.not_gt]

private theorem pair_right {v : Rank} {i j : C} (h : v j < v i) (x y p q : ℝ) :
    pair v i j x y p q = y*p := by simp [pair,h,h.not_gt]

private theorem sorted_bound {L x y z u p q r s : ℝ} (H : Response L x y z u p q r s)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ u) (v : Rank) (a : C)
    (ha : ∀ i, i ≠ a → v a < v i) :
    ∑ i, (![x,y,z,u] : C → ℝ) i *
        ∑ j, (![p,q,r,s] : C → ℝ) j * (if v i < v j then (1:ℝ) else 0) +
      L * (![x,y,z,u] : C → ℝ) a ≤ L := by
  have h₀₁ := pair_le v 0 1 H.pq (mul_nonneg hy H.pn)
  have h₀₂ := pair_le v 0 2 H.pr (mul_nonneg hz H.pn)
  have h₀₃ := pair_le v 0 3 H.ps (mul_nonneg hu H.pn)
  have h₁₂ := pair_le v 1 2 H.qr (mul_nonneg hz H.qn)
  have h₁₃ := pair_le v 1 3 H.qs (mul_nonneg hu H.qn)
  have h₂₃ := pair_le v 2 3 H.rs (mul_nonneg hu H.rn)
  rw [show (∑ i, (![x,y,z,u] : C → ℝ) i *
        ∑ j, (![p,q,r,s] : C → ℝ) j * (if v i < v j then (1:ℝ) else 0)) =
      pair v 0 1 x y p q + pair v 0 2 x z p r + pair v 0 3 x u p s +
      pair v 1 2 y z q r + pair v 1 3 y u q s + pair v 2 3 z u r s by
    norm_num [Fin.sum_univ_succ,C,pair,mul_ite,mul_add]
    ring]
  fin_cases a
  · erw [pair_left (ha 1 (by decide)), pair_left (ha 2 (by decide)),
      pair_left (ha 3 (by decide))]
    change _ + L*x ≤ L
    linarith only [h₁₂,h₁₃,h₂₃,H.top₀]
  · erw [pair_right (ha 0 (by decide)), pair_left (ha 2 (by decide)),
      pair_left (ha 3 (by decide))]
    change _ + L*y ≤ L
    linarith only [h₀₂,h₀₃,h₂₃,H.top₁]
  · erw [pair_right (ha 0 (by decide)), pair_right (ha 1 (by decide)),
      pair_left (ha 3 (by decide))]
    change _ + L*z ≤ L
    linarith only [h₀₁,h₀₃,h₁₃,H.top₂]
  · erw [pair_right (ha 0 (by decide)), pair_right (ha 1 (by decide)),
      pair_right (ha 2 (by decide))]
    change _ + L*u ≤ L
    linarith only [h₀₁,h₀₂,h₁₂,H.top₃]

private theorem star_masses {L : ℝ} (h : Responses L) (w : C → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    ∃ p : Lottery C, (∀ i, w i = 0 → p.prob i = 0) ∧
      ∀ (v : Rank) (a : C), (∀ i, i ≠ a → v a < v i) →
        (∑ i, w i * ∑ j, p.prob j * (if v i < v j then (1:ℝ) else 0)) + L * w a ≤ L := by
  let e := Tuple.sort (fun i => -w i)
  have he (i j : C) (hij : i ≤ j) : w (e j) ≤ w (e i) :=
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -w k) hij)
  have htotal : w (e 0) + w (e 1) + w (e 2) + w (e 3) = 1 := by
    have hh := (Equiv.sum_comp e w).trans ht
    simpa [C,Fin.sum_univ_succ,← add_assoc] using hh
  obtain ⟨p,q,r,s,H⟩ := h _ _ _ _ (hw (e 3)) (he 2 3 (by decide)) (he 1 2 (by decide))
    (he 0 1 (by decide)) htotal
  let Q : C → ℝ := ![p,q,r,s]
  have hw' : ∀ i, w (e i) = (![w (e 0),w (e 1),w (e 2),w (e 3)] : C → ℝ) i := by
    intro i
    fin_cases i <;> rfl
  have hQ (i : C) : 0 ≤ Q i ∧ (w (e i) = 0 → Q i = 0) := by
    fin_cases i
    · exact ⟨H.pn,H.support₀⟩
    · exact ⟨H.qn,H.support₁⟩
    · exact ⟨H.rn,H.support₂⟩
    · exact ⟨H.sn,H.support₃⟩
  have hQ' : ∑ i, Q (e.symm i) = 1 := by
    rw [Equiv.sum_comp]
    simpa [C,Fin.sum_univ_succ,Q,← add_assoc] using H.total
  let P : Lottery C := ⟨fun i => Q (e.symm i),fun i => (hQ _).1,hQ'⟩
  have hp (i : C) : P.prob (e i) = Q i := by simp [P]
  refine ⟨P,?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hp]
    exact (hQ i).2
  intro v a ha
  obtain ⟨b,rfl⟩ := e.surjective a
  have HH := sorted_bound H (hw _) (hw _) (hw _) (v ∘ e) b
    (fun i hi => ha (e i) (e.injective.ne hi))
  rw [← Equiv.sum_comp e,hw' b]
  apply le_trans _ HH
  refine le_of_eq (congrArg (· + _) (sum_congr rfl fun i _ => ?_))
  rw [hw' i, ← Equiv.sum_comp e]
  simp only [hp,Function.comp_apply]
  rfl

theorem star_of_responses {L : ℝ} (h : Responses L) : StarBound L := by
  intro T w ht hw
  classical
  let m := ∑ i ∈ T, w i
  have hm : 0 < m := sum_pos hw ht
  let W (i : C) := if i ∈ T then w i / m else 0
  have hW (i : C) : 0 ≤ W i := by
    unfold W
    split
    · exact (div_pos (hw _ (by assumption)) hm).le
    · exact le_rfl
  have htot : ∑ i, W i = 1 := by
    simp [W,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hm.ne'
  obtain ⟨p,hp,H⟩ := star_masses h W hW htot
  have hsup : Supported T p := fun i hi => hp _ (by simp [W,hi])
  refine ⟨p,hsup,fun r hr => ?_⟩
  obtain ⟨a,ha,hmin⟩ := T.exists_min_image r ht
  let v (i : C) := if i ∈ T then r i else 4
  have hva (i : C) (hi : i ≠ a) : v a < v i := by
    simp only [v,ite_eq_left ha]
    split
    · exact lt_of_le_of_ne (hmin _ (by assumption)) (hr.1.ne (Ne.symm hi))
    · exact hr.2 _
  let f (i : C) := ∑ j, p.prob j * (if v i < v j then (1:ℝ) else 0)
  have he (i) (hi : i ∈ T) :
      ∑ j, p.prob j * binary L r T {i} j = f i - L + (if a = i then L else 0) := by
    have hbad : bad r T {i} = if a = i then 0 else 1 := by
      by_cases he : a = i
      · subst i
        have hn : ¬ ∃ k ∈ T, k ∉ ({a} : Finset C) ∧ ∃ j ∈ ({a} : Finset C), r k < r j := by
          rintro ⟨k,hk,_,j,hj,hkj⟩
          rw [mem_singleton.mp hj] at hkj
          exact (hmin k hk).not_gt hkj
        simp only [bad,ite_eq_right hn,ite_true,eq_self]
      · have hh := lt_of_le_of_ne (hmin i hi) (hr.1.ne he)
        have hex : ∃ k ∈ T, k ∉ ({i} : Finset C) ∧ ∃ j ∈ ({i} : Finset C), r k < r j :=
          ⟨a,ha,by simpa using he,i,mem_singleton_self _,hh⟩
        simp only [bad,ite_eq_left hex,ite_eq_right he]
    have hwin : ∑ j, p.prob j * (win r {i} j : ℝ) = f i := by
      unfold f
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ T
      · simp [win,v,hi,hj]
      · simp [hsup _ hj]
    simp only [binary,mul_sub,sum_sub_distrib,hwin,← sum_mul,p.total,one_mul,hbad]
    split <;> simp
  have H' : (∑ i, W i * f i) + L*W a ≤ L := H v a hva
  have h0 : ∑ i, W i * (f i - L + if a = i then L else 0) ≤ 0 := by
    simp only [mul_add,mul_sub,mul_ite,mul_zero,sum_add_distrib,sum_sub_distrib,← sum_mul,
      htot,one_mul,sum_ite_eq,mem_univ,ite_true]
    linarith
  have eq : ∑ i, W i * (f i - L + if a = i then L else 0) =
      (∑ i ∈ T, w i * ∑ j, p.prob j * binary L r T {i} j) / m := by
    rw [← sum_subset (subset_univ T) (f := fun i => W i * (f i - L + if a = i then L else 0))
      (fun i _ hi => by simp [W,hi]),div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [he i hi,show W i = w i / m by simp [W,hi]]
    ring
  rw [eq] at h0
  simpa only [zero_mul] using (div_le_iff₀ hm).mp h0

end TruthMines.MetricVoting.Four
