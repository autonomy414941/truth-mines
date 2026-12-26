module

public import TruthMines.Results.BoundedCycleReset.Balance

/-!
# Weighted averages on a finite set

Rows are indexed by the cycles of one letter. A stochastic matrix
acts on functions on the left and on measures on the right.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.BoundedCycleReset

variable {ι : Type*} [Fintype ι]

lemma total_div (f : ι → ℚ) (a : ℚ) :
    (∑ i, f i / a) = (∑ i, f i) / a := by simp [div_eq_mul_inv,sum_mul]

def mass (w : ι → ℚ) := ∑ i, w i

def test (w d : ι → ℚ) := ∑ i, w i * d i

def walk (P : ι → ι → ℚ) (w : ι → ℚ) (j : ι) := ∑ i, w i * P i j

def mean (P : ι → ι → ℚ) (d : ι → ℚ) (i : ι) := ∑ j, P i j * d j

structure Chain (P : ι → ι → ℚ) (p : ι → ℚ) (B : ℕ) : Prop where
  pos : 0 < B
  min : ∀ i j, 1 ≤ (B:ℚ) * P i j
  rows : ∀ i, ∑ j, P i j = 1
  prob : ∀ i, 0 < p i
  unit : mass p = 1
  fixed : walk P p = p

lemma test_mean (P : ι → ι → ℚ) (w d : ι → ℚ) :
    test w (mean P d) = test (walk P w) d := by
  simp only [test,walk,mean,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma test_mix (w v d : ι → ℚ) (a b : ℚ) :
    test (fun i => a * w i + b * v i) d = a * test w d + b * test v d := by
  simp [test,add_mul,mul_assoc,sum_add_distrib,mul_sum]

lemma test_mono {w d : ι → ℚ} (hw : ∀ i, 0 ≤ w i) {c : ℚ} (hd : ∀ i, d i ≤ c) :
    test w d ≤ mass w * c := by
  rw [mass,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (hw i)

lemma test_single {w d : ι → ℚ} (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, 0 ≤ d i) (j : ι) :
    w j * d j ≤ test w d :=
  single_le_sum (f := fun i => w i * d i) (fun i _ => mul_nonneg (hw i) (hd i)) (mem_univ j)

namespace Chain

variable {P : ι → ι → ℚ} {p : ι → ℚ} {B : ℕ} (H : Chain P p B)
include H

lemma nonneg (i j) : 0 ≤ P i j := by
  have hb : (0:ℚ) < B := by exact_mod_cast H.pos
  exact nonneg_of_mul_nonneg_right (zero_le_one.trans (H.min i j)) hb

lemma le_one (i) : p i ≤ 1 := by
  rw [← H.unit]
  exact single_le_sum (f := p) (fun j _ => (H.prob j).le) (mem_univ i)

lemma preserve (w : ι → ℚ) : mass (walk P w) = mass w := by
  simp only [mass,walk]
  rw [sum_comm]
  simp [← mul_sum,H.rows]

lemma stationary (d : ι → ℚ) : test p (mean P d) = test p d := by
  rw [test_mean,H.fixed]

lemma lower {w : ι → ℚ} (hw : ∀ i, 0 ≤ w i) (j) :
    mass w ≤ (B:ℚ) * walk P w j := by
  rw [walk,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (hw i) (H.min i j)

end Chain

/-- Turn balanced integer weights on a transition count matrix into
a stationary distribution. The row sums are K times the cycle sizes. -/
theorem make_chain {D : ι → ι → ℕ} {a z : ι → ℕ} {K B : ℕ}
    (hK : 0 < K) (ha : ∀ i, 0 < a i) (hz : ∀ i, 0 < z i)
    (hp : ∀ i j, 0 < D i j) (hr : ∀ i, ∑ j, D i j = K * a i)
    (hs : ∀ i, K * a i ≤ B) (hb : 0 < B)
    (hbal : ∀ j, ∑ i, z i * D i j = z j * ∑ i, D j i)
    {Z : ℕ} (hZ : ∑ i, z i * a i = Z) (hZ' : 0 < Z) :
    Chain (fun i j => (D i j:ℚ) / (K * (a i:ℚ)))
      (fun i => (z i:ℚ) * a i / Z) B := by
  have hK' : (0:ℚ) < K := by positivity
  have ha' (i) : (0:ℚ) < a i := by exact_mod_cast ha i
  have hz' (i) : (0:ℚ) < z i := by exact_mod_cast hz i
  have hZq : (0:ℚ) < Z := by positivity
  refine ⟨hb,?_,?_,fun i => by have := ha' i; have := hz' i; positivity,?_,?_⟩
  · intro i j
    rw [← mul_div_assoc,le_div_iff₀ (mul_pos hK' (ha' i)),one_mul]
    exact_mod_cast (hs i).trans (Nat.le_mul_of_pos_right _ (hp i j))
  · intro i
    rw [total_div,div_eq_iff (mul_pos hK' (ha' i)).ne',one_mul]
    exact_mod_cast hr i
  · rw [mass,total_div,div_eq_iff hZq.ne',one_mul]
    exact_mod_cast hZ
  funext j
  have he (i) : ((z i:ℚ) * a i / Z) * ((D i j:ℚ) / (K * (a i:ℚ))) =
      (z i:ℚ) * D i j / (Z * (K:ℚ)) := by
    have := ha' i
    field_simp
  have h : ∑ i, (z i:ℚ) * D i j = z j * ((K:ℚ) * a j) := by
    exact_mod_cast (hbal j).trans (by rw [hr])
  simp only [walk,he,total_div,h]
  field_simp

end TruthMines.Results.BoundedCycleReset
