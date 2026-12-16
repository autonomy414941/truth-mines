module

public import TruthMines.WalshGrowth.Row

/-!
# Orientation of the dual matrix and the crossing coefficient bound
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {U V : Finset ι} {a : Finset ι → ℝ} {d : ℕ}

def halfCost (d : ℕ) := rowCost d * (exp 2 * d) + 10 * exp 2

theorem halfCost_pos (hd : 0 < d) : 0 < halfCost d := by
  have := rowCost_pos hd
  unfold halfCost
  positivity

theorem narrow_matrix (hd : 0 < d) (hu : Disjoint U V)
    (hb : Bdd (U ∪ V) a 1) (he : Deg (U ∪ V) a d)
    (x : ι → ι → ℝ) (h4 : ∑ i ∈ U, ∑ j ∈ V, (x i j)^4 ≤ 1)
    (h2 : ∀ i ∈ U, ∑ j ∈ V, (x i j)^2 ≤ 1) :
    ∑ i ∈ U, ∑ j ∈ V, a {i,j} * x i j ≤ halfCost d := by
  let b (i : ι) (S : Finset ι) := a ({i} ∪ S)
  have hi (i : ι) (him : i ∈ U) (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) :
      |poly V (b i) y| ≤ 1 := by
    have hh := hb.fix hu hy
    let x (j : ι) : ℝ := if j = i then 1 else 0
    have hj : ∀ i, |x i| ≤ 1 := by intro i; unfold x; split <;> norm_num
    have hz (t : ℝ) : poly U (fixBlock V a y) (fun j => t * x j) =
        fixBlock V a y ∅ + t * poly V (b i) y := by
      have hh' : U = insert i (U.erase i) := (insert_erase him).symm
      conv_lhs => arg 1; rw [hh']
      rw [poly_insert i (notMem_erase i U)]
      have hv (c : Finset ι → ℝ) : poly (U.erase i) c (fun j => t*x j) = c ∅ := by
        unfold poly
        rw [sum_eq_single ∅]
        · simp
        · intro S hS hs
          obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
          have hji := (mem_erase.mp (mem_powerset.mp hS hj)).1
          rw [prod_eq_zero hj (by simp [x, hji]), mul_zero]
        · simp
      rw [hv, hv]
      simp [x, b, fixBlock]
    have he' (t : ℝ) (ht : |t| = 1) := hh (fun j => t*x j)
      (by intro j; rw [abs_mul, ht, one_mul]; exact hj j)
    have h1 := he' 1 (by norm_num)
    have h2' := he' (-1) (by norm_num)
    rw [hz, abs_le] at h1 h2'
    rw [abs_le]
    constructor <;> linarith
  have hmass : ∑ i ∈ U, mass V (b i) ≤ exp 2 * d := by
    unfold mass
    rw [← expect_sum_comm]
    refine expect_le univ_nonempty fun y _ => ?_
    exact first_bound hd (hb.fix hu (y := sign ∘ y) (by simp)) (he.fix _)
  calc
    _ ≤ ∑ i ∈ U, (rowCost d * mass V (b i) + 10 * exp 2 * ∑ j ∈ V, (x i j)^4) := by
      refine sum_le_sum fun i him => (le_abs_self _).trans ?_
      have hdeg : Deg V (b i) d := by
        intro S hS hS'
        exact he _ (mem_powerset.mpr (union_subset_union (singleton_subset_iff.mpr him)
          (mem_powerset.mp hS))) (hS'.trans_le (card_le_card subset_union_right))
      simpa only [b, singleton_union] using row_bound hd (hi i him) hdeg (h2 i him)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hmass (rowCost_pos hd).le)
        (mul_le_of_le_one_right (by positivity) h4)

omit [Fintype ι] [DecidableEq ι] in
private theorem oriented (V : Finset ι) (x v : ι → ℝ) (p : ι → Prop) [DecidablePred p]
    (hv : (∀ j ∈ V, 0 ≤ v j) ∧ ∑ j ∈ V, v j ≤ 1)
    (hp : ∀ j ∈ V, p j → ∑ k ∈ V, (x k)^4 ≤ v j) :
    ∑ j ∈ V, (if p j then x j else 0)^4 ≤ ∑ j ∈ V, (x j)^4 ∧
    ∑ j ∈ V, (if p j then x j else 0)^2 ≤ 1 := by
  have he (n : ℕ) (hn : 0 < n) :
      ∑ j ∈ V, (if p j then x j else 0)^n = ∑ j ∈ V with p j, (x j)^n := by
    simp_rw [sum_filter, ite_pow, zero_pow hn.ne']
  rw [he 4 (by decide), he 2 (by decide)]
  have hs : ∑ j ∈ V with p j, (x j)^4 ≤ ∑ j ∈ V, (x j)^4 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  refine ⟨hs, ?_⟩
  let T := V.filter p
  have h1 : (T.card : ℝ) * (∑ j ∈ T, (x j)^4) ≤ 1 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ hv.2
    exact (sum_le_sum (s := T) (fun j hj => hs.trans
      (hp _ (mem_filter.mp hj).1 (mem_filter.mp hj).2))).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => hv.1 j hj)
  have hh := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun j => (x j)^2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at hh
  have ha := hh.trans h1
  change ∑ j ∈ T, (x j)^2 ≤ 1
  nlinarith

theorem matrix_bound (hd : 0 < d) (hu : Disjoint U V)
    (hb : Bdd (U ∪ V) a 1) (he : Deg (U ∪ V) a d)
    (x : ι → ι → ℝ) (h4 : ∑ i ∈ U, ∑ j ∈ V, (x i j)^4 ≤ 1) :
    ∑ i ∈ U, ∑ j ∈ V, a {i,j} * x i j ≤ 2 * halfCost d := by
  let r (i : ι) := ∑ j ∈ V, (x i j)^4
  let c (j : ι) := ∑ i ∈ U, (x i j)^4
  have hc : ∑ j ∈ V, c j ≤ 1 := by unfold c; rwa [sum_comm]
  let b (i j : ι) : ℝ := if r i ≤ c j then x i j else 0
  let b' (j i : ι) : ℝ := if ¬ r i ≤ c j then x i j else 0
  have ho (i : ι) := oriented V (x i) c (fun j => r i ≤ c j)
    ⟨by intros; unfold c; positivity, hc⟩ (fun _ _ h => h)
  have ho' (j : ι) := oriented U (fun i => x i j) r (fun i => ¬ r i ≤ c j)
    ⟨by intros; unfold r; positivity, h4⟩ (fun _ _ h => le_of_not_ge h)
  have h1 := narrow_matrix hd hu hb he b
    ((sum_le_sum fun i _ => (ho i).1).trans h4) (fun i _ => (ho i).2)
  have h2 := narrow_matrix hd hu.symm (a := a) (by rwa [union_comm])
    (by rwa [union_comm]) b' ((sum_le_sum fun j _ => (ho' j).1).trans hc)
    (fun j _ => (ho' j).2)
  rw [sum_comm] at h2
  rw [two_mul]
  refine Eq.trans_le ?_ (add_le_add h1 h2)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hh : r i ≤ c j <;> simp [b, b', hh, pair_comm j i]

end TruthMines.WalshGrowth
