module

public import TruthMines.Results.WalshLower.Pair

/-!
# Walsh coefficients on products of independent cubes
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.WalshLower

open Finset Real
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

def productFn (f : Fin N → Cub ι) : Cub (Fin N × ι) :=
  fun x => ∏ i, f i (fun j => x (i,j))

theorem product_mean (f : Fin N → Cub ι) :
    (𝔼 x, productFn f x) = ∏ i, 𝔼 y, f i y := by
  rw [← expect_pi]
  exact Fintype.expect_equiv (Equiv.curry (Fin N) ι Bool) _ _ (fun _ => rfl)

theorem product_coeff (f : Fin N → Cub ι) (a : Fin N × ι → Bool) :
    coeff (productFn f) a = ∏ i, coeff (f i) (fun j => a (i,j)) := by
  unfold coeff
  rw [← product_mean (fun i y => f i y * chi (fun j => a (i,j)) y)]
  refine expect_congr rfl fun x _ => ?_
  unfold productFn chi
  rw [prod_mul_distrib, Fintype.prod_prod_type]

theorem product_degree {f : Fin N → Cub ι} {d : Fin N → ℕ}
    (h : ∀ i, Degree (f i) (d i)) : Degree (productFn f) (∑ i, d i) := by
  intro a ha
  rw [product_coeff]
  by_contra hn
  apply ha.not_ge
  unfold wt
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => le_of_not_gt fun hi => hn ?_
  exact prod_eq_zero (mem_univ i) (h i (fun j => a (i,j)) hi)

/-- Sum over correction masks of bounded weight. -/
def low (N t : ℕ) := (univ : Finset (Word N)).filter fun b => wt b ≤ t

def piece (f q : Cub ι) (b : Word N) (i : Fin N) := if b i then q else f

def trimmed (f q : Cub ι) (N t : ℕ) : Cub (Fin N × ι) :=
  fun x => ∑ b ∈ low N t, productFn (piece f q b) x

theorem trimmed_coeff (f q : Cub ι) (N t : ℕ) (a : Fin N × ι → Bool) :
    coeff (trimmed f q N t) a =
      ∑ b ∈ low N t, ∏ i, coeff (piece f q b i) (fun j => a (i,j)) := by
  simp only [coeff, trimmed, sum_mul, expect_sum_comm]
  exact sum_congr rfl fun b _ => product_coeff (piece f q b) a

theorem trimmed_degree {f : Cub ι} {n d : ℕ} (h : Degree f d)
    (hn : Fintype.card ι ≤ n) (hd : d ≤ n) (q : Cub ι) (N t : ℕ) :
    Degree (trimmed f q N t) (N*d + t*(n-d)) := by
  intro a hw
  rw [trimmed_coeff]
  refine sum_eq_zero fun b hb => ?_
  let k (i : Fin N) := d + (if b i then 1 else 0) * (n-d)
  have he (i : Fin N) : Degree (piece f q b i) (k i) := by
    unfold piece k
    split
    · simp only [one_mul, Nat.add_sub_of_le hd]
      exact fun a ha => False.elim (ha.not_ge ((wt_le a).trans hn))
    · simpa using h
  have hk : ∑ i, k i ≤ N*d + t*(n-d) := by
    unfold k
    rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (mem_filter.mp hb).2) _
  rw [← product_coeff]
  exact product_degree he a (hk.trans_lt hw)

theorem mask_series (a c z : ℝ) (N : ℕ) :
    ∑ b : Word N, z^(wt b) * ∏ i, (if b i then c else a) = (a+z*c)^N := by
  let f (i : Fin N) (t : Bool) := (if t then z else 1) * (if t then c else a)
  calc
    _ = ∑ b : Word N, ∏ i, f i (b i) := by
      refine sum_congr rfl fun b _ => ?_
      unfold f wt
      rw [prod_mul_distrib, ← prod_pow_eq_pow_sum]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      split <;> simp
    _ = _ := by
      rw [← Fintype.prod_sum f]
      have h (i : Fin N) : (∑ t, f i t) = a + z*c := by
        rw [Fintype.sum_bool]
        simp [f, add_comm]
      simp only [h, prod_const, card_univ, Fintype.card_fin]

theorem trimmed_flat {A e : ℝ} (ha : 0 ≤ A) (ha' : A ≤ 1) (he : 0 ≤ e)
    {f q : Cub ι} (hf : ∀ a, |coeff f a| ≤ A) (hq : ∀ a, |coeff q a| ≤ e)
    (N t : ℕ) (a : Fin N × ι → Bool) :
    A^t * |coeff (trimmed f q N t) a| ≤ (A*(1+e))^N := by
  let m (b : Word N) := ∏ i, if b i then e else A
  have hm (b : Word N) : 0 ≤ m b := prod_nonneg fun i _ => by split <;> assumption
  rw [trimmed_coeff]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg ha t)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ b ∈ low N t, A^(wt b) * m b := by
      refine sum_le_sum fun b hb => ?_
      apply mul_le_mul (pow_le_pow_of_le_one ha ha' (mem_filter.mp hb).2) _ (abs_nonneg _)
        (pow_nonneg ha _)
      rw [Finset.abs_prod]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      unfold piece
      split
      · apply hq
      · apply hf
    _ ≤ ∑ b : Word N, A^(wt b) * m b :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg (pow_nonneg ha _) (hm i)
    _ = _ := by unfold m; rw [mask_series, mul_add, mul_one]

end TruthMines.Results.WalshLower
