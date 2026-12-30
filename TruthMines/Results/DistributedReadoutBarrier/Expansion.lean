module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Parity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small row sets have more than twice as many neighbours

An unrestricted table has four independent choices per row. For t marked rows
and 2t marked buckets, count the tables sending all marked entries to the
marked buckets. Sum the resulting bounds before imposing a degree cap.
-/

namespace TruthMines.Results.DistributedReadoutBarrier

open Finset

private theorem choose_scale {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (m.choose k : ℝ) ≤ (3 * (m : ℝ) / k) ^ k := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h : (m.choose k : ℝ) * ((k : ℝ) / m) ^ k ≤ (3 : ℝ) ^ k := by
    calc
      _ ≤ (∑ i ∈ range (m+1), ((k : ℝ) / m) ^ i * (1:ℝ) ^ (m-i) * m.choose i) := by
        by_cases l : k ≤ m
        · have hh := single_le_sum
            (f := fun i => ((k : ℝ) / m) ^ i * (1:ℝ) ^ (m-i) * m.choose i)
            (s := range (m+1)) (fun _ _ => by positivity) (a := k) (by simp [l])
          simpa [mul_comm] using hh
        · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge l)]
          simp only [Nat.cast_zero, zero_mul]
          exact sum_nonneg fun _ _ => by positivity
      _ = ((k : ℝ) / m + 1) ^ m := by rw [add_pow]
      _ ≤ Real.exp ((k : ℝ) / m) ^ m := by
        gcongr
        exact Real.add_one_le_exp _
      _ = Real.exp 1 ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        field_simp
      _ ≤ _ := by
        gcongr
        linarith [Real.exp_one_lt_d9]
  apply le_of_mul_le_mul_right _ (show 0 < ((k : ℝ) / m) ^ k by positivity)
  rw [← mul_pow, show 3 * (m : ℝ) / k * (k / (m : ℝ)) = 3 by field_simp]
  exact h

private theorem estimate {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (hb : 8192*t ≤ n) :
    ((16*n).choose t : ℝ) * (n.choose (2*t) : ℝ) *
      ((2 : ℝ)*t) ^ (4*t) * (n : ℝ) ^ (64*n-4*t) ≤
    (1/4 : ℝ)^t * (n : ℝ) ^ (64*n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have e : 1728 * (t : ℝ) ≤ (1/4 : ℝ) * n := by
    have z : 8192 * (t : ℝ) ≤ n := by exact_mod_cast hb
    linarith
  have h1 := choose_scale (m := 16*n) (by omega) ht
  have h2 := choose_scale hn (k := 2*t) (by omega)
  push_cast at h1 h2
  calc
    _ ≤ (3 * (16 * (n:ℝ)) / t)^t * (3 * (n:ℝ) / (2 * t))^(2*t) *
          ((2 : ℝ)*t) ^ (4*t) * (n : ℝ) ^ (64*n-4*t) := by gcongr
    _ = (1728 * (t:ℝ) * (n:ℝ)^3)^t * (n : ℝ) ^ (64*n-4*t) := by
        rw [pow_mul, pow_mul ((2:ℝ)*t), ← mul_pow, ← mul_pow]
        congr 2
        field_simp
        ring
    _ ≤ (1/4 * (n:ℝ) * (n:ℝ)^3)^t * (n : ℝ) ^ (64*n-4*t) := by gcongr
    _ = _ := by
      rw [show (1/4 : ℝ)*n*n^3 = 1/4 * (n:ℝ)^4 by ring, mul_pow, ← pow_mul,
        mul_assoc, ← pow_add, show 4*t + (64*n-4*t) = 64*n by omega]

variable {n : ℕ}

private def confined (s : Finset (Row n)) (b : Finset (Fin n)) :
    Finset (Slot n → Fin n) :=
  Fintype.piFinset fun i : Slot n => if i.1 ∈ s then b else univ

private theorem confined_card (s : Finset (Row n)) (b : Finset (Fin n)) :
    (confined s b).card = b.card ^ (4*s.card) * n ^ (64*n-4*s.card) := by
  have e : (univ.filter (fun i : Slot n => i.1 ∈ s)) = s ×ˢ (univ : Finset (Fin 4)) := by
    ext; simp
  have h : (univ.filter (fun i : Slot n => i.1 ∉ s)).card = 64*n-4*s.card := by
    have hb := card_filter_add_card_filter_not (s := (univ : Finset (Slot n))) (fun i => i.1 ∈ s)
    rw [e, card_product, card_univ, card_univ] at hb
    simp only [Slot, Row, Fintype.card_prod, Fintype.card_fin] at hb ⊢
    omega
  unfold confined
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_univ, Fintype.card_fin]
  rw [Finset.prod_ite, prod_const, prod_const, h, e, card_product, card_univ,
    Fintype.card_fin, mul_comm s.card]

private def smallTables (n t : ℕ) : Finset (Slot n → Fin n) :=
  ((univ : Finset (Row n)).powersetCard t).biUnion fun s =>
    ((univ : Finset (Fin n)).powersetCard (2*t)).biUnion fun b => confined s b

private theorem smallTables_card (n t : ℕ) :
    (smallTables n t).card ≤
    (16*n).choose t * n.choose (2*t) * (2*t)^(4*t) * n^(64*n-4*t) := by
  let rows := (univ : Finset (Row n)).powersetCard t
  let sets := (univ : Finset (Fin n)).powersetCard (2*t)
  unfold smallTables
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _s ∈ rows, ∑ _b ∈ sets, (2*t)^(4*t) * n^(64*n-4*t) := by
      apply sum_le_sum
      intro s hs
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro b hb
      rw [confined_card, (mem_powersetCard.mp hs).2, (mem_powersetCard.mp hb).2]
    _ = _ := by
      simp only [rows, sets, sum_const, smul_eq_mul, card_powersetCard, card_univ, Row,
        Fintype.card_fin]
      ring

/-- The witness table here can be split into constant-size fibres afterwards. -/
public theorem expanding_table (hn : 0 < n) :
    ∃ f : Slot n → Fin n, ∀ s : Finset (Row n), s.Nonempty → 8192*s.card ≤ n →
      2*s.card < ((s ×ˢ (univ : Finset (Fin 4))).image f).card := by
  classical
  let q := n / 8192
  let bad := (range q).biUnion fun j => smallTables n (j+1)
  have few : (bad.card : ℝ) < (n : ℝ)^(64*n) := by
    have hp : 0 < (n : ℝ)^(64*n) := by positivity
    calc
      _ ≤ ∑ j ∈ range q, ((smallTables n (j+1)).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range q) (t := fun j => smallTables n (j+1)))
      _ ≤ ∑ j ∈ range q, (1/4 : ℝ)^(j+1) * (n : ℝ)^(64*n) := by
        apply sum_le_sum
        intro j hj
        have hj' : 8192 * (j+1) ≤ n := by
          have := mem_range.mp hj
          unfold q at this
          omega
        have h := Nat.cast_le (α := ℝ) |>.mpr (smallTables_card n (j+1))
        push_cast at h
        apply h.trans
        simpa only [Nat.cast_add, Nat.cast_one] using (estimate hn (t := j+1) (by omega) hj')
      _ < _ := by
        simp_rw [pow_succ (1/4:ℝ)]
        rw [← sum_mul, ← sum_mul, geom_sum_eq (by norm_num : (1/4:ℝ) ≠ 1)]
        apply (mul_lt_of_lt_one_left hp)
        rw [show (1/4 : ℝ)-1 = -(3/4) by norm_num, div_neg_eq_neg_div]
        linarith [show 0 < (1/4:ℝ)^q by positivity]
  have lt : bad.card < (univ : Finset (Slot n → Fin n)).card := by
    simp only [card_univ, Fintype.card_fun, Slot, Row, Fintype.card_prod, Fintype.card_fin,
      show 16*n*4 = 64*n by ring]
    exact_mod_cast few
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨f, fun s hs hb => ?_⟩
  by_contra! h
  obtain ⟨b, hsb, -, hb'⟩ :=
    exists_subsuperset_card_eq (subset_univ _) h
      (by rw [card_univ, Fintype.card_fin]; omega)
  apply hf
  refine mem_biUnion.mpr ⟨s.card-1, mem_range.mpr ?_, ?_⟩
  · have := card_pos.mpr hs
    unfold q
    omega
  · rw [Nat.sub_add_cancel (card_pos.mpr hs)]
    exact mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
      mem_biUnion.mpr ⟨b, mem_powersetCard.mpr ⟨subset_univ _, hb'⟩,
        Fintype.mem_piFinset.mpr fun i => by
          split
          · rename_i hi
            exact hsb <| mem_image_of_mem f (mem_product.mpr ⟨hi, mem_univ _⟩)
          · exact mem_univ _⟩⟩

end TruthMines.Results.DistributedReadoutBarrier
