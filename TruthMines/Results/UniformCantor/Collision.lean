module

public import TruthMines.Results.UniformCantor.Counting

/-!
# A nontrivial integer collision in all rows
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UniformCantor

open scoped Classical
open Finset

open Real

variable {ι : Type*} [Fintype ι] {q s : ℕ} {B : ℝ} {a : ℕ → ι → ℝ} {T : Finset ℕ}

private theorem positive {u : ι → ℝ} {x y : Words ι q} (h : letter u x ≠ letter u y) :
    0 < weight univ u := by
  by_contra! hle
  have he (i : ι) : u i = 0 := by
    have hh : u i ^ 2 ≤ 0 :=
      (single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hle
    nlinarith
  exact h (by simp [letter,lin,he])

private theorem finite_test
    (h : ∀ x y : Words ι q, x ≠ y → ∃ n, letter (a n) x ≠ letter (a n) y) :
    ∃ U : Finset ℕ, (∀ n ∈ U, 0 < weight univ (a n)) ∧
      Function.Injective (fun (x : Words ι q) (n : U) => letter (a n) x) := by
  have ex (p : Words ι q × Words ι q) :
      ∃ n, p.1 ≠ p.2 → letter (a n) p.1 ≠ letter (a n) p.2 := by
    by_cases he : p.1 = p.2
    · exact ⟨0,fun h => (h he).elim⟩
    obtain ⟨n,hn⟩ := h p.1 p.2 he
    exact ⟨n,fun _ => hn⟩
  choose v hv using ex
  let U := (univ.image v).filter fun n => 0 < weight univ (a n)
  refine ⟨U,fun n hn => (mem_filter.mp hn).2,?_⟩
  intro x y he
  by_contra ne
  have hh := hv (x,y) ne
  exact hh (congrFun he ⟨v (x,y),mem_filter.mpr
    ⟨mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩,positive hh⟩⟩)

private theorem entropy (hq : 1 ≤ q)
    (ht : ∀ n ∉ T, weight univ (a n) ≤ threshold q)
    (hw : Bounded (fun n => weight univ (a n)) (s * B))
    (h : ∀ x y : Words ι q, x ≠ y → ∃ n, letter (a n) x ≠ letter (a n) y) :
    log (Fintype.card (Words ι q)) ≤ 9 * (s:ℝ) * B + T.card * (log q + 3) := by
  let : Nonempty (Words ι q) := ⟨fun _ => Sum.inl ⟨0,hq⟩⟩
  obtain ⟨U,hu,hi⟩ := finite_test h
  let b (n : ℕ) := 9 * weight univ (a n) + if n ∈ T then log q + 3 else 0
  have hh := count _ hi (fun n => b n) (fun n => by
    by_cases h : n.val ∈ T <;>
      simpa [b,h] using row hq (a n) (hu n n.property) (n.val ∈ T) (ht n))
  rw [← sum_subtype U (fun _ => Iff.rfl) b] at hh
  refine hh.trans ?_
  unfold b
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
  have hc : #(U.filter (· ∈ T)) ≤ #T := card_le_card fun _ h => (mem_filter.mp h).2
  exact add_le_add (mul_le_mul_of_nonneg_left (hw U) (by norm_num))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (by have := log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ q); linarith))

theorem collision (hs : 0 < s) (hi : Fintype.card ι = 2*s)
    (hq : 1 ≤ q) (hl : 18*B + 9 < log q)
    (hc : 2 * #T ≤ 3 * s) (ht : ∀ n ∉ T, weight univ (a n) ≤ threshold q)
    (hw : Bounded (fun n => weight univ (a n)) (s * B)) :
    ∃ x y : Words ι q, x ≠ y ∧
      ∀ n, |lin univ (a n) x - lin univ (a n) y| < 1 := by
  by_contra! h
  have he := entropy hq ht hw (by
    intro x y ne
    obtain ⟨n,hn⟩ := h x y ne
    exact ⟨n,fun hh => hn.not_gt (round_close hh)⟩)
  unfold Words Digit at he
  rw [Fintype.card_fun,Fintype.card_sum,Fintype.card_fin,hi,Nat.cast_pow,
    log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hlo := log_le_log hp (show (q:ℝ) ≤ q + (q:ℝ) by linarith)
  have hc' : 2 * (T.card:ℝ) ≤ 3 * (s:ℝ) := by exact_mod_cast hc
  have hz : (0:ℝ) < s := by exact_mod_cast hs
  have hpos : 0 ≤ log q + 3 := by
    have := log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ q)
    linarith
  linarith only [he,mul_le_mul_of_nonneg_right hc' hpos,mul_le_mul_of_nonneg_left hlo hz.le,
    mul_lt_mul_of_pos_left hl hz]

end TruthMines.Results.UniformCantor
