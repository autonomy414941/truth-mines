module

public import TruthMines.Results.WalshLower.Disjoint

/-!
# Flatness, mean square and degree of the ternary building block
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.WalshLower

open Finset Real
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Data used by the selector and correction steps. -/
structure Seed (f : (ι → Bool) → ℝ) (d : ℕ) (A B : ℝ) : Prop where
  bounded : ∀ x, |f x| ≤ 1
  centered : coeff f (fun _ => false) = 0
  degree : Degree f d
  flat : ∀ a, |coeff f a| ≤ A
  mass : energy f = B

/-- The ambient finite type can change when combining seeds. -/
inductive Attain (n d : ℕ) (A B : ℝ) : Prop where
  | mk {I : Type} [Fintype I] [DecidableEq I] {f : (I → Bool) → ℝ}
      (size : Fintype.card I = n) (data : Seed f d A B)

private theorem from_expansion {K : Type} (s : Finset K)
    (a : K → ι → Bool) (c : K → ℝ) (f : (ι → Bool) → ℝ)
    (hf : ∀ x, f x = ∑ i ∈ s, c i * chi (a i) x) (t : ι → Bool) :
    coeff f t = ∑ i ∈ s, if a i = t then c i else 0 := by
  simp only [coeff, hf, sum_mul, mul_assoc]
  rw [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_expect, orthogonal]
  split <;> ring

private theorem seed_of_expansion {K : Type} (s : Finset K)
    (a : K → ι → Bool) (c : K → ℝ) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x = ∑ i ∈ s, c i * chi (a i) x)
    (hb : ∀ x, |f x| ≤ 1) (hi : Set.InjOn a s)
    (hne : ∀ i ∈ s, a i ≠ fun _ => false) {d : ℕ}
    (hd : ∀ i ∈ s, wt (a i) ≤ d) {A : ℝ} (hp : 0 ≤ A)
    (hc : ∀ i ∈ s, |c i| = A) :
    Seed f d A (s.card * A^2) := by
  have he (t : ι → Bool) := from_expansion s a c f hf t
  have him (i : K) (h : i ∈ s) : coeff f (a i) = c i := by
    rw [he, sum_eq_single_of_mem i h]
    · simp
    intro j hj hu
    exact ite_eq_right (fun he => hu (hi hj h he))
  have hz (t : ι → Bool) (h : t ∉ s.image a) : coeff f t = 0 := by
    rw [he]
    exact sum_eq_zero fun i hi => ite_eq_right fun e => h (mem_image.mpr ⟨i,hi,e⟩)
  refine ⟨hb, hz _ ?_, ?_, ?_, ?_⟩
  · intro hm
    obtain ⟨i,h,e⟩ := mem_image.mp hm
    exact hne _ h e
  · intro t h
    apply hz
    intro hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact (hd i hi).not_gt h
  · intro t
    by_cases h : t ∈ s.image a
    · obtain ⟨i,hmem,rfl⟩ := mem_image.mp h
      rw [him i hmem, hc i hmem]
    · rw [hz t h, abs_zero]; exact hp
  · rw [← parseval, ← sum_subset (subset_univ (s.image a)) (fun t _ hn => by
      rw [hz t hn]; norm_num), sum_image hi]
    calc
      _ = ∑ _i ∈ s, A^2 := sum_congr rfl fun i h => by rw [him i h, ← sq_abs, hc i h]
      _ = _ := by simp

theorem ternary (r : ℕ) [NeZero r] :
    Attain (3*r) r (1/2^r) (1-1/2^r) := by
  let s := proper r ×ˢ (univ : Finset (Word r))
  let a (p : Word r × Word r) := siteMask p.1 p.2
  let c (p : Word r × Word r) := phase p.1 p.2 / 2^r
  have he (x : Site r → Bool) : cycleSum r x = ∑ i ∈ s, c i * chi (a i) x := by
    unfold cycleSum s
    rw [sum_product]
    exact sum_congr rfl fun i _ => block_expand i x
  have hi : Set.InjOn a s := by
    intro i h j _ hm
    exact Prod.ext (siteMask_inj (mem_product.mp h).1 hm).1
      (siteMask_inj (mem_product.mp h).1 hm).2
  have hh := seed_of_expansion s a c he cycleSum_bounded hi
    (fun p h => siteMask_ne (mem_product.mp h).1 _)
    (d := r) (fun p _ => siteMask_wt _ _) (A := 1/2^r) (by positivity)
    (fun i _ => by simp [c, abs_div])
  have hs : (s.card:ℝ) * (1/2^r)^2 = 1 - 1/2^r := by
    have hu : 1 ≤ (2:ℕ)^r := Nat.one_le_pow r 2 (by decide)
    simp only [s, card_product, proper, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_sub hu, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    field_simp
  rw [hs] at hh
  exact .mk (by simp [Site, mul_comm]) hh

end TruthMines.Results.WalshLower
