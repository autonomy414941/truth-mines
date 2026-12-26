module

public import TruthMines.Results.CrossPolytopePacking.Joint

/-!
# Large integer codes forcing short differences

The same finite code is used for translating a packing and for taking
differences of prime exponents. The thresholds for dimension and scale
are independent.
-/

@[expose] public noncomputable section

open Finset Real Filter
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {ι T X : Type} [Fintype ι] [Fintype T] [Fintype X] {d : ℕ} {s : ℝ}

/-- Any family of more than `exp (0.10250 n)` entries in this code
contains a pair at ℓ¹ distance at most `2 * 0.85172 * s * n`. -/
structure Good (s : ℝ) (F : X → ι → ℕ) : Prop where
  inj : Function.Injective F
  bounded : ∀ x i, (F x i : ℝ) ≤ s^2
  many : exp (Fintype.card ι * (log s + 1.99762)) ≤ Fintype.card X
  close : ∀ {α : Type} [Fintype α] (f : α → X),
    exp (0.10250 * Fintype.card ι) < Fintype.card α →
      ∃ x y, x ≠ y ∧
        ∑ i, |(F (f x) i : ℝ) - F (f y) i| ≤ 2 * 0.85172 * s * Fintype.card ι

abbrev Words (s : ℝ) (B : T → ι → Fin d) :=
  Σ x : T, ∀ i, Fin (width s (B x i))

def word (s : ℝ) (B : T → ι → Fin d) (x : Words s B) (i : ι) : ℕ :=
  encode s (B x.1 i) (x.2 i)

omit [Fintype ι] [Fintype T] in
private lemma word_inj (B : T → ι → Fin d) (hi : Function.Injective B) :
    Function.Injective (word s B) := by
  rintro ⟨x, u⟩ ⟨y, v⟩ h
  have he (i : ι) :
      (⟨B x i, u i⟩ : Σ j : Fin d, Fin (width s j)) = ⟨B y i, v i⟩ :=
    encode_injective s (congrFun h i)
  have := hi (funext fun i => (Sigma.mk.inj (he i)).1)
  subst y
  have huv : u = v := funext fun i => eq_of_heq (Sigma.mk.inj (he i)).2
  rw [huv]

variable [NeZero d] (p : Parameters d (Fintype.card ι))
  (B : T → ι → Fin d)
  (hB : ∀ x (f : Fin d → ℝ), (∑ i, f (B x i)) = mass (Fintype.card ι) f)

include p hB in
private lemma many_words
    (hT : exp (Fintype.card ι * (log d - 0.000008)) ≤ Fintype.card T)
    (hw : ∀ j : Fin d, 0 < width s j ∧
      log (breadth j) + (log s - 0.000006) ≤ log (width s j)) :
    exp (Fintype.card ι * (log s + 1.99762)) ≤ Fintype.card (Words s B) := by
  let n : ℝ := Fintype.card ι
  let c := n * (1.997634 - log d) + n * (log s - 0.000006)
  have he (x : T) : exp c ≤ (∏ i, (width s (B x i) : ℝ)) := by
    have hu (i : ι) : (0 : ℝ) < width s (B x i) := by exact_mod_cast (hw (B x i)).1
    rw [← exp_log (prod_pos (fun i _ => hu i)), exp_le_exp, log_prod (fun i _ => (hu i).ne')]
    refine le_trans ?_ (sum_le_sum (fun i _ => (hw (B x i)).2))
    rw [hB x (fun j => log (breadth j) + (log s - 0.000006)), mass_add_const]
    exact add_le_add_left p.entropy _
  calc
    _ = exp (n * (log d - 0.000008)) * exp c := by
      rw [← exp_add]
      congr 1
      unfold c n
      ring
    _ ≤ Fintype.card T * exp c := mul_le_mul_of_nonneg_right hT (exp_pos _).le
    _ = ∑ _x : T, exp c := by simp
    _ ≤ ∑ x : T, ∏ i, (width s (B x i) : ℝ) := sum_le_sum (fun x _ => he x)
    _ = _ := by
      simp only [Words, Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin,
        Nat.cast_sum, Nat.cast_prod]

include p hB in
omit [Fintype T] in
private lemma close_words (hs : 0 < s) {α : Type} [Fintype α] (f : α → Words s B)
    (hc : exp (0.10250 * Fintype.card ι) < Fintype.card α) :
    ∃ x y, x ≠ y ∧ ∑ i, |(word s B (f x) i : ℝ) - word s B (f y) i| ≤
      2 * 0.85172 * s * Fintype.card ι := by
  let A (x : α) := B (f x).1
  obtain ⟨x, y, hxy, h⟩ := large_inner p A (fun x => hB (f x).1) hc
  refine ⟨x, y, hxy, ?_⟩
  refine le_trans (sum_le_sum (s := univ) (fun i _ =>
    encode_dist hs (A x i) (A y i) ((f x).2 i) ((f y).2 i))) ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
    sum_add_distrib, ← mul_sum]
  have h₁ (x : α) : ∑ i, cost (A x i) ≤ Fintype.card ι * (1.000002 : ℝ) :=
    (hB (f x).1 cost).trans_le p.diagonal
  have h₂ (x : α) : ∑ i, breadth (A x i) ≤ Fintype.card ι * (0.000002 : ℝ) :=
    (hB (f x).1 breadth).trans_le p.endpoint
  rw [show 2 * 0.85172 * s * Fintype.card ι = s * (1.70344 * Fintype.card ι) by ring]
  apply mul_le_mul_of_nonneg_left _ hs.le
  unfold gram at h
  linarith only [h, h₁ x, h₁ y, h₂ x, h₂ y, p.dim]

/-- Uniform in scale for all sufficiently large dimensions. -/
theorem codes : ∃ (S : ℝ) (N : ℕ), 0 < S ∧ 0 < N ∧
    ∀ {ι : Type} [Fintype ι], N ≤ Fintype.card ι → ∀ s : ℝ, S ≤ s →
      ∃ (X : Type) (_ : Fintype X) (F : X → ι → ℕ), Good s F := by
  obtain ⟨d, hd, hl⟩ := many_blocks.exists
  let : NeZero d := ⟨by rintro rfl; norm_num at hd⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((parameters hd hl).and
    ((balanced d (show (0 : ℝ) < 0.000008 by norm_num)).and (eventually_gt_atTop 0)))
  obtain ⟨S, hS⟩ := eventually_atTop.1 (widths d)
  refine ⟨S, N, (hS S le_rfl).1, (hN N le_rfl).2.2, ?_⟩
  intro ι _ hn s hs
  obtain ⟨p, hb, _⟩ := hN _ hn
  obtain ⟨T, _, B, hi, hT, hB⟩ := hb (ι := ι) rfl
  obtain ⟨hs', hu, hw⟩ := hS s hs
  refine ⟨Words s B, inferInstance, word s B, word_inj B hi, ?_,
    many_words p B hB hT hw, fun f => close_words p B hB hs' f⟩
  intro x i
  have he := Nat.cast_le (α := ℝ) |>.mpr (encode_le s (B x.1 i) (x.2 i))
  rw [Nat.cast_sum] at he
  exact he.trans hu

end TruthMines.Results.CrossPolytopePacking
