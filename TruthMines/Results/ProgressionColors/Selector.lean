module

public import TruthMines.Results.ProgressionColors.Orientation

/-!
# An asymmetric selector for bounded score differences

Centering the test by the mean eliminates all the keys used to sort
candidate lists by the average of their input scores. A single uniform
threshold has the same acceptance probability at every input.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors.Selector

open Finset Real Centres
open scoped Classical

variable {p M a b s u d : ℕ}

abbrev Word (p M : ℕ) := Fin p → Fin (M+1)
abbrev Draw (p M : ℕ) := Fin p × Fin (4*p*M)

def total (x : Word p M) := ∑ i, (x i).val

def rev (x : Word p M) : Word p M := fun i => ⟨M - (x i).val, by omega⟩

theorem total_le (x : Word p M) : total x ≤ p*M := by
  simpa [total] using sum_le_sum (s := (univ : Finset (Fin p)))
    (f := fun i => (x i).val) (g := fun _ => M) (fun i _ => Nat.le_of_lt_succ (x i).isLt)

theorem total_rev (x : Word p M) : total (rev x) = p*M - total x := by
  unfold total rev
  rw [sum_tsub_distrib _ (fun i _ => Nat.le_of_lt_succ (x i).isLt)]
  simp

def cut (z : ℕ) (x : Word p M) (i : Fin p) :=
  2*(p*M)+total x - (z+p*(x i).val)

def test (z : ℕ) (x : Word p M) (w : Draw p M) := w.2.val < cut z x w.1

theorem count_test (x : Word p M) (hp : 0 < p) (hM : 0 < M) {z : ℕ} (hz : z ≤ p) :
    #{w | test z x w} = p*(2*(p*M)-z) := by
  have pm : p ≤ p*M := Nat.le_mul_of_pos_right _ hM
  have sub (i : Fin p) : z + p*(x i).val ≤ 2*(p*M)+total x := by
    have := Nat.mul_le_mul_left p (Nat.le_of_lt_succ (x i).isLt)
    omega
  have row (i : Fin p) : (∑ j : Fin (4*p*M), if test z x (i,j) then 1 else 0) = cut z x i := by
    have he : cut z x i < 4*p*M := by
      unfold cut
      rw [mul_assoc]
      have := total_le x
      omega
    let l : Fin (4*p*M) := ⟨cut z x i,he⟩
    rw [sum_boole, Nat.cast_id, show ({j : Fin (4*p*M) | test z x (i,j)} : Finset _) = Iio l by
      ext j; rw [mem_filter, mem_Iio, and_iff_right (mem_univ _)]; rfl, Fin.card_Iio]
  rw [card_filter, Fintype.sum_prod_type, sum_congr rfl (fun i _ => row i)]
  unfold cut
  rw [sum_tsub_distrib _ (fun i _ => sub i), sum_const, sum_add_distrib,
    ← mul_sum, sum_const, card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul]
  change p * (2*(p*M)+total x) - (p*z+p*total x) = _
  rw [mul_add, Nat.add_sub_add_right, Nat.mul_sub]

variable [NeZero p] [NeZero M]

theorem test_pr (x : Word p M) {z : ℕ} (hz : z ≤ p) :
    (uniform (Draw p M)).pr (test z x) = (2*((p:ℝ)*M)-z)/(4*p*M) := by
  have hp := NeZero.pos p
  have hM := NeZero.pos M
  have pm : p ≤ p*M := Nat.le_mul_of_pos_right _ hM
  rw [uniform_pr,count_test x hp hM hz,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  field_simp

theorem half (x : Word p M) : (uniform (Draw p M)).pr (test 0 x) = 1/2 := by
  have hp := NeZero.pos p
  have hM := NeZero.pos M
  rw [test_pr x (Nat.zero_le p)]
  push_cast
  field_simp
  ring

theorem reduced (hd : 32*M*s ≤ d) (x : Word p M) :
    ((uniform (Draw p M)).pr (test p x))^d ≤ (1/2:ℝ)^d * exp (-16*s) := by
  have hp := NeZero.pos p
  have hM := NeZero.pos M
  let μ := uniform (Draw p M)
  have he : μ.pr (test p x) ≤ 1/2 * exp (-(1/(2*(M:ℝ)))) := by
    rw [test_pr x le_rfl]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num))
    field_simp
    ring
  apply (pow_le_pow_left₀ (μ.pr_nonneg _) he d).trans
  rw [mul_pow,←exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have h : (32:ℝ)*M*s ≤ d := by exact_mod_cast hd
  field_simp
  linarith

omit [NeZero p] [NeZero M] in
theorem promote {x y : Word p M} (h : total x + 2*p ≤ total y)
    (w : Draw p M) (he : (y w.1).val ≤ (x w.1).val + 1) (hw : test 0 x w) : test p y w := by
  have := Nat.mul_le_mul_left p he
  rw [mul_add,mul_one] at this
  unfold test cut at *
  omega

/-- Two lists suffice to witness a mean increase of at least two units
with a local increase of at least two units. Neither list depends on the
other input. The mixed term in the error exponent is s*u. -/
theorem select (ha : 32*M*s ≤ a) (hb : 32*M*u ≤ b) (hs : 1 ≤ s) (hu : 1 ≤ u)
    (hc : (((M+1:ℕ)^p:ℕ):ℝ) *
      (exp (-((2:ℝ)^s)) + exp (-((2:ℝ)^u)) + exp (-(s:ℝ)*u)) < 1) :
    ∃ (L : Word p M → Fin a → Fin p) (R : Word p M → Fin b → Fin p),
      ∀ x y, total x + 2*p ≤ total y →
        (∀ i, (y (L x i)).val ≤ (x (L x i)).val + 1) →
        (∀ i, (y (R y i)).val ≤ (x (R y i)).val + 1) → False := by
  have hc' : Fintype.card (Word p M) = (M+1)^p := by simp [Word]
  obtain ⟨l,r,hL,hR,he⟩ := paired_lists (uniform (Draw p M)) (uniform (Draw p M))
    (test 0) (test p) (fun x => test 0 (rev x)) (fun x => test p (rev x))
    half (reduced ha) (fun x => half _) (fun x => reduced hb _) hs hu (by rwa [hc'])
  refine ⟨fun x i => (l x i).1,fun y i => (r y i).1,fun x y h hl hr => he x y ?_ ?_⟩
  · exact fun i => promote h _ (hl i) (hL x i)
  · have hh : total (rev y) + 2*p ≤ total (rev x) := by
      rw [total_rev,total_rev]
      have := total_le y
      omega
    intro i
    apply promote hh _ _ (hR y i)
    specialize hr i
    dsimp only [rev] at *
    omega

end TruthMines.Results.ProgressionColors.Selector
