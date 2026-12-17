module

public import TruthMines.SidonNoise.Join

/-!
# Sidon codes over an integer alphabet and additive shifts
-/

@[expose] public section

noncomputable section

namespace TruthMines.SidonNoise

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory

abbrev Word (q n : ℕ) := Fin n → Fin q

variable {q n L : ℕ} {Z : Type}

/-- Ordinary coordinate sums determine the unordered pair, including
pairs with equal members. -/
def Sidon (C : Finset (Word q n)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C,
    (∀ i, (a i).val + (b i).val = (c i).val + (d i).val) →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

structure Shifts (q L : ℕ) (Z : Type) where
  step : Z → ℕ
  inj : Injective step
  bound : ∀ x : Fin q, ∀ z, x.val + step z < L

def output (s : Shifts q L Z) (z : Fin n → Z) (a : Word q n) :
    Word L n := fun i ↦ ⟨(a i).val + s.step (z i), s.bound _ _⟩

theorem Sidon.sparse {C : Finset (Word q n)} (hc : Sidon C) {Y : Type}
    (f : Z → C → Y) (step : Z → Fin n → ℕ) (hinj : Injective step)
    (match_sum : ∀ {z w a b}, f z a = f w b →
      ∀ i, (a.val i).val + step z i = (b.val i).val + step w i) :
    Sparse f := by
  constructor
  · intro z a b h
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact Nat.add_right_cancel (match_sum h i)
  · intro z w hz a b c d h1 h2
    have e1 := match_sum h1
    have e2 := match_sum h2
    have he (i) : (a.val i).val + (d.val i).val = (c.val i).val + (b.val i).val := by
      have := e1 i
      have := e2 i
      omega
    rcases hc a a.property d d.property c c.property b b.property he with h|h
    · exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2.symm)
    · apply False.elim
      apply hz
      apply hinj
      funext i
      have h' := e1 i
      rw [h.1] at h'
      exact Nat.add_left_cancel h'

variable [Fintype Z]

/-- An unnormalized output weight with nonnegative expected log score for
every translated noise law. Its total upper-bounds the effective number
of output letters. -/
structure Budget (s : Shifts q L Z) (p : Law Z) (u : ℕ → ℝ) (U : ℝ) : Prop where
  positive : ∀ y, 0 < u y
  total : ∑ y ∈ range L, u y ≤ U
  pos : 0 < U
  score : ∀ x : Fin q, 0 ≤ p.mean (fun z ↦ log (u (x.val + s.step z)))

variable {s : Shifts q L Z} {p : Law Z} {u : ℕ → ℝ} {U : ℝ}

def density (L n : ℕ) (u : ℕ → ℝ) (U : ℝ) (y : Word L n) : ℝ :=
  (∏ i, u (y i).val) / U^n

theorem Budget.density_pos (h : Budget s p u U) (y : Word L n) :
    0 < density L n u U y :=
  div_pos (prod_pos fun _ _ ↦ h.positive _) (pow_pos h.pos _)

theorem Budget.density_sum (h : Budget s p u U) (n : ℕ) :
    ∑ y, density L n u U y ≤ 1 := by
    have hp := h.pos
    have hl : ∑ y : Fin L, u y.val ≤ U := by
      rw [Fin.sum_univ_eq_sum_range u]
      exact h.total
    unfold density
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← Fintype.prod_sum (fun _ : Fin n ↦ fun y : Fin L ↦ u y.val),
      prod_const, card_univ, Fintype.card_fin, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ (h.positive _).le) hl _

theorem Budget.word_score (h : Budget s p u U) (a : Word q n) :
    (iid p n).mean (fun z ↦ -log (density L n u U (output s z a))) ≤ n * log U := by
  have hp := h.pos
  have he (z : Fin n → Z) : -log (density L n u U (output s z a)) =
      n * log U - ∑ i, log (u ((a i).val + s.step (z i))) := by
    unfold density
    rw [log_div (prod_pos fun i _ ↦ h.positive _).ne'
      (by positivity), log_prod (fun i _ ↦ (h.positive _).ne'), log_pow, neg_sub]
    rfl
  simp only [he]
  rw [Law.sub, Law.const, iid_sum p (fun i z ↦ log (u ((a i).val + s.step z)))]
  exact sub_le_self _ (sum_nonneg fun _ _ ↦ h.score _)

end TruthMines.SidonNoise
