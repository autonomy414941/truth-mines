module

public import TruthMines.Core.InformationTheory.BinaryAdder

/-!
# Independent finite laws and information variance

The native finite Law construction of iid words, with exact expectation
splitting, entropy additivity and additivity of the centered information
variance, shared by the existing Sidon noise and Bernoulli word arguments.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.InformationTheory.Law

open Finset Function Real
open scoped Classical

variable {Z : Type} [Fintype Z] {n : ℕ}

/-- Centered log probability, the negative of centered self-information. -/
def fluct (p : Law Z) (z : Z) := log (p.w z) + p.entropy

/-- Information variance (varentropy) in nats squared. -/
def variance (p : Law Z) := p.mean (fun z ↦ fluct p z ^ 2)

theorem fluct_mean (p : Law Z) : p.mean (fluct p) = 0 := by
  unfold fluct
  rw [Law.add, Law.const, Law.entropy, Law.neg, add_neg_cancel]

def iid (p : Law Z) (n : ℕ) : Law (Fin n → Z) where
  w z := ∏ i, p.w (z i)
  nonneg z := prod_nonneg fun _ _ ↦ p.nonneg _
  total := by
    rw [← Fintype.prod_sum (fun _ : Fin n ↦ p.w)]
    simp [p.total]

theorem iid_pos {p : Law Z} (hp : ∀ z, 0 < p.w z) (x : Fin n → Z) :
    0 < (iid p n).w x := by
  simp only [iid]
  exact prod_pos fun _ _ ↦ hp _

theorem iid_cons (p : Law Z) (b : Z) (x : Fin n → Z) :
    (iid p (n+1)).w (Fin.cons b x) = p.w b * (iid p n).w x := by
  simp [iid, Fin.prod_univ_succ]

theorem iid_step (p : Law Z) (f : (Fin (n+1) → Z) → ℝ) :
    (iid p (n+1)).mean f = p.mean (fun b ↦ (iid p n).mean (fun x ↦ f (Fin.cons b x))) := by
  rw [Law.mean, Core.InformationTheory.BinaryAdder.sum_cons]
  simp only [Law.mean, iid_cons, mul_sum, mul_assoc]

theorem iid_sum (p : Law Z) (f : Fin n → Z → ℝ) :
    (iid p n).mean (fun x ↦ ∑ i, f i (x i)) = ∑ i, p.mean (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iid_step, Fin.sum_univ_succ]
    have he (b : Z) : (iid p n).mean (fun x ↦ ∑ i, f i ((Fin.cons b x : Fin (n+1) → Z) i)) =
        f 0 b + ∑ i : Fin n, p.mean (f i.succ) := by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [Law.add, Law.const, ih (fun i ↦ f i.succ)]
    simp only [he]
    rw [Law.add, Law.const]

variable {p : Law Z}

theorem iid_entropy (hp : ∀ z, 0 < p.w z) (n : ℕ) :
    (iid p n).entropy = n * p.entropy := by
  have he (x : Fin n → Z) : -log ((iid p n).w x) = ∑ i, -log (p.w (x i)) := by
    simp only [iid, log_prod (fun i _ ↦ (hp (x i)).ne'), sum_neg_distrib]
  rw [Law.entropy]
  simp only [he]
  rw [iid_sum p (fun _ : Fin n ↦ fun z ↦ -log (p.w z)), sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem fluct_cons (hp : ∀ z, 0 < p.w z) (b : Z) (x : Fin n → Z) :
    fluct (iid p (n+1)) (Fin.cons b x) = fluct p b + fluct (iid p n) x := by
  rw [fluct, iid_cons, log_mul (hp _).ne' (iid_pos hp x).ne', iid_entropy hp, fluct, fluct,
    iid_entropy hp]
  push_cast
  ring

theorem iid_variance (hp : ∀ z, 0 < p.w z) (n : ℕ) :
    variance (iid p n) = n * variance p := by
  induction n with
  | zero => simp [variance, fluct, Law.entropy, iid, Law.mean]
  | succ n ih =>
    have he (b : Z) : (iid p n).mean (fun x ↦ fluct (iid p (n+1)) (Fin.cons b x) ^ 2) =
        fluct p b ^ 2 + variance (iid p n) := by
      simp only [fluct_cons hp, add_sq]
      rw [Law.add, Law.add, Law.const, Law.mul, fluct_mean, mul_zero, add_zero]
      rfl
    rw [variance, iid_step]
    simp only [he]
    rw [Law.add, Law.const, ih]
    change variance p + n * variance p = _
    push_cast
    ring

end TruthMines.Core.InformationTheory.Law
