module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Tactic.LinearCombination

/-!
# Finite probability weights and Shannon entropy

All logarithms in the argument are natural. We allow zero masses.
The elementary log-loss comparison below only requires positive
prediction weights on outcomes that actually occur.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

variable {Ω Γ Δ I A B : Type} [Fintype Ω]

namespace Law

def mean (p : Law Ω) (f : Ω → ℝ) : ℝ := ∑ a, p.w a * f a

variable (p : Law Ω)

@[simp] theorem const (c : ℝ) : p.mean (fun _ ↦ c) = c := by
  rw [mean,← sum_mul,p.total,one_mul]

theorem add (f g : Ω → ℝ) :
    p.mean (fun i ↦ f i + g i) = p.mean f + p.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem sub (f g : Ω → ℝ) :
    p.mean (fun i ↦ f i - g i) = p.mean f - p.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem neg (f : Ω → ℝ) : p.mean (fun i ↦ -f i) = -p.mean f := by
  simp [mean]

theorem mul (c : ℝ) (f : Ω → ℝ) :
    p.mean (fun i ↦ c * f i) = c * p.mean f := by
  simp only [mean,mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem rmul (f : Ω → ℝ) (c : ℝ) :
    p.mean (fun i ↦ f i * c) = p.mean f * c := by simp only [mean,sum_mul,mul_assoc]

theorem sum_mean (s : Finset I) (f : Ω → I → ℝ) :
    p.mean (fun a ↦ ∑ i ∈ s, f a i) = ∑ i ∈ s, p.mean (fun a ↦ f a i) := by
  simp only [mean,mul_sum]
  exact sum_comm

theorem mono {f g : Ω → ℝ} (h : ∀ a, 0 < p.w a → f a ≤ g a) : p.mean f ≤ p.mean g := by
  apply sum_le_sum
  intro a _
  rcases (p.nonneg a).eq_or_lt with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h a hp) hp.le

theorem congr {f g : Ω → ℝ} (h : ∀ a, 0 < p.w a → f a = g a) : p.mean f = p.mean g :=
  le_antisymm (p.mono fun a ha ↦ (h a ha).le) (p.mono fun a ha ↦ (h a ha).ge)

theorem mean_nonneg {f : Ω → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ p.mean f :=
  sum_nonneg fun a _ ↦ mul_nonneg (p.nonneg _) (h a)

theorem mean_le {f : Ω → ℝ} {c : ℝ} (h : ∀ a, 0 < p.w a → f a ≤ c) : p.mean f ≤ c :=
  (p.mono (g := fun _ ↦ c) h).trans_eq (p.const c)

theorem le_mean {f : Ω → ℝ} {c : ℝ} (h : ∀ a, 0 < p.w a → c ≤ f a) : c ≤ p.mean f :=
  (p.const c).symm.trans_le (p.mono h)

def entropy : ℝ := p.mean (fun i ↦ -log (p.w i))

/-- The expected negative log likelihood of any subprobability
upper bounds entropy. -/
theorem gibbs (q : Ω → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i ≤ 1)
    (hp : ∀ i, 0 < p.w i → 0 < q i) :
    p.entropy ≤ p.mean (fun i ↦ -log (q i)) := by
  have h (i : Ω) : p.w i * -log (p.w i) - p.w i * -log (q i) ≤ q i - p.w i := by
    rcases (p.nonneg i).eq_or_lt with hz | hi
    · simpa [← hz] using hq i
    have hh := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos (hp i hi) hi)) hi.le
    rw [log_div (hp i hi).ne' hi.ne', sub_mul,sub_mul,div_mul_cancel₀ _ hi.ne'] at hh
    linarith
  have hh := sum_le_sum (s := univ) (fun i _ ↦ h i)
  rw [sum_sub_distrib,sum_sub_distrib,p.total] at hh
  unfold entropy mean
  linarith

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  w _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [nsmul_eq_mul,Fintype.card_ne_zero]

theorem entropy_uniform [Nonempty Ω] :
    (uniform Ω).entropy = log (Fintype.card Ω) := by
  unfold entropy
  change (uniform Ω).mean (fun _ ↦ -log (Fintype.card Ω : ℝ)⁻¹) = _
  simp

end Law

end TruthMines.Sandglass
