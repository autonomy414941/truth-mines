module

public import TruthMines.Results.BlackwellShannon.Moments
public import Mathlib.Analysis.MeanInequalities

/-!
# Variable-order path moments

Perfect decoding bounds the two k-th moments by the numbers
of messages on the respective sides. Hölder gives the upper
bound on the overlap used in the converse.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.History
variable {k : ℕ}

private theorem holder {I : Type} (s : Finset I) (hk : 1 < k)
    {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ s, (f i)^(k-1) * g i)^k ≤ (∑ i ∈ s, g i^k) * (∑ i ∈ s, f i^k)^(k-1) := by
  let q := (k:ℝ)/(k-1)
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hn := sub_pos.mpr hk'
  have hp : (0:ℝ) < k := by linarith
  have hq : (k:ℝ).HolderConjugate q := by
    refine holderConjugate_iff.mpr ⟨hk',?_⟩
    unfold q
    field_simp
    ring
  have hu := Real.inner_le_Lp_mul_Lq_of_nonneg s hq (fun i _ ↦ hg i)
    (fun i _ ↦ pow_nonneg (hf i) (k-1))
  have he (i : I) : (f i ^ (k-1))^q = f i ^ k := by
    rw [← rpow_natCast_mul (hf i),Nat.cast_sub hk.le,Nat.cast_one]
    rw [show ((k:ℝ)-1)*q = k by unfold q; field_simp,rpow_natCast]
  simp only [he,rpow_natCast,mul_comm (g _)] at hu
  have h₀ : 0 ≤ ∑ i ∈ s, g i^k := sum_nonneg fun i _ ↦ pow_nonneg (hg i) _
  have h₁ : 0 ≤ ∑ i ∈ s, f i^k := sum_nonneg fun i _ ↦ pow_nonneg (hf i) _
  refine (pow_le_pow_left₀ (sum_nonneg fun i _ ↦
    mul_nonneg (pow_nonneg (hf i) _) (hg i)) hu k).trans_eq ?_
  rw [mul_pow,one_div,rpow_inv_natCast_pow h₀ (by omega),← rpow_mul_natCast h₁]
  rw [show 1/q*k = ↑(k-1 : ℕ) by
    rw [Nat.cast_sub hk.le,Nat.cast_one]
    unfold q
    field_simp,rpow_natCast]

variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}
variable {f : A → B → B} {g : A → B → A}

private theorem total {L : A → B → ℝ} (h : Moments.Funded k f L) (he : ∀ a b, f a b = b) :
    (∑ a, ∑ b, (L a b)^k) ≤ (Fintype.card A : ℝ) := by
  simpa using sum_le_sum (s := univ) (fun a _ ↦ h.2 a univ (fun _ _ ↦ he _ _))

theorem overlap_bound (rule : Moments.Rule k) (hk : 1 < k)
    (talk : Talk n f g) (he : ∀ a b, f a b = b ∧ g a b = a) :
    ((Fintype.card A : ℝ) * ((Fintype.card B : ℝ)^rule.exponent * rule.base^n))^k ≤
      (Fintype.card B:ℝ) * (Fintype.card A:ℝ)^(k-1) := by
  obtain ⟨L,R,hl,hr,ho⟩ := Moments.paths rule talk (fun _ ↦ ())
  have hh := sum_le_sum (s := univ) (fun a _ ↦ ho a () (fun b _ ↦ (he a b).1))
  simp [group,nsmul_eq_mul] at hh
  have hc := holder (univ : Finset (A × B)) hk (f := fun p ↦ L p.1 p.2)
    (g := fun p ↦ R p.2 p.1) (fun _ ↦ hl.1 _ _) (fun _ ↦ hr.1 _ _)
  simp only [Fintype.sum_prod_type] at hc
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
    (mul_nonneg (rpow_nonneg (Nat.cast_nonneg (Fintype.card B)) rule.exponent) (pow_nonneg rule.nonneg n))
  refine (pow_le_pow_left₀ hn hh k).trans (hc.trans ?_)
  have ha := total hl (fun a b ↦ (he a b).1)
  have hb := total hr (fun b a ↦ (he a b).2)
  rw [sum_comm] at hb
  have hL : 0 ≤ ∑ a, ∑ b, (L a b)^k :=
    sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ pow_nonneg (hl.1 a b) _
  exact mul_le_mul hb (pow_le_pow_left₀ hL ha _) (pow_nonneg hL _) (Nat.cast_nonneg _)


end TruthMines.BMC.Pulse
