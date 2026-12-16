module

public import TruthMines.Sandglass.Certificate
public import TruthMines.Sandglass.Linear

/-!
# An upper bound for recovering pairs

On every finite ground set the product of the sizes of two recovering
families is at most 2.209 raised to the size of the ground set.
The integer version has no rounding or asymptotic loss.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

namespace Scaled

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {X : Side I A} {Y : Side I B} (h : Scaled X Y)

theorem bill_bound (i : I) : h.bill i ≤ log 2.209 := by
  have hg := global_linear (h.diff_nonneg i) (h.diff_le i)
    (h.flip.diff_nonneg i) (h.flip.diff_le i) (h.masked_nonneg i) (h.masked_le i)
    (Law.absent_nonneg ..) (Law.absent_nonneg ..) (h.imbalance i) (h.marginal_sum i)
  have hl := h.slice_le (f := fun a b ↦ localCost a b + localCost b a +
      0.090619*((1-a)*b + (1-b)*a) + 0.578565*(odds*a*b))
    (g := fun a b ↦ 0.092649 * (1+odds*a*b)) i local_bound
  rw [slice_add,slice_add,slice_mul,slice_mul,slice_mul,slice_add,slice_add,
    ← h.masked_eq,h.slice_norm] at hl
  rw [bill,diff,diff,h.slice_flip,slice_add,Side.marginal,Side.marginal]
  rw [diff,diff,h.slice_flip] at hg
  linarith only [hg,hl,growth_lower]

include h in
theorem log_bound (hx : Recovers X Y) (hy : Recovers Y X) :
    log (Fintype.card A) + log (Fintype.card B) ≤ Fintype.card I * log 2.209 := by
  exact (h.aggregate hx hy).trans ((sum_le_sum (s := univ) (fun i _ ↦ h.bill_bound i)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

end Scaled

variable {I : Type} [Fintype I]

/-- Over all pairs from the two families, each directed difference
determines the member of the family on its left. -/
def Recovering (A B : Finset (Finset I)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B,
    (a \ b = a' \ b' → a = a') ∧ (b \ a = b' \ a' → b = b')

/-- Transfer a uniform log estimate for scaled families to a cardinality bound. -/
theorem Recovering.of_scaled {A B : Finset (Finset I)} (h : Recovering A B)
    {d : ℝ} (hd : 0 < d)
    (bound : ∀ [Nonempty ↥A] [Nonempty ↥B] {X : Side I ↥A} {Y : Side I ↥B},
      Scaled X Y → Recovers X Y → Recovers Y X →
      log (Fintype.card ↥A) + log (Fintype.card ↥B) ≤ Fintype.card I * log d) :
    (A.card : ℝ) * B.card ≤ d ^ Fintype.card I := by
  rcases A.eq_empty_or_nonempty with he|ha
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  rcases B.eq_empty_or_nonempty with he|hb
  · rw [he,card_empty,Nat.cast_zero,mul_zero]
    positivity
  let : Nonempty ↥A := ha.to_subtype
  let : Nonempty ↥B := hb.to_subtype
  obtain ⟨X,Y,hx,hy,hs⟩ :=
    scale_families (fun a : ↥A ↦ (a.val : Finset I)) (fun b : ↥B ↦ b.val)
  have h₁ : Recovers X Y := by
    rw [Recovers,hx,hy]
    exact fun a b a' b' e ↦ Subtype.ext ((h _ a.property _ b.property _
      a'.property _ b'.property).1 e)
  have h₂ : Recovers Y X := by
    rw [Recovers,hx,hy]
    exact fun b a b' a' e ↦ Subtype.ext ((h _ a.property _ b.property _
      a'.property _ b'.property).2 e)
  have hh := bound hs h₁ h₂
  rw [Fintype.card_coe,Fintype.card_coe] at hh
  have hA := Nat.cast_pos (α := ℝ) |>.mpr ha.card_pos
  have hB := Nat.cast_pos (α := ℝ) |>.mpr hb.card_pos
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul hA.ne' hB.ne',log_pow]
  exact hh

theorem recovering_pair_bound {A B : Finset (Finset I)} (h : Recovering A B) :
    (A.card : ℝ) * B.card ≤ (2.209 : ℝ) ^ Fintype.card I :=
  h.of_scaled (by norm_num) (fun hs ↦ hs.log_bound)

/-- The same bound cleared of denominators, on the standard n-element set. -/
theorem recovering_pair_bound_nat {n : ℕ} {A B : Finset (Finset (Fin n))} (h : Recovering A B) :
    A.card * B.card * 1000^n ≤ 2209^n := by
  have hh := recovering_pair_bound h
  rw [Fintype.card_fin,show (2.209 : ℝ) = 2209 / 1000 by norm_num,div_pow,
    le_div_iff₀ (by positivity)] at hh
  exact_mod_cast hh

end TruthMines.Sandglass
