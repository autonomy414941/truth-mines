module

public import TruthMines.Results.CapacityLift.Payload
public import TruthMines.Results.CapacityLift.Gain

/-! Sum over all label patterns. Each incomplete block costs at most
a factor equal to the full inner-code size for its label. -/

@[expose] public noncomputable section

open scoped Classical
open Finset SimpleGraph
namespace TruthMines.Results.CapacityLift

variable {A J V : Type} [Fintype A] [Fintype J] {d : ℕ} [NeZero d]
    {U : A → Type} [∀ a, Fintype (U a)] {t : A → ℝ}

theorem weight_factor (s : J → A) :
    (∏ j, t (s j)) = ∏ a, t a ^ count s a := by
  rw [← Fintype.prod_fiberwise s (fun j => t (s j))]
  apply prod_congr rfl
  intro a _
  have h (i : {j // s j = a}) : t (s i) = t a := congrArg _ i.property
  simp only [h,prod_const,card_univ,count]

theorem payload_size (ht : ∀ a, 1 ≤ t a) (hc : ∀ a, (Fintype.card (U a) : ℝ) = t a ^ d)
    (s : J → A) :
    (∏ j, t (s j)) ≤ (∏ a, (Fintype.card (U a) : ℝ)) * Fintype.card (Payload U d s) := by
  rw [weight_factor, Fintype.card_pi, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun a _ => pow_nonneg (zero_le_one.trans (ht a)) _) ?_
  intro a _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hc, ← pow_mul, ← pow_add]
  have h := Nat.div_add_mod (count s a) d
  have r := Nat.mod_lt (count s a) (Nat.pos_of_ne_zero (NeZero.ne d))
  apply pow_le_pow_right₀ (ht a)
  omega

theorem message_size (J : Type) [Fintype J] (ht : ∀ a, 1 ≤ t a)
    (hc : ∀ a, (Fintype.card (U a) : ℝ) = t a ^ d) :
    (∑ a, t a)^Fintype.card J ≤ (∏ a, (Fintype.card (U a) : ℝ)) *
      Fintype.card (Message U d J) := by
  have h := Fintype.prod_sum (fun (_ : J) (a : A) => t a)
  rw [prod_const,card_univ] at h
  rw [h,Fintype.card_sigma,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun s _ => payload_size ht hc s

variable [∀ a, Nonempty (U a)] {label : V → A} {G : SimpleGraph V}

theorem pack_result (J : Type) [Fintype J] [Nonempty J]
    (sep : Separates G label) (ht : ∀ a, 1 ≤ t a)
    (hc : ∀ a, (Fintype.card (U a) : ℝ) = t a ^ d)
    (C : ∀ a, U a → Fin d → V) (labels : ∀ a u k, label (C a u k) = a)
    (code : ∀ a, IsCode G (C a)) (b : ℝ)
    (lt : (∏ a, (Fintype.card (U a) : ℝ)) * b ^ Fintype.card J <
      (∑ a, t a)^Fintype.card J) :
    ∃ (I K : Type) (_ : Fintype I) (_ : Fintype K) (_ : Nonempty K)
      (w : I → K → V) (P : Plan A K d),
      IsCode G w ∧ Local G label w P ∧ b ^ Fintype.card K < Fintype.card I := by
  have pl : 0 < ∏ a, (Fintype.card (U a) : ℝ) :=
    prod_pos fun a _ => Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨Message U d J,J,inferInstance,inferInstance,inferInstance,
    encode C,pack A _ d,encode_code sep labels code,encode_local labels code,?_⟩
  exact (mul_lt_mul_iff_right₀ pl).mp (lt.trans_le (message_size J ht hc))

theorem join_approaches (sep : Separates G label) (ht : ∀ a, 1 ≤ t a)
    (hc : ∀ a, (Fintype.card (U a) : ℝ) = t a ^ d)
    (C : ∀ a, U a → Fin d → V) (labels : ∀ a u k, label (C a u k) = a)
    (code : ∀ a, IsCode G (C a)) : Approaches G label d (∑ a, t a) := by
  intro b hb hbt
  let L : ℝ := ∏ a, (Fintype.card (U a) : ℝ)
  have gt := (one_lt_div hb).mpr hbt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt L gt
  have hn' := hn.trans_le (pow_le_pow_right₀ gt.le (Nat.le_succ n))
  rw [div_pow, lt_div_iff₀ (pow_pos hb _)] at hn'
  refine pack_result (Fin (n+1)) sep ht hc C labels code b ?_
  rw [Fintype.card_fin]
  exact hn'

end TruthMines.Results.CapacityLift
