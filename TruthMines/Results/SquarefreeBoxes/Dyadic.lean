module

public import TruthMines.Results.SquarefreeBoxes.Shortening

/-! # Summing the changes independently of the aspect ratio -/

@[expose] public section

open Finset Real
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α] [DecidableEq α] {g : (α → ℕ) → ℝ} {C ε : ℝ}

lemma dyadic (h : ∀ i, LineBound g i ε C) (hC : 0 < C) {B : ℝ}
    (hb : B * (1 - (2 : ℝ)^(ε-1/2)) = Fintype.card α * (2*C) * (2 : ℝ)^(ε-1/2))
    {S : ℕ} (hs : 0 < S) (k : ℕ) (A : α → ℕ) (hl : ∀ i, S ≤ A i)
    (hu : ∀ i, A i ≤ 2^k*S) :
    |avg g A - avg g (fun _ => S)| ≤
      B * ((S : ℝ)^(ε-1/2) - ((2^k*S : ℕ) : ℝ)^(ε-1/2)) := by
  induction k generalizing A with
  | zero =>
    simp only [pow_zero, one_mul] at hu ⊢
    rw [show A = fun _ => S from funext (fun i => (hu i).antisymm (hl i)),
      sub_self, abs_zero, sub_self, mul_zero]
  | succ k ih =>
    let H := 2^k*S
    have hh : 0 < H := by unfold H; positivity
    rw [show 2^(k+1)*S = 2*H by unfold H; ring] at hu ⊢
    let A' := fun i => min (A i) H
    have h₀ : S ≤ H := Nat.le_mul_of_pos_left _ (by positivity)
    have h₁ := halve h hC hh hu
    have h₂ := ih A' (fun i => le_min (hl i) h₀) (fun _ => min_le_right _ _)
    refine (abs_sub_le _ (avg g A') _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [Nat.cast_mul (α := ℝ) 2 H, Nat.cast_ofNat, mul_rpow (by norm_num) (by positivity)]
    change _ + B * (_ - (H : ℝ)^(ε-1/2)) ≤ _
    linarith only [congrArg (fun y : ℝ => y * (H : ℝ)^(ε-1/2)) hb]

theorem aspect [Nonempty α] (h : ∀ i, LineBound g i ε C) (hC : 0 < C) (he : ε < 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ S : ℕ, 0 < S → ∀ A : α → ℕ, (∀ i, S ≤ A i) →
      |avg g A - avg g (fun _ => S)| ≤ B * (S : ℝ)^(ε-1/2) := by
  have hp := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (show (1 : ℝ) < 2 by norm_num)
    (sub_neg.mpr he))
  let B := Fintype.card α * (2*C) * (2 : ℝ)^(ε-1/2) / (1 - (2 : ℝ)^(ε-1/2))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro S hs A hl
  let k := univ.sup A
  have hu (i : α) : A i ≤ 2^k*S :=
    (le_sup (mem_univ i) : A i ≤ k).trans
      (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hs))
  exact (dyadic h hC (div_mul_cancel₀ _ hp.ne') hs k A hl hu).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hB.le)

end SquarefreeBoxes
