-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Spectral

/-!
# Quantitative spectral tails for layered positive tests

The parameter w bounds the size of a yes-certificate for each intermediate
gate. There are at most M outputs per layer. The final gate requires
certificates for both answers. The input substitution may use any collection
of two-sided tests with certificate size at most k.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Switch
open Finset Walsh
noncomputable section

inductive Shallow (w M : ℕ) : {U : Type} → ℕ → (Cube U → Bool) → Prop
  | out {U : Type} {n : ℕ} {g : Cube U → Bool}
      (hg : FullQuery w g) : Shallow w M n g
  | step {U V : Type} [Fintype V] {n : ℕ} {F : Gates U V} {g : Cube V → Bool}
      (hm : Fintype.card V ≤ M) (hf : ∀ v, PositiveQuery w (F v))
      (hg : Shallow w M n g) : Shallow w M (n+1) (chain F g)

def amp (M R : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (2*R+1) * (amp M R n + M)

def degree (R K n : ℕ) := (2*R+1)^n * (K*K)

variable {U A : Type} {w k M R K n : ℕ} {g : Cube U → Bool} {ε : ℝ}

lemma price_mono {a b : ℕ} (h : a ≤ b) : price a ≤ price b := by
  rw [price_formula,price_formula]
  have h1 := Nat.add_le_add_right h 1
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul h1 (Nat.mul_le_mul_right 2 h1)) _)

lemma first_le (hw : 1 ≤ w) (hK : w^(n+1) * k ≤ K) : w*k ≤ K := by
  rw [pow_succ, mul_assoc] at hK
  exact le_trans (Nat.le_mul_of_pos_left _ (pow_pos hw _)) hK

lemma next_err (hw : 1 ≤ w) (hε : 1 / (2:ℝ)^k ≤ ε) : 1 / (2:ℝ)^(w*k) ≤ ε :=
  le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
    (Nat.le_mul_of_pos_left k hw))) hε

lemma Shallow.mono (h : Shallow w M n g) {m : ℕ} (hn : n ≤ m) : Shallow w M m g := by
  induction h generalizing m with
  | out hg => exact .out hg
  | step hm hf _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .step hm hf (ih (by omega))

variable [Fintype A] [DecidableEq A]

theorem Shallow.tail_bound (h : Shallow w M n g) (hw : 1 ≤ w)
    (hK : w^(n+1) * k ≤ K) (hr : price K ≤ R) (hε : 1 / (2:ℝ)^k ≤ ε) :
    Spectral A k (degree R K n) ((amp M R n : ℝ) * ε) g := by
  have he : 0 ≤ ε := le_trans (by positivity) hε
  induction h generalizing k with
  | @out U n g hg =>
    intro D hd
    have hf : FullQuery (w*k) (chain D g) :=
      fun x ↦ (hg _).substitute (fun u ↦ hd u x)
    have hl := cert_local (f := chain D g) (p := w*k) (q := w*k)
      (fun x _ ↦ hf x) (fun x _ ↦ hf x)
    have hle : w*k * (w*k) ≤ degree R K n :=
      le_trans (Nat.mul_le_mul (first_le hw hK) (first_le hw hK))
        (Nat.le_mul_of_pos_left _ (by positivity))
    unfold power
    rw [tail_zero (hl.mono hle)]
    positivity
  | @step U V inst n F g hm hf hg ih =>
    intro D hd
    have hk : w^(n+1) * (w*k) ≤ K := by rw [← mul_assoc, ← pow_succ]; exact hK
    have hh := ih hk (next_err hw hε)
    have h1 := first_le hw hK
    have h2 : price (w*k) ≤ R := (price_mono h1).trans hr
    have h3 := remove_layer hh (by positivity) (fun v ↦ compose_positive (hf v) hd) h2
    have hdeg : degree R K (n+1) = (2*R+1)*degree R K n := by
      unfold degree
      rw [pow_succ]
      ring
    rw [hdeg]
    refine h3.trans ?_
    rw [amp]
    push_cast
    rw [mul_assoc (2*(R:ℝ)+1), add_mul (amp M R n : ℝ)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul (show (Fintype.card V : ℝ) ≤ M by exact_mod_cast hm) (next_err hw hε) (by positivity) (by positivity)))
      (by positivity)

end
end TruthMines.Results.BooleanOracle.Switch
