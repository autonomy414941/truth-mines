-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Budget

/-!
# Elementary growth estimates for the finite inequalities

Small relative to k means that every fixed power is eventually at most 2^k.
This formulation is closed under sums and products. It lets us choose k before
evaluating the degree and the recursively defined overlap.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Rates
open Filter
noncomputable section

abbrev Seq := ℕ → ℕ

def Poly (f : Seq) : Prop := ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, f n ≤ n^d
def Exp (f : Seq) : Prop := ∃ p : Seq, Poly p ∧ ∀ᶠ n in atTop, f n ≤ 2^p n
def Small (k f : Seq) : Prop := ∀ d : ℕ, ∀ᶠ n in atTop, (f n)^d ≤ 2^k n

variable {f g k : Seq}

lemma choose_le (n m : ℕ) : n.choose m ≤ 2^n := by
  induction n generalizing m with
  | zero => cases m <;> simp
  | succ n ih =>
    cases m with
    | zero => rw [Nat.choose_zero_right]; exact Nat.one_le_pow _ _ (by decide)
    | succ m =>
      rw [Nat.choose_succ_succ,pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ih _) (ih _)

lemma pow_lt_exp (d : ℕ) : ∀ᶠ n : ℕ in atTop, n^d < 2^n := by
  filter_upwards [eventually_gt_atTop (2*d + (d+1).factorial * 2^d)] with n hn
  have hs : 0 < n-d := by omega
  have h1 : n ≤ 2*(n-d) := by omega
  have h2 : (d+1).factorial * 2^d < n-d := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := (d+1).factorial)
  calc
    _ ≤ (d+1).factorial * (2*(n-d))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = ((d+1).factorial * 2^d) * (n-d)^d := by rw [mul_pow,mul_assoc]
    _ < (n-d) * (n-d)^d := Nat.mul_lt_mul_of_pos_right h2 (pow_pos hs _)
    _ = (n+1-(d+1))^(d+1) := by rw [Nat.add_sub_add_right,pow_succ']
    _ ≤ n.descFactorial (d+1) := Nat.pow_sub_le_descFactorial _ _
    _ = (d+1).factorial * n.choose (d+1) := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (choose_le _ _)

lemma Poly.bound (h : Poly f) : ∀ᶠ n in atTop, f n < 2^n := by
  obtain ⟨d,hd⟩ := h
  filter_upwards [hd,pow_lt_exp d] with n h1 h2
  exact lt_of_le_of_lt h1 h2

lemma Poly.le (hg : Poly g) (h : ∀ᶠ n in atTop, f n ≤ g n) : Poly f := by
  obtain ⟨d,hd⟩ := hg
  exact ⟨d,(h.and hd).mono fun _ hh ↦ hh.1.trans hh.2⟩

lemma Poly.id : Poly (fun n ↦ n) := ⟨1,Eventually.of_forall fun _ ↦ by simp⟩

lemma Poly.const (c : ℕ) : Poly (fun _ ↦ c) := .le Poly.id (eventually_ge_atTop c)

lemma Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun n ↦ f n * g n) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨i+j,?_⟩
  filter_upwards [hi,hj] with n h1 h2
  rw [pow_add]
  exact Nat.mul_le_mul h1 h2

lemma Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun n ↦ f n + g n) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨i+j+1,?_⟩
  filter_upwards [hi,hj,eventually_ge_atTop 2] with n h1 h2 hn
  have hp : 0 < n := by omega
  rw [pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_left (n^(i+j)) hn)
  rw [Nat.mul_two]
  exact Nat.add_le_add (h1.trans (Nat.pow_le_pow_right hp (by omega)))
    (h2.trans (Nat.pow_le_pow_right hp (by omega)))

lemma Poly.pow (hf : Poly f) (d : ℕ) : Poly (fun n ↦ f n ^ d) := by
  obtain ⟨i,hi⟩ := hf
  refine ⟨i*d,?_⟩
  filter_upwards [hi] with n hn
  rw [pow_mul]
  exact Nat.pow_le_pow_left hn _

lemma Poly.exp (hf : Poly f) : Exp (fun n ↦ 2^f n) :=
  ⟨f,hf,Eventually.of_forall fun _ ↦ le_rfl⟩

lemma Poly.small (hf : Poly f) (hk : ∀ᶠ n in atTop, n ≤ k n) : Small k f := by
  intro d
  filter_upwards [(hf.pow d).bound,hk] with n h1 h2
  exact h1.le.trans (Nat.pow_le_pow_right (by decide) h2)

lemma Small.mul (hf : Small k f) (hg : Small k g) : Small k (fun n ↦ f n * g n) := by
  intro d
  filter_upwards [hf (2*d),hg (2*d)] with n h1 h2
  rcases le_total (f n) (g n) with h|h
  · rw [pow_mul,sq] at h2
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _).trans h2
  · rw [pow_mul,sq] at h1
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _).trans h1

lemma Small.add (hk : ∀ᶠ n in atTop, n ≤ k n) (hf : Small k f) (hg : Small k g) :
    Small k (fun n ↦ f n + g n) := by
  have h2 := (Poly.const 2).small hk
  intro d
  filter_upwards [(h2.mul hf) d,(h2.mul hg) d] with n h1 h2'
  rcases le_total (f n) (g n) with h|h
  · exact (Nat.pow_le_pow_left (show f n + g n ≤ 2*g n by omega) _).trans h2'
  · exact (Nat.pow_le_pow_left (show f n + g n ≤ 2*f n by omega) _).trans h1

lemma Small.pow (hf : Small k f) (m : ℕ) : Small k (fun n ↦ f n ^ m) := by
  intro d
  filter_upwards [hf (m*d)] with n h
  rwa [← pow_mul]

lemma Small.bound (hf : Small k f) : ∀ᶠ n in atTop, f n ≤ 2^k n := by
  simpa only [pow_one] using hf 1

lemma small_of_log (p : Seq) (hf : ∀ᶠ n in atTop, f n ≤ 2^p n)
    (hk : ∀ᶠ n in atTop, n*p n ≤ k n) : Small k f := by
  intro d
  filter_upwards [hf,hk,eventually_ge_atTop d] with n h1 h2 hn
  refine le_trans (Nat.pow_le_pow_left h1 d) ?_
  rw [← pow_mul,Nat.mul_comm (p n)]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ hn).trans h2)

end
end TruthMines.BooleanOracle.Rates
