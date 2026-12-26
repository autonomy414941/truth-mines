module

public import TruthMines.Results.CirculantBases.Lift
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Bounds


/-!
# Cyclic bases within a polynomial factor of counting

For each k > 0 and every sufficiently large d, some cyclic group of order
at least d^k / (256 k² k!) has a symmetric k-fold additive basis of size
at most d. With no symmetry requirement the factor 256 improves to 128.
The order bound from counting multisets is binom(d+k-1,k).
-/

@[expose] public section

open Finset Nat

namespace TruthMines.Results.CirculantBases

variable {b d k n : ℕ}

/-- Counting unordered representations with repetitions. -/
theorem HasBasis.counting (hn : 0 < n) (h : HasBasis k b d n) :
    n ≤ (d + k - 1).choose k := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨S,hs,_,hS⟩ := h
  let f (s : Sym S k) := (s.val.map (fun x => x.val)).sum
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y,hy,hx⟩ := hS x
    let g (i : Fin k) : S := ⟨y i,hy i⟩
    refine ⟨Sym.mk (univ.val.map g) (by simp),?_⟩
    change ((univ.val.map g).map (fun a => a.val)).sum = x
    rw [Multiset.map_map]
    exact hx
  have hu := Fintype.card_le_of_surjective f hf
  rw [ZMod.card, Sym.card_sym_eq_choose, Fintype.card_coe] at hu
  exact hu.trans (Nat.choose_le_choose k (by omega))

/-- A natural-number version of Bernoulli's inequality with the
denominators cleared. -/
private lemma power_error (a e j : ℕ) :
    a ^ (j+1) + (j+1) * e * (a+e) ^ j ≥ (a+e) ^ (j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = a * (a ^ (j+1) + (j+1) * e * (a+e) ^ j) +
          e * (a+e) ^ (j+1) + (j+1) * e ^ 2 * (a+e) ^ j := by ring
      _ ≥ a * (a+e) ^ (j+1) + e * (a+e) ^ (j+1) :=
        le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left a ih) _) (Nat.le_add_right _ _)
      _ = _ := by ring

lemma power_slack (a e k : ℕ) (h : 2 * k * e ≤ a + e) :
    (a+e) ^ k ≤ 2 * a ^ k := by
  cases k with
  | zero => simp
  | succ j =>
    have hh := Nat.mul_le_mul_right ((a+e) ^ j) h
    have hh' : 2 * ((j+1) * e * (a+e) ^ j) ≤ (a+e) ^ (j+1) := by
      rw [pow_succ']
      simpa only [mul_assoc] using hh
    have := power_error a e j
    omega

private def labels (k : ℕ) := 128 * k ^ 3 + k
private def shifts (k : ℕ) := 64 * k ^ 2
private def modulus (b k : ℕ) := 2 * ((labels k).choose (k-1) * b ^ (k-1)) + 1

private lemma enough_shifts (hk : 0 < k) (hb : 1 ≤ b) (hb' : b ≤ 2) :
    modulus b k * 5 ^ shifts k < 6 ^ shifts k := by
  have hm : 0 < labels k := by unfold labels; omega
  have hbase : 3 * (labels k * b) ≤ 2 ^ (16 * k) := by
    have h₁ := Nat.le_self_pow (n := 3) (by decide) k
    calc
      _ ≤ 3 * (labels k * 2) := by gcongr
      _ ≤ 2 ^ 10 * k ^ 3 := by unfold labels; omega
      _ ≤ 2 ^ 10 * (2 ^ k) ^ 3 := by gcongr; exact Nat.lt_two_pow_self.le
      _ = 2 ^ (10 + k * 3) := by rw [pow_add, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hmod : modulus b k ≤ 2 ^ (16 * k ^ 2) := by
    have hpos : 1 ≤ (labels k * b) ^ (k-1) := Nat.one_le_pow _ _ (by positivity)
    calc
      _ ≤ 2 * ((labels k) ^ (k-1) * b ^ (k-1)) + 1 := by
        unfold modulus
        gcongr
        exact Nat.choose_le_pow _ _
      _ ≤ 3 * (labels k * b) ^ (k-1) := by rw [← mul_pow]; omega
      _ ≤ 3 ^ k * (labels k * b) ^ k :=
        Nat.mul_le_mul (Nat.le_self_pow hk.ne' _) (Nat.pow_le_pow_right (by positivity) (by omega))
      _ = (3 * (labels k * b)) ^ k := (mul_pow _ _ _).symm
      _ ≤ (2 ^ (16 * k)) ^ k := Nat.pow_le_pow_left hbase _
      _ = _ := by rw [← pow_mul]; ring_nf
  calc
    _ ≤ 2 ^ (16 * k ^ 2) * 5 ^ shifts k := Nat.mul_le_mul_right _ hmod
    _ = (2 * 5 ^ 4) ^ (16 * k ^ 2) := by
      rw [mul_pow, ← pow_mul, show shifts k = 4 * (16 * k ^ 2) by unfold shifts; ring]
    _ < (6 ^ 4) ^ (16 * k ^ 2) := Nat.pow_lt_pow_left (by decide) (by positivity)
    _ = _ := by rw [← pow_mul]; unfold shifts; ring_nf

private lemma efficiency (hk : 0 < k) (hb : 1 ≤ b) :
    (b * (shifts k + labels k) + 1) ^ k ≤
      (128 * b * k ^ 2) * k ! * modulus b k := by
  let a := 128 * k ^ 3
  let e := shifts k + k + 1
  have he : 2 * k * e ≤ a + e := by
    have := Nat.le_self_pow (n := 2) (by decide) k
    unfold a e shifts
    nlinarith
  have hl : a ^ (k-1) ≤ (k-1)! * (labels k).choose (k-1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact le_trans (Nat.pow_le_pow_left (by unfold a labels; omega) _)
      (Nat.pow_sub_le_descFactorial _ _)
  have hf : k ! = k * (k-1)! := by
    cases k with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  calc
    _ ≤ (b * (a+e)) ^ k := by
      apply Nat.pow_le_pow_left
      unfold a e labels
      nlinarith
    _ ≤ b ^ k * (2 * a ^ k) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (power_slack _ _ _ he)
    _ = 128 * b * k ^ 2 * k * (2 * (a ^ (k-1) * b ^ (k-1))) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, pow_succ]
      unfold a
      ring
    _ ≤ 128 * b * k ^ 2 * k * (2 * (((k-1)! * (labels k).choose (k-1)) * b ^ (k-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl))
    _ ≤ _ := by
      rw [hf]
      unfold modulus
      rw [mul_add]
      apply le_trans _ (Nat.le_add_right _ _)
      exact le_of_eq (by ring)

/-- Construction at *all* sufficiently large budgets, for each fixed order.
Choose b = 1 for an unrestricted basis or b = 2 for a symmetric basis. -/
theorem factorial_bound_proof (hk : 0 < k) (hb : 1 ≤ b) (hb' : b ≤ 2) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ n : ℕ, 0 < n ∧ HasBasis k b d n ∧
      d ^ k ≤ 128 * b * k ^ 2 * k ! * n := by
  have hw : 0 < modulus b k := Nat.succ_pos _
  obtain ⟨a,ha⟩ := restricted_exists hb hb' (show k-1 ≤ labels k by unfold labels; omega)
    (w := modulus b k) rfl _ (enough_shifts hk hb hb')
  rw [Nat.sub_add_cancel hk] at ha
  obtain ⟨d₀,H⟩ := lift_restricted hk hw a ha (by
    simp only [Fintype.card_sum, Fintype.card_fin]
    unfold labels
    positivity)
  refine ⟨d₀,fun d hd => ?_⟩
  obtain ⟨q,hq,h,B⟩ := H d hd
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  refine ⟨_,Nat.mul_pos hw (pow_pos hq k),B,?_⟩
  apply (Nat.pow_le_pow_left h k).trans
  rw [mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (efficiency hk hb)

end TruthMines.Results.CirculantBases
