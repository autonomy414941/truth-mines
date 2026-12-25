module

public import TruthMines.Results.HadamardMaximalDeterminant.FourierDiagonalization

/-!
# Exact cyclic polynomial evaluation by integer packing

Encode a polynomial with nonnegative coefficients at the integer base B, modulo
B^m - 1. Its companion evaluation at the m-th root of unity is well defined
whenever the total coefficient mass is below B - 1. Multiplication and addition
can be performed before checking this size condition.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.HadamardMaximalDeterminant.Cyclic

variable {m B : ℕ}

/-- The integer n and complex number z encode the same cyclic polynomial of weight w. -/
def Enc (m B w n : ℕ) (z : ℂ) : Prop :=
  ∃ c : Fin m → ℕ, w = ∑ i, c i ∧
    n ≡ ∑ i, c i * B ^ i.val [MOD B ^ m - 1] ∧
    z = ∑ i, (c i : ℂ) * dftRoot m ^ i.val

variable {w v n p : ℕ} {z y : ℂ}

theorem Enc.congr (h : Enc m B w n z) (hp : p ≡ n [MOD B ^ m - 1]) : Enc m B w p z := by
  obtain ⟨c, hw, hn, hz⟩ := h
  exact ⟨c, hw, hp.trans hn, hz⟩

theorem Enc.add (h : Enc m B w n z) (g : Enc m B v p y) :
    Enc m B (w + v) (n + p) (z + y) := by
  obtain ⟨c, rfl, hn, rfl⟩ := h
  obtain ⟨d, rfl, hp, rfl⟩ := g
  refine ⟨fun i => c i + d i, ?_, ?_, ?_⟩ <;>
    simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]
  exact hn.add hp

theorem Enc.sum {ι : Type} (s : Finset ι) {a b : ι → ℕ} {f : ι → ℂ}
    (h : ∀ i, Enc m B (a i) (b i) (f i)) :
    Enc m B (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [Nat.ModEq]⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable [NeZero m]

theorem monomial (hb : 0 < B) (a e : ℕ) :
    Enc m B a (a * B ^ e) (a * dftRoot m ^ e) := by
  let j : Fin m := ⟨e % m, Nat.mod_lt _ (NeZero.pos m)⟩
  refine ⟨fun i => if i = j then a else 0, ?_, ?_, ?_⟩
  · simp
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    apply (Nat.ModEq.refl a).mul
    change B ^ e ≡ B ^ (e % m) [MOD B ^ m - 1]
    have h : B ^ m ≡ 1 [MOD B ^ m - 1] := Nat.modEq_sub (Nat.one_le_pow m B hb)
    conv_lhs => rw [← Nat.div_add_mod e m, pow_add, pow_mul]
    simpa using (h.pow (e / m)).mul (Nat.ModEq.refl (B ^ (e % m)))
  · simp [ite_mul, j, dftRoot_pow_mod]

theorem constant (hb : 0 < B) (a : ℕ) : Enc m B a a a := by
  simpa using monomial (m := m) hb a 0

theorem Enc.mul (h : Enc m B w n z) (g : Enc m B v p y) (hb : 0 < B) :
    Enc m B (w * v) (n * p) (z * y) := by
  obtain ⟨c, rfl, hn, rfl⟩ := h
  obtain ⟨d, rfl, hp, rfl⟩ := g
  refine Enc.congr ?_ (hn.mul hp)
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Enc.sum
  intro j
  apply Enc.sum
  intro i
  simpa only [Nat.cast_mul, pow_add, mul_mul_mul_comm (c i) (d j),
    mul_mul_mul_comm (c i : ℂ) (d j : ℂ)] using
      monomial (m := m) hb (c i * d j) (i.val + j.val)

private theorem unpack (hb : 0 < B) {k : ℕ} {c d : Fin k → ℕ}
    (hc : ∀ i, c i < B) (hd : ∀ i, d i < B)
    (h : ∑ i, c i * B ^ i.val = ∑ i, d i * B ^ i.val) : c = d := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    have split (f : Fin (k + 1) → ℕ) :
        ∑ i, f i * B ^ i.val = f 0 + B * ∑ i : Fin k, f i.succ * B ^ i.val := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ]
      ring
    rw [split c, split d] at h
    have hz := congrArg (· % B) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc _),
      Nat.mod_eq_of_lt (hd _)] at hz
    rw [hz] at h
    have ht := ih (fun i => hc i.succ) (fun i => hd i.succ)
      (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h))
    funext i
    exact Fin.cases hz (fun j => congrFun ht j) i

private theorem packed_lt (c : Fin m → ℕ) (h : (∑ i, c i) + 1 < B) :
    ∑ i, c i * B ^ i.val < B ^ m - 1 := by
  have hb : 0 < B := by omega
  have hm := NeZero.pos m
  have hpow : 0 < B ^ (m - 1) := pow_pos hb _
  have hle : (∑ i, c i * B ^ i.val) ≤ (∑ i, c i) * B ^ (m - 1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hb (by omega))
  have hlt := Nat.mul_lt_mul_of_pos_right h hpow
  rw [add_mul, one_mul, ← pow_succ', Nat.sub_add_cancel hm] at hlt
  omega

theorem Enc.unique (h : Enc m B w n z) (g : Enc m B v p y)
    (hw : w + 1 < B) (hv : v + 1 < B) (he : n ≡ p [MOD B ^ m - 1]) : z = y := by
  obtain ⟨c, rfl, hn, rfl⟩ := h
  obtain ⟨d, rfl, hp, rfl⟩ := g
  have eq := (hn.symm.trans (he.trans hp)).eq_of_lt_of_lt (packed_lt c hw) (packed_lt d hv)
  have digit (f : Fin m → ℕ) (hf : (∑ i, f i) + 1 < B) (i : Fin m) : f i < B := by
    have := Finset.single_le_sum (f := f) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  rw [unpack (by omega) (digit c hw) (digit d hv) eq]

/-- Kernel-evaluable sum. -/
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.add (total f k) (f k)

theorem total_eq (f : ℕ → ℕ) (k : ℕ) : total f k = ∑ i : Fin k, f i.val := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total, ih, Fin.sum_univ_castSucc]
    rfl

/-- Reduce after each multiplication so the intermediates stay small. -/
def productMod (q : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.mod (Nat.mul (productMod q f k) (f k)) q

theorem product_enc (hb : 0 < B) (k : ℕ) (f : ℕ → ℕ) (g : Fin k → ℂ)
    (h : ∀ i : Fin k, Enc m B w (f i.val) (g i)) :
    Enc m B (w ^ k) (productMod (B ^ m - 1) f k) (∏ i, g i) := by
  induction k with
  | zero => simpa [productMod] using constant (m := m) hb 1
  | succ k ih =>
    rw [pow_succ, Fin.prod_univ_castSucc, productMod]
    exact ((ih (fun i => g i.castSucc) (fun i => h i.castSucc)).mul (h (Fin.last k)) hb).congr
      (Nat.mod_modEq _ _)

end TruthMines.Results.HadamardMaximalDeterminant.Cyclic
