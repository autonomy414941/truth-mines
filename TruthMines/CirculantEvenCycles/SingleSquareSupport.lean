import TruthMines.CirculantEvenCycles.TwistedTorusSingleSquare
import TruthMines.CirculantEvenCycles.Invertible
import TruthMines.CirculantEvenCycles.PairPacking
import TruthMines.CirculantEvenCycles.MainTheorems

/-!
# Sharp Universal Support-`4` Theorem and `n > 16(r - 1)` Paired Rotation Merging

This module resolves `CirculantFourUniversalBoundedSupport` with the sharp optimal constant `B = 4`
(also settling Conjecture S for all connected simple 4-regular odd-order circulants of order
`n ≥ 7`, both invertible and non-invertible):

1. Every normalized opposite-parity invertible circulant `C_n(1, S)` with `Odd n`, `9 ≤ n`,
   `4 ≤ S ≤ n - 5` even, and odd modular inverse `u` admits a local 3-ecd colouring whose third
   colour class is supported on `{0, 1, S, S + 1}` (a single 4-cycle).
2. Every invertible 4-regular odd-order circulant `C_n(a, b)` with `n ≥ 7` reduces by unit
   rescaling and optional sign flip either to `rectOneColoring` (same parity) or to the even-step
   odd-inverse construction above, improving the universal invertible support bound from `8` to `4`.
3. Combining with `circulantFour_noninvertible_hasThreeEcd_support_le_four` shows that **every**
   connected simple 4-regular circulant `C_n(a, b)` of odd order `n ≥ 7` admits a 3-ecd colouring
   with third-class vertex support of exact cardinality `4` (sharp).
4. Plugging `B = 4` into `circulant_four_r_paired_small_support_ecdIndex` establishes
   `ecdIndex = 2r + 1` (Conjecture 5 of Diko and Mazák, `arXiv:2611.41240v1`) for **all** simple
   `4r`-regular odd-order circulants of order `n > 16 * (r - 1)` whose `2r` generators pair into
   `r` connected 4-regular circulant factors (eliminating the coprimality restriction on individual
   generators and sharpening the invertible and prime-order thresholds from `64 * (r - 1)` to
   `16 * (r - 1)`).
-/

set_option autoImplicit false

namespace TruthMines.CirculantEvenCycles

open SimpleGraph

/-! ### Wide-range `C_n(1, S)` local 3-ecd criterion (`2 ≤ S ≤ n - 2`, `Odd n`) -/

private lemma natCast_ne_zero_wide {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkn, ZMod.val_zero] at hval
  omega

private lemma natCast_ne_neg_wide {n j k : ℕ} [NeZero n]
    (hpos : 0 < j + k) (hlt : j + k < n) :
    (j : ZMod n) ≠ -(k : ZMod n) := by
  intro h
  have hsum : ((j + k : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add, h, neg_add_cancel]
  exact natCast_ne_zero_wide hpos hlt hsum

private lemma zmod_sub_natCast_val_wide {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n)
    (v : ZMod n) : (v - (k : ZMod n)).val = (v.val + n - k) % n := by
  have hneg : -(k : ZMod n) = ((n - k : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (le_of_lt hkn), ZMod.natCast_self, zero_sub]
  rw [sub_eq_add_neg, hneg, ZMod.val_add, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : n - k < n), Nat.add_sub_assoc (le_of_lt hkn)]

theorem exists_isKEcdColoring_three_circulantOneS_wide {n S : ℕ} [NeZero n]
    (hodd : Odd n) (hS2 : 2 ≤ S) (hSn2 : S ≤ n - 2)
    (f₁ fS : Fin n → Fin 6)
    (hvalid : ∀ v : Fin n,
      ValidFourTuple
        (f₁ ⟨(v.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (f₁ v)
        (fS ⟨(v.val + n - S) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (fS v)) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      ∀ v : ZMod n, v ∈ classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3) ↔
        (f₁ ⟨(v.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩).val ≥ 4 ∨
        (f₁ ⟨v.val, v.val_lt⟩).val ≥ 4 ∨
        (fS ⟨(v.val + n - S) % n, Nat.mod_lt _ (NeZero.pos n)⟩).val ≥ 4 ∨
        (fS ⟨v.val, v.val_lt⟩).val ≥ 4 := by
  have h1n : 1 < n := by omega
  have hSn : S < n := by omega
  have ha0 : ((1 : ℕ) : ZMod n) ≠ 0 := natCast_ne_zero_wide (by omega) h1n
  have hb0 : (S : ZMod n) ≠ 0 := natCast_ne_zero_wide (by omega) hSn
  have ha2 : ((1 : ℕ) : ZMod n) ≠ -((1 : ℕ) : ZMod n) :=
    natCast_ne_neg_wide (by omega) (by omega)
  have hb2 : (S : ZMod n) ≠ -(S : ZMod n) := by
    intro h
    rcases hodd with ⟨kn, hkn⟩
    have hsum : ((S + S : ℕ) : ZMod n) = 0 := by
      calc ((S + S : ℕ) : ZMod n) = (S : ZMod n) + (S : ZMod n) := Nat.cast_add S S
        _ = -(S : ZMod n) + (S : ZMod n) := by nth_rw 1 [h]
        _ = 0 := neg_add_cancel _
    have hval := congrArg ZMod.val hsum
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    by_cases hlt : S + S < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [show S + S = (S + S - n) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : S + S - n < n)] at hval
      omega
  have hab : ((1 : ℕ) : ZMod n) ≠ (S : ZMod n) := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt hSn] at hval
    omega
  have hab' : ((1 : ℕ) : ZMod n) ≠ -(S : ZMod n) :=
    natCast_ne_neg_wide (by omega) (by omega)
  let g₁ : ZMod n → Fin 6 := fun v => f₁ ⟨v.val, v.val_lt⟩
  let gS : ZMod n → Fin 6 := fun v => fS ⟨v.val, v.val_lt⟩
  have hsub1 : ∀ v : ZMod n,
      (⟨(v - ((1 : ℕ) : ZMod n)).val, ZMod.val_lt _⟩ : Fin n) =
      ⟨(v.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := fun v =>
    Fin.ext (zmod_sub_natCast_val_wide (by omega) h1n v)
  have hsubS : ∀ v : ZMod n,
      (⟨(v - (S : ZMod n)).val, ZMod.val_lt _⟩ : Fin n) =
      ⟨(v.val + n - S) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := fun v =>
    Fin.ext (zmod_sub_natCast_val_wide (by omega) hSn v)
  have hvalidZ : ∀ v : ZMod n,
      ValidFourTuple (g₁ (v - ((1 : ℕ) : ZMod n))) (g₁ v) (gS (v - (S : ZMod n))) (gS v) := by
    intro v
    dsimp only [g₁, gS]
    rw [hsub1 v, hsubS v]
    exact hvalid ⟨v.val, v.val_lt⟩
  rcases exists_isKEcdColoring_three_circulantFour ha0 hb0 ha2 hb2 hab hab' g₁ gS hvalidZ with
    ⟨F, hcol, hsupp⟩
  refine ⟨F, hcol, fun v => ?_⟩
  have hv := hsupp v
  dsimp only [g₁, gS] at hv
  rw [hsub1 v, hsubS v] at hv
  exact hv

/-! ### Modular inverse arithmetic and four-segment single-square template -/

private lemma mul_inv_cancel_mod {n S u x : ℕ}
    (hSu : (S * u) % n = 1) (hx : x < n) :
    (S * ((u * x) % n)) % n = x := by
  calc (S * ((u * x) % n)) % n
      = (S * (u * x)) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((S * u) * x) % n := by rw [mul_assoc]
    _ = (((S * u) % n) * (x % n)) % n := Nat.mul_mod _ _ _
    _ = (1 * (x % n)) % n := by rw [hSu]
    _ = x := by rw [one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]

private lemma mul_u_mod_inj {n S u x₁ x₂ : ℕ}
    (hSu : (S * u) % n = 1) (hx₁ : x₁ < n) (hx₂ : x₂ < n)
    (h : (u * x₁) % n = (u * x₂) % n) : x₁ = x₂ := by
  calc x₁ = (S * ((u * x₁) % n)) % n := (mul_inv_cancel_mod hSu hx₁).symm
    _ = (S * ((u * x₂) % n)) % n := by rw [h]
    _ = x₂ := mul_inv_cancel_mod hSu hx₂

private lemma mul_u_mod_sub_S {n S u x : ℕ}
    (hSn : S < n) (hSu : (S * u) % n = 1) :
    (u * ((x + n - S) % n)) % n =
      if (u * x) % n = 0 then n - 1 else (u * x) % n - 1 := by
  set m := (u * x) % n
  set m' := (u * ((x + n - S) % n)) % n
  have hn0 : 0 < n := by omega
  have hm_lt : m < n := Nat.mod_lt _ hn0
  have hm'_lt : m' < n := Nat.mod_lt _ hn0
  have h1 : m' = (u * (x + n - S)) % n := by
    dsimp only [m']; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hsum : (m' + 1) % n = m := by
    calc (m' + 1) % n
        = ((u * (x + n - S)) % n + (S * u) % n) % n := by rw [h1, hSu]
      _ = (u * (x + n - S) + S * u) % n := (Nat.add_mod _ _ _).symm
      _ = (u * (x + n - S + S)) % n := by rw [mul_comm S u, ← mul_add]
      _ = (u * (x + n)) % n := by rw [Nat.sub_add_cancel (by omega)]
      _ = (u * x + u * n) % n := by rw [mul_add]
      _ = m := Nat.add_mul_mod_self_right _ _ _
  by_cases hlt : m' + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hsum
    split_ifs with h0 <;> omega
  · have hm'_eq : m' + 1 = n := by omega
    rw [hm'_eq, Nat.mod_self] at hsum
    split_ifs with h0
    · omega
    · exact absurd hsum.symm h0

private lemma sub_one_mod_nat {n x : ℕ} (hx : x < n) :
    (x + n - 1) % n = if x = 0 then n - 1 else x - 1 := by
  split_ifs with h
  · subst h; simp only [zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show x + n - 1 = (x - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma sub_S_mod_nat {n S x : ℕ} (hSn : S < n) (hx : x < n) :
    (x + n - S) % n = if x < S then x + n - S else x - S := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show x + n - S = (x - S) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma zmod_eq_cast_of_val {n k : ℕ} [NeZero n] {v : ZMod n} (h : v.val = k) :
    v = (k : ZMod n) := by
  rw [← h, ZMod.natCast_zmod_val]

private lemma validFourTuple_const {c₁ c₂ c₃ c₄ : Fin 6} (a₁ a₂ a₃ a₄ : Fin 6)
    (h₁ : c₁ = a₁) (h₂ : c₂ = a₂) (h₃ : c₃ = a₃) (h₄ : c₄ = a₄)
    (hv : ValidFourTuple a₁ a₂ a₃ a₄ := by unfold ValidFourTuple; decide) :
    ValidFourTuple c₁ c₂ c₃ c₄ := by
  rwa [h₁, h₂, h₃, h₄]

private lemma validFourTuple_bulk_pair {c₁ c₂ c₃ c₄ : Fin 6}
    (h1 : c₁.val % 2 = 0) (h2 : c₂.val % 2 = 0)
    (h3 : c₃.val % 2 = 1) (h4 : c₄.val % 2 = 1)
    (hl1 : c₁.val < 4) (hl2 : c₂.val < 4) (hl3 : c₃.val < 4) (hl4 : c₄.val < 4)
    (h12 : c₁.val ≠ c₂.val) (h34 : c₃.val ≠ c₄.val) :
    ValidFourTuple c₁ c₂ c₃ c₄ :=
  validFourTuple_of_even_odd h1 h2 h3 h4 (fun h => h12 (congrArg Fin.val h)) (by omega)

private def altZeroTwo (b : Bool) (t : ℕ) : Fin 6 :=
  if b then (if t % 2 = 0 then 2 else 0) else (if t % 2 = 0 then 0 else 2)

private def altOneThree (s : Bool) (t : ℕ) : Fin 6 :=
  if s then (if t % 2 = 0 then 3 else 1) else (if t % 2 = 0 then 1 else 3)

private lemma altZeroTwo_props (b : Bool) (t : ℕ) :
    (altZeroTwo b t).val % 2 = 0 ∧ (altZeroTwo b t).val < 4 ∧
    (altZeroTwo b (t + 1)).val % 2 = 0 ∧ (altZeroTwo b (t + 1)).val < 4 ∧
    (altZeroTwo b t).val ≠ (altZeroTwo b (t + 1)).val := by
  unfold altZeroTwo
  cases b <;> split_ifs <;> simp_all <;> omega

private lemma altOneThree_props (s : Bool) (t : ℕ) :
    (altOneThree s t).val % 2 = 1 ∧ (altOneThree s t).val < 4 ∧
    (altOneThree s (t + 1)).val % 2 = 1 ∧ (altOneThree s (t + 1)).val < 4 ∧
    (altOneThree s t).val ≠ (altOneThree s (t + 1)).val := by
  unfold altOneThree
  cases s <;> split_ifs <;> simp_all <;> omega

private def fourSegF1 (S : ℕ) (b0 b1 : Bool) (cS2 : Fin 6) (x : ℕ) : Fin 6 :=
  if x = 0 ∨ x = S then 4
  else if x = 1 then (if b0 then 2 else 0)
  else if x = 2 then 1
  else if x < S then altZeroTwo b1 (x - 3)
  else if x = S + 1 then (if b0 then 2 else 0)
  else if x = S + 2 then cS2
  else altZeroTwo b1 (x - (S + 3))

private def fourSegFSM (p₁ p₂ p₃ : ℕ) (v₁ v₂ v₃ : Fin 6)
    (s₀ s₁ s₂ s₃ : Bool) (m : ℕ) : Fin 6 :=
  if m = 0 then 5
  else if m < p₁ then altOneThree s₀ (m - 1)
  else if m = p₁ then v₁
  else if m < p₂ then altOneThree s₁ (m - (p₁ + 1))
  else if m = p₂ then v₂
  else if m < p₃ then altOneThree s₂ (m - (p₂ + 1))
  else if m = p₃ then v₃
  else altOneThree s₃ (m - (p₃ + 1))

private lemma fourSegF1_ge_four {S : ℕ} {b0 b1 : Bool} {cS2 : Fin 6} {x : ℕ}
    (hcS2 : cS2.val < 4) (h : (fourSegF1 S b0 b1 cS2 x).val ≥ 4) :
    x = 0 ∨ x = S := by
  by_contra hne
  unfold fourSegF1 altZeroTwo at h
  simp only [hne, ↓reduceIte] at h
  cases b0 <;> cases b1 <;> split_ifs at h <;> simp_all <;> omega

private lemma fourSegF1_bulk {S : ℕ} (b0 b1 : Bool) (cS2 : Fin 6) {x : ℕ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hx2 : x ≠ 2) (hx3 : x ≠ 3)
    (hxS : x ≠ S) (hxS1 : x ≠ S + 1) (hxS2 : x ≠ S + 2) (hxS3 : x ≠ S + 3) :
    (fourSegF1 S b0 b1 cS2 (x - 1)).val % 2 = 0 ∧
    (fourSegF1 S b0 b1 cS2 x).val % 2 = 0 ∧
    (fourSegF1 S b0 b1 cS2 (x - 1)).val < 4 ∧
    (fourSegF1 S b0 b1 cS2 x).val < 4 ∧
    (fourSegF1 S b0 b1 cS2 (x - 1)).val ≠ (fourSegF1 S b0 b1 cS2 x).val := by
  rcases (by omega : (4 ≤ x ∧ x < S) ∨ S + 4 ≤ x) with ⟨hlo, hhi⟩ | hhi
  · have hp := altZeroTwo_props b1 (x - 4)
    have heq1 : fourSegF1 S b0 b1 cS2 (x - 1) = altZeroTwo b1 (x - 4) := by
      unfold fourSegF1
      have hne1 : ¬ (x - 1 = 0 ∨ x - 1 = S) := by omega
      simp only [hne1, show x - 1 ≠ 1 by omega, show x - 1 ≠ 2 by omega,
        show x - 1 < S by omega, ↓reduceIte, show x - 1 - 3 = x - 4 by omega]
    have heq2 : fourSegF1 S b0 b1 cS2 x = altZeroTwo b1 (x - 4 + 1) := by
      unfold fourSegF1
      have hne2 : ¬ (x = 0 ∨ x = S) := by omega
      simp only [hne2, hx1, hx2, hhi, ↓reduceIte, show x - 3 = x - 4 + 1 by omega]
    rw [heq1, heq2]
    exact ⟨hp.1, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  · have hp := altZeroTwo_props b1 (x - (S + 4))
    have heq1 : fourSegF1 S b0 b1 cS2 (x - 1) = altZeroTwo b1 (x - (S + 4)) := by
      unfold fourSegF1
      have hne1 : ¬ (x - 1 = 0 ∨ x - 1 = S) := by omega
      simp only [hne1, show x - 1 ≠ 1 by omega, show x - 1 ≠ 2 by omega,
        show ¬ (x - 1 < S) by omega, show x - 1 ≠ S + 1 by omega,
        show x - 1 ≠ S + 2 by omega, ↓reduceIte, show x - 1 - (S + 3) = x - (S + 4) by omega]
    have heq2 : fourSegF1 S b0 b1 cS2 x = altZeroTwo b1 (x - (S + 4) + 1) := by
      unfold fourSegF1
      have hne2 : ¬ (x = 0 ∨ x = S) := by omega
      simp only [hne2, hx1, hx2, show ¬ (x < S) by omega, hxS1, hxS2, ↓reduceIte,
        show x - (S + 3) = x - (S + 4) + 1 by omega]
    rw [heq1, heq2]
    exact ⟨hp.1, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

private lemma fourSegFSM_bulk {p₁ p₂ p₃ : ℕ}
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ + 1 < p₂) (hp₂₃ : p₂ + 1 < p₃)
    (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) {m : ℕ}
    (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    (hmp1 : m ≠ p₁) (hmp11 : m ≠ p₁ + 1)
    (hmp2 : m ≠ p₂) (hmp21 : m ≠ p₂ + 1)
    (hmp3 : m ≠ p₃) (hmp31 : m ≠ p₃ + 1) :
    (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (m - 1)).val % 2 = 1 ∧
    (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ m).val % 2 = 1 ∧
    (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (m - 1)).val < 4 ∧
    (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ m).val < 4 ∧
    (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (m - 1)).val ≠
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ m).val := by
  rcases (by omega :
      (2 ≤ m ∧ m < p₁) ∨ (p₁ + 2 ≤ m ∧ m < p₂) ∨
      (p₂ + 2 ≤ m ∧ m < p₃) ∨ p₃ + 2 ≤ m) with
    ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hlo
  · have hp := altOneThree_props s₀ (m - 2)
    have heq1 : fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (m - 1) = altOneThree s₀ (m - 2) := by
      unfold fourSegFSM
      simp only [show m - 1 ≠ 0 by omega, show m - 1 < p₁ by omega, ↓reduceIte,
        show m - 1 - 1 = m - 2 by omega]
    have heq2 : fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ m = altOneThree s₀ (m - 2 + 1) := by
      unfold fourSegFSM
      simp only [hm0, hhi, ↓reduceIte, show m - 1 = m - 2 + 1 by omega]
    rw [heq1, heq2]
    exact ⟨hp.1, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  · have hp := altOneThree_props s₁ (m - (p₁ + 2))
    have heq1 : fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (m - 1) =
        altOneThree s₁ (m - (p₁ + 2)) := by
      unfold fourSegFSM
      simp only [show m - 1 ≠ 0 by omega, show ¬ (m - 1 < p₁) by omega,
        show m - 1 ≠ p₁ by omega, show m - 1 < p₂ by omega, ↓reduceIte,
        show m - 1 - (p₁ + 1) = m - (p₁ + 2) by omega]
    have heq2 : fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ m =
        altOneThree s₁ (m - (p₁ + 2) + 1) := by
      unfold fourSegFSM
      simp only [hm0, show ¬ (m < p₁) by omega, hmp1, hhi, ↓reduceIte,
        show m - (p₁ + 1) = m - (p₁ + 2) + 1 by omega]
    rw [heq1, heq2]
    exact ⟨hp.1, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  · have hp := altOneThree_props s₂ (m - (p₂ + 2))
    have heq1 : fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (m - 1) =
        altOneThree s₂ (m - (p₂ + 2)) := by
      unfold fourSegFSM
      simp only [show m - 1 ≠ 0 by omega, show ¬ (m - 1 < p₁) by omega,
        show m - 1 ≠ p₁ by omega, show ¬ (m - 1 < p₂) by omega,
        show m - 1 ≠ p₂ by omega, show m - 1 < p₃ by omega, ↓reduceIte,
        show m - 1 - (p₂ + 1) = m - (p₂ + 2) by omega]
    have heq2 : fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ m =
        altOneThree s₂ (m - (p₂ + 2) + 1) := by
      unfold fourSegFSM
      simp only [hm0, show ¬ (m < p₁) by omega, hmp1, show ¬ (m < p₂) by omega,
        hmp2, hhi, ↓reduceIte, show m - (p₂ + 1) = m - (p₂ + 2) + 1 by omega]
    rw [heq1, heq2]
    exact ⟨hp.1, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  · have hp := altOneThree_props s₃ (m - (p₃ + 2))
    have heq1 : fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (m - 1) =
        altOneThree s₃ (m - (p₃ + 2)) := by
      unfold fourSegFSM
      simp only [show m - 1 ≠ 0 by omega, show ¬ (m - 1 < p₁) by omega,
        show m - 1 ≠ p₁ by omega, show ¬ (m - 1 < p₂) by omega,
        show m - 1 ≠ p₂ by omega, show ¬ (m - 1 < p₃) by omega,
        show m - 1 ≠ p₃ by omega, ↓reduceIte,
        show m - 1 - (p₃ + 1) = m - (p₃ + 2) by omega]
    have heq2 : fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ m =
        altOneThree s₃ (m - (p₃ + 2) + 1) := by
      unfold fourSegFSM
      simp only [hm0, show ¬ (m < p₁) by omega, hmp1, show ¬ (m < p₂) by omega,
        hmp2, show ¬ (m < p₃) by omega, hmp3, ↓reduceIte,
        show m - (p₃ + 1) = m - (p₃ + 2) + 1 by omega]
    rw [heq1, heq2]
    exact ⟨hp.1, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

private lemma fourSegF1_zero (S : ℕ) (b0 b1 : Bool) (cS2 : Fin 6) :
    fourSegF1 S b0 b1 cS2 0 = 4 := by
  unfold fourSegF1; simp

private lemma fourSegF1_one {S : ℕ} (hS : 4 ≤ S) (b0 b1 : Bool) (cS2 : Fin 6) :
    fourSegF1 S b0 b1 cS2 1 = (if b0 then 2 else 0) := by
  unfold fourSegF1
  have hne : ¬ (1 = 0 ∨ 1 = S) := by omega
  simp only [hne, ↓reduceIte]

private lemma fourSegF1_two {S : ℕ} (hS : 4 ≤ S) (b0 b1 : Bool) (cS2 : Fin 6) :
    fourSegF1 S b0 b1 cS2 2 = 1 := by
  unfold fourSegF1
  have hne : ¬ (2 = 0 ∨ 2 = S) := by omega
  simp only [hne, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]

private lemma fourSegF1_three {S : ℕ} (hS : 4 ≤ S) (b0 b1 : Bool) (cS2 : Fin 6) :
    fourSegF1 S b0 b1 cS2 3 = (if b1 then 2 else 0) := by
  unfold fourSegF1 altZeroTwo
  have hne : ¬ (3 = 0 ∨ 3 = S) := by omega
  simp only [hne, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
    show 3 < S by omega, ↓reduceIte, Nat.sub_self, Nat.zero_mod]

private lemma fourSegF1_pred_S {S : ℕ} (hS : 4 ≤ S) (hSev : S % 2 = 0)
    (b0 b1 : Bool) (cS2 : Fin 6) :
    fourSegF1 S b0 b1 cS2 (S - 1) = (if b1 then 2 else 0) := by
  unfold fourSegF1 altZeroTwo
  have hne : ¬ (S - 1 = 0 ∨ S - 1 = S) := by omega
  simp only [hne, show S - 1 ≠ 1 by omega, show S - 1 ≠ 2 by omega,
    show S - 1 < S by omega, show (S - 1 - 3) % 2 = 0 by omega, ↓reduceIte]

private lemma fourSegF1_S (S : ℕ) (b0 b1 : Bool) (cS2 : Fin 6) :
    fourSegF1 S b0 b1 cS2 S = 4 := by
  unfold fourSegF1; simp

private lemma fourSegF1_S_add_one {S : ℕ} (hS : 4 ≤ S) (b0 b1 : Bool) (cS2 : Fin 6) :
    fourSegF1 S b0 b1 cS2 (S + 1) = (if b0 then 2 else 0) := by
  unfold fourSegF1
  have hne : ¬ (S + 1 = 0 ∨ S + 1 = S) := by omega
  simp only [hne, show S + 1 ≠ 1 by omega, show S + 1 ≠ 2 by omega,
    show ¬ (S + 1 < S) by omega, ↓reduceIte]

private lemma fourSegF1_S_add_two {S : ℕ} (hS : 4 ≤ S) (b0 b1 : Bool) (cS2 : Fin 6) :
    fourSegF1 S b0 b1 cS2 (S + 2) = cS2 := by
  unfold fourSegF1
  have hne : ¬ (S + 2 = 0 ∨ S + 2 = S) := by omega
  simp only [hne, show S + 2 ≠ 1 by omega, show S + 2 ≠ 2 by omega,
    show ¬ (S + 2 < S) by omega, show S + 2 ≠ S + 1 by omega, ↓reduceIte]

private lemma fourSegF1_S_add_three {S : ℕ} (hS : 4 ≤ S) (b0 b1 : Bool) (cS2 : Fin 6) :
    fourSegF1 S b0 b1 cS2 (S + 3) = (if b1 then 2 else 0) := by
  unfold fourSegF1 altZeroTwo
  have hne : ¬ (S + 3 = 0 ∨ S + 3 = S) := by omega
  simp only [hne, show S + 3 ≠ 1 by omega, show S + 3 ≠ 2 by omega,
    show ¬ (S + 3 < S) by omega, show S + 3 ≠ S + 1 by omega,
    show S + 3 ≠ S + 2 by omega, ↓reduceIte, Nat.sub_self, Nat.zero_mod]

private lemma fourSegF1_last {n S : ℕ} (hnodd : n % 2 = 1) (hS : 4 ≤ S) (hSn5 : S ≤ n - 5)
    (hSev : S % 2 = 0) (b0 b1 : Bool) (cS2 : Fin 6) :
    fourSegF1 S b0 b1 cS2 (n - 1) = (if b1 then 0 else 2) := by
  unfold fourSegF1 altZeroTwo
  have hne : ¬ (n - 1 = 0 ∨ n - 1 = S) := by omega
  have hpar : ¬ ((n - 1 - (S + 3)) % 2 = 0) := by omega
  simp only [hne, show n - 1 ≠ 1 by omega, show n - 1 ≠ 2 by omega,
    show ¬ (n - 1 < S) by omega, show n - 1 ≠ S + 1 by omega,
    show n - 1 ≠ S + 2 by omega, hpar, ↓reduceIte]

private lemma fourSegSingleQuadColoring {n S u p₁ p₂ p₃ : ℕ} [NeZero n]
    (hodd : Odd n) (hS4 : 4 ≤ S) (hSn5 : S ≤ n - 5)
    (_hu0 : 0 < u) (hun : u < n) (hSu : (S * u) % n = 1)
    (hp₁ : 1 < p₁) (hp₁₂ : p₁ + 1 < p₂) (hp₂₃ : p₂ + 1 < p₃) (hp₃n : p₃ + 1 < n)
    (b0 b1 : Bool) (cS2 v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool)
    (hcS2 : cS2.val < 4)
    (hset : ∀ m, (m = p₁ ∨ m = p₂ ∨ m = p₃) ↔
      (m = u ∨ m = (u * 2) % n ∨ m = (u * 3) % n))
    (hge4 : ∀ m, (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ m).val ≥ 4 → m = 0 ∨ m = u)
    (hb0_v : ValidFourTuple (fourSegF1 S b0 b1 cS2 (n - 1)) (fourSegF1 S b0 b1 cS2 0)
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (n - 1))
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ 0))
    (hb1_v : ValidFourTuple (fourSegF1 S b0 b1 cS2 0) (fourSegF1 S b0 b1 cS2 1)
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (u - 1))
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ u))
    (hb2_v : ValidFourTuple (fourSegF1 S b0 b1 cS2 1) (fourSegF1 S b0 b1 cS2 2)
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ ((u * 2) % n - 1))
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ ((u * 2) % n)))
    (hb3_v : ValidFourTuple (fourSegF1 S b0 b1 cS2 2) (fourSegF1 S b0 b1 cS2 3)
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ ((u * 3) % n - 1))
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ ((u * 3) % n)))
    (hbS_v : ValidFourTuple (fourSegF1 S b0 b1 cS2 (S - 1)) (fourSegF1 S b0 b1 cS2 S)
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ 0)
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ 1))
    (hbS1_v : ValidFourTuple (fourSegF1 S b0 b1 cS2 S) (fourSegF1 S b0 b1 cS2 (S + 1))
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ u)
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (u + 1)))
    (hbS2_v : ValidFourTuple (fourSegF1 S b0 b1 cS2 (S + 1)) (fourSegF1 S b0 b1 cS2 (S + 2))
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ ((u * 2) % n))
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ ((u * 2) % n + 1)))
    (hbS3_v : ValidFourTuple (fourSegF1 S b0 b1 cS2 (S + 2)) (fourSegF1 S b0 b1 cS2 (S + 3))
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ ((u * 3) % n))
      (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ ((u * 3) % n + 1))) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  let f₁ : Fin n → Fin 6 := fun v => fourSegF1 S b0 b1 cS2 v.val
  let fS : Fin n → Fin 6 := fun v =>
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ ((u * v.val) % n)
  have hm0 : (u * 0) % n = 0 := by simp
  have hm1 : (u * 1) % n = u := by rw [mul_one, Nat.mod_eq_of_lt hun]
  have hmS : (u * S) % n = 1 := by rw [mul_comm, hSu]
  have hk_bounds : ∀ {k : ℕ},
      ((u * k) % n = u ∨ (u * k) % n = (u * 2) % n ∨ (u * k) % n = (u * 3) % n) →
      1 < (u * k) % n ∧ (u * k) % n + 1 < n ∧
      (u * (S + k)) % n = (u * k) % n + 1 := by
    intro k hk
    have hp := (hset ((u * k) % n)).mpr hk
    have h1lt : 1 < (u * k) % n := by rcases hp with h | h | h <;> omega
    have hltN : (u * k) % n + 1 < n := by rcases hp with h | h | h <;> omega
    refine ⟨h1lt, hltN, ?_⟩
    calc (u * (S + k)) % n
        = (u * S + u * k) % n := by rw [mul_add]
      _ = ((u * S) % n + (u * k) % n) % n := Nat.add_mod _ _ _
      _ = (1 + (u * k) % n) % n := by rw [hmS]
      _ = (u * k) % n + 1 := by rw [Nat.add_comm, Nat.mod_eq_of_lt hltN]
  have hk1 := hk_bounds (k := 1) (Or.inl hm1)
  have hk2 := hk_bounds (k := 2) (Or.inr (Or.inl rfl))
  have hk3 := hk_bounds (k := 3) (Or.inr (Or.inr rfl))
  have hmS1 : (u * (S + 1)) % n = u + 1 := by rw [hk1.2.2, hm1]
  have hmS2 : (u * (S + 2)) % n = (u * 2) % n + 1 := hk2.2.2
  have hmS3 : (u * (S + 3)) % n = (u * 3) % n + 1 := hk3.2.2
  have hvalid : ∀ v : Fin n,
      ValidFourTuple
        (f₁ ⟨(v.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (f₁ v)
        (fS ⟨(v.val + n - S) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
        (fS v) := by
    rintro ⟨x, hx⟩
    dsimp only [f₁, fS]
    rw [sub_one_mod_nat hx, mul_u_mod_sub_S (by omega : S < n) hSu]
    by_cases hx0 : x = 0
    · subst hx0; simp only [hm0, ↓reduceIte]; exact hb0_v
    · by_cases hx1 : x = 1
      · subst hx1; simp only [hx0, hm1, show u ≠ 0 by omega, ↓reduceIte]; exact hb1_v
      · by_cases hx2 : x = 2
        · subst hx2
          simp only [hx0, show (u * 2) % n ≠ 0 by omega, ↓reduceIte]
          exact hb2_v
        · by_cases hx3 : x = 3
          · subst hx3
            simp only [hx0, show (u * 3) % n ≠ 0 by omega, ↓reduceIte]
            exact hb3_v
          · by_cases hxS : x = S
            · subst hxS
              simp only [hx0, hmS, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
              exact hbS_v
            · by_cases hxS1 : x = S + 1
              · subst hxS1
                simp only [hx0, hmS1, show u + 1 ≠ 0 by omega, Nat.add_sub_cancel, ↓reduceIte]
                exact hbS1_v
              · by_cases hxS2 : x = S + 2
                · subst hxS2
                  simp only [hx0, hmS2, show (u * 2) % n + 1 ≠ 0 by omega,
                    Nat.add_sub_cancel, ↓reduceIte]
                  exact hbS2_v
                · by_cases hxS3 : x = S + 3
                  · subst hxS3
                    simp only [hx0, hmS3, show (u * 3) % n + 1 ≠ 0 by omega,
                      Nat.add_sub_cancel, ↓reduceIte]
                    exact hbS3_v
                  · set m := (u * x) % n with hm_def
                    have hm_ne0 : m ≠ 0 :=
                      fun h => hx0 (mul_u_mod_inj hSu hx (by omega) (h.trans hm0.symm))
                    have hm_ne1 : m ≠ 1 :=
                      fun h => hxS (mul_u_mod_inj hSu hx (by omega) (h.trans hmS.symm))
                    have hm_not_u23 : ¬ (m = u ∨ m = (u * 2) % n ∨ m = (u * 3) % n) := by
                      rintro (h | h | h)
                      · exact hx1 (mul_u_mod_inj hSu hx (by omega) (h.trans hm1.symm))
                      · exact hx2 (mul_u_mod_inj hSu hx (by omega) h)
                      · exact hx3 (mul_u_mod_inj hSu hx (by omega) h)
                    have hm_not_p : ¬ (m = p₁ ∨ m = p₂ ∨ m = p₃) :=
                      fun hp => hm_not_u23 ((hset m).mp hp)
                    have hm_not_p1 : ¬ (m = p₁ + 1 ∨ m = p₂ + 1 ∨ m = p₃ + 1) := by
                      intro hp1
                      have hpred : m - 1 = p₁ ∨ m - 1 = p₂ ∨ m - 1 = p₃ := by omega
                      rcases (hset (m - 1)).mp hpred with h | h | h
                      · exact hxS1 (mul_u_mod_inj hSu hx (by omega)
                          (by rw [← hm_def] at *; omega))
                      · exact hxS2 (mul_u_mod_inj hSu hx (by omega)
                          (by rw [← hm_def] at *; omega))
                      · exact hxS3 (mul_u_mod_inj hSu hx (by omega)
                          (by rw [← hm_def] at *; omega))
                    simp only [hx0, hm_ne0, ↓reduceIte]
                    have hf1 := fourSegF1_bulk b0 b1 cS2 hx0 hx1 hx2 hx3 hxS hxS1 hxS2 hxS3
                    have hfS := fourSegFSM_bulk hp₁ hp₁₂ hp₂₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ hm_ne0 hm_ne1
                      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                    exact validFourTuple_bulk_pair hf1.1 hf1.2.1 hfS.1 hfS.2.1
                      hf1.2.2.1 hf1.2.2.2.1 hfS.2.2.1 hfS.2.2.2.1 hf1.2.2.2.2 hfS.2.2.2.2
  rcases exists_isKEcdColoring_three_circulantOneS_wide hodd (by omega) (by omega) f₁ fS hvalid with
    ⟨F, hcol, hsupp⟩
  refine ⟨F, hcol, ?_⟩
  let Q : Finset (ZMod n) :=
    {((0 : ℕ) : ZMod n), ((1 : ℕ) : ZMod n), (S : ZMod n), ((S + 1 : ℕ) : ZMod n)}
  have hsub : classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3) ⊆ Q := by
    intro v hv
    rw [hsupp v] at hv
    simp only [Q, Finset.mem_insert, Finset.mem_singleton]
    have hvlt : v.val < n := v.val_lt
    have hfS_ge4 : ∀ x : ℕ, x < n →
        (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ ((u * x) % n)).val ≥ 4 →
        x = 0 ∨ x = 1 := by
      intro x hx hge
      rcases hge4 _ hge with h0 | hu
      · left; exact mul_u_mod_inj hSu hx (by omega) (h0.trans hm0.symm)
      · right; exact mul_u_mod_inj hSu hx (by omega) (hu.trans hm1.symm)
    dsimp only [f₁, fS] at hv
    rcases hv with h1 | h2 | h3 | h4
    · have hp := fourSegF1_ge_four hcS2 h1
      rw [sub_one_mod_nat hvlt] at hp
      split_ifs at hp with hz
      · omega
      · rcases hp with hp | hp
        · right; left; exact zmod_eq_cast_of_val (by omega)
        · right; right; right; exact zmod_eq_cast_of_val (by omega)
    · rcases fourSegF1_ge_four hcS2 h2 with h | h
      · left; exact zmod_eq_cast_of_val h
      · right; right; left; exact zmod_eq_cast_of_val h
    · have hp := hfS_ge4 _ (Nat.mod_lt _ (NeZero.pos n)) h3
      rw [sub_S_mod_nat (by omega) hvlt] at hp
      split_ifs at hp with hlt
      · omega
      · rcases hp with hp | hp
        · right; right; left; exact zmod_eq_cast_of_val (by omega)
        · right; right; right; exact zmod_eq_cast_of_val (by omega)
    · rcases hfS_ge4 _ hvlt h4 with h | h
      · left; exact zmod_eq_cast_of_val h
      · right; left; exact zmod_eq_cast_of_val h
  calc (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card
      ≤ Q.card := Finset.card_le_card hsub
    _ ≤ 4 := by
        dsimp only [Q]
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        simp

private lemma fourSegFSM_ge_four_cases {p₁ p₂ p₃ : ℕ} {v₁ v₂ v₃ : Fin 6}
    {s₀ s₁ s₂ s₃ : Bool} {m : ℕ}
    (h : (fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ m).val ≥ 4) :
    m = 0 ∨ (v₁.val ≥ 4 ∧ m = p₁) ∨ (v₂.val ≥ 4 ∧ m = p₂) ∨ (v₃.val ≥ 4 ∧ m = p₃) := by
  unfold fourSegFSM altOneThree at h
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  · simp only [hm0, ↓reduceIte] at h
    by_cases hlt1 : m < p₁
    · simp only [hlt1, ↓reduceIte] at h; cases s₀ <;> split_ifs at h <;> exfalso <;> simp_all
    · simp only [hlt1, ↓reduceIte] at h
      by_cases heq1 : m = p₁
      · simp only [heq1, ↓reduceIte] at h; exact Or.inr (Or.inl ⟨h, heq1⟩)
      · simp only [heq1, ↓reduceIte] at h
        by_cases hlt2 : m < p₂
        · simp only [hlt2, ↓reduceIte] at h; cases s₁ <;> split_ifs at h <;> exfalso <;> simp_all
        · simp only [hlt2, ↓reduceIte] at h
          by_cases heq2 : m = p₂
          · simp only [heq2, ↓reduceIte] at h; exact Or.inr (Or.inr (Or.inl ⟨h, heq2⟩))
          · simp only [heq2, ↓reduceIte] at h
            by_cases hlt3 : m < p₃
            · simp only [hlt3, ↓reduceIte] at h
              cases s₂ <;> split_ifs at h <;> exfalso <;> simp_all
            · simp only [hlt3, ↓reduceIte] at h
              by_cases heq3 : m = p₃
              · simp only [heq3, ↓reduceIte] at h; exact Or.inr (Or.inr (Or.inr ⟨h, heq3⟩))
              · simp only [heq3, ↓reduceIte] at h
                cases s₃ <;> split_ifs at h <;> exfalso <;> simp_all

private lemma fourSegFSM_zero (p₁ p₂ p₃ : ℕ) (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ 0 = 5 := by
  unfold fourSegFSM; simp

private lemma fourSegFSM_one {p₁ p₂ p₃ : ℕ} (hp₁ : 1 < p₁)
    (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ 1 = (if s₀ then 3 else 1) := by
  unfold fourSegFSM altOneThree
  simp only [show (1 : ℕ) ≠ 0 by omega, hp₁, ↓reduceIte, Nat.sub_self, Nat.zero_mod]

private lemma fourSegFSM_pred_p1 {p₁ p₂ p₃ : ℕ} (hp₁ : 1 < p₁)
    (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (p₁ - 1) = altOneThree s₀ (p₁ - 2) := by
  unfold fourSegFSM
  simp only [show p₁ - 1 ≠ 0 by omega, show p₁ - 1 < p₁ by omega, ↓reduceIte,
    show p₁ - 1 - 1 = p₁ - 2 by omega]

private lemma fourSegFSM_p1 {p₁ p₂ p₃ : ℕ} (hp₁ : 1 < p₁)
    (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ p₁ = v₁ := by
  unfold fourSegFSM
  simp only [show p₁ ≠ 0 by omega, show ¬ (p₁ < p₁) by omega, ↓reduceIte]

private lemma fourSegFSM_succ_p1 {p₁ p₂ p₃ : ℕ} (hp₁ : 1 < p₁) (hp₁₂ : p₁ + 1 < p₂)
    (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (p₁ + 1) = (if s₁ then 3 else 1) := by
  unfold fourSegFSM altOneThree
  simp only [show p₁ + 1 ≠ 0 by omega, show ¬ (p₁ + 1 < p₁) by omega,
    show p₁ + 1 ≠ p₁ by omega, hp₁₂, ↓reduceIte, Nat.sub_self, Nat.zero_mod]

private lemma fourSegFSM_pred_p2 {p₁ p₂ p₃ : ℕ} (hp₁ : 1 < p₁) (hp₁₂ : p₁ + 1 < p₂)
    (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (p₂ - 1) = altOneThree s₁ (p₂ - (p₁ + 2)) := by
  unfold fourSegFSM
  simp only [show p₂ - 1 ≠ 0 by omega, show ¬ (p₂ - 1 < p₁) by omega,
    show p₂ - 1 ≠ p₁ by omega, show p₂ - 1 < p₂ by omega, ↓reduceIte,
    show p₂ - 1 - (p₁ + 1) = p₂ - (p₁ + 2) by omega]

private lemma fourSegFSM_p2 {p₁ p₂ p₃ : ℕ} (_hp₁ : 1 < p₁) (hp₁₂ : p₁ + 1 < p₂)
    (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ p₂ = v₂ := by
  unfold fourSegFSM
  simp only [show p₂ ≠ 0 by omega, show ¬ (p₂ < p₁) by omega, show p₂ ≠ p₁ by omega,
    show ¬ (p₂ < p₂) by omega, ↓reduceIte]

private lemma fourSegFSM_succ_p2 {p₁ p₂ p₃ : ℕ} (_hp₁ : 1 < p₁) (hp₁₂ : p₁ + 1 < p₂)
    (hp₂₃ : p₂ + 1 < p₃) (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (p₂ + 1) = (if s₂ then 3 else 1) := by
  unfold fourSegFSM altOneThree
  simp only [show p₂ + 1 ≠ 0 by omega, show ¬ (p₂ + 1 < p₁) by omega,
    show p₂ + 1 ≠ p₁ by omega, show ¬ (p₂ + 1 < p₂) by omega, show p₂ + 1 ≠ p₂ by omega,
    hp₂₃, ↓reduceIte, Nat.sub_self, Nat.zero_mod]

private lemma fourSegFSM_pred_p3 {p₁ p₂ p₃ : ℕ} (_hp₁ : 1 < p₁) (hp₁₂ : p₁ + 1 < p₂)
    (hp₂₃ : p₂ + 1 < p₃) (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (p₃ - 1) = altOneThree s₂ (p₃ - (p₂ + 2)) := by
  unfold fourSegFSM
  simp only [show p₃ - 1 ≠ 0 by omega, show ¬ (p₃ - 1 < p₁) by omega,
    show p₃ - 1 ≠ p₁ by omega, show ¬ (p₃ - 1 < p₂) by omega, show p₃ - 1 ≠ p₂ by omega,
    show p₃ - 1 < p₃ by omega, ↓reduceIte, show p₃ - 1 - (p₂ + 1) = p₃ - (p₂ + 2) by omega]

private lemma fourSegFSM_p3 {p₁ p₂ p₃ : ℕ} (hp₁ : 1 < p₁) (hp₁₂ : p₁ + 1 < p₂)
    (hp₂₃ : p₂ + 1 < p₃) (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ p₃ = v₃ := by
  unfold fourSegFSM
  simp only [show p₃ ≠ 0 by omega, show ¬ (p₃ < p₁) by omega, show p₃ ≠ p₁ by omega,
    show ¬ (p₃ < p₂) by omega, show p₃ ≠ p₂ by omega, show ¬ (p₃ < p₃) by omega, ↓reduceIte]

private lemma fourSegFSM_succ_p3 {p₁ p₂ p₃ : ℕ} (_hp₁ : 1 < p₁) (hp₁₂ : p₁ + 1 < p₂)
    (hp₂₃ : p₂ + 1 < p₃) (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (p₃ + 1) = (if s₃ then 3 else 1) := by
  unfold fourSegFSM altOneThree
  simp only [show p₃ + 1 ≠ 0 by omega, show ¬ (p₃ + 1 < p₁) by omega,
    show p₃ + 1 ≠ p₁ by omega, show ¬ (p₃ + 1 < p₂) by omega, show p₃ + 1 ≠ p₂ by omega,
    show ¬ (p₃ + 1 < p₃) by omega, show p₃ + 1 ≠ p₃ by omega, ↓reduceIte,
    Nat.sub_self, Nat.zero_mod]

private lemma fourSegFSM_last {n p₁ p₂ p₃ : ℕ} (hp₁ : 1 < p₁) (hp₁₂ : p₁ + 1 < p₂)
    (hp₂₃ : p₂ + 1 < p₃) (hp₃n : p₃ + 1 < n)
    (v₁ v₂ v₃ : Fin 6) (s₀ s₁ s₂ s₃ : Bool) :
    fourSegFSM p₁ p₂ p₃ v₁ v₂ v₃ s₀ s₁ s₂ s₃ (n - 1) = altOneThree s₃ (n - (p₃ + 2)) := by
  unfold fourSegFSM
  simp only [show n - 1 ≠ 0 by omega, show ¬ (n - 1 < p₁) by omega,
    show n - 1 ≠ p₁ by omega, show ¬ (n - 1 < p₂) by omega, show n - 1 ≠ p₂ by omega,
    show ¬ (n - 1 < p₃) by omega, show n - 1 ≠ p₃ by omega, ↓reduceIte,
    show n - 1 - (p₃ + 1) = n - (p₃ + 2) by omega]

private lemma mod_orbit_nonadjacent {n S u : ℕ}
    (hn : 9 ≤ n) (hS4 : 4 ≤ S) (hSn5 : S ≤ n - 5)
    (_hu0 : 0 < u) (_hun : u < n) (hSu : (S * u) % n = 1) :
    (∀ i, 1 ≤ i → i ≤ 3 → 1 < (u * i) % n ∧ (u * i) % n + 1 < n) ∧
    (∀ i j, 1 ≤ i → i ≤ 3 → 1 ≤ j → j ≤ 3 → (u * i) % n + 1 ≠ (u * j) % n) ∧
    3 * u ≠ n := by
  have hm0 : (u * 0) % n = 0 := by simp
  have hmS : (u * S) % n = 1 := by rw [mul_comm, hSu]
  have hSn1 : (S * (n - 1)) % n = n - S := by
    have heq : S * (n - 1) = (n - S) + (S - 1) * n := by
      have h1 : S * (n - 1) + S = S * n := by
        calc S * (n - 1) + S = S * ((n - 1) + 1) := by ring
          _ = S * n := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : (S - 1) * n + n = S * n := by
        calc (S - 1) * n + n = ((S - 1) + 1) * n := by ring
          _ = S * n := by rw [Nat.sub_add_cancel (by omega)]
      omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : n - S < n)]
  have hbnd : ∀ i, 1 ≤ i → i ≤ 3 → 1 < (u * i) % n ∧ (u * i) % n + 1 < n := by
    intro i hi1 hi3
    have hlt : (u * i) % n < n := Nat.mod_lt _ (by omega)
    have hne0 : (u * i) % n ≠ 0 :=
      fun h => by have := mul_u_mod_inj hSu (by omega : i < n) (by omega) (h.trans hm0.symm); omega
    have hne1 : (u * i) % n ≠ 1 :=
      fun h => by have := mul_u_mod_inj hSu (by omega : i < n) (by omega) (h.trans hmS.symm); omega
    have hnelast : (u * i) % n ≠ n - 1 := by
      intro h
      have hinv := mul_inv_cancel_mod hSu (by omega : i < n)
      rw [h, hSn1] at hinv
      omega
    omega
  refine ⟨hbnd, ?_, ?_⟩
  · intro i j hi1 hi3 hj1 hj3 heq
    have hltN : (u * i) % n + 1 < n := (hbnd i hi1 hi3).2
    have hstep : (u * (S + i)) % n = (u * i) % n + 1 := by
      calc (u * (S + i)) % n
          = ((u * S) % n + (u * i) % n) % n := by rw [mul_add, Nat.add_mod]
        _ = (1 + (u * i) % n) % n := by rw [hmS]
        _ = (u * i) % n + 1 := by rw [Nat.add_comm, Nat.mod_eq_of_lt hltN]
    have hinj := mul_u_mod_inj hSu (by omega : S + i < n) (by omega : j < n) (hstep.trans heq)
    omega
  · intro h3n
    have h0 : (u * 3) % n = 0 := by rw [mul_comm, h3n, Nat.mod_self]
    have := (hbnd 3 (by omega) (by omega)).1
    omega

private lemma altOneThree_even (s : Bool) {t : ℕ} (h : t % 2 = 0) :
    altOneThree s t = (if s then 3 else 1) := by
  unfold altOneThree; simp only [h, ↓reduceIte]

private lemma altOneThree_odd (s : Bool) {t : ℕ} (h : t % 2 = 1) :
    altOneThree s t = (if s then 1 else 3) := by
  unfold altOneThree; simp only [show ¬ (t % 2 = 0) by omega, ↓reduceIte]

private lemma evenStep_oddInv_regime1 {n S u : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 9 ≤ n) (hS4 : 4 ≤ S) (hSn5 : S ≤ n - 5) (hSev : S % 2 = 0)
    (hu0 : 0 < u) (hun : u < n) (huod : u % 2 = 1) (hSu : (S * u) % n = 1)
    (h3u : 3 * u < n) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  rcases hodd with ⟨kn, hkn⟩
  rcases mod_orbit_nonadjacent hn hS4 hSn5 hu0 hun hSu with ⟨hbnd, _, _⟩
  have hk2 : (u * 2) % n = 2 * u := by rw [mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hk3 : (u * 3) % n = 3 * u := by rw [mul_comm, Nat.mod_eq_of_lt h3u]
  have hp1 : 1 < u := by have := (hbnd 1 (by omega) (by omega)).1; simpa [Nat.mod_eq_of_lt hun] using this
  have hp12 : u + 1 < 2 * u := by omega
  have hp23 : 2 * u + 1 < 3 * u := by omega
  have hp3n : 3 * u + 1 < n := by have := (hbnd 3 (by omega) (by omega)).2; rwa [hk3] at this
  refine fourSegSingleQuadColoring ⟨kn, hkn⟩ hS4 hSn5 hu0 hun hSu hp1 hp12 hp23 hp3n
    false true 3 5 2 0 true false false false (by decide)
    (fun m => by rw [hk2, hk3])
    (fun m hm => by
      rcases fourSegFSM_ge_four_cases hm with rfl | ⟨_, rfl⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; exact absurd h2 (by decide)
      · exfalso; exact absurd h3 (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine validFourTuple_const 0 4 1 5
      (fourSegF1_last (by omega) hS4 hSn5 hSev _ _ _) (fourSegF1_zero _ _ _ _)
      ((fourSegFSM_last hp1 hp12 hp23 hp3n _ _ _ _ _ _ _).trans (altOneThree_even _ (by omega)))
      (fourSegFSM_zero _ _ _ _ _ _ _ _ _ _)
  · refine validFourTuple_const 4 0 1 5
      (fourSegF1_zero _ _ _ _) (fourSegF1_one hS4 _ _ _)
      ((fourSegFSM_pred_p1 hp1 _ _ _ _ _ _ _).trans (altOneThree_odd _ (by omega)))
      (fourSegFSM_p1 hp1 _ _ _ _ _ _ _)
  · rw [hk2]
    refine validFourTuple_const 0 1 3 2
      (fourSegF1_one hS4 _ _ _) (fourSegF1_two hS4 _ _ _)
      ((fourSegFSM_pred_p2 hp1 hp12 _ _ _ _ _ _ _).trans (altOneThree_odd _ (by omega)))
      (fourSegFSM_p2 hp1 hp12 _ _ _ _ _ _ _)
  · rw [hk3]
    refine validFourTuple_const 1 2 3 0
      (fourSegF1_two hS4 _ _ _) (fourSegF1_three hS4 _ _ _)
      ((fourSegFSM_pred_p3 hp1 hp12 hp23 _ _ _ _ _ _ _).trans (altOneThree_odd _ (by omega)))
      (fourSegFSM_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)
  · refine validFourTuple_const 2 4 5 3
      (fourSegF1_pred_S hS4 hSev _ _ _) (fourSegF1_S _ _ _ _)
      (fourSegFSM_zero _ _ _ _ _ _ _ _ _ _) (fourSegFSM_one hp1 _ _ _ _ _ _ _)
  · refine validFourTuple_const 4 0 5 1
      (fourSegF1_S _ _ _ _) (fourSegF1_S_add_one hS4 _ _ _)
      (fourSegFSM_p1 hp1 _ _ _ _ _ _ _) (fourSegFSM_succ_p1 hp1 hp12 _ _ _ _ _ _ _)
  · rw [hk2]
    refine validFourTuple_const 0 3 2 1
      (fourSegF1_S_add_one hS4 _ _ _) (fourSegF1_S_add_two hS4 _ _ _)
      (fourSegFSM_p2 hp1 hp12 _ _ _ _ _ _ _) (fourSegFSM_succ_p2 hp1 hp12 hp23 _ _ _ _ _ _ _)
  · rw [hk3]
    refine validFourTuple_const 3 2 0 1
      (fourSegF1_S_add_two hS4 _ _ _) (fourSegF1_S_add_three hS4 _ _ _)
      (fourSegFSM_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)
      (fourSegFSM_succ_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)

private lemma evenStep_oddInv_regime2 {n S u : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 9 ≤ n) (hS4 : 4 ≤ S) (hSn5 : S ≤ n - 5) (hSev : S % 2 = 0)
    (hu0 : 0 < u) (hun : u < n) (huod : u % 2 = 1) (hSu : (S * u) % n = 1)
    (h2u : 2 * u < n) (h3u : n < 3 * u) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  rcases hodd with ⟨kn, hkn⟩
  rcases mod_orbit_nonadjacent hn hS4 hSn5 hu0 hun hSu with ⟨hbnd, hnadj, _⟩
  have hk1 : (u * 1) % n = u := by rw [mul_one, Nat.mod_eq_of_lt hun]
  have hk2 : (u * 2) % n = 2 * u := by rw [mul_comm, Nat.mod_eq_of_lt h2u]
  have hk3 : (u * 3) % n = 3 * u - n := by
    calc (u * 3) % n = ((3 * u - n) + n) % n := by congr 1; omega
      _ = 3 * u - n := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 3 * u - n < n)]
  have hp1 : 1 < 3 * u - n := by have := (hbnd 3 (by omega) (by omega)).1; rwa [hk3] at this
  have hne31 : (3 * u - n) + 1 ≠ u := by
    have := hnadj 3 1 (by omega) (by omega) (by omega) (by omega); rwa [hk3, hk1] at this
  have hp12 : (3 * u - n) + 1 < u := by omega
  have hp23 : u + 1 < 2 * u := by omega
  have hp3n : 2 * u + 1 < n := by have := (hbnd 2 (by omega) (by omega)).2; rwa [hk2] at this
  refine fourSegSingleQuadColoring ⟨kn, hkn⟩ hS4 hSn5 hu0 hun hSu hp1 hp12 hp23 hp3n
    false true 1 0 5 2 true true false true (by decide)
    (fun m => by rw [hk2, hk3]; tauto)
    (fun m hm => by
      rcases fourSegFSM_ge_four_cases hm with rfl | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h3, _⟩
      · exact Or.inl rfl
      · exfalso; exact absurd h1 (by decide)
      · exact Or.inr rfl
      · exfalso; exact absurd h3 (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine validFourTuple_const 0 4 1 5
      (fourSegF1_last (by omega) hS4 hSn5 hSev _ _ _) (fourSegF1_zero _ _ _ _)
      ((fourSegFSM_last hp1 hp12 hp23 hp3n _ _ _ _ _ _ _).trans (altOneThree_odd _ (by omega)))
      (fourSegFSM_zero _ _ _ _ _ _ _ _ _ _)
  · refine validFourTuple_const 4 0 1 5
      (fourSegF1_zero _ _ _ _) (fourSegF1_one hS4 _ _ _)
      ((fourSegFSM_pred_p2 hp1 hp12 _ _ _ _ _ _ _).trans (altOneThree_odd _ (by omega)))
      (fourSegFSM_p2 hp1 hp12 _ _ _ _ _ _ _)
  · rw [hk2]
    refine validFourTuple_const 0 1 3 2
      (fourSegF1_one hS4 _ _ _) (fourSegF1_two hS4 _ _ _)
      ((fourSegFSM_pred_p3 hp1 hp12 hp23 _ _ _ _ _ _ _).trans (altOneThree_odd _ (by omega)))
      (fourSegFSM_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)
  · rw [hk3]
    refine validFourTuple_const 1 2 3 0
      (fourSegF1_two hS4 _ _ _) (fourSegF1_three hS4 _ _ _)
      ((fourSegFSM_pred_p1 hp1 _ _ _ _ _ _ _).trans (altOneThree_even _ (by omega)))
      (fourSegFSM_p1 hp1 _ _ _ _ _ _ _)
  · refine validFourTuple_const 2 4 5 3
      (fourSegF1_pred_S hS4 hSev _ _ _) (fourSegF1_S _ _ _ _)
      (fourSegFSM_zero _ _ _ _ _ _ _ _ _ _) (fourSegFSM_one hp1 _ _ _ _ _ _ _)
  · refine validFourTuple_const 4 0 5 1
      (fourSegF1_S _ _ _ _) (fourSegF1_S_add_one hS4 _ _ _)
      (fourSegFSM_p2 hp1 hp12 _ _ _ _ _ _ _) (fourSegFSM_succ_p2 hp1 hp12 hp23 _ _ _ _ _ _ _)
  · rw [hk2]
    refine validFourTuple_const 0 1 2 3
      (fourSegF1_S_add_one hS4 _ _ _) (fourSegF1_S_add_two hS4 _ _ _)
      (fourSegFSM_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)
      (fourSegFSM_succ_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)
  · rw [hk3]
    refine validFourTuple_const 1 2 0 3
      (fourSegF1_S_add_two hS4 _ _ _) (fourSegF1_S_add_three hS4 _ _ _)
      (fourSegFSM_p1 hp1 _ _ _ _ _ _ _) (fourSegFSM_succ_p1 hp1 hp12 _ _ _ _ _ _ _)

private lemma evenStep_oddInv_regime3 {n S u : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 9 ≤ n) (hS4 : 4 ≤ S) (hSn5 : S ≤ n - 5) (hSev : S % 2 = 0)
    (hu0 : 0 < u) (hun : u < n) (huod : u % 2 = 1) (hSu : (S * u) % n = 1)
    (h2u : n < 2 * u) (h3u : 3 * u < 2 * n) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  rcases hodd with ⟨kn, hkn⟩
  rcases mod_orbit_nonadjacent hn hS4 hSn5 hu0 hun hSu with ⟨hbnd, hnadj, _⟩
  have hk1 : (u * 1) % n = u := by rw [mul_one, Nat.mod_eq_of_lt hun]
  have hk2 : (u * 2) % n = 2 * u - n := by
    calc (u * 2) % n = ((2 * u - n) + n) % n := by congr 1; omega
      _ = 2 * u - n := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 * u - n < n)]
  have hk3 : (u * 3) % n = 3 * u - n := by
    calc (u * 3) % n = ((3 * u - n) + n) % n := by congr 1; omega
      _ = 3 * u - n := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 3 * u - n < n)]
  have hp1 : 1 < 2 * u - n := by have := (hbnd 2 (by omega) (by omega)).1; rwa [hk2] at this
  have hne21 : (2 * u - n) + 1 ≠ u := by
    have := hnadj 2 1 (by omega) (by omega) (by omega) (by omega); rwa [hk2, hk1] at this
  have hne13 : u + 1 ≠ 3 * u - n := by
    have := hnadj 1 3 (by omega) (by omega) (by omega) (by omega); rwa [hk1, hk3] at this
  have hp12 : (2 * u - n) + 1 < u := by omega
  have hp23 : u + 1 < 3 * u - n := by omega
  have hp3n : (3 * u - n) + 1 < n := by have := (hbnd 3 (by omega) (by omega)).2; rwa [hk3] at this
  refine fourSegSingleQuadColoring ⟨kn, hkn⟩ hS4 hSn5 hu0 hun hSu hp1 hp12 hp23 hp3n
    false false 3 2 5 2 false false false false (by decide)
    (fun m => by rw [hk2, hk3]; tauto)
    (fun m hm => by
      rcases fourSegFSM_ge_four_cases hm with rfl | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h3, _⟩
      · exact Or.inl rfl
      · exfalso; exact absurd h1 (by decide)
      · exact Or.inr rfl
      · exfalso; exact absurd h3 (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine validFourTuple_const 2 4 3 5
      (fourSegF1_last (by omega) hS4 hSn5 hSev _ _ _) (fourSegF1_zero _ _ _ _)
      ((fourSegFSM_last hp1 hp12 hp23 hp3n _ _ _ _ _ _ _).trans (altOneThree_odd _ (by omega)))
      (fourSegFSM_zero _ _ _ _ _ _ _ _ _ _)
  · refine validFourTuple_const 4 0 1 5
      (fourSegF1_zero _ _ _ _) (fourSegF1_one hS4 _ _ _)
      ((fourSegFSM_pred_p2 hp1 hp12 _ _ _ _ _ _ _).trans (altOneThree_even _ (by omega)))
      (fourSegFSM_p2 hp1 hp12 _ _ _ _ _ _ _)
  · rw [hk2]
    refine validFourTuple_const 0 1 3 2
      (fourSegF1_one hS4 _ _ _) (fourSegF1_two hS4 _ _ _)
      ((fourSegFSM_pred_p1 hp1 _ _ _ _ _ _ _).trans (altOneThree_odd _ (by omega)))
      (fourSegFSM_p1 hp1 _ _ _ _ _ _ _)
  · rw [hk3]
    refine validFourTuple_const 1 0 3 2
      (fourSegF1_two hS4 _ _ _) (fourSegF1_three hS4 _ _ _)
      ((fourSegFSM_pred_p3 hp1 hp12 hp23 _ _ _ _ _ _ _).trans (altOneThree_odd _ (by omega)))
      (fourSegFSM_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)
  · refine validFourTuple_const 0 4 5 1
      (fourSegF1_pred_S hS4 hSev _ _ _) (fourSegF1_S _ _ _ _)
      (fourSegFSM_zero _ _ _ _ _ _ _ _ _ _) (fourSegFSM_one hp1 _ _ _ _ _ _ _)
  · refine validFourTuple_const 4 0 5 1
      (fourSegF1_S _ _ _ _) (fourSegF1_S_add_one hS4 _ _ _)
      (fourSegFSM_p2 hp1 hp12 _ _ _ _ _ _ _) (fourSegFSM_succ_p2 hp1 hp12 hp23 _ _ _ _ _ _ _)
  · rw [hk2]
    refine validFourTuple_const 0 3 2 1
      (fourSegF1_S_add_one hS4 _ _ _) (fourSegF1_S_add_two hS4 _ _ _)
      (fourSegFSM_p1 hp1 _ _ _ _ _ _ _) (fourSegFSM_succ_p1 hp1 hp12 _ _ _ _ _ _ _)
  · rw [hk3]
    refine validFourTuple_const 3 0 2 1
      (fourSegF1_S_add_two hS4 _ _ _) (fourSegF1_S_add_three hS4 _ _ _)
      (fourSegFSM_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)
      (fourSegFSM_succ_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)

private lemma evenStep_oddInv_regime4 {n S u : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 9 ≤ n) (hS4 : 4 ≤ S) (hSn5 : S ≤ n - 5) (hSev : S % 2 = 0)
    (hu0 : 0 < u) (hun : u < n) (huod : u % 2 = 1) (hSu : (S * u) % n = 1)
    (h3u : 2 * n < 3 * u) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  rcases hodd with ⟨kn, hkn⟩
  rcases mod_orbit_nonadjacent hn hS4 hSn5 hu0 hun hSu with ⟨hbnd, hnadj, _⟩
  have hk1 : (u * 1) % n = u := by rw [mul_one, Nat.mod_eq_of_lt hun]
  have hk2 : (u * 2) % n = 2 * u - n := by
    calc (u * 2) % n = ((2 * u - n) + n) % n := by congr 1; omega
      _ = 2 * u - n := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 2 * u - n < n)]
  have hk3 : (u * 3) % n = 3 * u - 2 * n := by
    calc (u * 3) % n = ((3 * u - 2 * n) + n * 2) % n := by congr 1; omega
      _ = 3 * u - 2 * n := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 3 * u - 2 * n < n)]
  have hp1 : 1 < 3 * u - 2 * n := by have := (hbnd 3 (by omega) (by omega)).1; rwa [hk3] at this
  have hne32 : (3 * u - 2 * n) + 1 ≠ 2 * u - n := by
    have := hnadj 3 2 (by omega) (by omega) (by omega) (by omega); rwa [hk3, hk2] at this
  have hne21 : (2 * u - n) + 1 ≠ u := by
    have := hnadj 2 1 (by omega) (by omega) (by omega) (by omega); rwa [hk2, hk1] at this
  have hp12 : (3 * u - 2 * n) + 1 < 2 * u - n := by omega
  have hp23 : (2 * u - n) + 1 < u := by omega
  have hp3n : u + 1 < n := by have := (hbnd 1 (by omega) (by omega)).2; rwa [hk1] at this
  refine fourSegSingleQuadColoring ⟨kn, hkn⟩ hS4 hSn5 hu0 hun hSu hp1 hp12 hp23 hp3n
    true false 1 2 0 5 false true true true (by decide)
    (fun m => by rw [hk2, hk3]; tauto)
    (fun m hm => by
      rcases fourSegFSM_ge_four_cases hm with rfl | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exfalso; exact absurd h1 (by decide)
      · exfalso; exact absurd h2 (by decide)
      · exact Or.inr rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine validFourTuple_const 2 4 3 5
      (fourSegF1_last (by omega) hS4 hSn5 hSev _ _ _) (fourSegF1_zero _ _ _ _)
      ((fourSegFSM_last hp1 hp12 hp23 hp3n _ _ _ _ _ _ _).trans (altOneThree_even _ (by omega)))
      (fourSegFSM_zero _ _ _ _ _ _ _ _ _ _)
  · refine validFourTuple_const 4 2 3 5
      (fourSegF1_zero _ _ _ _) (fourSegF1_one hS4 _ _ _)
      ((fourSegFSM_pred_p3 hp1 hp12 hp23 _ _ _ _ _ _ _).trans (altOneThree_even _ (by omega)))
      (fourSegFSM_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)
  · rw [hk2]
    refine validFourTuple_const 2 1 3 0
      (fourSegF1_one hS4 _ _ _) (fourSegF1_two hS4 _ _ _)
      ((fourSegFSM_pred_p2 hp1 hp12 _ _ _ _ _ _ _).trans (altOneThree_even _ (by omega)))
      (fourSegFSM_p2 hp1 hp12 _ _ _ _ _ _ _)
  · rw [hk3]
    refine validFourTuple_const 1 0 3 2
      (fourSegF1_two hS4 _ _ _) (fourSegF1_three hS4 _ _ _)
      ((fourSegFSM_pred_p1 hp1 _ _ _ _ _ _ _).trans (altOneThree_odd _ (by omega)))
      (fourSegFSM_p1 hp1 _ _ _ _ _ _ _)
  · refine validFourTuple_const 0 4 5 1
      (fourSegF1_pred_S hS4 hSev _ _ _) (fourSegF1_S _ _ _ _)
      (fourSegFSM_zero _ _ _ _ _ _ _ _ _ _) (fourSegFSM_one hp1 _ _ _ _ _ _ _)
  · refine validFourTuple_const 4 2 5 3
      (fourSegF1_S _ _ _ _) (fourSegF1_S_add_one hS4 _ _ _)
      (fourSegFSM_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)
      (fourSegFSM_succ_p3 hp1 hp12 hp23 _ _ _ _ _ _ _)
  · rw [hk2]
    refine validFourTuple_const 2 1 0 3
      (fourSegF1_S_add_one hS4 _ _ _) (fourSegF1_S_add_two hS4 _ _ _)
      (fourSegFSM_p2 hp1 hp12 _ _ _ _ _ _ _) (fourSegFSM_succ_p2 hp1 hp12 hp23 _ _ _ _ _ _ _)
  · rw [hk3]
    refine validFourTuple_const 1 0 2 3
      (fourSegF1_S_add_two hS4 _ _ _) (fourSegF1_S_add_three hS4 _ _ _)
      (fourSegFSM_p1 hp1 _ _ _ _ _ _ _) (fourSegFSM_succ_p1 hp1 hp12 _ _ _ _ _ _ _)

/-- Every normalized opposite-parity invertible circulant `C_n(1, S)` of odd order `n ≥ 9`
with `4 ≤ S ≤ n - 5` even and odd modular inverse `u` admits a local 3-ecd colouring whose
third colour class has vertex support of cardinality at most `4`. -/
theorem circulantFour_evenStep_oddInv_hasThreeEcd_support_le_four {n S u : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 9 ≤ n) (hS4 : 4 ≤ S) (hSn5 : S ≤ n - 5) (hSev : S % 2 = 0)
    (hu0 : 0 < u) (hun : u < n) (huod : u % 2 = 1) (hSu : (S * u) % n = 1) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  rcases hodd with ⟨kn, hkn⟩
  have h3u_ne_n : 3 * u ≠ n := (mod_orbit_nonadjacent hn hS4 hSn5 hu0 hun hSu).2.2
  rcases (by omega :
      3 * u < n ∨ (2 * u < n ∧ n < 3 * u) ∨
      (n < 2 * u ∧ 3 * u < 2 * n) ∨ 2 * n < 3 * u) with
    h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩ | h4
  · exact evenStep_oddInv_regime1 ⟨kn, hkn⟩ hn hS4 hSn5 hSev hu0 hun huod hSu h1
  · exact evenStep_oddInv_regime2 ⟨kn, hkn⟩ hn hS4 hSn5 hSev hu0 hun huod hSu h2a h2b
  · exact evenStep_oddInv_regime3 ⟨kn, hkn⟩ hn hS4 hSn5 hSev hu0 hun huod hSu h3a h3b
  · exact evenStep_oddInv_regime4 ⟨kn, hkn⟩ hn hS4 hSn5 hSev hu0 hun huod hSu h4

/-! ### Universal support-`4` theorem for all invertible 4-regular odd-order circulants -/

private def isoOfGraphEq {V : Type*} {G H : SimpleGraph V} (h : G = H) : G ≃g H :=
  h ▸ RelIso.refl G.Adj

private lemma coprime_of_mod_mul_eq_one {n a t : ℕ} (h : (a * t) % n = 1) :
    Nat.Coprime a n := by
  rw [Nat.Coprime]
  have hdvd : Nat.gcd a n ∣ 1 := by
    rw [← h]
    have h1 : Nat.gcd a n ∣ a * t := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a n) t
    have h2 : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
    have hdiv := Nat.div_add_mod (a * t) n
    have h3 : Nat.gcd a n ∣ n * (a * t / n) := dvd_mul_of_dvd_left h2 _
    exact (Nat.dvd_add_right h3).mp (hdiv.symm ▸ h1)
  exact Nat.dvd_one.mp hdvd

theorem circulantFour_one_S_hasThreeEcd_support_le_four {n S : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n)
    (hS : 2 ≤ S) (h2S : 2 * S < n) (hcop : Nat.Coprime S n) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n 1 S) 3 F ∧
      (classSupport (circulantFour n 1 S) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  let uS : (ZMod n)ˣ := ZMod.unitOfCoprime S hcop
  let T : ℕ := (((uS⁻¹ : (ZMod n)ˣ) : ZMod n)).val
  have hTn : T < n := ZMod.val_lt _
  have hST_zmod : (S : ZMod n) * (T : ZMod n) = 1 := by
    have hS_cast : (S : ZMod n) = (uS : ZMod n) := (ZMod.coe_unitOfCoprime S hcop).symm
    have hT_cast : (T : ZMod n) = ((uS⁻¹ : (ZMod n)ˣ) : ZMod n) := ZMod.natCast_zmod_val _
    rw [hS_cast, hT_cast, Units.mul_inv]
  have hST : (S * T) % n = 1 := by
    have hval := congrArg ZMod.val hST_zmod
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
    exact hval
  have hT0 : 0 < T := by
    by_contra h
    have hTz : T = 0 := by omega
    rw [hTz, mul_zero, Nat.zero_mod] at hST
    omega
  by_cases hpar : S % 2 = T % 2
  · exact rectOneColoring hodd hn hS h2S hT0 hTn hST hpar
  · rcases hodd with ⟨kn, hkn⟩
    rcases (by omega : (S % 2 = 0 ∧ T % 2 = 1) ∨ (S % 2 = 1 ∧ T % 2 = 0)) with
      ⟨hSev, hTod⟩ | ⟨hSod, hTev⟩
    · by_cases hS2 : S = 2
      · have h2T_eq : 2 * T = n + 1 := by
          rw [hS2] at hST
          by_cases hlt : 2 * T < n
          · rw [Nat.mod_eq_of_lt hlt] at hST; omega
          · rw [show 2 * T = (2 * T - n) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hST
            omega
        have hn9 : 9 ≤ n := by omega
        let S' : ℕ := T - 1
        let T' : ℕ := n - 2
        have hS'T' : (S' * T') % n = 1 := by
          let m := S' - 1
          have heq : S' * T' = 1 + m * n := by
            have hS'm : S' = m + 1 := by dsimp only [m, S']; omega
            have hnm : n = 2 * m + 3 := by dsimp only [m, S']; omega
            have hT'm : T' = 2 * m + 1 := by dsimp only [m, S', T']; omega
            rw [hS'm, hT'm, hnm]; ring
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hres' := circulantFour_evenStep_oddInv_hasThreeEcd_support_le_four
          ⟨kn, hkn⟩ hn9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hS'T'
        have heq_graph :
            circulantFourZ n ((uS : ZMod n) * ((1 : ℕ) : ZMod n))
              ((uS : ZMod n) * (S' : ZMod n)) = circulantFour n 1 S := by
          have huS_eq : (uS : ZMod n) = (S : ZMod n) := ZMod.coe_unitOfCoprime S hcop
          have h1 : (uS : ZMod n) * ((1 : ℕ) : ZMod n) = (S : ZMod n) := by
            rw [huS_eq, Nat.cast_one, mul_one]
          have h2 : (uS : ZMod n) * (S' : ZMod n) = -((1 : ℕ) : ZMod n) := by
            rw [huS_eq, hS2, ← Nat.cast_mul, show 2 * S' = n - 1 by omega,
              Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, zero_sub]
          rw [h1, h2, circulantFourZ_neg_right, circulantFourZ_symm]
          rfl
        let e : circulantFour n 1 S' ≃g circulantFour n 1 S :=
          (circulantFourZ_mul_unit ((1 : ℕ) : ZMod n) (S' : ZMod n) uS).trans
            (isoOfGraphEq heq_graph)
        exact exists_threeEcdColoring_support_le_of_iso e hres'
      · exact circulantFour_evenStep_oddInv_hasThreeEcd_support_le_four
          ⟨kn, hkn⟩ (by omega) (by omega) (by omega) hSev hT0 hTn hTod hST
    · by_cases h2T : 2 * T < n
      · have hT_ne2 : T ≠ 2 := by
          intro hT2
          rw [hT2, Nat.mod_eq_of_lt (by omega : S * 2 < n)] at hST
          omega
        have hTS : (T * S) % n = 1 := by rw [mul_comm, hST]
        have hres' := circulantFour_evenStep_oddInv_hasThreeEcd_support_le_four
          ⟨kn, hkn⟩ (by omega) (by omega) (by omega) hTev (by omega) (by omega) hSod hTS
        have heq_graph :
            circulantFourZ n ((uS : ZMod n) * ((1 : ℕ) : ZMod n))
              ((uS : ZMod n) * (T : ZMod n)) = circulantFour n 1 S := by
          have huS_eq : (uS : ZMod n) = (S : ZMod n) := ZMod.coe_unitOfCoprime S hcop
          have h1 : (uS : ZMod n) * ((1 : ℕ) : ZMod n) = (S : ZMod n) := by
            rw [huS_eq, Nat.cast_one, mul_one]
          have h2 : (uS : ZMod n) * (T : ZMod n) = ((1 : ℕ) : ZMod n) := by
            rw [huS_eq, hST_zmod, Nat.cast_one]
          rw [h1, h2, circulantFourZ_symm]
          rfl
        let e : circulantFour n 1 T ≃g circulantFour n 1 S :=
          (circulantFourZ_mul_unit ((1 : ℕ) : ZMod n) (T : ZMod n) uS).trans
            (isoOfGraphEq heq_graph)
        exact exists_threeEcdColoring_support_le_of_iso e hres'
      · have hS_ne3 : S ≠ 3 := by
          intro hS3
          subst hS3
          let u' := n - T
          have hsum : (3 * u' + 1) % n = 0 := by
            have h1 : (3 * u' + 3 * T) % n = 0 := by
              rw [show 3 * u' + 3 * T = 3 * n by omega, Nat.mul_mod_left]
            have h2 : (3 * u' + 3 * T) % n = (3 * u' + 1) % n := by
              rw [Nat.add_mod, hST, Nat.mod_add_mod]
            rw [← h2]; exact h1
          by_cases hlt : 3 * u' + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
          · rw [show 3 * u' + 1 = (3 * u' + 1 - n) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : 3 * u' + 1 - n < n)] at hsum
            omega
        let S' : ℕ := n - S
        let u' : ℕ := n - T
        have hS'u'_zmod : ((S' * u' : ℕ) : ZMod n) = 1 := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : S ≤ n), Nat.cast_sub (by omega : T ≤ n),
            ZMod.natCast_self, zero_sub, zero_sub, neg_mul_neg, hST_zmod]
        have hS'u' : (S' * u') % n = 1 := by
          have hval := congrArg ZMod.val hS'u'_zmod
          rw [ZMod.val_natCast, ← Nat.cast_one, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
          exact hval
        have hres' := circulantFour_evenStep_oddInv_hasThreeEcd_support_le_four
          ⟨kn, hkn⟩ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) hS'u'
        rwa [show S' = n - S from rfl, circulantFour_neg_right (by omega : S ≤ n)] at hres'

/-- Every connected simple 4-regular circulant `C_n(a, b)` of odd order `n ≥ 7` with both
generators invertible (`Nat.Coprime a n` and `Nat.Coprime b n`) admits a local 3-ecd colouring
whose third colour class has vertex support of cardinality at most `4` (sharpening the previous
bound of `8` to the optimal lower bound `4`). -/
theorem circulantFour_invertible_hasThreeEcd_support_le_four {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n)
    (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hca : Nat.Coprime a n) (hcb : Nat.Coprime b n) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F ∧
      (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  let ua : (ZMod n)ˣ := ZMod.unitOfCoprime a hca
  let ub : (ZMod n)ˣ := ZMod.unitOfCoprime b hcb
  let uq : (ZMod n)ˣ := ua⁻¹ * ub
  let sRaw : ℕ := (uq : ZMod n).val
  have hsRaw_lt : sRaw < n := ZMod.val_lt _
  have hua_eq : (ua : ZMod n) = (a : ZMod n) := ZMod.coe_unitOfCoprime a hca
  have hub_eq : (ub : ZMod n) = (b : ZMod n) := ZMod.coe_unitOfCoprime b hcb
  have huq_mul : (ua : ZMod n) * (uq : ZMod n) = (b : ZMod n) := by
    dsimp only [uq]; rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul, hub_eq]
  have hsRaw_cast : (sRaw : ZMod n) = (uq : ZMod n) := ZMod.natCast_zmod_val _
  have hsRaw_ne0 : sRaw ≠ 0 := by
    intro h
    have h0 : (uq : ZMod n) = 0 := by rw [← hsRaw_cast, h, Nat.cast_zero]
    have hb0 : (b : ZMod n) = 0 := by rw [← huq_mul, h0, mul_zero]
    have hval := congrArg ZMod.val hb0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have hsRaw_ne1 : sRaw ≠ 1 := by
    intro h
    have h1 : (uq : ZMod n) = 1 := by rw [← hsRaw_cast, h, Nat.cast_one]
    have hab_z : (a : ZMod n) = (b : ZMod n) := by rw [← huq_mul, h1, mul_one, hua_eq]
    have hval := congrArg ZMod.val hab_z
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hsRaw_ne_n1 : sRaw ≠ n - 1 := by
    intro h
    have hneg : (uq : ZMod n) = -1 := by
      rw [← hsRaw_cast, h, Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, zero_sub,
        Nat.cast_one]
    have hsum : ((a + b : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_add, ← huq_mul, hneg, mul_neg, mul_one, hua_eq, add_neg_cancel]
    have hval := congrArg ZMod.val hsum
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
    omega
  rcases hodd with ⟨kn, hkn⟩
  by_cases hlt : 2 * sRaw < n
  · have hcopS : Nat.Coprime sRaw n := by
      let t : ℕ := ((uq⁻¹ : (ZMod n)ˣ) : ZMod n).val
      have hmul : (sRaw : ZMod n) * (t : ZMod n) = 1 := by
        rw [hsRaw_cast, ZMod.natCast_zmod_val, Units.mul_inv]
      have hmod : (sRaw * t) % n = 1 := by
        have hval := congrArg ZMod.val hmul
        rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
        exact hval
      exact coprime_of_mod_mul_eq_one hmod
    have hres := circulantFour_one_S_hasThreeEcd_support_le_four ⟨kn, hkn⟩ hn (by omega) hlt hcopS
    have heq : circulantFourZ n ((ua : ZMod n) * ((1 : ℕ) : ZMod n))
        ((ua : ZMod n) * (sRaw : ZMod n)) = circulantFour n a b := by
      rw [Nat.cast_one, mul_one, hua_eq, hsRaw_cast, ← hua_eq, huq_mul]; rfl
    let e : circulantFour n 1 sRaw ≃g circulantFour n a b :=
      (circulantFourZ_mul_unit ((1 : ℕ) : ZMod n) (sRaw : ZMod n) ua).trans (isoOfGraphEq heq)
    exact exists_threeEcdColoring_support_le_of_iso e hres
  · let S : ℕ := n - sRaw
    have hS_cast : (S : ZMod n) = -(uq : ZMod n) := by
      dsimp only [S]
      rw [Nat.cast_sub (le_of_lt hsRaw_lt), ZMod.natCast_self, zero_sub, hsRaw_cast]
    have hcopS : Nat.Coprime S n := by
      let t : ℕ := (-((uq⁻¹ : (ZMod n)ˣ) : ZMod n)).val
      have hmul : (S : ZMod n) * (t : ZMod n) = 1 := by
        rw [hS_cast, ZMod.natCast_zmod_val, neg_mul_neg, Units.mul_inv]
      have hmod : (S * t) % n = 1 := by
        have hval := congrArg ZMod.val hmul
        rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
        exact hval
      exact coprime_of_mod_mul_eq_one hmod
    have hres := circulantFour_one_S_hasThreeEcd_support_le_four ⟨kn, hkn⟩ hn
      (by omega) (by omega) hcopS
    have heq : circulantFourZ n ((ua : ZMod n) * ((1 : ℕ) : ZMod n))
        ((ua : ZMod n) * (S : ZMod n)) = circulantFour n a b := by
      rw [Nat.cast_one, mul_one, hS_cast, mul_neg, huq_mul, hua_eq, circulantFourZ_neg_right]; rfl
    let e : circulantFour n 1 S ≃g circulantFour n a b :=
      (circulantFourZ_mul_unit ((1 : ℕ) : ZMod n) (S : ZMod n) ua).trans (isoOfGraphEq heq)
    exact exists_threeEcdColoring_support_le_of_iso e hres

/-! ### Sharp universal support-`4` theorem for all connected 4-regular odd-order circulants -/

/-- Every colour class `i : Fin 3` of a local 3-ecd colouring `F` on a finite odd-order 4-regular
simple graph `G` has vertex support of cardinality at least `4`. -/
theorem odd_order_four_regular_threeEcd_support_ge_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hodd : Odd (Fintype.card V))
    (hreg : ∀ v : V, (G.neighborFinset v).card = 4)
    {F : Sym2 V → Fin 6} (hF : IsKEcdColoring G 3 F) (i : Fin 3) :
    4 ≤ (classSupport G F i).card := by
  have hne : (classSupport G F i).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hno_i : ∀ u v : V, G.Adj u v → (F s(u, v)).val / 2 ≠ i.val := by
      intro u v huv heq
      have hmem : u ∈ classSupport G F i := by
        simp only [classSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, huv, heq⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty u hmem
    let remapVal : ℕ → ℕ := fun c => if c < i.val then c else c - 1
    let F' : Sym2 V → Fin (2 * 2) := fun e =>
      ⟨2 * remapVal ((F e).val / 2) + (F e).val % 2, by
        have hlt6 := (F e).isLt
        have hi3 := i.isLt
        dsimp only [remapVal]
        split_ifs <;> omega⟩
    have hF' : IsKEcdColoring G 2 F' := by
      intro v j
      let origVal : ℕ := if j.val < i.val then j.val else j.val + 1
      let orig : Fin 3 := ⟨origVal, by
        have hj2 := j.isLt
        dsimp only [origVal]
        split_ifs <;> omega⟩
      have hremap_iff : ∀ {u w : V}, G.Adj u w →
          ((F' s(u, w)).val / 2 = j.val ↔ (F s(u, w)).val / 2 = orig.val) ∧
          ((F' s(u, w)).val = 2 * j.val ↔ (F s(u, w)).val = 2 * orig.val) ∧
          ((F' s(u, w)).val = 2 * j.val + 1 ↔ (F s(u, w)).val = 2 * orig.val + 1) := by
        intro u w huw
        have hni := hno_i u w huw
        have hlt6 := (F s(u, w)).isLt
        have hi3 := i.isLt
        have hj2 := j.isLt
        change ((2 * remapVal ((F s(u, w)).val / 2) + (F s(u, w)).val % 2) / 2 = j.val ↔
            (F s(u, w)).val / 2 = origVal) ∧
          (2 * remapVal ((F s(u, w)).val / 2) + (F s(u, w)).val % 2 = 2 * j.val ↔
            (F s(u, w)).val = 2 * origVal) ∧
          (2 * remapVal ((F s(u, w)).val / 2) + (F s(u, w)).val % 2 = 2 * j.val + 1 ↔
            (F s(u, w)).val = 2 * origVal + 1)
        dsimp only [remapVal, origVal]
        split_ifs <;> omega
      rcases hF v orig with hnone | ⟨⟨w₀, ⟨hadj₀, hc₀⟩, huniq₀⟩, ⟨w₁, ⟨hadj₁, hc₁⟩, huniq₁⟩⟩
      · left
        intro w hvw
        exact fun h => hnone w hvw ((hremap_iff hvw).1.mp h)
      · right
        refine ⟨⟨w₀, ⟨hadj₀, (hremap_iff hadj₀).2.1.mpr hc₀⟩, fun w ⟨hvw, hcw⟩ =>
            huniq₀ w ⟨hvw, (hremap_iff hvw).2.1.mp hcw⟩⟩,
          ⟨w₁, ⟨hadj₁, (hremap_iff hadj₁).2.2.mpr hc₁⟩, fun w ⟨hvw, hcw⟩ =>
            huniq₁ w ⟨hvw, (hremap_iff hvw).2.2.mp hcw⟩⟩⟩
    have hhas2 : HasKEcd G 2 := isKEcdColoring_imp_hasKEcd hF'
    have hub : ecdIndex G ≤ ((2 : ℕ) : ℕ∞) := ecdIndex_le_of_hasKEcd hhas2
    have hlb : ((3 : ℕ) : ℕ∞) ≤ ecdIndex G :=
      odd_order_two_k_regular_ecdIndex_ge (G := G) (k := 2) (by omega) hodd hreg
    have hle : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := le_trans hlb hub
    exact absurd (Nat.cast_le.mp hle) (by omega)
  rcases hne with ⟨v₀, hv₀⟩
  have hv₀_ex : ∃ w, G.Adj v₀ w ∧ (F s(v₀, w)).val / 2 = i.val := by
    simpa only [classSupport, Finset.mem_filter, Finset.mem_univ, true_and] using hv₀
  rcases hF v₀ i with hnone | ⟨⟨v₁, ⟨h₀₁, hc₀₁⟩, _⟩, ⟨v₂, ⟨h₀₂, hc₀₂⟩, _⟩⟩
  · rcases hv₀_ex with ⟨w, hvw, hcw⟩; exact (hnone w hvw hcw).elim
  have hc₁₀ : (F s(v₁, v₀)).val = 2 * i.val := by rw [Sym2.eq_swap]; exact hc₀₁
  rcases hF v₁ i with hnone₁ | ⟨_, ⟨v₃, ⟨h₁₃, hc₁₃⟩, _⟩⟩
  · exact (hnone₁ v₀ h₀₁.symm (by omega)).elim
  have hc₂₀ : (F s(v₂, v₀)).val = 2 * i.val + 1 := by rw [Sym2.eq_swap]; exact hc₀₂
  rcases hF v₂ i with hnone₂ | ⟨_, ⟨w₂, _, huniq₂⟩⟩
  · exact (hnone₂ v₀ h₀₂.symm (by omega)).elim
  have hne01 : v₀ ≠ v₁ := fun h => by subst h; exact G.loopless.irrefl v₀ h₀₁
  have hne02 : v₀ ≠ v₂ := fun h => by subst h; exact G.loopless.irrefl v₀ h₀₂
  have hne12 : v₁ ≠ v₂ := fun h => by subst h; omega
  have hne13 : v₁ ≠ v₃ := fun h => by subst h; exact G.loopless.irrefl v₁ h₁₃
  have hne03 : v₀ ≠ v₃ := fun h => by subst h; omega
  have hne23 : v₂ ≠ v₃ := by
    intro h
    subst h
    have hc₂₁ : (F s(v₂, v₁)).val = 2 * i.val + 1 := by rw [Sym2.eq_swap]; exact hc₁₃
    have eq0 := huniq₂ v₀ ⟨h₀₂.symm, hc₂₀⟩
    have eq1 := huniq₂ v₁ ⟨h₁₃.symm, hc₂₁⟩
    exact hne01 (eq0.trans eq1.symm)
  have hmem_supp : ∀ {u w : V}, G.Adj u w → (F s(u, w)).val / 2 = i.val →
      u ∈ classSupport G F i := by
    intro u w huw hcol
    simp only [classSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, huw, hcol⟩
  let S₄ : Finset V := {v₀, v₁, v₂, v₃}
  have hsub : S₄ ⊆ classSupport G F i := by
    intro x hx
    simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hv₀
    · exact hmem_supp h₀₁.symm (by omega)
    · exact hmem_supp h₀₂.symm (by omega)
    · exact hmem_supp h₁₃.symm (by rw [Sym2.eq_swap]; omega)
  have hcard4 : S₄.card = 4 := by
    dsimp only [S₄]
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
      Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]),
      Finset.card_singleton]
  calc 4 = S₄.card := hcard4.symm
    _ ≤ (classSupport G F i).card := Finset.card_le_card hsub

/-- **Universal single-square third-class support theorem** (`gcd` form): every connected simple
4-regular circulant graph `C_n(a, b)` of odd order `n ≥ 7` admits a local 3-ecd colouring whose
third colour class has vertex support of cardinality at most `4`. -/
theorem circulantFour_odd_hasThreeEcd_support_le_four {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : Nat.gcd n (Nat.gcd a b) = 1) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F ∧
      (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 := by
  by_cases hinv : Nat.Coprime a n ∧ Nat.Coprime b n
  · exact circulantFour_invertible_hasThreeEcd_support_le_four hodd hn ha hab hb hinv.1 hinv.2
  · exact circulantFour_noninvertible_hasThreeEcd_support_le_four hodd ha hab hb hconn hinv

/-- **Universal single-square third-class support theorem** (graph-connectivity form, resolving
`CirculantFourUniversalBoundedSupport` with the sharp constant `B = 4` and Conjecture S):
every connected simple 4-regular circulant graph `C_n(a, b)` of odd order `n ≥ 7` admits a local
3-ecd colouring whose third colour class has vertex support of cardinality at most `4`. -/
theorem circulantFour_odd_connected_hasThreeEcd_support_le_four {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : (circulantFour n a b).Connected) :
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F ∧
      (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ 4 :=
  circulantFour_odd_hasThreeEcd_support_le_four hodd hn ha hab hb
    ((circulantFour_connected_iff_gcd_eq_one ha hab hb).mp hconn)

/-- **Exact optimal third-class support theorem**: every connected simple 4-regular circulant
graph `C_n(a, b)` of odd order `n ≥ 7` admits a local 3-ecd colouring whose third colour class
has vertex support of cardinality **equal to `4`** (and no local 3-ecd colouring can achieve
support strictly smaller than `4`). -/
theorem circulantFour_odd_connected_hasThreeEcd_support_eq_four {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (hn : 7 ≤ n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : (circulantFour n a b).Connected) :
    (∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F ∧
      (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card = 4) ∧
    (∀ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F →
      4 ≤ (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card) := by
  have hodd_card : Odd (Fintype.card (ZMod n)) := by rw [ZMod.card]; exact hodd
  have hlb : ∀ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F →
      4 ≤ (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card := fun F hF =>
    odd_order_four_regular_threeEcd_support_ge_four hodd_card
      (fun v => circulantFour_regular ha hab hb v) hF (⟨2, by omega⟩ : Fin 3)
  rcases circulantFour_odd_connected_hasThreeEcd_support_le_four hodd hn ha hab hb hconn with
    ⟨F, hcol, hub⟩
  exact ⟨⟨F, hcol, le_antisymm hub (hlb F hcol)⟩, hlb⟩

/-! ### `4r`-regular paired-connected, invertible, and prime-order theorems for `n > 16(r - 1)` -/

/-- **Paired-connected `4r`-regular circulant ecd-index theorem** (Conjecture 5 of Diko and Mazák,
`arXiv:2611.41240v1`, for arbitrary composite odd orders without generator coprimality):
every simple `4r`-regular circulant of odd order `n ≥ 7` with `16 * (r - 1) < n` whose `2r`
generators partition into `r` pairs `(a t, b t)` each generating a connected 4-regular circulant
factor has ecd index `2r + 1`. -/
theorem circulant_four_r_paired_connected_ecdIndex {n r : ℕ} [NeZero n]
    (hr : 1 ≤ r) (hodd : Odd n) (hn : 7 ≤ n) (hnr : 16 * (r - 1) < n)
    (a b : Fin r → ℕ)
    (hbounds : ∀ t : Fin r, 0 < a t ∧ a t < b t ∧ 2 * b t < n)
    (hdisj : ∀ t₁ t₂ : Fin r, t₁ ≠ t₂ →
      a t₁ ≠ a t₂ ∧ a t₁ ≠ b t₂ ∧ b t₁ ≠ a t₂ ∧ b t₁ ≠ b t₂)
    (hconn : ∀ t : Fin r, (circulantFour n (a t) (b t)).Connected) :
    ecdIndex
      (circulantGraph n
        (Finset.univ.biUnion (fun t : Fin r =>
          ({(a t : ZMod n), (b t : ZMod n)} : Finset (ZMod n))))) =
      ((2 * r + 1 : ℕ) : ℕ∞) :=
  circulant_four_r_paired_small_support_ecdIndex (B := 4) hr hodd
    (by omega : 4 * 4 * (r - 1) < n) a b hbounds hdisj fun t =>
      circulantFour_odd_connected_hasThreeEcd_support_le_four hodd hn
        (hbounds t).1 (hbounds t).2.1 (hbounds t).2.2 (hconn t)

/-- Generator-list form of `circulant_four_r_paired_connected_ecdIndex`: given an injective list
`g : Fin (2 * r) → ℕ` of generators in `(0, n / 2)` such that each consecutive pair
`(g (2 * t), g (2 * t + 1))` generates a connected 4-regular circulant, if `n ≥ 7` is odd and
`16 * (r - 1) < n`, then the `4r`-regular circulant generated by `g` has ecd index `2r + 1`. -/
theorem circulant_four_r_gen_list_connected_ecdIndex {n r : ℕ} [NeZero n]
    (hr : 1 ≤ r) (hodd : Odd n) (hn : 7 ≤ n) (hnr : 16 * (r - 1) < n)
    (g : Fin (2 * r) → ℕ)
    (hinj : Function.Injective g)
    (hbounds : ∀ i : Fin (2 * r), 0 < g i ∧ 2 * g i < n)
    (hconn : ∀ t : Fin r,
      (circulantFour n (g ⟨2 * t.val, by omega⟩) (g ⟨2 * t.val + 1, by omega⟩)).Connected) :
    ecdIndex (circulantGraph n (Finset.univ.image (fun i : Fin (2 * r) => (g i : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞) := by
  refine circulant_four_r_gen_list_ecdIndex (B := 4) hr hodd (by omega : 4 * 4 * (r - 1) < n)
    g hinj hbounds fun t => ?_
  let g0 := g ⟨2 * t.val, by omega⟩
  let g1 := g ⟨2 * t.val + 1, by omega⟩
  have hne : g0 ≠ g1 := fun heq => by
    have := congrArg Fin.val (hinj heq); dsimp only at this; omega
  have hb0 := hbounds ⟨2 * t.val, by omega⟩
  have hb1 := hbounds ⟨2 * t.val + 1, by omega⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact circulantFour_odd_connected_hasThreeEcd_support_le_four hodd hn
      hb0.1 hlt hb1.2 (hconn t)
  · rw [circulantFour_symm n g0 g1]
    have hconn' : (circulantFour n g1 g0).Connected := by
      rw [circulantFour_symm n g1 g0]; exact hconn t
    exact circulantFour_odd_connected_hasThreeEcd_support_le_four hodd hn
      hb1.1 hgt hb0.2 hconn'

/-- **Sharpened invertible `4r`-regular circulant ecd-index theorem (`n > 16(r - 1)`)**:
every simple `4r`-regular circulant graph of odd order `n ≥ 7` with `16 * (r - 1) < n` whose
`2r` generators are all coprime to `n` has ecd index `2r + 1` (improving the threshold from
`64 * (r - 1) < n` and Corollary 24's `36 * (r - 1) < n` to `16 * (r - 1) < n` without any
same-parity restriction). -/
theorem circulant_four_r_invertible_sixteen_ecdIndex {n r : ℕ} [NeZero n]
    (hr : 1 ≤ r) (hodd : Odd n) (hn : 7 ≤ n) (hnr : 16 * (r - 1) < n)
    (S : Finset ℕ) (hcard : S.card = 2 * r)
    (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < n ∧ Nat.Coprime x n) :
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞) := by
  refine circulant_four_r_finset_ecdIndex (B := 4) hr hodd (by omega : 4 * 4 * (r - 1) < n)
    S hcard (fun x hx => ⟨(hbounds x hx).1, (hbounds x hx).2.1⟩) ?_
  intro a ha b hb hab
  exact circulantFour_invertible_hasThreeEcd_support_le_four hodd hn
    (hbounds a ha).1 hab (hbounds b hb).2.1 (hbounds a ha).2.2 (hbounds b hb).2.2

/-- **Sharpened prime-order `4r`-regular circulant ecd-index theorem (`p > 16(r - 1)`)**:
every simple `4r`-regular circulant graph of prime order `p ≥ 7` with `16 * (r - 1) < p`
has ecd index `2r + 1` (covering every prime `p ≥ 17` for `r = 2`). -/
theorem circulant_four_r_prime_sixteen_ecdIndex {p r : ℕ} [NeZero p]
    (hr : 1 ≤ r) (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hpr : 16 * (r - 1) < p)
    (S : Finset ℕ) (hcard : S.card = 2 * r)
    (hbounds : ∀ x ∈ S, 0 < x ∧ 2 * x < p) :
    ecdIndex (circulantGraph p (S.image (fun x : ℕ => (x : ZMod p)))) =
      ((2 * r + 1 : ℕ) : ℕ∞) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  refine circulant_four_r_invertible_sixteen_ecdIndex hr hodd hp7 hpr S hcard ?_
  intro x hx
  have hxb := hbounds x hx
  refine ⟨hxb.1, hxb.2, ?_⟩
  have hndvd : ¬ p ∣ x := fun hdvd => by
    have hle := Nat.le_of_dvd hxb.1 hdvd
    omega
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm

end TruthMines.CirculantEvenCycles
