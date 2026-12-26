module

public import TruthMines.Results.HadamardMaximalDeterminant.CyclicEvaluation

/-!
# An exact integer test for the nonzero Fourier product

For a length-m integer vector c, take P with nonnegative coefficients c(s) + 2.
At each nontrivial m-th root the shift by 2 disappears. To certify that
F(X) = ∏_{t=1}^{m-1} P(X^t) takes value D at a primitive m-th root, we check

    X F Y + D Y = F Y + X D Y    modulo X^m - 1,

where Y = ∏_{1 < t < m, t ∣ m} (1 - X^t + ∑_{j=0}^{m-1} X^j).
Each factor of Y is nonzero at a primitive root. The factors remove the
nontrivial roots of smaller order, which matter for composite m. Multiplying
by X - 1 removes the root 1. Both sides have nonnegative coefficients and the
same computable mass, so one packed integer congruence suffices.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.HadamardMaximalDeterminant.Cyclic

variable {m B : ℕ} [NeZero m]

private theorem column_zero (t : Fin m) (ht : t ≠ 0) :
    ∑ j : Fin m, dftRoot m ^ (j.val * t.val) = 0 := by
  simpa [ht, dftMatrix] using sum_dftMatrix_col t

private theorem root_ne (t : Fin m) (ht : t ≠ 0) : dftRoot m ^ t.val ≠ 1 := by
  intro h
  have he := column_zero t ht
  simp_rw [Nat.mul_comm _ t.val, pow_mul, h, one_pow] at he
  simp [NeZero.ne m] at he

def mask (m B t : ℕ) : ℕ :=
  Nat.add 1 (Nat.sub (total (Nat.pow B) m) (Nat.pow B t))

private theorem mask_enc (hm : 1 < m) (hb : 0 < B) (t : Fin m) :
    Enc m B m (mask m B t.val) (1 - dftRoot m ^ t.val) := by
  let c (i : Fin m) := if i = t then 0 else 1
  have hs {R : Type} [AddCommMonoid R] (f : Fin m → R) :
      (∑ i, if i = t then 0 else f i) + f t = ∑ i, f i := by
    have hs : (∑ i, if i = t then f i else 0) = f t := by simp
    rw [← hs]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
  have hw : 1 + ∑ i, c i = m := by
    rw [add_comm]
    simpa [c] using hs (fun _ => (1 : ℕ))
  have hz : (1 : ℂ) + (∑ i, (c i : ℂ) * dftRoot m ^ i.val) = 1 - dftRoot m ^ t.val := by
    have hu := column_zero (⟨1, hm⟩ : Fin m) (by intro h; exact Nat.one_ne_zero (congrArg Fin.val h))
    change (∑ j : Fin m, dftRoot m ^ (j.val * 1)) = 0 at hu
    simp only [mul_one] at hu
    have ht := hs (fun i => dftRoot m ^ i.val)
    rw [hu] at ht
    simp only [c, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_one, ite_mul, zero_mul, one_mul]
    rw [eq_neg_of_add_eq_zero_left ht, sub_eq_add_neg]
  have h := (constant (m := m) hb 1).add
    (Enc.sum Finset.univ fun i => monomial (m := m) hb (c i) i.val)
  rw [hw, Nat.cast_one, hz] at h
  have hB := hs (fun i => B ^ i.val)
  unfold mask
  rw [total_eq]
  simp only [Nat.pow_eq, ← hB]
  simpa [c, ite_mul] using h

/-- Pack P(X^t) after reducing its exponents modulo m. -/
def factor (m B : ℕ) (p : ℕ → ℕ) (t : ℕ) : ℕ :=
  total (fun j => if Nat.beq (p j) 0 then 0 else
    Nat.mul (p j) (Nat.pow B (Nat.mod (Nat.mul j t) m))) m

private theorem factor_enc (hb : 0 < B) (p : ℕ → ℕ) (c : Fin m → ℤ)
    (hp : ∀ i : Fin m, (p i.val : ℤ) = c i + 2) (t : Fin m) (ht : t ≠ 0) :
    Enc m B (total p m) (factor m B p t.val) (dftVector m c t) := by
  have hz : ∑ i : Fin m, (p i.val : ℂ) * dftRoot m ^ ((i.val * t.val) % m) =
      dftVector m c t := by
    have hpc (i : Fin m) : (p i.val : ℂ) = (c i : ℂ) + 2 := by exact_mod_cast hp i
    simp_rw [hpc, dftRoot_pow_mod, add_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, column_zero t ht, mul_zero, add_zero, dftVector]
  have h := Enc.sum Finset.univ fun i : Fin m =>
    monomial (m := m) hb (p i.val) ((i.val * t.val) % m)
  rw [hz] at h
  unfold factor
  rw [total_eq, total_eq]
  convert h using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if (p i.val == 0) then 0 else p i.val * B ^ ((i.val * t.val) % m)) = _
  by_cases h0 : p i.val = 0 <;> simp [h0]

/-- Exponents t = i+1 for the mask. Only nontrivial proper divisors are needed.
Soundness uses only that each t lies between 1 and k. -/
def maskIndices (k : ℕ) : List (Fin k) :=
  (List.finRange k).filter (fun i =>
    Bool.and (!(Nat.beq i.val 0)) (Nat.beq (Nat.mod (Nat.add k 1) (Nat.add i.val 1)) 0))

def maskFactor (k B i : ℕ) : ℕ :=
  match (maskIndices k)[i]? with
  | none => 1
  | some j => mask (Nat.add k 1) B (Nat.add j.val 1)

def checkProduct (k : ℕ) (p : ℕ → ℕ) (D : ℕ) : Bool :=
  let m := Nat.add k 1
  let l := (maskIndices k).length
  let B := Nat.add (Nat.mul (Nat.add (Nat.pow (total p m) k) D) (Nat.pow m l)) 2
  let q := Nat.sub (Nat.pow B m) 1
  let F := productMod q (fun i => factor m B p (Nat.add i 1)) k
  let Y := productMod q (maskFactor k B) l
  Nat.beq (Nat.mod (Nat.mul (Nat.add (Nat.mul B F) D) Y) q)
    (Nat.mod (Nat.mul (Nat.add F (Nat.mul B D)) Y) q)

theorem product_of_check {k : ℕ} (hk : 0 < k) {p : ℕ → ℕ} {D : ℕ}
    (c : Fin (k + 1) → ℤ) (hp : ∀ i : Fin (k + 1), (p i.val : ℤ) = c i + 2)
    (h : checkProduct k p D = true) :
    ∏ t : Fin k, dftVector (k + 1) c t.succ = (D : ℂ) := by
  let m := k + 1
  let w := total p m ^ k
  let l := (maskIndices k).length
  let t (i : Fin l) := ((maskIndices k).get i).succ
  let B := (w + D) * m ^ l + 2
  have hb : 0 < B := by unfold B; omega
  have hF := product_enc (m := k + 1) hb k (fun i => factor m B p (i + 1))
    (fun t => dftVector m c t.succ) (fun t => factor_enc hb p c hp _ t.succ_ne_zero)
  have hY := product_enc (m := k + 1) hb l (maskFactor k B)
    (fun i => 1 - dftRoot m ^ (t i).val) (w := m) (by
      intro i
      unfold maskFactor
      rw [List.getElem?_eq_getElem i.isLt]
      exact mask_enc (by omega) hb (t i))
  have hX : Enc (k + 1) B 1 B (dftRoot m) := by
    simpa [m] using monomial (m := k + 1) hb 1 1
  have hD := constant (m := k + 1) hb D
  have hl := (((hX.mul hF hb).add hD).mul hY hb)
  have hr := ((hF.add (hX.mul hD hb)).mul hY hb)
  have he := hl.unique hr (by simp only [one_mul]; exact Nat.lt_succ_self _)
    (by simp only [one_mul]; exact Nat.lt_succ_self _) (Nat.eq_of_beq_eq_true h)
  have hy : (∏ i : Fin l, (1 - dftRoot m ^ (t i).val)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      sub_ne_zero.mpr (root_ne (t i) (Fin.succ_ne_zero _)).symm
  have hx : dftRoot m - 1 ≠ 0 := by
    have ht := root_ne (Fin.succ (⟨0, hk⟩ : Fin k)) (Fin.succ_ne_zero _)
    simpa [m, sub_ne_zero] using ht
  apply mul_left_cancel₀ hx
  linear_combination mul_right_cancel₀ hy he

end TruthMines.Results.HadamardMaximalDeterminant.Cyclic
