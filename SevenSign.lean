module
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
/-!
# The sign of the dyadic three-cycle for the seven-path lift

The estimate encloses the 3-digit, 11-image quadrature, including a
second-order allowance and a separate allowance for the omitted pairs.
The Green kernel asymptotics and the derivation of the Taylor and pairing
allowances are mathematical inputs to the application of this calculation.
-/
@[expose] public section
namespace SevenSign

def W : ℕ := 1000000

def den (x : ℤ) (p : ℕ) := Nat.sqrt (p*W*W) + if 0 ≤ x then 1 else 0

def mainFloor (x : ℤ) (p : ℕ) : ℤ :=
  (W*W*56*56 : ℕ) * x / (p*den x p : ℕ)

def taylorCeil (b : ℕ) := (W*3*56^4 + 16*b*b - 1) / (16*b*b)

theorem errUpper (b : ℕ) (hb : 0 < b) :
    (W:ℝ)*3*56^4/(16*b^2) ≤ (taylorCeil b:ℝ) := by
  have hc (m n : ℕ) (hn : 0 < n) : m ≤ (m+n-1)/n * n := by
    rw [mul_comm]
    have hv := Nat.div_add_mod (m+n-1) n
    have hw := Nat.mod_lt (m+n-1) hn
    omega
  rw [div_le_iff₀ (by positivity), pow_two (b:ℝ), ← mul_assoc 16]
  exact_mod_cast hc (W*3*56^4) (16*b*b) (by positivity)

theorem mainLower (x : ℤ) (p : ℕ) (hp : 0 < p) :
    (mainFloor x p:ℝ) ≤ (W:ℝ)*(56^2*x/(p*Real.sqrt p)) := by
  have hw : 0 < W := by decide
  let d := (p*W*W).sqrt
  have hle : d*d ≤ p*W*W := Nat.sqrt_le _
  have hd : 0 < d := by
    by_contra! hh
    have ht := Nat.lt_succ_sqrt (p*W*W)
    change p*W*W < (d+1)*(d+1) at ht
    have he : d=0 := by omega
    rw [he] at ht
    have : 0 < p*W*W := by positivity
    omega
  have hden : 0 < den x p := by
    unfold den
    exact Nat.add_pos_left hd _
  have hden' : 0 < (↑(p*den x p) : ℤ) := by positivity
  have hden'' : 0 < (p:ℝ) * den x p := by positivity
  have hlo : (mainFloor x p:ℝ) * (p * (den x p:ℝ)) ≤
      (W:ℝ)*W*56*56 * x := by
    exact_mod_cast (Int.ediv_mul_le ((W*W*56*56 : ℕ) * x) hden'.ne')
  refine ((le_div_iff₀ hden'').mpr hlo).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hden'' (by positivity)]
  have hsq : (Real.sqrt p * (W:ℝ))^2 = (p:ℝ)*W*W := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have hcmp : (x:ℝ) * (Real.sqrt p * W) ≤ x * (den x p:ℝ) := by
    rcases le_total 0 x with h|h
    · apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast h)
      have ht : (p:ℝ)*W*W ≤ (↑(d+1):ℝ) * ↑(d+1) := by
        exact_mod_cast (Nat.lt_succ_sqrt (p*W*W)).le
      rw [den,ite_eq_left h]
      change Real.sqrt _ * _ ≤ (↑(d+1):ℝ)
      nlinarith [show (0:ℝ) ≤ ↑(d+1) by positivity]
    · rcases lt_or_eq_of_le h with h|h
      · apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast h.le)
        rw [den,ite_eq_right (not_le.mpr h),add_zero]
        change (d:ℝ) ≤ _
        have ht : (d:ℝ)*d ≤ (p:ℝ)*W*W := by exact_mod_cast hle
        nlinarith [show (0:ℝ) ≤ Real.sqrt p * W by positivity]
      · subst x; simp
  convert mul_le_mul_of_nonneg_left hcmp
    (show 0 ≤ (W:ℝ)*56^2*p by positivity) using 1 <;> ring


def radiusSq (q x y z : ℤ) := ((q-x)*(q-x)+(56+y)*(56+y)+z*z).toNat

def radMin (q : ℤ) (p : ℕ) := max (2*(q*q).toNat) (3*p-588)

def element (q x y z : ℤ) : ℤ :=
  let p := radiusSq q x y z
  mainFloor (q-x) p - (taylorCeil (radMin q p) : ℤ)

noncomputable def term (q x y z : ℤ) : ℝ :=
  let p := (radiusSq q x y z : ℝ)
  let b := (radMin q (radiusSq q x y z) : ℝ)
  56^2*(q-x:ℤ) / (p*Real.sqrt p) - 3*56^4/(16*b^2)

theorem conservative (q x y z : ℤ) (hq : q ≠ 0) (hy : -49 ≤ y) :
    (element q x y z:ℝ) ≤ W * term q x y z := by
  have hp : 0 < radiusSq q x y z := by
    unfold radiusSq
    have ht : 0 < (56+y)*(56+y) := mul_pos (by omega) (by omega)
    have hl : 0 < (q-x)*(q-x)+(56+y)*(56+y)+z*z := by
      linarith [mul_self_nonneg (q-x),mul_self_nonneg z]
    omega
  have hb : 0 < radMin q (radiusSq q x y z) := by
    have hpos := mul_self_pos.mpr hq
    exact lt_of_lt_of_le (by omega) (le_max_left _ _)
  unfold term element
  push_cast
  rw [mul_sub]
  exact sub_le_sub (by simpa only [Int.cast_sub] using mainLower (q-x) _ hp) (by rw [← mul_div_assoc, ← mul_assoc]; exact errUpper _ hb)

def digits {α : Type} [Add α] (s : ℤ) (f : ℤ → ℤ → ℤ → α) (x y z : ℤ) : α :=
  f x y z + f x y z + f (x+s) y z + f (x-s) y z +
    f x (y+s) z + f x (y-s) z + f x y (z+s) + f x y (z-s)

private theorem digits_le {f : ℤ → ℤ → ℤ → ℤ} {g : ℤ → ℤ → ℤ → ℝ}
    (s : ℤ) (hs : 0 ≤ s) (r : ℤ)
    (h : ∀ x y z, r ≤ y → (f x y z:ℝ) ≤ W * g x y z)
    (x y z : ℤ) (hy : r+s ≤ y) :
    ((digits s f x y z:ℤ):ℝ) ≤ W*digits s g x y z := by
  unfold digits
  push_cast
  simp only [mul_add]
  repeat' first | apply add_le_add | exact h _ _ _ (by omega)

def quadrature {α : Type} [Add α] (f : ℤ → ℤ → ℤ → ℤ → α) (a l : ℤ) : α :=
  digits 28 (digits 14 (digits 7 (f (8*(a-14*l))))) 0 0 0

theorem quadrature_le (a l : ℤ) (ha : a = 2 ∨ a = 4 ∨ a = -6) :
    ((quadrature element a l:ℤ):ℝ) ≤ W*quadrature term a l := by
  have hq : 8*(a-14*l) ≠ 0 := by omega
  unfold quadrature
  exact digits_le 28 (by decide) (-28) (digits_le 14 (by decide) (-42)
    (digits_le 7 (by decide) (-49) (fun x y z => conservative _ x y z hq))) 0 0 0 (by decide)

def period {α : Type} [Add α] (f : ℤ → ℤ → ℤ → ℤ → α) (a : ℤ) : α :=
  let F := quadrature f a
  F (-5) + F (-4) + F (-3) + F (-2) + F (-1) + F 0 + F 1 + F 2 + F 3 + F 4 + F 5

theorem period_le (a : ℤ) (ha : a = 2 ∨ a = 4 ∨ a = -6) :
    ((period element a:ℤ):ℝ) ≤ W*period term a := by
  unfold period
  push_cast
  simp only [mul_add]
  repeat' first | apply add_le_add | exact quadrature_le _ _ ha

def enclosed {α : Type} [Add α] (f : ℤ → ℤ → ℤ → ℤ → α) : α :=
  period f 2 + period f 4 + period f (-6)

theorem enclosed_le : ((enclosed element:ℤ):ℝ) ≤ W*enclosed term := by
  unfold enclosed
  push_cast
  simp only [mul_add]
  exact add_le_add (add_le_add (period_le _ (by decide)) (period_le _ (by decide)))
    (period_le _ (by decide))


theorem total : enclosed element = 116055335 := by decide +kernel

/-- A strict margin for the real quadrature after both allowances. -/
theorem lower : 13/100 < enclosed term / 8^3 - 3 * (1/5^3 + 1/(2*5^2)) := by
  have h := enclosed_le
  rw [total] at h
  norm_num [W] at h
  linarith

end SevenSign
