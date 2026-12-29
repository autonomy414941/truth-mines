module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A rational interval proof on the middle range of coefficient ratios

The four charts below have positive coordinates in the unit square. Their
hypotheses express the order and size conditions together with the inequality
forced by the two logarithmic scales. Dyadic integer bisection verifies the
same homogeneous degree-twelve inequality on all four charts.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

namespace SingletonFifthCompact

/-- An integer-scaled interval `[lo/den, hi/den]` with positive denominator. -/
private structure SInt where
  lo : ℕ
  hi : ℕ
  den : ℕ

private structure Encl (I : SInt) (x : ℝ) : Prop where
  pos : 0 < I.den
  lo : (I.lo : ℝ) ≤ x * I.den
  hi : x * I.den ≤ I.hi

private structure NBox where
  lo : ℕ
  hi : ℕ

private structure NEncl (B : NBox) (x : ℝ) : Prop where
  lo : (B.lo : ℝ) ≤ x
  hi : x ≤ B.hi

private theorem encl_pow {I : SInt} {x : ℝ} (h : Encl I x) (n : ℕ) :
    NEncl ⟨I.lo ^ n, I.hi ^ n⟩ ((x * I.den) ^ n) := by
  have hx : 0 ≤ x * I.den := le_trans (Nat.cast_nonneg _) h.lo
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) h.lo n
  · simpa only [Nat.cast_pow] using pow_le_pow_left₀ hx h.hi n

private theorem nencl_mul {A B : NBox} {x y : ℝ} (hx : NEncl A x) (hy : NEncl B y) :
    NEncl ⟨A.lo * B.lo, A.hi * B.hi⟩ (x * y) := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hx.lo
  have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg _) hy.lo
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_mul] using mul_le_mul hx.lo hy.lo (Nat.cast_nonneg _) hx0
  · simpa only [Nat.cast_mul] using mul_le_mul hx.hi hy.hi hy0 (le_trans hx0 hx.hi)

private theorem nencl_add {A B : NBox} {x y : ℝ} (hx : NEncl A x) (hy : NEncl B y) :
    NEncl ⟨A.lo + B.lo, A.hi + B.hi⟩ (x + y) :=
  ⟨by simpa only [Nat.cast_add] using add_le_add hx.lo hy.lo,
   by simpa only [Nat.cast_add] using add_le_add hx.hi hy.hi⟩

private theorem nencl_const (n : ℕ) : NEncl ⟨n, n⟩ (n : ℝ) := ⟨le_rfl, le_rfl⟩

private def gapHi (A B : NBox) : ℕ := max (A.hi - B.lo) (B.hi - A.lo)

private theorem abs_sub_le_gapHi {A B : NBox} {x y : ℝ} (hx : NEncl A x) (hy : NEncl B y) :
    |x - y| ≤ (gapHi A B : ℝ) := by
  apply abs_le.mpr
  have h1 : (A.hi : ℝ) - B.lo ≤ (gapHi A B : ℝ) := by
    have : A.hi - B.lo ≤ gapHi A B := le_max_left _ _
    have hcast : ((A.hi - B.lo : ℕ) : ℝ) ≤ (gapHi A B : ℝ) := by exact_mod_cast this
    by_cases hle : B.lo ≤ A.hi
    · rwa [Nat.cast_sub hle] at hcast
    · have : (A.hi : ℝ) - B.lo ≤ 0 := by
        have : A.hi ≤ B.lo := by omega
        linarith [show (A.hi : ℝ) ≤ B.lo by exact_mod_cast this]
      exact this.trans (Nat.cast_nonneg _)
  have h2 : (B.hi : ℝ) - A.lo ≤ (gapHi A B : ℝ) := by
    have : B.hi - A.lo ≤ gapHi A B := le_max_right _ _
    have hcast : ((B.hi - A.lo : ℕ) : ℝ) ≤ (gapHi A B : ℝ) := by exact_mod_cast this
    by_cases hle : A.lo ≤ B.hi
    · rwa [Nat.cast_sub hle] at hcast
    · have : (B.hi : ℝ) - A.lo ≤ 0 := by
        have : B.hi ≤ A.lo := by omega
        linarith [show (B.hi : ℝ) ≤ A.lo by exact_mod_cast this]
      exact this.trans (Nat.cast_nonneg _)
  constructor <;> linarith [hx.lo, hx.hi, hy.lo, hy.hi]

inductive Chart where
  | below | mixedSmall | mixedLarge | above
  deriving DecidableEq

/-- The homogeneous expression controlled on each chart. -/
def Bound (a b c : ℝ) : Prop :=
  ((a+b)*|a-c| * |b-c| * |a+b-c|)^3 ≤ 59*(a*b*c)^4

private theorem bound_of_scale {a b c s : ℝ} (hs : 0 < s) (h : Bound (s * a) (s * b) (s * c)) :
    Bound a b c := by
  unfold Bound at h ⊢
  have hs12 : 0 < s ^ 12 := pow_pos hs 12
  have hl : ((s * a + s * b) * |s * a - s * c| * |s * b - s * c| * |s * a + s * b - s * c|) ^ 3 =
      s ^ 12 * ((a + b) * |a - c| * |b - c| * |a + b - c|) ^ 3 := by
    rw [← mul_add, ← mul_sub, ← mul_sub, ← mul_sub,
      abs_mul, abs_mul, abs_mul, abs_of_pos hs]
    ring
  have hr : 59 * (s * a * (s * b) * (s * c)) ^ 4 = s ^ 12 * (59 * (a * b * c) ^ 4) := by ring
  rw [hl, hr] at h
  exact (mul_le_mul_iff_right₀ hs12).mp h

private def boxOk (A B C : NBox) : Bool :=
  let AB : NBox := ⟨A.lo + B.lo, A.hi + B.hi⟩
  let lhs := (AB.hi * gapHi A C * gapHi B C * gapHi AB C) ^ 3
  let rhs := 59 * (A.lo * B.lo * C.lo) ^ 4
  decide (8 * A.hi < C.lo ∨ 4 * C.hi < B.lo ∨ B.hi < A.lo ∨ lhs ≤ rhs)

private theorem boxOk_sound {A B C : NBox} {a b c : ℝ}
    (ha : NEncl A a) (hb : NEncl B b) (hc : NEncl C c)
    (hs : c ≤ 8 * a) (ho : a ≤ b) (hbb : b ≤ 4 * c)
    (hok : boxOk A B C = true) : Bound a b c := by
  have ha0 : 0 ≤ a := le_trans (Nat.cast_nonneg _) ha.lo
  have hb0 : 0 ≤ b := le_trans (Nat.cast_nonneg _) hb.lo
  have hc0 : 0 ≤ c := le_trans (Nat.cast_nonneg _) hc.lo
  unfold boxOk at hok
  rcases of_decide_eq_true hok with h1 | h2 | h3 | h4
  · have : (8 * A.hi : ℝ) < C.lo := by exact_mod_cast h1
    linarith [ha.hi, hc.lo]
  · have : (4 * C.hi : ℝ) < B.lo := by exact_mod_cast h2
    linarith [hc.hi, hb.lo]
  · have : (B.hi : ℝ) < A.lo := by exact_mod_cast h3
    linarith [hb.hi, ha.lo]
  · unfold Bound
    have hab := nencl_add ha hb
    have g1 := abs_sub_le_gapHi ha hc
    have g2 := abs_sub_le_gapHi hb hc
    have g3 := abs_sub_le_gapHi hab hc
    have hprod_le : (a + b) * |a - c| * |b - c| * |a + b - c| ≤
        (((A.hi + B.hi) * gapHi A C * gapHi B C * gapHi ⟨A.lo + B.lo, A.hi + B.hi⟩ C : ℕ) : ℝ) := by
      push_cast
      have : 0 ≤ a + b := add_nonneg ha0 hb0
      have : 0 ≤ |a - c| := abs_nonneg _
      have : 0 ≤ |b - c| := abs_nonneg _
      have : 0 ≤ |a + b - c| := abs_nonneg _
      have hab_hi : a + b ≤ (A.hi : ℝ) + B.hi := by simpa [Nat.cast_add] using hab.hi
      gcongr
    have hlhs : ((a + b) * |a - c| * |b - c| * |a + b - c|) ^ 3 ≤
        ((((A.hi + B.hi) * gapHi A C * gapHi B C * gapHi ⟨A.lo + B.lo, A.hi + B.hi⟩ C) ^ 3 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) hprod_le 3
    have hrhs : ((59 * (A.lo * B.lo * C.lo) ^ 4 : ℕ) : ℝ) ≤ 59 * (a * b * c) ^ 4 := by
      push_cast
      have : (A.lo : ℝ) * B.lo * C.lo ≤ a * b * c := by
        have h1 := (nencl_mul (nencl_mul ha hb) hc).lo
        simpa [Nat.cast_mul] using h1
      have := pow_le_pow_left₀ (by positivity) this 4
      linarith
    have hmid : ((((A.hi + B.hi) * gapHi A C * gapHi B C * gapHi ⟨A.lo + B.lo, A.hi + B.hi⟩ C) ^ 3 : ℕ) : ℝ) ≤
        ((59 * (A.lo * B.lo * C.lo) ^ 4 : ℕ) : ℝ) := by exact_mod_cast h4
    exact hlhs.trans (hmid.trans hrhs)

private def ok (chart : Chart) (I J : SInt) : Bool :=
  match chart with
  | .below =>
    let dq8 := I.den ^ 8; let dz2 := J.den ^ 2
    let dq5 := I.den ^ 5
    decide (I.hi ^ 5 * J.den + J.hi * dq5 < dq5 * J.den) ||
    boxOk ⟨I.lo ^ 8 * dz2, I.hi ^ 8 * dz2⟩ ⟨J.lo ^ 2 * dq8, J.hi ^ 2 * dq8⟩ ⟨dq8 * dz2, dq8 * dz2⟩
  | .mixedSmall =>
    let dq8 := I.den ^ 8; let dz3 := J.den ^ 3
    let dq5 := I.den ^ 5
    decide (J.hi * I.den < I.lo * J.den ∨ I.hi ^ 5 * dz3 + J.hi ^ 3 * dq5 < dq5 * dz3) ||
    boxOk ⟨I.lo ^ 8 * J.lo ^ 3, I.hi ^ 8 * J.hi ^ 3⟩ ⟨dq8 * dz3, dq8 * dz3⟩ ⟨J.lo ^ 3 * dq8, J.hi ^ 3 * dq8⟩
  | .mixedLarge =>
    let dq8 := I.den ^ 8; let dz3 := J.den ^ 3
    let dq4 := I.den ^ 4; let dz5 := J.den ^ 5
    decide (I.hi * J.den < J.lo * I.den ∨ J.hi ^ 5 * dq4 + I.hi ^ 4 * dz5 < dz5 * dq4) ||
    boxOk ⟨I.lo ^ 8 * J.lo ^ 3, I.hi ^ 8 * J.hi ^ 3⟩ ⟨dq8 * dz3, dq8 * dz3⟩ ⟨J.lo ^ 3 * dq8, J.hi ^ 3 * dq8⟩
  | .above =>
    let dq3 := I.den ^ 3; let dz3 := J.den ^ 3; let dz5 := J.den ^ 5
    decide (J.hi ^ 5 * dq3 + I.hi ^ 3 * dz5 < dz5 * dq3) ||
    boxOk ⟨J.lo ^ 3 * dq3, J.hi ^ 3 * dq3⟩ ⟨I.lo ^ 3 * dz3, I.hi ^ 3 * dz3⟩ ⟨I.lo ^ 3 * J.lo ^ 3, I.hi ^ 3 * J.hi ^ 3⟩

private def left (I : SInt) : SInt := ⟨2 * I.lo, I.lo + I.hi, 2 * I.den⟩
private def right (I : SInt) : SInt := ⟨I.lo + I.hi, 2 * I.hi, 2 * I.den⟩

private theorem bisect {I : SInt} {x : ℝ} (h : Encl I x) :
    Encl (left I) x ∨ Encl (right I) x := by
  rcases le_total (x * (2 * I.den : ℕ)) ((I.lo + I.hi : ℕ) : ℝ) with hl | hr
  · left
    refine ⟨by have := h.pos; dsimp [left]; omega, ?_, hl⟩
    dsimp [left]; push_cast; linarith [h.lo]
  · right
    refine ⟨by have := h.pos; dsimp [right]; omega, hr, ?_⟩
    dsimp [right]; push_cast; linarith [h.hi]

private def check (chart : Chart) : ℕ → SInt → SInt → Bool
  | 0, I, J => ok chart I J
  | n + 1, I, J =>
    if ok chart I J then true
    else if (I.hi - I.lo) * J.den ≥ (J.hi - J.lo) * I.den then
      check chart n (left I) J && check chart n (right I) J
    else
      check chart n I (left J) && check chart n I (right J)

private theorem check_sound {chart : Chart} {n : ℕ} {I J : SInt} {q z : ℝ}
    {P : Prop} (hq : Encl I q) (hz : Encl J z)
    (hok : ∀ I' J', Encl I' q → Encl J' z → ok chart I' J' = true → P)
    (h : check chart n I J = true) : P := by
  induction n generalizing I J with
  | zero => exact hok I J hq hz h
  | succ n ih =>
    simp only [check] at h
    split at h
    · exact hok I J hq hz (by assumption)
    · split at h
      · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
        exact (bisect hq).elim (fun hi => ih hi hz hl) (fun hi => ih hi hz hr)
      · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
        exact (bisect hz).elim (fun hi => ih hq hi hl) (fun hi => ih hq hi hr)

private theorem checked_below : check .below 15 ⟨3, 4, 4⟩ ⟨1, 3, 3⟩ = true := by decide +kernel
private theorem checked_mixedSmall : check .mixedSmall 15 ⟨3, 4, 4⟩ ⟨3, 5, 5⟩ = true := by decide +kernel
private theorem checked_mixedLarge : check .mixedLarge 15 ⟨3, 4, 4⟩ ⟨3, 5, 5⟩ = true := by decide +kernel
private theorem checked_above : check .above 15 ⟨3, 5, 5⟩ ⟨3, 5, 5⟩ = true := by decide +kernel

theorem below {q z : ℝ} (hq : 3/4 ≤ q ∧ q ≤ 1) (hz : 1/3 ≤ z ∧ z ≤ 1)
    (hs : 1 ≤ 8*q^8) (ho : q^8 ≤ z^2) (hb : z^2 ≤ 4*1) (hc : 1 ≤ q^5+z) :
    Bound (q^8) (z^2) 1 := by
  have hi : Encl ⟨3, 4, 4⟩ q := ⟨by decide, by push_cast; linarith [hq.1], by push_cast; linarith [hq.2]⟩
  have hj : Encl ⟨1, 3, 3⟩ z := ⟨by decide, by push_cast; linarith [hz.1], by push_cast; linarith [hz.2]⟩
  refine check_sound hi hj ?_ checked_below
  intro I J hI hJ hok
  have hdq : (0 : ℝ) < I.den := by exact_mod_cast hI.pos
  have hdz : (0 : ℝ) < J.den := by exact_mod_cast hJ.pos
  rcases Bool.or_eq_true_iff.mp hok with hbad | hbox
  · exfalso
    have hlt : ((I.hi ^ 5 * J.den + J.hi * I.den ^ 5 : ℕ) : ℝ) < ((I.den ^ 5 * J.den : ℕ) : ℝ) := by
      exact_mod_cast of_decide_eq_true hbad
    have hq5 := (encl_pow hI 5).hi
    have hmul : (I.den : ℝ) ^ 5 * J.den ≤ (q * I.den) ^ 5 * J.den + z * J.den * I.den ^ 5 := by
      have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ I.den ^ 5 * J.den)
      linarith [show (q ^ 5 + z) * (I.den ^ 5 * J.den) = (q * I.den) ^ 5 * J.den + z * J.den * I.den ^ 5 by ring]
    push_cast at hlt
    have h1 : (q * I.den) ^ 5 * J.den ≤ I.hi ^ 5 * J.den := by
      have hq5' : (q * I.den) ^ 5 ≤ (I.hi : ℝ) ^ 5 := by simpa [mul_pow, Nat.cast_pow] using hq5
      exact mul_le_mul_of_nonneg_right hq5' hdz.le
    have h2 : z * J.den * I.den ^ 5 ≤ J.hi * I.den ^ 5 := by
      exact mul_le_mul_of_nonneg_right hJ.hi (by positivity)
    linarith
  · let s : ℝ := (I.den : ℝ) ^ 8 * (J.den : ℝ) ^ 2
    have hspos : 0 < s := by positivity
    apply bound_of_scale hspos
    have hA : NEncl ⟨I.lo ^ 8 * J.den ^ 2, I.hi ^ 8 * J.den ^ 2⟩ (s * q ^ 8) := by
      have := nencl_mul (encl_pow hI 8) (nencl_const (J.den ^ 2))
      simpa [s, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
    have hB : NEncl ⟨J.lo ^ 2 * I.den ^ 8, J.hi ^ 2 * I.den ^ 8⟩ (s * z ^ 2) := by
      have := nencl_mul (encl_pow hJ 2) (nencl_const (I.den ^ 8))
      simpa [s, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
    have hC : NEncl ⟨I.den ^ 8 * J.den ^ 2, I.den ^ 8 * J.den ^ 2⟩ (s * 1) := by
      have := nencl_const (I.den ^ 8 * J.den ^ 2)
      simpa [s, Nat.cast_mul, Nat.cast_pow] using this
    exact boxOk_sound hA hB hC (by nlinarith) (by nlinarith) (by nlinarith) hbox

theorem mixedSmall {q z : ℝ} (hq : 3/4 ≤ q ∧ q ≤ 1) (hz : 3/5 ≤ z ∧ z ≤ 1)
    (hs : z^3 ≤ 8*(q^8*z^3)) (ho : q^8*z^3 ≤ 1) (hb : 1 ≤ 4*z^3)
    (hr : q ≤ z) (hc : 1 ≤ q^5+z^3) :
    Bound (q^8*z^3) 1 (z^3) := by
  have hi : Encl ⟨3, 4, 4⟩ q := ⟨by decide, by push_cast; linarith [hq.1], by push_cast; linarith [hq.2]⟩
  have hj : Encl ⟨3, 5, 5⟩ z := ⟨by decide, by push_cast; linarith [hz.1], by push_cast; linarith [hz.2]⟩
  refine check_sound hi hj ?_ checked_mixedSmall
  intro I J hI hJ hok
  have hdq : (0 : ℝ) < I.den := by exact_mod_cast hI.pos
  have hdz : (0 : ℝ) < J.den := by exact_mod_cast hJ.pos
  rcases Bool.or_eq_true_iff.mp hok with hbad | hbox
  · exfalso
    rcases of_decide_eq_true hbad with h1 | h2
    · have hlt : (J.hi : ℝ) * I.den < I.lo * J.den := by exact_mod_cast h1
      have : (I.lo : ℝ) * J.den ≤ q * I.den * J.den := mul_le_mul_of_nonneg_right hI.lo hdz.le
      have : q * I.den * J.den ≤ z * J.den * I.den := by
        have := mul_le_mul_of_nonneg_right hr (mul_nonneg hdq.le hdz.le)
        linarith
      have : z * J.den * I.den ≤ J.hi * I.den := mul_le_mul_of_nonneg_right hJ.hi hdq.le
      linarith
    · have hlt : ((I.hi ^ 5 * J.den ^ 3 + J.hi ^ 3 * I.den ^ 5 : ℕ) : ℝ) < ((I.den ^ 5 * J.den ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast h2
      have hq5 := (encl_pow hI 5).hi
      have hz3 := (encl_pow hJ 3).hi
      have hmul : (I.den : ℝ) ^ 5 * J.den ^ 3 ≤ (q * I.den) ^ 5 * J.den ^ 3 + (z * J.den) ^ 3 * I.den ^ 5 := by
        have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ I.den ^ 5 * J.den ^ 3)
        linarith [show (q ^ 5 + z ^ 3) * (I.den ^ 5 * J.den ^ 3) =
          (q * I.den) ^ 5 * J.den ^ 3 + (z * J.den) ^ 3 * I.den ^ 5 by ring]
      push_cast at hlt
      have h1 : (q * I.den) ^ 5 * J.den ^ 3 ≤ I.hi ^ 5 * J.den ^ 3 :=
        mul_le_mul_of_nonneg_right (by simpa [mul_pow, Nat.cast_pow] using hq5) (by positivity)
      have h2 : (z * J.den) ^ 3 * I.den ^ 5 ≤ J.hi ^ 3 * I.den ^ 5 :=
        mul_le_mul_of_nonneg_right (by simpa [mul_pow, Nat.cast_pow] using hz3) (by positivity)
      linarith
  · let s : ℝ := (I.den : ℝ) ^ 8 * (J.den : ℝ) ^ 3
    have hspos : 0 < s := by positivity
    apply bound_of_scale hspos
    have hA : NEncl ⟨I.lo ^ 8 * J.lo ^ 3, I.hi ^ 8 * J.hi ^ 3⟩ (s * (q ^ 8 * z ^ 3)) := by
      have := nencl_mul (encl_pow hI 8) (encl_pow hJ 3)
      simpa [s, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
    have hB : NEncl ⟨I.den ^ 8 * J.den ^ 3, I.den ^ 8 * J.den ^ 3⟩ (s * 1) := by
      have := nencl_const (I.den ^ 8 * J.den ^ 3)
      simpa [s, Nat.cast_mul, Nat.cast_pow] using this
    have hC : NEncl ⟨J.lo ^ 3 * I.den ^ 8, J.hi ^ 3 * I.den ^ 8⟩ (s * z ^ 3) := by
      have := nencl_mul (encl_pow hJ 3) (nencl_const (I.den ^ 8))
      simpa [s, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
    exact boxOk_sound hA hB hC (by nlinarith) (by nlinarith) (by nlinarith) hbox

theorem mixedLarge {q z : ℝ} (hq : 3/4 ≤ q ∧ q ≤ 1) (hz : 3/5 ≤ z ∧ z ≤ 1)
    (hs : z^3 ≤ 8*(q^8*z^3)) (ho : q^8*z^3 ≤ 1) (hb : 1 ≤ 4*z^3)
    (hr : z ≤ q) (hc : 1 ≤ z^5+q^4) :
    Bound (q^8*z^3) 1 (z^3) := by
  have hi : Encl ⟨3, 4, 4⟩ q := ⟨by decide, by push_cast; linarith [hq.1], by push_cast; linarith [hq.2]⟩
  have hj : Encl ⟨3, 5, 5⟩ z := ⟨by decide, by push_cast; linarith [hz.1], by push_cast; linarith [hz.2]⟩
  refine check_sound hi hj ?_ checked_mixedLarge
  intro I J hI hJ hok
  have hdq : (0 : ℝ) < I.den := by exact_mod_cast hI.pos
  have hdz : (0 : ℝ) < J.den := by exact_mod_cast hJ.pos
  rcases Bool.or_eq_true_iff.mp hok with hbad | hbox
  · exfalso
    rcases of_decide_eq_true hbad with h1 | h2
    · have hlt : (I.hi : ℝ) * J.den < J.lo * I.den := by exact_mod_cast h1
      have : (J.lo : ℝ) * I.den ≤ z * J.den * I.den := mul_le_mul_of_nonneg_right hJ.lo hdq.le
      have : z * J.den * I.den ≤ q * I.den * J.den := by
        have := mul_le_mul_of_nonneg_right hr (mul_nonneg hdq.le hdz.le)
        linarith
      have : q * I.den * J.den ≤ I.hi * J.den := mul_le_mul_of_nonneg_right hI.hi hdz.le
      linarith
    · have hlt : ((J.hi ^ 5 * I.den ^ 4 + I.hi ^ 4 * J.den ^ 5 : ℕ) : ℝ) < ((J.den ^ 5 * I.den ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast h2
      have hz5 := (encl_pow hJ 5).hi
      have hq4 := (encl_pow hI 4).hi
      have hmul : (J.den : ℝ) ^ 5 * I.den ^ 4 ≤ (z * J.den) ^ 5 * I.den ^ 4 + (q * I.den) ^ 4 * J.den ^ 5 := by
        have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ J.den ^ 5 * I.den ^ 4)
        linarith [show (z ^ 5 + q ^ 4) * (J.den ^ 5 * I.den ^ 4) =
          (z * J.den) ^ 5 * I.den ^ 4 + (q * I.den) ^ 4 * J.den ^ 5 by ring]
      push_cast at hlt
      have h1 : (z * J.den) ^ 5 * I.den ^ 4 ≤ J.hi ^ 5 * I.den ^ 4 :=
        mul_le_mul_of_nonneg_right (by simpa [mul_pow, Nat.cast_pow] using hz5) (by positivity)
      have h2 : (q * I.den) ^ 4 * J.den ^ 5 ≤ I.hi ^ 4 * J.den ^ 5 :=
        mul_le_mul_of_nonneg_right (by simpa [mul_pow, Nat.cast_pow] using hq4) (by positivity)
      linarith
  · let s : ℝ := (I.den : ℝ) ^ 8 * (J.den : ℝ) ^ 3
    have hspos : 0 < s := by positivity
    apply bound_of_scale hspos
    have hA : NEncl ⟨I.lo ^ 8 * J.lo ^ 3, I.hi ^ 8 * J.hi ^ 3⟩ (s * (q ^ 8 * z ^ 3)) := by
      have := nencl_mul (encl_pow hI 8) (encl_pow hJ 3)
      simpa [s, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
    have hB : NEncl ⟨I.den ^ 8 * J.den ^ 3, I.den ^ 8 * J.den ^ 3⟩ (s * 1) := by
      have := nencl_const (I.den ^ 8 * J.den ^ 3)
      simpa [s, Nat.cast_mul, Nat.cast_pow] using this
    have hC : NEncl ⟨J.lo ^ 3 * I.den ^ 8, J.hi ^ 3 * I.den ^ 8⟩ (s * z ^ 3) := by
      have := nencl_mul (encl_pow hJ 3) (nencl_const (I.den ^ 8))
      simpa [s, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
    exact boxOk_sound hA hB hC (by nlinarith) (by nlinarith) (by nlinarith) hbox

theorem above {q z : ℝ} (hq : 3/5 ≤ q ∧ q ≤ 1) (hz : 3/5 ≤ z ∧ z ≤ 1)
    (hs : q^3*z^3 ≤ 8*z^3) (ho : z^3 ≤ q^3) (hb : q^3 ≤ 4*(q^3*z^3))
    (hc : 1 ≤ z^5+q^3) : Bound (z^3) (q^3) (q^3*z^3) := by
  have hi : Encl ⟨3, 5, 5⟩ q := ⟨by decide, by push_cast; linarith [hq.1], by push_cast; linarith [hq.2]⟩
  have hj : Encl ⟨3, 5, 5⟩ z := ⟨by decide, by push_cast; linarith [hz.1], by push_cast; linarith [hz.2]⟩
  refine check_sound hi hj ?_ checked_above
  intro I J hI hJ hok
  have hdq : (0 : ℝ) < I.den := by exact_mod_cast hI.pos
  have hdz : (0 : ℝ) < J.den := by exact_mod_cast hJ.pos
  rcases Bool.or_eq_true_iff.mp hok with hbad | hbox
  · exfalso
    have hlt : ((J.hi ^ 5 * I.den ^ 3 + I.hi ^ 3 * J.den ^ 5 : ℕ) : ℝ) < ((J.den ^ 5 * I.den ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast of_decide_eq_true hbad
    have hz5 := (encl_pow hJ 5).hi
    have hq3 := (encl_pow hI 3).hi
    have hmul : (J.den : ℝ) ^ 5 * I.den ^ 3 ≤ (z * J.den) ^ 5 * I.den ^ 3 + (q * I.den) ^ 3 * J.den ^ 5 := by
      have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ J.den ^ 5 * I.den ^ 3)
      linarith [show (z ^ 5 + q ^ 3) * (J.den ^ 5 * I.den ^ 3) =
        (z * J.den) ^ 5 * I.den ^ 3 + (q * I.den) ^ 3 * J.den ^ 5 by ring]
    push_cast at hlt
    have h1 : (z * J.den) ^ 5 * I.den ^ 3 ≤ J.hi ^ 5 * I.den ^ 3 :=
      mul_le_mul_of_nonneg_right (by simpa [mul_pow, Nat.cast_pow] using hz5) (by positivity)
    have h2 : (q * I.den) ^ 3 * J.den ^ 5 ≤ I.hi ^ 3 * J.den ^ 5 :=
      mul_le_mul_of_nonneg_right (by simpa [mul_pow, Nat.cast_pow] using hq3) (by positivity)
    linarith
  · let s : ℝ := (I.den : ℝ) ^ 3 * (J.den : ℝ) ^ 3
    have hspos : 0 < s := by positivity
    apply bound_of_scale hspos
    have hA : NEncl ⟨J.lo ^ 3 * I.den ^ 3, J.hi ^ 3 * I.den ^ 3⟩ (s * z ^ 3) := by
      have := nencl_mul (encl_pow hJ 3) (nencl_const (I.den ^ 3))
      simpa [s, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
    have hB : NEncl ⟨I.lo ^ 3 * J.den ^ 3, I.hi ^ 3 * J.den ^ 3⟩ (s * q ^ 3) := by
      have := nencl_mul (encl_pow hI 3) (nencl_const (J.den ^ 3))
      simpa [s, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
    have hC : NEncl ⟨I.lo ^ 3 * J.lo ^ 3, I.hi ^ 3 * J.hi ^ 3⟩ (s * (q ^ 3 * z ^ 3)) := by
      have := nencl_mul (encl_pow hI 3) (encl_pow hJ 3)
      simpa [s, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_comm, mul_left_comm, mul_assoc] using this
    exact boxOk_sound hA hB hC (by nlinarith) (by nlinarith) (by nlinarith) hbox

end SingletonFifthCompact

end TruthMines.RadoBoundedness
