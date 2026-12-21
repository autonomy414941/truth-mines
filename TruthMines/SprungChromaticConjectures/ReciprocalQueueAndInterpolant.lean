module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Signed Reciprocal Queues, Compact Pro-`p` Queue Lifting, and 4-Jet Cubic Transfer

This module formalizes the integral power-series and `ℂ_[p]` primitive-root evaluation theory
for reciprocal queues ([F. Sprung, *Algebra & Number Theory* **11**(4) (2017), Definition 2.7](https://msp.org/ant/2017/11-4/ant-v11-n4-p04-p.pdf#page=15))
with respect to Sprung's uncompleted cyclotomic matrix product
([F. Sprung, *J. Number Theory* **132**(7) (2012), Notation 3.7 and Proposition 6.5](https://arxiv.org/pdf/0903.3419#page=15)):

1. **`SignedReciprocity`**: Differentiated linear-Taylor step recursion (`J_{n+1} = J_n C`,
   `J_0 = 0`), compact pro-`p` reciprocal-queue lifting (`lift_exists`), and `ℂ_[p]`
   primitive-root evaluation (`value_zero`, `H_eq`).
2. **`SignedReciprocity.Cubic`**: Uniform 4-jet cubic transfer over integral valuation rings
   (`four_general`), supplying the `ℂ_[p]`-linear independence engine for `CuspSigned`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungChromaticConjectures

/-! ## Part A: Integral Signed Reciprocity and Compact Pro-`p` Queue Lifting -/

namespace SignedReciprocity

open PowerSeries
open scoped PowerSeries.WithPiTopology NNReal

variable {R : Type*} [CommRing R]

def geom (m k : ℕ) : R⟦X⟧ :=
  ∑ i ∈ Finset.range m, (1 + X : R⟦X⟧) ^ (k * i)

lemma geom_zero (m k : ℕ) : constantCoeff (geom (R := R) m k) = m := by
  simp [geom]

lemma geom_one (m k : ℕ) :
    2 * coeff 1 (geom (R := R) m k) = (k : R) * (m : R) * ((m : R) - 1) := by
  unfold geom
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, map_add, mul_add, ih, coeff_one_pow]
    simp [coeff_one, coeff_X]
    ring

def negInv : R⟦X⟧ := -invOfUnit (1 + X) 1

lemma negInv_zero : constantCoeff (negInv (R := R)) = -1 := by
  simp [negInv, constantCoeff_invOfUnit]

lemma changeOfVariable :
    (1 + X : R⟦X⟧) * (1 + X * negInv) = 1 := by
  have e := mul_invOfUnit (1 + X : R⟦X⟧) 1 (by simp)
  unfold negInv
  linear_combination -X * e

def rev : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  substAlgHom (R := R) (S := R) (a := X * negInv)
    (HasSubst.of_constantCoeff_zero' (by simp))

lemma revX : rev (X : R⟦X⟧) = X * negInv :=
  substAlgHom_X _

lemma revC (b : R) : rev (C b) = C b :=
  AlgHom.commutes _ _

lemma rev_low (f : R⟦X⟧) :
    constantCoeff (rev f) = constantCoeff f ∧ coeff 1 (rev f) = -coeff 1 f := by
  obtain ⟨g, hg⟩ := X_dvd_iff.mpr
    (show constantCoeff (f - C (constantCoeff f)) = 0 by simp)
  have h : f = X * g + C (constantCoeff f) := sub_eq_iff_eq_add.mp hg
  generalize constantCoeff f = b at h
  rw [h, map_add, map_mul, revX, revC]
  have h' : constantCoeff (rev g) = constantCoeff g := by
    obtain ⟨k, hk⟩ := X_dvd_iff.mpr
      (show constantCoeff (g - C (constantCoeff g)) = 0 by simp)
    have hu := sub_eq_iff_eq_add.mp hk
    generalize constantCoeff g = c at hu
    rw [hu, map_add, map_mul, revX, revC]
    simp
  simp [coeff_one_mul, negInv_zero, h']

def base (q a : R) (v : R × R) : R × R := (a * v.1 - q * v.2, v.1)

def Both (d : R) (v : R × R) : Prop := d ∣ v.1 ∧ d ∣ v.2

section DomainRecovery
variable [IsDomain R]

lemma pair_back {q a : R} (hq : q ≠ 0) (ha : q ∣ a) (k : ℕ) (v : R × R)
    (h : Both (q ^ (k + 1)) (base q a (base q a v))) : Both (q ^ k) v := by
  rcases v with ⟨x, y⟩
  simp only [Both, base, pow_succ'] at h
  have hx : q ^ k ∣ x := by
    apply (mul_dvd_mul_iff_left hq).mp
    rw [show q * x = a * (a * x - q * y) - (a * (a * x - q * y) - q * x) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h.2 a) h.1
  refine ⟨hx, (mul_dvd_mul_iff_left hq).mp ?_⟩
  rw [show q * y = a * x - (a * x - q * y) by ring]
  exact dvd_sub (mul_dvd_mul ha hx) h.2

lemma pair_pull {q a : R} (hq : q ≠ 0) (ha : q ∣ a)
    (v : ℕ → R × R) (hv : ∀ n, v (n + 1) = base q a (v n))
    (k d : ℕ) (h : Both (q ^ (d + k)) (v (2 * k))) : Both (q ^ d) (v 0) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.mul_succ, hv (2 * k + 1), hv (2 * k)] at h
    exact ih (pair_back hq ha (d + k) _ h)

lemma recover {q a : R} (hq : q ≠ 0) (ha : q ∣ a)
    (sep : ∀ y : R, (∀ d : ℕ, q ^ d ∣ y) → y = 0)
    (v : ℕ → R × R) (hv : ∀ n, v (n + 1) = base q a (v n))
    (hd : ∀ n, Both (q ^ n) (v n)) : v 0 = 0 := by
  have he (k : ℕ) : Both (q ^ k) (v 0) := by
    apply pair_pull hq ha v hv k
    simpa [two_mul] using hd (2 * k)
  exact Prod.ext (sep _ fun k ↦ (he k).1) (sep _ fun k ↦ (he k).2)

end DomainRecovery

def Reciprocal (p n : ℕ) (u f : R⟦X⟧) : Prop :=
  geom (p ^ n) 1 ∣ f - u * rev f

lemma low {p n : ℕ} {u f : R⟦X⟧} (h : Reciprocal p n u f) :
    (p : R) ^ n ∣ (1 - constantCoeff u) * constantCoeff f ∧
    (p : R) ^ n ∣ 2 * ((1 + constantCoeff u) * coeff 1 f - coeff 1 u * constantCoeff f) := by
  obtain ⟨z, hz⟩ := h
  have hz₀ := congrArg constantCoeff hz
  have hz₁ := congrArg (coeff 1) hz
  rw [map_sub, map_mul, (rev_low f).1, map_mul, geom_zero, Nat.cast_pow] at hz₀
  rw [map_sub, coeff_one_mul, (rev_low f).1, (rev_low f).2,
    coeff_one_mul, geom_zero, Nat.cast_pow] at hz₁
  constructor
  · exact ⟨constantCoeff z, by linear_combination hz₀⟩
  · have ht := geom_one (R := R) (p ^ n) 1
    rw [Nat.cast_one, Nat.cast_pow] at ht
    refine ⟨((p : R) ^ n - 1) * constantCoeff z + 2 * coeff 1 z, ?_⟩
    linear_combination 2 * hz₁ + constantCoeff z * ht

/-- Ordered product recursion of Sprung's original uncompleted cyclotomic matrices. -/
def walk (p : ℕ) (a : R) (w : R⟦X⟧ × R⟦X⟧) : ℕ → R⟦X⟧ × R⟦X⟧
  | 0 => w
  | n + 1 => (C a * (walk p a w n).1 - geom p (p ^ n) * (walk p a w n).2, (walk p a w n).1)

def System (p : ℕ) (a : R) (u : R⟦X⟧) (w : R⟦X⟧ × R⟦X⟧) : Prop :=
  ∀ n, Reciprocal p n u (walk p a w n).2

def vals (w : R⟦X⟧ × R⟦X⟧) : R × R := (constantCoeff w.1, constantCoeff w.2)

lemma walk_zero (p : ℕ) (a : R) (w : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    vals (walk p a w (n + 1)) = base (p : R) a (vals (walk p a w n)) := by
  simp only [vals, walk, map_sub, map_mul, constantCoeff_C, geom_zero, base]

lemma both_low {p n : ℕ} {a : R} {u : R⟦X⟧} {w : R⟦X⟧ × R⟦X⟧}
    (h : System p a u w) :
    Both ((p : R) ^ n) ((1 - constantCoeff u) • vals (walk p a w n)) := by
  have hf := (low (h (n + 1))).1
  rw [walk] at hf
  exact ⟨dvd_trans (pow_dvd_pow (p : R) (Nat.le_succ n)) hf, (low (h n)).1⟩

def gap (q a : R) : R := (q + 1) ^ 2 - a ^ 2

/-- Homogeneous linear jet making the constant and linear Taylor coefficients obey the same
two-step `base` recursion. -/
def jet (q a d t : R) (w : R⟦X⟧ × R⟦X⟧) : R × R :=
  (gap q a * (2 * (2 * coeff 1 w.1 - d * constantCoeff w.1)) +
     2 * t * (-q * (q + 1) * constantCoeff w.1 + a * q ^ 2 * constantCoeff w.2),
   gap q a * (2 * (2 * coeff 1 w.2 - d * constantCoeff w.2)) +
     2 * t * (-a * constantCoeff w.1 + (a ^ 2 - q - 1) * constantCoeff w.2))

lemma jet_step (p : ℕ) (a d : R) (w : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    jet (p : R) a d ((p : R) ^ (n + 1)) (walk p a w (n + 1)) =
    base (p : R) a (jet (p : R) a d ((p : R) ^ n) (walk p a w n)) := by
  have phi := geom_one (R := R) p (p ^ n)
  rw [Nat.cast_pow] at phi
  rw [walk, pow_succ]
  generalize walk p a w n = v
  apply Prod.ext
  · simp [jet, base, coeff_one_mul, geom_zero, gap]
    linear_combination (-2 * (((p : R) + 1) ^ 2 - a ^ 2) * constantCoeff v.2) * phi
  · simp [jet, base, gap, geom_zero]
    ring

lemma jet_div {p n : ℕ} {a : R} {u : R⟦X⟧} {w : R⟦X⟧ × R⟦X⟧}
    (h : System p a u w) (hu : constantCoeff u = 1) :
    Both ((p : R) ^ n) (jet (p : R) a (coeff 1 u) ((p : R) ^ n) (walk p a w n)) := by
  have hf := (low (h (n + 1))).2
  have hg := (low (h n)).2
  rw [walk] at hf
  rw [hu, one_add_one_eq_two] at hf hg
  exact ⟨dvd_add (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : R) (Nat.le_succ n)) hf) _)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
    dvd_add (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩

section SignedOrder
variable [IsDomain R]

lemma system_jet {p : ℕ} {a : R} {u : R⟦X⟧} {w : R⟦X⟧ × R⟦X⟧}
    (hp : (p : R) ≠ 0) (ha : (p : R) ∣ a)
    (sep : ∀ y : R, (∀ d : ℕ, (p : R) ^ d ∣ y) → y = 0)
    (h : System p a u w) (hb : vals w ≠ 0) :
    constantCoeff u = 1 ∧ jet (p : R) a (coeff 1 u) 1 w = 0 := by
  have hz := recover hp ha sep
    (fun n ↦ (1 - constantCoeff u) • vals (walk p a w n))
    (by
      intro n
      rw [walk_zero]
      apply Prod.ext
      · simp [base]; ring
      · simp [base])
    (fun _ ↦ both_low h)
  rw [walk] at hz
  have hu := (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hb)).symm
  refine ⟨hu, ?_⟩
  have hj := recover hp ha sep
    (fun n ↦ jet (p : R) a (coeff 1 u) ((p : R) ^ n) (walk p a w n))
    (jet_step p a (coeff 1 u) w) (fun _ ↦ jet_div h hu)
  rwa [pow_zero, walk] at hj

lemma starts {q a d : R} (hq : q ≠ 0) (ha : a ≠ 0) (ht : (2 : R) ≠ 0)
    {f g : R⟦X⟧} (hv : vals (f, g) ≠ 0) (hj : jet q a d 1 (f, g) = 0) :
    (coeff 0 f ≠ 0 ∨ coeff 1 f ≠ 0) ∧ (coeff 0 g ≠ 0 ∨ coeff 1 g ≠ 0) := by
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
  constructor
  · refine or_iff_not_imp_left.mpr fun h₀ h₁ ↦ hv ?_
    have hf := not_ne_iff.mp h₀
    have h := congrArg Prod.fst hj
    simp [jet, hf, h₁, ha, hq, ht] at h
    exact Prod.ext hf h
  · refine or_iff_not_imp_left.mpr fun h₀ h₁ ↦ hv ?_
    have hg := not_ne_iff.mp h₀
    have h := congrArg Prod.snd hj
    simp [jet, hg, h₁, ha, ht] at h
    exact Prod.ext h hg

lemma geom_cancel {p n : ℕ} (hp : (p : R) ≠ 0) {f : R⟦X⟧}
    (h : geom (p ^ n) 1 ∣ X * f) : geom (p ^ n) 1 ∣ f := by
  obtain ⟨b, hb⟩ := h
  have hz := congrArg constantCoeff hb
  rw [map_mul, constantCoeff_X, zero_mul, map_mul, geom_zero, Nat.cast_pow] at hz
  obtain ⟨c, hc⟩ := X_dvd_iff.mpr ((mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ hp))
  refine ⟨c, mul_left_cancel₀ PowerSeries.X_ne_zero ?_⟩
  rw [hb, hc]
  ring

omit [IsDomain R] in
lemma walk_mul (p : ℕ) (a : R) (f g : R⟦X⟧) (n : ℕ) :
    walk p a (X * f, X * g) n = (X * (walk p a (f, g) n).1, X * (walk p a (f, g) n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih, walk]
    apply Prod.ext
    · dsimp; ring
    · rfl

lemma descend {p : ℕ} {a : R} {u f g : R⟦X⟧} (hp : (p : R) ≠ 0)
    (h : System p a u (X * f, X * g)) : System p a (u * negInv) (f, g) := by
  intro n
  apply geom_cancel hp
  have hd := h n
  unfold Reciprocal at hd
  rw [walk_mul] at hd
  dsimp only at hd
  rw [map_mul, revX] at hd
  convert hd using 1
  ring

lemma strip {p : ℕ} {a : R} {u f g : R⟦X⟧} (hp : (p : R) ≠ 0)
    (h : System p a u (f, g)) (hn : f ≠ 0 ∨ g ≠ 0) :
    ∃ (r : ℕ) (b c : R⟦X⟧), f = X ^ r * b ∧ g = X ^ r * c ∧
      vals (b, c) ≠ 0 ∧ System p a (u * negInv ^ r) (b, c) := by
  obtain ⟨k, hk⟩ : ∃ k, coeff k f ≠ 0 ∨ coeff k g ≠ 0 := by
    rcases hn with hf | hg
    · exact ⟨_, Or.inl (coeff_order hf)⟩
    · exact ⟨_, Or.inr (coeff_order hg)⟩
  clear hn
  induction k generalizing f g u with
  | zero =>
    refine ⟨0, f, g, by simp, by simp, ?_, by simpa using h⟩
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at hk
    intro e
    exact hk.elim (fun hf ↦ hf (congrArg Prod.fst e)) (fun hg ↦ hg (congrArg Prod.snd e))
  | succ k ih =>
    by_cases hzero : vals (f, g) = 0
    · obtain ⟨f, rfl⟩ := X_dvd_iff.mpr (show constantCoeff f = 0 from congrArg Prod.fst hzero)
      obtain ⟨g, rfl⟩ := X_dvd_iff.mpr (show constantCoeff g = 0 from congrArg Prod.snd hzero)
      rw [coeff_succ_X_mul, coeff_succ_X_mul] at hk
      obtain ⟨r, b, c, hf, hg, hv, hs⟩ := ih (descend hp h) hk
      exact ⟨r + 1, b, c, by rw [hf, pow_succ', mul_assoc], by rw [hg, pow_succ', mul_assoc], hv,
        by rw [pow_succ', ← mul_assoc]; exact hs⟩
    · exact ⟨0, f, g, by simp, by simp, hzero, by simpa using h⟩

omit [IsDomain R] in
lemma ne_zero_of_coeff_zero_or_one_ne_zero {f : R⟦X⟧}
    (h : coeff 0 f ≠ 0 ∨ coeff 1 f ≠ 0) : f ≠ 0 := by
  rintro rfl
  simp at h

theorem both_signed {p : ℕ} {a : R} {u f g : R⟦X⟧}
    (hp : (p : R) ≠ 0) (ha : (p : R) ∣ a) (hne : a ≠ 0) (ht : (2 : R) ≠ 0)
    (sep : ∀ y : R, (∀ d : ℕ, (p : R) ^ d ∣ y) → y = 0)
    (h : System p a u (f, g)) (hn : f ≠ 0 ∨ g ≠ 0) :
    f ≠ 0 ∧ g ≠ 0 := by
  obtain ⟨r, b, c, rfl, rfl, hv, hs⟩ := strip hp h hn
  have hh := starts hp hne ht hv (system_jet hp ha sep hs hv).2
  have hb := ne_zero_of_coeff_zero_or_one_ne_zero hh.1
  have hc := ne_zero_of_coeff_zero_or_one_ne_zero hh.2
  have hx := pow_ne_zero r (PowerSeries.X_ne_zero (R := R))
  exact ⟨mul_ne_zero hx hb, mul_ne_zero hx hc⟩

end SignedOrder

def omega (p n : ℕ) : R⟦X⟧ := (1 + X) ^ (p ^ n) - 1

lemma omega_geom (p n : ℕ) : omega (R := R) p n = X * geom (p ^ n) 1 := by
  have ht := mul_geom_sum (1 + X : R⟦X⟧) (p ^ n)
  rw [show (1 + X : R⟦X⟧) - 1 = X by ring] at ht
  simpa [omega, geom] using ht.symm

lemma omega_step (p n : ℕ) :
    omega (R := R) p (n + 1) = omega p n * geom p (p ^ n) := by
  unfold omega geom
  rw [pow_succ, pow_mul]
  simp_rw [pow_mul (1 + X : R⟦X⟧) (p ^ n)]
  exact (mul_geom_sum _ _).symm

def Queue (p : ℕ) (a : R) (P : ℕ → R⟦X⟧) : Prop :=
  ∀ n, omega p (n + 1) ∣ P (n + 2) - (C a * P (n + 1) - geom p (p ^ n) * P n)

def Lifts (p : ℕ) (a : R) (P : ℕ → R⟦X⟧) (w : R⟦X⟧ × R⟦X⟧) : Prop :=
  ∀ n, omega p n ∣ (walk p a w n).2 - P n

lemma walk_sub (p : ℕ) (a : R) (w v : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    walk p a (w - v) n = walk p a w n - walk p a v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih, walk, walk]
    apply Prod.ext
    · simp only [Prod.fst_sub, Prod.snd_sub]; ring
    · rfl

lemma multiple (p : ℕ) (a : R) (n : ℕ) (x y : R⟦X⟧) :
    ∃ w, walk p a w n = (omega p n * x, omega p n * y) ∧
      ∀ i < n, omega p i ∣ (walk p a w i).2 := by
  induction n generalizing x y with
  | zero => exact ⟨_, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hh⟩ := ih (geom p (p ^ n) * y) (C a * y - x)
    refine ⟨w, ?_, ?_⟩
    · rw [walk, hw, omega_step]
      dsimp
      congr 1 <;> ring
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact hh i hi
      · rw [hw]; exact dvd_mul_right _ _

lemma finite_lift {p : ℕ} {a : R} {P : ℕ → R⟦X⟧} (h : Queue p a P) (n : ℕ) :
    ∃ w, ∀ i ≤ n + 1, omega p i ∣ (walk p a w i).2 - P i := by
  induction n with
  | zero =>
    refine ⟨(P 1, P 0), ?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [walk]
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    have e : omega p (n + 1) ∣ (walk p a w (n + 2)).2 - P (n + 2) := by
      have h₀ := hw n (Nat.le_succ n)
      have h₁ := hw (n + 1) le_rfl
      rw [walk] at h₁
      have h₂ : omega p (n + 1) ∣ geom p (p ^ n) * ((walk p a w n).2 - P n) := by
        rw [omega_step, mul_comm (geom p (p ^ n))]
        exact mul_dvd_mul h₀ dvd_rfl
      rw [walk, walk]
      dsimp
      convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right h₁ (C a)) h₂) (h n) using 1
      dsimp
      ring
    obtain ⟨x, hx⟩ := e
    obtain ⟨v, hv, hb⟩ := multiple p a (n + 1) x 0
    refine ⟨w - v, ?_⟩
    intro i hi
    rw [walk_sub, Prod.snd_sub, sub_right_comm]
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · refine dvd_sub (hw i (Nat.le_of_lt_succ hi)) ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he | he
      · exact hb i he
      · simp [he, hv]
    · rw [hx, walk, hv]; simp

section CompactLifting
variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]

omit [CommRing R] [IsTopologicalRing R] [T2Space R] in
lemma series_compact : CompactSpace R⟦X⟧ := by
  change CompactSpace ((Unit →₀ ℕ) → R)
  infer_instance

omit [T2Space R] [CompactSpace R] in
lemma cont_walk (p : ℕ) (a : R) (n : ℕ) : Continuous (fun w ↦ walk p a w n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    simp only [walk]
    exact ((continuous_const.mul ih.fst).sub (continuous_const.mul ih.snd)).prodMk ih.fst

lemma closed_dvd (u : R⟦X⟧) : IsClosed {x | u ∣ x} := by
  let _ := series_compact (R := R)
  have e : {x | u ∣ x} = (fun y ↦ u * y) '' Set.univ := by
    ext x; simp [dvd_def, eq_comm]
  rw [e]
  exact (isCompact_univ.image (continuous_const.mul continuous_id)).isClosed

theorem lift_exists {p : ℕ} {a : R} {P : ℕ → R⟦X⟧} (h : Queue p a P) :
    ∃ w, Lifts p a P w := by
  let _ := series_compact (R := R)
  let s (n : ℕ) := {w | ∀ i ≤ n + 1, omega p i ∣ (walk p a w i).2 - P i}
  have hs (n : ℕ) : IsClosed (s n) := by
    simp only [s, Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    exact (closed_dvd (omega p i)).preimage ((cont_walk p a i).snd.sub continuous_const)
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
    (fun _ _ hw i hi ↦ hw i (Nat.le_succ_of_le hi)) (finite_lift h) (hs 0).isCompact hs
  exact ⟨w, fun n ↦ (Set.mem_iInter.mp hw n) n (Nat.le_succ n)⟩

end CompactLifting

lemma rev_x : (1 + X : R⟦X⟧) * rev (1 + X) = 1 := by
  rw [map_add, map_one, revX]
  exact changeOfVariable

lemma walk_neg (p : ℕ) (a : R) (w : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    walk p a (-w) n = -walk p a w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih, walk]
    apply Prod.ext
    · simp; ring
    · rfl

section PadicInterpolant

variable {p : ℕ} [Fact p.Prime]

lemma root_small {z : ℂ_[p]} {n : ℕ} (hz : z ^ (p ^ n) = 1) : ‖z - 1‖ < 1 := by
  let v := NormedField.valuation (K := ℂ_[p])
  have hp : v (p : ℂ_[p]) < 1 := by
    have h : ‖(p : ℂ_[p])‖ < 1 := by
      simpa using (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
    exact show ‖(p : ℂ_[p])‖₊ < 1 from h
  have hv : v z = 1 := by
    apply (pow_left_inj₀ zero_le zero_le (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
    rw [← map_pow, hz, map_one, one_pow]
  let y : v.valuationSubring := ⟨z, hv.le⟩
  let _ : CharP (IsLocalRing.ResidueField v.valuationSubring) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
    rw [← map_natCast (IsLocalRing.residue v.valuationSubring),
      IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
    simpa using hp
  have hy : y ^ (p ^ n) = 1 := by
    apply Subtype.ext
    simpa [y] using hz
  have ht : IsLocalRing.residue v.valuationSubring (y - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p ^ n)
    rw [map_sub, map_one, sub_pow_char_pow, ← map_pow, hy, map_one, one_pow, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff] at ht
  exact show ‖z - 1‖₊ < 1 from ht

def includeZ (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])

lemma norm_include (a : ℤ_[p]) : ‖includeZ p a‖ ≤ 1 :=
  (PadicComplex.norm_extends' p (a : ℚ_[p])).trans_le a.property

def term (z : ℂ_[p]) (f : ℤ_[p]⟦X⟧) (n : ℕ) : ℂ_[p] :=
  includeZ p (coeff n f) * (z - 1) ^ n

def value (z : ℂ_[p]) (f : ℤ_[p]⟦X⟧) : ℂ_[p] := ∑' n, term z f n

lemma summable_term {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) (f : ℤ_[p]⟦X⟧) :
    Summable (fun n ↦ ‖term z f n‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    _ (summable_geometric_of_lt_one (norm_nonneg _) hz)
  intro n
  rw [term, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (norm_include _)

lemma value_C (z : ℂ_[p]) (b : ℤ_[p]) : value z (C b) = includeZ p b := by
  unfold value
  rw [tsum_eq_single 0]
  · simp [term]
  · intro n hn; simp [term, coeff_C, hn]

lemma value_X (z : ℂ_[p]) : value z X = z - 1 := by
  unfold value
  rw [tsum_eq_single 1]
  · simp [term]
  · intro n hn; simp [term, coeff_X, hn]

lemma value_mul {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) (f g : ℤ_[p]⟦X⟧) :
    value z (f * g) = value z f * value z g := by
  unfold value
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_term hz f) (summable_term hz g)]
  apply tsum_congr
  intro n
  rw [term, coeff_mul, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [map_mul, term, term, ← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

def evaluate (z : ℂ_[p]) (hz : ‖z - 1‖ < 1) : ℤ_[p]⟦X⟧ →+* ℂ_[p] where
  toFun := value z
  map_one' := by simpa using value_C z 1
  map_zero' := by simpa using value_C z 0
  map_mul' := value_mul hz
  map_add' f g := by
    unfold value
    rw [← (summable_term hz f).of_norm.tsum_add (summable_term hz g).of_norm]
    apply tsum_congr
    intro n
    simp [term, add_mul]

lemma eval_C {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) (b : ℤ_[p]) :
    evaluate z hz (C b) = includeZ p b := value_C _ _

lemma eval_X {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) :
    evaluate z hz X = z - 1 := value_X _

lemma eval_x {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) :
    evaluate z hz (1 + X) = z := by
  rw [map_add, map_one, eval_X]
  ring

lemma eval_geom {z : ℂ_[p]} {n : ℕ} (hz : IsPrimitiveRoot z (p ^ (n + 1))) :
    evaluate z (root_small hz.pow_eq_one) (geom p (p ^ n)) = 0 := by
  have he := congrArg (evaluate z (root_small hz.pow_eq_one))
    (omega_step (R := ℤ_[p]) p n)
  rw [map_mul, omega, omega, map_sub, map_sub, map_pow, map_pow, eval_x, map_one,
    hz.pow_eq_one, sub_self] at he
  have hp := (Fact.out : p.Prime)
  have hn := hz.pow_ne_one_of_pos_of_lt (pow_ne_zero n hp.ne_zero)
    (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self n))
  exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hn)

lemma kernel_step {K : Type*} [CommRing K] [IsDomain K]
    (e : ℤ_[p]⟦X⟧ →+* K) (hx : e X ≠ 0)
    {F : ℤ_[p]⟦X⟧} (hc : constantCoeff F = p) (hF : e F = 0)
    {f : ℤ_[p]⟦X⟧} (hf : e f = 0) (n : ℕ) :
    ∃ q, X ^ n ∣ f - F * q := by
  induction n generalizing f with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    have hu : ¬ IsUnit (constantCoeff f) := by
      intro h
      have hv := (PowerSeries.isUnit_iff_constantCoeff.mpr h).map e
      rw [hf] at hv
      exact not_isUnit_zero hv
    obtain ⟨b, hb⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hu)
    obtain ⟨g, hg⟩ := X_dvd_iff.mpr
      (show constantCoeff (f - F * C b) = 0 by
        rw [map_sub, map_mul, hc, constantCoeff_C, hb, sub_self])
    have he := congrArg e hg
    rw [map_sub, map_mul, hf, hF, zero_mul, sub_zero, map_mul] at he
    obtain ⟨q, y, hy⟩ := ih ((mul_eq_zero.mp he.symm).resolve_left hx)
    refine ⟨C b + X * q, y, ?_⟩
    rw [pow_succ']
    linear_combination hg + X * hy

lemma kernel_principal {K : Type*} [CommRing K] [IsDomain K]
    (e : ℤ_[p]⟦X⟧ →+* K) (hx : e X ≠ 0)
    {F : ℤ_[p]⟦X⟧} (hc : constantCoeff F = p) (hF : e F = 0)
    (f : ℤ_[p]⟦X⟧) : e f = 0 ↔ F ∣ f := by
  refine ⟨fun hf ↦ ?_, fun h ↦ ?_⟩
  · let _ := series_compact (R := ℤ_[p])
    let s (n : ℕ) := {q | X ^ n ∣ f - F * q}
    have hs (n : ℕ) : IsClosed (s n) :=
      (closed_dvd (X ^ n)).preimage (continuous_const.sub (continuous_const.mul continuous_id))
    obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
      (fun n _ ht ↦ dvd_trans (pow_dvd_pow X (Nat.le_succ n)) ht)
      (kernel_step e hx hc hF hf) (hs 0).isCompact hs
    refine ⟨q, sub_eq_zero.mp ?_⟩
    apply PowerSeries.ext
    intro i
    rw [map_zero]
    exact X_pow_dvd_iff.mp (Set.mem_iInter.mp hq (i + 1)) i (Nat.lt_succ_self i)
  · obtain ⟨g, rfl⟩ := h
    rw [map_mul, hF, zero_mul]

lemma value_zero {z : ℂ_[p]} {n : ℕ} (hz : IsPrimitiveRoot z (p ^ (n + 1)))
    (f : ℤ_[p]⟦X⟧) : value z f = 0 ↔ geom p (p ^ n) ∣ f := by
  apply kernel_principal (evaluate z (root_small hz.pow_eq_one)) _ (geom_zero _ _) (eval_geom hz)
  rw [eval_X]
  exact sub_ne_zero.mpr (hz.ne_one (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero n)))

/-- Ordered right multiplication `w Y A_1 ⋯ A_n` matching Sprung (2012), Notation 3.7. -/
def H (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) :
    ℕ → ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧
  | 0 => (-w.2, w.1 - C a * w.2)
  | n + 1 => (C a * (H p a w n).1 - (H p a w n).2, geom p (p ^ n) * (H p a w n).1)

lemma H_eq (a : ℤ_[p]) (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) (n : ℕ) :
    H p a w n = (-(walk p a w n).2, (walk p a w n).1 - C a * (walk p a w n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [H, ih, walk]
    dsimp
    apply Prod.ext <;> dsimp <;> ring

end PadicInterpolant

end SignedReciprocity

/-! ## Part B: Uniform 4-Jet Cubic Transfer and `GL₂(ℂ_[p])`-Invariant Linear Independence -/

namespace SignedReciprocity.Cubic

open PowerSeries

variable {R : Type*} [CommRing R]

/-- Truncated 4-jet ring tracking the first four Taylor coefficients after `1 + X = exp(12 s)`. -/
@[ext] structure J (S : Type*) where
  b : S
  d : S
  e : S
  h : S

instance : Add (J R) := ⟨fun x y ↦ ⟨x.b + y.b, x.d + y.d, x.e + y.e, x.h + y.h⟩⟩
instance : Neg (J R) := ⟨fun x ↦ ⟨-x.b, -x.d, -x.e, -x.h⟩⟩
instance : Zero (J R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (J R) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Mul (J R) := ⟨fun x y ↦
  ⟨x.b * y.b,
   x.d * y.b + x.b * y.d,
   x.e * y.b + x.d * y.d + x.b * y.e,
   x.h * y.b + x.e * y.d + x.d * y.e + x.b * y.h⟩⟩

lemma jAdd (x y : J R) : x + y = ⟨x.b + y.b, x.d + y.d, x.e + y.e, x.h + y.h⟩ := rfl
lemma jNeg (x : J R) : -x = ⟨-x.b, -x.d, -x.e, -x.h⟩ := rfl
lemma jZero : (0 : J R) = ⟨0, 0, 0, 0⟩ := rfl
lemma jOne : (1 : J R) = ⟨1, 0, 0, 0⟩ := rfl
lemma jMul (x y : J R) : x * y =
    ⟨x.b * y.b,
     x.d * y.b + x.b * y.d,
     x.e * y.b + x.d * y.d + x.b * y.e,
     x.h * y.b + x.e * y.d + x.d * y.e + x.b * y.h⟩ := rfl

instance : CommRing (J R) := by
  apply CommRing.ofMinimalAxioms <;> intros <;> apply J.ext <;>
    simp only [jAdd, jMul, jNeg, jZero, jOne] <;> ring

def con : R →+* J R where
  toFun a := ⟨a, 0, 0, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by apply J.ext <;> first | rfl | exact (add_zero _).symm
  map_mul' a b := by
    change (⟨a * b, 0, 0, 0⟩ : J R) =
      ⟨a * b, 0 * b + a * 0, 0 * b + 0 * 0 + a * 0, 0 * b + 0 * 0 + 0 * 0 + a * 0⟩
    simp

def aug (f : R⟦X⟧) : J R :=
  ⟨constantCoeff f, 12 * coeff 1 f,
    72 * coeff 1 f + 144 * coeff 2 f,
    288 * coeff 1 f + 1728 * coeff 2 f + 1728 * coeff 3 f⟩

lemma aug_mul (f g : R⟦X⟧) : aug (f * g) = aug f * aug g := by
  have e₂ : coeff 2 (f * g) = coeff 2 f * constantCoeff g + coeff 1 f * coeff 1 g +
      constantCoeff f * coeff 2 g := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g)]
    norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff]
    ring
  have e₃ : coeff 3 (f * g) = coeff 3 f * constantCoeff g + coeff 2 f * coeff 1 g +
      coeff 1 f * coeff 2 g + constantCoeff f * coeff 3 g := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i f * coeff j g)]
    norm_num [Finset.sum_range_succ, coeff_zero_eq_constantCoeff]
    ring
  apply J.ext <;> simp only [aug, jMul, map_mul, coeff_one_mul, e₂, e₃] <;> ring

def take : R⟦X⟧ →+* J R where
  toFun := aug
  map_one' := by simp [aug, coeff_one, jOne]
  map_zero' := by simp [aug, jZero]
  map_add' f g := by
    apply J.ext <;> simp only [aug, jAdd, map_add] <;> ring
  map_mul' := aug_mul

lemma con_def (a : R) : con a = ⟨a, 0, 0, 0⟩ := rfl
lemma take_def (f : R⟦X⟧) : take f = aug f := rfl

lemma take_C (a : R) : take (C a) = con a := by
  simp [take_def, aug, con_def]

def ex (b : R) : J R := ⟨1, 12 * b, 72 * b ^ 2, 288 * b ^ 3⟩

lemma ex_add (a b : R) : ex (a + b) = ex a * ex b := by
  apply J.ext <;> simp only [ex, jMul] <;> ring

lemma ex_zero : ex (0 : R) = 1 := by simp [ex, jOne]

lemma ex_pow (b : R) (n : ℕ) : ex b ^ n = ex (b * (n : R)) := by
  induction n with
  | zero => simp [ex_zero]
  | succ n ih => rw [pow_succ, ih, ← ex_add, Nat.cast_succ, mul_add, mul_one]

lemma take_x : take (1 + X : R⟦X⟧) = ex 1 := by
  simp [take_def, aug, ex, coeff_one, coeff_X]

lemma take_inv : take (rev (1 + X) : R⟦X⟧) = ex (-1) := by
  have e := congrArg take (rev_x (R := R))
  rw [map_mul, take_x, map_one] at e
  exact (left_inv_eq_right_inv (by rw [← ex_add, neg_add_cancel, ex_zero]) e).symm

def factor (q t : R) : J R :=
  ⟨q, 6 * q * (q - 1) * t, 12 * q * (q - 1) * (2 * q - 1) * t ^ 2,
   72 * q ^ 2 * (q - 1) ^ 2 * t ^ 3⟩

lemma sum_ex (b : R) (n : ℕ) :
    (∑ i ∈ Finset.range n, ex (b * (i : R))) = factor (n : R) b := by
  induction n with
  | zero => simp [factor, jZero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    apply J.ext <;> simp only [factor, ex, jAdd] <;> ring

lemma take_geom (p n : ℕ) :
    take (geom (R := R) p n) = factor (p : R) (n : R) := by
  rw [geom, map_sum, ← sum_ex]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow, take_x, ex_pow, one_mul, Nat.cast_mul]

lemma take_rev_geom (p n : ℕ) :
    take (rev (geom (R := R) p n)) = factor (p : R) (-(n : R)) := by
  rw [geom, map_sum, map_sum, ← sum_ex]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow, map_pow, take_inv, ex_pow, neg_one_mul, Nat.cast_mul, neg_mul]

lemma take_norm_dvd (p n : ℕ) :
    con ((p : R) ^ n) ∣ take (geom (R := R) (p ^ n) 1) := by
  rw [take_geom, Nat.cast_pow, Nat.cast_one]
  let q := (p : R) ^ n
  refine ⟨⟨1, 6 * (q - 1), 12 * (q - 1) * (2 * q - 1), 72 * q * (q - 1) ^ 2⟩, ?_⟩
  apply J.ext <;> simp only [factor, con_def, jMul, q] <;> ring

lemma con_dvd (q : R) (x : J R) (h : con q ∣ x) :
    q ∣ x.b ∧ q ∣ x.d ∧ q ∣ x.e ∧ q ∣ x.h := by
  obtain ⟨u, rfl⟩ := h
  simp [con_def, jMul]

def ell (q a : R) : R := (q ^ 2 + q + 1) * ((q ^ 3 + 1) ^ 2 - a ^ 2 * q ^ 2)
def scale (q a : R) : R := gap q a * ell q a

def kappa (q a : R) : R :=
  -2 * a ^ 2 * q ^ 4 - 2 * a ^ 2 * q ^ 3 - 2 * a ^ 2 * q ^ 2 + q ^ 8 + q ^ 7 +
    2 * q ^ 6 + q ^ 5 + 5 * q ^ 4 + 2 * q ^ 3 + 2 * q ^ 2 + 2 * q + 2

def phi (q a : R) : R :=
  q * (q + 1) * (-a ^ 2 * q ^ 6 + 2 * a ^ 2 * q ^ 3 + 2 * a ^ 2 * q ^ 2 + q ^ 8 -
    3 * q ^ 7 + 2 * q ^ 6 - 3 * q ^ 5 - q ^ 4 - 4 * q ^ 3 - 2 * q - 2)

def l (q a : R) : R :=
  a ^ 2 * q ^ 4 + a ^ 2 * q ^ 3 + a ^ 2 * q ^ 2 - q ^ 6 + q ^ 5 - 3 * q ^ 4 - q ^ 2 - q - 1

def m (q a : R) : R :=
  a ^ 2 * q ^ 5 + a ^ 2 * q ^ 4 + a ^ 2 * q ^ 3 - q ^ 7 + q ^ 6 - 2 * q ^ 5 +
    q ^ 4 - q ^ 3 + 2 * q ^ 2 - 2 * q + 2

def v11 (q a t : R) : J R :=
  ⟨scale q a, 12 * ell q a * q * (q + 1) * t, 72 * ell q a * q ^ 2 * t ^ 2,
    144 * (kappa q a * q * (q + 1) + phi q a) * t ^ 3⟩

def v12 (q a t : R) : J R :=
  ⟨0, 12 * ell q a * a * t, 72 * ell q a * a * t ^ 2, 144 * kappa q a * a * t ^ 3⟩

def v21 (q a t : R) : J R :=
  ⟨0, -12 * ell q a * a * q ^ 2 * t, -72 * ell q a * a * q ^ 2 * t ^ 2,
    144 * (-kappa q a * a * q ^ 2 + a * q ^ 2 * (q ^ 2 - 1) * l q a) * t ^ 3⟩

def v22 (q a t : R) : J R :=
  ⟨scale q a, 12 * ell q a * (q + 1 - a ^ 2) * t, 72 * ell q a * (1 - a ^ 2) * t ^ 2,
    144 * (kappa q a * (q + 1 - a ^ 2) + phi q a + q * (q ^ 2 - 1) * m q a) * t ^ 3⟩

lemma E11 (q a t : R) :
    con a * v11 q a t - factor q t * v12 q a t =
      con a * v11 q a (t * q) + v21 q a (t * q) := by
  apply J.ext <;> simp only [sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor,
    v11, v12, v21, scale, gap, ell, kappa, phi, l] <;> ring

lemma E12 (q a t : R) :
    v11 q a t = con a * v12 q a (t * q) + v22 q a (t * q) := by
  apply J.ext <;> simp only [jAdd, jMul, con_def, v11, v12, v22, scale, gap, ell, kappa, phi, m] <;>
    ring

lemma E21 (q a t : R) :
    con a * v21 q a t - factor q t * v22 q a t =
      -factor q (-t) * v11 q a (t * q) := by
  apply J.ext <;> simp only [sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor,
    v11, v22, v21, scale, gap, ell, kappa, phi, l, m] <;> ring

lemma E22 (q a t : R) :
    v21 q a t = -factor q (-t) * v12 q a (t * q) := by
  apply J.ext <;> simp only [jNeg, jMul, factor, v21, v12, ell, kappa, l] <;> ring

def mix (q a t : R) (w z : J R × J R) : J R × J R :=
  (con (scale q a) * w.1 - z.1 * v11 q a t - z.2 * v21 q a t,
   con (scale q a) * w.2 - z.1 * v12 q a t - z.2 * v22 q a t)

lemma mix_step (q a t : R) (w z : J R × J R) :
    mix q a (t * q) (base (factor q t) (con a) w) (base (factor q (-t)) (con a) z) =
      base (factor q t) (con a) (mix q a t w z) := by
  apply Prod.ext
  · simp only [mix, base]
    linear_combination z.1 * E11 q a t + z.2 * E21 q a t
  · simp only [mix, base]
    linear_combination z.1 * E12 q a t + z.2 * E22 q a t

lemma tail_dvd (a b c d : R) : con d ∣ (⟨0, a * d, b * d ^ 2, c * d ^ 3⟩ : J R) := by
  refine ⟨⟨0, a, b * d, c * d ^ 2⟩, ?_⟩
  apply J.ext <;> simp only [con_def, jMul] <;> ring

lemma tail_dvd' (x a b c d : R) : con d ∣ (⟨x, a * d, b * d ^ 2, c * d ^ 3⟩ : J R) - con x := by
  convert tail_dvd a b c d using 1
  apply J.ext <;> simp [sub_eq_add_neg, jAdd, jNeg, con_def]

lemma mix_dvd (q a t : R) (w z : J R × J R)
    (h : Both (con t) (w - z)) : Both (con t) (mix q a t w z) := by
  have ha : con t ∣ v11 q a t - con (scale q a) := tail_dvd' _ _ _ _ _
  have hb : con t ∣ v12 q a t := tail_dvd _ _ _ _
  have hc : con t ∣ v21 q a t := tail_dvd _ _ _ _
  have hd : con t ∣ v22 q a t - con (scale q a) := tail_dvd' _ _ _ _ _
  constructor
  · convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right h.1 (con (scale q a)))
      (dvd_mul_of_dvd_right ha z.1)) (dvd_mul_of_dvd_right hc z.2) using 1
    simp only [mix, Prod.fst_sub]; ring
  · convert dvd_sub (dvd_sub (dvd_mul_of_dvd_right h.2 (con (scale q a)))
      (dvd_mul_of_dvd_right hb z.1)) (dvd_mul_of_dvd_right hd z.2) using 1
    simp only [mix, Prod.snd_sub]; ring

def left (p : ℕ) (a : R) (w : R⟦X⟧ × R⟦X⟧) (n : ℕ) : J R × J R :=
  (take (walk p a w n).1, take (walk p a w n).2)

def right (p : ℕ) (a : R) (u : R⟦X⟧) (z : R⟦X⟧ × R⟦X⟧) (n : ℕ) : J R × J R :=
  (take (u * rev (walk p a z n).1), take (u * rev (walk p a z n).2))

lemma left_step (p : ℕ) (a : R) (w : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    left p a w (n + 1) = base (factor (p : R) ((p : R) ^ n)) (con a) (left p a w n) := by
  simp only [left, walk, map_sub, map_mul, take_C, take_geom, Nat.cast_pow, base]

lemma right_step (p : ℕ) (a : R) (u : R⟦X⟧) (z : R⟦X⟧ × R⟦X⟧) (n : ℕ) :
    right p a u z (n + 1) = base (factor (p : R) (-((p : R) ^ n))) (con a) (right p a u z n) := by
  simp only [right, walk, map_sub, map_mul, revC, take_C, take_rev_geom, Nat.cast_pow, base]
  apply Prod.ext
  · dsimp; ring
  · rfl

def Match (p : ℕ) (a : R) (u : R⟦X⟧) (w z : R⟦X⟧ × R⟦X⟧) : Prop :=
  ∀ n, geom (p ^ n) 1 ∣ (walk p a w n).2 - u * rev (walk p a z n).2

lemma match_dvd {p : ℕ} {a : R} {u : R⟦X⟧} {w z : R⟦X⟧ × R⟦X⟧}
    (h : Match p a u w z) (n : ℕ) :
    Both (con ((p : R) ^ n)) (left p a w n - right p a u z n) := by
  have aux (k : ℕ) := dvd_trans (take_norm_dvd (R := R) p k) (map_dvd take (h k))
  have h₀ := aux n
  have h₁ := aux (n + 1)
  rw [map_sub] at h₀
  rw [map_sub, walk, walk] at h₁
  exact ⟨dvd_trans (map_dvd con (pow_dvd_pow (p : R) (Nat.le_succ n))) h₁, h₀⟩

def proj (f : J R → R) (v : J R × J R) : R × R := (f v.1, f v.2)

def wedge (x y A B C D : R) : R := x ^ 2 * B + x * y * (D - A) - y ^ 2 * C

lemma wedge_id (x y t f g r s A B C D : R)
    (h₁ : t * f - r * A - s * C = 0) (h₂ : t * g - r * B - s * D = 0)
    (hw : x * g - y * f = 0) (hz : x * s - y * r = 0) :
    r * wedge x y A B C D = 0 ∧ s * wedge x y A B C D = 0 := by
  unfold wedge
  constructor
  · linear_combination x * y * h₁ - x ^ 2 * h₂ + x * t * hw - (x * D - y * C) * hz
  · linear_combination y ^ 2 * h₁ - x * y * h₂ + y * t * hw + (x * B - y * A) * hz

lemma J.cancel [IsDomain R] {x y : J R} (hx : x.b ≠ 0) (h : x * y = 0) : y = 0 := by
  have h₀ := congrArg J.b h
  have h₁ := congrArg J.d h
  have h₂ := congrArg J.e h
  have h₃ := congrArg J.h h
  simp [jMul, jZero, hx] at h₀
  simp [jMul, jZero, hx, h₀] at h₁
  simp [jMul, jZero, hx, h₀, h₁] at h₂
  simp [jMul, jZero, hx, h₀, h₁, h₂] at h₃
  exact J.ext h₀ h₁ h₂ h₃

lemma take_four {f : R⟦X⟧} (h : X ^ 4 ∣ f) : take f = 0 := by
  have he := X_pow_dvd_iff.mp h
  have h₀ := he 0 (by decide)
  rw [coeff_zero_eq_constantCoeff_apply] at h₀
  simp [take_def, aug, h₀, he 1 (by decide), he 2 (by decide), he 3 (by decide), jZero]

def obstruction (q a x y : R) : J R := wedge (con x) (con y)
  (v11 q a 1) (v12 q a 1) (v21 q a 1) (v22 q a 1)

def first (q a x y : R) : R := a * x ^ 2 + (1 - q ^ 2 - a ^ 2) * x * y + a * q ^ 2 * y ^ 2
def last (q a x y : R) : R := x * m q a - a * q * l q a * y

lemma obstruction_one (q a x y : R) :
    (obstruction q a x y).d = 12 * ell q a * first q a x y := by
  simp only [obstruction, wedge, sq, sub_eq_add_neg, jAdd, jMul, jNeg, con_def,
    v11, v12, v21, v22, first]
  ring

lemma obstruction_three (q a x y : R) :
    (obstruction q a x y).h =
      144 * (kappa q a * first q a x y + q * (q ^ 2 - 1) * y * last q a x y) := by
  simp only [obstruction, wedge, sq, sub_eq_add_neg, jAdd, jMul, jNeg, con_def,
    v11, v12, v21, v22, first, last]
  ring

def defect (q a : R) : R :=
  a ^ 2 * q * (l q a) ^ 2 + (1 - q ^ 2 - a ^ 2) * l q a * m q a + q * (m q a) ^ 2

lemma first_last (q a x y : R) :
    (m q a) ^ 2 * first q a x y - a * q * y ^ 2 * defect q a =
      (a * x * m q a + a ^ 2 * q * l q a * y + (1 - q ^ 2 - a ^ 2) * y * m q a) * last q a x y := by
  unfold first last defect
  ring

lemma defect_dvd {q a : R} (ha : q ∣ a) : q ^ 2 ∣ defect q a + 2 - 4 * q := by
  obtain ⟨b, rfl⟩ := ha
  have hl : ∃ t, l q (q * b) = -1 - q + q ^ 2 * t :=
    ⟨(q * b) ^ 2 * (q ^ 2 + q + 1) - q ^ 4 + q ^ 3 - 3 * q ^ 2 - 1, by unfold l; ring⟩
  have hm : ∃ s, m q (q * b) = 2 - 2 * q + q ^ 2 * s :=
    ⟨(q * b) ^ 2 * (q ^ 3 + q ^ 2 + q) - q ^ 5 + q ^ 4 - 2 * q ^ 3 + q ^ 2 - q + 2, by
      unfold m; ring⟩
  let L := l q (q * b)
  let M := m q (q * b)
  obtain ⟨t, ht⟩ := hl
  obtain ⟨s, hs⟩ := hm
  refine ⟨b ^ 2 * q * L ^ 2 - (1 + b ^ 2) * L * M + 2 + t * M + (-1 - q) * s +
      (-2 + q * s) * (M + 2), ?_⟩
  dsimp [L, M, defect]
  rw [ht, hs]
  ring

def RankTwo (w : R⟦X⟧ × R⟦X⟧) (r : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ 3 ∧
    coeff r w.1 * coeff (r + j) w.2 ≠ coeff r w.2 * coeff (r + j) w.1

lemma RankTwo.linear_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    (ι : R →+* K) (hi : Function.Injective ι)
    {f g : R⟦X⟧} {r : ℕ} (hr : RankTwo (f, g) r) (A B : K) (hn : A ≠ 0 ∨ B ≠ 0) :
    C A * PowerSeries.map ι f + C B * PowerSeries.map ι g ≠ 0 := by
  obtain ⟨j, _, h⟩ := hr
  have ht := hi.ne h
  dsimp only at ht
  rw [map_mul, map_mul] at ht
  have hk := sub_ne_zero.mpr ht
  intro hzero
  have he₀ := congrArg (coeff r) hzero
  have he₁ := congrArg (coeff (r + j)) hzero
  simp only [map_add, coeff_C_mul, coeff_map, map_zero] at he₀ he₁
  rcases hn with hA | hB
  · exact mul_ne_zero hA hk
      (by linear_combination ι (coeff (r + j) g) * he₀ - ι (coeff r g) * he₁)
  · exact mul_ne_zero hB hk
      (by linear_combination ι (coeff r f) * he₁ - ι (coeff (r + j) f) * he₀)

section GeneralDomainCubic

variable {S : Type*} [CommRing S] [IsDomain S] [CharZero S]

lemma clear_proj_general {p : ℕ} [Fact p.Prime] {a : S}
    (ha : (p : S) ∣ a) (hsep : ∀ y : S, (∀ d : ℕ, (p : S) ^ d ∣ y) → y = 0)
    (f : J S → S) (hf : ∀ x : J S, ∀ d : S, con d ∣ x → d ∣ f x)
    (v : ℕ → J S × J S)
    (hv : ∀ n, proj f (v (n + 1)) = base (p : S) a (proj f (v n)))
    (hd : ∀ n, Both (con ((p : S) ^ n)) (v n)) (n : ℕ) :
    f (v n).1 = 0 ∧ f (v n).2 = 0 := by
  have he : ∀ k, proj f (v k) = 0 := by
    intro k
    induction k with
    | zero =>
      exact recover (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ha hsep
        (fun i ↦ proj f (v i)) hv
        (fun i ↦ ⟨hf _ _ (hd i).1, hf _ _ (hd i).2⟩)
    | succ k ih => simp [hv, ih, base]
  exact ⟨congrArg Prod.fst (he n), congrArg Prod.snd (he n)⟩

lemma recover_four_general {p : ℕ} [Fact p.Prime] {a : S}
    (ha : (p : S) ∣ a) (hsep : ∀ y : S, (∀ d : ℕ, (p : S) ^ d ∣ y) → y = 0)
    (v : ℕ → J S × J S)
    (hv : ∀ n, v (n + 1) = base (factor (p : S) ((p : S) ^ n)) (con a) (v n))
    (hd : ∀ n, Both (con ((p : S) ^ n)) (v n)) : v 0 = 0 := by
  have hb := clear_proj_general ha hsep J.b (fun x q h ↦ (con_dvd q x h).1) v (by
    intro n; rw [hv]
    simp only [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor]) hd
  have hd' := clear_proj_general ha hsep J.d (fun x q h ↦ (con_dvd q x h).2.1) v (by
    intro n; rw [hv]
    simp [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor, (hb n).2]) hd
  have he := clear_proj_general ha hsep J.e (fun x q h ↦ (con_dvd q x h).2.2.1) v (by
    intro n; rw [hv]
    simp [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor, (hb n).2, (hd' n).2]) hd
  have hh := clear_proj_general ha hsep J.h (fun x q h ↦ (con_dvd q x h).2.2.2) v (by
    intro n; rw [hv]
    simp [proj, base, sub_eq_add_neg, jAdd, jNeg, jMul, con_def, factor, (hb n).2, (hd' n).2,
      (he n).2]) hd
  exact Prod.ext (J.ext (hb 0).1 (hd' 0).1 (he 0).1 (hh 0).1)
    (J.ext (hb 0).2 (hd' 0).2 (he 0).2 (hh 0).2)

lemma transfer_wedge_general {p : ℕ} [Fact p.Prime] {a : S}
    {u : S⟦X⟧} {w : S⟦X⟧ × S⟦X⟧}
    (ha : (p : S) ∣ a) (hsep : ∀ y : S, (∀ d : ℕ, (p : S) ^ d ∣ y) → y = 0)
    (hw : System p a u w) (hv : vals w ≠ 0) (x y : S)
    (h : X ^ 4 ∣ C x * w.2 - C y * w.1) :
    obstruction (p : S) a x y = 0 := by
  let v n := mix (p : S) a ((p : S) ^ n) (left p a w n) (right p a u w n)
  have hm0 := recover_four_general ha hsep v (by
    intro n; simp only [v, pow_succ, left_step, right_step, mix_step])
    (fun n ↦ mix_dvd _ _ _ _ _ (match_dvd (show Match p a u w w from hw) n))
  have hm : mix (p : S) a 1 (take w.1, take w.2) (take (u * rev w.1), take (u * rev w.2)) = 0 := by
    simpa only [v, pow_zero, left, right, walk] using hm0
  have hr := take_four h
  rw [map_sub, map_mul, map_mul, take_C, take_C] at hr
  have hh : X ^ 4 ∣ rev (C x * w.2 - C y * w.1) := by
    apply dvd_trans _ (map_dvd rev h)
    rw [map_pow, revX, mul_pow]
    exact dvd_mul_right _ _
  have hs := take_four (dvd_mul_of_dvd_right hh u)
  rw [map_sub, map_mul rev, map_mul rev, revC, revC, mul_sub,
    mul_left_comm u, mul_left_comm u, map_sub, map_mul take (C x), map_mul take (C y),
    take_C, take_C] at hs
  have ho := wedge_id (con x) (con y) (con (scale (p : S) a))
    (take w.1) (take w.2) (take (u * rev w.1)) (take (u * rev w.2))
    (v11 (p : S) a 1) (v12 (p : S) a 1) (v21 (p : S) a 1) (v22 (p : S) a 1)
    (congrArg Prod.fst hm) (congrArg Prod.snd hm) hr hs
  have hu := (system_jet (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    ha hsep hw hv).1
  by_cases hb : constantCoeff w.1 = 0
  · refine J.cancel ?_ ho.2
    change constantCoeff (u * rev w.2) ≠ 0
    rw [map_mul, hu, one_mul, (rev_low _).1]
    exact fun he ↦ hv (Prod.ext hb he)
  · refine J.cancel ?_ ho.1
    change constantCoeff (u * rev w.1) ≠ 0
    rwa [map_mul, hu, one_mul, (rev_low _).1]

theorem four_general {p : ℕ} [Fact p.Prime] {a : S}
    {u : S⟦X⟧} {w : S⟦X⟧ × S⟦X⟧}
    (ha : (p : S) ∣ a) (ha' : a ≠ 0)
    (hsep : ∀ y : S, (∀ d : ℕ, (p : S) ^ d ∣ y) → y = 0)
    (hell : ell (p : S) a ≠ 0) (hdef : defect (p : S) a ≠ 0)
    (h : System p a u w) (hn : w.1 ≠ 0 ∨ w.2 ≠ 0) : ∃ r, RankTwo w r := by
  obtain ⟨f, g⟩ := w
  have hp_prime : p.Prime := Fact.out
  have hp : (p : S) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hp2_1 : (p : S) ^ 2 - 1 ≠ 0 := by
    intro h0
    have h1 : (p : S) ^ 2 = 1 := sub_eq_zero.mp h0
    have hnat : p ^ 2 = 1 := by exact_mod_cast h1
    have := hp_prime.two_le
    nlinarith
  obtain ⟨r, b, c, rfl, rfl, hv, hs⟩ := strip hp h hn
  have hsep_rank : ∃ j : ℕ, j ≤ 3 ∧
      constantCoeff b * coeff j c ≠ constantCoeff c * coeff j b := by
    by_contra! hh
    apply hv
    have he : X ^ 4 ∣ C (constantCoeff b) * c - C (constantCoeff c) * b := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [map_sub, coeff_C_mul, coeff_C_mul, hh i (by omega), sub_self]
    have hobs := transfer_wedge_general ha hsep hs hv (constantCoeff b) (constantCoeff c) he
    have h₁ := congrArg J.d hobs
    rw [obstruction_one] at h₁
    have hfirst : first (p : S) a (constantCoeff b) (constantCoeff c) = 0 :=
      (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero (by norm_num) hell)
    have hy0 : constantCoeff c = 0 := by
      by_contra hy
      have h₃ := congrArg J.h hobs
      rw [obstruction_three, hfirst, mul_zero, zero_add] at h₃
      have hlast : last (p : S) a (constantCoeff b) (constantCoeff c) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left (by norm_num))).resolve_left
          (mul_ne_zero (mul_ne_zero hp hp2_1) hy)
      have hk := first_last (p : S) a (constantCoeff b) (constantCoeff c)
      rw [hfirst, hlast, mul_zero, mul_zero, zero_sub, neg_eq_zero] at hk
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha' hp) (pow_ne_zero 2 hy)) hdef hk
    have hx0 : constantCoeff b = 0 := by
      rw [hy0] at hfirst
      simpa [first, ha'] using hfirst
    exact Prod.ext hx0 hy0
  obtain ⟨j, hj, he⟩ := hsep_rank
  refine ⟨r, j, hj, ?_⟩
  have hc (x : S⟦X⟧) : coeff r (X ^ r * x) = constantCoeff x := by
    simpa using coeff_X_pow_mul x r 0
  dsimp only
  rw [add_comm r j, hc, hc, coeff_X_pow_mul, coeff_X_pow_mul]
  exact he

end GeneralDomainCubic

section PadicCubic

variable {p : ℕ} [Fact p.Prime] {a : ℤ_[p]}

lemma defect_ne (ha : (p : ℤ_[p]) ∣ a) : defect (p : ℤ_[p]) a ≠ 0 := by
  intro h
  have he := defect_dvd ha
  rw [h, zero_add] at he
  have h' : (p : ℤ_[p]) ^ 2 ∣ ((2 - 4 * (p : ℤ) : ℤ) : ℤ_[p]) := by push_cast; exact he
  rw [PadicInt.pow_p_dvd_int_iff] at h'
  have hd : (p : ℤ) ∣ 2 := by
    convert dvd_add (dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) h')
      (dvd_mul_left (p : ℤ) 4) using 1
    ring
  have hp := (Fact.out : p.Prime).two_le
  have he₂ : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hd
  have he₃ : p = 2 := by omega
  subst p
  norm_num at h'

lemma ell_ne (ha : (p : ℤ_[p]) ∣ a) :
    ell (p : ℤ_[p]) a ≠ 0 := by
  have er : PadicInt.toZMod a = 0 := by
    rwa [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  intro h
  have he := congrArg PadicInt.toZMod h
  simp [ell, er] at he

end PadicCubic

end SignedReciprocity.Cubic

end TruthMines.SprungChromaticConjectures
end
