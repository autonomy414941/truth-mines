import TruthMines.ExceptionalAbc.Collision
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq

/-!
# From a collision to a primitive abc triple

Cancel all prime powers common to the two products. Oddness preserves
the congruence, and the two remaining products have disjoint support.
The radical below is Mathlib's radical in the natural numbers.
-/

open Finset Real UniqueFactorizationMonoid
noncomputable section

namespace ExceptionalAbc

variable {ι : Type*} [Fintype ι] {p : ι → ℕ} {m : ℕ} {X B : ℝ}

def value (p x : ι → ℕ) : ℕ := ∏ i, p i ^ x i

lemma value_pos (hp : ∀ i, (p i).Prime) (x : ι → ℕ) : 0 < value p x :=
  prod_pos fun i _ => pow_pos (hp i).pos _

private lemma value_mul (p x y : ι → ℕ) :
    value p x * value p y = value p (fun i => x i + y i) := by
  simp [value, pow_add, prod_mul_distrib]

private lemma radical_value (p x : ι → ℕ) :
    radical (value p x) ∣ ∏ i, p i :=
  radical_prod_dvd.trans (prod_dvd_prod_of_dvd _ _ fun _ _ =>
    radical_pow_dvd.trans radical_dvd_self)

private lemma coprime_sub (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (x y : ι → ℕ) : Nat.Coprime (value p (x - y)) (value p (y - x)) := by
  apply Nat.Coprime.prod_left
  intro i _
  apply Nat.Coprime.prod_right
  intro j _
  by_cases e : i = j
  · subst j
    rcases le_total (x i) (y i) with h|h <;> simp [Nat.sub_eq_zero_of_le h]
  · exact ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne e)).pow _ _

private lemma le_of_value_sub_eq_one (hp : ∀ i, (p i).Prime) {x y : ι → ℕ}
    (h : value p (x - y) = 1) : x ≤ y := by
  intro i
  have hd : p i ^ (x i - y i) ∣ value p (x - y) := dvd_prod_of_mem _ (mem_univ i)
  rw [h, Nat.dvd_one, Nat.pow_eq_one] at hd
  exact Nat.sub_eq_zero_iff_le.mp (hd.resolve_left (hp i).ne_one)

private lemma value_ne (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {x y : ι → ℕ} (h : x ≠ y) : value p (x - y) ≠ value p (y - x) := by
  intro e
  have hc := coprime_sub hp hinj x y
  rw [e, Nat.coprime_self] at hc
  exact h (le_antisymm (le_of_value_sub_eq_one hp (e.trans hc)) (le_of_value_sub_eq_one hp hc))

private lemma cancel (hp : ∀ i, (p i).Prime) (hodd : ∀ i, 2 < p i)
    {x y : ι → ℕ} (h : value p x ≡ value p y [MOD 2^m]) :
    value p (x - y) ≡ value p (y - x) [MOD 2^m] := by
  let z := fun i => min (x i) (y i)
  have hc : Nat.Coprime (2^m) (value p z) :=
    Nat.Coprime.prod_right fun i _ =>
      ((Nat.coprime_primes Nat.prime_two (hp i)).mpr (hodd i).ne).pow _ _
  apply Nat.ModEq.cancel_left_of_coprime hc
  rw [value_mul, value_mul]
  have hx : (fun i => z i + (x - y) i) = x := by
    funext i
    simp [z, add_comm, Nat.sub_add_min_cancel]
  have hy : (fun i => z i + (y - x) i) = y := by
    funext i
    simp only [z, Pi.sub_apply]
    rw [add_comm, min_comm, Nat.sub_add_min_cancel]
  rwa [hx, hy]

private lemma log_value (hp : ∀ i, (p i).Prime) (hX : ∀ i, (p i : ℝ) ≤ X)
    (x y : ι → ℕ) : log (value p (x - y)) ≤ dist x y * log X := by
  have hpos (i : ι) : (0 : ℝ) < p i := by exact_mod_cast (hp i).pos
  rw [value, Nat.cast_prod, log_prod (by
    intro i _
    exact_mod_cast (pow_pos (hp i).pos _).ne'), dist, sum_mul]
  apply sum_le_sum
  intro i _
  rw [Nat.cast_pow, log_pow, Pi.sub_apply]
  exact mul_le_mul_of_nonneg_left (log_le_log (hpos i) (hX i)) (by positivity)

private lemma radical_saving {a b c P : ℕ} (ha : 0 < a) (hab : a + b = c)
    (hP : 0 < P) (hbc : radical (b * c) ∣ P) (ha' : 2^m ∣ a) :
    2^m * radical (a * b * c) ≤ c * 2 * P := by
  obtain ⟨k, rfl⟩ := ha'
  have hk : 0 < k := Nat.pos_of_mul_pos_left ha
  have hdiv : radical (2^m * k * b * c) ∣ (2 * k) * P := by
    rw [mul_assoc (2^m * k)]
    exact radical_mul_dvd.trans (Nat.mul_dvd_mul
      (radical_mul_dvd.trans (Nat.mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
        radical_dvd_self)) hbc)
  calc
    _ ≤ 2^m * (2 * k * P) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hdiv)
    _ = (2^m * k) * 2 * P := by ring
    _ ≤ _ := by
      have h : 2^m * k ≤ c := by omega
      gcongr

private lemma make_triple (hp : ∀ i, (p i).Prime) {b c : ℕ} (hb : 0 < b) (hbc : b < c)
    (hcop : Nat.Coprime b c) (hmod : b ≡ c [MOD 2^m])
    (hrad : radical (b * c) ∣ ∏ i, p i) (hheight : log c ≤ B) :
    ∃ a : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      m * log 2 ≤ log c ∧ log c ≤ B ∧
      m * log 2 + log (radical (a * b * c) : ℕ) ≤ log c + log 2 + ∑ i, log (p i) := by
  have ha : 0 < c - b := Nat.sub_pos_of_lt hbc
  have hsum : c - b + b = c := Nat.sub_add_cancel hbc.le
  have hc : 0 < c := by omega
  have hP : 0 < ∏ i, p i := prod_pos fun i _ => (hp i).pos
  refine ⟨c - b, ha, hb, hsum, (Nat.coprime_sub_self_left hbc.le).mpr hcop.symm,
    ?_, hheight, ?_⟩
  · have h : 2^m ≤ c := (Nat.le_of_dvd ha hmod.dvd').trans (Nat.sub_le _ _)
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast h)
  · have h := radical_saving ha hsum hP hrad hmod.dvd'
    have h' := log_le_log (x := ((2^m * radical ((c - b) * b * c) : ℕ) : ℝ))
      (y := ((c * 2 * ∏ i, p i : ℕ) : ℝ))
      (by exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < 2) m) (Nat.radical_pos _))
      (by exact_mod_cast h)
    have h₁ : (0 : ℝ) < radical ((c - b) * b * c) := by exact_mod_cast Nat.radical_pos _
    have h₂ : (0 : ℝ) < ∏ i, (p i : ℝ) := by exact_mod_cast hP
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_prod, log_mul (by positivity) h₁.ne',
      log_pow, log_mul (by positivity) h₂.ne', log_mul (by positivity) (by norm_num),
      log_prod (fun i _ => by exact_mod_cast (hp i).ne_zero)] at h'
    exact h'

/-- The arithmetic step with the reduced ratio retained. This identifies
the two possible ratios of words producing any given triple. -/
theorem triple_with_ratio (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hodd : ∀ i, 2 < p i) (hX : ∀ i, (p i : ℝ) ≤ X) (hx : 1 ≤ X) {x y : ι → ℕ}
    (hne : x ≠ y) (h : value p x ≡ value p y [MOD 2^m])
    (hd : dist x y ≤ B) (hd' : dist y x ≤ B) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      m * log 2 ≤ log c ∧ log c ≤ B * log X ∧
      m * log 2 + log (radical (a * b * c) : ℕ) ≤ log c + log 2 + ∑ i, log (p i) ∧
      (value p x * c = value p y * b ∨ value p x * b = value p y * c) := by
  have hcop := coprime_sub hp hinj x y
  have hmod := cancel hp hodd h
  have hrad : radical (value p (x - y) * value p (y - x)) ∣ ∏ i, p i := by
    rw [value_mul]
    exact radical_value _ _
  have eq : value p x * value p (y - x) = value p y * value p (x - y) := by
    rw [value_mul, value_mul]
    congr 1
    funext i
    simp only [Pi.sub_apply]
    omega
  rcases (value_ne hp hinj hne).lt_or_gt with hlt | hlt
  · obtain ⟨a, ha, hb, hab, hc, hl, hu, hs⟩ :=
      make_triple hp (value_pos hp _) hlt hcop hmod hrad
        ((log_value hp hX y x).trans (mul_le_mul_of_nonneg_right hd' (log_nonneg hx)))
    exact ⟨a, _, _, ha, hb, hab, hc, hl, hu, hs, .inl eq⟩
  · rw [mul_comm] at hrad
    obtain ⟨a, ha, hb, hab, hc, hl, hu, hs⟩ :=
      make_triple hp (value_pos hp _) hlt hcop.symm hmod.symm hrad
        ((log_value hp hX x y).trans (mul_le_mul_of_nonneg_right hd (log_nonneg hx)))
    exact ⟨a, _, _, ha, hb, hab, hc, hl, hu, hs, .inr eq⟩

/-- The arithmetic step for two distinct exponent words. -/
theorem triple_of_collision (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hodd : ∀ i, 2 < p i) (hX : ∀ i, (p i : ℝ) ≤ X) (hx : 1 ≤ X) {x y : ι → ℕ}
    (hne : x ≠ y) (h : value p x ≡ value p y [MOD 2^m])
    (hd : dist x y ≤ B) (hd' : dist y x ≤ B) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b ∧
      m * log 2 ≤ log c ∧ log c ≤ B * log X ∧
      m * log 2 + log (radical (a * b * c) : ℕ) ≤ log c + log 2 + ∑ i, log (p i) := by
  obtain ⟨a, b, c, ha, hb, hab, hc, hl, hu, hs, _⟩ :=
    triple_with_ratio hp hinj hodd hX hx hne h hd hd'
  exact ⟨a, b, c, ha, hb, hab, hc, hl, hu, hs⟩

end ExceptionalAbc
