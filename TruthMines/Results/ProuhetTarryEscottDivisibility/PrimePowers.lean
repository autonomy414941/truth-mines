module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.MixedDifferences
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Data.Int.ModEq

/-!
# Refining a period by a prime factor

For q a power of p, the q-th unit difference agrees modulo p with a single
step of length q. On a function of period pq, q(p−1) unit steps therefore
produce a function of period q modulo p. Dividing out p and iterating controls
the discrepancy of each residue count.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

open Finset Function fwdDiff

variable {n p s q k m : ℕ} {a b : Fin n → ℤ}

/-- Indicator of a residue class, including for negative inputs. -/
def hit (q : ℕ) (r x : ℤ) : ℤ := if (q : ℤ) ∣ x - r then 1 else 0

lemma hit_periodic (q : ℕ) (r : ℤ) : Periodic (hit q r) (q : ℤ) := by
  intro x
  simp [hit, add_sub_right_comm x (q : ℤ) r]

/-- Number of entries in a residue class. -/
def count (a : Fin n → ℤ) (q : ℕ) (r : ℤ) : ℕ :=
  #{i | (q : ℤ) ∣ a i - r}

lemma count_le (a : Fin n → ℤ) (q : ℕ) (r : ℤ) : count a q r ≤ n := by
  simpa [count] using card_filter_le (s := (univ : Finset (Fin n))) (fun i => (q : ℤ) ∣ a i - r)

lemma gap_hit (a b : Fin n → ℤ) (q : ℕ) (r : ℤ) :
    gap a b (hit q r) = (count a q r : ℤ) - count b q r := by
  simp [gap, hit, count]

lemma Balanced.count_eq (hb : Balanced a b q) (r : ℤ) : count a q r = count b q r := by
  have h := hb _ (hit_periodic q r)
  rw [gap_hit, sub_eq_zero] at h
  exact_mod_cast h

private lemma sum_hits (hq : 0 < q) {f : ℤ → ℤ} (hf : Periodic f (q : ℤ)) (x : ℤ) :
    (∑ r ∈ range q, f r * hit q r x) = f x := by
  have hpos : 0 < (q : ℤ) := by exact_mod_cast hq
  have hmem : (x % q).toNat ∈ range q := mem_range.mpr (by
    have := Int.emod_lt_of_pos x hpos
    omega)
  have hn := Int.toNat_of_nonneg (Int.emod_nonneg x hpos.ne')
  rw [sum_eq_single_of_mem _ hmem]
  · have hd : (q : ℤ) ∣ x - x % q := by
      rw [Int.emod_def, sub_sub_cancel]
      exact dvd_mul_right _ _
    rw [hn, hit, ite_eq_left hd, mul_one, Int.emod_def, mul_comm (q : ℤ)]
    exact hf.sub_int_mul_eq (x / (q : ℤ))
  · intro r hr hne
    have hd : ¬ (q : ℤ) ∣ x - r := by
      intro he
      have e : (r : ℤ) % q = x % q := Int.modEq_iff_dvd.mpr he
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast mem_range.mp hr)] at e
      omega
    simp [hit, hd]

lemma balanced_of_gap_hit (hq : 0 < q) (he : ∀ r, gap a b (hit q r) = 0) :
    Balanced a b q := by
  intro f hf
  have hs (u : Fin n → ℤ) : (∑ i, f (u i)) = ∑ r ∈ range q, f r * ∑ i, hit q r (u i) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => (sum_hits hq hf (u i)).symm)
  rw [gap, hs a, hs b, ← sum_sub_distrib]
  refine sum_eq_zero fun r _ => ?_
  rw [← mul_sub, show (∑ i, hit q r (a i)) - ∑ i, hit q r (b i) = 0 from he r, mul_zero]

lemma step_congruence (hp : p.Prime) (s : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    (p : ℤ) ∣ Δ_[((p ^ s : ℕ) : ℤ)] f x - Δ_[1]^[p^s] f x := by
  let u (i : ℕ) := (p ^ s).choose i • Δ_[1]^[i] f x
  have h0 : 0 ∈ range (p ^ s) := mem_range.mpr (pow_pos hp.pos _)
  have hd : (p : ℤ) ∣ ∑ i ∈ (range (p ^ s)).erase 0, u i := by
    apply dvd_sum
    intro i hi
    obtain ⟨hne, hlt⟩ := mem_erase.mp hi
    have hx := hp.dvd_choose_pow hne (mem_range.mp hlt).ne
    unfold u
    rw [nsmul_eq_mul]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hx) _
  have h := shift_eq_sum_fwdDiff_iter (1 : ℤ) f (p^s) x
  rw [nsmul_eq_mul, mul_one, sum_range_succ, ← sum_erase_add _ _ h0, Nat.choose_zero_right,
    one_smul, iterate_zero_apply, Nat.choose_self, one_smul] at h
  change _ ∣ f (x + ↑(p ^ s : ℕ)) - f x - _
  rw [h, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  exact hd

private lemma block_dvd (hp : p.Prime) (s : ℕ) (f : ℤ → ℤ)
    (hf : Periodic f ((↑(p ^ (s+1) : ℕ)) : ℤ)) (x : ℤ) :
    (p : ℤ) ∣ mixed (p^s) (p^s * (p-1)) f x := by
  have e : p^s + p^s * (p-1) = p^(s+1) := by
    rw [pow_succ, Nat.mul_sub, mul_one, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hp.pos)]
  rw [mixed_eq]
  have h := step_congruence hp s (Δ_[1]^[p^s * (p-1)] f) x
  rw [← iterate_add_apply, e] at h
  have he := step_congruence hp (s+1) f x
  rw [fwdDiff, hf x, sub_self, zero_sub, dvd_neg] at he
  simpa using dvd_add h he

lemma periodic_diff {f : ℤ → ℤ} {c : ℤ} (hf : Periodic f c) (k : ℕ) :
    Periodic (Δ_[1]^[k] f) c := by
  intro x
  rw [← fwdDiff_iter_comp_add, show (fun y => f (y + c)) = f from funext hf]

/-- Remove one prime factor while retaining the original period. -/
lemma peel_period {f : ℤ → ℤ} {c : ℤ} (hf : Periodic f c)
    (h : ∀ x, (p : ℤ) ∣ mixed q k f x) (m : ℕ) :
    ∃ g : ℤ → ℤ, Periodic g c ∧ mixed q (m + k) f = (p : ℤ) • mixed q m g := by
  let u := Δ_[(1 : ℤ)]^[k] f
  let g : ℤ → ℤ := fun x => u x / p
  refine ⟨g, fun x => congrArg (· / (p : ℤ)) (periodic_diff hf k x), ?_⟩
  have he : mixed q k f = (p : ℤ) • Δ_[(q : ℤ)] g := by
    rw [mixed_eq]
    ext x
    have hd := h x
    rw [mixed_eq] at hd
    change (p : ℤ) ∣ u (x + q) - u x at hd
    have he : u x % p = u (x + q) % p := Int.modEq_iff_dvd.mpr hd
    have ht := Int.emod_add_mul_ediv (u x) (p : ℤ)
    rw [he] at ht
    change u (x + q) - u x = (p : ℤ) • (u (x + q) / p - u x / p)
    rw [zsmul_eq_mul, Int.cast_id, mul_sub]
    have := Int.emod_add_mul_ediv (u (x+q)) (p : ℤ)
    omega
  unfold mixed at *
  rw [iterate_add_apply, he, fwdDiff_iter_const_smul]

/-- Each block of q(p−1) unit steps contributes one factor p. -/
theorem prime_power_difference (hp : p.Prime) (s t : ℕ) (f : ℤ → ℤ)
    (hf : Periodic f (↑(p ^ (s+1) : ℕ) : ℤ)) (x : ℤ) :
    (p : ℤ) ^ t ∣ mixed (p^s) (t * (p^s * (p-1))) f x := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Nat.succ_mul]
    obtain ⟨g, hg, he⟩ := peel_period hf (block_dvd hp s f hf) (t * (p^s * (p-1)))
    rw [he, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    exact mul_dvd_mul_left _ (ih g hg)

/-- Congruence for every test function at the next period. -/
theorem Moments.prime_power_gap (hm : Moments a b) (hp : p.Prime) (hb : Balanced a b (p^s))
    (ht : m * (p^s * (p-1)) < n) {f : ℤ → ℤ} (hf : Periodic f (↑(p ^ (s+1) : ℕ) : ℤ)) :
    (p : ℤ) ^ m ∣ gap a b f :=
  hm.dvd_gap hb (pow_pos hp.pos _) ht f _ (prime_power_difference hp s m f hf)

/-- A sufficient size criterion for exact agreement at the next period. -/
theorem Moments.balanced_pow (hm : Moments a b) (hp : p.Prime)
    (ht : m * (p^s * (p-1)) < n) (hn : n < p^m) : Balanced a b (p^(s+1)) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have hb : Balanced a b (p^s) := by
      cases s with
      | zero => simpa using balanced_one a b
      | succ s =>
        apply ih s (Nat.lt_succ_self _)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right hp.pos (Nat.le_succ s)))) ht
    apply balanced_of_gap_hit (pow_pos hp.pos _)
    intro r
    have hd := hm.prime_power_gap hp hb ht (hit_periodic _ r)
    rw [gap_hit] at hd ⊢
    have hh : (n : ℤ) < (p : ℤ)^m := by exact_mod_cast hn
    have ha := count_le a (p^(s+1)) r
    have hb' := count_le b (p^(s+1)) r
    by_contra he
    rcases lt_or_gt_of_ne he with hn | hp
    · have := Int.le_of_dvd (neg_pos.mpr hn) (dvd_neg.mpr hd)
      omega
    · have := Int.le_of_dvd hp hd
      omega

/-- Uniform extra prime powers on top of the factorial divisor. -/
theorem Moments.prime_power_factorial {a b : Fin (k+1) → ℤ} (hm : Moments a b)
    (hp : p.Prime) (ht : m * (p^s * (p-1)) ≤ k) (hn : k+1 < p^m) :
    (p : ℤ) ^ (s+1) * k.factorial ∣ constant a b := by
  have hb := hm.balanced_pow hp (Nat.lt_succ_of_le ht) hn
  simpa using hm.factorial_mul_dvd hb (pow_pos hp.pos _)

end TruthMines.Results.ProuhetTarryEscottDivisibility
