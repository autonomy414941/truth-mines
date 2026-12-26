module

public import TruthMines.Results.AbcSpectrum.Window

/-!
# Moving the triples into the upper half of the logarithmic height interval

Replacing `b,c` by their `k`-th powers loses at most `log k` in the
logarithmic saving. For each fixed exponent the transformation is injective.
-/

open Filter Real UniqueFactorizationMonoid
open scoped Classical

@[expose] public noncomputable section

namespace TruthMines.Results.AbcSpectrum

private lemma power_bound {a b c : ℕ} (h : a+b = c) (k : ℕ) :
    c * (c^k - b^k) ≤ k * c^k * a := by
  have hbc : b ≤ c := by omega
  induction k with
  | zero => simp
  | succ k ih =>
    have he : c^(k+1) - b^(k+1) = c * (c^k-b^k) + a * b^k := by
      have h₀ := Nat.sub_add_cancel (Nat.pow_le_pow_left hbc k)
      have h₁ := Nat.sub_add_cancel (Nat.pow_le_pow_left hbc (k+1))
      rw [pow_succ', pow_succ'] at h₁ ⊢
      nlinarith only [h₁, congrArg (c * ·) h₀, congrArg (· * b^k) h]
    rw [he, pow_succ']
    calc
      _ ≤ c * (k * c^k * a + a * c^k) := by gcongr
      _ = _ := by ring

private lemma power_radical {a b c k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a+b = c) (hk : k ≠ 0) :
    c * (radical ((c^k-b^k)*b^k*c^k) : ℕ) ≤ k * c^k * radical (a*b*c) := by
  have hc : 0 < c := by omega
  obtain ⟨z,hz⟩ : a ∣ c^k - b^k := by
    simpa [show c-b = a by omega] using Nat.sub_dvd_pow_sub_pow c b k
  have h₀ : 0 < z := Nat.pos_of_mul_pos_left
    (hz ▸ Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega : b < c) hk) : 0 < a*z)
  have he : c*z ≤ k*c^k := by
    apply le_of_mul_le_mul_right _ ha
    simpa only [hz,mul_left_comm,mul_comm,mul_assoc] using power_bound h k
  have hd : (c^k-b^k)*b^k*c^k ∣ z * (a*b*c)^k := by
    rw [hz, mul_pow, mul_pow]
    have := Nat.mul_dvd_mul (dvd_refl z)
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_pow_self a hk) (dvd_refl (b^k)))
        (dvd_refl (c^k)))
    simpa only [mul_assoc, mul_comm, mul_left_comm] using this
  have hr : radical ((c^k-b^k)*b^k*c^k) ∣ z * radical (a*b*c) :=
    (radical_dvd_radical hd (by positivity)).trans (radical_mul_dvd.trans
      (Nat.mul_dvd_mul radical_dvd_self radical_pow_dvd))
  calc
    _ ≤ c * (z * radical (a*b*c)) :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos h₀ (Nat.radical_pos _)) hr)
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ he

private def power (k : ℕ) (t : Triple) : Triple :=
  (t.2.2^k - t.2.1^k, t.2.1^k, t.2.2^k)

private lemma power_mem {t : Triple} {H L : ℝ} (ht : t ∈ window 1 H (L + log H)) :
    let k := ⌊H / log t.2.2⌋₊
    (1 ≤ k ∧ k ≤ ⌊H⌋₊) ∧ power k t ∈ window (H/2) H L := by
  rcases t with ⟨a,b,c⟩
  obtain ⟨ha,hb,h,hp,h₁,h₂,hr⟩ := ht
  change 0 < a at ha
  change 0 < b at hb
  change a+b = c at h
  change a.Coprime b at hp
  change 1 < log c at h₁
  change log c ≤ H at h₂
  change log (radical (a*b*c) : ℕ) + (L+log H) < log c at hr
  let k := ⌊H/log c⌋₊
  have hc : 0 < c := by omega
  have hl : 0 < log c := by linarith
  have hH : 0 < H := hl.trans_le h₂
  have hk : 0 < k := Nat.floor_pos.mpr ((one_le_div hl).mpr h₂)
  have hu : (k : ℝ) ≤ H / log c := Nat.floor_le (by positivity)
  have hkH := hu.trans (div_le_self hH.le h₁.le)
  have he : log ((c^k : ℕ) : ℝ) = k * log c := by rw [Nat.cast_pow,log_pow]
  have hbc : b^k < c^k := Nat.pow_lt_pow_left (by omega) hk.ne'
  refine ⟨⟨hk,Nat.le_floor hkH⟩, Nat.sub_pos_of_lt hbc, pow_pos hb k,
    Nat.sub_add_cancel hbc.le, (Nat.coprime_sub_self_left hbc.le).mpr
      (((Nat.coprime_sub_self_left (show b ≤ c by omega)).mp
        (by rwa [show c-b = a by omega])).pow k k), ?_, ?_, ?_⟩
  · change H / 2 < log ((c^k : ℕ) : ℝ)
    rw [he]
    have hlu : H < ((k:ℝ)+1) * log c :=
      (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (H/log c))
    nlinarith [(show (1:ℝ) ≤ k by exact_mod_cast hk)]
  · change log ((c^k : ℕ) : ℝ) ≤ H
    rw [he]
    exact (le_div_iff₀ hl).mp hu
  · let r := radical (a*b*c)
    let r' := radical ((c^k-b^k)*b^k*c^k)
    have h₀ : 0 < (c:ℝ) := by positivity
    have hc' : 0 < ((c^k:ℕ):ℝ) := by positivity
    have hkr : 0 < (k:ℝ) := by positivity
    have hR : 0 < (r:ℝ) := Nat.cast_pos.mpr (Nat.radical_pos _)
    have hR' : 0 < (r':ℝ) := Nat.cast_pos.mpr (Nat.radical_pos _)
    have hh : (c:ℝ) * r' ≤ (k:ℝ) * ((c^k : ℕ) : ℝ) * r := by
      exact_mod_cast power_radical ha hb h hk.ne'
    have hlog := log_le_log (mul_pos h₀ hR') hh
    rw [log_mul h₀.ne' hR'.ne',log_mul (mul_pos hkr hc').ne' hR.ne',
      log_mul hkr.ne' hc'.ne'] at hlog
    change log (r':ℝ) + L < log ((c^k:ℕ):ℝ)
    change log (r:ℝ) + _ < _ at hr
    linarith [log_le_log hkr hkH]

/-- At most `⌊H⌋` different triples can lift to a given output. -/
theorem lift_count (H L : ℝ) :
    (window 1 H (L+log H)).ncard ≤ ⌊H⌋₊ * (window (H/2) H L).ncard := by
  let f (t : Triple) := (⌊H/log t.2.2⌋₊, power ⌊H/log t.2.2⌋₊ t)
  let s : Set ℕ := ↑(Finset.Icc 1 ⌊H⌋₊)
  have he : s.ncard = ⌊H⌋₊ := by simp only [s, Set.ncard_coe_finset, Nat.card_Icc]; omega
  rw [← he, ← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn f _ _ ((Finset.finite_toSet _).prod (window_finite _ _ _))
  · intro t ht
    exact ⟨Finset.mem_Icc.mpr (power_mem ht).1, (power_mem ht).2⟩
  · rintro ⟨a,b,c⟩ ht ⟨d,e,g⟩ hu h
    have hk : 0 < ⌊H/log c⌋₊ := (power_mem ht).1.1
    have h₁ : a+b = c := ht.2.2.1
    have h₂ : d+e = g := hu.2.2.1
    simp only [f,power,Prod.mk.injEq] at h
    rw [← h.1] at h
    have := Nat.pow_left_inj hk.ne' |>.mp h.2.2.1
    have := Nat.pow_left_inj hk.ne' |>.mp h.2.2.2
    exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

end TruthMines.Results.AbcSpectrum
