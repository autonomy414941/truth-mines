import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import TruthMines.SierpinskiSelfridgeCoverings.Defs

set_option autoImplicit false

namespace TruthMines.SierpinskiSelfridgeCoverings

/-- Checks `p % f ≠ 0` for `len` consecutive divisors starting at `f`. -/
def checkNoDivChunk (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | f, len + 1 =>
      if Nat.ble (p + 1) (f * f) then true
      else !(p % f == 0) && checkNoDivChunk p (f + 1) len

/-- Two-level chunked trial division (`outer` blocks of `chunk` divisors). -/
def checkNoDivBlocks (p chunk : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | f, outer + 1 =>
      if Nat.ble (p + 1) (f * f) then true
      else checkNoDivChunk p f chunk && checkNoDivBlocks p chunk (f + chunk) outer

/-- Pure-kernel `Nat.ble`-based primality checker using `outer` blocks of `chunk` divisors. -/
def checkPrimeBounded (p chunk outer : ℕ) : Bool :=
  Nat.ble 2 p &&
  Nat.ble (p + 1) ((2 + chunk * outer) * (2 + chunk * outer)) &&
  checkNoDivBlocks p chunk 2 outer

def checkPrimeSmall (p : ℕ) : Bool :=
  checkPrimeBounded p 32 32

theorem checkNoDivChunk_sound {p : ℕ} :
    ∀ {len f : ℕ}, checkNoDivChunk p f len = true →
      ∀ d : ℕ, f ≤ d → d < f + len → d * d ≤ p → ¬ (d ∣ p)
  | 0, _, _, _, _, hlt, _ => by omega
  | len + 1, f, hchk, d, hfd, hlt, hdd => by
      unfold checkNoDivChunk at hchk
      by_cases hble : Nat.ble (p + 1) (f * f) = true
      · have hp : p + 1 ≤ f * f := Nat.le_of_ble_eq_true hble
        have h1 : f * f ≤ d * d := Nat.mul_le_mul hfd hfd
        omega
      · have hbf : Nat.ble (p + 1) (f * f) = false := Bool.eq_false_iff.mpr hble
        rw [hbf] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rcases Bool.and_eq_true_iff.mp hchk with ⟨hne, hrest⟩
        rcases eq_or_lt_of_le hfd with rfl | hgt
        · intro hdvd
          have hpz : p % f = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [hpz] at hne
          exact Bool.noConfusion hne
        · exact checkNoDivChunk_sound hrest d hgt (by omega) hdd

theorem checkNoDivBlocks_sound {p chunk : ℕ} :
    ∀ {outer f : ℕ}, 2 ≤ f → checkNoDivBlocks p chunk f outer = true →
      ∀ d : ℕ, f ≤ d → d < f + chunk * outer → d * d ≤ p → ¬ (d ∣ p)
  | 0, _, _, _, _, hfd, hlt, _ => by simp at hlt; omega
  | outer + 1, f, _, hchk, d, hfd, hlt, hdd => by
      unfold checkNoDivBlocks at hchk
      by_cases hble : Nat.ble (p + 1) (f * f) = true
      · have hp : p + 1 ≤ f * f := Nat.le_of_ble_eq_true hble
        have h1 : f * f ≤ d * d := Nat.mul_le_mul hfd hfd
        omega
      · have hbf : Nat.ble (p + 1) (f * f) = false := Bool.eq_false_iff.mpr hble
        rw [hbf] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rcases Bool.and_eq_true_iff.mp hchk with ⟨hchunk, hrest⟩
        by_cases hd_in : d < f + chunk
        · exact checkNoDivChunk_sound hchunk d hfd hd_in hdd
        · have hge : f + chunk ≤ d := Nat.le_of_not_lt hd_in
          have hlt2 : d < (f + chunk) + chunk * outer := by
            have : chunk * (outer + 1) = chunk + chunk * outer := by ring
            omega
          exact checkNoDivBlocks_sound (by omega) hrest d hge hlt2 hdd

theorem prime_of_checkPrimeBounded {p chunk outer : ℕ}
    (h : checkPrimeBounded p chunk outer = true) : Nat.Prime p := by
  unfold checkPrimeBounded at h
  rcases Bool.and_eq_true_iff.mp h with ⟨hpre, hblocks⟩
  rcases Bool.and_eq_true_iff.mp hpre with ⟨h2_b, hlim_b⟩
  have h2 : 2 ≤ p := Nat.le_of_ble_eq_true h2_b
  have hlim : p + 1 ≤ (2 + chunk * outer) * (2 + chunk * outer) := Nat.le_of_ble_eq_true hlim_b
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun d hd2 _ hdvd => ?_⟩
  rcases hdvd with ⟨q, hq⟩
  by_cases hle : d ≤ q
  · have hdd : d * d ≤ p := by
      rw [hq]
      exact Nat.mul_le_mul_left d hle
    have hd_lt : d < 2 + chunk * outer := by
      by_contra hge
      have hsq : (2 + chunk * outer) * (2 + chunk * outer) ≤ d * d :=
        Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
      omega
    exact checkNoDivBlocks_sound (le_refl 2) hblocks d hd2 hd_lt hdd ⟨q, hq⟩
  · have hqlt : q < d := Nat.lt_of_not_le hle
    have hqq : q * q ≤ p := by
      rw [hq]
      exact Nat.mul_le_mul_right q (le_of_lt hqlt)
    have hq2 : 2 ≤ q := by
      by_contra hq1
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> simp at hq <;> omega
    have hq_lt : q < 2 + chunk * outer := by
      by_contra hge
      have hsq : (2 + chunk * outer) * (2 + chunk * outer) ≤ q * q :=
        Nat.mul_le_mul (Nat.le_of_not_lt hge) (Nat.le_of_not_lt hge)
      omega
    exact checkNoDivBlocks_sound (le_refl 2) hblocks q hq2 hq_lt hqq ⟨d, by rw [mul_comm]; exact hq⟩

theorem prime_of_checkPrimeSmall {p : ℕ} (h : checkPrimeSmall p = true) : Nat.Prime p :=
  prime_of_checkPrimeBounded h

/-- Binary square-and-multiply modular exponentiation `b^e mod m`. -/
def powModBin (b e m : ℕ) : ℕ → ℕ
  | 0 => if e == 0 then 1 % m else (b ^ e) % m
  | fuel + 1 =>
      if e == 0 then 1 % m
      else
        let half := powModBin b (e / 2) m fuel
        let sq := (half * half) % m
        if e % 2 == 1 then (b * sq) % m else sq

theorem powModBin_eq (b : ℕ) : ∀ (fuel e m : ℕ), powModBin b e m fuel = (b ^ e) % m
  | 0, e, m => by
      unfold powModBin
      by_cases he : e = 0 <;> simp [he]
  | fuel + 1, e, m => by
      unfold powModBin
      by_cases he : e = 0
      · simp [he]
      · have hne : (e == 0) = false := beq_false_of_ne he
        simp only [hne, Bool.false_eq_true, ↓reduceIte, powModBin_eq b fuel (e / 2) m]
        have hsq : ((b ^ (e / 2) % m) * (b ^ (e / 2) % m)) % m = (b ^ (2 * (e / 2))) % m := by
          rw [← Nat.mul_mod, ← pow_add, two_mul]
        by_cases hodd : e % 2 = 1
        · have hb1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
          simp only [hb1, ↓reduceIte, hsq, Nat.mul_mod_mod]
          rw [← pow_succ', show 2 * (e / 2) + 1 = e by omega]
        · have hb0 : (e % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hb0, Bool.false_eq_true, ↓reduceIte, hsq]
          rw [show 2 * (e / 2) = e by omega]

def natMin (a b : ℕ) : ℕ :=
  if Nat.ble a b then a else b

theorem lt_add_natMin {base chunk L a : ℕ} (haL : a < L) (hin : a < base + chunk) :
    a < base + natMin chunk (L - base) := by
  unfold natMin
  by_cases h : Nat.ble chunk (L - base) = true
  · simp [h, hin]
  · have hf : Nat.ble chunk (L - base) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Validates one periodic covering triple `(p, d, r)` for `(k + m * step) * 2^n ± 1`. -/
def checkCoverEntry (k step L : ℕ) (signPlus : Bool) (entry : ℕ × ℕ × ℕ) : Bool :=
  let (p, d, r) := entry
  checkPrimeSmall p &&
  Nat.ble p k &&
  Nat.ble 1 d &&
  (L % d == 0) &&
  (step % p == 0) &&
  (powModBin 2 d p 16 == 1) &&
  if signPlus then
    ((((k * powModBin 2 r p 16) % p) + 1) % p == 0)
  else
    ((k * powModBin 2 r p 16) % p == 1)

def checkResiduesChunk (tbl : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, len + 1 =>
      tbl.any (fun e => a % e.2.1 == e.2.2) && checkResiduesChunk tbl (a + 1) len

def checkResiduesBlocks (tbl : List (ℕ × ℕ × ℕ)) (L chunk : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, outer + 1 =>
      if Nat.ble L a then true
      else checkResiduesChunk tbl a (natMin chunk (L - a)) &&
        checkResiduesBlocks tbl L chunk (a + chunk) outer

def checkPeriodicCover (k step L : ℕ) (signPlus : Bool) (tbl : List (ℕ × ℕ × ℕ)) : Bool :=
  (k % 2 == 1) &&
  (step % 2 == 0) &&
  Nat.ble 1 L &&
  Nat.ble L (16 * 16) &&
  tbl.all (checkCoverEntry k step L signPlus) &&
  checkResiduesBlocks tbl L 16 0 16

theorem exists_entry_of_checkResiduesChunk {tbl : List (ℕ × ℕ × ℕ)} :
    ∀ {len base a : ℕ}, base ≤ a → a < base + len → checkResiduesChunk tbl base len = true →
      ∃ e ∈ tbl, a % e.2.1 = e.2.2
  | 0, _, _, hle, hlt, _ => by omega
  | len + 1, base, a, hle, hlt, hchk => by
      unfold checkResiduesChunk at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hany, hrest⟩
      rcases eq_or_lt_of_le hle with rfl | hgt
      · rcases List.any_eq_true.mp hany with ⟨e, he, hmod⟩
        exact ⟨e, he, beq_iff_eq.mp hmod⟩
      · exact exists_entry_of_checkResiduesChunk hgt (by omega) hrest

theorem exists_entry_of_checkResiduesBlocks {tbl : List (ℕ × ℕ × ℕ)} {L chunk : ℕ} :
    ∀ {outer base a : ℕ}, base ≤ a → a < L → a < base + chunk * outer →
      checkResiduesBlocks tbl L chunk base outer = true →
      ∃ e ∈ tbl, a % e.2.1 = e.2.2
  | 0, _, _, _, _, hlt, _ => by simp at hlt; omega
  | outer + 1, base, a, hle, haL, hlt, hchk => by
      unfold checkResiduesBlocks at hchk
      by_cases hble : Nat.ble L base = true
      · have := Nat.le_of_ble_eq_true hble; omega
      · have hnot : Nat.ble L base = false := Bool.eq_false_iff.mpr hble
        rw [hnot] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rcases Bool.and_eq_true_iff.mp hchk with ⟨hchunk, hrest⟩
        by_cases hin : a < base + chunk
        · exact exists_entry_of_checkResiduesChunk hle (lt_add_natMin haL hin) hchunk
        · have hge : base + chunk ≤ a := Nat.le_of_not_lt hin
          have hlt2 : a < (base + chunk) + chunk * outer := by
            have : chunk * (outer + 1) = chunk + chunk * outer := by ring
            omega
          exact exists_entry_of_checkResiduesBlocks hge haL hlt2 hrest

theorem dvd_shifted_term_of_entry {k step L m n : ℕ} {signPlus : Bool} {p d r : ℕ}
    (hent : checkCoverEntry k step L signPlus (p, d, r) = true)
    (hmod : n % d = r) :
    Nat.Prime p ∧ p ≤ k ∧
      (if signPlus then p ∣ (k + m * step) * 2 ^ n + 1 else p ∣ (k + m * step) * 2 ^ n - 1) := by
  unfold checkCoverEntry at hent
  rcases Bool.and_eq_true_iff.mp hent with ⟨hpre, hres⟩
  rcases Bool.and_eq_true_iff.mp hpre with ⟨hpre2, hpowd⟩
  rcases Bool.and_eq_true_iff.mp hpre2 with ⟨hpre3, hstep⟩
  rcases Bool.and_eq_true_iff.mp hpre3 with ⟨hpre4, _⟩
  rcases Bool.and_eq_true_iff.mp hpre4 with ⟨hpre5, _⟩
  rcases Bool.and_eq_true_iff.mp hpre5 with ⟨hprime_b, hpk_b⟩
  have hp : Nat.Prime p := prime_of_checkPrimeSmall hprime_b
  have hpk : p ≤ k := Nat.le_of_ble_eq_true hpk_b
  have hstep_dvd : p ∣ step := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hstep)
  have h2d : 2 ^ d ≡ 1 [MOD p] := by
    change (2 ^ d) % p = 1 % p
    rw [← powModBin_eq 2 16 d p, beq_iff_eq.mp hpowd, Nat.mod_eq_of_lt hp.one_lt]
  have hdiv_n : d * (n / d) + r = n := by
    rw [← hmod]
    exact Nat.div_add_mod n d
  have h2n : 2 ^ n ≡ 2 ^ r [MOD p] := by
    rw [← hdiv_n, pow_add, pow_mul]
    have hq : (2 ^ d) ^ (n / d) ≡ 1 ^ (n / d) [MOD p] := h2d.pow (n / d)
    simpa using hq.mul_right (2 ^ r)
  have hk_shift : k + m * step ≡ k [MOD p] := by
    rcases hstep_dvd with ⟨c, rfl⟩
    have : k + m * (p * c) = k + p * (m * c) := by ring
    rw [this]
    exact Nat.ModEq.add_left k (Nat.modEq_zero_iff_dvd.mpr ⟨m * c, rfl⟩)
  have hprod : (k + m * step) * 2 ^ n ≡ k * 2 ^ r [MOD p] := hk_shift.mul h2n
  refine ⟨hp, hpk, ?_⟩
  cases signPlus
  · simp only [Bool.false_eq_true, ↓reduceIte] at hres ⊢
    have hr1 : (k * 2 ^ r) % p = 1 % p := by
      have h1 := beq_iff_eq.mp hres
      rw [powModBin_eq 2 16 r p, Nat.mul_mod_mod] at h1
      rw [h1, Nat.mod_eq_of_lt hp.one_lt]
    have hcong : (k + m * step) * 2 ^ n ≡ 1 [MOD p] := hprod.trans hr1
    have hge1 : 1 ≤ (k + m * step) * 2 ^ n := by
      have hk1 : 1 ≤ k + m * step := le_trans (le_trans (le_of_lt hp.one_lt) hpk) (Nat.le_add_right _ _)
      have hp1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      exact Nat.mul_le_mul hk1 hp1
    exact (Nat.modEq_iff_dvd' hge1).mp hcong.symm
  · simp only [↓reduceIte] at hres ⊢
    have hr0 : (k * 2 ^ r + 1) % p = 0 := by
      have h1 := beq_iff_eq.mp hres
      rw [powModBin_eq 2 16 r p, Nat.mul_mod_mod, Nat.mod_add_mod] at h1
      exact h1
    have hcong : (k + m * step) * 2 ^ n + 1 ≡ 0 [MOD p] :=
      (hprod.add_right 1).trans hr0
    exact Nat.modEq_zero_iff_dvd.mp hcong

theorem odd_add_mul_of_mod {k step : ℕ} (hk : k % 2 = 1) (hs : step % 2 = 0) (m : ℕ) :
    Odd (k + m * step) := by
  rw [Nat.odd_iff, Nat.add_mod, hk, Nat.mul_mod, hs, mul_zero]
  rfl

/-- Soundness of `checkPeriodicCover` for Sierpiński arithmetic progressions `k + m * step`. -/
theorem isSierpinskiNumber_of_checkPeriodicCover {k step L : ℕ} {tbl : List (ℕ × ℕ × ℕ)}
    (hchk : checkPeriodicCover k step L true tbl = true) (m : ℕ) :
    IsSierpinskiNumber (k + m * step) := by
  unfold checkPeriodicCover at hchk
  rcases Bool.and_eq_true_iff.mp hchk with ⟨hpre, hcov⟩
  rcases Bool.and_eq_true_iff.mp hpre with ⟨hpre2, hall⟩
  rcases Bool.and_eq_true_iff.mp hpre2 with ⟨hpre3, hLmax_b⟩
  rcases Bool.and_eq_true_iff.mp hpre3 with ⟨hpre4, hL0⟩
  rcases Bool.and_eq_true_iff.mp hpre4 with ⟨hkodd_b, hstepeven_b⟩
  have hkodd : k % 2 = 1 := beq_iff_eq.mp hkodd_b
  have hstepeven : step % 2 = 0 := beq_iff_eq.mp hstepeven_b
  have hL : 1 ≤ L := Nat.le_of_ble_eq_true hL0
  have hLmax : L ≤ 16 * 16 := Nat.le_of_ble_eq_true hLmax_b
  refine ⟨odd_add_mul_of_mod hkodd hstepeven m, fun n hn => ?_⟩
  have hnL : n % L < L := Nat.mod_lt n (by omega)
  rcases exists_entry_of_checkResiduesBlocks (Nat.zero_le _) hnL (by omega) hcov
    with ⟨⟨p, d, r⟩, hmem, hmodL⟩
  have hent : checkCoverEntry k step L true (p, d, r) = true := (List.all_eq_true.mp hall) _ hmem
  have hLd : d ∣ L := by
    unfold checkCoverEntry at hent
    rcases Bool.and_eq_true_iff.mp hent with ⟨h1, _⟩
    rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, _⟩
    rcases Bool.and_eq_true_iff.mp h2 with ⟨h3, _⟩
    rcases Bool.and_eq_true_iff.mp h3 with ⟨_, hLd_b⟩
    exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hLd_b)
  have hn_mod : n % d = r := by
    rw [← Nat.mod_mod_of_dvd n hLd]
    exact hmodL
  obtain ⟨hp, hpk, hdvd⟩ := dvd_shifted_term_of_entry (m := m) hent hn_mod
  simp only [↓reduceIte] at hdvd
  have hpow2 : 2 ≤ 2 ^ n := by
    have h1 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using h1
  have hlt : p < (k + m * step) * 2 ^ n + 1 := by
    have h1 : p ≤ k + m * step := le_trans hpk (Nat.le_add_right _ _)
    have h2 : (k + m * step) * 2 ≤ (k + m * step) * 2 ^ n := Nat.mul_le_mul_left _ hpow2
    have hp2 : 2 ≤ p := hp.two_le
    omega
  exact isComposite_of_dvd_of_lt hp.one_lt hlt hdvd

/-- Soundness of `checkPeriodicCover` for Riesel arithmetic progressions `k + m * step`. -/
theorem isRieselNumber_of_checkPeriodicCover {k step L : ℕ} {tbl : List (ℕ × ℕ × ℕ)}
    (hchk : checkPeriodicCover k step L false tbl = true) (m : ℕ) :
    IsRieselNumber (k + m * step) := by
  unfold checkPeriodicCover at hchk
  rcases Bool.and_eq_true_iff.mp hchk with ⟨hpre, hcov⟩
  rcases Bool.and_eq_true_iff.mp hpre with ⟨hpre2, hall⟩
  rcases Bool.and_eq_true_iff.mp hpre2 with ⟨hpre3, hLmax_b⟩
  rcases Bool.and_eq_true_iff.mp hpre3 with ⟨hpre4, hL0⟩
  rcases Bool.and_eq_true_iff.mp hpre4 with ⟨hkodd_b, hstepeven_b⟩
  have hkodd : k % 2 = 1 := beq_iff_eq.mp hkodd_b
  have hstepeven : step % 2 = 0 := beq_iff_eq.mp hstepeven_b
  have hL : 1 ≤ L := Nat.le_of_ble_eq_true hL0
  have hLmax : L ≤ 16 * 16 := Nat.le_of_ble_eq_true hLmax_b
  refine ⟨odd_add_mul_of_mod hkodd hstepeven m, fun n hn => ?_⟩
  have hnL : n % L < L := Nat.mod_lt n (by omega)
  rcases exists_entry_of_checkResiduesBlocks (Nat.zero_le _) hnL (by omega) hcov
    with ⟨⟨p, d, r⟩, hmem, hmodL⟩
  have hent : checkCoverEntry k step L false (p, d, r) = true := (List.all_eq_true.mp hall) _ hmem
  have hLd : d ∣ L := by
    unfold checkCoverEntry at hent
    rcases Bool.and_eq_true_iff.mp hent with ⟨h1, _⟩
    rcases Bool.and_eq_true_iff.mp h1 with ⟨h2, _⟩
    rcases Bool.and_eq_true_iff.mp h2 with ⟨h3, _⟩
    rcases Bool.and_eq_true_iff.mp h3 with ⟨_, hLd_b⟩
    exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hLd_b)
  have hn_mod : n % d = r := by
    rw [← Nat.mod_mod_of_dvd n hLd]
    exact hmodL
  obtain ⟨hp, hpk, hdvd⟩ := dvd_shifted_term_of_entry (m := m) hent hn_mod
  simp only [Bool.false_eq_true, ↓reduceIte] at hdvd
  have hpow2 : 2 ≤ 2 ^ n := by
    have h1 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using h1
  have hlt : p < (k + m * step) * 2 ^ n - 1 := by
    have h1 : p ≤ k + m * step := le_trans hpk (Nat.le_add_right _ _)
    have h2 : (k + m * step) * 2 ≤ (k + m * step) * 2 ^ n := Nat.mul_le_mul_left _ hpow2
    have hp2 : 2 ≤ p := hp.two_le
    omega
  exact isComposite_of_dvd_of_lt hp.one_lt hlt hdvd

def selfridgeCoverTable : List (ℕ × ℕ × ℕ) := [(3, 2, 0), (5, 4, 1), (7, 3, 1), (13, 12, 11), (19, 18, 15), (37, 36, 27), (73, 9, 3)]

/-- Selfridge's Theorem (1962): `78557` is a Sierpiński number, establishing the upper bound
`min S ≤ 78557` for the Sierpiński Number Problem. -/
theorem isSierpinskiNumber_selfridge : IsSierpinskiNumber 78557 := by
  have hchk : checkPeriodicCover 78557 0 36 true selfridgeCoverTable = true := by decide
  simpa using isSierpinskiNumber_of_checkPeriodicCover hchk 0

def mendelsohnCoverTable : List (ℕ × ℕ × ℕ) := [(3, 2, 1), (5, 4, 0), (7, 3, 2), (13, 12, 6), (17, 8, 6), (241, 24, 10)]

/-- `271129` is prime (Mendelsohn 1976). -/
theorem prime_mendelsohn : Nat.Prime 271129 :=
  prime_of_checkPrimeSmall rfl

/-- Mendelsohn's Theorem (1976): `271129` is a prime Sierpiński number, establishing the upper
bound `p_min ≤ 271129` for the Prime Sierpiński Problem. -/
theorem isSierpinskiNumber_mendelsohn : IsSierpinskiNumber 271129 := by
  have hchk : checkPeriodicCover 271129 0 24 true mendelsohnCoverTable = true := by decide
  simpa using isSierpinskiNumber_of_checkPeriodicCover hchk 0

def rieselCoverTable : List (ℕ × ℕ × ℕ) := [(3, 2, 0), (5, 4, 1), (7, 3, 2), (13, 12, 7), (17, 8, 7), (241, 24, 3)]

/-- Riesel's Theorem (1956): `509203` is a Riesel number, establishing the upper bound
`r_min ≤ 509203` for the Riesel Problem. -/
theorem isRieselNumber_riesel : IsRieselNumber 509203 := by
  have hchk : checkPeriodicCover 509203 0 24 false rieselCoverTable = true := by decide
  simpa using isRieselNumber_of_checkPeriodicCover hchk 0

def clavierBrierBase : ℕ := 3316923598096294713661
def clavierBrierStep : ℕ := 3770214739596601257962594704110
def clavierPlusTable : List (ℕ × ℕ × ℕ) := [(3, 2, 1), (5, 4, 2), (13, 12, 4), (17, 8, 0), (97, 48, 36), (241, 24, 20), (673, 48, 12)]
def clavierMinusTable : List (ℕ × ℕ × ℕ) := [(3, 2, 0), (7, 3, 0), (11, 10, 9), (19, 18, 11), (31, 5, 1), (37, 36, 23), (41, 20, 7), (73, 9, 8), (109, 36, 5), (151, 15, 13), (331, 30, 25), (1321, 60, 37)]

/-- Every integer in the infinite arithmetic progression `clavierBrierBase + m * clavierBrierStep`
is an odd Brier number (simultaneously Sierpiński and Riesel), proving positive lower density of
Brier numbers (Brier 1998; Clavier 2014; Virbalas 2026 in base `2`). -/
theorem isBrierNumber_clavier_progression (m : ℕ) :
    IsBrierNumber (clavierBrierBase + m * clavierBrierStep) := by
  have hplus : checkPeriodicCover clavierBrierBase clavierBrierStep 48 true clavierPlusTable = true := by decide
  have hminus : checkPeriodicCover clavierBrierBase clavierBrierStep 180 false clavierMinusTable = true := by decide
  exact ⟨isSierpinskiNumber_of_checkPeriodicCover hplus m,
    isRieselNumber_of_checkPeriodicCover hminus m⟩

/-- Clavier's (2014) record smallest known Brier number `3316923598096294713661` is a Brier number. -/
theorem isBrierNumber_clavier : IsBrierNumber 3316923598096294713661 := by
  simpa [clavierBrierBase] using isBrierNumber_clavier_progression 0

/-- Sophie Germain's Aurifeuillean factorization `4 X^4 + 1 = (2 X (X - 1) + 1) (2 X^2 + 2 X + 1)`
yields composite integers for every `X ≥ 2`. -/
theorem isComposite_four_mul_pow_four_add_one {X : ℕ} (hX : 2 ≤ X) :
    IsComposite (4 * X ^ 4 + 1) := by
  rcases Nat.exists_eq_add_of_le hX with ⟨Y, rfl⟩
  have hfac : 4 * (2 + Y) ^ 4 + 1 =
      (2 * (2 + Y) * (1 + Y) + 1) * (2 * (2 + Y) ^ 2 + 2 * (2 + Y) + 1) := by ring
  rw [hfac]
  have hf1 : 1 < 2 * (2 + Y) * (1 + Y) + 1 := by
    have hpos : 1 ≤ (2 + Y) * (1 + Y) := Nat.mul_le_mul (by omega : 1 ≤ 2 + Y) (by omega : 1 ≤ 1 + Y)
    have h2 : 2 * ((2 + Y) * (1 + Y)) = 2 * (2 + Y) * (1 + Y) := by ring
    omega
  have hf2 : 1 < 2 * (2 + Y) ^ 2 + 2 * (2 + Y) + 1 := by omega
  exact isComposite_mul hf1 hf2

def izotovBaseRoot : ℕ := 702235206985
def izotovRootStep : ℕ := 2062087741470
def izotovPartialTable : List (ℕ × ℕ × ℕ) := [(3, 2, 1), (17, 8, 4), (97, 48, 0), (241, 24, 16), (257, 16, 8), (673, 48, 32)]

def checkPartialNonTwoModFour (tbl : List (ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | a + 1 =>
      ((a % 4 == 2) || tbl.any (fun e => a % e.2.1 == e.2.2)) && checkPartialNonTwoModFour tbl a

theorem exists_entry_of_checkPartialNonTwoModFour {tbl : List (ℕ × ℕ × ℕ)} :
    ∀ {m a : ℕ}, a < m → a % 4 ≠ 2 → checkPartialNonTwoModFour tbl m = true →
      ∃ e ∈ tbl, a % e.2.1 = e.2.2
  | 0, _, ha, _, _ => absurd ha (Nat.not_lt_zero _)
  | m + 1, a, ha, h4, hchk => by
      unfold checkPartialNonTwoModFour at hchk
      rcases Bool.and_eq_true_iff.mp hchk with ⟨hor, hrest⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
      · exact exists_entry_of_checkPartialNonTwoModFour hlt h4 hrest
      · rcases Bool.or_eq_true_iff.mp hor with heq2 | hany
        · exact absurd (beq_iff_eq.mp heq2) h4
        · rcases List.any_eq_true.mp hany with ⟨e, he, hmod⟩
          exact ⟨e, he, beq_iff_eq.mp hmod⟩

/-- Izotov (1995) and Filaseta–Finch–Kozek (2008, §2): for every `m : ℕ`, the fourth power
`(izotovBaseRoot + m * izotovRootStep)^4` is a Sierpiński number whose `n ≡ 2 (mod 4)` terms
factor aurifeuilleanly while `5` never divides any term `(izotovBaseRoot + m * izotovRootStep)^4 * 2^n + 1`. -/
theorem isSierpinskiNumber_filaseta_izotov_fourth_power (m : ℕ) :
    let l := izotovBaseRoot + m * izotovRootStep
    IsSierpinskiNumber (l ^ 4) ∧ ∀ n : ℕ, ¬ (5 ∣ l ^ 4 * 2 ^ n + 1) := by
  intro l
  have hl_odd : Odd l := odd_add_mul_of_mod (k := izotovBaseRoot) (step := izotovRootStep) rfl rfl m
  have hl_five : 5 ∣ l := by
    dsimp [l, izotovBaseRoot, izotovRootStep]
    omega
  refine ⟨⟨hl_odd.pow, fun n hn => ?_⟩, fun n => ?_⟩
  · by_cases h4 : n % 4 = 2
    · have hdiv : n = 4 * (n / 4) + 2 := by omega
      rw [hdiv]
      have hterm : l ^ 4 * 2 ^ (4 * (n / 4) + 2) + 1 = 4 * (l * 2 ^ (n / 4)) ^ 4 + 1 := by
        have hp4 : 2 ^ (4 * (n / 4) + 2) = 4 * (2 ^ (n / 4)) ^ 4 := by
          rw [pow_add, show (2 : ℕ) ^ 2 = 4 from rfl, mul_comm 4 (n / 4), pow_mul, mul_comm]
        rw [hp4]
        ring
      rw [hterm]
      have hl2 : 2 ≤ l * 2 ^ (n / 4) := by
        have hl_ge : 2 ≤ l := le_trans (by decide : 2 ≤ izotovBaseRoot) (Nat.le_add_right _ _)
        have hp_pos : 1 ≤ 2 ^ (n / 4) := Nat.one_le_pow _ 2 (by decide)
        exact le_trans hl_ge (Nat.le_mul_of_pos_right l hp_pos)
      exact isComposite_four_mul_pow_four_add_one hl2
    · have hcov : checkPartialNonTwoModFour izotovPartialTable 48 = true := by decide
      have hall : izotovPartialTable.all
        (checkCoverEntry (izotovBaseRoot ^ 4) izotovRootStep 48 true) = true := by decide
      have hmod48_ne : (n % 48) % 4 ≠ 2 := by omega
      rcases exists_entry_of_checkPartialNonTwoModFour (Nat.mod_lt n (by decide : 0 < 48)) hmod48_ne hcov
        with ⟨⟨p, d, r⟩, hmem, hmod⟩
      have hent : checkCoverEntry (izotovBaseRoot ^ 4) izotovRootStep 48 true (p, d, r) = true :=
        (List.all_eq_true.mp hall) _ hmem
      unfold checkCoverEntry at hent
      rcases Bool.and_eq_true_iff.mp hent with ⟨hpre, hres⟩
      rcases Bool.and_eq_true_iff.mp hpre with ⟨hpre2, hpowd⟩
      rcases Bool.and_eq_true_iff.mp hpre2 with ⟨hpre3, hstep_b⟩
      rcases Bool.and_eq_true_iff.mp hpre3 with ⟨hpre4, hLd_b⟩
      rcases Bool.and_eq_true_iff.mp hpre4 with ⟨hpre5, _⟩
      rcases Bool.and_eq_true_iff.mp hpre5 with ⟨hprime_b, hpk_b⟩
      have hp : Nat.Prime p := prime_of_checkPrimeSmall hprime_b
      have hpk : p ≤ izotovBaseRoot ^ 4 := Nat.le_of_ble_eq_true hpk_b
      have hLd : d ∣ 48 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hLd_b)
      have hp_dvd_step : p ∣ izotovRootStep := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hstep_b)
      have hl_cong : l ≡ izotovBaseRoot [MOD p] := by
        rcases hp_dvd_step with ⟨c, hc⟩
        dsimp [l]
        rw [hc, show izotovBaseRoot + m * (p * c) = izotovBaseRoot + p * (m * c) by ring]
        exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr ⟨m * c, rfl⟩)
      have hl4_cong : l ^ 4 ≡ izotovBaseRoot ^ 4 [MOD p] := hl_cong.pow 4
      have h2d : 2 ^ d ≡ 1 [MOD p] := by
        change (2 ^ d) % p = 1 % p
        rw [← powModBin_eq 2 16 d p, beq_iff_eq.mp hpowd, Nat.mod_eq_of_lt hp.one_lt]
      have hn_mod : n % d = r := by
        rw [← Nat.mod_mod_of_dvd n hLd]
        exact hmod
      have hdiv_n : d * (n / d) + r = n := by rw [← hn_mod]; exact Nat.div_add_mod n d
      have h2n : 2 ^ n ≡ 2 ^ r [MOD p] := by
        rw [← hdiv_n, pow_add, pow_mul]
        simpa using ((h2d.pow (n / d)).mul_right (2 ^ r))
      have hr0 : (izotovBaseRoot ^ 4 * 2 ^ r + 1) % p = 0 := by
        simp only [↓reduceIte] at hres
        have h1 := beq_iff_eq.mp hres
        rw [powModBin_eq 2 16 r p, Nat.mul_mod_mod, Nat.mod_add_mod] at h1
        exact h1
      have hdvd : p ∣ l ^ 4 * 2 ^ n + 1 :=
        Nat.modEq_zero_iff_dvd.mp (((hl4_cong.mul h2n).add_right 1).trans hr0)
      have hlt : p < l ^ 4 * 2 ^ n + 1 := by
        have hl_ge : izotovBaseRoot ≤ l := Nat.le_add_right _ _
        have hl4_ge : izotovBaseRoot ^ 4 ≤ l ^ 4 := Nat.pow_le_pow_left hl_ge 4
        have hpow2 : 2 ≤ 2 ^ n := by
          have h1 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
          simpa using h1
        have hmul : l ^ 4 * 2 ≤ l ^ 4 * 2 ^ n := Nat.mul_le_mul_left _ hpow2
        have hp2 : 2 ≤ p := hp.two_le
        have hbase_ge : 2 ≤ izotovBaseRoot ^ 4 := by decide
        omega
      exact isComposite_of_dvd_of_lt hp.one_lt hlt hdvd
  · have hl4_five : 5 ∣ l ^ 4 := dvd_pow hl_five (by decide)
    exact not_dvd_sierpinskiTerm_of_dvd_multiplier (by decide : 1 < 5) hl4_five n

/-- Virbalas (`arXiv:2610.05149`, Lemma 2.3, Oct 2026): single-step `p`-adic lifting for
`A^p` when `A = 1 + p^u * l` with `p` an odd prime (`3 ≤ p`), `u ≥ 1`, and `¬ (p ∣ l)`. -/
theorem virbalas_lifting_step {p u l : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hu : 1 ≤ u) (hl : ¬ (p ∣ l)) :
    ∃ l' : ℕ, ¬ (p ∣ l') ∧ (1 + p ^ u * l) ^ p = 1 + p ^ (u + 1) * l' := by
  have hsum : (1 + p ^ u * l) ^ p =
      ∑ k ∈ Finset.range (p + 1), (p ^ u * l) ^ k * Nat.choose p k := by
    simpa [add_comm, one_pow, mul_one] using (add_pow (p ^ u * l) 1 p)
  have hsplit : ∑ k ∈ Finset.range (p + 1), (p ^ u * l) ^ k * Nat.choose p k =
      1 + (p ^ (u + 1) * l +
        ∑ j ∈ Finset.range (p - 1), (p ^ u * l) ^ (j + 2) * Nat.choose p (j + 2)) := by
    have hp1 : p + 1 = (p - 1) + 2 := by omega
    rw [hp1, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, mul_one]
    rw [pow_one, Nat.choose_one_right]
    ring
  have htail : p ^ (u + 2) ∣
      ∑ j ∈ Finset.range (p - 1), (p ^ u * l) ^ (j + 2) * Nat.choose p (j + 2) := by
    refine Finset.dvd_sum (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have hcore : p ^ (u + 2) ∣ (p ^ u) ^ (j + 2) * Nat.choose p (j + 2) := by
      by_cases hu2 : 2 ≤ u
      · have hexp : u + 2 ≤ u * (j + 2) := by
          have : 2 * u ≤ u * (j + 2) := by
            rw [mul_comm 2 u]
            exact Nat.mul_le_mul_left u (by omega)
          omega
        rw [← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow p hexp) _
      · have hu1 : u = 1 := by omega
        subst hu1
        simp only [pow_one]
        by_cases hjp : j + 2 < p
        · have hcp : p ∣ Nat.choose p (j + 2) := hp.dvd_choose_self (by omega) hjp
          have hp2 : p ^ 2 ∣ p ^ (j + 2) := pow_dvd_pow p (by omega)
          rcases hcp with ⟨c1, hc1⟩
          rcases hp2 with ⟨c2, hc2⟩
          rw [hc1, hc2]
          exact ⟨c1 * c2, by ring⟩
        · have hjeq : j + 2 = p := by omega
          rw [hjeq]
          exact dvd_mul_of_dvd_left (pow_dvd_pow p hp3) _
    have hrew : (p ^ u * l) ^ (j + 2) * Nat.choose p (j + 2) =
        ((p ^ u) ^ (j + 2) * Nat.choose p (j + 2)) * l ^ (j + 2) := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_left hcore _
  rcases htail with ⟨c, hc⟩
  refine ⟨l + p * c, ?_, ?_⟩
  · intro hdvd
    have hpc : p ∣ p * c := dvd_mul_right p c
    exact hl ((Nat.dvd_add_left hpc).mp hdvd)
  · rw [hsum, hsplit, hc]
    ring

/-- Virbalas (`arXiv:2610.05149`, Lemma 2.3(ii), Oct 2026): tower `p`-adic lifting law
`b^(m * p^r) = 1 + p^(u + r) * l_r` (`¬ p ∣ l_r`) for arbitrary base `b` and odd prime `p`. -/
theorem virbalas_lifting_tower {b m p u l₀ : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hu : 1 ≤ u) (hbase : b ^ m = 1 + p ^ u * l₀) (hl₀ : ¬ (p ∣ l₀)) :
    ∀ r : ℕ, ∃ l : ℕ, ¬ (p ∣ l) ∧ b ^ (m * p ^ r) = 1 + p ^ (u + r) * l
  | 0 => ⟨l₀, hl₀, by simpa using hbase⟩
  | r + 1 => by
      rcases virbalas_lifting_tower hp hp3 hu hbase hl₀ r with ⟨l, hl, hr⟩
      rcases virbalas_lifting_step hp hp3 (by omega : 1 ≤ u + r) hl with ⟨l', hl', hstep⟩
      refine ⟨l', hl', ?_⟩
      have hexp : b ^ (m * p ^ (r + 1)) = (b ^ (m * p ^ r)) ^ p := by
        rw [pow_succ, ← mul_assoc, pow_mul]
      rw [hexp, hr, hstep, show u + (r + 1) = u + r + 1 by omega]

end TruthMines.SierpinskiSelfridgeCoverings
