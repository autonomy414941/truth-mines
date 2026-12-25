module

public import TruthMines.Results.MUBAngles.Powers
public import TruthMines.Results.MUBAngles.Residues

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

variable {K : Type*} [Field K] [CharZero K]

private theorem ratio_sign {d : ℕ} {q : K} (hq : q^2 = d)
    (κ ν : K ≃ₐ[ℚ] K) : (κ * ν) q * ν q = κ q * q := by
  have he : ν q ^ 2 = q ^ 2 := by rw [← map_pow, hq, map_natCast]
  rw [AlgEquiv.mul_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h <;> simp [h]

private theorem ratio_power {r k v N : ℕ} {κ ν : K ≃ₐ[ℚ] K} (hr : 0 < r)
    (hk : ActsBy N k κ) (hv : ActsBy N v ν) (he : (k+1)*v ≡ r [MOD N])
    (z : K) (hz : z = 0 ∨ z ^ N = 1) : (κ * ν) z * ν z = z^r := by
  rcases hz with rfl|hz
  · simp [hr.ne']
  rw [AlgEquiv.mul_apply, hv _ hz, map_pow, hk _ hz, ← pow_mul, ← pow_add,
    ← one_mul v, ← mul_assoc, mul_one, ← add_mul]
  exact pow_eq_pow_of_modEq he hz

private theorem fixes_fourth {N k v : ℕ} (hN : 24 ∣ N) {ν : K ≃ₐ[ℚ] K}
    (hv : ActsBy N v ν) (hk : k ≡ 1 [MOD 8]) (he : (k+1)*v ≡ 2 [MOD N])
    (i : K) (hi : i ^ 4 = 1) : ν i = i := by
  have hh : 2*v ≡ 2*1 [MOD 8] :=
    (((hk.add_right 1).mul_right v).symm.trans (he.of_dvd (dvd_trans (by decide : 8 ∣ 24) hN)))
  have hh' : v ≡ 1 [MOD 4] := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hh
  have hi' : i ^ N = 1 := by
    obtain ⟨l,hl⟩ := dvd_trans (by decide : 4 ∣ 24) hN
    rw [hl, pow_mul, hi, one_pow]
  rw [hv _ hi', pow_eq_pow_of_modEq hh' hi, pow_one]

/-- Two factorizations of entrywise powering through Galois conjugates. They agree
on the entire group of phases, but give opposite products on the scale factor. -/
theorem opposite_twists [IsGalois ℚ K] [IsAlgClosed K] {N d r : ℕ} [NeZero N]
    (hN : 24 ∣ N) (hd : OutsideSmallClasses d) {q : K} (hq : q^2 = d)
    (hr : r = 2 ∨ r = 4) :
    ∃ σ τ σ' τ' : K ≃ₐ[ℚ] K, σ q * τ q = -(σ' q * τ' q) ∧
      (∀ z : K, z = 0 ∨ z^N = 1 → σ z * τ z = z^r ∧ σ' z * τ' z = z^r) ∧
      (r = 2 → ∀ i : K, i ^ 4 = 1 → τ i = i ∧ τ' i = i) := by
  obtain ⟨ρ, a, -, ha, ha', hρ⟩ := reversing_power hN hd hq
  obtain ⟨k, v, w, hk, hv, hw, hv', hw', hk'⟩ := two_ratios hN hr ha'
  obtain ⟨κ, hκ⟩ := power_lift (K := K) hk
  obtain ⟨ν, hν⟩ := power_lift (K := K) hv
  obtain ⟨ω, hω⟩ := power_lift (K := K) hw
  have hr' : 0 < r := by omega
  have hρκ : ActsBy N (a*k) (ρ * κ) := by
    intro z hz
    rw [AlgEquiv.mul_apply, hκ _ hz, map_pow, ha _ hz, pow_mul]
  refine ⟨κ * ν, ν, ρ * κ * ω, ω, ?_, (fun z hz =>
    ⟨ratio_power hr' hκ hν hv' _ hz, ratio_power hr' hρκ hω hw' _ hz⟩), ?_⟩
  case refine_2 =>
    rintro rfl i hi
    have he : a*k ≡ 1 [MOD 8] :=
      ((ha'.of_dvd (by decide : 8 ∣ 24)).mul_right _).trans (by rw [one_mul]; exact hk')
    exact ⟨fixes_fourth hN hν hk' hv' i hi, fixes_fourth hN hω he hw' i hi⟩
  rw [ratio_sign hq, ratio_sign hq, AlgEquiv.mul_apply]
  have he : κ q ^ 2 = q ^ 2 := by rw [← map_pow, hq, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h <;> simp [h, hρ]

end TruthMines.Results.MUBAngles
