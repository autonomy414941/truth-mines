module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Prime
public import TruthMines.HadamardOpenOrders.SignedAutomorphisms

/-!
# Sylow Normalizer Obstructions and Four-by-Four Odd-Frame Stabilizers

This module establishes group-theoretic normalizer obstructions on `Aut_{±}(H)` for real Hadamard
matrices of order `n = t * p` (`p` odd prime, `1 ≤ t < p`):

1. **Multiplier Congruence Theorem on the `t × t` Odd Orbit Matrix**: if a signed automorphism
   `(R_L, C_L)` of odd prime order `ℓ` normalizes a nontrivial order-`p` signed automorphism
   `(R_P, C_P)` with nontrivial multiplier `m` (`¬ p ∣ m` and `¬ p ∣ (m - 1)`), and `ℓ > t` (so
   `ℓ`-elements automatically fix each of the `t` row and column `p`-orbits), then every entry of
   the `t × t` all-odd orbit-sum matrix `A` (`A * Aᵀ = (t * p) I_t`) satisfies
   `(2 * ℓ : ℤ) ∣ (A i j - 1) ∨ (2 * ℓ : ℤ) ∣ (A i j + 1)`.
2. **Centralizer Obstruction (`p ∣ (m - 1)`) and Unconditional Forbidden Sylow-Normalizer Primes**:
   - when `t < ℓ` and `ℓ ≠ p`, no nontrivial order-`ℓ` signed automorphism `(R_L, C_L)` can
     centralize a nontrivial order-`p` signed automorphism `(R_P, C_P)` (`not_normalizer_centralizer_of_lt_prime`);
   - combining `p ∣ m` (ruled out by nontriviality of `(R_P, C_P)`), `p ∣ (m - 1)` (centralizer
     case), and `¬ p ∣ m ∧ ¬ p ∣ (m - 1)` (nontrivial multiplier case) yields unconditional
     normalizer obstructions `not_sylow_normalizer_prime_of_no_congruent_odd_square_sum` and
     `not_sylow_normalizer_prime_of_two_mul_sub_one_sq_gt` for arbitrary `m : ℕ` (ruling out both
     `C_p × C_ℓ` and every semidirect product `C_p ⋊ C_ℓ`, i.e., `ℓ ∤ |N_G(P_p)|`).
   Specializations unconditionally rule out `ℓ = 37` in `N_G(P_{223})` at both the smallest open
   Hadamard order `2676 = 12 × 223` and its companion open order `4460 = 20 × 223`, `ℓ = 359` in
   `N_G(P_{719})` at the second smallest open order `2876 = 4 × 719`, `ℓ = 11` in `N_G(P_{947})`
   at `3788 = 4 × 947`, and both `ℓ = 13` and `ℓ = 17` in `N_G(P_{1327})` at `5308 = 4 × 1327`
   (where `(2ℓ - 1)² < t * p` so the exact `t`-square obstruction is strictly stronger than the
   magnitude bound).
3. **Four-by-Four Odd-Frame Stabilizer Theorem (`p ≡ 11 (mod 12)`)**: for every `p ≡ 11 (mod 12)`
   and every `4 × 4` all-odd integer matrix `A` satisfying `A * Aᵀ = (4 * p) I_4`, the two-sided
   signed-permutation stabilizer `{(U, V) : U A = A V}` acts freely on the `8` signed row-zero
   states, hence has cardinality at most `8`, has no nontrivial odd-order elements
   (`fourOddFrame_stabilizer_eq_one_of_odd_pow`), and attains cardinality `8` at order
   `44 = 4 × 11`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HadamardOpenOrders

open scoped Matrix

/-! ## Prime-order permutation fixing of `t < ℓ` orbits and affine fixed points mod `p` -/

lemma perm_eq_one_of_prime_pow_gt {α : Type*} [Fintype α] [DecidableEq α]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hgt : Fintype.card α < ℓ)
    {π : Equiv.Perm α} (hπ : π ^ ℓ = 1) :
    π = 1 := by
  by_contra hne
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let π' : Equiv.Perm (Fin (Fintype.card α)) := e.symm.trans (π.trans e)
  have hπ'_pow : π' ^ ℓ = 1 := by
    have hpow : ∀ k : ℕ, π' ^ k = e.symm.trans ((π ^ k).trans e) := by
      intro k
      induction k with
      | zero =>
        apply Equiv.ext; intro x; simp
      | succ k ih =>
        apply Equiv.ext; intro x
        simp [pow_succ', Equiv.Perm.mul_apply, ih, π']
    rw [hpow ℓ, hπ]
    apply Equiv.ext; intro x; simp
  have hπ'_ne : π' ≠ 1 := by
    intro h1
    apply hne
    apply Equiv.ext; intro a
    have ha := Equiv.congr_fun h1 (e a)
    simpa [π'] using e.injective ha
  rcases movingFinset_nonempty_of_ne_one hπ'_ne with ⟨x, hx⟩
  have hcard := SignedPerm.card_orbitFinset_of_ne hℓ hπ'_pow (Finset.mem_filter.mp hx).2
  have hle : (SignedPerm.orbitFinset π' ℓ x).card ≤ Fintype.card α := by
    simpa using Finset.card_le_univ (SignedPerm.orbitFinset π' ℓ x)
  omega

/-- Unique fixed point of a nontrivial prime-order normalizing permutation inside a `p`-orbit. -/
lemma unique_fixedPoint_in_prime_orbit {N p : ℕ} (hp : Nat.Prime p)
    {σ τ : Equiv.Perm (Fin N)} (hσp : σ ^ p = 1)
    {m : ℕ} (hm_not0 : ¬ p ∣ m) (hm_not1 : ¬ p ∣ (m - 1)) (hm_pos : 1 ≤ m)
    (hconj : τ * σ * τ⁻¹ = σ ^ m)
    {r : Fin N} (hr_mov : σ r ≠ r)
    (hτ_orb : τ r ∈ SignedPerm.orbitFinset σ p r) :
    ∃ u ∈ SignedPerm.orbitFinset σ p r,
      τ u = u ∧ ∀ v ∈ SignedPerm.orbitFinset σ p r, τ v = v → v = u := by
  have hpow_conj : ∀ s : ℕ, τ ((σ ^ s) r) = (σ ^ (m * s)) (τ r) := by
    intro s
    have hstep : τ * σ = (σ ^ m) * τ := by
      calc
        τ * σ = (τ * σ * τ⁻¹) * τ := by simp [mul_assoc]
        _ = (σ ^ m) * τ := by rw [hconj]
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 : τ ((σ ^ (s + 1)) r) = (τ * σ) ((σ ^ s) r) := by
        simp [pow_succ', Equiv.Perm.mul_apply]
      rw [h1, hstep, Equiv.Perm.mul_apply, ih, ← Equiv.Perm.mul_apply, ← pow_add]
      congr 2
      ring
  rcases Finset.mem_image.mp hτ_orb with ⟨b, hb_mem, hτr⟩
  have hb_lt : b < p := Finset.mem_range.mp hb_mem
  -- Solve (m - 1) * s ≡ p - b (mod p) via Bézout on Coprime (m - 1) p
  have hm1_pos : 0 < m - 1 := by
    by_contra h0
    have hm1 : m = 1 := by omega
    subst hm1
    exact hm_not1 (dvd_zero p)
  have hcop : Nat.Coprime (m - 1) p :=
    (hp.coprime_iff_not_dvd.mpr hm_not1).symm
  let aZ : ℤ := Nat.gcdA (m - 1) p
  let sZ : ℤ := (-(b : ℤ) * aZ) % (p : ℤ)
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hsZ_nonneg : 0 ≤ sZ := Int.emod_nonneg _ (ne_of_gt hpZ_pos)
  have hsZ_lt : sZ < (p : ℤ) := Int.emod_lt_of_pos _ hpZ_pos
  let s₀ : ℕ := sZ.toNat
  have hs₀_cast : (s₀ : ℤ) = sZ := Int.toNat_of_nonneg hsZ_nonneg
  have hs₀_lt : s₀ < p := by
    have : (s₀ : ℤ) < (p : ℤ) := by rwa [hs₀_cast]
    exact_mod_cast this
  have hbez : ((m - 1 : ℕ) : ℤ) * aZ + (p : ℤ) * Nat.gcdB (m - 1) p = 1 := by
    have h := Nat.gcd_eq_gcd_ab (m - 1) p
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h.symm
  have hmod_eq : (m * s₀ + b) % p = s₀ := by
    have hdvdZ : (p : ℤ) ∣ (((m * s₀ + b : ℕ) : ℤ) - (s₀ : ℤ)) := by
      have hm_cast : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
      have hs_mod : (p : ℤ) ∣ ((s₀ : ℤ) - (-(b : ℤ) * aZ)) := by
        rw [hs₀_cast]
        refine ⟨-((- (b : ℤ) * aZ) / (p : ℤ)), ?_⟩
        dsimp [sZ]
        rw [Int.emod_def]
        ring
      rcases hs_mod with ⟨q₁, hq₁⟩
      have hsq : (s₀ : ℤ) = -(b : ℤ) * aZ + (p : ℤ) * q₁ := by linarith
      refine ⟨(b : ℤ) * Nat.gcdB (m - 1) p + ((m - 1 : ℕ) : ℤ) * q₁, ?_⟩
      push_cast
      calc
        (m : ℤ) * (s₀ : ℤ) + (b : ℤ) - (s₀ : ℤ)
            = ((m : ℤ) - 1) * (s₀ : ℤ) + (b : ℤ) := by ring
        _ = ((m - 1 : ℕ) : ℤ) * (-(b : ℤ) * aZ + (p : ℤ) * q₁) + (b : ℤ) := by
            rw [hm_cast, hsq]
        _ = (b : ℤ) * (1 - ((m - 1 : ℕ) : ℤ) * aZ) + (p : ℤ) * (((m - 1 : ℕ) : ℤ) * q₁) := by
            ring
        _ = (b : ℤ) * ((p : ℤ) * Nat.gcdB (m - 1) p) + (p : ℤ) * (((m - 1 : ℕ) : ℤ) * q₁) := by
            have : 1 - ((m - 1 : ℕ) : ℤ) * aZ = (p : ℤ) * Nat.gcdB (m - 1) p := by linarith
            rw [this]
        _ = (p : ℤ) * ((b : ℤ) * Nat.gcdB (m - 1) p + ((m - 1 : ℕ) : ℤ) * q₁) := by ring
    have hmodZ : ((m * s₀ + b : ℕ) : ℤ) % (p : ℤ) = (s₀ : ℤ) % (p : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvdZ)
    have hmodN : (m * s₀ + b) % p = s₀ % p := by exact_mod_cast hmodZ
    rwa [Nat.mod_eq_of_lt hs₀_lt] at hmodN
  have hpow_mod : ∀ k : ℕ, (σ ^ k) r = (σ ^ (k % p)) r := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k p]
    rw [pow_add, pow_mul, hσp, one_pow, one_mul]
  let u := (σ ^ s₀) r
  have hu_mem : u ∈ SignedPerm.orbitFinset σ p r :=
    Finset.mem_image.mpr ⟨s₀, Finset.mem_range.mpr hs₀_lt, rfl⟩
  have hu_fix : τ u = u := by
    dsimp [u]
    rw [hpow_conj s₀, ← hτr, ← Equiv.Perm.mul_apply, ← pow_add, hpow_mod (m * s₀ + b), hmod_eq]
  refine ⟨u, hu_mem, hu_fix, ?_⟩
  intro v hv hτv
  rcases Finset.mem_image.mp hv with ⟨s, hs_mem, rfl⟩
  have hs_lt : s < p := Finset.mem_range.mp hs_mem
  have hv_eq : (σ ^ ((m * s + b) % p)) r = (σ ^ s) r := by
    calc
      (σ ^ ((m * s + b) % p)) r = (σ ^ (m * s + b)) r := (hpow_mod (m * s + b)).symm
      _ = (σ ^ (m * s)) ((σ ^ b) r) := by rw [pow_add, Equiv.Perm.mul_apply]
      _ = τ ((σ ^ s) r) := by rw [hτr, hpow_conj s]
      _ = (σ ^ s) r := hτv
  have hmod_s : (m * s + b) % p = s :=
    SignedPerm.prime_orbit_injective hp hσp hr_mov _ (Nat.mod_lt _ hp.pos) s hs_lt hv_eq
  have hdvd_diff : (p : ℤ) ∣ (((m - 1 : ℕ) : ℤ) * ((s : ℤ) - (s₀ : ℤ))) := by
    have h1 : (m * s + b) % p = s % p := by rwa [Nat.mod_eq_of_lt hs_lt]
    have h1Z : (((m * s + b : ℕ) : ℤ) - (s : ℤ)) % (p : ℤ) = 0 := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
      exact_mod_cast h1
    have h2 : (m * s₀ + b) % p = s₀ % p := by rwa [Nat.mod_eq_of_lt hs₀_lt]
    have h2Z : (((m * s₀ + b : ℕ) : ℤ) - (s₀ : ℤ)) % (p : ℤ) = 0 := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
      exact_mod_cast h2
    have hd1 : (p : ℤ) ∣ (((m * s + b : ℕ) : ℤ) - (s : ℤ)) := Int.dvd_of_emod_eq_zero h1Z
    have hd2 : (p : ℤ) ∣ (((m * s₀ + b : ℕ) : ℤ) - (s₀ : ℤ)) := Int.dvd_of_emod_eq_zero h2Z
    have hsub := dvd_sub hd1 hd2
    have heqZ : (((m * s + b : ℕ) : ℤ) - (s : ℤ)) - (((m * s₀ + b : ℕ) : ℤ) - (s₀ : ℤ)) =
        ((m - 1 : ℕ) : ℤ) * ((s : ℤ) - (s₀ : ℤ)) := by
      have hm_cast : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
      push_cast
      calc
        (m : ℤ) * (s : ℤ) + (b : ℤ) - (s : ℤ) - ((m : ℤ) * (s₀ : ℤ) + (b : ℤ) - (s₀ : ℤ))
            = ((m : ℤ) - 1) * ((s : ℤ) - (s₀ : ℤ)) := by ring
        _ = ((m - 1 : ℕ) : ℤ) * ((s : ℤ) - (s₀ : ℤ)) := by rw [hm_cast]
    rwa [heqZ] at hsub
  rcases hdvd_diff with ⟨q₂, hq₂⟩
  have hss₀_dvd : (p : ℤ) ∣ ((s : ℤ) - (s₀ : ℤ)) := by
    refine ⟨aZ * q₂ + Nat.gcdB (m - 1) p * ((s : ℤ) - (s₀ : ℤ)), ?_⟩
    calc
      (s : ℤ) - (s₀ : ℤ) =
          (((m - 1 : ℕ) : ℤ) * aZ + (p : ℤ) * Nat.gcdB (m - 1) p) * ((s : ℤ) - (s₀ : ℤ)) := by
          rw [hbez, one_mul]
      _ = aZ * (((m - 1 : ℕ) : ℤ) * ((s : ℤ) - (s₀ : ℤ))) +
            (p : ℤ) * (Nat.gcdB (m - 1) p * ((s : ℤ) - (s₀ : ℤ))) := by ring
      _ = aZ * ((p : ℤ) * q₂) + (p : ℤ) * (Nat.gcdB (m - 1) p * ((s : ℤ) - (s₀ : ℤ))) := by
          rw [hq₂]
      _ = (p : ℤ) * (aZ * q₂ + Nat.gcdB (m - 1) p * ((s : ℤ) - (s₀ : ℤ))) := by ring
  rcases hss₀_dvd with ⟨z, hz⟩
  have hz0 : z = 0 := by
    have hsZ1 : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg s
    have hsZ2 : (s : ℤ) < (p : ℤ) := by exact_mod_cast hs_lt
    have hs₀Z1 : (0 : ℤ) ≤ (s₀ : ℤ) := Nat.cast_nonneg s₀
    have hs₀Z2 : (s₀ : ℤ) < (p : ℤ) := by exact_mod_cast hs₀_lt
    by_contra hzne
    rcases lt_or_gt_of_ne hzne with hlt | hgt
    · have : z ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ z := by omega
      nlinarith
  have hs_eq : s = s₀ := by
    rw [hz0, mul_zero] at hz
    have : (s : ℤ) = (s₀ : ℤ) := by linarith
    exact_mod_cast this
  subst hs_eq
  rfl

/-! ## Multiplier congruence theorem on the `t × t` odd orbit-sum matrix -/

lemma ofPerm_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    SignedPerm.ofPerm (σ₁ * σ₂) = SignedPerm.ofPerm σ₁ * SignedPerm.ofPerm σ₂ := by
  ext i <;> simp [SignedPerm.ofPerm]

lemma ofPerm_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    (SignedPerm.ofPerm σ) ^ m = SignedPerm.ofPerm (σ ^ m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ, ih, ofPerm_mul]

/-- **Sylow-`p` Normalizer Multiplier Congruence Theorem**:
Suppose `p` and `ℓ` are odd primes with `1 ≤ t < p` and `t < ℓ`, and `H` is a real Hadamard
matrix of order `t * p` admitting:
- a nontrivial order-`p` signed automorphism `(RP, CP)`, and
- an order-`ℓ` signed automorphism `(RL, CL)` normalizing `(RP, CP)` with nontrivial multiplier
  `m ≥ 1` (`¬ p ∣ m` and `¬ p ∣ (m - 1)`), i.e. `RL * RP * RL⁻¹ = RP ^ m` and
  `CL * CP * CL⁻¹ = CP ^ m`.
Then there exists an all-odd `t × t` integer matrix `A` satisfying `A * Aᵀ = (t * p) • I_t` such
that every entry satisfies `(2 * ℓ : ℤ) ∣ (A i j - 1) ∨ (2 * ℓ : ℤ) ∣ (A i j + 1)`. -/
theorem normalizer_multiplier_orbit_matrix_congruence
    {t p ℓ m : ℕ} (hp : Nat.Prime p) (hpOdd : Odd p)
    (hℓ : Nat.Prime ℓ) (hℓOdd : Odd ℓ)
    (ht_pos : 1 ≤ t) (ht_lt_p : t < p) (ht_lt_ℓ : t < ℓ)
    (hm_pos : 1 ≤ m) (hm_not0 : ¬ p ∣ m) (hm_not1 : ¬ p ∣ (m - 1))
    {H : Matrix (Fin (t * p)) (Fin (t * p)) ℤ} (hH : IsHadamardMatrix (t * p) H)
    {RP CP RL CL : SignedPerm (t * p)}
    (hautP : IsSignedAutomorphism H RP CP) (hautL : IsSignedAutomorphism H RL CL)
    (hRP : RP ^ p = 1) (hCP : CP ^ p = 1) (hneP : RP ≠ 1 ∨ CP ≠ 1)
    (hRL : RL ^ ℓ = 1) (hCL : CL ^ ℓ = 1)
    (hnormR : RL * RP * RL⁻¹ = RP ^ m) (hnormC : CL * CP * CL⁻¹ = CP ^ m) :
    ∃ A : Matrix (Fin t) (Fin t) ℤ,
      (∀ i j : Fin t, Odd (A i j)) ∧
      A * A.transpose = ((t * p : ℕ) : ℤ) • (1 : Matrix (Fin t) (Fin t) ℤ) ∧
      (∀ i j : Fin t, (2 * (ℓ : ℤ)) ∣ (A i j - 1) ∨ (2 * (ℓ : ℤ)) ∣ (A i j + 1)) := by
  let N := t * p
  have hN_pos : 0 < N := Nat.mul_pos ht_pos hp.pos
  -- Step 1: Simultaneously conjugate H, (RP, CP), and (RL, CL) by diagonal normalization of (RP, CP)
  rcases SignedPerm.exists_diag_conj_ofPerm_of_prime_pow_eq_one hp hpOdd RP hRP with
    ⟨sR, hsR, hRconj⟩
  rcases SignedPerm.exists_diag_conj_ofPerm_of_prime_pow_eq_one hp hpOdd CP hCP with
    ⟨sC, hsC, hCconj⟩
  let dR := SignedPerm.diag sR hsR
  let dC := SignedPerm.diag sC hsC
  have hdR_sq : dR * dR = 1 := by
    have := mul_inv_cancel dR; rwa [SignedPerm.diag_inv] at this
  have hdC_sq : dC * dC = 1 := by
    have := mul_inv_cancel dC; rwa [SignedPerm.diag_inv] at this
  have hdR_inv : dR⁻¹ = dR := SignedPerm.diag_inv sR hsR
  have hdC_inv : dC⁻¹ = dC := SignedPerm.diag_inv sC hsC
  let H' := dR.toMatrix * H * dC.toMatrix
  have hH' : IsHadamardMatrix N H' := (hH.mul_signedPerm_left dR).mul_signedPerm_right dC
  let σR := RP.perm
  let σC := CP.perm
  let RL' := dR * RL * dR
  let CL' := dC * CL * dC
  have hconj_hom : ∀ (d g₁ g₂ : SignedPerm N), d * d = 1 →
      (d * g₁ * d) * (d * g₂ * d) = d * (g₁ * g₂) * d := by
    intro d g₁ g₂ hdsq
    calc
      (d * g₁ * d) * (d * g₂ * d) = d * g₁ * (d * d) * g₂ * d := by simp only [mul_assoc]
      _ = d * (g₁ * g₂) * d := by rw [hdsq, mul_one]; simp only [mul_assoc]
  have hconj_pow : ∀ (d g : SignedPerm N) (k : ℕ), d * d = 1 →
      (d * g * d) ^ k = d * (g ^ k) * d := by
    intro d g k hdsq
    induction k with
    | zero => simp [hdsq]
    | succ k ih => rw [pow_succ, ih, hconj_hom d (g ^ k) g hdsq, ← pow_succ]
  have hautP' : IsSignedAutomorphism H' (SignedPerm.ofPerm σR) (SignedPerm.ofPerm σC) := by
    unfold IsSignedAutomorphism
    rw [← hRconj, ← hCconj]
    simp only [H', SignedPerm.toMatrix_mul]
    have hdRm : dR.toMatrix * dR.toMatrix = 1 := by
      rw [← SignedPerm.toMatrix_mul, hdR_sq, SignedPerm.toMatrix_one]
    have hdCm : dC.toMatrix * dC.toMatrix = 1 := by
      rw [← SignedPerm.toMatrix_mul, hdC_sq, SignedPerm.toMatrix_one]
    calc
      dR.toMatrix * RP.toMatrix * dR.toMatrix * (dR.toMatrix * H * dC.toMatrix)
          = dR.toMatrix * RP.toMatrix * (dR.toMatrix * dR.toMatrix) * H * dC.toMatrix := by
            simp only [Matrix.mul_assoc]
      _ = dR.toMatrix * (RP.toMatrix * H) * dC.toMatrix := by
            rw [hdRm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = dR.toMatrix * (H * CP.toMatrix) * dC.toMatrix := by rw [hautP]
      _ = dR.toMatrix * H * (dC.toMatrix * dC.toMatrix) * CP.toMatrix * dC.toMatrix := by
            rw [hdCm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (dR.toMatrix * H * dC.toMatrix) * (dC.toMatrix * CP.toMatrix * dC.toMatrix) := by
            simp only [Matrix.mul_assoc]
  have hautL' : IsSignedAutomorphism H' RL' CL' := by
    unfold IsSignedAutomorphism
    simp only [H', RL', CL', SignedPerm.toMatrix_mul]
    have hdRm : dR.toMatrix * dR.toMatrix = 1 := by
      rw [← SignedPerm.toMatrix_mul, hdR_sq, SignedPerm.toMatrix_one]
    have hdCm : dC.toMatrix * dC.toMatrix = 1 := by
      rw [← SignedPerm.toMatrix_mul, hdC_sq, SignedPerm.toMatrix_one]
    calc
      dR.toMatrix * RL.toMatrix * dR.toMatrix * (dR.toMatrix * H * dC.toMatrix)
          = dR.toMatrix * RL.toMatrix * (dR.toMatrix * dR.toMatrix) * H * dC.toMatrix := by
            simp only [Matrix.mul_assoc]
      _ = dR.toMatrix * (RL.toMatrix * H) * dC.toMatrix := by
            rw [hdRm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = dR.toMatrix * (H * CL.toMatrix) * dC.toMatrix := by rw [hautL]
      _ = dR.toMatrix * H * (dC.toMatrix * dC.toMatrix) * CL.toMatrix * dC.toMatrix := by
            rw [hdCm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (dR.toMatrix * H * dC.toMatrix) * (dC.toMatrix * CL.toMatrix * dC.toMatrix) := by
            simp only [Matrix.mul_assoc]
  have hRL'_pow : RL' ^ ℓ = 1 := by
    rw [hconj_pow dR RL ℓ hdR_sq, hRL, mul_one, hdR_sq]
  have hCL'_pow : CL' ^ ℓ = 1 := by
    rw [hconj_pow dC CL ℓ hdC_sq, hCL, mul_one, hdC_sq]
  have hnormR' : RL' * SignedPerm.ofPerm σR * RL'⁻¹ = SignedPerm.ofPerm (σR ^ m) := by
    have hinvRL' : RL'⁻¹ = dR * RL⁻¹ * dR := by
      dsimp [RL']
      rw [mul_inv_rev, mul_inv_rev, hdR_inv, mul_assoc]
    rw [← ofPerm_pow, ← hRconj, hinvRL', hconj_hom dR RL RP hdR_sq,
      hconj_hom dR (RL * RP) RL⁻¹ hdR_sq, hnormR, ← hconj_pow dR RP m hdR_sq]
  have hnormC' : CL' * SignedPerm.ofPerm σC * CL'⁻¹ = SignedPerm.ofPerm (σC ^ m) := by
    have hinvCL' : CL'⁻¹ = dC * CL⁻¹ * dC := by
      dsimp [CL']
      rw [mul_inv_rev, mul_inv_rev, hdC_inv, mul_assoc]
    rw [← ofPerm_pow, ← hCconj, hinvCL', hconj_hom dC CL CP hdC_sq,
      hconj_hom dC (CL * CP) CL⁻¹ hdC_sq, hnormC, ← hconj_pow dC CP m hdC_sq]
  have hneP' : SignedPerm.ofPerm σR ≠ 1 ∨ SignedPerm.ofPerm σC ≠ 1 := by
    rcases hneP with hR | hC
    · left
      intro h1
      rw [← hRconj] at h1
      apply hR
      calc
        RP = (dR * dR) * RP * (dR * dR) := by rw [hdR_sq, one_mul, mul_one]
        _ = dR * (dR * RP * dR) * dR := by simp only [mul_assoc]
        _ = dR * 1 * dR := by rw [h1]
        _ = 1 := by rw [mul_one, hdR_sq]
    · right
      intro h1
      rw [← hCconj] at h1
      apply hC
      calc
        CP = (dC * dC) * CP * (dC * dC) := by rw [hdC_sq, one_mul, mul_one]
        _ = dC * (dC * CP * dC) * dC := by simp only [mul_assoc]
        _ = dC * 1 * dC := by rw [h1]
        _ = 1 := by rw [mul_one, hdC_sq]
  -- Extract UnsignedPrimeAutData for (ofPerm σR, ofPerm σC) directly on H'
  have hσR_pow : σR ^ p = 1 := by simpa [σR] using congr_arg SignedPerm.perm hRP
  have hσC_pow : σC ^ p = 1 := by simpa [σC] using congr_arg SignedPerm.perm hCP
  -- Note: we also know fixedPointCount σR = fixedPointCount σC = 0 directly!
  have hσR_ne : σR ≠ 1 := by
    rcases hneP' with hR | hC
    · exact fun h => hR (by rw [h]; rfl)
    · intro hR1
      have hmat : (SignedPerm.ofPerm σR).toMatrix = 1 := by
        rw [hR1]; exact SignedPerm.toMatrix_one
      unfold IsSignedAutomorphism at hautP'
      rw [hmat, Matrix.one_mul] at hautP'
      have hmul : H'.transpose * H' = (H'.transpose * H') * (SignedPerm.ofPerm σC).toMatrix := by
        calc
          H'.transpose * H' = H'.transpose * (H' * (SignedPerm.ofPerm σC).toMatrix) := by
            rw [← hautP']
          _ = (H'.transpose * H') * (SignedPerm.ofPerm σC).toMatrix := by rw [← Matrix.mul_assoc]
      rw [hH'.transpose_mul_self, Matrix.smul_mul, Matrix.one_mul] at hmul
      have hCmat : (SignedPerm.ofPerm σC).toMatrix = 1 := by
        ext i j
        have hij := congr_fun (congr_fun hmul i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hij
        have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
        exact mul_left_cancel₀ hNZ hij.symm
      exact hC (SignedPerm.toMatrix_injective (hCmat.trans SignedPerm.toMatrix_one.symm))
  have hσC_ne : σC ≠ 1 := by
    intro hC1
    have hmat : (SignedPerm.ofPerm σC).toMatrix = 1 := by
      rw [hC1]; exact SignedPerm.toMatrix_one
    unfold IsSignedAutomorphism at hautP'
    rw [hmat, Matrix.mul_one] at hautP'
    have hmul : H' * H'.transpose = (SignedPerm.ofPerm σR).toMatrix * (H' * H'.transpose) := by
      calc
        H' * H'.transpose = ((SignedPerm.ofPerm σR).toMatrix * H') * H'.transpose := by
          rw [hautP']
        _ = (SignedPerm.ofPerm σR).toMatrix * (H' * H'.transpose) := by rw [Matrix.mul_assoc]
    rw [hH'.2, Matrix.mul_smul, Matrix.mul_one] at hmul
    have hRmat : (SignedPerm.ofPerm σR).toMatrix = 1 := by
      ext i j
      have hij := congr_fun (congr_fun hmul i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
      exact mul_left_cancel₀ hNZ hij.symm
    exact hσR_ne (SignedPerm.ofPerm_injective
      (SignedPerm.toMatrix_injective (hRmat.trans SignedPerm.toMatrix_one.symm)))
  have hinvP : ∀ i j : Fin N, H' (σR i) (σC j) = H' i j := by
    intro i j
    have hij := congr_fun (congr_fun hautP' (σR i)) j
    have hL : ((SignedPerm.ofPerm σR).toMatrix * H') (σR i) j = H' i j := by
      simp only [SignedPerm.toMatrix, SignedPerm.ofPerm, Matrix.mul_apply, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hR : (H' * (SignedPerm.ofPerm σC).toMatrix) (σR i) j = H' (σR i) (σC j) := by
      simp only [SignedPerm.toMatrix, SignedPerm.ofPerm, Matrix.mul_apply]
      rw [Finset.sum_eq_single (σC j)]
      · simp
      · intro k _ hk
        have hk' : j ≠ σC.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
        simp [hk']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hL, hR] at hij
    exact hij.symm
  have hfix_eqP : fixedPointCount σR = fixedPointCount σC := by
    let PR := (SignedPerm.ofPerm σR).toMatrix
    let PC := (SignedPerm.ofPerm σC).toMatrix
    have htr : (N : ℤ) * PR.trace = (N : ℤ) * PC.trace := by
      calc
        (N : ℤ) * PR.trace = ((N : ℤ) • PR).trace := by rw [Matrix.trace_smul, smul_eq_mul]
        _ = (PR * ((N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ))).trace := by
            rw [Matrix.mul_smul, Matrix.mul_one]
        _ = (PR * (H' * H'.transpose)).trace := by rw [hH'.2]
        _ = ((PR * H') * H'.transpose).trace := by rw [← Matrix.mul_assoc]
        _ = ((H' * PC) * H'.transpose).trace := by rw [hautP']
        _ = (H'.transpose * H' * PC).trace := by rw [Matrix.trace_mul_cycle H' PC H'.transpose]
        _ = (((N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ)) * PC).trace := by
            rw [hH'.transpose_mul_self]
        _ = ((N : ℤ) • PC).trace := by rw [Matrix.smul_mul, Matrix.one_mul]
        _ = (N : ℤ) * PC.trace := by rw [Matrix.trace_smul, smul_eq_mul]
    have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
    have htr_eq : PR.trace = PC.trace := mul_left_cancel₀ hNZ htr
    rw [trace_ofPerm_toMatrix, trace_ofPerm_toMatrix] at htr_eq
    exact_mod_cast htr_eq
  let DP : UnsignedPrimeAutData N p := {
    H := H'
    hH := hH'
    σR := σR
    σC := σC
    hσR_pow := hσR_pow
    hσC_pow := hσC_pow
    hσR_ne := hσR_ne
    hσC_ne := hσC_ne
    hinv := hinvP
    hfix_eq := hfix_eqP
  }
  -- Step 2: Free action of σR and σC (0 fixed points, t moving p-orbits)
  have hbP := DP.fixedPoints_bounds hp
  dsimp only [DP] at hbP
  rcases hbP with ⟨_, hdvdP, hfp_le⟩
  have hf_zero : fixedPointCount σR = 0 := by
    have hf_le_t : fixedPointCount σR ≤ t := Nat.le_of_mul_le_mul_right hfp_le hp.pos
    have hf_lt_p : fixedPointCount σR < p := lt_of_le_of_lt hf_le_t ht_lt_p
    by_contra hf_ne
    have hf_pos : 0 < fixedPointCount σR := Nat.pos_of_ne_zero hf_ne
    have hsub_le : fixedPointCount σR ≤ t * p := by
      calc
        fixedPointCount σR = fixedPointCount σR * 1 := (mul_one _).symm
        _ ≤ fixedPointCount σR * p := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hp.pos)
        _ ≤ t * p := hfp_le
    have hdvd_f : p ∣ fixedPointCount σR := by
      have hadd : t * p = (t * p - fixedPointCount σR) + fixedPointCount σR :=
        (Nat.sub_add_cancel hsub_le).symm
      exact (Nat.dvd_add_right hdvdP).mp (hadd ▸ dvd_mul_left p t)
    exact Nat.not_dvd_of_pos_of_lt hf_pos hf_lt_p hdvd_f
  have hfC_zero : fixedPointCount σC = 0 := hfix_eqP.symm.trans hf_zero
  have hpartR := movingOrbitReps_partition hp hσR_pow
  have hpartC := movingOrbitReps_partition hp hσC_pow
  have hmovR_card : (movingFinset σR).card = t * p := by
    have := fixedPointCount_add_moving_card σR; omega
  have hmovC_card : (movingFinset σC).card = t * p := by
    have := fixedPointCount_add_moving_card σC; omega
  have hmovR_univ : movingFinset σR = Finset.univ := by
    apply Finset.eq_univ_of_card; rw [hmovR_card, Fintype.card_fin]
  have hmovC_univ : movingFinset σC = Finset.univ := by
    apply Finset.eq_univ_of_card; rw [hmovC_card, Fintype.card_fin]
  let repsR := movingOrbitReps hp.pos σR
  let repsC := movingOrbitReps hp.pos σC
  have hrepsR_card : repsR.card = t := by
    have := hpartR.2.2.2; rw [hmovR_card] at this
    exact Nat.eq_of_mul_eq_mul_right hp.pos this.symm
  have hrepsC_card : repsC.card = t := by
    have := hpartC.2.2.2; rw [hmovC_card] at this
    exact Nat.eq_of_mul_eq_mul_right hp.pos this.symm
  -- Step 3: Show RL' and CL' fix every p-orbit setwise (since t < ℓ) and have all signs +1!
  have hfix_orbits_and_unsigned :
      ∀ (σ : Equiv.Perm (Fin N)) (hσp : σ ^ p = 1) (hmov_univ : movingFinset σ = Finset.univ)
        (hreps_card : (movingOrbitReps hp.pos σ).card = t)
        (L : SignedPerm N) (hLℓ : L ^ ℓ = 1)
        (hnorm : L * SignedPerm.ofPerm σ * L⁻¹ = SignedPerm.ofPerm (σ ^ m)),
        (∀ r ∈ movingOrbitReps hp.pos σ, L.perm r ∈ SignedPerm.orbitFinset σ p r) ∧
        L = SignedPerm.ofPerm L.perm := by
    intro σ hσp hmov_univ hreps_card L hLℓ hnorm
    let τ := L.perm
    have hτℓ : τ ^ ℓ = 1 := by simpa [τ] using congr_arg SignedPerm.perm hLℓ
    have hτ_conj : τ * σ * τ⁻¹ = σ ^ m := by
      simpa [τ, SignedPerm.ofPerm] using congr_arg SignedPerm.perm hnorm
    have hpow_conj : ∀ (k s : ℕ) (x : Fin N),
        (τ ^ k) ((σ ^ s) x) = (σ ^ ((m ^ k) * s)) ((τ ^ k) x) := by
      intro k
      induction k with
      | zero => intro s x; simp
      | succ k ih =>
        intro s x
        have hstep1 : τ * σ = (σ ^ m) * τ := by
          calc
            τ * σ = (τ * σ * τ⁻¹) * τ := by simp [mul_assoc]
            _ = (σ ^ m) * τ := by rw [hτ_conj]
        have hstep_pow : ∀ u : ℕ, τ ((σ ^ u) ((τ ^ k) x)) = (σ ^ (m * u)) (τ ((τ ^ k) x)) := by
          intro u
          induction u with
          | zero => simp
          | succ u ihu =>
            have h1 : τ ((σ ^ (u + 1)) ((τ ^ k) x)) = (τ * σ) ((σ ^ u) ((τ ^ k) x)) := by
              simp [pow_succ', Equiv.Perm.mul_apply]
            rw [h1, hstep1, Equiv.Perm.mul_apply, ihu, ← Equiv.Perm.mul_apply, ← pow_add]
            congr 2; ring
        have hexp : m * (m ^ k * s) = m ^ (k + 1) * s := by ring
        calc
          (τ ^ (k + 1)) ((σ ^ s) x) = τ ((τ ^ k) ((σ ^ s) x)) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          _ = τ ((σ ^ (m ^ k * s)) ((τ ^ k) x)) := by rw [ih s x]
          _ = (σ ^ (m * (m ^ k * s))) (τ ((τ ^ k) x)) := hstep_pow (m ^ k * s)
          _ = (σ ^ (m ^ (k + 1) * s)) ((τ ^ (k + 1)) x) := by
            rw [hexp, pow_succ' τ k, Equiv.Perm.mul_apply]
    have hrep_orb : ∀ x : Fin N,
        SignedPerm.orbitFinset σ p (orbitRep hp.pos σ x) = SignedPerm.orbitFinset σ p x := by
      intro x
      exact (mem_orbitFinset_iff_orbitFinset_eq hp.pos hσp x _).mp (Finset.min'_mem _ _)
    have hrep_id : ∀ r ∈ movingOrbitReps hp.pos σ, orbitRep hp.pos σ r = r := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
      have hmin_eq : ∀ {s₁ s₂ : Finset (Fin N)} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty),
          s₁ = s₂ → s₁.min' h₁ = s₂.min' h₂ := by
        intro s₁ s₂ _ _ h; subst h; rfl
      exact hmin_eq _ _ (hrep_orb x)
    have hrep_congr : ∀ x y : Fin N, y ∈ SignedPerm.orbitFinset σ p x →
        orbitRep hp.pos σ y = orbitRep hp.pos σ x := by
      intro x y hy
      have heq := (mem_orbitFinset_iff_orbitFinset_eq hp.pos hσp x y).mp hy
      have hmin_eq : ∀ {s₁ s₂ : Finset (Fin N)} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty),
          s₁ = s₂ → s₁.min' h₁ = s₂.min' h₂ := by
        intro s₁ s₂ _ _ h; subst h; rfl
      exact hmin_eq _ _ heq
    let reps := movingOrbitReps hp.pos σ
    let f : ↥reps → ↥reps := fun r =>
      ⟨orbitRep hp.pos σ (τ r.1),
        Finset.mem_image_of_mem _ (by rw [hmov_univ]; exact Finset.mem_univ _)⟩
    have hf_iter : ∀ (k : ℕ) (r : ↥reps),
        (f^[k] r).1 = orbitRep hp.pos σ ((τ ^ k) r.1) := by
      intro k
      induction k with
      | zero =>
        intro r
        simp [hrep_id r.1 r.2]
      | succ k ih =>
        intro r
        rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply]
        have hmem : orbitRep hp.pos σ ((τ ^ k) r.1) ∈ SignedPerm.orbitFinset σ p ((τ ^ k) r.1) :=
          Finset.min'_mem _ _
        rcases Finset.mem_image.mp hmem with ⟨s, _, hs_eq⟩
        have hτ_mem : τ (orbitRep hp.pos σ ((τ ^ k) r.1)) ∈
            SignedPerm.orbitFinset σ p (τ ((τ ^ k) r.1)) := by
          rw [← hs_eq, show τ ((σ ^ s) ((τ ^ k) r.1)) = (τ ^ 1) ((σ ^ s) ((τ ^ k) r.1)) by simp,
            hpow_conj 1 s ((τ ^ k) r.1)]
          simp only [pow_one]
          have hpow_mod : (σ ^ (m * s)) (τ ((τ ^ k) r.1)) =
              (σ ^ ((m * s) % p)) (τ ((τ ^ k) r.1)) := by
            conv_lhs => rw [← Nat.div_add_mod (m * s) p]
            rw [pow_add, pow_mul, hσp, one_pow, one_mul]
          rw [hpow_mod]
          exact Finset.mem_image.mpr ⟨(m * s) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), rfl⟩
        change orbitRep hp.pos σ (τ (f^[k] r).1) = orbitRep hp.pos σ (τ ((τ ^ k) r.1))
        rw [ih r]
        exact hrep_congr _ _ hτ_mem
    have hf_ℓ : ∀ r : ↥reps, f^[ℓ] r = r := by
      intro r
      apply Subtype.ext
      rw [hf_iter ℓ r, hτℓ, Equiv.Perm.one_apply, hrep_id r.1 r.2]
    let π : Equiv.Perm ↥reps := {
      toFun := f
      invFun := f^[ℓ - 1]
      left_inv := fun r => by
        have h1 : f^[ℓ - 1] (f r) = f^[ℓ - 1 + 1] r := (Function.iterate_succ_apply f (ℓ - 1) r).symm
        rw [h1, Nat.sub_add_cancel hℓ.pos, hf_ℓ r]
      right_inv := fun r => by
        have h1 : f (f^[ℓ - 1] r) = f^[ℓ - 1 + 1] r := (Function.iterate_succ_apply' f (ℓ - 1) r).symm
        rw [h1, Nat.sub_add_cancel hℓ.pos, hf_ℓ r]
    }
    have hπ_pow : π ^ ℓ = 1 := by
      have hpow_iter : ∀ (k : ℕ) (r : ↥reps), (π ^ k) r = f^[k] r := by
        intro k
        induction k with
        | zero => intro r; rfl
        | succ k ih =>
          intro r
          rw [pow_succ', Equiv.Perm.mul_apply, ih r, Function.iterate_succ_apply']
          rfl
      apply Equiv.ext
      intro r
      rw [hpow_iter ℓ r, hf_ℓ r, Equiv.Perm.one_apply]
    have hπ_one : π = 1 := by
      apply perm_eq_one_of_prime_pow_gt hℓ
      · rw [Fintype.card_coe, hreps_card]; exact ht_lt_ℓ
      · exact hπ_pow
    have hfix_orb : ∀ r ∈ reps, τ r ∈ SignedPerm.orbitFinset σ p r := by
      intro r hr
      have hfr : (π ⟨r, hr⟩).1 = r := by rw [hπ_one]; rfl
      change orbitRep hp.pos σ (τ r) = r at hfr
      have hmem : orbitRep hp.pos σ (τ r) ∈ SignedPerm.orbitFinset σ p (τ r) := Finset.min'_mem _ _
      rw [hfr] at hmem
      exact (mem_orbitFinset_iff_orbitFinset_eq hp.pos hσp r (τ r)).mpr
        ((mem_orbitFinset_iff_orbitFinset_eq hp.pos hσp (τ r) r).mp hmem).symm
    -- Now prove L.sign = fun _ => 1!
    have hcommL : L * SignedPerm.ofPerm σ = SignedPerm.ofPerm (σ ^ m) * L := by
      calc
        L * SignedPerm.ofPerm σ = (L * SignedPerm.ofPerm σ * L⁻¹) * L := by simp [mul_assoc]
        _ = SignedPerm.ofPerm (σ ^ m) * L := by rw [hnorm]
    have hsign_m : ∀ x : Fin N, L.sign ((σ ^ m) x) = L.sign x := by
      intro x
      have h := congr_fun (congr_arg SignedPerm.sign hcommL) ((σ ^ m) x)
      simpa [SignedPerm.ofPerm] using h
    have hsign_ma : ∀ (a : ℕ) (x : Fin N), L.sign ((σ ^ (m * a)) x) = L.sign x := by
      intro a
      induction a with
      | zero => intro x; simp
      | succ a ih =>
        intro x
        rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, hsign_m, ih]
    have hcop_mp : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hm_not0).symm
    have hsign_step : ∀ x : Fin N, L.sign (σ x) = L.sign x := by
      intro x
      let aZ : ℤ := Nat.gcdA m p % (p : ℤ)
      have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      let a : ℕ := aZ.toNat
      have ha_cast : (a : ℤ) = aZ := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpZ_pos))
      have hbez : (m : ℤ) * Nat.gcdA m p + (p : ℤ) * Nat.gcdB m p = 1 := by
        have h := Nat.gcd_eq_gcd_ab m p
        rw [hcop_mp.gcd_eq_one] at h
        exact_mod_cast h.symm
      have hmod1 : (m * a) % p = 1 % p := by
        have hdvdZ : (p : ℤ) ∣ (((m * a : ℕ) : ℤ) - 1) := by
          have ha_mod : (p : ℤ) ∣ ((a : ℤ) - Nat.gcdA m p) := by
            rw [ha_cast]
            refine ⟨-(Nat.gcdA m p / (p : ℤ)), ?_⟩
            dsimp [aZ]
            rw [Int.emod_def]
            ring
          rcases ha_mod with ⟨q₁, hq₁⟩
          refine ⟨(m : ℤ) * q₁ - Nat.gcdB m p, ?_⟩
          push_cast
          have haq : (a : ℤ) = Nat.gcdA m p + (p : ℤ) * q₁ := by linarith
          calc
            (m : ℤ) * (a : ℤ) - 1 = (m : ℤ) * (Nat.gcdA m p + (p : ℤ) * q₁) - 1 := by rw [haq]
            _ = ((m : ℤ) * Nat.gcdA m p - 1) + (p : ℤ) * ((m : ℤ) * q₁) := by ring
            _ = (-(p : ℤ) * Nat.gcdB m p) + (p : ℤ) * ((m : ℤ) * q₁) := by
                have : (m : ℤ) * Nat.gcdA m p - 1 = -(p : ℤ) * Nat.gcdB m p := by linarith
                rw [this]
            _ = (p : ℤ) * ((m : ℤ) * q₁ - Nat.gcdB m p) := by ring
        have hmodZ : ((m * a : ℕ) : ℤ) % (p : ℤ) = (1 : ℤ) % (p : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvdZ)
        exact_mod_cast hmodZ
      rw [Nat.mod_eq_of_lt hp.one_lt] at hmod1
      have hpow_eq : (σ ^ (m * a)) x = σ x := by
        rw [← Nat.div_add_mod (m * a) p, pow_add, pow_mul, hσp, one_pow, one_mul, hmod1, pow_one]
      rw [← hpow_eq, hsign_ma a x]
    have hsign_orb : ∀ (r : Fin N) (y : Fin N),
        y ∈ SignedPerm.orbitFinset σ p r → L.sign y = L.sign r :=
      fun r => const_on_orbitFinset L.sign hsign_step r
    have hτ_preserves_orb : ∀ r ∈ reps, ∀ y ∈ SignedPerm.orbitFinset σ p r,
        τ y ∈ SignedPerm.orbitFinset σ p r := by
      intro r hr y hy
      rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
      have h1 : τ ((σ ^ s) r) = (σ ^ (m * s)) (τ r) := by
        simpa using hpow_conj 1 s r
      rw [h1]
      have hmem_τr : SignedPerm.orbitFinset σ p (τ r) = SignedPerm.orbitFinset σ p r :=
        (mem_orbitFinset_iff_orbitFinset_eq hp.pos hσp r (τ r)).mp (hfix_orb r hr)
      rw [← hmem_τr, ← Nat.div_add_mod (m * s) p, pow_add, pow_mul, hσp, one_pow, one_mul]
      exact Finset.mem_image.mpr ⟨(m * s) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), rfl⟩
    have hsign_one_on_reps : ∀ r ∈ reps, L.sign r = 1 := by
      intro r hr
      have hτpow_mem : ∀ k : ℕ, (τ ^ k) r ∈ SignedPerm.orbitFinset σ p r := by
        intro k
        induction k with
        | zero => exact SignedPerm.mem_orbitFinset_self hp.pos σ r
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hτ_preserves_orb r hr _ ih
      have hprod := L.pow_sign_apply ℓ r
      rw [hLℓ, hτℓ] at hprod
      simp only [SignedPerm.one_sign, Equiv.Perm.one_apply] at hprod
      have hconst_prod : ∀ k ∈ Finset.range ℓ, L.sign ((τ ^ (k + 1)) r) = L.sign r :=
        fun k _ => hsign_orb r _ (hτpow_mem (k + 1))
      rw [Finset.prod_congr rfl hconst_prod, Finset.prod_const, Finset.card_range] at hprod
      rcases L.sign_pm r with hs1 | hsm1
      · exact hs1
      · rw [hsm1, hℓOdd.neg_one_pow] at hprod
        norm_num at hprod
    refine ⟨hfix_orb, ?_⟩
    ext x
    · rfl
    · have hx_mov : x ∈ movingFinset σ := by rw [hmov_univ]; exact Finset.mem_univ x
      let r := orbitRep hp.pos σ x
      have hr_mem : r ∈ reps := Finset.mem_image_of_mem _ hx_mov
      have hx_orb : x ∈ SignedPerm.orbitFinset σ p r := by
        dsimp [r]; rw [hrep_orb x]; exact SignedPerm.mem_orbitFinset_self hp.pos σ x
      simp only [SignedPerm.ofPerm]
      rw [hsign_orb r x hx_orb, hsign_one_on_reps r hr_mem]
  rcases hfix_orbits_and_unsigned σR hσR_pow hmovR_univ hrepsR_card RL' hRL'_pow hnormR' with
    ⟨hfixR_orb, hRL'_ofPerm⟩
  rcases hfix_orbits_and_unsigned σC hσC_pow hmovC_univ hrepsC_card CL' hCL'_pow hnormC' with
    ⟨hfixC_orb, hCL'_ofPerm⟩
  let τR := RL'.perm
  let τC := CL'.perm
  have hτR_pow : τR ^ ℓ = 1 := by simpa [τR] using congr_arg SignedPerm.perm hRL'_pow
  have hτC_pow : τC ^ ℓ = 1 := by simpa [τC] using congr_arg SignedPerm.perm hCL'_pow
  have hτR_conj : τR * σR * τR⁻¹ = σR ^ m := by
    simpa [τR, SignedPerm.ofPerm] using congr_arg SignedPerm.perm hnormR'
  have hτC_conj : τC * σC * τC⁻¹ = σC ^ m := by
    simpa [τC, SignedPerm.ofPerm] using congr_arg SignedPerm.perm hnormC'
  have hinvL : ∀ i j : Fin N, H' (τR i) (τC j) = H' i j := by
    intro i j
    rw [hRL'_ofPerm, hCL'_ofPerm] at hautL'
    have hij := congr_fun (congr_fun hautL' (τR i)) j
    have hL : ((SignedPerm.ofPerm τR).toMatrix * H') (τR i) j = H' i j := by
      simp only [SignedPerm.toMatrix, SignedPerm.ofPerm, Matrix.mul_apply, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hR : (H' * (SignedPerm.ofPerm τC).toMatrix) (τR i) j = H' (τR i) (τC j) := by
      simp only [SignedPerm.toMatrix, SignedPerm.ofPerm, Matrix.mul_apply]
      rw [Finset.sum_eq_single (τC j)]
      · simp
      · intro k _ hk
        have hk' : j ≠ τC.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
        simp [hk']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hL, hR] at hij
    exact hij.symm
  -- Step 4: Construct the t × t orbit-sum matrix A using the unique τR-fixed point u_i in each row p-orbit!
  let eR : Fin t ≃ ↥repsR := Fintype.equivOfCardEq (by simp [hrepsR_card])
  let eC : Fin t ≃ ↥repsC := Fintype.equivOfCardEq (by simp [hrepsC_card])
  let colOrb : Fin t → Finset (Fin N) := fun j => SignedPerm.orbitFinset σC p (eC j).1
  let A : Matrix (Fin t) (Fin t) ℤ := fun i j => ∑ c ∈ colOrb j, H' (eR i).1 c
  have hcolOrb_card : ∀ j : Fin t, (colOrb j).card = p :=
    fun j => (hpartC.1 (eC j).1 (eC j).2).2.1
  have hOddA : ∀ i j : Fin t, Odd (A i j) := by
    intro i j
    refine hH'.1.odd_sum_of_odd_card (eR i).1 (colOrb j) ?_
    rw [hcolOrb_card j]; exact hpOdd
  -- Reuse the exact orbit-matrix orthogonality A * Aᵀ = (t * p) • 1
  have hmem_perm : ∀ {σ : Equiv.Perm (Fin N)} (hσp : σ ^ p = 1) (r c : Fin N),
      σ c ∈ SignedPerm.orbitFinset σ p r ↔ c ∈ SignedPerm.orbitFinset σ p r := by
    intro σ hσp r c
    rw [mem_orbitFinset_iff_orbitFinset_eq hp.pos hσp,
      mem_orbitFinset_iff_orbitFinset_eq hp.pos hσp,
      SignedPerm.orbitFinset_apply_eq hp.pos hσp]
  have hrow_const : ∀ (i j : Fin t),
      ∀ u ∈ SignedPerm.orbitFinset σR p (eR i).1,
        ∑ c ∈ colOrb j, H' u c = A i j := by
    intro i j
    refine const_on_orbitFinset (fun u => ∑ c ∈ colOrb j, H' u c) (fun y => ?_) (eR i).1
    calc
      ∑ c ∈ colOrb j, H' (σR y) c = ∑ c ∈ colOrb j, H' (σR y) (σC c) := by
        symm
        refine Finset.sum_equiv σC (fun c => (hmem_perm hσC_pow (eC j).1 c).symm) (fun _ _ => rfl)
      _ = ∑ c ∈ colOrb j, H' y c := Finset.sum_congr rfl fun c _ => hinvP y c
  have hcol_const : ∀ (i j : Fin t),
      ∀ c ∈ colOrb j,
        ∑ u ∈ SignedPerm.orbitFinset σR p (eR i).1, H' u c = A i j := by
    intro i j c hc
    let R₁ := SignedPerm.orbitFinset σR p (eR i).1
    have hR₁_card : R₁.card = p := (hpartR.1 (eR i).1 (eR i).2).2.1
    have hc_const : ∀ c' ∈ colOrb j, ∑ u ∈ R₁, H' u c' = ∑ u ∈ R₁, H' u (eC j).1 := by
      refine const_on_orbitFinset (fun c' => ∑ u ∈ R₁, H' u c') (fun y => ?_) (eC j).1
      calc
        ∑ u ∈ R₁, H' u (σC y) = ∑ u ∈ R₁, H' (σR u) (σC y) := by
          symm
          refine Finset.sum_equiv σR (fun u => (hmem_perm hσR_pow (eR i).1 u).symm) (fun _ _ => rfl)
        _ = ∑ u ∈ R₁, H' u y := Finset.sum_congr rfl fun u _ => hinvP u y
    have hdouble : ∑ c' ∈ colOrb j, ∑ u ∈ R₁, H' u c' = (p : ℤ) * A i j := by
      rw [Finset.sum_comm, Finset.sum_congr rfl (hrow_const i j), Finset.sum_const,
        hR₁_card, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hc_const, Finset.sum_const, hcolOrb_card j, nsmul_eq_mul] at hdouble
    have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp.pos)
    rw [hc_const c hc]
    exact mul_left_cancel₀ hpZ hdouble
  have hcol_disj : Pairwise (fun j₁ j₂ : Fin t => Disjoint (colOrb j₁) (colOrb j₂)) :=
    fun j₁ j₂ hne => hpartC.2.1 (eC j₁).2 (eC j₂).2 (fun h => hne (eC.injective (Subtype.ext h)))
  have hcol_univ : (Finset.univ : Finset (Fin t)).biUnion colOrb = Finset.univ := by
    rw [← hmovC_univ, hpartC.2.2.1]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colOrb]
    exact ⟨fun ⟨j, hzj⟩ => ⟨(eC j).1, (eC j).2, hzj⟩,
      fun ⟨r, hr, hzr⟩ => ⟨eC.symm ⟨r, hr⟩, by simpa using hzr⟩⟩
  have hAAt : A * A.transpose = ((t * p : ℕ) : ℤ) • (1 : Matrix (Fin t) (Fin t) ℤ) := by
    ext i₁ i₂
    let R₁ := SignedPerm.orbitFinset σR p (eR i₁).1
    let R₂ := SignedPerm.orbitFinset σR p (eR i₂).1
    have hS_right : ∑ u ∈ R₁, ∑ c : Fin N, H' u c * H' (eR i₂).1 c =
        (A * A.transpose) i₁ i₂ := by
      rw [Finset.sum_comm, ← hcol_univ, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hcol_disj hne)]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        ∑ c ∈ colOrb j, ∑ u ∈ R₁, H' u c * H' (eR i₂).1 c
            = ∑ c ∈ colOrb j, (∑ u ∈ R₁, H' u c) * H' (eR i₂).1 c :=
              Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ c ∈ colOrb j, A i₁ j * H' (eR i₂).1 c :=
              Finset.sum_congr rfl fun c hc => by rw [hcol_const i₁ j c hc]
        _ = A i₁ j * A i₂ j := by rw [← Finset.mul_sum]
    rw [← hS_right]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [Finset.sum_eq_single (eR i₁).1]
      · have h := congr_fun (congr_fun hH'.2 (eR i₁).1) (eR i₁).1
        simpa [Matrix.mul_apply, Matrix.one_apply, N] using h
      · intro u _ hu
        have h := congr_fun (congr_fun hH'.2 u) (eR i₁).1
        simpa [Matrix.mul_apply, Matrix.one_apply, hu] using h
      · intro hnot
        exact False.elim (hnot (SignedPerm.mem_orbitFinset_self hp.pos σR (eR i₁).1))
    · have hdisjR : Disjoint R₁ R₂ :=
        hpartR.2.1 (eR i₁).2 (eR i₂).2 (fun h => hi (eR.injective (Subtype.ext h)))
      have hnot_mem : (eR i₂).1 ∉ R₁ :=
        Finset.disjoint_right.mp hdisjR (SignedPerm.mem_orbitFinset_self hp.pos σR (eR i₂).1)
      have hzero : ∀ u ∈ R₁, ∑ c : Fin N, H' u c * H' (eR i₂).1 c = 0 := by
        intro u hu
        have hne_u : u ≠ (eR i₂).1 := fun heq => hnot_mem (heq ▸ hu)
        have h := congr_fun (congr_fun hH'.2 u) (eR i₂).1
        simpa [Matrix.mul_apply, Matrix.one_apply, hne_u] using h
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      simp [hi]
  -- Step 5: Prove A i j ≡ ±1 (mod 2 * ℓ) via the unique fixed points u_i ∈ R_i, v_j ∈ C_j!
  refine ⟨A, hOddA, hAAt, ?_⟩
  intro i j
  have hrR_mov : σR (eR i).1 ≠ (eR i).1 :=
    (Finset.mem_filter.mp ((hpartR.1 (eR i).1 (eR i).2).1)).2
  have hrC_mov : σC (eC j).1 ≠ (eC j).1 :=
    (Finset.mem_filter.mp ((hpartC.1 (eC j).1 (eC j).2).1)).2
  rcases unique_fixedPoint_in_prime_orbit hp hσR_pow hm_not0 hm_not1 hm_pos hτR_conj
      hrR_mov (hfixR_orb (eR i).1 (eR i).2) with ⟨u_i, hu_mem, hu_fix, _⟩
  rcases unique_fixedPoint_in_prime_orbit hp hσC_pow hm_not0 hm_not1 hm_pos hτC_conj
      hrC_mov (hfixC_orb (eC j).1 (eC j).2) with ⟨v_j, hv_mem, hv_fix, hv_uniq⟩
  have hA_eq : A i j = ∑ c ∈ colOrb j, H' u_i c := (hrow_const i j u_i hu_mem).symm
  let rest := (colOrb j).erase v_j
  have hsplit_v : ∑ c ∈ colOrb j, H' u_i c = H' u_i v_j + ∑ c ∈ rest, H' u_i c :=
    (Finset.add_sum_erase (colOrb j) (fun c => H' u_i c) hv_mem).symm
  -- Partition `rest` into ℓ-orbits of τC
  have hτC_preserves_colOrb : ∀ c ∈ colOrb j, τC c ∈ colOrb j := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨s, _, rfl⟩
    have hstep1 : τC * σC = (σC ^ m) * τC := by
      calc
        τC * σC = (τC * σC * τC⁻¹) * τC := by simp [mul_assoc]
        _ = (σC ^ m) * τC := by rw [hτC_conj]
    have hpow_c : ∀ k : ℕ, τC ((σC ^ k) (eC j).1) = (σC ^ (m * k)) (τC (eC j).1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : τC ((σC ^ (k + 1)) (eC j).1) = (τC * σC) ((σC ^ k) (eC j).1) := by
          simp [pow_succ', Equiv.Perm.mul_apply]
        rw [h1, hstep1, Equiv.Perm.mul_apply, ih, ← Equiv.Perm.mul_apply, ← pow_add]
        congr 2; ring
    rw [hpow_c s]
    have horb_eq : SignedPerm.orbitFinset σC p (τC (eC j).1) = colOrb j :=
      (mem_orbitFinset_iff_orbitFinset_eq hp.pos hσC_pow (eC j).1 _).mp (hfixC_orb (eC j).1 (eC j).2)
    rw [← horb_eq, ← Nat.div_add_mod (m * s) p, pow_add, pow_mul, hσC_pow, one_pow, one_mul]
    exact Finset.mem_image.mpr ⟨(m * s) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), rfl⟩
  have hτC_rest_orbit : ∀ c ∈ rest, SignedPerm.orbitFinset τC ℓ c ⊆ rest ∧
      (SignedPerm.orbitFinset τC ℓ c).card = ℓ := by
    intro c hc
    have hc_ne : c ≠ v_j := (Finset.mem_erase.mp hc).1
    have hc_col : c ∈ colOrb j := (Finset.mem_erase.mp hc).2
    have hc_mov : τC c ≠ c := fun hfix => hc_ne (hv_uniq c hc_col hfix)
    refine ⟨?_, SignedPerm.card_orbitFinset_of_ne hℓ hτC_pow hc_mov⟩
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    have hk_col : ∀ w : ℕ, (τC ^ w) c ∈ colOrb j := by
      intro w
      induction w with
      | zero => simpa using hc_col
      | succ w ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hτC_preserves_colOrb _ ih
    have hk_ne : (τC ^ k) c ≠ v_j := by
      intro heq
      apply hc_ne
      have hpow_vj : ∀ w : ℕ, (τC ^ w) v_j = v_j := by
        intro w
        induction w with
        | zero => rfl
        | succ w ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hv_fix]
      have hback : (τC ^ (ℓ - k % ℓ)) ((τC ^ k) c) = (τC ^ (ℓ - k % ℓ)) v_j := by rw [heq]
      rw [hpow_vj, ← Equiv.Perm.mul_apply, ← pow_add] at hback
      have hexp : (τC ^ (ℓ - k % ℓ + k)) c = c := by
        have hdiv : ℓ ∣ (ℓ - k % ℓ + k) := by
          have hlt : k % ℓ < ℓ := Nat.mod_lt k hℓ.pos
          have hdm := Nat.div_add_mod k ℓ
          let prod := ℓ * (k / ℓ)
          let rk := k % ℓ
          have hlt' : rk < ℓ := hlt
          have hdm' : prod + rk = k := hdm
          refine ⟨k / ℓ + 1, ?_⟩
          calc
            ℓ - rk + k = prod + ℓ := by omega
            _ = ℓ * (k / ℓ + 1) := by dsimp [prod]; ring
        rcases hdiv with ⟨q₁, hq₁⟩
        rw [hq₁, pow_mul, hτC_pow, one_pow]; rfl
      rw [hexp] at hback
      exact hback
    exact Finset.mem_erase.mpr ⟨hk_ne, hk_col k⟩
  let repsL := rest.image (orbitRep hℓ.pos τC)
  have hrepL_orb : ∀ x : Fin N,
      SignedPerm.orbitFinset τC ℓ (orbitRep hℓ.pos τC x) = SignedPerm.orbitFinset τC ℓ x :=
    fun x => (mem_orbitFinset_iff_orbitFinset_eq hℓ.pos hτC_pow x _).mp (Finset.min'_mem _ _)
  have hrepsL_disj : Set.PairwiseDisjoint (↑repsL : Set (Fin N)) (SignedPerm.orbitFinset τC ℓ) := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (SignedPerm.orbitFinset τC ℓ r₁) (SignedPerm.orbitFinset τC ℓ r₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    have heq₁ := (mem_orbitFinset_iff_orbitFinset_eq hℓ.pos hτC_pow r₁ z).mp hz₁
    have heq₂ := (mem_orbitFinset_iff_orbitFinset_eq hℓ.pos hτC_pow r₂ z).mp hz₂
    have horb := heq₁.symm.trans heq₂
    have hmin_eq : ∀ {s₁ s₂ : Finset (Fin N)} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty),
        s₁ = s₂ → s₁.min' h₁ = s₂.min' h₂ := by
      intro s₁ s₂ _ _ h; subst h; rfl
    rcases Finset.mem_image.mp hr₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨x₂, _, rfl⟩
    have hm1 : orbitRep hℓ.pos τC x₁ =
        (SignedPerm.orbitFinset τC ℓ (orbitRep hℓ.pos τC x₁)).min'
          ⟨_, SignedPerm.mem_orbitFinset_self hℓ.pos τC _⟩ :=
      hmin_eq _ _ (hrepL_orb x₁).symm
    have hm2 : orbitRep hℓ.pos τC x₂ =
        (SignedPerm.orbitFinset τC ℓ (orbitRep hℓ.pos τC x₂)).min'
          ⟨_, SignedPerm.mem_orbitFinset_self hℓ.pos τC _⟩ :=
      hmin_eq _ _ (hrepL_orb x₂).symm
    rw [hm1, hm2]
    exact hmin_eq _ _ horb
  have hrest_bi : rest = repsL.biUnion (SignedPerm.orbitFinset τC ℓ) := by
    ext z
    simp only [Finset.mem_biUnion]
    constructor
    · intro hz
      refine ⟨orbitRep hℓ.pos τC z, Finset.mem_image_of_mem _ hz, ?_⟩
      rw [hrepL_orb z]
      exact SignedPerm.mem_orbitFinset_self hℓ.pos τC z
    · rintro ⟨r, hr, hzr⟩
      rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      rw [hrepL_orb x] at hzr
      exact (hτC_rest_orbit x hx).1 hzr
  have hrepsL_card_orb : ∀ r ∈ repsL, (SignedPerm.orbitFinset τC ℓ r).card = ℓ := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    rw [hrepL_orb x]
    exact (hτC_rest_orbit x hx).2
  have hrest_card : rest.card = repsL.card * ℓ := by
    calc
      rest.card = (repsL.biUnion (SignedPerm.orbitFinset τC ℓ)).card := by rw [← hrest_bi]
      _ = ∑ r ∈ repsL, (SignedPerm.orbitFinset τC ℓ r).card := Finset.card_biUnion hrepsL_disj
      _ = ∑ _r ∈ repsL, ℓ := Finset.sum_congr rfl hrepsL_card_orb
      _ = repsL.card * ℓ := by rw [Finset.sum_const, smul_eq_mul]
  have hp_sub1 : rest.card = p - 1 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem hv_mem, hcolOrb_card j]
  -- Show 2 * ℓ divides ∑ c ∈ rest, H' u_i c
  have hrest_sum_dvd : (2 * (ℓ : ℤ)) ∣ ∑ c ∈ rest, H' u_i c := by
    rw [hrest_bi, Finset.sum_biUnion hrepsL_disj]
    have horb_sum : ∀ r ∈ repsL,
        ∑ c ∈ SignedPerm.orbitFinset τC ℓ r, H' u_i c = (ℓ : ℤ) * H' u_i r := by
      intro r hr
      have hc_const : ∀ c ∈ SignedPerm.orbitFinset τC ℓ r, H' u_i c = H' u_i r := by
        refine const_on_orbitFinset (fun c => H' u_i c) (fun y => ?_) r
        calc
          H' u_i (τC y) = H' (τR u_i) (τC y) := by rw [hu_fix]
          _ = H' u_i y := hinvL u_i y
      rw [Finset.sum_congr rfl hc_const, Finset.sum_const, hrepsL_card_orb r hr, nsmul_eq_mul]
    rw [Finset.sum_congr rfl horb_sum]
    have hdiff_dvd : (2 * (ℓ : ℤ)) ∣ ∑ r ∈ repsL, ((ℓ : ℤ) * H' u_i r - (ℓ : ℤ)) := by
      refine Finset.dvd_sum fun r _ => ?_
      rcases hH'.1 u_i r with h1 | hm1
      · rw [h1]; exact ⟨0, by ring⟩
      · rw [hm1]; exact ⟨-1, by ring⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hdiff_dvd
    have heven_repsL : Even repsL.card := by
      by_contra hnot_even
      have hodd_repsL : Odd repsL.card := Nat.not_even_iff_odd.mp hnot_even
      have hodd_prod : Odd (repsL.card * ℓ) := hodd_repsL.mul hℓOdd
      rw [← hrest_card, hp_sub1] at hodd_prod
      rcases hpOdd with ⟨k₁, hk₁⟩
      rcases hodd_prod with ⟨k₂, hk₂⟩
      omega
    rcases heven_repsL with ⟨s, hs⟩
    have hbase_dvd : (2 * (ℓ : ℤ)) ∣ ((repsL.card : ℤ) * (ℓ : ℤ)) := by
      refine ⟨(s : ℤ), ?_⟩
      have : (repsL.card : ℤ) = 2 * (s : ℤ) := by rw [hs]; push_cast; ring
      rw [this]; ring
    have hadd := dvd_add hdiff_dvd hbase_dvd
    simpa using hadd
  rw [hA_eq, hsplit_v]
  rcases hH'.1 u_i v_j with h1 | hm1
  · left
    rw [h1]
    simpa using hrest_sum_dvd
  · right
    rw [hm1]
    simpa using hrest_sum_dvd

/-! ## Centralizer obstruction (`p ∣ (m - 1)`) and unconditional forbidden normalizer primes -/

/-- **Centralizer Obstruction for `t < ℓ` (`p ∣ (m - 1)`)**:
for odd primes `p` and `ℓ` with `ℓ ≠ p`, `1 ≤ t < p`, and `t < ℓ`, no nontrivial order-`ℓ` signed
automorphism `(RL, CL)` (`RL ≠ 1 ∨ CL ≠ 1`) of a real Hadamard matrix `H` of order `t * p` can
centralize a nontrivial order-`p` signed automorphism `(RP, CP)` (`RL * RP * RL⁻¹ = RP` and
`CL * CP * CL⁻¹ = CP`). -/
theorem not_normalizer_centralizer_of_lt_prime
    {t p ℓ : ℕ} (hp : Nat.Prime p) (hpOdd : Odd p)
    (hℓ : Nat.Prime ℓ) (hℓOdd : Odd ℓ) (hℓ_ne_p : ℓ ≠ p)
    (ht_pos : 1 ≤ t) (ht_lt_p : t < p) (ht_lt_ℓ : t < ℓ)
    {H : Matrix (Fin (t * p)) (Fin (t * p)) ℤ} (hH : IsHadamardMatrix (t * p) H)
    {RP CP RL CL : SignedPerm (t * p)}
    (hautP : IsSignedAutomorphism H RP CP) (hautL : IsSignedAutomorphism H RL CL)
    (hRP : RP ^ p = 1) (hCP : CP ^ p = 1) (hneP : RP ≠ 1 ∨ CP ≠ 1)
    (hRL : RL ^ ℓ = 1) (_hCL : CL ^ ℓ = 1) (hneL : RL ≠ 1 ∨ CL ≠ 1)
    (hcommR : RL * RP * RL⁻¹ = RP) (_hcommC : CL * CP * CL⁻¹ = CP) :
    False := by
  let N := t * p
  have hN_pos : 0 < N := Nat.mul_pos ht_pos hp.pos
  have hRL_ne : RL ≠ 1 := by
    rcases hneL with hR | hC
    · exact hR
    · intro hR1
      have hL1 : RL.toMatrix = 1 := by rw [hR1]; exact SignedPerm.toMatrix_one
      have hautL1 : (1 : Matrix (Fin N) (Fin N) ℤ) * H = H * CL.toMatrix := by
        simpa [IsSignedAutomorphism, hL1] using hautL
      rw [Matrix.one_mul] at hautL1
      have hmul : H.transpose * H = (H.transpose * H) * CL.toMatrix := by
        calc
          H.transpose * H = H.transpose * (H * CL.toMatrix) := by rw [← hautL1]
          _ = (H.transpose * H) * CL.toMatrix := by rw [← Matrix.mul_assoc]
      rw [hH.transpose_mul_self, Matrix.smul_mul, Matrix.one_mul] at hmul
      have hCmat : CL.toMatrix = 1 := by
        ext i j
        have hij := congr_fun (congr_fun hmul i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hij
        have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
        exact mul_left_cancel₀ hNZ hij.symm
      exact hC (SignedPerm.toMatrix_injective (hCmat.trans SignedPerm.toMatrix_one.symm))
  rcases SignedPerm.exists_diag_conj_ofPerm_of_prime_pow_eq_one hp hpOdd RP hRP with
    ⟨sR, hsR, hRconj⟩
  rcases SignedPerm.exists_diag_conj_ofPerm_of_prime_pow_eq_one hp hpOdd CP hCP with
    ⟨sC, hsC, hCconj⟩
  let dR := SignedPerm.diag sR hsR
  let dC := SignedPerm.diag sC hsC
  have hdR_sq : dR * dR = 1 := by
    have := mul_inv_cancel dR; rwa [SignedPerm.diag_inv] at this
  have hdC_sq : dC * dC = 1 := by
    have := mul_inv_cancel dC; rwa [SignedPerm.diag_inv] at this
  have hdR_inv : dR⁻¹ = dR := SignedPerm.diag_inv sR hsR
  let H' := dR.toMatrix * H * dC.toMatrix
  have hH' : IsHadamardMatrix N H' := (hH.mul_signedPerm_left dR).mul_signedPerm_right dC
  let σR := RP.perm
  let σC := CP.perm
  let RL' := dR * RL * dR
  have hconj_hom : ∀ (d g₁ g₂ : SignedPerm N), d * d = 1 →
      (d * g₁ * d) * (d * g₂ * d) = d * (g₁ * g₂) * d := by
    intro d g₁ g₂ hdsq
    calc
      (d * g₁ * d) * (d * g₂ * d) = d * g₁ * (d * d) * g₂ * d := by simp only [mul_assoc]
      _ = d * (g₁ * g₂) * d := by rw [hdsq, mul_one]; simp only [mul_assoc]
  have hconj_pow : ∀ (d g : SignedPerm N) (k : ℕ), d * d = 1 →
      (d * g * d) ^ k = d * (g ^ k) * d := by
    intro d g k hdsq
    induction k with
    | zero => simp [hdsq]
    | succ k ih => rw [pow_succ, ih, hconj_hom d (g ^ k) g hdsq, ← pow_succ]
  have hautP' : IsSignedAutomorphism H' (SignedPerm.ofPerm σR) (SignedPerm.ofPerm σC) := by
    unfold IsSignedAutomorphism
    rw [← hRconj, ← hCconj]
    simp only [H', SignedPerm.toMatrix_mul]
    have hdRm : dR.toMatrix * dR.toMatrix = 1 := by
      rw [← SignedPerm.toMatrix_mul, hdR_sq, SignedPerm.toMatrix_one]
    have hdCm : dC.toMatrix * dC.toMatrix = 1 := by
      rw [← SignedPerm.toMatrix_mul, hdC_sq, SignedPerm.toMatrix_one]
    calc
      dR.toMatrix * RP.toMatrix * dR.toMatrix * (dR.toMatrix * H * dC.toMatrix)
          = dR.toMatrix * RP.toMatrix * (dR.toMatrix * dR.toMatrix) * H * dC.toMatrix := by
            simp only [Matrix.mul_assoc]
      _ = dR.toMatrix * (RP.toMatrix * H) * dC.toMatrix := by
            rw [hdRm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = dR.toMatrix * (H * CP.toMatrix) * dC.toMatrix := by rw [hautP]
      _ = dR.toMatrix * H * (dC.toMatrix * dC.toMatrix) * CP.toMatrix * dC.toMatrix := by
            rw [hdCm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (dR.toMatrix * H * dC.toMatrix) * (dC.toMatrix * CP.toMatrix * dC.toMatrix) := by
            simp only [Matrix.mul_assoc]
  have hRL'_pow : RL' ^ ℓ = 1 := by
    rw [hconj_pow dR RL ℓ hdR_sq, hRL, mul_one, hdR_sq]
  have hRL'_ne : RL' ≠ 1 := by
    intro h1
    apply hRL_ne
    calc
      RL = (dR * dR) * RL * (dR * dR) := by rw [hdR_sq, one_mul, mul_one]
      _ = dR * RL' * dR := by dsimp [RL']; simp only [mul_assoc]
      _ = dR * 1 * dR := by rw [h1]
      _ = 1 := by rw [mul_one, hdR_sq]
  have hcommRL' : RL' * SignedPerm.ofPerm σR * RL'⁻¹ = SignedPerm.ofPerm σR := by
    have hinvRL' : RL'⁻¹ = dR * RL⁻¹ * dR := by
      dsimp [RL']
      rw [mul_inv_rev, mul_inv_rev, hdR_inv, mul_assoc]
    rw [← hRconj, hinvRL', hconj_hom dR RL RP hdR_sq,
      hconj_hom dR (RL * RP) RL⁻¹ hdR_sq, hcommR]
  have hneP' : SignedPerm.ofPerm σR ≠ 1 ∨ SignedPerm.ofPerm σC ≠ 1 := by
    rcases hneP with hR | hC
    · left
      intro h1
      rw [← hRconj] at h1
      apply hR
      calc
        RP = (dR * dR) * RP * (dR * dR) := by rw [hdR_sq, one_mul, mul_one]
        _ = dR * (dR * RP * dR) * dR := by simp only [mul_assoc]
        _ = dR * 1 * dR := by rw [h1]
        _ = 1 := by rw [mul_one, hdR_sq]
    · right
      intro h1
      rw [← hCconj] at h1
      apply hC
      calc
        CP = (dC * dC) * CP * (dC * dC) := by rw [hdC_sq, one_mul, mul_one]
        _ = dC * (dC * CP * dC) * dC := by simp only [mul_assoc]
        _ = dC * 1 * dC := by rw [h1]
        _ = 1 := by rw [mul_one, hdC_sq]
  have hσR_pow : σR ^ p = 1 := by simpa [σR] using congr_arg SignedPerm.perm hRP
  have hσC_pow : σC ^ p = 1 := by simpa [σC] using congr_arg SignedPerm.perm hCP
  have hσR_ne : σR ≠ 1 := by
    rcases hneP' with hR | hC
    · exact fun h => hR (by rw [h]; rfl)
    · intro hR1
      have hmat : (SignedPerm.ofPerm σR).toMatrix = 1 := by
        rw [hR1]; exact SignedPerm.toMatrix_one
      unfold IsSignedAutomorphism at hautP'
      rw [hmat, Matrix.one_mul] at hautP'
      have hmul : H'.transpose * H' = (H'.transpose * H') * (SignedPerm.ofPerm σC).toMatrix := by
        calc
          H'.transpose * H' = H'.transpose * (H' * (SignedPerm.ofPerm σC).toMatrix) := by
            rw [← hautP']
          _ = (H'.transpose * H') * (SignedPerm.ofPerm σC).toMatrix := by rw [← Matrix.mul_assoc]
      rw [hH'.transpose_mul_self, Matrix.smul_mul, Matrix.one_mul] at hmul
      have hCmat : (SignedPerm.ofPerm σC).toMatrix = 1 := by
        ext i j
        have hij := congr_fun (congr_fun hmul i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hij
        have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
        exact mul_left_cancel₀ hNZ hij.symm
      exact hC (SignedPerm.toMatrix_injective (hCmat.trans SignedPerm.toMatrix_one.symm))
  have hσC_ne : σC ≠ 1 := by
    intro hC1
    have hmat : (SignedPerm.ofPerm σC).toMatrix = 1 := by
      rw [hC1]; exact SignedPerm.toMatrix_one
    unfold IsSignedAutomorphism at hautP'
    rw [hmat, Matrix.mul_one] at hautP'
    have hmul : H' * H'.transpose = (SignedPerm.ofPerm σR).toMatrix * (H' * H'.transpose) := by
      calc
        H' * H'.transpose = ((SignedPerm.ofPerm σR).toMatrix * H') * H'.transpose := by
          rw [hautP']
        _ = (SignedPerm.ofPerm σR).toMatrix * (H' * H'.transpose) := by rw [Matrix.mul_assoc]
    rw [hH'.2, Matrix.mul_smul, Matrix.mul_one] at hmul
    have hRmat : (SignedPerm.ofPerm σR).toMatrix = 1 := by
      ext i j
      have hij := congr_fun (congr_fun hmul i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
      exact mul_left_cancel₀ hNZ hij.symm
    exact hσR_ne (SignedPerm.ofPerm_injective
      (SignedPerm.toMatrix_injective (hRmat.trans SignedPerm.toMatrix_one.symm)))
  have hinvP : ∀ i j : Fin N, H' (σR i) (σC j) = H' i j := by
    intro i j
    have hij := congr_fun (congr_fun hautP' (σR i)) j
    have hL : ((SignedPerm.ofPerm σR).toMatrix * H') (σR i) j = H' i j := by
      simp only [SignedPerm.toMatrix, SignedPerm.ofPerm, Matrix.mul_apply, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hR : (H' * (SignedPerm.ofPerm σC).toMatrix) (σR i) j = H' (σR i) (σC j) := by
      simp only [SignedPerm.toMatrix, SignedPerm.ofPerm, Matrix.mul_apply]
      rw [Finset.sum_eq_single (σC j)]
      · simp
      · intro k _ hk
        have hk' : j ≠ σC.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
        simp [hk']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hL, hR] at hij
    exact hij.symm
  have hfix_eqP : fixedPointCount σR = fixedPointCount σC := by
    let PR := (SignedPerm.ofPerm σR).toMatrix
    let PC := (SignedPerm.ofPerm σC).toMatrix
    have htr : (N : ℤ) * PR.trace = (N : ℤ) * PC.trace := by
      calc
        (N : ℤ) * PR.trace = ((N : ℤ) • PR).trace := by rw [Matrix.trace_smul, smul_eq_mul]
        _ = (PR * ((N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ))).trace := by
            rw [Matrix.mul_smul, Matrix.mul_one]
        _ = (PR * (H' * H'.transpose)).trace := by rw [hH'.2]
        _ = ((PR * H') * H'.transpose).trace := by rw [← Matrix.mul_assoc]
        _ = ((H' * PC) * H'.transpose).trace := by rw [hautP']
        _ = (H'.transpose * H' * PC).trace := by rw [Matrix.trace_mul_cycle H' PC H'.transpose]
        _ = (((N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ)) * PC).trace := by
            rw [hH'.transpose_mul_self]
        _ = ((N : ℤ) • PC).trace := by rw [Matrix.smul_mul, Matrix.one_mul]
        _ = (N : ℤ) * PC.trace := by rw [Matrix.trace_smul, smul_eq_mul]
    have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
    have htr_eq : PR.trace = PC.trace := mul_left_cancel₀ hNZ htr
    rw [trace_ofPerm_toMatrix, trace_ofPerm_toMatrix] at htr_eq
    exact_mod_cast htr_eq
  let DP : UnsignedPrimeAutData N p := {
    H := H'
    hH := hH'
    σR := σR
    σC := σC
    hσR_pow := hσR_pow
    hσC_pow := hσC_pow
    hσR_ne := hσR_ne
    hσC_ne := hσC_ne
    hinv := hinvP
    hfix_eq := hfix_eqP
  }
  have hbP := DP.fixedPoints_bounds hp
  dsimp only [DP] at hbP
  rcases hbP with ⟨_, hdvdP, hfp_le⟩
  have hf_zero : fixedPointCount σR = 0 := by
    have hf_le_t : fixedPointCount σR ≤ t := Nat.le_of_mul_le_mul_right hfp_le hp.pos
    have hf_lt_p : fixedPointCount σR < p := lt_of_le_of_lt hf_le_t ht_lt_p
    by_contra hf_ne
    have hf_pos : 0 < fixedPointCount σR := Nat.pos_of_ne_zero hf_ne
    have hsub_le : fixedPointCount σR ≤ t * p := by
      calc
        fixedPointCount σR = fixedPointCount σR * 1 := (mul_one _).symm
        _ ≤ fixedPointCount σR * p := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hp.pos)
        _ ≤ t * p := hfp_le
    have hdvd_f : p ∣ fixedPointCount σR := by
      have hadd : t * p = (t * p - fixedPointCount σR) + fixedPointCount σR :=
        (Nat.sub_add_cancel hsub_le).symm
      exact (Nat.dvd_add_right hdvdP).mp (hadd ▸ dvd_mul_left p t)
    exact Nat.not_dvd_of_pos_of_lt hf_pos hf_lt_p hdvd_f
  have hpartR := movingOrbitReps_partition hp hσR_pow
  have hmovR_card : (movingFinset σR).card = t * p := by
    have := fixedPointCount_add_moving_card σR; omega
  have hmovR_univ : movingFinset σR = Finset.univ := by
    apply Finset.eq_univ_of_card; rw [hmovR_card, Fintype.card_fin]
  let repsR := movingOrbitReps hp.pos σR
  have hrepsR_card : repsR.card = t := by
    have := hpartR.2.2.2; rw [hmovR_card] at this
    exact Nat.eq_of_mul_eq_mul_right hp.pos this.symm
  let τ := RL'.perm
  have hτℓ : τ ^ ℓ = 1 := by simpa [τ] using congr_arg SignedPerm.perm hRL'_pow
  have hτ_conj : τ * σR * τ⁻¹ = σR := by
    simpa [τ, SignedPerm.ofPerm] using congr_arg SignedPerm.perm hcommRL'
  have hτ_mul_comm : τ * σR = σR * τ := by
    calc
      τ * σR = (τ * σR * τ⁻¹) * τ := by simp [mul_assoc]
      _ = σR * τ := by rw [hτ_conj]
  have hτ_comm_pow : ∀ (s : ℕ) (x : Fin N), τ ((σR ^ s) x) = (σR ^ s) (τ x) := by
    intro s
    induction s with
    | zero => intro x; simp
    | succ s ih =>
      intro x
      have h1 : τ ((σR ^ (s + 1)) x) = (τ * σR) ((σR ^ s) x) := by
        simp [pow_succ', Equiv.Perm.mul_apply]
      rw [h1, hτ_mul_comm, Equiv.Perm.mul_apply, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hpow_comm_pow : ∀ (k s : ℕ) (x : Fin N),
      (τ ^ k) ((σR ^ s) x) = (σR ^ s) ((τ ^ k) x) := by
    intro k
    induction k with
    | zero => intro s x; simp
    | succ k ih =>
      intro s x
      calc
        (τ ^ (k + 1)) ((σR ^ s) x) = τ ((τ ^ k) ((σR ^ s) x)) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        _ = τ ((σR ^ s) ((τ ^ k) x)) := by rw [ih]
        _ = (σR ^ s) (τ ((τ ^ k) x)) := hτ_comm_pow s ((τ ^ k) x)
        _ = (σR ^ s) ((τ ^ (k + 1)) x) := by rw [pow_succ', Equiv.Perm.mul_apply]
  have hrep_orb : ∀ x : Fin N,
      SignedPerm.orbitFinset σR p (orbitRep hp.pos σR x) = SignedPerm.orbitFinset σR p x :=
    fun x => (mem_orbitFinset_iff_orbitFinset_eq hp.pos hσR_pow x _).mp (Finset.min'_mem _ _)
  have hrep_id : ∀ r ∈ repsR, orbitRep hp.pos σR r = r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, _, rfl⟩
    have hmin_eq : ∀ {s₁ s₂ : Finset (Fin N)} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty),
        s₁ = s₂ → s₁.min' h₁ = s₂.min' h₂ := by
      intro s₁ s₂ _ _ h; subst h; rfl
    exact hmin_eq _ _ (hrep_orb x)
  have hrep_congr : ∀ x y : Fin N, y ∈ SignedPerm.orbitFinset σR p x →
      orbitRep hp.pos σR y = orbitRep hp.pos σR x := by
    intro x y hy
    have heq := (mem_orbitFinset_iff_orbitFinset_eq hp.pos hσR_pow x y).mp hy
    have hmin_eq : ∀ {s₁ s₂ : Finset (Fin N)} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty),
        s₁ = s₂ → s₁.min' h₁ = s₂.min' h₂ := by
      intro s₁ s₂ _ _ h; subst h; rfl
    exact hmin_eq _ _ heq
  let f : ↥repsR → ↥repsR := fun r =>
    ⟨orbitRep hp.pos σR (τ r.1),
      Finset.mem_image_of_mem _ (by rw [hmovR_univ]; exact Finset.mem_univ _)⟩
  have hf_iter : ∀ (k : ℕ) (r : ↥repsR),
      (f^[k] r).1 = orbitRep hp.pos σR ((τ ^ k) r.1) := by
    intro k
    induction k with
    | zero => intro r; simp [hrep_id r.1 r.2]
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply]
      have hmem : orbitRep hp.pos σR ((τ ^ k) r.1) ∈ SignedPerm.orbitFinset σR p ((τ ^ k) r.1) :=
        Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmem with ⟨s, hs_range, hs_eq⟩
      have hτ_mem : τ (orbitRep hp.pos σR ((τ ^ k) r.1)) ∈
          SignedPerm.orbitFinset σR p (τ ((τ ^ k) r.1)) := by
        rw [← hs_eq, hτ_comm_pow s ((τ ^ k) r.1)]
        exact Finset.mem_image.mpr ⟨s, hs_range, rfl⟩
      change orbitRep hp.pos σR (τ (f^[k] r).1) = orbitRep hp.pos σR (τ ((τ ^ k) r.1))
      rw [ih r]
      exact hrep_congr _ _ hτ_mem
  have hf_ℓ : ∀ r : ↥repsR, f^[ℓ] r = r := by
    intro r
    apply Subtype.ext
    rw [hf_iter ℓ r, hτℓ, Equiv.Perm.one_apply, hrep_id r.1 r.2]
  let π : Equiv.Perm ↥repsR := {
    toFun := f
    invFun := f^[ℓ - 1]
    left_inv := fun r => by
      have h1 : f^[ℓ - 1] (f r) = f^[ℓ - 1 + 1] r :=
        (Function.iterate_succ_apply f (ℓ - 1) r).symm
      rw [h1, Nat.sub_add_cancel hℓ.pos, hf_ℓ r]
    right_inv := fun r => by
      have h1 : f (f^[ℓ - 1] r) = f^[ℓ - 1 + 1] r :=
        (Function.iterate_succ_apply' f (ℓ - 1) r).symm
      rw [h1, Nat.sub_add_cancel hℓ.pos, hf_ℓ r]
  }
  have hπ_pow : π ^ ℓ = 1 := by
    have hpow_iter : ∀ (k : ℕ) (r : ↥repsR), (π ^ k) r = f^[k] r := by
      intro k
      induction k with
      | zero => intro r; rfl
      | succ k ih =>
        intro r
        rw [pow_succ', Equiv.Perm.mul_apply, ih r, Function.iterate_succ_apply']
        rfl
    apply Equiv.ext
    intro r
    rw [hpow_iter ℓ r, hf_ℓ r, Equiv.Perm.one_apply]
  have hπ_one : π = 1 := by
    apply perm_eq_one_of_prime_pow_gt hℓ
    · rw [Fintype.card_coe, hrepsR_card]; exact ht_lt_ℓ
    · exact hπ_pow
  have hfix_orb : ∀ r ∈ repsR, τ r ∈ SignedPerm.orbitFinset σR p r := by
    intro r hr
    have hfr : (π ⟨r, hr⟩).1 = r := by rw [hπ_one]; rfl
    change orbitRep hp.pos σR (τ r) = r at hfr
    have hmem : orbitRep hp.pos σR (τ r) ∈ SignedPerm.orbitFinset σR p (τ r) := Finset.min'_mem _ _
    rw [hfr] at hmem
    exact (mem_orbitFinset_iff_orbitFinset_eq hp.pos hσR_pow r (τ r)).mpr
      ((mem_orbitFinset_iff_orbitFinset_eq hp.pos hσR_pow (τ r) r).mp hmem).symm
  have hcomm_mul : RL' * SignedPerm.ofPerm σR = SignedPerm.ofPerm σR * RL' := by
    calc
      RL' * SignedPerm.ofPerm σR = (RL' * SignedPerm.ofPerm σR * RL'⁻¹) * RL' := by
        simp [mul_assoc]
      _ = SignedPerm.ofPerm σR * RL' := by rw [hcommRL']
  have hsign_step : ∀ x : Fin N, RL'.sign (σR x) = RL'.sign x := by
    intro x
    have h := congr_fun (congr_arg SignedPerm.sign hcomm_mul) (σR x)
    simpa [SignedPerm.ofPerm] using h
  have hsign_orb : ∀ (r y : Fin N),
      y ∈ SignedPerm.orbitFinset σR p r → RL'.sign y = RL'.sign r :=
    fun r => const_on_orbitFinset RL'.sign hsign_step r
  have hτ_preserves_orb : ∀ r ∈ repsR, ∀ y ∈ SignedPerm.orbitFinset σR p r,
      τ y ∈ SignedPerm.orbitFinset σR p r := by
    intro r hr y hy
    rcases Finset.mem_image.mp hy with ⟨s, hs_range, rfl⟩
    rw [hτ_comm_pow s r]
    have hmem_τr : SignedPerm.orbitFinset σR p (τ r) = SignedPerm.orbitFinset σR p r :=
      (mem_orbitFinset_iff_orbitFinset_eq hp.pos hσR_pow r (τ r)).mp (hfix_orb r hr)
    rw [← hmem_τr]
    exact Finset.mem_image.mpr ⟨s, hs_range, rfl⟩
  have hsign_one_on_reps : ∀ r ∈ repsR, RL'.sign r = 1 := by
    intro r hr
    have hτpow_mem : ∀ k : ℕ, (τ ^ k) r ∈ SignedPerm.orbitFinset σR p r := by
      intro k
      induction k with
      | zero => exact SignedPerm.mem_orbitFinset_self hp.pos σR r
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hτ_preserves_orb r hr _ ih
    have hprod := RL'.pow_sign_apply ℓ r
    rw [hRL'_pow, hτℓ] at hprod
    simp only [SignedPerm.one_sign, Equiv.Perm.one_apply] at hprod
    have hconst_prod : ∀ k ∈ Finset.range ℓ, RL'.sign ((τ ^ (k + 1)) r) = RL'.sign r :=
      fun k _ => hsign_orb r _ (hτpow_mem (k + 1))
    rw [Finset.prod_congr rfl hconst_prod, Finset.prod_const, Finset.card_range] at hprod
    rcases RL'.sign_pm r with hs1 | hsm1
    · exact hs1
    · rw [hsm1, hℓOdd.neg_one_pow] at hprod; norm_num at hprod
  have hRL'_ofPerm : RL' = SignedPerm.ofPerm τ := by
    ext x
    · rfl
    · have hx_mov : x ∈ movingFinset σR := by rw [hmovR_univ]; exact Finset.mem_univ x
      let r := orbitRep hp.pos σR x
      have hr_mem : r ∈ repsR := Finset.mem_image_of_mem _ hx_mov
      have hx_orb : x ∈ SignedPerm.orbitFinset σR p r := by
        dsimp [r]; rw [hrep_orb x]; exact SignedPerm.mem_orbitFinset_self hp.pos σR x
      simp only [SignedPerm.ofPerm]
      rw [hsign_orb r x hx_orb, hsign_one_on_reps r hr_mem]
  -- Every cyclic translation on a p-orbit of order dividing ℓ (with ℓ ≠ p prime) is trivial!
  have hτ_fix_reps : ∀ r ∈ repsR, τ r = r := by
    intro r hr
    have hr_mov_mem : r ∈ movingFinset σR := by rw [hmovR_univ]; exact Finset.mem_univ r
    have hr_mov : σR r ≠ r := (Finset.mem_filter.mp hr_mov_mem).2
    rcases Finset.mem_image.mp (hfix_orb r hr) with ⟨b, hb_range, hb_eq⟩
    have hb_lt : b < p := Finset.mem_range.mp hb_range
    have hτ_pow_r : ∀ k : ℕ, (τ ^ k) r = (σR ^ (k * b)) r := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          (τ ^ (k + 1)) r = τ ((τ ^ k) r) := by rw [pow_succ', Equiv.Perm.mul_apply]
          _ = τ ((σR ^ (k * b)) r) := by rw [ih]
          _ = (σR ^ (k * b)) (τ r) := hτ_comm_pow (k * b) r
          _ = (σR ^ (k * b)) ((σR ^ b) r) := by rw [← hb_eq]
          _ = (σR ^ ((k + 1) * b)) r := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, show k * b + b = (k + 1) * b by ring]
    have hℓb : (σR ^ (ℓ * b)) r = r := by
      have h := hτ_pow_r ℓ
      rw [hτℓ, Equiv.Perm.one_apply] at h
      exact h.symm
    have hℓb_mod : (σR ^ ((ℓ * b) % p)) r = (σR ^ 0) r := by
      have hdiv : (σR ^ (ℓ * b)) r = (σR ^ ((ℓ * b) % p)) r := by
        conv_lhs => rw [← Nat.div_add_mod (ℓ * b) p]
        rw [pow_add, pow_mul, hσR_pow, one_pow, one_mul]
      rw [← hdiv, hℓb, pow_zero, Equiv.Perm.one_apply]
    have hmod_zero : (ℓ * b) % p = 0 :=
      SignedPerm.prime_orbit_injective hp hσR_pow hr_mov
        ((ℓ * b) % p) (Nat.mod_lt _ hp.pos) 0 hp.pos hℓb_mod
    have hdvd_lb : p ∣ ℓ * b := Nat.dvd_of_mod_eq_zero hmod_zero
    have hb0 : b = 0 := by
      rcases hp.dvd_mul.mp hdvd_lb with hpℓ | hpb
      · rcases (Nat.dvd_prime hℓ).mp hpℓ with hp1 | hp_eq
        · exact False.elim (hp.ne_one hp1)
        · exact False.elim (hℓ_ne_p hp_eq.symm)
      · exact Nat.eq_zero_of_dvd_of_lt hpb hb_lt
    rw [← hb_eq, hb0, pow_zero, Equiv.Perm.one_apply]
  have hτ_one : τ = 1 := by
    apply Equiv.ext
    intro x
    have hx_mov : x ∈ movingFinset σR := by rw [hmovR_univ]; exact Finset.mem_univ x
    let r := orbitRep hp.pos σR x
    have hr_mem : r ∈ repsR := Finset.mem_image_of_mem _ hx_mov
    have hx_orb : x ∈ SignedPerm.orbitFinset σR p r := by
      dsimp [r]; rw [hrep_orb x]; exact SignedPerm.mem_orbitFinset_self hp.pos σR x
    rcases Finset.mem_image.mp hx_orb with ⟨s, _, hs_eq⟩
    rw [Equiv.Perm.one_apply, ← hs_eq, hτ_comm_pow s r, hτ_fix_reps r hr_mem]
  apply hRL'_ne
  rw [hRL'_ofPerm, hτ_one, SignedPerm.ofPerm_one]

/-- **General `t`-Square Diophantine Forbidden-Multiplier Theorem**:
if no `t` odd integers `a : Fin t → ℤ` congruent to `±1 (mod 2 * ℓ)` have squares summing to
`t * p`, then no order-`ℓ` signed automorphism (`ℓ > t` odd prime) can normalize a nontrivial
order-`p` signed automorphism of `H` with nontrivial multiplier `m`. -/
theorem not_normalizer_multiplier_of_no_congruent_odd_square_sum
    {t p ℓ m : ℕ} (hp : Nat.Prime p) (hpOdd : Odd p)
    (hℓ : Nat.Prime ℓ) (hℓOdd : Odd ℓ)
    (ht_pos : 1 ≤ t) (ht_lt_p : t < p) (ht_lt_ℓ : t < ℓ)
    (hm_pos : 1 ≤ m) (hm_not0 : ¬ p ∣ m) (hm_not1 : ¬ p ∣ (m - 1))
    (hno_sum : ¬ ∃ a : Fin t → ℤ,
      (∀ j : Fin t, Odd (a j)) ∧
      (∀ j : Fin t, (2 * (ℓ : ℤ)) ∣ (a j - 1) ∨ (2 * (ℓ : ℤ)) ∣ (a j + 1)) ∧
      ∑ j : Fin t, (a j) ^ 2 = ((t * p : ℕ) : ℤ))
    {H : Matrix (Fin (t * p)) (Fin (t * p)) ℤ} (hH : IsHadamardMatrix (t * p) H)
    {RP CP RL CL : SignedPerm (t * p)}
    (hautP : IsSignedAutomorphism H RP CP) (hautL : IsSignedAutomorphism H RL CL)
    (hRP : RP ^ p = 1) (hCP : CP ^ p = 1) (hneP : RP ≠ 1 ∨ CP ≠ 1)
    (hRL : RL ^ ℓ = 1) (hCL : CL ^ ℓ = 1)
    (hnormR : RL * RP * RL⁻¹ = RP ^ m) (hnormC : CL * CP * CL⁻¹ = CP ^ m) :
    False := by
  rcases normalizer_multiplier_orbit_matrix_congruence hp hpOdd hℓ hℓOdd ht_pos ht_lt_p ht_lt_ℓ
      hm_pos hm_not0 hm_not1 hH hautP hautL hRP hCP hneP hRL hCL hnormR hnormC with
    ⟨A, hOddA, hAAt, hcongA⟩
  let i₀ : Fin t := ⟨0, ht_pos⟩
  apply hno_sum
  refine ⟨fun j => A i₀ j, fun j => hOddA i₀ j, fun j => hcongA i₀ j, ?_⟩
  have hdiag := congr_fun (congr_fun hAAt i₀) i₀
  simpa [Matrix.mul_apply, Matrix.one_apply, sq] using hdiag

/-- **Closed-Form `(2 * ℓ - 1) ^ 2 > t * p` Forbidden-Multiplier Theorem**:
whenever `t < ℓ` and `(2 * ℓ - 1) ^ 2 > t * p`, every integer `a ≡ ±1 (mod 2 * ℓ)` with
`a ^ 2 ≤ t * p` has `a ^ 2 = 1`, forcing `t = t * p`, contradiction. -/
theorem not_normalizer_multiplier_of_two_mul_sub_one_sq_gt
    {t p ℓ m : ℕ} (hp : Nat.Prime p) (hpOdd : Odd p)
    (hℓ : Nat.Prime ℓ) (hℓOdd : Odd ℓ)
    (ht_pos : 1 ≤ t) (ht_lt_p : t < p) (ht_lt_ℓ : t < ℓ)
    (hbound : t * p < (2 * ℓ - 1) ^ 2)
    (hm_pos : 1 ≤ m) (hm_not0 : ¬ p ∣ m) (hm_not1 : ¬ p ∣ (m - 1))
    {H : Matrix (Fin (t * p)) (Fin (t * p)) ℤ} (hH : IsHadamardMatrix (t * p) H)
    {RP CP RL CL : SignedPerm (t * p)}
    (hautP : IsSignedAutomorphism H RP CP) (hautL : IsSignedAutomorphism H RL CL)
    (hRP : RP ^ p = 1) (hCP : CP ^ p = 1) (hneP : RP ≠ 1 ∨ CP ≠ 1)
    (hRL : RL ^ ℓ = 1) (hCL : CL ^ ℓ = 1)
    (hnormR : RL * RP * RL⁻¹ = RP ^ m) (hnormC : CL * CP * CL⁻¹ = CP ^ m) :
    False := by
  refine not_normalizer_multiplier_of_no_congruent_odd_square_sum
    hp hpOdd hℓ hℓOdd ht_pos ht_lt_p ht_lt_ℓ hm_pos hm_not0 hm_not1 ?_
    hH hautP hautL hRP hCP hneP hRL hCL hnormR hnormC
  rintro ⟨a, _, hcong, hsum⟩
  have hsq_one : ∀ j : Fin t, (a j) ^ 2 = 1 := by
    intro j
    have hj_le : (a j) ^ 2 ≤ ((t * p : ℕ) : ℤ) := by
      rw [← hsum]
      have hsingle : ∑ k ∈ ({j} : Finset (Fin t)), (a k) ^ 2 ≤
          ∑ k : Fin t, (a k) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      simpa using hsingle
    have hlt_sq : (a j) ^ 2 < (2 * (ℓ : ℤ) - 1) ^ 2 := by
      have hbZ : ((t * p : ℕ) : ℤ) < (((2 * ℓ - 1) ^ 2 : ℕ) : ℤ) := by exact_mod_cast hbound
      have hℓ1 : 1 ≤ 2 * ℓ := by have := hℓ.pos; omega
      have hcast_sq : (((2 * ℓ - 1) ^ 2 : ℕ) : ℤ) = (2 * (ℓ : ℤ) - 1) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_sub hℓ1]; push_cast; rfl
      rw [hcast_sq] at hbZ
      exact lt_of_le_of_lt hj_le hbZ
    have hℓ_ge2 : (2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ.two_le
    rcases hcong j with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hz0 : z = 0 := by
        by_contra hzne
        have haj : a j = 2 * (ℓ : ℤ) * z + 1 := by linarith
        rw [haj] at hlt_sq
        rcases lt_or_gt_of_ne hzne with hneg | hpos
        · have hz1 : 1 ≤ -z := by omega
          have hlin : 2 * (ℓ : ℤ) - 1 ≤ -(2 * (ℓ : ℤ) * z + 1) := by
            have : 2 * (ℓ : ℤ) * 1 ≤ 2 * (ℓ : ℤ) * (-z) :=
              mul_le_mul_of_nonneg_left hz1 (by linarith)
            linarith
          nlinarith
        · have hz1 : 1 ≤ z := by omega
          have hlin : 2 * (ℓ : ℤ) - 1 ≤ 2 * (ℓ : ℤ) * z + 1 := by
            have : 2 * (ℓ : ℤ) * 1 ≤ 2 * (ℓ : ℤ) * z :=
              mul_le_mul_of_nonneg_left hz1 (by linarith)
            linarith
          nlinarith
      have : a j = 1 := by rw [hz0, mul_zero] at hz; linarith
      rw [this]; norm_num
    · have hz0 : z = 0 := by
        by_contra hzne
        have haj : a j = 2 * (ℓ : ℤ) * z - 1 := by linarith
        rw [haj] at hlt_sq
        rcases lt_or_gt_of_ne hzne with hneg | hpos
        · have hz1 : 1 ≤ -z := by omega
          have hlin : 2 * (ℓ : ℤ) - 1 ≤ -(2 * (ℓ : ℤ) * z - 1) := by
            have : 2 * (ℓ : ℤ) * 1 ≤ 2 * (ℓ : ℤ) * (-z) :=
              mul_le_mul_of_nonneg_left hz1 (by linarith)
            linarith
          nlinarith
        · have hz1 : 1 ≤ z := by omega
          have hlin : 2 * (ℓ : ℤ) - 1 ≤ 2 * (ℓ : ℤ) * z - 1 := by
            have : 2 * (ℓ : ℤ) * 1 ≤ 2 * (ℓ : ℤ) * z :=
              mul_le_mul_of_nonneg_left hz1 (by linarith)
            linarith
          nlinarith
      have : a j = -1 := by rw [hz0, mul_zero] at hz; linarith
      rw [this]; norm_num
  simp_rw [hsq_one] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have htp_eq : t = t * p := by exact_mod_cast hsum
  have hp2 : 2 ≤ p := hp.two_le
  have : t * 2 ≤ t * p := Nat.mul_le_mul_left t hp2
  omega

/-- **Unconditional `t`-Square Sylow-Normalizer Prime Obstruction Theorem**:
combining `p ∣ m` (incompatible with nontriviality of `(RP, CP)`), `p ∣ (m - 1)` (centralizer
obstruction `not_normalizer_centralizer_of_lt_prime`), and `¬ p ∣ m ∧ ¬ p ∣ (m - 1)` (nontrivial
multiplier obstruction `not_normalizer_multiplier_of_no_congruent_odd_square_sum`), for *every*
exponent `m : ℕ`, no nontrivial order-`ℓ` signed automorphism (`ℓ ≠ p` odd prime, `t < ℓ`) can
normalize a nontrivial order-`p` signed automorphism of `H` whenever no `t` odd squares with bases
`≡ ±1 (mod 2ℓ)` sum to `t * p` (ruling out `75` prime normalizer triples `(n, p, ℓ)` with `t < ℓ`
and `ℓ ∣ p - 1` in the catalogue of 3 December 2026). -/
theorem not_sylow_normalizer_prime_of_no_congruent_odd_square_sum
    {t p ℓ : ℕ} (m : ℕ) (hp : Nat.Prime p) (hpOdd : Odd p)
    (hℓ : Nat.Prime ℓ) (hℓOdd : Odd ℓ) (hℓ_ne_p : ℓ ≠ p)
    (ht_pos : 1 ≤ t) (ht_lt_p : t < p) (ht_lt_ℓ : t < ℓ)
    (hno_sum : ¬ ∃ a : Fin t → ℤ,
      (∀ j : Fin t, Odd (a j)) ∧
      (∀ j : Fin t, (2 * (ℓ : ℤ)) ∣ (a j - 1) ∨ (2 * (ℓ : ℤ)) ∣ (a j + 1)) ∧
      ∑ j : Fin t, (a j) ^ 2 = ((t * p : ℕ) : ℤ))
    {H : Matrix (Fin (t * p)) (Fin (t * p)) ℤ} (hH : IsHadamardMatrix (t * p) H)
    {RP CP RL CL : SignedPerm (t * p)}
    (hautP : IsSignedAutomorphism H RP CP) (hautL : IsSignedAutomorphism H RL CL)
    (hRP : RP ^ p = 1) (hCP : CP ^ p = 1) (hneP : RP ≠ 1 ∨ CP ≠ 1)
    (hRL : RL ^ ℓ = 1) (hCL : CL ^ ℓ = 1) (hneL : RL ≠ 1 ∨ CL ≠ 1)
    (hnormR : RL * RP * RL⁻¹ = RP ^ m) (hnormC : CL * CP * CL⁻¹ = CP ^ m) :
    False := by
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨k, rfl⟩
    have hRPm : RP ^ (p * k) = 1 := by rw [pow_mul, hRP, one_pow]
    have hCPm : CP ^ (p * k) = 1 := by rw [pow_mul, hCP, one_pow]
    rw [hRPm] at hnormR
    rw [hCPm] at hnormC
    have hRP1 : RP = 1 := by
      calc
        RP = RL⁻¹ * (RL * RP * RL⁻¹) * RL := by simp [mul_assoc]
        _ = RL⁻¹ * 1 * RL := by rw [hnormR]
        _ = 1 := by simp
    have hCP1 : CP = 1 := by
      calc
        CP = CL⁻¹ * (CL * CP * CL⁻¹) * CL := by simp [mul_assoc]
        _ = CL⁻¹ * 1 * CL := by rw [hnormC]
        _ = 1 := by simp
    rcases hneP with hR | hC
    · exact hR hRP1
    · exact hC hCP1
  · have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact False.elim (hpm (dvd_zero p))
      · exact hpos
    by_cases hpm1 : p ∣ (m - 1)
    · rcases hpm1 with ⟨k, hk⟩
      have hm_eq : m = p * k + 1 := by omega
      have hRPm : RP ^ m = RP := by
        rw [hm_eq, pow_add, pow_mul, hRP, one_pow, one_mul, pow_one]
      have hCPm : CP ^ m = CP := by
        rw [hm_eq, pow_add, pow_mul, hCP, one_pow, one_mul, pow_one]
      rw [hRPm] at hnormR
      rw [hCPm] at hnormC
      exact not_normalizer_centralizer_of_lt_prime hp hpOdd hℓ hℓOdd hℓ_ne_p
        ht_pos ht_lt_p ht_lt_ℓ hH hautP hautL hRP hCP hneP hRL hCL hneL hnormR hnormC
    · exact not_normalizer_multiplier_of_no_congruent_odd_square_sum
        hp hpOdd hℓ hℓOdd ht_pos ht_lt_p ht_lt_ℓ hm_pos hpm hpm1 hno_sum
        hH hautP hautL hRP hCP hneP hRL hCL hnormR hnormC

/-- **Unconditional Closed-Form `(2 * ℓ - 1) ^ 2 > t * p` Sylow-Normalizer Prime Obstruction**:
whenever `1 ≤ t < p`, `t < ℓ`, `ℓ ≠ p` are odd primes, and `t * p < (2 * ℓ - 1) ^ 2`, no
nontrivial order-`ℓ` signed automorphism `(RL, CL)` can normalize a nontrivial order-`p` signed
automorphism `(RP, CP)` for *any* exponent `m : ℕ` (ruling out `59` prime normalizer triples
`(n, p, ℓ)` with `t < ℓ` and `ℓ ∣ p - 1` in the catalogue of 3 December 2026). -/
theorem not_sylow_normalizer_prime_of_two_mul_sub_one_sq_gt
    {t p ℓ : ℕ} (m : ℕ) (hp : Nat.Prime p) (hpOdd : Odd p)
    (hℓ : Nat.Prime ℓ) (hℓOdd : Odd ℓ) (hℓ_ne_p : ℓ ≠ p)
    (ht_pos : 1 ≤ t) (ht_lt_p : t < p) (ht_lt_ℓ : t < ℓ)
    (hbound : t * p < (2 * ℓ - 1) ^ 2)
    {H : Matrix (Fin (t * p)) (Fin (t * p)) ℤ} (hH : IsHadamardMatrix (t * p) H)
    {RP CP RL CL : SignedPerm (t * p)}
    (hautP : IsSignedAutomorphism H RP CP) (hautL : IsSignedAutomorphism H RL CL)
    (hRP : RP ^ p = 1) (hCP : CP ^ p = 1) (hneP : RP ≠ 1 ∨ CP ≠ 1)
    (hRL : RL ^ ℓ = 1) (hCL : CL ^ ℓ = 1) (hneL : RL ≠ 1 ∨ CL ≠ 1)
    (hnormR : RL * RP * RL⁻¹ = RP ^ m) (hnormC : CL * CP * CL⁻¹ = CP ^ m) :
    False := by
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨k, rfl⟩
    have hRPm : RP ^ (p * k) = 1 := by rw [pow_mul, hRP, one_pow]
    have hCPm : CP ^ (p * k) = 1 := by rw [pow_mul, hCP, one_pow]
    rw [hRPm] at hnormR
    rw [hCPm] at hnormC
    have hRP1 : RP = 1 := by
      calc
        RP = RL⁻¹ * (RL * RP * RL⁻¹) * RL := by simp [mul_assoc]
        _ = RL⁻¹ * 1 * RL := by rw [hnormR]
        _ = 1 := by simp
    have hCP1 : CP = 1 := by
      calc
        CP = CL⁻¹ * (CL * CP * CL⁻¹) * CL := by simp [mul_assoc]
        _ = CL⁻¹ * 1 * CL := by rw [hnormC]
        _ = 1 := by simp
    rcases hneP with hR | hC
    · exact hR hRP1
    · exact hC hCP1
  · have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact False.elim (hpm (dvd_zero p))
      · exact hpos
    by_cases hpm1 : p ∣ (m - 1)
    · rcases hpm1 with ⟨k, hk⟩
      have hm_eq : m = p * k + 1 := by omega
      have hRPm : RP ^ m = RP := by
        rw [hm_eq, pow_add, pow_mul, hRP, one_pow, one_mul, pow_one]
      have hCPm : CP ^ m = CP := by
        rw [hm_eq, pow_add, pow_mul, hCP, one_pow, one_mul, pow_one]
      rw [hRPm] at hnormR
      rw [hCPm] at hnormC
      exact not_normalizer_centralizer_of_lt_prime hp hpOdd hℓ hℓOdd hℓ_ne_p
        ht_pos ht_lt_p ht_lt_ℓ hH hautP hautL hRP hCP hneP hRL hCL hneL hnormR hnormC
    · exact not_normalizer_multiplier_of_two_mul_sub_one_sq_gt
        hp hpOdd hℓ hℓOdd ht_pos ht_lt_p ht_lt_ℓ hbound hm_pos hpm hpm1
        hH hautP hautL hRP hCP hneP hRL hCL hnormR hnormC

/-- **Smallest Open Order `2676 = 12 × 223` Unconditional Forbidden Sylow-Normalizer Prime (`ℓ = 37`)**:
for any real Hadamard matrix `H` of order `2676` and *any* exponent `m : ℕ` (both centralizing and
non-centralizing, ruling out `C₂₂₃ × C₃₇` and every `C₂₂₃ ⋊ C₃₇`, so `37 ∤ |N_G(P₂₂₃)|`), no
nontrivial order-`37` signed automorphism can normalize a nontrivial order-`223` signed
automorphism (`12 < 37` and `73² = 5329 > 2676`). -/
theorem order2676_no_prime37_normalizer_of_prime223
    (m : ℕ)
    {H : Matrix (Fin 2676) (Fin 2676) ℤ} (hH : IsHadamardMatrix 2676 H)
    {RP CP RL CL : SignedPerm 2676}
    (hautP : IsSignedAutomorphism H RP CP) (hautL : IsSignedAutomorphism H RL CL)
    (hRP : RP ^ 223 = 1) (hCP : CP ^ 223 = 1) (hneP : RP ≠ 1 ∨ CP ≠ 1)
    (hRL : RL ^ 37 = 1) (hCL : CL ^ 37 = 1) (hneL : RL ≠ 1 ∨ CL ≠ 1)
    (hnormR : RL * RP * RL⁻¹ = RP ^ m) (hnormC : CL * CP * CL⁻¹ = CP ^ m) :
    False :=
  @not_sylow_normalizer_prime_of_two_mul_sub_one_sq_gt 12 223 37 m
    (by norm_num) ⟨111, by norm_num⟩ (by norm_num) ⟨18, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    H hH RP CP RL CL hautP hautL hRP hCP hneP hRL hCL hneL hnormR hnormC

/-- **Second Smallest Open Order `2876 = 4 × 719` Unconditional Forbidden Sylow-Normalizer Prime (`ℓ = 359`)**:
eliminates the sole odd prime divisor `359` of `719 - 1 = 2 × 359` from `|N_G(P₇₁₉)|` for all
`m : ℕ` (`4 < 359` and `717² = 514089 > 2876`). -/
theorem order2876_no_prime359_normalizer_of_prime719
    (m : ℕ)
    {H : Matrix (Fin 2876) (Fin 2876) ℤ} (hH : IsHadamardMatrix 2876 H)
    {RP CP RL CL : SignedPerm 2876}
    (hautP : IsSignedAutomorphism H RP CP) (hautL : IsSignedAutomorphism H RL CL)
    (hRP : RP ^ 719 = 1) (hCP : CP ^ 719 = 1) (hneP : RP ≠ 1 ∨ CP ≠ 1)
    (hRL : RL ^ 359 = 1) (hCL : CL ^ 359 = 1) (hneL : RL ≠ 1 ∨ CL ≠ 1)
    (hnormR : RL * RP * RL⁻¹ = RP ^ m) (hnormC : CL * CP * CL⁻¹ = CP ^ m) :
    False :=
  @not_sylow_normalizer_prime_of_two_mul_sub_one_sq_gt 4 719 359 m
    (by norm_num) ⟨359, by norm_num⟩ (by norm_num) ⟨179, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    H hH RP CP RL CL hautP hautL hRP hCP hneP hRL hCL hneL hnormR hnormC

/-- **Companion Open Order `4460 = 20 × 223` Unconditional Forbidden Sylow-Normalizer Prime (`ℓ = 37`)**:
for any real Hadamard matrix `H` of order `4460` and *any* exponent `m : ℕ`, no nontrivial
order-`37` signed automorphism can normalize a nontrivial order-`223` signed automorphism
(`20 < 37` and `73² = 5329 > 4460`). -/
theorem order4460_no_prime37_normalizer_of_prime223
    (m : ℕ)
    {H : Matrix (Fin 4460) (Fin 4460) ℤ} (hH : IsHadamardMatrix 4460 H)
    {RP CP RL CL : SignedPerm 4460}
    (hautP : IsSignedAutomorphism H RP CP) (hautL : IsSignedAutomorphism H RL CL)
    (hRP : RP ^ 223 = 1) (hCP : CP ^ 223 = 1) (hneP : RP ≠ 1 ∨ CP ≠ 1)
    (hRL : RL ^ 37 = 1) (hCL : CL ^ 37 = 1) (hneL : RL ≠ 1 ∨ CL ≠ 1)
    (hnormR : RL * RP * RL⁻¹ = RP ^ m) (hnormC : CL * CP * CL⁻¹ = CP ^ m) :
    False :=
  @not_sylow_normalizer_prime_of_two_mul_sub_one_sq_gt 20 223 37 m
    (by norm_num) ⟨111, by norm_num⟩ (by norm_num) ⟨18, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    H hH RP CP RL CL hautP hautL hRP hCP hneP hRL hCL hneL hnormR hnormC

/-- **Open Order `3788 = 4 × 947` Unconditional Exact 4-Square Forbidden Normalizer Prime (`ℓ = 11`)**:
here `(2 * 11 - 1)² = 441 < 3788` (so the closed-form bound does not apply), yet the only odd
squares `≤ 3788` with base `≡ ±1 (mod 22)` are `{1, 441, 529, 1849, 2025}`, no four of which sum
to `3788`, ruling out `11 ∣ |N_G(P₉₄₇)|` unconditionally for all `m : ℕ`. -/
theorem order3788_no_prime11_normalizer_of_prime947
    (m : ℕ)
    {H : Matrix (Fin 3788) (Fin 3788) ℤ} (hH : IsHadamardMatrix 3788 H)
    {RP CP RL CL : SignedPerm 3788}
    (hautP : IsSignedAutomorphism H RP CP) (hautL : IsSignedAutomorphism H RL CL)
    (hRP : RP ^ 947 = 1) (hCP : CP ^ 947 = 1) (hneP : RP ≠ 1 ∨ CP ≠ 1)
    (hRL : RL ^ 11 = 1) (hCL : CL ^ 11 = 1) (hneL : RL ≠ 1 ∨ CL ≠ 1)
    (hnormR : RL * RP * RL⁻¹ = RP ^ m) (hnormC : CL * CP * CL⁻¹ = CP ^ m) :
    False := by
  refine @not_sylow_normalizer_prime_of_no_congruent_odd_square_sum 4 947 11 m
    (by norm_num) ⟨473, by norm_num⟩ (by norm_num) ⟨5, by norm_num⟩ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
    H hH RP CP RL CL hautP hautL hRP hCP hneP hRL hCL hneL hnormR hnormC
  rintro ⟨a, _, hcong, hsum⟩
  have hcand : ∀ j : Fin 4,
      (a j) ^ 2 ∈ ({1, 441, 529, 1849, 2025} : Finset ℤ) := by
    intro j
    have hj_le : (a j) ^ 2 ≤ 3788 := by
      have hsingle : ∑ k ∈ ({j} : Finset (Fin 4)), (a k) ^ 2 ≤ ∑ k : Fin 4, (a k) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      rw [hsum] at hsingle
      simpa using hsingle
    rcases hcong j with ⟨z, hz⟩ | ⟨z, hz⟩
    · norm_num at hz
      have haj : a j = 22 * z + 1 := by linarith
      rw [haj] at hj_le ⊢
      have hlow : -2 ≤ z := by
        by_contra h
        have : z ≤ -3 := by omega
        nlinarith
      have hhigh : z ≤ 2 := by
        by_contra h
        have : 3 ≤ z := by omega
        nlinarith
      have hz_range : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
      rcases hz_range with rfl | rfl | rfl | rfl | rfl <;> decide
    · norm_num at hz
      have haj : a j = 22 * z - 1 := by linarith
      rw [haj] at hj_le ⊢
      have hlow : -2 ≤ z := by
        by_contra h
        have : z ≤ -3 := by omega
        nlinarith
      have hhigh : z ≤ 2 := by
        by_contra h
        have : 3 ≤ z := by omega
        nlinarith
      have hz_range : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
      rcases hz_range with rfl | rfl | rfl | rfl | rfl <;> decide
  have hno4 : ∀ s₀ ∈ ({1, 441, 529, 1849, 2025} : Finset ℤ),
      ∀ s₁ ∈ ({1, 441, 529, 1849, 2025} : Finset ℤ),
      ∀ s₂ ∈ ({1, 441, 529, 1849, 2025} : Finset ℤ),
      ∀ s₃ ∈ ({1, 441, 529, 1849, 2025} : Finset ℤ),
      s₀ + s₁ + s₂ + s₃ ≠ 3788 := by decide
  have hexpand : ∑ j : Fin 4, (a j) ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2 := by
    rw [Fin.sum_univ_four]
  rw [hexpand] at hsum
  exact hno4 _ (hcand 0) _ (hcand 1) _ (hcand 2) _ (hcand 3) (by simpa using hsum)

/-- **Open Order `5308 = 4 × 1327` (`1327 ≡ 7 (mod 12)`) Unconditional Exact 4-Square Forbidden
Normalizer Theorem (`ℓ = 13` and `ℓ = 17`)**: eliminates both odd prime divisors `> 3` of
`1327 - 1 = 1326` from `|N_G(P₁₃₂₇)|` unconditionally for all `m : ℕ` (both centralizing and
non-centralizing), even though `25² = 625 < 5308` and `33² = 1089 < 5308`. -/
theorem order5308_no_prime13_or_17_normalizer_of_prime1327
    {ℓ : ℕ} (m : ℕ) (hℓ_choice : ℓ = 13 ∨ ℓ = 17)
    {H : Matrix (Fin 5308) (Fin 5308) ℤ} (hH : IsHadamardMatrix 5308 H)
    {RP CP RL CL : SignedPerm 5308}
    (hautP : IsSignedAutomorphism H RP CP) (hautL : IsSignedAutomorphism H RL CL)
    (hRP : RP ^ 1327 = 1) (hCP : CP ^ 1327 = 1) (hneP : RP ≠ 1 ∨ CP ≠ 1)
    (hRL : RL ^ ℓ = 1) (hCL : CL ^ ℓ = 1) (hneL : RL ≠ 1 ∨ CL ≠ 1)
    (hnormR : RL * RP * RL⁻¹ = RP ^ m) (hnormC : CL * CP * CL⁻¹ = CP ^ m) :
    False := by
  rcases hℓ_choice with rfl | rfl
  · refine @not_sylow_normalizer_prime_of_no_congruent_odd_square_sum 4 1327 13 m
      (by norm_num) ⟨663, by norm_num⟩ (by norm_num) ⟨6, by norm_num⟩ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
      H hH RP CP RL CL hautP hautL hRP hCP hneP hRL hCL hneL hnormR hnormC
    rintro ⟨a, _, hcong, hsum⟩
    have hcand : ∀ j : Fin 4,
        (a j) ^ 2 ∈ ({1, 625, 729, 2601, 2809} : Finset ℤ) := by
      intro j
      have hj_le : (a j) ^ 2 ≤ 5308 := by
        have hsingle : ∑ k ∈ ({j} : Finset (Fin 4)), (a k) ^ 2 ≤ ∑ k : Fin 4, (a k) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        rw [hsum] at hsingle
        simpa using hsingle
      rcases hcong j with ⟨z, hz⟩ | ⟨z, hz⟩
      · norm_num at hz
        have haj : a j = 26 * z + 1 := by linarith
        rw [haj] at hj_le ⊢
        have hlow : -2 ≤ z := by
          by_contra h
          have : z ≤ -3 := by omega
          nlinarith
        have hhigh : z ≤ 2 := by
          by_contra h
          have : 3 ≤ z := by omega
          nlinarith
        have hz_range : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
        rcases hz_range with rfl | rfl | rfl | rfl | rfl <;> decide
      · norm_num at hz
        have haj : a j = 26 * z - 1 := by linarith
        rw [haj] at hj_le ⊢
        have hlow : -2 ≤ z := by
          by_contra h
          have : z ≤ -3 := by omega
          nlinarith
        have hhigh : z ≤ 2 := by
          by_contra h
          have : 3 ≤ z := by omega
          nlinarith
        have hz_range : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
        rcases hz_range with rfl | rfl | rfl | rfl | rfl <;> decide
    have hno4 : ∀ s₀ ∈ ({1, 625, 729, 2601, 2809} : Finset ℤ),
        ∀ s₁ ∈ ({1, 625, 729, 2601, 2809} : Finset ℤ),
        ∀ s₂ ∈ ({1, 625, 729, 2601, 2809} : Finset ℤ),
        ∀ s₃ ∈ ({1, 625, 729, 2601, 2809} : Finset ℤ),
        s₀ + s₁ + s₂ + s₃ ≠ 5308 := by decide
    have hexpand : ∑ j : Fin 4, (a j) ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2 := by
      rw [Fin.sum_univ_four]
    rw [hexpand] at hsum
    exact hno4 _ (hcand 0) _ (hcand 1) _ (hcand 2) _ (hcand 3) (by simpa using hsum)
  · refine @not_sylow_normalizer_prime_of_no_congruent_odd_square_sum 4 1327 17 m
      (by norm_num) ⟨663, by norm_num⟩ (by norm_num) ⟨8, by norm_num⟩ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_
      H hH RP CP RL CL hautP hautL hRP hCP hneP hRL hCL hneL hnormR hnormC
    rintro ⟨a, _, hcong, hsum⟩
    have hcand : ∀ j : Fin 4,
        (a j) ^ 2 ∈ ({1, 1089, 1225, 4489, 4761} : Finset ℤ) := by
      intro j
      have hj_le : (a j) ^ 2 ≤ 5308 := by
        have hsingle : ∑ k ∈ ({j} : Finset (Fin 4)), (a k) ^ 2 ≤ ∑ k : Fin 4, (a k) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        rw [hsum] at hsingle
        simpa using hsingle
      rcases hcong j with ⟨z, hz⟩ | ⟨z, hz⟩
      · norm_num at hz
        have haj : a j = 34 * z + 1 := by linarith
        rw [haj] at hj_le ⊢
        have hlow : -2 ≤ z := by
          by_contra h
          have : z ≤ -3 := by omega
          nlinarith
        have hhigh : z ≤ 2 := by
          by_contra h
          have : 3 ≤ z := by omega
          nlinarith
        have hz_range : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
        rcases hz_range with rfl | rfl | rfl | rfl | rfl <;> decide
      · norm_num at hz
        have haj : a j = 34 * z - 1 := by linarith
        rw [haj] at hj_le ⊢
        have hlow : -2 ≤ z := by
          by_contra h
          have : z ≤ -3 := by omega
          nlinarith
        have hhigh : z ≤ 2 := by
          by_contra h
          have : 3 ≤ z := by omega
          nlinarith
        have hz_range : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
        rcases hz_range with rfl | rfl | rfl | rfl | rfl <;> decide
    have hno4 : ∀ s₀ ∈ ({1, 1089, 1225, 4489, 4761} : Finset ℤ),
        ∀ s₁ ∈ ({1, 1089, 1225, 4489, 4761} : Finset ℤ),
        ∀ s₂ ∈ ({1, 1089, 1225, 4489, 4761} : Finset ℤ),
        ∀ s₃ ∈ ({1, 1089, 1225, 4489, 4761} : Finset ℤ),
        s₀ + s₁ + s₂ + s₃ ≠ 5308 := by decide
    have hexpand : ∑ j : Fin 4, (a j) ^ 2 = (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 + (a 3) ^ 2 := by
      rw [Fin.sum_univ_four]
    rw [hexpand] at hsum
    exact hno4 _ (hcand 0) _ (hcand 1) _ (hcand 2) _ (hcand 3) (by simpa using hsum)

/-! ## Four-by-four odd-frame stabilizer bound (`p ≡ 11 (mod 12)`) and order-`44` sharpness -/

/-- A `4 × 4` integer matrix `A` is an odd frame of scale `4 * p` when every entry is odd and
`A * Aᵀ = (4 * p) • I_4`. -/
def IsFourOddFrame (p : ℕ) (A : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  (∀ i j : Fin 4, Odd (A i j)) ∧
  A * A.transpose = ((4 * p : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)

lemma IsFourOddFrame.entry_ne_zero {p : ℕ} {A : Matrix (Fin 4) (Fin 4) ℤ}
    (hA : IsFourOddFrame p A) (i j : Fin 4) : A i j ≠ 0 := by
  rcases hA.1 i j with ⟨k, hk⟩
  omega

lemma IsFourOddFrame.transpose_mul_self {p : ℕ} (hp : 0 < p) {A : Matrix (Fin 4) (Fin 4) ℤ}
    (hA : IsFourOddFrame p A) :
    A.transpose * A = ((4 * p : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  let AQ : Matrix (Fin 4) (Fin 4) ℚ := A.map (Int.castRingHom ℚ)
  have hpQ : ((4 * p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : AQ * (((4 * p : ℕ) : ℚ)⁻¹ • AQ.transpose) = 1 := by
    rw [Matrix.mul_smul]
    have hcast : AQ * AQ.transpose = ((4 * p : ℕ) : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
      ext i j
      have hij : ((A * A.transpose) i j : ℚ) =
          ((((4 * p : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) i j : ℚ) := by
        exact_mod_cast congr_fun (congr_fun hA.2 i) j
      simpa [AQ, Matrix.mul_apply, Matrix.one_apply] using hij
    rw [hcast, smul_smul, inv_mul_cancel₀ hpQ, one_smul]
  have hcomm : (((4 * p : ℕ) : ℚ)⁻¹ • AQ.transpose) * AQ = 1 := mul_eq_one_comm.mp hmul
  rw [Matrix.smul_mul] at hcomm
  have hAQ : AQ.transpose * AQ = ((4 * p : ℕ) : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    calc
      AQ.transpose * AQ = ((4 * p : ℕ) : ℚ) • (((4 * p : ℕ) : ℚ)⁻¹ • (AQ.transpose * AQ)) := by
        rw [smul_smul, mul_inv_cancel₀ hpQ, one_smul]
      _ = ((4 * p : ℕ) : ℚ) • 1 := by rw [hcomm]
  ext i j
  have hij := congr_fun (congr_fun hAQ i) j
  have hij' : (((A.transpose * A) i j : ℤ) : ℚ) =
      ((((4 * p : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) i j : ℚ) := by
    simpa [AQ, Matrix.mul_apply, Matrix.one_apply] using hij
  exact_mod_cast hij'

lemma IsFourOddFrame.mul_diag_right {p : ℕ} {A : Matrix (Fin 4) (Fin 4) ℤ}
    (hA : IsFourOddFrame p A) (s : Fin 4 → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    IsFourOddFrame p (A * (SignedPerm.diag s hs).toMatrix) := by
  let d := SignedPerm.diag s hs
  refine ⟨?_, ?_⟩
  · intro i j
    have hentry : (A * d.toMatrix) i j = A i j * s j := by
      simp only [d, SignedPerm.diag, SignedPerm.toMatrix, Matrix.mul_apply, Equiv.Perm.one_def,
        Equiv.refl_symm, Equiv.coe_refl, id_eq]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hentry]
    rcases hA.1 i j with ⟨k, hk⟩
    rcases hs j with hs1 | hsm1
    · rw [hs1, mul_one, hk]; exact ⟨k, rfl⟩
    · rw [hsm1, hk]; exact ⟨-k - 1, by ring⟩
  · rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A d.toMatrix d.toMatrix.transpose,
      d.toMatrix_mul_transpose, Matrix.mul_one, hA.2]

lemma IsFourOddFrame.mul_ofPerm_left {p : ℕ} {A : Matrix (Fin 4) (Fin 4) ℤ}
    (hA : IsFourOddFrame p A) (σ : Equiv.Perm (Fin 4)) :
    IsFourOddFrame p ((SignedPerm.ofPerm σ).toMatrix * A) := by
  let W := SignedPerm.ofPerm σ
  refine ⟨?_, ?_⟩
  · intro i j
    have hentry : (W.toMatrix * A) i j = A (σ.symm i) j := by
      simp only [W, SignedPerm.ofPerm, SignedPerm.toMatrix, Matrix.mul_apply]
      rw [Finset.sum_eq_single (σ.symm i)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hentry]
    exact hA.1 (σ.symm i) j
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A A.transpose W.toMatrix.transpose,
      hA.2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, W.toMatrix_mul_transpose]

/-- Every fixed-point-free permutation in `Sym(Fin 4)` (a `4`-cycle or double transposition) has
fourth power equal to `1`. -/
lemma perm_fin4_derangement_pow_four :
    ∀ σ : Equiv.Perm (Fin 4), (∀ i : Fin 4, σ i ≠ i) → σ ^ 4 = 1 := by
  decide

/-- Exhaustive cycle-type classification of every non-identity permutation in `Sym(Fin 4)` into a
4-cycle, double transposition, 3-cycle, or single transposition. -/
lemma perm_fin4_cycle_classification :
    ∀ σ : Equiv.Perm (Fin 4), σ ≠ 1 →
      (∃ j₀ : Fin 4,
        ({j₀, σ j₀, σ (σ j₀), σ (σ (σ j₀))} : Finset (Fin 4)).card = 4) ∨
      (∃ j₀ j₁ j₂ j₃ : Fin 4,
        ({j₀, j₁, j₂, j₃} : Finset (Fin 4)).card = 4 ∧ σ j₀ = j₁ ∧ σ j₂ = j₃) ∨
      (∃ j₀ j₁ j₂ j₃ : Fin 4,
        ({j₀, j₁, j₂, j₃} : Finset (Fin 4)).card = 4 ∧ σ j₀ = j₀ ∧ σ j₁ = j₂ ∧ σ j₂ = j₃) ∨
      (∃ j₀ j₁ j₂ j₃ : Fin 4,
        ({j₀, j₁, j₂, j₃} : Finset (Fin 4)).card = 4 ∧
          σ j₀ = j₁ ∧ σ j₁ = j₀ ∧ σ j₂ = j₂ ∧ σ j₃ = j₃) := by
  decide

lemma perm_fin4_involution_fixing_zero :
    ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ * σ = 1 →
      σ = 1 ∨
      ∃ i₁ i₂ i₃ : Fin 4,
        ({0, i₁, i₂, i₃} : Finset (Fin 4)).card = 4 ∧
          σ i₁ = i₁ ∧ σ i₂ = i₃ ∧ σ i₃ = i₂ := by
  decide

lemma sum_fin4_of_card_four {f : Fin 4 → ℤ} {a b c d : Fin 4}
    (hcard : ({a, b, c, d} : Finset (Fin 4)).card = 4) :
    ∑ x : Fin 4, f x = f a + f b + f c + f d := by
  have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using hcard
  rw [← huniv]
  have ha : a ∉ ({b, c, d} : Finset (Fin 4)) := by
    intro hmem
    have hle : ({a, b, c, d} : Finset (Fin 4)).card ≤ 3 := by
      have heq : ({a, b, c, d} : Finset (Fin 4)) = {b, c, d} := Finset.insert_eq_of_mem hmem
      rw [heq]
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    omega
  have hbcd : ({b, c, d} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem ha] at hcard
    omega
  have hb : b ∉ ({c, d} : Finset (Fin 4)) := by
    intro hmem
    have heq : ({b, c, d} : Finset (Fin 4)) = {c, d} := Finset.insert_eq_of_mem hmem
    rw [heq] at hbcd
    have hle : ({c, d} : Finset (Fin 4)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    omega
  have hcd : ({c, d} : Finset (Fin 4)).card = 2 := by
    rw [Finset.card_insert_of_notMem hb] at hbcd
    omega
  have hc : c ∉ ({d} : Finset (Fin 4)) := by
    intro hmem
    have heq : ({c, d} : Finset (Fin 4)) = {d} := Finset.insert_eq_of_mem hmem
    rw [heq] at hcd
    simp at hcd
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_singleton]
  ring

lemma not_int_sq_eq_mod4_three {p : ℕ} (hp4 : p % 4 = 3) (z : ℤ) :
    z ^ 2 ≠ (p : ℤ) := by
  intro heq
  have hmodP : (p : ℤ) % 4 = 3 := by exact_mod_cast hp4
  have hmodZ : (z ^ 2) % 4 = 0 ∨ (z ^ 2) % 4 = 1 := by
    have hr : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    have hsq : (z ^ 2) % 4 = ((z % 4) * (z % 4)) % 4 := by
      rw [sq, Int.mul_emod]
    rw [hsq]
    rcases hr with h | h | h | h <;> · rw [h]; norm_num
  rw [heq, hmodP] at hmodZ
  rcases hmodZ with h | h <;> omega

/-- **Free Action on Signed Row Zero (`p ≡ 11 (mod 12)`)**:
if `p % 12 = 11` and `A` is a `4 × 4` odd frame of scale `4 * p`, any two-sided signed-permutation
stabilizer element `(U, V)` (`U.toMatrix * A = A * V.toMatrix`) fixing row `0` with sign `+1`
must be trivial (`U = 1 ∧ V = 1`). -/
theorem fourOddFrame_stabilizer_trivial_of_fixes_row_zero
    {p : ℕ} (hp12 : p % 12 = 11) {A : Matrix (Fin 4) (Fin 4) ℤ} (hA : IsFourOddFrame p A)
    {U V : SignedPerm 4} (hstab : U.toMatrix * A = A * V.toMatrix)
    (hU_perm0 : U.perm 0 = 0) (hU_sign0 : U.sign 0 = 1) :
    U = 1 ∧ V = 1 := by
  have hp_pos : 0 < p := by omega
  have hp4 : p % 4 = 3 := by omega
  have hp3 : p % 3 = 2 := by omega
  -- Normalize row 0 of A to strictly positive odd integers by a column diagonal sign matrix dC
  let sC : Fin 4 → ℤ := fun j => if 0 < A 0 j then 1 else -1
  have hsC : ∀ j : Fin 4, sC j = 1 ∨ sC j = -1 := by
    intro j
    by_cases h : 0 < A 0 j <;> simp [sC, h]
  let dC := SignedPerm.diag sC hsC
  have hdC_sq : dC * dC = 1 := by
    have := mul_inv_cancel dC; rwa [SignedPerm.diag_inv] at this
  have hdCm : dC.toMatrix * dC.toMatrix = 1 := by
    rw [← SignedPerm.toMatrix_mul, hdC_sq, SignedPerm.toMatrix_one]
  let A' := A * dC.toMatrix
  have hA' : IsFourOddFrame p A' := hA.mul_diag_right sC hsC
  let V' := dC * V * dC
  have hstab' : U.toMatrix * A' = A' * V'.toMatrix := by
    simp only [A', V', SignedPerm.toMatrix_mul]
    calc
      U.toMatrix * (A * dC.toMatrix) = (U.toMatrix * A) * dC.toMatrix := by rw [← Matrix.mul_assoc]
      _ = (A * V.toMatrix) * dC.toMatrix := by rw [hstab]
      _ = A * (dC.toMatrix * dC.toMatrix) * V.toMatrix * dC.toMatrix := by
          rw [hdCm, Matrix.mul_one]
      _ = (A * dC.toMatrix) * (dC.toMatrix * V.toMatrix * dC.toMatrix) := by
          simp only [Matrix.mul_assoc]
  have hA'0_pos : ∀ j : Fin 4, 0 < A' 0 j := by
    intro j
    have hentry : A' 0 j = A 0 j * sC j := by
      simp only [A', dC, SignedPerm.diag, SignedPerm.toMatrix, Matrix.mul_apply,
        Equiv.Perm.one_def, Equiv.refl_symm, Equiv.coe_refl, id_eq]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hentry]
    dsimp [sC]
    split_ifs with hpos
    · linarith
    · have hne := hA.entry_ne_zero 0 j
      omega
  -- Compare row 0 of U.toMatrix * A' = A' * V'.toMatrix at column V'.perm j
  have hU_symm0 : U.perm.symm 0 = 0 := by
    have := congr_arg U.perm.symm hU_perm0
    simpa using this.symm
  have hrow0_eq : ∀ j : Fin 4, A' 0 j = A' 0 (V'.perm j) * V'.sign (V'.perm j) := by
    intro j
    have hj := congr_fun (congr_fun hstab' 0) j
    have hL : (U.toMatrix * A') 0 j = A' 0 j := by
      simp only [SignedPerm.toMatrix, Matrix.mul_apply, hU_symm0, hU_sign0]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hR : (A' * V'.toMatrix) 0 j = A' 0 (V'.perm j) * V'.sign (V'.perm j) := by
      simp only [SignedPerm.toMatrix, Matrix.mul_apply]
      rw [Finset.sum_eq_single (V'.perm j)]
      · simp
      · intro k _ hk
        have hk' : j ≠ V'.perm.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
        simp [hk']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hL, hR] at hj
    exact hj
  have hV'_sign_one : ∀ k : Fin 4, V'.sign k = 1 := by
    intro k
    let j := V'.perm.symm k
    have hj := hrow0_eq j
    simp only [j, Equiv.apply_symm_apply] at hj
    have hp1 := hA'0_pos (V'.perm.symm k)
    have hp2 := hA'0_pos k
    rcases V'.sign_pm k with hs1 | hsm1
    · exact hs1
    · rw [hsm1] at hj
      linarith
  have hV'_ofPerm : V' = SignedPerm.ofPerm V'.perm := by
    ext k
    · rfl
    · simp [SignedPerm.ofPerm, hV'_sign_one k]
  let σV := V'.perm
  have hA'0_inv : ∀ j : Fin 4, A' 0 (σV j) = A' 0 j := by
    intro j
    have hj := hrow0_eq j
    rw [hV'_sign_one (V'.perm j), mul_one] at hj
    exact hj.symm
  have hrow0_norm : ∑ j : Fin 4, (A' 0 j) ^ 2 = 4 * (p : ℤ) := by
    have h := congr_fun (congr_fun hA'.2 0) 0
    simpa [Matrix.mul_apply, Matrix.one_apply, sq] using h
  -- Prove σV = 1 by ruling out all four non-identity cycle types of Sym(Fin 4)
  have hσV_one : σV = 1 := by
    by_contra hσV_ne
    rcases perm_fin4_cycle_classification σV hσV_ne with
      ⟨j₀, h4cyc⟩ | ⟨j₀, j₁, j₂, j₃, h22, hj₀₁, hj₂₃⟩ |
      ⟨j₀, j₁, j₂, j₃, h13, _, hj₁₂, hj₂₃⟩ |
      ⟨j₀, j₁, j₂, j₃, h112, hj₀₁, hj₁₀, hj₂₂, hj₃₃⟩
    · -- Case 1: 4-cycle => 4 * a^2 = 4 * p => a^2 = p, impossible mod 4
      have hsum4 := sum_fin4_of_card_four (f := fun j => (A' 0 j) ^ 2) h4cyc
      have h1 : A' 0 (σV j₀) = A' 0 j₀ := hA'0_inv j₀
      have h2 : A' 0 (σV (σV j₀)) = A' 0 j₀ := (hA'0_inv (σV j₀)).trans h1
      have h3 : A' 0 (σV (σV (σV j₀))) = A' 0 j₀ := (hA'0_inv (σV (σV j₀))).trans h2
      rw [hrow0_norm, h1, h2, h3] at hsum4
      have hsq : (A' 0 j₀) ^ 2 = (p : ℤ) := by linarith
      exact not_int_sq_eq_mod4_three hp4 (A' 0 j₀) hsq
    · -- Case 2: double transposition => a^2 + b^2 = 2 * p, impossible mod 8
      have hsum4 := sum_fin4_of_card_four (f := fun j => (A' 0 j) ^ 2) h22
      have h1 : A' 0 j₁ = A' 0 j₀ := by rw [← hj₀₁]; exact hA'0_inv j₀
      have h2 : A' 0 j₃ = A' 0 j₂ := by rw [← hj₂₃]; exact hA'0_inv j₂
      rw [hrow0_norm, h1, h2] at hsum4
      have h2p : (A' 0 j₀) ^ 2 + (A' 0 j₂) ^ 2 = 2 * (p : ℤ) := by linarith
      rcases eight_dvd_odd_sq_sub_one (hA'.1 0 j₀) with ⟨u₁, hu₁⟩
      rcases eight_dvd_odd_sq_sub_one (hA'.1 0 j₂) with ⟨u₂, hu₂⟩
      have hp_mod : (p : ℤ) % 4 = 3 := by exact_mod_cast hp4
      have hp_div := Int.emod_def (p : ℤ) 4
      omega
    · -- Case 3: 3-cycle => a^2 + 3 * b^2 = 4 * p, impossible mod 3
      have hsum4 := sum_fin4_of_card_four (f := fun j => (A' 0 j) ^ 2) h13
      have h1 : A' 0 j₂ = A' 0 j₁ := by rw [← hj₁₂]; exact hA'0_inv j₁
      have h2 : A' 0 j₃ = A' 0 j₁ := by rw [← hj₂₃]; exact (hA'0_inv j₂).trans h1
      rw [hrow0_norm, h1, h2] at hsum4
      have hp_mod3 : (p : ℤ) % 3 = 2 := by exact_mod_cast hp3
      let a := A' 0 j₀
      have ha_mod3 : (a ^ 2) % 3 = 0 ∨ (a ^ 2) % 3 = 1 := by
        have hr : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        have hsq : (a ^ 2) % 3 = ((a % 3) * (a % 3)) % 3 := by rw [sq, Int.mul_emod]
        rw [hsq]
        rcases hr with h | h | h <;> · rw [h]; norm_num
      have hlhs_mod3 : ((A' 0 j₀) ^ 2 + 3 * (A' 0 j₁) ^ 2) % 3 = (a ^ 2) % 3 := by
        dsimp [a]; omega
      have hrhs_mod3 : (4 * (p : ℤ)) % 3 = 2 := by omega
      have hsum4' : 4 * (p : ℤ) = (A' 0 j₀) ^ 2 + 3 * (A' 0 j₁) ^ 2 := by linarith
      rw [hsum4', hlhs_mod3] at hrhs_mod3
      rcases ha_mod3 with h | h <;> omega
    · -- Case 4: single transposition (j₀ ↔ j₁) fixing j₂, j₃ => (x - y)^2 = 4 * p => z^2 = p
      have hσV_sq : σV * σV = 1 := by
        have h4 : ∀ x : Fin 4, x ∈ ({j₀, j₁, j₂, j₃} : Finset (Fin 4)) := by
          have huniv : ({j₀, j₁, j₂, j₃} : Finset (Fin 4)) = Finset.univ := by
            apply Finset.eq_univ_of_card
            simpa using h112
          intro x; rw [huniv]; exact Finset.mem_univ x
        apply Equiv.ext; intro x
        have hx := h4 x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [Equiv.Perm.mul_apply, hj₀₁, hj₁₀, hj₂₂, hj₃₃]
      have hV'_sq : V' * V' = 1 := by
        rw [hV'_ofPerm, ← ofPerm_mul, hσV_sq, SignedPerm.ofPerm_one]
      have hU_sq : U * U = 1 := by
        have hmat_eq : (U * U).toMatrix * A' = A' := by
          calc
            (U * U).toMatrix * A' = U.toMatrix * (U.toMatrix * A') := by
              rw [SignedPerm.toMatrix_mul, Matrix.mul_assoc]
            _ = U.toMatrix * (A' * V'.toMatrix) := by rw [hstab']
            _ = (U.toMatrix * A') * V'.toMatrix := by rw [← Matrix.mul_assoc]
            _ = A' * (V' * V').toMatrix := by
              rw [hstab', Matrix.mul_assoc, ← SignedPerm.toMatrix_mul]
            _ = A' := by rw [hV'_sq, SignedPerm.toMatrix_one, Matrix.mul_one]
        have hmul : (U * U).toMatrix * (A' * A'.transpose) = A' * A'.transpose := by
          rw [← Matrix.mul_assoc, hmat_eq]
        rw [hA'.2, Matrix.mul_smul, Matrix.mul_one] at hmul
        have hU2_mat : (U * U).toMatrix = 1 := by
          ext i j
          have hij := congr_fun (congr_fun hmul i) j
          simp only [Matrix.smul_apply, smul_eq_mul] at hij
          have h4pZ : ((4 * p : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_left_cancel₀ h4pZ hij
        exact SignedPerm.toMatrix_injective (hU2_mat.trans SignedPerm.toMatrix_one.symm)
      have hUp_sq : U.perm * U.perm = 1 := by
        simpa using congr_arg SignedPerm.perm hU_sq
      -- Pointwise entry identity from U.toMatrix * A' = A' * (ofPerm σV).toMatrix:
      -- At (U.perm i, j), U.sign (U.perm i) * A' i j = A' (U.perm i) (σV j)!
      have hentry_eq : ∀ i j : Fin 4,
          U.sign (U.perm i) * A' i j = A' (U.perm i) (σV j) := by
        intro i j
        rw [hV'_ofPerm] at hstab'
        have hij := congr_fun (congr_fun hstab' (U.perm i)) j
        have hL : (U.toMatrix * A') (U.perm i) j = U.sign (U.perm i) * A' i j := by
          simp only [SignedPerm.toMatrix, Matrix.mul_apply, Equiv.symm_apply_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hR : (A' * (SignedPerm.ofPerm σV).toMatrix) (U.perm i) j =
            A' (U.perm i) (σV j) := by
          simp only [SignedPerm.toMatrix, SignedPerm.ofPerm, Matrix.mul_apply]
          rw [Finset.sum_eq_single (σV j)]
          · simp
          · intro k _ hk
            have hk' : j ≠ σV.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
            simp [hk']
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hL, hR] at hij
        exact hij
      -- For any fixed row i of U.perm, U.sign i = 1 (using fixed column j₂) and A' i j₀ = A' i j₁!
      have hfixed_row_eq : ∀ i : Fin 4, U.perm i = i → A' i j₀ = A' i j₁ := by
        intro i hi
        have hsign_i : U.sign i = 1 := by
          have h := hentry_eq i j₂
          rw [hi, hj₂₂] at h
          have hne0 := hA'.entry_ne_zero i j₂
          rcases U.sign_pm i with hs1 | hsm1
          · exact hs1
          · rw [hsm1] at h; omega
        have h01 := hentry_eq i j₀
        rw [hi, hsign_i, one_mul, hj₀₁] at h01
        exact h01
      -- Column orthogonality of j₀ ≠ j₁ in A'ᵀ * A' = (4 * p) • 1 gives ∑ i, (A' i j₀ - A' i j₁)^2 = 8 * p
      have hj₀_ne_j₁ : j₀ ≠ j₁ := by
        intro heq
        subst heq
        have hle : ({j₀, j₀, j₂, j₃} : Finset (Fin 4)).card ≤ 3 := by
          rw [Finset.insert_idem]
          exact le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
        omega
      have hcol_frame := hA'.transpose_mul_self hp_pos
      have hcol0 : ∑ i : Fin 4, (A' i j₀) ^ 2 = 4 * (p : ℤ) := by
        have h := congr_fun (congr_fun hcol_frame j₀) j₀
        simpa [Matrix.mul_apply, Matrix.one_apply, sq] using h
      have hcol1 : ∑ i : Fin 4, (A' i j₁) ^ 2 = 4 * (p : ℤ) := by
        have h := congr_fun (congr_fun hcol_frame j₁) j₁
        simpa [Matrix.mul_apply, Matrix.one_apply, sq] using h
      have hcol01 : ∑ i : Fin 4, A' i j₀ * A' i j₁ = 0 := by
        have h := congr_fun (congr_fun hcol_frame j₀) j₁
        simpa [Matrix.mul_apply, Matrix.one_apply, hj₀_ne_j₁] using h
      have hdiff_sum : ∑ i : Fin 4, (A' i j₀ - A' i j₁) ^ 2 = 8 * (p : ℤ) := by
        have hpt : ∀ i : Fin 4,
            (A' i j₀ - A' i j₁) ^ 2 =
              (A' i j₀) ^ 2 + (A' i j₁) ^ 2 - 2 * (A' i j₀ * A' i j₁) := fun _ => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hcol0, hcol1, hcol01]
        ring
      rcases perm_fin4_involution_fixing_zero U.perm hU_perm0 hUp_sq with
        hUp1 | ⟨i₁, i₂, i₃, hUcard, hi₁, hi₂₃, hi₃₂⟩
      · have hall0 : ∀ i : Fin 4, (A' i j₀ - A' i j₁) ^ 2 = 0 := by
          intro i
          have : A' i j₀ = A' i j₁ := hfixed_row_eq i (by rw [hUp1]; rfl)
          rw [this, sub_self]; norm_num
        simp_rw [hall0] at hdiff_sum
        rw [Finset.sum_const_zero] at hdiff_sum
        omega
      · have hsumU := sum_fin4_of_card_four (f := fun i => (A' i j₀ - A' i j₁) ^ 2) hUcard
        have hz0 : (A' 0 j₀ - A' 0 j₁) ^ 2 = 0 := by
          rw [hfixed_row_eq 0 hU_perm0, sub_self]; norm_num
        have hz1 : (A' i₁ j₀ - A' i₁ j₁) ^ 2 = 0 := by
          rw [hfixed_row_eq i₁ hi₁, sub_self]; norm_num
        have heq23 : (A' i₃ j₀ - A' i₃ j₁) ^ 2 = (A' i₂ j₀ - A' i₂ j₁) ^ 2 := by
          have e1 := hentry_eq i₂ j₀
          have e2 := hentry_eq i₂ j₁
          rw [hi₂₃, hj₀₁] at e1
          rw [hi₂₃, hj₁₀] at e2
          rw [← e2, ← e1]
          have hsq_s : U.sign i₃ * U.sign i₃ = 1 := U.sign_sq i₃
          calc
            (U.sign i₃ * A' i₂ j₁ - U.sign i₃ * A' i₂ j₀) ^ 2
                = (U.sign i₃ * U.sign i₃) * (A' i₂ j₀ - A' i₂ j₁) ^ 2 := by ring
            _ = (A' i₂ j₀ - A' i₂ j₁) ^ 2 := by rw [hsq_s, one_mul]
        rw [hdiff_sum, hz0, hz1, heq23] at hsumU
        have h4p_sq : (A' i₂ j₀ - A' i₂ j₁) ^ 2 = 4 * (p : ℤ) := by linarith
        rcases hA'.1 i₂ j₀ with ⟨m₀, hm₀⟩
        rcases hA'.1 i₂ j₁ with ⟨m₁, hm₁⟩
        have h4z : 4 * (m₀ - m₁) ^ 2 = 4 * (p : ℤ) := by
          calc
            4 * (m₀ - m₁) ^ 2 = ((2 * m₀ + 1) - (2 * m₁ + 1)) ^ 2 := by ring
            _ = 4 * (p : ℤ) := by rw [← hm₀, ← hm₁, h4p_sq]
        exact not_int_sq_eq_mod4_three hp4 (m₀ - m₁) (by linarith)
  -- Conclude V' = 1, V = 1, U = 1
  have hV'1 : V' = 1 := by
    rw [hV'_ofPerm]
    change SignedPerm.ofPerm σV = 1
    rw [hσV_one, SignedPerm.ofPerm_one]
  have hV1 : V = 1 := by
    calc
      V = (dC * dC) * V * (dC * dC) := by rw [hdC_sq, one_mul, mul_one]
      _ = dC * V' * dC := by dsimp [V']; simp only [mul_assoc]
      _ = dC * 1 * dC := by rw [hV'1]
      _ = 1 := by rw [mul_one, hdC_sq]
  have hU1 : U = 1 := by
    rw [hV1, SignedPerm.toMatrix_one, Matrix.mul_one] at hstab
    have hmul : U.toMatrix * (A * A.transpose) = A * A.transpose := by
      rw [← Matrix.mul_assoc, hstab]
    rw [hA.2, Matrix.mul_smul, Matrix.mul_one] at hmul
    have hU_mat : U.toMatrix = 1 := by
      ext i j
      have hij := congr_fun (congr_fun hmul i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      have h4pZ : ((4 * p : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_left_cancel₀ h4pZ hij
    exact SignedPerm.toMatrix_injective (hU_mat.trans SignedPerm.toMatrix_one.symm)
  exact ⟨hU1, hV1⟩

/-- Signed row-zero tag mapping a stabilizer pair `(U, V)` into the `8`-element set `Fin 4 × Bool`. -/
def signedRowZeroTag (P : SignedPerm 4 × SignedPerm 4) : Fin 4 × Bool :=
  (P.1.perm 0, decide (P.1.sign (P.1.perm 0) = 1))

/-- **Four-by-Four Odd-Frame Stabilizer Bound (`p ≡ 11 (mod 12)`)**:
for every `p` with `p % 12 = 11` and every `4 × 4` odd frame `A` of scale `4 * p`, any finite set
`S` of two-sided signed-permutation stabilizer elements `(U, V)` (`U.toMatrix * A = A * V.toMatrix`)
has cardinality `S.card ≤ 8`. -/
theorem fourOddFrame_stabilizer_card_le_eight
    {p : ℕ} (hp12 : p % 12 = 11) {A : Matrix (Fin 4) (Fin 4) ℤ} (hA : IsFourOddFrame p A)
    (S : Finset (SignedPerm 4 × SignedPerm 4))
    (hS : ∀ P ∈ S, P.1.toMatrix * A = A * P.2.toMatrix) :
    S.card ≤ 8 := by
  have hinj : Set.InjOn signedRowZeroTag (↑S : Set (SignedPerm 4 × SignedPerm 4)) := by
    intro P₁ hP₁ P₂ hP₂ htag
    have hperm_eq : P₁.1.perm 0 = P₂.1.perm 0 := congr_arg Prod.fst htag
    have hbool_eq : decide (P₁.1.sign (P₁.1.perm 0) = 1) =
        decide (P₂.1.sign (P₂.1.perm 0) = 1) := congr_arg Prod.snd htag
    have hsign_eq : P₁.1.sign (P₁.1.perm 0) = P₂.1.sign (P₂.1.perm 0) := by
      rcases P₁.1.sign_pm (P₁.1.perm 0) with h1 | h1 <;>
        rcases P₂.1.sign_pm (P₂.1.perm 0) with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2] at hbool_eq; simp at hbool_eq
      · rw [h1, h2] at hbool_eq; simp at hbool_eq
      · rw [h1, h2]
    let U := P₁.1⁻¹ * P₂.1
    let V := P₁.2⁻¹ * P₂.2
    have hstabUV : U.toMatrix * A = A * V.toMatrix := by
      dsimp [U, V]
      rw [SignedPerm.toMatrix_mul, SignedPerm.toMatrix_mul]
      have h1 := hS P₁ hP₁
      have h2 := hS P₂ hP₂
      have hinv1 : (P₁.1⁻¹).toMatrix * P₁.1.toMatrix = 1 := by
        rw [← SignedPerm.toMatrix_mul, inv_mul_cancel, SignedPerm.toMatrix_one]
      have hinv2 : P₁.2.toMatrix * (P₁.2⁻¹).toMatrix = 1 := by
        rw [← SignedPerm.toMatrix_mul, mul_inv_cancel, SignedPerm.toMatrix_one]
      calc
        (P₁.1⁻¹).toMatrix * P₂.1.toMatrix * A
            = (P₁.1⁻¹).toMatrix * (P₂.1.toMatrix * A) := by rw [Matrix.mul_assoc]
        _ = (P₁.1⁻¹).toMatrix * (A * P₂.2.toMatrix) := by rw [h2]
        _ = (P₁.1⁻¹).toMatrix * A * (P₁.2.toMatrix * (P₁.2⁻¹).toMatrix) * P₂.2.toMatrix := by
            rw [hinv2, Matrix.mul_one, Matrix.mul_assoc]
        _ = (P₁.1⁻¹).toMatrix * (A * P₁.2.toMatrix) * (P₁.2⁻¹).toMatrix * P₂.2.toMatrix := by
            simp only [Matrix.mul_assoc]
        _ = ((P₁.1⁻¹).toMatrix * P₁.1.toMatrix) * A * (P₁.2⁻¹).toMatrix * P₂.2.toMatrix := by
            rw [← h1]; simp only [Matrix.mul_assoc]
        _ = A * ((P₁.2⁻¹).toMatrix * P₂.2.toMatrix) := by
            rw [hinv1, Matrix.one_mul, Matrix.mul_assoc]
    have hU_perm0 : U.perm 0 = 0 := by
      change (P₁.1.perm.symm) (P₂.1.perm 0) = 0
      rw [← hperm_eq, Equiv.symm_apply_apply]
    have hU_sign0 : U.sign 0 = 1 := by
      dsimp [U]
      simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
      rw [hsign_eq, ← hperm_eq]
      exact P₂.1.sign_sq (P₁.1.perm 0)
    rcases fourOddFrame_stabilizer_trivial_of_fixes_row_zero hp12 hA hstabUV hU_perm0 hU_sign0 with
      ⟨hU1, hV1⟩
    have hP1 : P₁.1 = P₂.1 := by
      have : P₁.1 * (P₁.1⁻¹ * P₂.1) = P₁.1 * 1 := congr_arg (P₁.1 * ·) hU1
      simpa [← mul_assoc] using this.symm
    have hP2 : P₁.2 = P₂.2 := by
      have : P₁.2 * (P₁.2⁻¹ * P₂.2) = P₁.2 * 1 := congr_arg (P₁.2 * ·) hV1
      simpa [← mul_assoc] using this.symm
    exact Prod.ext hP1 hP2
  have hle := Finset.card_le_card_of_injOn signedRowZeroTag
    (fun P _ => Finset.mem_univ (signedRowZeroTag P)) hinj
  simpa using hle

/-- **Two-Power Order Obstruction on `4 × 4` Odd-Frame Stabilizers (`p ≡ 11 (mod 12)`)**:
for every `p` with `p % 12 = 11` and every `4 × 4` odd frame `A` of scale `4 * p`, no nontrivial
two-sided signed-permutation stabilizer pair `(U, V)` can have odd order (`U ^ k = 1 ∨ V ^ k = 1`
with `Odd k` forces `U = 1 ∧ V = 1`). Combined with `fourOddFrame_stabilizer_card_le_eight`, the
finite group `Stab_{±}(A)` is a `2`-group of order dividing `8`. -/
theorem fourOddFrame_stabilizer_eq_one_of_odd_pow
    {p : ℕ} (hp12 : p % 12 = 11) {A : Matrix (Fin 4) (Fin 4) ℤ} (hA : IsFourOddFrame p A)
    {U V : SignedPerm 4} (hstab : U.toMatrix * A = A * V.toMatrix)
    {k : ℕ} (hk_odd : Odd k) (hpow : U ^ k = 1 ∨ V ^ k = 1) :
    U = 1 ∧ V = 1 := by
  have hstab_pow : ∀ m : ℕ, (U ^ m).toMatrix * A = A * (V ^ m).toMatrix := by
    intro m
    induction m with
    | zero => simp [SignedPerm.toMatrix_one]
    | succ m ih =>
      rw [pow_succ, pow_succ, SignedPerm.toMatrix_mul, SignedPerm.toMatrix_mul,
        Matrix.mul_assoc, hstab, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hUk : U ^ k = 1 := by
    rcases hpow with hU | hV
    · exact hU
    · have hkA : (U ^ k).toMatrix * A = A := by
        have h := hstab_pow k
        rw [hV, SignedPerm.toMatrix_one, Matrix.mul_one] at h
        exact h
      have hmul : (U ^ k).toMatrix * (A * A.transpose) = A * A.transpose := by
        rw [← Matrix.mul_assoc, hkA]
      rw [hA.2, Matrix.mul_smul, Matrix.mul_one] at hmul
      have hmat : (U ^ k).toMatrix = 1 := by
        ext i j
        have hij := congr_fun (congr_fun hmul i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hij
        have h4pZ : ((4 * p : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_left_cancel₀ h4pZ hij
      exact SignedPerm.toMatrix_injective (hmat.trans SignedPerm.toMatrix_one.symm)
  have hperm_pow : U.perm ^ k = 1 := by
    rw [← SignedPerm.pow_perm, hUk, SignedPerm.one_perm]
  have hfix_exists : ∃ i₀ : Fin 4, U.perm i₀ = i₀ := by
    by_contra hno
    simp only [not_exists] at hno
    have hpow4 : U.perm ^ 4 = 1 := perm_fin4_derangement_pow_four U.perm hno
    have hmod4 : k % 4 = 1 ∨ k % 4 = 3 := by
      rcases hk_odd with ⟨m, rfl⟩
      omega
    have hperm1 : U.perm = 1 := by
      rcases hmod4 with h1 | h3
      · have hk_eq : 4 * (k / 4) + 1 = k := by omega
        calc
          U.perm = (U.perm ^ 4) ^ (k / 4) * U.perm := by rw [hpow4, one_pow, one_mul]
          _ = U.perm ^ (4 * (k / 4) + 1) := by rw [← pow_mul, ← pow_succ]
          _ = U.perm ^ k := by rw [hk_eq]
          _ = 1 := hperm_pow
      · have hk3_eq : 4 * ((k * 3) / 4) + 1 = k * 3 := by omega
        calc
          U.perm = (U.perm ^ 4) ^ ((k * 3) / 4) * U.perm := by rw [hpow4, one_pow, one_mul]
          _ = U.perm ^ (4 * ((k * 3) / 4) + 1) := by rw [← pow_mul, ← pow_succ]
          _ = U.perm ^ (k * 3) := by rw [hk3_eq]
          _ = (U.perm ^ k) ^ 3 := by rw [pow_mul]
          _ = 1 := by rw [hperm_pow, one_pow]
    exact hno 0 (by simp [hperm1])
  rcases hfix_exists with ⟨i₀, hi₀⟩
  have hfix_pow : ∀ t : ℕ, (U.perm ^ t) i₀ = i₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hi₀]
  have hsign_i₀ : U.sign i₀ = 1 := by
    have hprod := SignedPerm.pow_sign_apply U k i₀
    rw [hUk, SignedPerm.one_sign] at hprod
    have hconst : ∏ t ∈ Finset.range k, U.sign ((U.perm ^ (t + 1)) i₀) = (U.sign i₀) ^ k := by
      have hterm : ∀ t ∈ Finset.range k, U.sign ((U.perm ^ (t + 1)) i₀) = U.sign i₀ := by
        intro t _
        rw [hfix_pow (t + 1)]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
    rw [hconst] at hprod
    rcases U.sign_pm i₀ with hs1 | hsm1
    · exact hs1
    · exfalso
      rw [hsm1, hk_odd.neg_one_pow] at hprod
      norm_num at hprod
  let σW : Equiv.Perm (Fin 4) := Equiv.swap 0 i₀
  let W : SignedPerm 4 := SignedPerm.ofPerm σW
  let A' : Matrix (Fin 4) (Fin 4) ℤ := W.toMatrix * A
  let U' : SignedPerm 4 := W * U * W⁻¹
  have hA' : IsFourOddFrame p A' := hA.mul_ofPerm_left σW
  have hstab' : U'.toMatrix * A' = A' * V.toMatrix := by
    dsimp [U', A']
    rw [SignedPerm.toMatrix_mul, SignedPerm.toMatrix_mul]
    have hWinv : (W⁻¹).toMatrix * W.toMatrix = 1 := by
      rw [← SignedPerm.toMatrix_mul, inv_mul_cancel, SignedPerm.toMatrix_one]
    calc
      W.toMatrix * U.toMatrix * (W⁻¹).toMatrix * (W.toMatrix * A)
          = W.toMatrix * U.toMatrix * ((W⁻¹).toMatrix * W.toMatrix) * A := by
            simp only [Matrix.mul_assoc]
      _ = W.toMatrix * (U.toMatrix * A) := by rw [hWinv, Matrix.mul_one, Matrix.mul_assoc]
      _ = W.toMatrix * A * V.toMatrix := by rw [hstab, Matrix.mul_assoc]
  have hU'_perm0 : U'.perm 0 = 0 := by
    dsimp [U', W, SignedPerm.ofPerm, σW]
    simp [hi₀]
  have hU'_sign0 : U'.sign 0 = 1 := by
    dsimp [U', W, SignedPerm.ofPerm, σW]
    simp [hsign_i₀]
  rcases fourOddFrame_stabilizer_trivial_of_fixes_row_zero hp12 hA' hstab' hU'_perm0 hU'_sign0 with
    ⟨hU'1, hV1⟩
  have hU1 : U = 1 := by
    calc
      U = W⁻¹ * U' * W := by dsimp [U']; simp [mul_assoc]
      _ = W⁻¹ * 1 * W := by rw [hU'1]
      _ = 1 := by simp
  exact ⟨hU1, hV1⟩

/-- Explicit Hurwitz odd frame `L(5, 3, 3, 1)` of scale `4 × 11 = 44`, witnessing sharpness of the
stabilizer bound `8` at `p = 11 ≡ 11 (mod 12)`. -/
def hurwitzFrameOrder44 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![5, -3, -3, -1;
     3,  5, -1,  3;
     3,  1,  5, -3;
     1, -3,  3,  5]

lemma hurwitzFrameOrder44_isFourOddFrame : IsFourOddFrame 11 hurwitzFrameOrder44 := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hurwitzFrameOrder44] <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hurwitzFrameOrder44, Matrix.mul_apply, Fin.sum_univ_four]

/-- The `8` right-multiplication quaternion units `{±1, ±i, ±j, ±k}` in `SignedPerm 4`. -/
def quaternionRightUnit : Fin 8 → SignedPerm 4
  | 0 => ⟨1, fun _ => 1, fun _ => Or.inl rfl⟩
  | 1 => ⟨1, fun _ => -1, fun _ => Or.inr rfl⟩
  | 2 => ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ![-1, 1, 1, -1],
      fun i => by fin_cases i <;> simp⟩
  | 3 => ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ![1, -1, -1, 1],
      fun i => by fin_cases i <;> simp⟩
  | 4 => ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ![-1, -1, 1, 1],
      fun i => by fin_cases i <;> simp⟩
  | 5 => ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ![1, 1, -1, -1],
      fun i => by fin_cases i <;> simp⟩
  | 6 => ⟨Equiv.swap 0 3 * Equiv.swap 1 2, ![-1, 1, -1, 1],
      fun i => by fin_cases i <;> simp⟩
  | 7 => ⟨Equiv.swap 0 3 * Equiv.swap 1 2, ![1, -1, 1, -1],
      fun i => by fin_cases i <;> simp⟩

/-- **Sharpness of the `4 × 4` Odd-Frame Stabilizer Bound at `p = 11` (`n = 44`)**:
`hurwitzFrameOrder44` satisfies `IsFourOddFrame 11` and admits `8` distinct two-sided signed
permutation stabilizer pairs `(U_k, U_k)`, matching the upper bound `8` of
`fourOddFrame_stabilizer_card_le_eight`. -/
theorem hurwitzFrameOrder44_stabilizer_attains_eight :
    IsFourOddFrame 11 hurwitzFrameOrder44 ∧
    (∀ k : Fin 8,
      (quaternionRightUnit k).toMatrix * hurwitzFrameOrder44 =
        hurwitzFrameOrder44 * (quaternionRightUnit k).toMatrix) ∧
    Function.Injective (fun k : Fin 8 => (quaternionRightUnit k, quaternionRightUnit k)) := by
  refine ⟨hurwitzFrameOrder44_isFourOddFrame, ?_, ?_⟩
  · intro k
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [quaternionRightUnit, hurwitzFrameOrder44, SignedPerm.toMatrix, Matrix.mul_apply,
        Fin.sum_univ_four] <;> decide
  · intro k₁ k₂ h
    have hu : quaternionRightUnit k₁ = quaternionRightUnit k₂ := congr_arg Prod.fst h
    have hp0 : (quaternionRightUnit k₁).perm 0 = (quaternionRightUnit k₂).perm 0 :=
      congr_arg (fun g => g.perm 0) hu
    have hs0 : (quaternionRightUnit k₁).sign 0 = (quaternionRightUnit k₂).sign 0 :=
      congr_arg (fun g => g.sign 0) hu
    revert hp0 hs0
    fin_cases k₁ <;> fin_cases k₂ <;> decide

end TruthMines.HadamardOpenOrders
