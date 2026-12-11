import TruthMines.PerfectCuboid.ModularDivisibilityAndSizeBounds

/-!
# Infinite Euler-Brick Families, Equal-Edge Refutations, and Korec's Prime-Power Barrier

Proves:
1. **Isosceles / Equal-Edge Refutation**: No Euler brick (hence no perfect cuboid) can have two
   equal edges (`not_isEulerBrick_of_eq_edges`).
2. **Saunderson's Infinite Parametric Family of Euler Bricks**: For every Pythagorean triple
   `(u, v, w)` with `w^2 < 4 * u^2` and `w^2 < 4 * v^2` (realized infinitely for `(m, n) = (2k+1, k)`),
   `saundersonEdges u v w` is an Euler brick whose space-diagonal square condition reduces to
   `(w^2)^2 + (4 * u * v)^2 = z^2`.
3. **Korec's Space-Diagonal Prime-Power Obstruction**: Using an elementary `ℤ`-algebra uniqueness
   theorem for primitive representations `X^2 + Y^2 = p^n` (`p` odd prime), proves that the space
   diagonal `g` of a primitive perfect cuboid can never be a prime power `p^k` (`k ≥ 1`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCuboid

private theorem not_two_mul_sq_eq_sq {a d : ℕ} (ha : 0 < a) : 2 * a ^ 2 ≠ d ^ 2 := by
  induction a using Nat.strong_induction_on generalizing d with
  | h a ih =>
    intro h
    have hd_even : d % 2 = 0 := by
      have hmod : (d ^ 2) % 2 = 0 := by
        rw [← h]
        simp
      rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
      · exact h0
      · simp [sq, Nat.mul_mod, h1] at hmod
    rcases Nat.dvd_of_mod_eq_zero hd_even with ⟨d', rfl⟩
    have ha_even : a % 2 = 0 := by
      have h2 : a ^ 2 = 2 * d' ^ 2 := by linarith
      have hmod : (a ^ 2) % 2 = 0 := by rw [h2]; simp
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · exact h0
      · simp [sq, Nat.mul_mod, h1] at hmod
    rcases Nat.dvd_of_mod_eq_zero ha_even with ⟨a', rfl⟩
    have ha'_pos : 0 < a' := by omega
    have ha'_lt : a' < 2 * a' := by omega
    have hsub : 2 * a' ^ 2 = d' ^ 2 := by linarith
    exact ih a' ha'_lt ha'_pos hsub

/-- No Euler brick (hence no perfect cuboid) can have two equal edges. -/
theorem not_isEulerBrick_of_eq_ab {a c : ℕ} : ¬ IsEulerBrick a a c := by
  rintro ⟨ha, _, _, ⟨d, hd⟩, _, _⟩
  exact not_two_mul_sq_eq_sq ha (by linarith [show d ^ 2 = d * d from sq d])

theorem not_isEulerBrick_of_eq_ac {a b : ℕ} : ¬ IsEulerBrick a b a := by
  rintro ⟨ha, _, _, _, ⟨d, hd⟩, _⟩
  exact not_two_mul_sq_eq_sq ha (by linarith [show d ^ 2 = d * d from sq d])

theorem not_isEulerBrick_of_eq_bc {a b : ℕ} : ¬ IsEulerBrick a b b := by
  rintro ⟨_, hb, _, _, _, ⟨d, hd⟩⟩
  exact not_two_mul_sq_eq_sq hb (by linarith [show d ^ 2 = d * d from sq d])

/-- Saunderson's parametric Euler brick construction from a Pythagorean triple `(u, v, w)`. -/
def saundersonEdges (u v w : ℕ) : ℕ × ℕ × ℕ :=
  (u * (4 * v ^ 2 - w ^ 2), v * (4 * u ^ 2 - w ^ 2), 4 * u * v * w)

/-- Saunderson's Theorem: for every Pythagorean triple `u^2 + v^2 = w^2` with `w^2 < 4 * u^2`
and `w^2 < 4 * v^2`, `saundersonEdges u v w` is an Euler brick. -/
theorem isEulerBrick_saundersonEdges {u v w : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hpyth : u ^ 2 + v ^ 2 = w ^ 2)
    (huv : w ^ 2 < 4 * v ^ 2) (hvu : w ^ 2 < 4 * u ^ 2) :
    IsEulerBrick (saundersonEdges u v w).1 (saundersonEdges u v w).2.1
      (saundersonEdges u v w).2.2 := by
  dsimp [saundersonEdges]
  have ha_pos : 0 < u * (4 * v ^ 2 - w ^ 2) := Nat.mul_pos hu (Nat.sub_pos_of_lt huv)
  have hb_pos : 0 < v * (4 * u ^ 2 - w ^ 2) := Nat.mul_pos hv (Nat.sub_pos_of_lt hvu)
  have hc_pos : 0 < 4 * u * v * w := by
    have hw_pos : 0 < w := by nlinarith
    positivity
  refine ⟨ha_pos, hb_pos, hc_pos, ?_, ?_, ?_⟩
  · refine ⟨w ^ 3, ?_⟩
    have h1 : 4 * v ^ 2 - w ^ 2 = 3 * v ^ 2 - u ^ 2 := by omega
    have h2 : 4 * u ^ 2 - w ^ 2 = 3 * u ^ 2 - v ^ 2 := by omega
    zify [Nat.le_of_lt huv, Nat.le_of_lt hvu]
    have hpyth_z : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (w : ℤ) ^ 2 := by exact_mod_cast hpyth
    calc
      ((u : ℤ) * (4 * (v : ℤ) ^ 2 - (w : ℤ) ^ 2)) ^ 2 +
          ((v : ℤ) * (4 * (u : ℤ) ^ 2 - (w : ℤ) ^ 2)) ^ 2
        = ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) ^ 3 := by
            rw [← hpyth_z]; ring
      _ = ((w : ℤ) ^ 3) * ((w : ℤ) ^ 3) := by
            rw [hpyth_z]; ring
  · refine ⟨u * (u ^ 2 + 5 * v ^ 2), ?_⟩
    zify [Nat.le_of_lt huv]
    have hpyth_z : (w : ℤ) ^ 2 = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by exact_mod_cast hpyth.symm
    calc
      ((u : ℤ) * (4 * (v : ℤ) ^ 2 - (w : ℤ) ^ 2)) ^ 2 + (4 * (u : ℤ) * (v : ℤ) * (w : ℤ)) ^ 2
        = (u : ℤ) ^ 2 * ((4 * (v : ℤ) ^ 2 - (w : ℤ) ^ 2) ^ 2 +
            16 * (v : ℤ) ^ 2 * (w : ℤ) ^ 2) := by ring
      _ = (u : ℤ) ^ 2 * ((4 * (v : ℤ) ^ 2 - ((u : ℤ) ^ 2 + (v : ℤ) ^ 2)) ^ 2 +
            16 * (v : ℤ) ^ 2 * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2)) := by rw [hpyth_z]
      _ = (u : ℤ) * ((u : ℤ) ^ 2 + 5 * (v : ℤ) ^ 2) *
            ((u : ℤ) * ((u : ℤ) ^ 2 + 5 * (v : ℤ) ^ 2)) := by ring
  · refine ⟨v * (v ^ 2 + 5 * u ^ 2), ?_⟩
    zify [Nat.le_of_lt hvu]
    have hpyth_z : (w : ℤ) ^ 2 = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by exact_mod_cast hpyth.symm
    calc
      ((v : ℤ) * (4 * (u : ℤ) ^ 2 - (w : ℤ) ^ 2)) ^ 2 + (4 * (u : ℤ) * (v : ℤ) * (w : ℤ)) ^ 2
        = (v : ℤ) ^ 2 * ((4 * (u : ℤ) ^ 2 - (w : ℤ) ^ 2) ^ 2 +
            16 * (u : ℤ) ^ 2 * (w : ℤ) ^ 2) := by ring
      _ = (v : ℤ) ^ 2 * ((4 * (u : ℤ) ^ 2 - ((u : ℤ) ^ 2 + (v : ℤ) ^ 2)) ^ 2 +
            16 * (u : ℤ) ^ 2 * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2)) := by rw [hpyth_z]
      _ = (v : ℤ) * ((v : ℤ) ^ 2 + 5 * (u : ℤ) ^ 2) *
            ((v : ℤ) * ((v : ℤ) ^ 2 + 5 * (u : ℤ) ^ 2)) := by ring

/-- Explicit infinite family of Euler bricks generated by `(m, n) = (2 * k + 1, k)` (`k ≥ 1`). -/
theorem infinitely_many_eulerBricks (k : ℕ) (hk : 1 ≤ k) :
    let u := (2 * k + 1) ^ 2 - k ^ 2
    let v := 2 * (2 * k + 1) * k
    let w := (2 * k + 1) ^ 2 + k ^ 2
    IsEulerBrick (saundersonEdges u v w).1 (saundersonEdges u v w).2.1
      (saundersonEdges u v w).2.2 ∧
    4 * k ^ 3 < (saundersonEdges u v w).2.2 := by
  intro u v w
  have hk_sq : k ^ 2 < (2 * k + 1) ^ 2 := by nlinarith
  have hu_pos : 0 < u := by dsimp [u]; omega
  have hv_pos : 0 < v := by dsimp [v]; nlinarith
  have hpyth : u ^ 2 + v ^ 2 = w ^ 2 := by
    dsimp [u, v, w]
    zify [Nat.le_of_lt hk_sq]
    ring
  have huv : w ^ 2 < 4 * v ^ 2 := by
    have hw_lt : w < 2 * v := by dsimp [w, v]; nlinarith
    nlinarith
  have hvu : w ^ 2 < 4 * u ^ 2 := by
    have hw_lt : (w : ℤ) < 2 * (u : ℤ) := by
      dsimp [w, u]
      zify [Nat.le_of_lt hk_sq]
      nlinarith
    zify
    nlinarith
  refine ⟨isEulerBrick_saundersonEdges hu_pos hv_pos hpyth huv hvu, ?_⟩
  have hu_ge : 3 * k + 1 ≤ u := by dsimp [u]; zify [Nat.le_of_lt hk_sq]; nlinarith
  have hv_ge : 4 * k ≤ v := by dsimp [v]; nlinarith
  have hw_ge : 5 * k ≤ w := by dsimp [w]; nlinarith
  have huv_ge : (3 * k + 1) * (4 * k) ≤ u * v := Nat.mul_le_mul hu_ge hv_ge
  have huvw_ge : (3 * k + 1) * (4 * k) * (5 * k) ≤ u * v * w := Nat.mul_le_mul huv_ge hw_ge
  dsimp [saundersonEdges]
  nlinarith

/-- Space-diagonal reduction for Saunderson's family:
`a^2 + b^2 + c^2 = w^2 * ((w^2)^2 + (4 * u * v)^2)`. -/
theorem saunderson_space_diagonal_reduction {u v w : ℕ}
    (hpyth : u ^ 2 + v ^ 2 = w ^ 2)
    (huv : w ^ 2 ≤ 4 * v ^ 2) (hvu : w ^ 2 ≤ 4 * u ^ 2) :
    (saundersonEdges u v w).1 ^ 2 + (saundersonEdges u v w).2.1 ^ 2 +
      (saundersonEdges u v w).2.2 ^ 2 =
      w ^ 2 * ((w ^ 2) ^ 2 + (4 * u * v) ^ 2) := by
  dsimp [saundersonEdges]
  zify [huv, hvu]
  have hpyth_z : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (w : ℤ) ^ 2 := by exact_mod_cast hpyth
  calc
    ((u : ℤ) * (4 * (v : ℤ) ^ 2 - (w : ℤ) ^ 2)) ^ 2 +
        ((v : ℤ) * (4 * (u : ℤ) ^ 2 - (w : ℤ) ^ 2)) ^ 2 +
        (4 * (u : ℤ) * (v : ℤ) * (w : ℤ)) ^ 2
      = ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) ^ 3 + (4 * (u : ℤ) * (v : ℤ) * (w : ℤ)) ^ 2 := by
          rw [← hpyth_z]; ring
    _ = (w : ℤ) ^ 2 * (((w : ℤ) ^ 2) ^ 2 + (4 * (u : ℤ) * (v : ℤ)) ^ 2) := by
          rw [hpyth_z]; ring

private theorem unique_primitive_sum_two_squares_prime_pow
    {p n x1 y1 x2 y2 : ℕ} (hp_prime : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 1 ≤ n)
    (hx1_pos : 0 < x1) (hy1_pos : 0 < y1) (hx2_pos : 0 < x2) (hy2_pos : 0 < y2)
    (h1 : x1 ^ 2 + y1 ^ 2 = p ^ n) (h2 : x2 ^ 2 + y2 ^ 2 = p ^ n)
    (hnx1 : ¬ (p ∣ x1)) (hnx2 : ¬ (p ∣ x2)) :
    (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ y1 = x2) := by
  have hprod_z : ((x1 : ℤ) * y2 - (x2 : ℤ) * y1) * ((x1 : ℤ) * y2 + (x2 : ℤ) * y1) =
      (p : ℤ) ^ n * ((x1 : ℤ) ^ 2 - (x2 : ℤ) ^ 2) := by
    have h1z : (x1 : ℤ) ^ 2 + (y1 : ℤ) ^ 2 = (p : ℤ) ^ n := by exact_mod_cast h1
    have h2z : (x2 : ℤ) ^ 2 + (y2 : ℤ) ^ 2 = (p : ℤ) ^ n := by exact_mod_cast h2
    calc
      ((x1 : ℤ) * y2 - (x2 : ℤ) * y1) * ((x1 : ℤ) * y2 + (x2 : ℤ) * y1)
        = (x1 : ℤ) ^ 2 * (y2 : ℤ) ^ 2 - (x2 : ℤ) ^ 2 * (y1 : ℤ) ^ 2 := by ring
      _ = (x1 : ℤ) ^ 2 * ((x2 : ℤ) ^ 2 + (y2 : ℤ) ^ 2 - (x2 : ℤ) ^ 2) -
            (x2 : ℤ) ^ 2 * ((x1 : ℤ) ^ 2 + (y1 : ℤ) ^ 2 - (x1 : ℤ) ^ 2) := by ring
      _ = (x1 : ℤ) ^ 2 * (p : ℤ) ^ n - (x2 : ℤ) ^ 2 * (p : ℤ) ^ n := by rw [h2z, h1z]; ring
      _ = (p : ℤ) ^ n * ((x1 : ℤ) ^ 2 - (x2 : ℤ) ^ 2) := by ring
  have hdvd_prod : (p : ℤ) ^ n ∣
      ((x1 : ℤ) * y2 - (x2 : ℤ) * y1) * ((x1 : ℤ) * y2 + (x2 : ℤ) * y1) :=
    ⟨(x1 : ℤ) ^ 2 - (x2 : ℤ) ^ 2, hprod_z⟩
  have hnot_both : ¬ ((p : ℤ) ∣ ((x1 : ℤ) * y2 - (x2 : ℤ) * y1) ∧
      (p : ℤ) ∣ ((x1 : ℤ) * y2 + (x2 : ℤ) * y1)) := by
    rintro ⟨hsub, hadd⟩
    have hsum : (p : ℤ) ∣ 2 * (x1 : ℤ) * (y2 : ℤ) := by
      convert dvd_add hsub hadd using 1
      ring
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    have h2_or : (p : ℤ) ∣ 2 ∨ (p : ℤ) ∣ (x1 : ℤ) * (y2 : ℤ) := by
      have hsum' : (p : ℤ) ∣ 2 * ((x1 : ℤ) * (y2 : ℤ)) := by simpa [mul_assoc] using hsum
      exact hp_int.dvd_or_dvd hsum'
    have hxy : (p : ℤ) ∣ (x1 : ℤ) * (y2 : ℤ) := by
      rcases h2_or with h2d | hxy
      · exfalso
        have h2n : p ∣ 2 := Int.ofNat_dvd.mp h2d
        have hle := Nat.le_of_dvd (by norm_num) h2n
        have hge := hp_prime.two_le
        omega
      · exact hxy
    have hy2 : p ∣ y2 := by
      rcases hp_int.dvd_or_dvd hxy with hx1d | hy2d
      · exfalso; exact hnx1 (Int.ofNat_dvd.mp hx1d)
      · exact Int.ofNat_dvd.mp hy2d
    have hx2_sq : p ∣ x2 ^ 2 := by
      have hpn : p ∣ p ^ n := dvd_pow_self p (by omega)
      have hy2_sq : p ∣ y2 ^ 2 := dvd_trans hy2 (dvd_pow_self y2 (by norm_num))
      have hsum_dvd : p ∣ y2 ^ 2 + x2 ^ 2 := by rw [add_comm, h2]; exact hpn
      exact (Nat.dvd_add_right hy2_sq).mp hsum_dvd
    exact hnx2 (hp_prime.dvd_of_dvd_pow hx2_sq)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  have hcop_left_or_right :
      (p : ℤ) ^ n ∣ ((x1 : ℤ) * y2 - (x2 : ℤ) * y1) ∨
      (p : ℤ) ^ n ∣ ((x1 : ℤ) * y2 + (x2 : ℤ) * y1) := by
    by_cases hL : (p : ℤ) ∣ ((x1 : ℤ) * y2 - (x2 : ℤ) * y1)
    · have hR_ndvd : ¬ ((p : ℤ) ∣ ((x1 : ℤ) * y2 + (x2 : ℤ) * y1)) := fun hR => hnot_both ⟨hL, hR⟩
      have hcop : IsCoprime ((p : ℤ) ^ n) ((x1 : ℤ) * y2 + (x2 : ℤ) * y1) :=
        (hp_int.coprime_iff_not_dvd.mpr hR_ndvd).pow_left
      left
      exact hcop.dvd_of_dvd_mul_right hdvd_prod
    · have hcop : IsCoprime ((p : ℤ) ^ n) ((x1 : ℤ) * y2 - (x2 : ℤ) * y1) :=
        (hp_int.coprime_iff_not_dvd.mpr hL).pow_left
      right
      exact hcop.dvd_of_dvd_mul_left hdvd_prod
  have hfib : ((x1 : ℤ) * y2 - (x2 : ℤ) * y1) ^ 2 + ((x1 : ℤ) * x2 + (y1 : ℤ) * y2) ^ 2 =
      ((p : ℤ) ^ n) ^ 2 := by
    have h1z : (x1 : ℤ) ^ 2 + (y1 : ℤ) ^ 2 = (p : ℤ) ^ n := by exact_mod_cast h1
    have h2z : (x2 : ℤ) ^ 2 + (y2 : ℤ) ^ 2 = (p : ℤ) ^ n := by exact_mod_cast h2
    calc
      ((x1 : ℤ) * y2 - (x2 : ℤ) * y1) ^ 2 + ((x1 : ℤ) * x2 + (y1 : ℤ) * y2) ^ 2
        = ((x1 : ℤ) ^ 2 + (y1 : ℤ) ^ 2) * ((x2 : ℤ) ^ 2 + (y2 : ℤ) ^ 2) := by ring
      _ = ((p : ℤ) ^ n) ^ 2 := by rw [h1z, h2z]; ring
  have hfib' : ((x1 : ℤ) * y2 + (x2 : ℤ) * y1) ^ 2 + ((x1 : ℤ) * x2 - (y1 : ℤ) * y2) ^ 2 =
      ((p : ℤ) ^ n) ^ 2 := by
    have h1z : (x1 : ℤ) ^ 2 + (y1 : ℤ) ^ 2 = (p : ℤ) ^ n := by exact_mod_cast h1
    have h2z : (x2 : ℤ) ^ 2 + (y2 : ℤ) ^ 2 = (p : ℤ) ^ n := by exact_mod_cast h2
    calc
      ((x1 : ℤ) * y2 + (x2 : ℤ) * y1) ^ 2 + ((x1 : ℤ) * x2 - (y1 : ℤ) * y2) ^ 2
        = ((x1 : ℤ) ^ 2 + (y1 : ℤ) ^ 2) * ((x2 : ℤ) ^ 2 + (y2 : ℤ) ^ 2) := by ring
      _ = ((p : ℤ) ^ n) ^ 2 := by rw [h1z, h2z]; ring
  have hcop1 : Nat.Coprime x1 y1 := by
    refine Nat.coprime_of_dvd' ?_
    intro q hq hqx hqy
    have hq_sq : q ∣ x1 ^ 2 + y1 ^ 2 :=
      dvd_add (dvd_trans hqx (dvd_pow_self x1 (by norm_num)))
              (dvd_trans hqy (dvd_pow_self y1 (by norm_num)))
    rw [h1] at hq_sq
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hq_sq
    have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
    rw [hqe] at hqx
    exfalso; exact hnx1 hqx
  have hcop2 : Nat.Coprime x2 y2 := by
    refine Nat.coprime_of_dvd' ?_
    intro q hq hqx hqy
    have hq_sq : q ∣ x2 ^ 2 + y2 ^ 2 :=
      dvd_add (dvd_trans hqx (dvd_pow_self x2 (by norm_num)))
              (dvd_trans hqy (dvd_pow_self y2 (by norm_num)))
    rw [h2] at hq_sq
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hq_sq
    have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
    rw [hqe] at hqx
    exfalso; exact hnx2 hqx
  rcases hcop_left_or_right with hL | hR
  · left
    rcases hL with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have hk2 : 1 ≤ k ^ 2 := by
        rcases le_or_gt k (-1) with hk_le | hk_gt
        · nlinarith only [hk_le]
        · rcases le_or_gt 1 k with hk_ge | hk_lt
          · nlinarith only [hk_ge]
          · omega
      have hx1z : (0 : ℤ) < x1 := by exact_mod_cast hx1_pos
      have hy1z : (0 : ℤ) < y1 := by exact_mod_cast hy1_pos
      have hx2z : (0 : ℤ) < x2 := by exact_mod_cast hx2_pos
      have hy2z : (0 : ℤ) < y2 := by exact_mod_cast hy2_pos
      have hpos : (0 : ℤ) < ((x1 : ℤ) * x2 + (y1 : ℤ) * y2) ^ 2 := by positivity
      rw [hk] at hfib
      have hsq_eq : ((p : ℤ) ^ n * k) ^ 2 = ((p : ℤ) ^ n) ^ 2 * k ^ 2 := by ring
      rw [hsq_eq] at hfib
      have hpz : (0 : ℤ) < p := by exact_mod_cast hp_prime.pos
      have hP_pos : (0 : ℤ) < ((p : ℤ) ^ n) ^ 2 := by positivity
      have hmul : ((p : ℤ) ^ n) ^ 2 ≤ ((p : ℤ) ^ n) ^ 2 * k ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hk2 (le_of_lt hP_pos)
      linarith
    have heq_z : (x1 : ℤ) * y2 = (x2 : ℤ) * y1 := by
      rw [hk0, mul_zero] at hk
      linarith
    have heq : x1 * y2 = x2 * y1 := by exact_mod_cast heq_z
    have hx1_dvd : x1 ∣ x2 := hcop1.dvd_of_dvd_mul_right ⟨y2, by linarith⟩
    have hx2_dvd : x2 ∣ x1 := hcop2.dvd_of_dvd_mul_right ⟨y1, by linarith⟩
    have hx_eq : x1 = x2 := Nat.dvd_antisymm hx1_dvd hx2_dvd
    have hy_eq : y1 = y2 := by
      rw [hx_eq] at heq
      exact Nat.eq_of_mul_eq_mul_left hx2_pos heq.symm
    exact ⟨hx_eq, hy_eq⟩
  · right
    rcases hR with ⟨k, hk⟩
    have hx1z : (0 : ℤ) < x1 := by exact_mod_cast hx1_pos
    have hy1z : (0 : ℤ) < y1 := by exact_mod_cast hy1_pos
    have hx2z : (0 : ℤ) < x2 := by exact_mod_cast hx2_pos
    have hy2z : (0 : ℤ) < y2 := by exact_mod_cast hy2_pos
    have hpos_sum : (0 : ℤ) < (x1 : ℤ) * y2 + (x2 : ℤ) * y1 := by positivity
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_le : k ≤ 0 := by omega
      have hpz : (0 : ℤ) < p := by exact_mod_cast hp_prime.pos
      have hpn_pos : (0 : ℤ) < (p : ℤ) ^ n := by positivity
      have hmul : (p : ℤ) ^ n * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpn_pos) hk_le
      linarith
    have hk2 : 1 ≤ k ^ 2 := by nlinarith only [hk_pos]
    have hsq_zero : ((x1 : ℤ) * x2 - (y1 : ℤ) * y2) ^ 2 = 0 := by
      rw [hk] at hfib'
      have hsq_eq : ((p : ℤ) ^ n * k) ^ 2 = ((p : ℤ) ^ n) ^ 2 * k ^ 2 := by ring
      rw [hsq_eq] at hfib'
      have hnn : 0 ≤ ((x1 : ℤ) * x2 - (y1 : ℤ) * y2) ^ 2 := sq_nonneg _
      have hpz : (0 : ℤ) < p := by exact_mod_cast hp_prime.pos
      have hP_pos : (0 : ℤ) < ((p : ℤ) ^ n) ^ 2 := by positivity
      have hmul : ((p : ℤ) ^ n) ^ 2 ≤ ((p : ℤ) ^ n) ^ 2 * k ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hk2 (le_of_lt hP_pos)
      linarith
    have heq_z : (x1 : ℤ) * x2 = (y1 : ℤ) * y2 := by
      have h0 : (x1 : ℤ) * x2 - (y1 : ℤ) * y2 = 0 := sq_eq_zero_iff.mp hsq_zero
      linarith
    have heq : x1 * x2 = y1 * y2 := by exact_mod_cast heq_z
    have hx1_dvd : x1 ∣ y2 := hcop1.dvd_of_dvd_mul_right ⟨x2, by linarith⟩
    have hy2_dvd : y2 ∣ x1 := hcop2.symm.dvd_of_dvd_mul_right ⟨y1, by linarith⟩
    have hx1_eq : x1 = y2 := Nat.dvd_antisymm hx1_dvd hy2_dvd
    have hy1_eq : y1 = x2 := by
      rw [hx1_eq] at heq
      exact (Nat.eq_of_mul_eq_mul_left hy2_pos (by linarith)).symm
    exact ⟨hx1_eq, hy1_eq⟩

/-- **Korec's Space-Diagonal Prime-Power Obstruction**: The space diagonal `g` of a primitive
perfect cuboid can never be a prime power `p ^ k` (`k ≥ 1`). -/
theorem spaceDiagonal_not_prime_power {a b c g p k : ℕ}
    (hpc : IsPrimitivePerfectCuboid a b c) (hg : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2)
    (hp_prime : Nat.Prime p) (hk : 1 ≤ k) :
    g ≠ p ^ k := by
  intro hgp
  have hp_mod4 : p % 4 = 1 := prime_dvd_spaceDiagonal_mod_four hpc hg hp_prime (by
    rw [hgp]; exact dvd_pow_self p (by omega))
  have hp_odd : p ≠ 2 := by omega
  have htwo_not_dvd : (¬ (p ∣ a) ∧ ¬ (p ∣ b)) ∨ (¬ (p ∣ a) ∧ ¬ (p ∣ c)) ∨
      (¬ (p ∣ b) ∧ ¬ (p ∣ c)) := by
    by_contra hnot
    have hcnt : (p ∣ a ∧ p ∣ b) ∨ (p ∣ a ∧ p ∣ c) ∨ (p ∣ b ∧ p ∣ c) := by
      by_cases ha : p ∣ a <;> by_cases hb : p ∣ b <;> by_cases hc : p ∣ c <;> tauto
    have hp_all : p ∣ a ∧ p ∣ b ∧ p ∣ c := by
      rcases hcnt with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
      · rcases hpc.1.1.2.2.2.1 with ⟨dab, hdab⟩
        have hpdab : p ∣ dab := by
          have hp2 : p ∣ dab ^ 2 := by
            have : dab ^ 2 = a ^ 2 + b ^ 2 := by rw [sq, ← hdab]
            rw [this]
            exact dvd_add (dvd_trans ha (dvd_pow_self a (by norm_num)))
                          (dvd_trans hb (dvd_pow_self b (by norm_num)))
          exact hp_prime.dvd_of_dvd_pow hp2
        have hpc2 : p ∣ c ^ 2 := by
          have hc_eq : dab ^ 2 + c ^ 2 = g ^ 2 := by rw [sq, ← hdab, hg]
          have hpg2 : p ∣ g ^ 2 := dvd_trans (by rw [hgp]; exact dvd_pow_self p (by omega)) (dvd_pow_self g (by norm_num))
          have hpdab2 : p ∣ dab ^ 2 := dvd_trans hpdab (dvd_pow_self dab (by norm_num))
          exact (Nat.dvd_add_right hpdab2).mp (by rw [hc_eq]; exact hpg2)
        exact ⟨ha, hb, hp_prime.dvd_of_dvd_pow hpc2⟩
      · rcases hpc.1.1.2.2.2.2.1 with ⟨dac, hdac⟩
        have hpdac : p ∣ dac := by
          have hp2 : p ∣ dac ^ 2 := by
            have : dac ^ 2 = a ^ 2 + c ^ 2 := by rw [sq, ← hdac]
            rw [this]
            exact dvd_add (dvd_trans ha (dvd_pow_self a (by norm_num)))
                          (dvd_trans hc (dvd_pow_self c (by norm_num)))
          exact hp_prime.dvd_of_dvd_pow hp2
        have hpb2 : p ∣ b ^ 2 := by
          have hb_eq : dac ^ 2 + b ^ 2 = g ^ 2 := by rw [sq, ← hdac, ← hg]; ring
          have hpg2 : p ∣ g ^ 2 := dvd_trans (by rw [hgp]; exact dvd_pow_self p (by omega)) (dvd_pow_self g (by norm_num))
          have hpdac2 : p ∣ dac ^ 2 := dvd_trans hpdac (dvd_pow_self dac (by norm_num))
          exact (Nat.dvd_add_right hpdac2).mp (by rw [hb_eq]; exact hpg2)
        exact ⟨ha, hp_prime.dvd_of_dvd_pow hpb2, hc⟩
      · rcases hpc.1.1.2.2.2.2.2 with ⟨dbc, hdbc⟩
        have hpdbc : p ∣ dbc := by
          have hp2 : p ∣ dbc ^ 2 := by
            have : dbc ^ 2 = b ^ 2 + c ^ 2 := by rw [sq, ← hdbc]
            rw [this]
            exact dvd_add (dvd_trans hb (dvd_pow_self b (by norm_num)))
                          (dvd_trans hc (dvd_pow_self c (by norm_num)))
          exact hp_prime.dvd_of_dvd_pow hp2
        have hpa2 : p ∣ a ^ 2 := by
          have ha_eq : dbc ^ 2 + a ^ 2 = g ^ 2 := by rw [sq, ← hdbc, ← hg]; ring
          have hpg2 : p ∣ g ^ 2 := dvd_trans (by rw [hgp]; exact dvd_pow_self p (by omega)) (dvd_pow_self g (by norm_num))
          have hpdbc2 : p ∣ dbc ^ 2 := dvd_trans hpdbc (dvd_pow_self dbc (by norm_num))
          exact (Nat.dvd_add_right hpdbc2).mp (by rw [ha_eq]; exact hpg2)
        exact ⟨hp_prime.dvd_of_dvd_pow hpa2, hb, hc⟩
    have hpgcd : p ∣ Nat.gcd a (Nat.gcd b c) :=
      Nat.dvd_gcd hp_all.1 (Nat.dvd_gcd hp_all.2.1 hp_all.2.2)
    rw [hpc.2] at hpgcd
    exact hp_prime.not_dvd_one hpgcd
  have gp_sq : g ^ 2 = p ^ (2 * k) := by rw [hgp, ← pow_mul, mul_comm]
  have aux_contra : ∀ {x y d1 d2 : ℕ}, 0 < x → 0 < y → 0 < d1 → 0 < d2 →
      x ^ 2 + d1 ^ 2 = p ^ (2 * k) → y ^ 2 + d2 ^ 2 = p ^ (2 * k) →
      x < d2 → y < d1 → ¬ (p ∣ x) → ¬ (p ∣ y) → IsNatSquare (x ^ 2 + y ^ 2) → False := by
    intro x y d1 d2 hx hy hd1 hd2 h1 h2 hxd2 hyd1 hnx hny hsq
    rcases unique_primitive_sum_two_squares_prime_pow hp_prime hp_odd (by omega)
      hx hd1 hy hd2 h1 h2 hnx hny with ⟨hxy, _⟩ | ⟨hxd, hyd⟩
    · subst hxy
      rcases hsq with ⟨d, hd⟩
      exact not_two_mul_sq_eq_sq (d := d) hx (by linarith [show d ^ 2 = d * d from sq d])
    · omega
  rcases htwo_not_dvd with ⟨hna, hnb⟩ | ⟨hna, hnc⟩ | ⟨hnb, hnc⟩
  · rcases hpc.1.1.2.2.2.2.2 with ⟨dbc, hdbc⟩
    rcases hpc.1.1.2.2.2.2.1 with ⟨dac, hdac⟩
    have hdbc_pos : 0 < dbc := by nlinarith [hpc.1.1.2.1]
    have hdac_pos : 0 < dac := by nlinarith [hpc.1.1.1]
    have h1 : a ^ 2 + dbc ^ 2 = p ^ (2 * k) := by
      linarith [show dbc ^ 2 = dbc * dbc from sq dbc]
    have h2 : b ^ 2 + dac ^ 2 = p ^ (2 * k) := by
      linarith [show dac ^ 2 = dac * dac from sq dac]
    have ha_lt : a < dac := by nlinarith [hpc.1.1.2.2.1, show dac ^ 2 = dac * dac from sq dac]
    have hb_lt : b < dbc := by nlinarith [hpc.1.1.2.2.1, show dbc ^ 2 = dbc * dbc from sq dbc]
    exact aux_contra hpc.1.1.1 hpc.1.1.2.1 hdbc_pos hdac_pos h1 h2 ha_lt hb_lt hna hnb hpc.1.1.2.2.2.1
  · rcases hpc.1.1.2.2.2.2.2 with ⟨dbc, hdbc⟩
    rcases hpc.1.1.2.2.2.1 with ⟨dab, hdab⟩
    have hdbc_pos : 0 < dbc := by nlinarith [hpc.1.1.2.1]
    have hdab_pos : 0 < dab := by nlinarith [hpc.1.1.1]
    have h1 : a ^ 2 + dbc ^ 2 = p ^ (2 * k) := by
      linarith [show dbc ^ 2 = dbc * dbc from sq dbc]
    have h2 : c ^ 2 + dab ^ 2 = p ^ (2 * k) := by
      linarith [show dab ^ 2 = dab * dab from sq dab]
    have ha_lt : a < dab := by nlinarith [hpc.1.1.2.1, show dab ^ 2 = dab * dab from sq dab]
    have hc_lt : c < dbc := by nlinarith [hpc.1.1.2.1, show dbc ^ 2 = dbc * dbc from sq dbc]
    exact aux_contra hpc.1.1.1 hpc.1.1.2.2.1 hdbc_pos hdab_pos h1 h2 ha_lt hc_lt hna hnc hpc.1.1.2.2.2.2.1
  · rcases hpc.1.1.2.2.2.2.1 with ⟨dac, hdac⟩
    rcases hpc.1.1.2.2.2.1 with ⟨dab, hdab⟩
    have hdac_pos : 0 < dac := by nlinarith [hpc.1.1.1]
    have hdab_pos : 0 < dab := by nlinarith [hpc.1.1.1]
    have h1 : b ^ 2 + dac ^ 2 = p ^ (2 * k) := by
      linarith [show dac ^ 2 = dac * dac from sq dac]
    have h2 : c ^ 2 + dab ^ 2 = p ^ (2 * k) := by
      linarith [show dab ^ 2 = dab * dab from sq dab]
    have hb_lt : b < dab := by nlinarith [hpc.1.1.1, show dab ^ 2 = dab * dab from sq dab]
    have hc_lt : c < dac := by nlinarith [hpc.1.1.1, show dac ^ 2 = dac * dac from sq dac]
    exact aux_contra hpc.1.1.2.1 hpc.1.1.2.2.1 hdac_pos hdab_pos h1 h2 hb_lt hc_lt hnb hnc hpc.1.1.2.2.2.2.2

end TruthMines.PerfectCuboid
