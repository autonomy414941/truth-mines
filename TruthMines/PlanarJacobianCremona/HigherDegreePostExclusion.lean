import TruthMines.PlanarJacobianCremona.SweepEliminantAndObliqueExclusion

/-!
# Reduced Sweep-Eliminant Cramer–Bézout Divisibility and Higher-Degree Post-Cremona Exclusions

Building on `SweepEliminantAndObliqueExclusion.lean`, we establish the optimal reduced
sweep-eliminant theory for arbitrary two-sided planar Cremona tangent sweeps
`F = Ψ ∘ T ∘ Φ` (`Φ, Ψ ∈ Cr₂(K)`) over any characteristic-zero field `K`, and use it to
exclude higher-degree non-`PGL₃` post-Cremona transformations against **100% of arbitrary
pre-Cremona transformations `Φ ∈ Cr₂(K)`**:

1. **Exact Velocity–Wronskian Degree Law & Euler Homogeneous Derivation Identity**:
   for every non-collinear curve `(p, q)` with primitive tangent-parallel velocity `(u₀, v₀)`
   (`au * u₀ + bv * v₀ = 1`, `m_uv = max(deg u₀, deg v₀)`, `d = deg(v₀ p - u₀ q)`), proves
   `deg(u₀ v₀' - v₀ u₀') + 2 ≤ d`, `max(deg p, deg q) ≤ d - 1 + m_uv - deg W₀`, coprimality
   `IsRelPrime (bivHomog m_uv u₀ G₀ W₁) (bivHomog m_uv v₀ G₀ W₁)`, and the universal Euler
   derivation formula for `D(bivHomog n f G₀ W₁)` under any `R`-derivation `D`.
2. **Universal Reduced Sweep-Eliminant Cramer–Bézout Divisibility, Wronskian Factorization,
   Non-Unit Law (`¬ IsUnit Q₂`), and Squarefree-Denominator Coprimality**:
   for **every** `φ, Ψ ∈ Cr₂(L)` (`Ψ⁻¹ = (R₁ / M, R₂ / M)`) and `φ(w) = W₁ / G₀`
   (`IsRelPrime G₀ W₁`), proves:
   - `G₀ ^ (d - m_uv) ∣ M(F₁, F₂)` (`M(F₁, F₂) = G₀ ^ (d - m_uv) * G₂`);
   - `Q₂ ∣ G₀ * (numJac M R₁ R₂)(F₁, F₂)` via `2 × 2` Cramer–Bézout elimination across the
     Keller dual derivations `(D₀, D₁)`;
   - `Q₂ = bivHomog (deg W₀) W₀ G₀ W₁ * Q_γ` with `bivHomog (deg W₀) W₀ G₀ W₁ ∣ (numJac M R₁ R₂)(F₁, F₂)`
     and `φ(γ) = - Q_γ / (G₀ ^ (d - 1 - deg W₀) * G₂)`;
   - `¬ IsUnit Q₂` unconditionally across **all** `φ, Ψ ∈ Cr₂(L)`;
   - `Squarefree M ⟹ IsRelPrime G₀ Q₂ ∧ Q₂ ∣ (numJac M R₁ R₂)(F₁, F₂)`.
3. **Unconditional Exclusions of Higher-Degree Non-`PGL₃` Post-Cremona Families Against
   Arbitrary Pre-Cremona `Φ ∈ Cr₂(K)`**:
   - **Noether–Castelnuovo Standard Quadratic Cremona Involution**: excludes **100% of `Φ ∈ Cr₂(K)`**
     against `Ψ_Cr(U, V) = (1 / U, 1 / V)` and all pre-`Aff₂(K)` / post-`Aut(𝔸²_K)` conjugates
     `(1 / L₁(U, V), 1 / L₂(U, V))`;
   - **Quadratic De Jonquières Projective-Fiber Post-Cremona (Non-Squarefree `M = u₁²`)**: excludes
     **100% of `Φ ∈ Cr₂(K)`** against `Ψ(U, V) = (1 / U, (V + P(U)) / U²)` (`deg P ≤ 2`) and all
     pre-`Aff₂(K)` / post-`Aut(𝔸²_K)` conjugates across all curve degrees.
4. **Complete Two-Sided Cremona Pole-Cancellation Polynomial Witness**:
   constructs an explicit odd-Jacobian-order non-bi-fibered oblique `Φ ∈ Cr₂(K)` and cubic-degree
   rational post-Cremona `Ψ₃(U, V) = (1 / U, V / U³)` on `(p, q) = (w + 1, (w + 1)³)` whose
   composition `F = Ψ₃ ∘ T ∘ Φ` cancels **100% of denominators** into `K[x, y]²`
   (`F₁ = x y`, `F₂ = (x³ y² - 1)² (2 x³ y² + 1)`), failing `[F₁, F₂] ∈ Kˣ` solely via the
   predicted Wronskian Jacobian factor `x³ y² - 1`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

/-! ### 1. Bivariate Homogenization, Euler Derivation Law, and Exact Velocity–Wronskian Degrees -/

section BivHomogAndDegreeLaws

theorem bivHomog_scale {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) (G₀ G₁ W₁ : MvPolynomial (Fin 2) R) :
    bivHomog n f (G₀ * G₁) (G₁ * W₁) = G₁ ^ n * bivHomog n f G₀ W₁ := by
  unfold bivHomog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, mul_pow]
  have hpow : G₁ ^ (n - k) * G₁ ^ k = G₁ ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  calc MvPolynomial.C (f.coeff k) * (G₀ ^ (n - k) * G₁ ^ (n - k)) * (G₁ ^ k * W₁ ^ k)
      = (G₁ ^ (n - k) * G₁ ^ k) * (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ k) := by
        ring
    _ = G₁ ^ n * (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ k) := by rw [hpow]

theorem bivHomog_raise_deg {R : Type*} [CommRing R]
    {m n : ℕ} (hmn : m ≤ n) {f : Polynomial R} (hf : f.natDegree ≤ m)
    (G₀ W₁ : MvPolynomial (Fin 2) R) :
    bivHomog n f G₀ W₁ = G₀ ^ (n - m) * bivHomog m f G₀ W₁ := by
  unfold bivHomog
  have hsplit : n + 1 = (m + 1) + (n - m) := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail :
      ∑ j ∈ Finset.range (n - m),
        MvPolynomial.C (f.coeff (m + 1 + j)) * G₀ ^ (n - (m + 1 + j)) * W₁ ^ (m + 1 + j) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hgt : f.natDegree < m + 1 + j := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul, zero_mul]
  rw [htail, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp : n - k = (n - m) + (m - k) := by omega
  rw [hexp, pow_add]
  ring

theorem bivHomog_frac_eval {K : Type*} [Field K]
    (n : ℕ) (f : Polynomial K) (hdeg : f.natDegree ≤ n)
    {G₀ : MvPolynomial (Fin 2) K} (hG₀ : G₀ ≠ 0) (W₁ : MvPolynomial (Fin 2) K) :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    am (bivHomog n f G₀ W₁) = (am G₀) ^ n * Polynomial.aeval (am W₁ / am G₀) f := by
  intro am
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hG₀F : am G₀ ≠ 0 := fun h0 => hG₀ (hinj (h0.trans (map_zero am).symm))
  unfold bivHomog
  rw [map_sum, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' (algebraMap K _) (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hG₀kF : (am G₀) ^ k ≠ 0 := pow_ne_zero k hG₀F
  have hC : am (MvPolynomial.C (f.coeff k)) = algebraMap K _ (f.coeff k) := by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
  rw [map_mul, map_mul, map_pow, map_pow, hC, div_pow]
  have hsplit : (am G₀) ^ n = (am G₀) ^ (n - k) * (am G₀) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  rw [hsplit]
  calc algebraMap K _ (f.coeff k) * (am G₀) ^ (n - k) * (am W₁) ^ k
      = (am G₀) ^ (n - k) * (algebraMap K _ (f.coeff k) *
          ((am W₁) ^ k / (am G₀) ^ k * (am G₀) ^ k)) := by
        rw [div_mul_cancel₀ _ hG₀kF]; ring
    _ = (am G₀) ^ (n - k) * (am G₀) ^ k *
          (algebraMap K _ (f.coeff k) * ((am W₁) ^ k / (am G₀) ^ k)) := by ring

theorem bivHomog_mod_first_arg {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) (G₀ W₁ : MvPolynomial (Fin 2) R) :
    G₀ ∣ (bivHomog n f G₀ W₁ - MvPolynomial.C (f.coeff n) * W₁ ^ n) := by
  unfold bivHomog
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum (fun k hk => ?_)
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hexp : n - k = (n - k - 1) + 1 := by omega
  rw [hexp, pow_succ]
  exact ⟨MvPolynomial.C (f.coeff k) * G₀ ^ (n - k - 1) * W₁ ^ k, by ring⟩

theorem bivHomog_mod_linear_factor {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) (hdeg : f.natDegree ≤ n)
    (G₀ W₁ : MvPolynomial (Fin 2) R) (β : R) :
    (W₁ - MvPolynomial.C β * G₀) ∣
      (bivHomog n f G₀ W₁ - MvPolynomial.C (f.eval β) * G₀ ^ n) := by
  unfold bivHomog
  have heval : MvPolynomial.C (f.eval β) * G₀ ^ n =
      ∑ k ∈ Finset.range (n + 1),
        MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * (MvPolynomial.C β * G₀) ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_pow, mul_pow]
    have hpow : G₀ ^ (n - k) * G₀ ^ k = G₀ ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    calc MvPolynomial.C (f.coeff k) * (MvPolynomial.C β) ^ k * G₀ ^ n
        = MvPolynomial.C (f.coeff k) * (MvPolynomial.C β) ^ k * (G₀ ^ (n - k) * G₀ ^ k) := by
          rw [hpow]
      _ = MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * ((MvPolynomial.C β) ^ k * G₀ ^ k) := by
          ring
  rw [heval, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun k _ => ?_)
  have hsub_eq :
      MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ k -
        MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * (MvPolynomial.C β * G₀) ^ k =
      MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * (W₁ ^ k - (MvPolynomial.C β * G₀) ^ k) := by
    ring
  rw [hsub_eq]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow W₁ (MvPolynomial.C β * G₀) k) _

private theorem derivation_pow_mvPoly {R : Type*} [CommRing R]
    (D : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R))
    (A : MvPolynomial (Fin 2) R) (k : ℕ) :
    D (A ^ k) = ((k : ℕ) : MvPolynomial (Fin 2) R) * A ^ (k - 1) * D A := by
  induction k with
  | zero =>
    rw [pow_zero, Derivation.map_one_eq_zero, Nat.cast_zero, zero_mul, zero_mul]
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ m' =>
      rw [pow_succ A (m' + 1), Derivation.leibniz, ih]
      simp only [smul_eq_mul, Nat.add_sub_cancel]
      have hpow : A ^ m' * A = A ^ (m' + 1) := (pow_succ A m').symm
      push_cast
      calc A ^ (m' + 1) * D A + A * ((((m' : MvPolynomial (Fin 2) R) + 1) * A ^ m') * D A)
          = A ^ (m' + 1) * D A + ((m' : MvPolynomial (Fin 2) R) + 1) * (A ^ m' * A) * D A := by
            ring
        _ = ((m' : MvPolynomial (Fin 2) R) + 1 + 1) * A ^ (m' + 1) * D A := by
            rw [hpow]; ring

/-- **Universal Euler Homogeneous Derivation Identity**:
for any `R`-derivation `D` on `MvPolynomial (Fin 2) R` and `n ≥ 1`,
`G₀ · D(bivHomog n f G₀ W₁) = n · (D G₀) · bivHomog n f G₀ W₁ + (G₀ D W₁ - W₁ D G₀) · bivHomog (n - 1) f' G₀ W₁`. -/
theorem derivation_bivHomog_euler {R : Type*} [CommRing R]
    (D : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R))
    (n : ℕ) (hn : 1 ≤ n) (f : Polynomial R) (G₀ W₁ : MvPolynomial (Fin 2) R) :
    G₀ * D (bivHomog n f G₀ W₁) =
      ((n : ℕ) : MvPolynomial (Fin 2) R) * D G₀ * bivHomog n f G₀ W₁ +
        (G₀ * D W₁ - W₁ * D G₀) * bivHomog (n - 1) f.derivative G₀ W₁ := by
  have hD_C : ∀ c : R, D (MvPolynomial.C c) = 0 := fun c => by
    rw [← MvPolynomial.algebraMap_eq]
    exact D.map_algebraMap c
  have hLHS :
      G₀ * D (bivHomog n f G₀ W₁) =
        ∑ k ∈ Finset.range (n + 1),
          (((n - k : ℕ) : MvPolynomial (Fin 2) R) * D G₀ *
            (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ k) +
          ((k : ℕ) : MvPolynomial (Fin 2) R) * G₀ * D W₁ *
            (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ (k - 1))) := by
    unfold bivHomog
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Derivation.leibniz, Derivation.leibniz, hD_C, smul_zero, add_zero,
      derivation_pow_mvPoly D G₀ (n - k), derivation_pow_mvPoly D W₁ k]
    simp only [smul_eq_mul]
    by_cases hkn : k = n
    · subst hkn
      simp only [Nat.sub_self, pow_zero, Nat.cast_zero, zero_mul, zero_add]
      ring
    · have hpos : n - k = (n - k - 1) + 1 := by omega
      have hGpow : G₀ * G₀ ^ (n - k - 1) = G₀ ^ (n - k) := by
        nth_rw 2 [hpos]; rw [pow_succ]; ring
      calc G₀ * (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) *
              (((k : ℕ) : MvPolynomial (Fin 2) R) * W₁ ^ (k - 1) * D W₁) +
              W₁ ^ k * (MvPolynomial.C (f.coeff k) *
              (((n - k : ℕ) : MvPolynomial (Fin 2) R) * G₀ ^ (n - k - 1) * D G₀)))
          = ((n - k : ℕ) : MvPolynomial (Fin 2) R) * D G₀ *
              (MvPolynomial.C (f.coeff k) * (G₀ * G₀ ^ (n - k - 1)) * W₁ ^ k) +
            ((k : ℕ) : MvPolynomial (Fin 2) R) * G₀ * D W₁ *
              (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ (k - 1)) := by ring
        _ = _ := by rw [hGpow]
  have hderiv_sum :
      (G₀ * D W₁ - W₁ * D G₀) * bivHomog (n - 1) f.derivative G₀ W₁ =
        ∑ k ∈ Finset.range (n + 1),
          (((k : ℕ) : MvPolynomial (Fin 2) R) * G₀ * D W₁ *
            (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ (k - 1)) -
          ((k : ℕ) : MvPolynomial (Fin 2) R) * D G₀ *
            (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ k)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, sub_self, add_zero]
    unfold bivHomog
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [Polynomial.coeff_derivative]
    have hexp : n - 1 - j = n - (j + 1) := by omega
    have hcast_j1 : MvPolynomial.C ((j : R) + 1) =
        ((j + 1 : ℕ) : MvPolynomial (Fin 2) R) := by
      rw [MvPolynomial.C_add, map_natCast, map_one]; push_cast; rfl
    have hC_j1 : MvPolynomial.C (f.coeff (j + 1) * ((j : R) + 1)) =
        MvPolynomial.C (f.coeff (j + 1)) * ((j + 1 : ℕ) : MvPolynomial (Fin 2) R) := by
      rw [MvPolynomial.C_mul, hcast_j1]
    rw [hexp, hC_j1, Nat.add_sub_cancel]
    have hW_step : W₁ * W₁ ^ j = W₁ ^ (j + 1) := by rw [pow_succ]; ring
    calc (G₀ * D W₁ - W₁ * D G₀) *
          (MvPolynomial.C (f.coeff (j + 1)) * ((j + 1 : ℕ) : MvPolynomial (Fin 2) R) *
            G₀ ^ (n - (j + 1)) * W₁ ^ j)
        = ((j + 1 : ℕ) : MvPolynomial (Fin 2) R) * G₀ * D W₁ *
            (MvPolynomial.C (f.coeff (j + 1)) * G₀ ^ (n - (j + 1)) * W₁ ^ j) -
          ((j + 1 : ℕ) : MvPolynomial (Fin 2) R) * D G₀ *
            (MvPolynomial.C (f.coeff (j + 1)) * G₀ ^ (n - (j + 1)) * (W₁ * W₁ ^ j)) := by ring
      _ = _ := by rw [hW_step]
  rw [hLHS, hderiv_sum]
  unfold bivHomog
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hadd_nk : ((n - k : ℕ) : MvPolynomial (Fin 2) R) + (k : MvPolynomial (Fin 2) R) =
      (n : MvPolynomial (Fin 2) R) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hk_le]
  calc ((n - k : ℕ) : MvPolynomial (Fin 2) R) * D G₀ *
        (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ k) +
        ((k : ℕ) : MvPolynomial (Fin 2) R) * G₀ * D W₁ *
          (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ (k - 1))
      = (((n - k : ℕ) : MvPolynomial (Fin 2) R) + (k : MvPolynomial (Fin 2) R)) * D G₀ *
          (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ k) +
        (((k : ℕ) : MvPolynomial (Fin 2) R) * G₀ * D W₁ *
          (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ (k - 1)) -
        ((k : ℕ) : MvPolynomial (Fin 2) R) * D G₀ *
          (MvPolynomial.C (f.coeff k) * G₀ ^ (n - k) * W₁ ^ k)) := by ring
    _ = _ := by rw [hadd_nk]

theorem isRelPrime_bivHomog_of_coeff_ne_zero {K : Type*} [Field K]
    {n : ℕ} {f : Polynomial K} (hfn : f.coeff n ≠ 0)
    {G₀ W₁ : MvPolynomial (Fin 2) K} (hrel : IsRelPrime G₀ W₁) :
    IsRelPrime G₀ (bivHomog n f G₀ W₁) := by
  intro d hdG hdB
  by_contra hd_nu
  have hd_ne : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hdG hdB
    have hdiff := bivHomog_mod_first_arg n f G₀ W₁
    rw [hdB, hdG, zero_dvd_iff, zero_sub, neg_eq_zero] at hdiff
    rcases mul_eq_zero.mp hdiff with hC | hWpow
    · exact hfn (MvPolynomial.C_eq_zero.mp hC)
    · have hW0 : W₁ = 0 := eq_zero_of_pow_eq_zero hWpow
      rw [hdG, hW0] at hrel
      exact hd_nu (hrel dvd_rfl dvd_rfl)
  obtain ⟨ϖ, hϖ_irr, hϖ_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
  have hϖ_G : ϖ ∣ G₀ := dvd_trans hϖ_d hdG
  have hϖ_B : ϖ ∣ bivHomog n f G₀ W₁ := dvd_trans hϖ_d hdB
  have hϖ_diff := dvd_trans hϖ_G (bivHomog_mod_first_arg n f G₀ W₁)
  have hϖ_top : ϖ ∣ MvPolynomial.C (f.coeff n) * W₁ ^ n := by
    have : MvPolynomial.C (f.coeff n) * W₁ ^ n =
        bivHomog n f G₀ W₁ - (bivHomog n f G₀ W₁ - MvPolynomial.C (f.coeff n) * W₁ ^ n) := by
      ring
    rw [this]; exact dvd_sub hϖ_B hϖ_diff
  rcases hϖ_irr.prime.dvd_or_dvd hϖ_top with hC | hWpow
  · exact hϖ_irr.not_isUnit
      (isUnit_of_dvd_unit hC
        ⟨Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hfn), rfl⟩)
  · exact hϖ_irr.not_isUnit (hrel hϖ_G (hϖ_irr.prime.dvd_of_dvd_pow hWpow))

/-- **Unconditional Coprimality of Homogenized Primitive Velocity**:
for any primitive velocity pair `(u₀, v₀)` (`au * u₀ + bv * v₀ = 1`, `(u₀, v₀) ≠ (0, 0)`) and
coprime `(G₀, W₁)` (`G₀ ≠ 0`), `bivHomog m_uv u₀ G₀ W₁` and `bivHomog m_uv v₀ G₀ W₁`
(`m_uv = max u₀.natDegree v₀.natDegree`) are coprime in `MvPolynomial (Fin 2) K`. -/
theorem isRelPrime_bivHomog_velocity {K : Type*} [Field K]
    {u₀ v₀ au bv : Polynomial K} (hu₀ : u₀ ≠ 0) (hbez : au * u₀ + bv * v₀ = 1)
    {G₀ W₁ : MvPolynomial (Fin 2) K} (hG₀ : G₀ ≠ 0) (hrel : IsRelPrime G₀ W₁) :
    let m_uv := max u₀.natDegree v₀.natDegree
    IsRelPrime (bivHomog m_uv u₀ G₀ W₁) (bivHomog m_uv v₀ G₀ W₁) := by
  intro m_uv
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let N_ab := max au.natDegree bv.natDegree
  have hbez_hom :
      bivHomog N_ab au G₀ W₁ * bivHomog m_uv u₀ G₀ W₁ +
        bivHomog N_ab bv G₀ W₁ * bivHomog m_uv v₀ G₀ W₁ =
      G₀ ^ (N_ab + m_uv) := by
    apply hinj
    simp only [map_add, map_mul, map_pow]
    rw [bivHomog_frac_eval N_ab au (le_max_left _ _) hG₀ W₁,
      bivHomog_frac_eval N_ab bv (le_max_right _ _) hG₀ W₁,
      bivHomog_frac_eval m_uv u₀ (le_max_left _ _) hG₀ W₁,
      bivHomog_frac_eval m_uv v₀ (le_max_right _ _) hG₀ W₁]
    have hev1 : Polynomial.aeval (am W₁ / am G₀) au * Polynomial.aeval (am W₁ / am G₀) u₀ +
        Polynomial.aeval (am W₁ / am G₀) bv * Polynomial.aeval (am W₁ / am G₀) v₀ = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hbez, map_one]
    calc ((am G₀) ^ N_ab * Polynomial.aeval (am W₁ / am G₀) au) *
          ((am G₀) ^ m_uv * Polynomial.aeval (am W₁ / am G₀) u₀) +
          ((am G₀) ^ N_ab * Polynomial.aeval (am W₁ / am G₀) bv) *
          ((am G₀) ^ m_uv * Polynomial.aeval (am W₁ / am G₀) v₀)
        = (am G₀) ^ N_ab * (am G₀) ^ m_uv *
            (Polynomial.aeval (am W₁ / am G₀) au * Polynomial.aeval (am W₁ / am G₀) u₀ +
              Polynomial.aeval (am W₁ / am G₀) bv * Polynomial.aeval (am W₁ / am G₀) v₀) := by
          ring
      _ = (am G₀) ^ (N_ab + m_uv) := by rw [hev1, mul_one, ← pow_add]
  have htop_or : u₀.coeff m_uv ≠ 0 ∨ v₀.coeff m_uv ≠ 0 := by
    by_cases hcmp : v₀.natDegree ≤ u₀.natDegree
    · left
      have hm : m_uv = u₀.natDegree := max_eq_left hcmp
      rw [hm]; exact Polynomial.leadingCoeff_ne_zero.mpr hu₀
    · right
      push Not at hcmp
      have hm : m_uv = v₀.natDegree := max_eq_right (le_of_lt hcmp)
      have hv₀_ne : v₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hcmp; omega
      rw [hm]; exact Polynomial.leadingCoeff_ne_zero.mpr hv₀_ne
  intro d hdU hdV
  by_contra hd_nu
  have hdGpow : d ∣ G₀ ^ (N_ab + m_uv) := by
    rw [← hbez_hom]
    exact dvd_add (dvd_mul_of_dvd_right hdU _) (dvd_mul_of_dvd_right hdV _)
  have hd_ne : d ≠ 0 := fun h0 => pow_ne_zero (N_ab + m_uv) hG₀ (zero_dvd_iff.mp (h0 ▸ hdGpow))
  obtain ⟨ϖ, hϖ_irr, hϖ_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
  have hϖ_G : ϖ ∣ G₀ := hϖ_irr.prime.dvd_of_dvd_pow (dvd_trans hϖ_d hdGpow)
  rcases htop_or with htop_u | htop_v
  · exact hϖ_irr.not_isUnit
      (isRelPrime_bivHomog_of_coeff_ne_zero htop_u hrel hϖ_G (dvd_trans hϖ_d hdU))
  · exact hϖ_irr.not_isUnit
      (isRelPrime_bivHomog_of_coeff_ne_zero htop_v hrel hϖ_G (dvd_trans hϖ_d hdV))

theorem exists_list_linear_factors_algClosed
    {L : Type*} [Field L] [IsAlgClosed L]
    (f : Polynomial L) (hf : f ≠ 0) :
    ∃ S : List L,
      S.length = f.natDegree ∧
      f = Polynomial.C f.leadingCoeff *
        (S.map (fun β => Polynomial.X - Polynomial.C β)).prod := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hdeg0 : f.degree = 0
    · have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hdeg0
      have hnd0 : f.natDegree = 0 := by rw [hfC, Polynomial.natDegree_C]
      refine ⟨[], by simp [← hn, hnd0], ?_⟩
      rw [List.map_nil, List.prod_nil, mul_one]
      nth_rw 1 [hfC]
      rw [Polynomial.leadingCoeff, hnd0]
    · obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root f hdeg0
      obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hβ
      have hQ_ne : Q ≠ 0 := fun h0 => hf (by simp [hQ, h0])
      have hX_ne : (Polynomial.X - Polynomial.C β : Polynomial L) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero β
      have hnd : f.natDegree = 1 + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul hX_ne hQ_ne, Polynomial.natDegree_X_sub_C]
      obtain ⟨S', hS'_len, hQ_eq⟩ := ih Q.natDegree (by rw [← hn, hnd]; omega) Q hQ_ne rfl
      have hlc : f.leadingCoeff = Q.leadingCoeff := by
        rw [hQ, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul]
      refine ⟨β :: S', ?_, ?_⟩
      · simp [hS'_len]; omega
      · rw [List.map_cons, List.prod_cons, hlc, hQ]
        nth_rw 1 [hQ_eq]
        ring

theorem bivHomog_linear_factors_prod {L : Type*} [Field L]
    (n : ℕ) (c : L) (S : List L) (hlen : S.length ≤ n)
    {G₀ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0) (W₁ : MvPolynomial (Fin 2) L) :
    bivHomog n (Polynomial.C c * (S.map (fun β => Polynomial.X - Polynomial.C β)).prod) G₀ W₁ =
      MvPolynomial.C c * G₀ ^ (n - S.length) *
        (S.map (fun β => W₁ - MvPolynomial.C β * G₀)).prod := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hG₀F : am G₀ ≠ 0 := fun h0 => hG₀ (hinj (h0.trans (map_zero am).symm))
  have hprod_info : ∀ T : List L,
      (T.map (fun β => Polynomial.X - Polynomial.C β)).prod ≠ 0 ∧
      (T.map (fun β => Polynomial.X - Polynomial.C β)).prod.natDegree = T.length := by
    intro T
    induction T with
    | nil => simp
    | cons β S' ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      have hX : (Polynomial.X - Polynomial.C β : Polynomial L) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero β
      refine ⟨mul_ne_zero hX ih.1, ?_⟩
      rw [Polynomial.natDegree_mul hX ih.1, Polynomial.natDegree_X_sub_C, ih.2]
      omega
  have hdeg_f :
      (Polynomial.C c * (S.map (fun β => Polynomial.X - Polynomial.C β)).prod).natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [(hprod_info S).2]; exact hlen
  apply hinj
  rw [bivHomog_frac_eval n _ hdeg_f hG₀ W₁, map_mul, Polynomial.aeval_C]
  have hlist_eval : ∀ T : List L,
      (am G₀) ^ T.length *
        Polynomial.aeval (am W₁ / am G₀)
          (T.map (fun β => Polynomial.X - Polynomial.C β)).prod =
      am ((T.map (fun β => W₁ - MvPolynomial.C β * G₀)).prod) := by
    intro T
    induction T with
    | nil => simp
    | cons β S' ih =>
      rw [List.length_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        pow_succ, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_mul, ← ih]
      have hCβ : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) β =
          am (MvPolynomial.C β) := by
        rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
      rw [hCβ, map_sub, map_mul]
      have hstep : am G₀ * (am W₁ / am G₀ - am (MvPolynomial.C β)) =
          am W₁ - am (MvPolynomial.C β) * am G₀ := by
        rw [mul_sub, mul_div_cancel₀ _ hG₀F]; ring
      linear_combination
        (Polynomial.aeval (am W₁ / am G₀)
          (S'.map (fun β => Polynomial.X - Polynomial.C β)).prod) *
          (am G₀) ^ S'.length * hstep
  have hCc : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) c = am (MvPolynomial.C c) := by
    rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
  have hsplit : (am G₀) ^ n = (am G₀) ^ (n - S.length) * (am G₀) ^ S.length := by
    rw [← pow_add, Nat.sub_add_cancel hlen]
  rw [hCc, hsplit, map_mul, map_mul, map_pow]
  calc (am G₀) ^ (n - S.length) * (am G₀) ^ S.length *
        (am (MvPolynomial.C c) *
          Polynomial.aeval (am W₁ / am G₀)
            (S.map (fun β => Polynomial.X - Polynomial.C β)).prod)
      = am (MvPolynomial.C c) * (am G₀) ^ (n - S.length) *
          ((am G₀) ^ S.length *
            Polynomial.aeval (am W₁ / am G₀)
              (S.map (fun β => Polynomial.X - Polynomial.C β)).prod) := by ring
    _ = am (MvPolynomial.C c) * (am G₀) ^ (n - S.length) *
          am ((S.map (fun β => W₁ - MvPolynomial.C β * G₀)).prod) := by rw [hlist_eval S]

private theorem wronskian_natDegree_of_lt {K : Type*} [Field K] [CharZero K]
    {u₀ v₀ : Polynomial K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hlt : u₀.natDegree < v₀.natDegree) :
    (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree = u₀.natDegree + v₀.natDegree - 1 := by
  let du := u₀.natDegree
  let dv := v₀.natDegree
  have hdv_pos : 1 ≤ dv := by omega
  have hv'_ne : v₀.derivative ≠ 0 := by
    intro h0
    have hc := eq_C_of_derivative_eq_zero h0
    have : v₀.natDegree = 0 := by rw [hc, Polynomial.natDegree_C]
    omega
  obtain ⟨_, hv'_deg, hv'_lc⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hv'_ne
  have huv'_deg : (u₀ * v₀.derivative).natDegree = du + dv - 1 := by
    rw [Polynomial.natDegree_mul hu₀ hv'_ne, hv'_deg]; omega
  by_cases hdu0 : du = 0
  · have hu_C : u₀ = Polynomial.C (u₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdu0
    have hu'0 : u₀.derivative = 0 := by rw [hu_C, Polynomial.derivative_C]
    rw [hu'0, mul_zero, sub_zero, huv'_deg]
  · have hu'_ne : u₀.derivative ≠ 0 := fun h0 => by
      have hc := eq_C_of_derivative_eq_zero h0
      have : du = 0 := by dsimp [du]; rw [hc, Polynomial.natDegree_C]
      omega
    obtain ⟨_, hu'_deg, hu'_lc⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hu'_ne
    have hvu'_deg : (v₀ * u₀.derivative).natDegree = du + dv - 1 := by
      rw [Polynomial.natDegree_mul hv₀ hu'_ne, hu'_deg]; omega
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      rw [huv'_deg, hvu'_deg, max_self]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_sub]
      have hc1 : (u₀ * v₀.derivative).coeff (du + dv - 1) =
          u₀.leadingCoeff * (v₀.leadingCoeff * (dv : K)) := by
        rw [← huv'_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, hv'_lc]
      have hc2 : (v₀ * u₀.derivative).coeff (du + dv - 1) =
          v₀.leadingCoeff * (u₀.leadingCoeff * (du : K)) := by
        rw [← hvu'_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, hu'_lc]
      rw [hc1, hc2]
      have hfac :
          u₀.leadingCoeff * (v₀.leadingCoeff * (dv : K)) -
            v₀.leadingCoeff * (u₀.leadingCoeff * (du : K)) =
          ((dv : K) - (du : K)) * (u₀.leadingCoeff * v₀.leadingCoeff) := by ring
      rw [hfac]
      have hdiff_ne : (dv : K) - (du : K) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (by omega : dv ≠ du))
      exact mul_ne_zero hdiff_ne
        (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hu₀)
          (Polynomial.leadingCoeff_ne_zero.mpr hv₀))

/-- **Exact Velocity–Wronskian Degree Laws**:
for any non-collinear curve `(p, q)` with primitive tangent-parallel velocity `(u₀, v₀)`
(`au * u₀ + bv * v₀ = 1`, `u₀ ≠ 0`), setting `d = (v₀ * p - u₀ * q).natDegree`,
`m_uv = max u₀.natDegree v₀.natDegree`, and `W₀ = u₀ * v₀.derivative - v₀ * u₀.derivative`:
1. `1 ≤ m_uv` and `m_uv ≤ d - 1`;
2. `W₀.natDegree + 2 ≤ d` (so `W₀.natDegree ≤ d - 2`);
3. `m_uv - 1 ≤ W₀.natDegree` (so `2 ≤ m_uv → 1 ≤ W₀.natDegree` and `2 * m_uv - 1 ≥ W₀.natDegree`);
4. `p.natDegree ≤ d - 1 + m_uv - W₀.natDegree` and `q.natDegree ≤ d - 1 + m_uv - W₀.natDegree`;
5. if `u₀.natDegree < m_uv` and `d - m_uv = 1`, then `u₀.natDegree = 0`. -/
theorem exact_velocity_wronskian_degree_laws {K : Type*} [Field K] [CharZero K]
    {p q u₀ v₀ au bv : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀)
    (hu₀ : u₀ ≠ 0) (hbez : au * u₀ + bv * v₀ = 1) :
    let d := (v₀ * p - u₀ * q).natDegree
    let m_uv := max u₀.natDegree v₀.natDegree
    let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
    (1 ≤ m_uv ∧ m_uv ≤ d - 1) ∧
    W₀.natDegree + 2 ≤ d ∧
    (m_uv - 1 ≤ W₀.natDegree ∧ W₀.natDegree ≤ 2 * m_uv - 1) ∧
    (p.natDegree ≤ d - 1 + m_uv - W₀.natDegree ∧
      q.natDegree ≤ d - 1 + m_uv - W₀.natDegree) ∧
    (u₀.natDegree < m_uv → d - m_uv = 1 → u₀.natDegree = 0) := by
  intro d m_uv W₀
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hp'_ne : p.derivative ≠ 0 := fun h0 => hwr (by rw [h0]; simp)
  have hq'_ne : q.derivative ≠ 0 := fun h0 => hwr (by rw [h0]; simp)
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hpar
    exact mul_ne_zero hq'_ne hu₀ hpar.symm
  obtain ⟨_, hgt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  have hm_pos : 1 ≤ m_uv := by
    by_contra hle
    have hm0 : m_uv = 0 := Nat.eq_zero_of_not_pos hle
    have hu0 : u₀ = Polynomial.C (u₀.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hm0 ▸ le_max_left _ _))
    have hv0 : v₀ = Polynomial.C (v₀.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hm0 ▸ le_max_right _ _))
    apply hW₀_ne
    dsimp [W₀]
    rw [hu0, hv0, Polynomial.derivative_C, Polynomial.derivative_C, mul_zero, mul_zero, sub_self]
  have hm_le : m_uv ≤ d - 1 := by
    change max u₀.natDegree v₀.natDegree ≤ (v₀ * p - u₀ * q).natDegree - 1
    omega
  have hW₀_upper : W₀.natDegree ≤ 2 * m_uv - 1 := by
    dsimp [W₀]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : u₀.natDegree ≤ m_uv := le_max_left _ _
      have h2 : v₀.derivative.natDegree ≤ m_uv - 1 :=
        le_trans (Polynomial.natDegree_derivative_le v₀) (by have := le_max_right u₀.natDegree v₀.natDegree; omega)
      omega
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : v₀.natDegree ≤ m_uv := le_max_right _ _
      have h2 : u₀.derivative.natDegree ≤ m_uv - 1 :=
        le_trans (Polynomial.natDegree_derivative_le u₀) (by have := le_max_left u₀.natDegree v₀.natDegree; omega)
      omega
  have hcop_uv : IsCoprime u₀ v₀ := ⟨au, bv, hbez⟩
  have hu_dvd_p' : u₀ ∣ p.derivative := by
    refine hcop_uv.dvd_of_dvd_mul_right ?_
    rw [hpar]; exact dvd_mul_left u₀ q.derivative
  rcases hu_dvd_p' with ⟨h, hp'_fac⟩
  have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hp'_fac ▸ hp'_ne)
  have hq'_fac : q.derivative = v₀ * h := by
    apply mul_right_cancel₀ hu₀
    calc q.derivative * u₀ = p.derivative * v₀ := hpar.symm
      _ = (u₀ * h) * v₀ := by rw [hp'_fac]
      _ = (v₀ * h) * u₀ := by ring
  have hp_ne : p ≠ 0 := fun h0 => hp'_ne (by rw [h0, Polynomial.derivative_zero])
  have hq_ne : q ≠ 0 := fun h0 => hq'_ne (by rw [h0, Polynomial.derivative_zero])
  have hp_deg : p.natDegree = u₀.natDegree + h.natDegree + 1 := by
    obtain ⟨hp_pos, hp'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hp'_ne
    rw [hp'_fac, Polynomial.natDegree_mul hu₀ hh_ne] at hp'_deg
    omega
  have hq_deg : q.natDegree = v₀.natDegree + h.natDegree + 1 := by
    obtain ⟨hq_pos, hq'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hq'_ne
    rw [hq'_fac, Polynomial.natDegree_mul hv₀_ne hh_ne] at hq'_deg
    omega
  -- Helper for unequal velocity degrees:
  have hunequal : ∀ {p₁ q₁ u₁ v₁ : Polynomial K},
      u₁ ≠ 0 → v₁ ≠ 0 → p₁ ≠ 0 → q₁ ≠ 0 →
      p₁.derivative * v₁ = q₁.derivative * u₁ →
      u₁.natDegree < v₁.natDegree →
      p₁.natDegree = u₁.natDegree + h.natDegree + 1 →
      q₁.natDegree = v₁.natDegree + h.natDegree + 1 →
      (u₁ * v₁.derivative - v₁ * u₁.derivative).natDegree = u₁.natDegree + v₁.natDegree - 1 ∧
      (v₁ * p₁ - u₁ * q₁).natDegree = u₁.natDegree + v₁.natDegree + h.natDegree + 1 := by
    intro p₁ q₁ u₁ v₁ hu₁ hv₁ hp₁ hq₁ hpar₁ hlt₁ hp₁_d hq₁_d
    have hW₁_d := wronskian_natDegree_of_lt hu₁ hv₁ hlt₁
    refine ⟨hW₁_d, ?_⟩
    let g₁ := v₁ * p₁ - u₁ * q₁
    have hg₁_le : g₁.natDegree ≤ u₁.natDegree + v₁.natDegree + h.natDegree + 1 := by
      dsimp [g₁]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_mul hv₁ hp₁, hp₁_d]; omega
      · rw [Polynomial.natDegree_mul hu₁ hq₁, hq₁_d]; omega
    have hg₁'_eq : g₁.derivative = v₁.derivative * p₁ - u₁.derivative * q₁ := by
      dsimp [g₁]
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul]
      linear_combination hpar₁
    have hWp₁ : (u₁ * v₁.derivative - v₁ * u₁.derivative) * p₁ =
        u₁ * g₁.derivative - u₁.derivative * g₁ := by
      dsimp [g₁]; rw [hg₁'_eq]; ring
    have hW₁_ne : u₁ * v₁.derivative - v₁ * u₁.derivative ≠ 0 := by
      intro h0
      have h0d : (u₁ * v₁.derivative - v₁ * u₁.derivative).natDegree = 0 := by
        rw [h0, Polynomial.natDegree_zero]
      by_cases hdu1 : u₁.natDegree = 0
      · by_cases hdv1 : v₁.natDegree = 1
        · have hu1_C := Polynomial.eq_C_of_natDegree_eq_zero hdu1
          have hu1' : u₁.derivative = 0 := by rw [hu1_C, Polynomial.derivative_C]
          rw [hu1', mul_zero, sub_zero] at h0
          have hv1' : v₁.derivative ≠ 0 := fun h0' => by
            have hc := eq_C_of_derivative_eq_zero h0'
            rw [hc, Polynomial.natDegree_C] at hdv1; omega
          exact mul_ne_zero hu₁ hv1' h0
        · omega
      · omega
    have hWp₁_deg : ((u₁ * v₁.derivative - v₁ * u₁.derivative) * p₁).natDegree =
        2 * u₁.natDegree + v₁.natDegree + h.natDegree := by
      rw [Polynomial.natDegree_mul hW₁_ne hp₁, hW₁_d, hp₁_d]; omega
    have hRHS_deg : (u₁ * g₁.derivative - u₁.derivative * g₁).natDegree ≤
        u₁.natDegree + g₁.natDegree := by
      -- Notice if g₁.natDegree = 0, then g₁' = 0 and u₁' g₁ has deg ≤ u₁.natDegree - 1!
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · by_cases hg₁'0 : g₁.derivative = 0
        · simp [hg₁'0]
        · rw [Polynomial.natDegree_mul hu₁ hg₁'0]
          have := Polynomial.natDegree_derivative_le g₁
          omega
      · by_cases hu₁'0 : u₁.derivative = 0
        · simp [hu₁'0]
        · by_cases hg₁0 : g₁ = 0
          · simp [hg₁0]
          · rw [Polynomial.natDegree_mul hu₁'0 hg₁0]
            have := Polynomial.natDegree_derivative_le u₁
            omega
    have hg₁_pos : 1 ≤ g₁.natDegree := by
      by_contra hle0
      have hg₁_0 : g₁.natDegree = 0 := Nat.eq_zero_of_not_pos hle0
      have hg₁_C := Polynomial.eq_C_of_natDegree_eq_zero hg₁_0
      have hg₁'_0 : g₁.derivative = 0 := by rw [hg₁_C, Polynomial.derivative_C]
      have hRHS_lt : (u₁ * g₁.derivative - u₁.derivative * g₁).natDegree ≤ u₁.natDegree := by
        rw [hg₁'_0, mul_zero, zero_sub, Polynomial.natDegree_neg]
        by_cases hu₁'0 : u₁.derivative = 0
        · simp [hu₁'0]
        · by_cases hg₁0 : g₁ = 0
          · simp [hg₁0]
          · rw [Polynomial.natDegree_mul hu₁'0 hg₁0, hg₁_0]
            exact le_trans (Polynomial.natDegree_derivative_le u₁) (by omega)
      rw [hWp₁] at hWp₁_deg
      omega
    have hRHS_deg' : (u₁ * g₁.derivative - u₁.derivative * g₁).natDegree ≤
        u₁.natDegree + g₁.natDegree - 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · by_cases hg₁'0 : g₁.derivative = 0
        · simp [hg₁'0]
        · rw [Polynomial.natDegree_mul hu₁ hg₁'0]
          obtain ⟨_, hg₁'_d, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hg₁'0
          omega
      · by_cases hu₁'0 : u₁.derivative = 0
        · simp [hu₁'0]
        · by_cases hg₁0 : g₁ = 0
          · simp [hg₁0]
          · rw [Polynomial.natDegree_mul hu₁'0 hg₁0]
            obtain ⟨_, hu₁'_d, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hu₁'0
            omega
    have hg₁_ge : u₁.natDegree + v₁.natDegree + h.natDegree + 1 ≤ g₁.natDegree := by
      have hle_wp : ((u₁ * v₁.derivative - v₁ * u₁.derivative) * p₁).natDegree ≤
          u₁.natDegree + g₁.natDegree - 1 := by
        rw [hWp₁]; exact hRHS_deg'
      rw [hWp₁_deg] at hle_wp
      omega
    exact le_antisymm hg₁_le hg₁_ge
  rcases lt_trichotomy u₀.natDegree v₀.natDegree with hlt | heq | hgt_uv
  · obtain ⟨hW_eq, hd_eq⟩ := hunequal hu₀ hv₀_ne hp_ne hq_ne hpar hlt hp_deg hq_deg
    have hm_eq : m_uv = v₀.natDegree := max_eq_right (le_of_lt hlt)
    refine ⟨⟨hm_pos, hm_le⟩, ?_, ⟨?_, hW₀_upper⟩, ⟨?_, ?_⟩, ?_⟩
    · dsimp [W₀, d]; omega
    · dsimp [W₀]; omega
    · dsimp [W₀, d]; omega
    · dsimp [W₀, d]; omega
    · intro _ hd_sub; dsimp [d] at hd_sub; omega
  · -- Equal degrees: shear v₁ = v₀ - C c * u₀ so v₁.natDegree < u₀.natDegree!
    let c : K := v₀.leadingCoeff / u₀.leadingCoeff
    let v₁ : Polynomial K := v₀ - Polynomial.C c * u₀
    have hu_lc_ne : u₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hu₀
    have hv₁_ne : v₁ ≠ 0 := by
      intro h0
      have hv_eq : v₀ = Polynomial.C c * u₀ := sub_eq_zero.mp h0
      apply hW₀_ne
      dsimp [W₀]
      rw [hv_eq, Polynomial.derivative_C_mul]
      ring
    have hv₁_lt : v₁.natDegree < u₀.natDegree := by
      have hle : v₁.natDegree ≤ u₀.natDegree := by
        dsimp [v₁]
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq heq.symm) ?_)
        exact Polynomial.natDegree_C_mul_le c u₀
      refine lt_of_le_of_ne hle (fun heq₁ => ?_)
      have hlc₁ : v₁.coeff u₀.natDegree ≠ 0 := by
        rw [← heq₁]; exact Polynomial.leadingCoeff_ne_zero.mpr hv₁_ne
      apply hlc₁
      dsimp [v₁, c]
      have hcv : v₀.coeff u₀.natDegree = v₀.leadingCoeff := by
        rw [heq, Polynomial.leadingCoeff]
      have hcu : u₀.coeff u₀.natDegree = u₀.leadingCoeff := rfl
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcv, hcu,
        div_mul_cancel₀ _ hu_lc_ne, sub_self]
    let q₁ : Polynomial K := q - Polynomial.C c * p
    have hq₁'_fac : q₁.derivative = v₁ * h := by
      dsimp [q₁, v₁]
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, hq'_fac, hp'_fac]
      ring
    have hq₁'_ne : q₁.derivative ≠ 0 := hq₁'_fac ▸ mul_ne_zero hv₁_ne hh_ne
    have hq₁_ne : q₁ ≠ 0 := fun h0 => hq₁'_ne (by rw [h0, Polynomial.derivative_zero])
    have hq₁_deg : q₁.natDegree = v₁.natDegree + h.natDegree + 1 := by
      obtain ⟨_, h1, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hq₁'_ne
      rw [hq₁'_fac, Polynomial.natDegree_mul hv₁_ne hh_ne] at h1
      omega
    have hpar₁ : q₁.derivative * u₀ = p.derivative * v₁ := by
      rw [hq₁'_fac, hp'_fac]; ring
    obtain ⟨hW₁_eq, hd₁_eq⟩ := hunequal hv₁_ne hu₀ hq₁_ne hp_ne hpar₁ hv₁_lt hq₁_deg hp_deg
    have hW_same : W₀ = -(v₁ * u₀.derivative - u₀ * v₁.derivative) := by
      dsimp [W₀, v₁]
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul]
      ring
    have hg_same : v₀ * p - u₀ * q = -(u₀ * q₁ - v₁ * p) := by
      dsimp [q₁, v₁]; ring
    have hW_deg_eq : W₀.natDegree = v₁.natDegree + u₀.natDegree - 1 := by
      rw [hW_same, Polynomial.natDegree_neg, hW₁_eq]
    have hd_deg_eq : d = v₁.natDegree + u₀.natDegree + h.natDegree + 1 := by
      dsimp [d]; rw [hg_same, Polynomial.natDegree_neg, hd₁_eq]
    have hm_eq : m_uv = u₀.natDegree := max_eq_left (le_of_eq heq.symm)
    refine ⟨⟨hm_pos, hm_le⟩, ?_, ⟨?_, hW₀_upper⟩, ⟨?_, ?_⟩, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · intro hlt_m; omega
  · -- v₀.natDegree < u₀.natDegree: symmetric call!
    have hpar_sym : q.derivative * u₀ = p.derivative * v₀ := hpar.symm
    obtain ⟨hW_eq, hd_eq⟩ := hunequal hv₀_ne hu₀ hq_ne hp_ne hpar_sym hgt_uv hq_deg hp_deg
    have hW_neg : W₀ = -(v₀ * u₀.derivative - u₀ * v₀.derivative) := by dsimp [W₀]; ring
    have hg_neg : v₀ * p - u₀ * q = -(u₀ * q - v₀ * p) := by ring
    have hW_deg_eq : W₀.natDegree = v₀.natDegree + u₀.natDegree - 1 := by
      rw [hW_neg, Polynomial.natDegree_neg, hW_eq]
    have hd_deg_eq : d = v₀.natDegree + u₀.natDegree + h.natDegree + 1 := by
      dsimp [d]; rw [hg_neg, Polynomial.natDegree_neg, hd_eq]
    have hm_eq : m_uv = u₀.natDegree := max_eq_left (le_of_lt hgt_uv)
    refine ⟨⟨hm_pos, hm_le⟩, ?_, ⟨?_, hW₀_upper⟩, ⟨?_, ?_⟩, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · intro hlt_m; omega

end BivHomogAndDegreeLaws

/-!
## 2. Universal Reduced Sweep-Eliminant Cramer–Bézout Divisibility & Non-Unit Law
-/

section UniversalReducedEliminantAndCramerBezout

private theorem dvd_of_isRelPrime_dvd_mul_left_both {K : Type*} [Field K]
    {A B C D : MvPolynomial (Fin 2) K}
    (hrel : IsRelPrime A B) (h1 : C ∣ A * D) (h2 : C ∣ B * D) :
    C ∣ D := by
  suffices hgen : ∀ E : MvPolynomial (Fin 2) K, C ∣ A * E → C ∣ B * E → C ∣ E from
    hgen D h1 h2
  refine WfDvdMonoid.induction_on_irreducible C ?_ ?_ ?_
  · intro E h1E h2E
    rw [zero_dvd_iff] at h1E h2E ⊢
    by_contra hE
    have hA0 : A = 0 := (mul_eq_zero.mp h1E).resolve_right hE
    have hB0 : B = 0 := (mul_eq_zero.mp h2E).resolve_right hE
    rw [hA0, hB0] at hrel
    exact not_isUnit_zero (hrel dvd_rfl dvd_rfl)
  · intro u hu E _ _
    exact hu.dvd
  · intro b p _ hp ih E h1E h2E
    have hp1 : p ∣ A * E := dvd_trans (dvd_mul_right p b) h1E
    have hp2 : p ∣ B * E := dvd_trans (dvd_mul_right p b) h2E
    have hpE : p ∣ E := by
      by_contra hnpE
      have hpA : p ∣ A := (hp.prime.dvd_or_dvd hp1).resolve_right hnpE
      have hpB : p ∣ B := (hp.prime.dvd_or_dvd hp2).resolve_right hnpE
      exact hp.not_isUnit (hrel hpA hpB)
    rcases hpE with ⟨E', rfl⟩
    have hb1 : b ∣ A * E' := by
      refine (mul_dvd_mul_iff_left hp.ne_zero).mp ?_
      simpa [mul_left_comm, mul_assoc] using h1E
    have hb2 : b ∣ B * E' := by
      refine (mul_dvd_mul_iff_left hp.ne_zero).mp ?_
      simpa [mul_left_comm, mul_assoc] using h2E
    exact mul_dvd_mul_left p (ih E' hb1 hb2)

private theorem dvd_of_isRelPrime_dvd_mul_left {K : Type*} [Field K]
    {A C D : MvPolynomial (Fin 2) K}
    (hrel : IsRelPrime C A) (h1 : C ∣ A * D) :
    C ∣ D :=
  dvd_of_isRelPrime_dvd_mul_left_both hrel.symm h1 (dvd_mul_right C D)

private theorem isRelPrime_pow_left_mvPoly {K : Type*} [Field K]
    {A B : MvPolynomial (Fin 2) K} (hrel : IsRelPrime A B) (k : ℕ) :
    IsRelPrime (A ^ k) B := by
  intro d hdA hdB
  by_contra hd_nu
  have hd_ne : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hdA hdB
    have hA0 : A = 0 := eq_zero_of_pow_eq_zero hdA
    rw [hA0, hdB] at hrel
    exact hd_nu (hrel dvd_rfl dvd_rfl)
  obtain ⟨ϖ, hϖ_irr, hϖ_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
  exact hϖ_irr.not_isUnit
    (hrel (hϖ_irr.prime.dvd_of_dvd_pow (dvd_trans hϖ_d hdA)) (dvd_trans hϖ_d hdB))

private theorem squarefree_mul_of_isRelPrime_mvPoly {K : Type*} [Field K]
    {A B : MvPolynomial (Fin 2) K}
    (hA : Squarefree A) (hB : Squarefree B) (hrel : IsRelPrime A B) :
    Squarefree (A * B) := by
  intro d hd
  by_contra hd_nu
  have hd_ne : d ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_dvd_iff] at hd
    rcases mul_eq_zero.mp hd with rfl | rfl
    · exact not_squarefree_zero hA
    · exact not_squarefree_zero hB
  obtain ⟨ϖ, hϖ_irr, hϖ_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
  have hϖ_sq : ϖ * ϖ ∣ A * B := dvd_trans (mul_dvd_mul hϖ_d hϖ_d) hd
  have hϖ_one : ϖ ∣ A * B := dvd_trans (dvd_mul_right ϖ ϖ) hϖ_sq
  rcases hϖ_irr.prime.dvd_or_dvd hϖ_one with hϖA | hϖB
  · have hnϖB : ¬ (ϖ ∣ B) := fun hϖB => hϖ_irr.not_isUnit (hrel hϖA hϖB)
    rcases hϖA with ⟨A', rfl⟩
    have hϖ_rem : ϖ ∣ A' * B := by
      refine (mul_dvd_mul_iff_left hϖ_irr.ne_zero).mp ?_
      simpa [mul_assoc] using hϖ_sq
    have hϖA' : ϖ ∣ A' := (hϖ_irr.prime.dvd_or_dvd hϖ_rem).resolve_right hnϖB
    exact hϖ_irr.not_isUnit (hA ϖ (mul_dvd_mul_left ϖ hϖA'))
  · have hnϖA : ¬ (ϖ ∣ A) := fun hϖA => hϖ_irr.not_isUnit (hrel hϖA hϖB)
    rcases hϖB with ⟨B', rfl⟩
    have hϖ_rem : ϖ ∣ A * B' := by
      refine (mul_dvd_mul_iff_left hϖ_irr.ne_zero).mp ?_
      simpa [mul_left_comm, mul_assoc] using hϖ_sq
    have hϖB' : ϖ ∣ B' := (hϖ_irr.prime.dvd_or_dvd hϖ_rem).resolve_left hnϖA
    exact hϖ_irr.not_isUnit (hB ϖ (mul_dvd_mul_left ϖ hϖB'))

/-- **General Squarefreeness Preservation for Planar Keller Pairs**:
over any characteristic-zero field `K`, if `(F₁, F₂)` is a planar Keller pair and
`M ∈ K[u₁, u₂]` is squarefree, then `M(F₁, F₂)` is squarefree in `K[x, y]`. -/
theorem squarefree_aeval_of_squarefree {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ M : MvPolynomial (Fin 2) K}
    (hK : IsPlanarKellerPair F₁ F₂) (hM : Squarefree M) :
    Squarefree (MvPolynomial.aeval ![F₁, F₂] M) := by
  revert hM
  refine WfDvdMonoid.induction_on_irreducible M ?_ ?_ ?_
  · intro h0
    exact False.elim (not_squarefree_zero h0)
  · intro u hu _
    rcases exists_eq_C_of_isUnit_mvPoly hu with ⟨c, hc_ne, rfl⟩
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 c hc_ne)).isUnit.squarefree
  · intro b p _ hp ih hpb
    have hsq_b : Squarefree b := Squarefree.of_mul_right hpb
    have hrel_pb : IsRelPrime p b := by
      intro d hdp hdb
      by_contra hd_nu
      have hassoc : Associated p d := (hp.dvd_iff.mp hdp).resolve_left hd_nu
      have hpb_dvd : p ∣ b := dvd_trans hassoc.dvd hdb
      exact hp.not_isUnit (hpb p (mul_dvd_mul_left p hpb_dvd))
    rw [map_mul]
    exact squarefree_mul_of_isRelPrime_mvPoly
      (squarefree_aeval_of_irreducible hK hp).1
      (ih hsq_b)
      (isRelPrime_aeval_of_isPlanarKellerPair hK hrel_pb)

private theorem kellerDualDerivation_cramer_pderiv {K : Type*} [Field K]
    {κ_inv : K} {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hC_cancel : MvPolynomial.C κ_inv * jacobianBracket F₁ F₂ = 1)
    (π : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv 0 π =
        MvPolynomial.pderiv 0 F₁ * kellerDualDerivation κ_inv F₁ F₂ 0 π +
          MvPolynomial.pderiv 0 F₂ * kellerDualDerivation κ_inv F₁ F₂ 1 π ∧
      MvPolynomial.pderiv 1 π =
        MvPolynomial.pderiv 1 F₁ * kellerDualDerivation κ_inv F₁ F₂ 0 π +
          MvPolynomial.pderiv 1 F₂ * kellerDualDerivation κ_inv F₁ F₂ 1 π := by
  have h0 : MvPolynomial.pderiv 0 F₁ * kellerDualDerivation κ_inv F₁ F₂ 0 π +
      MvPolynomial.pderiv 0 F₂ * kellerDualDerivation κ_inv F₁ F₂ 1 π =
      (MvPolynomial.C κ_inv * jacobianBracket F₁ F₂) * MvPolynomial.pderiv 0 π := by
    change MvPolynomial.pderiv 0 F₁ * (MvPolynomial.C κ_inv * jacobianBracket π F₂) +
      MvPolynomial.pderiv 0 F₂ * (MvPolynomial.C κ_inv * jacobianBracket F₁ π) = _
    unfold jacobianBracket
    ring
  have h1 : MvPolynomial.pderiv 1 F₁ * kellerDualDerivation κ_inv F₁ F₂ 0 π +
      MvPolynomial.pderiv 1 F₂ * kellerDualDerivation κ_inv F₁ F₂ 1 π =
      (MvPolynomial.C κ_inv * jacobianBracket F₁ F₂) * MvPolynomial.pderiv 1 π := by
    change MvPolynomial.pderiv 1 F₁ * (MvPolynomial.C κ_inv * jacobianBracket π F₂) +
      MvPolynomial.pderiv 1 F₂ * (MvPolynomial.C κ_inv * jacobianBracket F₁ π) = _
    unfold jacobianBracket
    ring
  rw [hC_cancel, one_mul] at h0 h1
  exact ⟨h0.symm, h1.symm⟩

private theorem exists_kellerDualDerivation_not_dvd_of_irreducible
    {K : Type*} [Field K] [CharZero K]
    {κ_inv : K} {F₁ F₂ π : MvPolynomial (Fin 2) K}
    (hC_cancel : MvPolynomial.C κ_inv * jacobianBracket F₁ F₂ = 1)
    (hπ : Irreducible π) :
    ∃ j : Fin 2, ¬ (π ∣ kellerDualDerivation κ_inv F₁ F₂ j π) := by
  by_contra hall
  have h0 : π ∣ kellerDualDerivation κ_inv F₁ F₂ 0 π := not_not.mp (fun hn => hall ⟨0, hn⟩)
  have h1 : π ∣ kellerDualDerivation κ_inv F₁ F₂ 1 π := not_not.mp (fun hn => hall ⟨1, hn⟩)
  obtain ⟨hp0, hp1⟩ := kellerDualDerivation_cramer_pderiv hC_cancel π
  have hdvd0 : π ∣ MvPolynomial.pderiv 0 π := by
    rw [hp0]; exact dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _)
  have hdvd1 : π ∣ MvPolynomial.pderiv 1 π := by
    rw [hp1]; exact dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _)
  have htd_pos : 0 < π.totalDegree := by
    by_contra hle
    have htd0 : π.totalDegree = 0 := Nat.eq_zero_of_not_pos hle
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
    by_cases hc0 : π.coeff 0 = 0
    · exact hπ.ne_zero (by rw [hC, hc0, map_zero])
    · exact hπ.not_isUnit (hC ▸ (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hc0)).isUnit)
  rcases exists_pderiv_ne_zero_of_totalDegree_pos htd_pos with hne0 | hne1
  · rcases hdvd0 with ⟨Q, hQ⟩
    have hQ_ne : Q ≠ 0 := fun hQ0 => hne0 (by rw [hQ, hQ0, mul_zero])
    have hlt := totalDegree_pderiv_lt_of_ne_zero hne0
    rw [hQ, MvPolynomial.totalDegree_mul_of_isDomain hπ.ne_zero hQ_ne] at hlt
    omega
  · rcases hdvd1 with ⟨Q, hQ⟩
    have hQ_ne : Q ≠ 0 := fun hQ0 => hne1 (by rw [hQ, hQ0, mul_zero])
    have hlt := totalDegree_pderiv_lt_of_ne_zero hne1
    rw [hQ, MvPolynomial.totalDegree_mul_of_isDomain hπ.ne_zero hQ_ne] at hlt
    omega

private theorem homogPoly_map_eval {R : Type*} [CommRing R]
    (n : ℕ) (f : Polynomial R) (M F₁ F₂ Z : MvPolynomial (Fin 2) R) :
    ((homogPoly n f M).map (MvPolynomial.aeval (R := R) ![F₁, F₂]).toRingHom).eval Z =
      bivHomog n f (MvPolynomial.aeval ![F₁, F₂] M) Z := by
  unfold homogPoly bivHomog
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  change MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.C (f.coeff k) * M ^ (n - k)) * Z ^ k = _
  simp [map_mul, map_pow, MvPolynomial.algebraMap_eq]

/-- **Universal Reduced Sweep-Eliminant Cramer–Bézout Divisibility & Wronskian Factorization**:
Over any characteristic-zero field `L`, for **every** non-collinear polynomial curve `(p, q)` with
primitive tangent-parallel velocity `(u₀, v₀)` (`au u₀ + bv v₀ = 1`, `u₀ ≠ 0`), **every** two-sided
birational pair `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)` with post-inverse `(R₁ / M, R₂ / M)` (`M ≠ 0`) and
reduced pre-image `φ(w) = W₁ / G₀` (`G₀ ≠ 0`, `IsRelPrime G₀ W₁`), if `F = Ψ ∘ T ∘ Φ` is a planar
Keller pair `(F₁, F₂)`, then with `d = (v₀ p - u₀ q).natDegree`,
`m_uv = max(u₀.natDegree, v₀.natDegree)`, and `W₀ = u₀ v₀' - v₀ u₀'`:
1. `G₀ ^ (d - m_uv) ∣ M(F₁, F₂)` (`M(F₁, F₂) = G₀ ^ (d - m_uv) * G₂`, `G₂ ≠ 0`);
2. Reduced sweep-eliminant equation `G₂ * bivHomog d (v₀ p - u₀ q) G₀ W₁ = R₁(F) * B_v - R₂(F) * B_u`
   with `IsRelPrime B_u B_v`;
3. Reduced derivative factor `Q₂ ≠ 0` with pullback
   `φ⁻¹(Q₂) = - φ⁻¹(G₀)^(m_uv - 1) * φ⁻¹(M(F)) * (γ * W₀(w))`;
4. Exact dual Keller derivation balance
   `(G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ * (G₀ * D_j W₁ - W₁ * D_j G₀) = A_{1,j} * B_v - A_{2,j} * B_u`
   (`j = 0, 1`);
5. **Universal `2 × 2` Cramer–Bézout Divisibility**: `Q₂ ∣ G₀ * (numJac M R₁ R₂)(F₁, F₂)`;
6. **Wronskian Factorization**: `Q₂ = bivHomog W₀.natDegree W₀ G₀ W₁ * Q_γ` with
   `IsRelPrime G₀ (bivHomog W₀.natDegree W₀ G₀ W₁)` and
   `bivHomog W₀.natDegree W₀ G₀ W₁ ∣ (numJac M R₁ R₂)(F₁, F₂)`. -/
theorem universal_reduced_sweepEliminant_cramer_bezout
    {L : Type*} [Field L] [CharZero L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0)
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂)
    {G₀ W₁ : MvPolynomial (Fin 2) L}
    (hG₀ : G₀ ≠ 0) (hrel_GW : IsRelPrime G₀ W₁)
    (hφ_w : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) W₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) G₀) :
    let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
    let d := (v₀ * p - u₀ * q).natDegree
    let m_uv := max u₀.natDegree v₀.natDegree
    let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
    let M_F := MvPolynomial.aeval ![F₁, F₂] M
    let R₁_F := MvPolynomial.aeval ![F₁, F₂] R₁
    let R₂_F := MvPolynomial.aeval ![F₁, F₂] R₂
    let J_F := MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂)
    let B_u := bivHomog m_uv u₀ G₀ W₁
    let B_v := bivHomog m_uv v₀ G₀ W₁
    let B_W₀ := bivHomog W₀.natDegree W₀ G₀ W₁
    ∃ G₂ Q₂ Q_γ : MvPolynomial (Fin 2) L,
      (M_F = G₀ ^ (d - m_uv) * G₂ ∧ G₂ ≠ 0) ∧
      (G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ = R₁_F * B_v - R₂_F * B_u ∧
        IsRelPrime B_u B_v) ∧
      (Q₂ = G₂ * bivHomog (d - 1) (v₀ * p - u₀ * q).derivative G₀ W₁ -
          R₁_F * bivHomog (m_uv - 1) v₀.derivative G₀ W₁ +
          R₂_F * bivHomog (m_uv - 1) u₀.derivative G₀ W₁ ∧
        Q₂ ≠ 0) ∧
      (φ.symm (am Q₂) =
        - (φ.symm (am G₀)) ^ (m_uv - 1) * φ.symm (am M_F) *
          am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) ∧
      (∀ (κ_inv : L), MvPolynomial.C κ_inv * jacobianBracket F₁ F₂ = 1 →
        ∀ j : Fin 2,
          (G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ *
            (G₀ * kellerDualDerivation κ_inv F₁ F₂ j W₁ -
              W₁ * kellerDualDerivation κ_inv F₁ F₂ j G₀) =
          MvPolynomial.aeval ![F₁, F₂]
              (M * MvPolynomial.pderiv j R₁ - R₁ * MvPolynomial.pderiv j M) * B_v -
            MvPolynomial.aeval ![F₁, F₂]
              (M * MvPolynomial.pderiv j R₂ - R₂ * MvPolynomial.pderiv j M) * B_u) ∧
      (Q₂ ∣ G₀ * J_F) ∧
      (Q₂ = B_W₀ * Q_γ ∧ Q_γ ≠ 0 ∧ IsRelPrime G₀ B_W₀ ∧ B_W₀ ∣ J_F) ∧
      (B_u * Q_γ = G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * R₁_F ∧
        B_v * Q_γ = G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) q G₀ W₁ -
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * R₂_F) := by
  intro am d m_uv W₀ M_F R₁_F R₂_F J_F B_u B_v B_W₀
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hG₀F : am G₀ ≠ 0 := fun h0 => hG₀ (hinj (h0.trans (map_zero am).symm))
  have hMF_ne : M_F ≠ 0 :=
    fun h0 => hM (aeval_injective_of_isPlanarKellerPair hK (h0.trans (map_zero _).symm))
  have hMFF_ne : am M_F ≠ 0 := fun h0 => hMF_ne (hinj (h0.trans (map_zero am).symm))
  obtain ⟨⟨hm_pos, hm_le⟩, hW₀_add2, ⟨hW₀_lo, hW₀_hi⟩, ⟨hp_deg_le, hq_deg_le⟩, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  have hd_ge2 : 2 ≤ d := by omega
  have hd_pos : 1 ≤ d := by omega
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  obtain ⟨g_ne, _⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  obtain ⟨Z, hz_eq, hPF_Z, _, _, _, _, _⟩ :=
    universal_sweepEliminant_integrality_and_derivation_dvd
      hwr hpar hu₀ φ Ψ hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK
  -- Step 1: G₀ ^ (d - m_uv) ∣ M_F and reduced sweep-eliminant equation (★₁_red)
  have hMZ_eq : M_F * W₁ = G₀ * Z := by
    apply hinj
    have h1 : am M_F * (am W₁ / am G₀) = am Z := by rw [← hφ_w]; exact hz_eq
    have h2 : am M_F * am W₁ = am G₀ * am Z := by
      calc am M_F * am W₁ = am M_F * (am W₁ / am G₀ * am G₀) := by
            rw [div_mul_cancel₀ _ hG₀F]
        _ = (am M_F * (am W₁ / am G₀)) * am G₀ := by ring
        _ = am G₀ * am Z := by rw [h1]; ring
    simpa only [map_mul] using h2
  have hG₀_dvd_MF : G₀ ∣ M_F := by
    refine dvd_of_isRelPrime_dvd_mul_left hrel_GW ?_
    exact ⟨Z, by rw [mul_comm W₁ M_F, hMZ_eq]⟩
  rcases hG₀_dvd_MF with ⟨G_init, hMF_init⟩
  have hG_init_ne : G_init ≠ 0 := fun h0 => hMF_ne (by rw [hMF_init, h0, mul_zero])
  have hZ_init : Z = G_init * W₁ := by
    apply mul_left_cancel₀ hG₀
    rw [← hMZ_eq, hMF_init]; ring
  have hPF_expand :
      bivHomog d (v₀ * p - u₀ * q) M_F Z -
        R₁_F * bivHomog (d - 1) v₀ M_F Z +
        R₂_F * bivHomog (d - 1) u₀ M_F Z = 0 := by
    have h := hPF_Z
    unfold sweepEliminant at h
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at h
    rw [homogPoly_map_eval, homogPoly_map_eval, homogPoly_map_eval] at h
    exact h
  have hBg_init : bivHomog d (v₀ * p - u₀ * q) M_F Z =
      G_init ^ d * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ := by
    rw [hMF_init, hZ_init]; exact bivHomog_scale d (v₀ * p - u₀ * q) G₀ G_init W₁
  have hBv_init : bivHomog (d - 1) v₀ M_F Z =
      G_init ^ (d - 1) * (G₀ ^ (d - 1 - m_uv) * B_v) := by
    rw [hMF_init, hZ_init, bivHomog_scale,
      bivHomog_raise_deg hm_le (le_max_right u₀.natDegree v₀.natDegree) G₀ W₁]
  have hBu_init : bivHomog (d - 1) u₀ M_F Z =
      G_init ^ (d - 1) * (G₀ ^ (d - 1 - m_uv) * B_u) := by
    rw [hMF_init, hZ_init, bivHomog_scale,
      bivHomog_raise_deg hm_le (le_max_left u₀.natDegree v₀.natDegree) G₀ W₁]
  have hinit_eq :
      G_init * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ =
        G₀ ^ (d - 1 - m_uv) * (R₁_F * B_v - R₂_F * B_u) := by
    have hpow_ne : G_init ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hG_init_ne
    apply mul_left_cancel₀ hpow_ne
    have hgd : G_init ^ d = G_init ^ (d - 1) * G_init := by
      nth_rw 1 [show d = (d - 1) + 1 by omega]
      rw [pow_succ]
    rw [hBg_init, hBv_init, hBu_init, hgd] at hPF_expand
    linear_combination hPF_expand
  have hgd_coeff : (v₀ * p - u₀ * q).coeff d ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr g_ne
  have hrel_G_Bg : IsRelPrime G₀ (bivHomog d (v₀ * p - u₀ * q) G₀ W₁) :=
    isRelPrime_bivHomog_of_coeff_ne_zero hgd_coeff hrel_GW
  have hGpow_dvd_init : G₀ ^ (d - 1 - m_uv) ∣ G_init := by
    refine dvd_of_isRelPrime_dvd_mul_left
      (isRelPrime_pow_left_mvPoly hrel_G_Bg (d - 1 - m_uv)) ?_
    exact ⟨R₁_F * B_v - R₂_F * B_u, by rw [mul_comm _ G_init, hinit_eq]⟩
  rcases hGpow_dvd_init with ⟨G₂, hG_init_eq⟩
  have hMF_G₂ : M_F = G₀ ^ (d - m_uv) * G₂ := by
    rw [hMF_init, hG_init_eq, ← mul_assoc]
    have : d - m_uv = 1 + (d - 1 - m_uv) := by omega
    rw [this, pow_add, pow_one]
  have hG₂_ne : G₂ ≠ 0 := fun h0 => hMF_ne (by rw [hMF_G₂, h0, mul_zero])
  have hstar1 : G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ = R₁_F * B_v - R₂_F * B_u := by
    apply mul_left_cancel₀ (pow_ne_zero (d - 1 - m_uv) hG₀)
    have : G₀ ^ (d - 1 - m_uv) * (G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁) =
        G_init * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ := by
      rw [hG_init_eq, mul_assoc]
    rw [this, hinit_eq]
  have hrel_BuBv : IsRelPrime B_u B_v :=
    isRelPrime_bivHomog_velocity hu₀ hbez hG₀ hrel_GW
  -- Step 2: Reduced derivative Q₂, fraction-field evaluation, pullback, & Wronskian factorization
  let Q₂ : MvPolynomial (Fin 2) L :=
    G₂ * bivHomog (d - 1) (v₀ * p - u₀ * q).derivative G₀ W₁ -
      R₁_F * bivHomog (m_uv - 1) v₀.derivative G₀ W₁ +
      R₂_F * bivHomog (m_uv - 1) u₀.derivative G₀ W₁
  have hφ_iota_poly : ∀ G : MvPolynomial (Fin 2) L,
      φ (sweepFieldEmbedding hwr hpar hu₀ (Ψ (am G))) = am (MvPolynomial.aeval ![F₁, F₂] G) := by
    let hom1 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      φ.toAlgHom.comp ((sweepFieldEmbedding hwr hpar hu₀).comp
        (Ψ.toAlgHom.comp (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
          (FractionRing (MvPolynomial (Fin 2) L)))))
    let hom2 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L))).comp (MvPolynomial.aeval ![F₁, F₂])
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hF₁.symm
      · simpa [hom1, hom2, am] using hF₂.symm
    exact fun G => congrArg (fun ψ => ψ G) heq
  have hR₁_frac : am R₁_F = am M_F * φ (am (sweepT₁ p u₀)) := by
    have h1 : am (sweepT₁ p u₀) = sweepFieldEmbedding hwr hpar hu₀ (am (X 0)) := by
      dsimp [am]; rw [sweepFieldEmbedding_algebraMap]; simp
    have h2 : am (X 0) = Ψ (am R₁ / am M) := by
      apply Ψ.symm.injective; rw [AlgEquiv.symm_apply_apply, hΨ_inv0]
    have hdiv : φ (am (sweepT₁ p u₀)) = am R₁_F / am M_F := by
      rw [h1, h2, map_div₀, map_div₀, map_div₀, hφ_iota_poly, hφ_iota_poly]
    rw [hdiv, mul_comm, div_mul_cancel₀ _ hMFF_ne]
  have hR₂_frac : am R₂_F = am M_F * φ (am (sweepT₂ q v₀)) := by
    have h1 : am (sweepT₂ q v₀) = sweepFieldEmbedding hwr hpar hu₀ (am (X 1)) := by
      dsimp [am]; rw [sweepFieldEmbedding_algebraMap]; simp
    have h2 : am (X 1) = Ψ (am R₂ / am M) := by
      apply Ψ.symm.injective; rw [AlgEquiv.symm_apply_apply, hΨ_inv1]
    have hdiv : φ (am (sweepT₂ q v₀)) = am R₂_F / am M_F := by
      rw [h1, h2, map_div₀, map_div₀, map_div₀, hφ_iota_poly, hφ_iota_poly]
    rw [hdiv, mul_comm, div_mul_cancel₀ _ hMFF_ne]
  have hX1_aeval : ∀ f : Polynomial L,
      Polynomial.aeval (am W₁ / am G₀) f = φ (am (Polynomial.aeval (X (1 : Fin 2)) f)) := by
    intro f
    rw [← hφ_w]
    let p1 : Polynomial L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      Polynomial.aeval (φ (am (X 1)))
    let p2 : Polynomial L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      φ.toAlgHom.comp ((IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L))).comp
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L)))
    have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2, am]
    exact congrArg (fun ψ => ψ f) hp
  have hg'_deg : (v₀ * p - u₀ * q).derivative.natDegree ≤ d - 1 := by
    have := Polynomial.natDegree_derivative_le (v₀ * p - u₀ * q); dsimp [d]; omega
  have hv'_deg : v₀.derivative.natDegree ≤ m_uv - 1 := by
    have := Polynomial.natDegree_derivative_le v₀
    have : v₀.natDegree ≤ m_uv := le_max_right _ _
    omega
  have hu'_deg : u₀.derivative.natDegree ≤ m_uv - 1 := by
    have := Polynomial.natDegree_derivative_le u₀
    have : u₀.natDegree ≤ m_uv := le_max_left _ _
    omega
  have hg_deriv : (v₀ * p - u₀ * q).derivative = v₀.derivative * p - u₀.derivative * q := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul]
    linear_combination hpar
  have hderiv_gw :
      Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) (v₀ * p - u₀ * q).derivative -
        sweepT₁ p u₀ * Polynomial.aeval (X (1 : Fin 2)) v₀.derivative +
        sweepT₂ q v₀ * Polynomial.aeval (X (1 : Fin 2)) u₀.derivative =
      - (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) := by
    dsimp [W₀]
    rw [hg_deriv]
    simp only [sweepT₁, sweepT₂, map_sub, map_mul]
    ring
  have ham_Q₂ :
      am Q₂ = - (am G₀) ^ (d - 1) * am G₂ *
        φ (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) := by
    change am (G₂ * bivHomog (d - 1) (v₀ * p - u₀ * q).derivative G₀ W₁ -
      R₁_F * bivHomog (m_uv - 1) v₀.derivative G₀ W₁ +
      R₂_F * bivHomog (m_uv - 1) u₀.derivative G₀ W₁) = _
    rw [RingHom.map_add, RingHom.map_sub, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul]
    rw [bivHomog_frac_eval (d - 1) _ hg'_deg hG₀,
      bivHomog_frac_eval (m_uv - 1) _ hv'_deg hG₀,
      bivHomog_frac_eval (m_uv - 1) _ hu'_deg hG₀,
      hX1_aeval, hX1_aeval, hX1_aeval, hR₁_frac, hR₂_frac, hMF_G₂,
      RingHom.map_mul, RingHom.map_pow]
    change am G₂ * ((am G₀) ^ (d - 1) *
        φ (am (Polynomial.aeval (X 1) (v₀ * p - u₀ * q).derivative))) -
      ((am G₀) ^ (d - m_uv) * am G₂ * φ (am (sweepT₁ p u₀))) *
        ((am G₀) ^ (m_uv - 1) * φ (am (Polynomial.aeval (X 1) v₀.derivative))) +
      ((am G₀) ^ (d - m_uv) * am G₂ * φ (am (sweepT₂ q v₀))) *
        ((am G₀) ^ (m_uv - 1) * φ (am (Polynomial.aeval (X 1) u₀.derivative))) = _
    have hexp : (am G₀) ^ (d - m_uv) * (am G₀) ^ (m_uv - 1) = (am G₀) ^ (d - 1) := by
      rw [← pow_add]
      congr 1; omega
    have hpull :
        am G₂ * ((am G₀) ^ (d - 1) *
            φ (am (Polynomial.aeval (X 1) (v₀ * p - u₀ * q).derivative))) -
          ((am G₀) ^ (d - m_uv) * am G₂ * φ (am (sweepT₁ p u₀))) *
            ((am G₀) ^ (m_uv - 1) * φ (am (Polynomial.aeval (X 1) v₀.derivative))) +
          ((am G₀) ^ (d - m_uv) * am G₂ * φ (am (sweepT₂ q v₀))) *
            ((am G₀) ^ (m_uv - 1) * φ (am (Polynomial.aeval (X 1) u₀.derivative))) =
        (am G₀) ^ (d - 1) * am G₂ *
          (φ (am (Polynomial.aeval (X 1) (v₀ * p - u₀ * q).derivative)) -
            φ (am (sweepT₁ p u₀)) * φ (am (Polynomial.aeval (X 1) v₀.derivative)) +
            φ (am (sweepT₂ q v₀)) * φ (am (Polynomial.aeval (X 1) u₀.derivative))) := by
      calc _ = am G₂ * ((am G₀) ^ (d - 1) *
              φ (am (Polynomial.aeval (X 1) (v₀ * p - u₀ * q).derivative))) -
            ((am G₀) ^ (d - m_uv) * (am G₀) ^ (m_uv - 1)) * am G₂ *
              (φ (am (sweepT₁ p u₀)) * φ (am (Polynomial.aeval (X 1) v₀.derivative))) +
            ((am G₀) ^ (d - m_uv) * (am G₀) ^ (m_uv - 1)) * am G₂ *
              (φ (am (sweepT₂ q v₀)) * φ (am (Polynomial.aeval (X 1) u₀.derivative))) := by ring
        _ = _ := by rw [hexp]; ring
    rw [hpull]
    have hinside :
        φ (am (Polynomial.aeval (X 1) (v₀ * p - u₀ * q).derivative)) -
          φ (am (sweepT₁ p u₀)) * φ (am (Polynomial.aeval (X 1) v₀.derivative)) +
          φ (am (sweepT₂ q v₀)) * φ (am (Polynomial.aeval (X 1) u₀.derivative)) =
        - φ (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) := by
      have := congrArg (fun P => φ (am P)) hderiv_gw
      simpa only [map_add, map_sub, map_mul, map_neg] using this
    rw [hinside]; ring
  have hQ₂_pull :
      φ.symm (am Q₂) =
        - (φ.symm (am G₀)) ^ (m_uv - 1) * φ.symm (am M_F) *
          am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) := by
    have ham_Q₂' :
        am Q₂ = - (am G₀) ^ (m_uv - 1) * am M_F *
          φ (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) := by
      have hMF_am : am M_F = (am G₀) ^ (d - m_uv) * am G₂ := by
        rw [hMF_G₂, RingHom.map_mul, RingHom.map_pow]
      rw [ham_Q₂, hMF_am]
      have hexp : (am G₀) ^ (d - 1) = (am G₀) ^ (m_uv - 1) * (am G₀) ^ (d - m_uv) := by
        rw [← pow_add]; congr 1; omega
      rw [hexp]; ring
    rw [ham_Q₂']
    simp only [map_mul, map_neg, map_pow, AlgEquiv.symm_apply_apply]
  have hgW_ne : (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀ : MvPolynomial (Fin 2) L) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero 0)
      (fun h0 => hW₀_ne (aeval_X_one_injective (h0.trans (map_zero _).symm)))
  have hgWF_ne : am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) ≠ 0 :=
    fun h0 => hgW_ne (hinj (h0.trans (map_zero am).symm))
  have hQ₂_ne : Q₂ ≠ 0 := by
    intro h0
    have := hQ₂_pull
    rw [h0, map_zero, map_zero] at this
    have hGs_ne : φ.symm (am G₀) ≠ 0 :=
      fun h0' => hG₀F (φ.symm.injective (h0'.trans (map_zero _).symm))
    have hMs_ne : φ.symm (am M_F) ≠ 0 :=
      fun h0' => hMFF_ne (φ.symm.injective (h0'.trans (map_zero _).symm))
    exact mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero (m_uv - 1) hGs_ne)) hMs_ne) hgWF_ne this.symm
  -- Step 3: Exact dual Keller derivation balance via `derivation_bivHomog_euler` on (★₁_red)
  let G₁ : MvPolynomial (Fin 2) L := G₀ ^ (d - 1 - m_uv) * G₂
  have hG₁_ne : G₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ hG₀) hG₂_ne
  have hMF_G₁ : M_F = G₀ * G₁ := by
    dsimp [G₁]; rw [hMF_G₂, ← mul_assoc]
    have : d - m_uv = 1 + (d - 1 - m_uv) := by omega
    rw [this, pow_add, pow_one]
  have hdual_bal :
      ∀ (κ_inv : L), MvPolynomial.C κ_inv * jacobianBracket F₁ F₂ = 1 →
        ∀ j : Fin 2,
          G₁ * Q₂ *
            (G₀ * kellerDualDerivation κ_inv F₁ F₂ j W₁ -
              W₁ * kellerDualDerivation κ_inv F₁ F₂ j G₀) =
          MvPolynomial.aeval ![F₁, F₂]
              (M * MvPolynomial.pderiv j R₁ - R₁ * MvPolynomial.pderiv j M) * B_v -
            MvPolynomial.aeval ![F₁, F₂]
              (M * MvPolynomial.pderiv j R₂ - R₂ * MvPolynomial.pderiv j M) * B_u := by
    intro κ_inv hC_cancel j
    let D := kellerDualDerivation κ_inv F₁ F₂ j
    let V_j := G₀ * D W₁ - W₁ * D G₀
    let B_g := bivHomog d (v₀ * p - u₀ * q) G₀ W₁
    have hD_aeval : ∀ Q_base : MvPolynomial (Fin 2) L,
        D (MvPolynomial.aeval ![F₁, F₂] Q_base) =
          MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.pderiv j Q_base) := by
      intro Q_base
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · change MvPolynomial.C κ_inv * jacobianBracket (MvPolynomial.aeval ![F₁, F₂] Q_base) F₂ = _
        rw [jacobianBracket_X_right, ← mul_assoc, mul_comm (MvPolynomial.C κ_inv),
          mul_assoc, hC_cancel, mul_one]
      · change MvPolynomial.C κ_inv * jacobianBracket F₁ (MvPolynomial.aeval ![F₁, F₂] Q_base) = _
        rw [jacobianBracket_X_left, ← mul_assoc, mul_comm (MvPolynomial.C κ_inv),
          mul_assoc, hC_cancel, mul_one]
    have hD_star := congrArg D hstar1
    rw [Derivation.leibniz, map_sub, Derivation.leibniz, Derivation.leibniz] at hD_star
    have hE_g := derivation_bivHomog_euler D d hd_pos (v₀ * p - u₀ * q) G₀ W₁
    have hE_v := derivation_bivHomog_euler D m_uv hm_pos v₀ G₀ W₁
    have hE_u := derivation_bivHomog_euler D m_uv hm_pos u₀ G₀ W₁
    have hD_MF : D M_F =
        G₀ ^ (d - 1 - m_uv) *
          (G₀ * D G₂ + ((d - m_uv : ℕ) : MvPolynomial (Fin 2) L) * G₂ * D G₀) := by
      rw [hMF_G₂, Derivation.leibniz, derivation_pow_mvPoly]
      have hsub1 : d - m_uv - 1 = d - 1 - m_uv := by omega
      have hsub2 : d - m_uv = (d - 1 - m_uv) + 1 := by omega
      rw [hsub1]
      nth_rw 1 [hsub2]
      rw [pow_succ]
      simp only [smul_eq_mul]
      ring
    have hCd_split : ((d : ℕ) : MvPolynomial (Fin 2) L) =
        ((d - m_uv : ℕ) : MvPolynomial (Fin 2) L) + ((m_uv : ℕ) : MvPolynomial (Fin 2) L) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
    have hG_Dstar :
        G₀ * (G₂ * D B_g + B_g * D G₂) =
          G₀ * (R₁_F * D B_v + B_v * D R₁_F - (R₂_F * D B_u + B_u * D R₂_F)) := by
      simpa only [smul_eq_mul] using congrArg (G₀ * ·) hD_star
    have h1 :
        G₂ * (G₀ * D B_g) + G₀ * B_g * D G₂ =
          R₁_F * (G₀ * D B_v) + G₀ * B_v * D R₁_F -
            R₂_F * (G₀ * D B_u) - G₀ * B_u * D R₂_F := by
      linear_combination hG_Dstar
    rw [hE_g, hE_v, hE_u, hCd_split] at h1
    have h2 :
        G₂ * Q₂ * V_j =
          G₀ * G₂ * (D R₁_F * B_v - D R₂_F * B_u) -
            (G₀ * D G₂ + ((d - m_uv : ℕ) : MvPolynomial (Fin 2) L) * G₂ * D G₀) * (G₂ * B_g) -
            ((m_uv : ℕ) : MvPolynomial (Fin 2) L) * D G₀ * G₂ *
              (G₂ * B_g - (R₁_F * B_v - R₂_F * B_u)) := by
      dsimp [Q₂, V_j, B_g, B_u, B_v] at h1 ⊢
      linear_combination G₂ * h1
    rw [hstar1, sub_self, mul_zero, sub_zero] at h2
    have h3 :
        G₁ * Q₂ * V_j =
          (M_F * D R₁_F - R₁_F * D M_F) * B_v -
            (M_F * D R₂_F - R₂_F * D M_F) * B_u := by
      have hmul := congrArg (G₀ ^ (d - 1 - m_uv) * ·) h2
      rw [hD_MF, hMF_G₁]
      dsimp [G₁] at hmul ⊢
      linear_combination hmul
    change G₁ * Q₂ * V_j = _
    rw [h3]
    simp only [M_F, R₁_F, R₂_F, hD_aeval, map_sub, map_mul]
  -- Step 4: 2 × 2 Cramer–Bézout elimination: Q₂ ∣ G₀ * J_F
  rcases hK with ⟨κ, hκ⟩
  let κ_inv : L := ↑κ⁻¹
  have hC_cancel : (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
    rw [hκ, ← MvPolynomial.C_mul]
    change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
    rw [Units.inv_mul, map_one]
  have hbal0 := hdual_bal κ_inv hC_cancel 0
  have hbal1 := hdual_bal κ_inv hC_cancel 1
  let A₁₀ := MvPolynomial.aeval ![F₁, F₂]
    (M * MvPolynomial.pderiv 0 R₁ - R₁ * MvPolynomial.pderiv 0 M)
  let A₂₀ := MvPolynomial.aeval ![F₁, F₂]
    (M * MvPolynomial.pderiv 0 R₂ - R₂ * MvPolynomial.pderiv 0 M)
  let A₁₁ := MvPolynomial.aeval ![F₁, F₂]
    (M * MvPolynomial.pderiv 1 R₁ - R₁ * MvPolynomial.pderiv 1 M)
  let A₂₁ := MvPolynomial.aeval ![F₁, F₂]
    (M * MvPolynomial.pderiv 1 R₂ - R₂ * MvPolynomial.pderiv 1 M)
  let V₀ := G₀ * kellerDualDerivation κ_inv F₁ F₂ 0 W₁ - W₁ * kellerDualDerivation κ_inv F₁ F₂ 0 G₀
  let V₁ := G₀ * kellerDualDerivation κ_inv F₁ F₂ 1 W₁ - W₁ * kellerDualDerivation κ_inv F₁ F₂ 1 G₀
  have hdet_F : M_F * J_F = A₁₀ * A₂₁ - A₁₁ * A₂₀ := by
    have := congrArg (MvPolynomial.aeval ![F₁, F₂]) (numJac_eq_det M R₁ R₂)
    simpa only [M_F, J_F, A₁₀, A₂₀, A₁₁, A₂₁, map_mul, map_sub] using this
  have hCramer_v : Q₂ * (A₂₁ * V₀ - A₂₀ * V₁) = B_v * (G₀ * J_F) := by
    apply mul_left_cancel₀ hG₁_ne
    have hb0 : G₁ * Q₂ * V₀ = A₁₀ * B_v - A₂₀ * B_u := hbal0
    have hb1 : G₁ * Q₂ * V₁ = A₁₁ * B_v - A₂₁ * B_u := hbal1
    calc G₁ * (Q₂ * (A₂₁ * V₀ - A₂₀ * V₁))
        = A₂₁ * (G₁ * Q₂ * V₀) - A₂₀ * (G₁ * Q₂ * V₁) := by ring
      _ = A₂₁ * (A₁₀ * B_v - A₂₀ * B_u) - A₂₀ * (A₁₁ * B_v - A₂₁ * B_u) := by rw [hb0, hb1]
      _ = (A₁₀ * A₂₁ - A₁₁ * A₂₀) * B_v := by ring
      _ = (M_F * J_F) * B_v := by rw [← hdet_F]
      _ = G₁ * (B_v * (G₀ * J_F)) := by rw [hMF_G₁]; ring
  have hCramer_u : Q₂ * (A₁₁ * V₀ - A₁₀ * V₁) = B_u * (G₀ * J_F) := by
    apply mul_left_cancel₀ hG₁_ne
    have hb0 : G₁ * Q₂ * V₀ = A₁₀ * B_v - A₂₀ * B_u := hbal0
    have hb1 : G₁ * Q₂ * V₁ = A₁₁ * B_v - A₂₁ * B_u := hbal1
    calc G₁ * (Q₂ * (A₁₁ * V₀ - A₁₀ * V₁))
        = A₁₁ * (G₁ * Q₂ * V₀) - A₁₀ * (G₁ * Q₂ * V₁) := by ring
      _ = A₁₁ * (A₁₀ * B_v - A₂₀ * B_u) - A₁₀ * (A₁₁ * B_v - A₂₁ * B_u) := by rw [hb0, hb1]
      _ = (A₁₀ * A₂₁ - A₁₁ * A₂₀) * B_u := by ring
      _ = (M_F * J_F) * B_u := by rw [← hdet_F]
      _ = G₁ * (B_u * (G₀ * J_F)) := by rw [hMF_G₁]; ring
  have hQ₂_dvd_GJ : Q₂ ∣ G₀ * J_F :=
    dvd_of_isRelPrime_dvd_mul_left_both hrel_BuBv
      ⟨A₁₁ * V₀ - A₁₀ * V₁, hCramer_u.symm⟩
      ⟨A₂₁ * V₀ - A₂₀ * V₁, hCramer_v.symm⟩
  -- Step 5: Wronskian factorization Q₂ = B_W₀ * Q_γ and B_W₀ ∣ J_F
  let n_pq : ℕ := d - 1 + m_uv - W₀.natDegree
  let n_0 : ℕ := 2 * m_uv - 1 - W₀.natDegree
  have hMF_am : am M_F = (am G₀) ^ (d - m_uv) * am G₂ := by
    rw [hMF_G₂, RingHom.map_mul, RingHom.map_pow]
  have hBu_Q₂_W :
      B_u * Q₂ = B_W₀ * (G₂ * bivHomog n_pq p G₀ W₁ - G₀ ^ n_0 * R₁_F) := by
    apply hinj
    change am (B_u * Q₂) = am (B_W₀ * (G₂ * bivHomog n_pq p G₀ W₁ - G₀ ^ n_0 * R₁_F))
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_sub, RingHom.map_mul,
      RingHom.map_mul, RingHom.map_pow,
      bivHomog_frac_eval m_uv u₀ (le_max_left _ _) hG₀,
      bivHomog_frac_eval W₀.natDegree W₀ (le_refl _) hG₀,
      bivHomog_frac_eval n_pq p hp_deg_le hG₀,
      hX1_aeval, hX1_aeval, hX1_aeval, ham_Q₂, hR₁_frac, hMF_am]
    change ((am G₀) ^ m_uv * φ (am (Polynomial.aeval (X 1) u₀))) *
        (-(am G₀) ^ (d - 1) * am G₂ * φ (am (X 0 * Polynomial.aeval (X 1) W₀))) =
      ((am G₀) ^ W₀.natDegree * φ (am (Polynomial.aeval (X 1) W₀))) *
        (am G₂ * ((am G₀) ^ n_pq * φ (am (Polynomial.aeval (X 1) p))) -
          (am G₀) ^ n_0 * (((am G₀) ^ (d - m_uv) * am G₂) * φ (am (sweepT₁ p u₀))))
    have hexp1 : (am G₀) ^ m_uv * (am G₀) ^ (d - 1) = (am G₀) ^ (d - 1 + m_uv) := by
      rw [← pow_add]; congr 1; omega
    have hexp2 : (am G₀) ^ W₀.natDegree * (am G₀) ^ n_pq = (am G₀) ^ (d - 1 + m_uv) := by
      rw [← pow_add]; congr 1; dsimp [n_pq, d, m_uv, W₀]; omega
    have hexp3 : (am G₀) ^ W₀.natDegree * ((am G₀) ^ n_0 * (am G₀) ^ (d - m_uv)) =
        (am G₀) ^ (d - 1 + m_uv) := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp [n_0, d, m_uv, W₀]; omega
    have hT₁_split : φ (am (sweepT₁ p u₀)) =
        φ (am (Polynomial.aeval (X 1) p)) +
          φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) u₀)) := by
      simp only [sweepT₁, map_add, map_mul]
    have hXW_split : φ (am (X 0 * Polynomial.aeval (X 1) W₀)) =
        φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) W₀)) := by
      simp only [map_mul]
    rw [hT₁_split, hXW_split]
    calc ((am G₀) ^ m_uv * φ (am (Polynomial.aeval (X 1) u₀))) *
          (-(am G₀) ^ (d - 1) * am G₂ *
            (φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) W₀))))
        = - ((am G₀) ^ m_uv * (am G₀) ^ (d - 1)) * am G₂ *
            φ (am (Polynomial.aeval (X 1) W₀)) *
            (φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) u₀))) := by ring
      _ = - (am G₀) ^ (d - 1 + m_uv) * am G₂ *
            φ (am (Polynomial.aeval (X 1) W₀)) *
            (φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) u₀))) := by rw [hexp1]
      _ = ((am G₀) ^ W₀.natDegree * (am G₀) ^ n_pq) * am G₂ *
            φ (am (Polynomial.aeval (X 1) W₀)) * φ (am (Polynomial.aeval (X 1) p)) -
          ((am G₀) ^ W₀.natDegree * ((am G₀) ^ n_0 * (am G₀) ^ (d - m_uv))) * am G₂ *
            φ (am (Polynomial.aeval (X 1) W₀)) *
            (φ (am (Polynomial.aeval (X 1) p)) +
              φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) u₀))) := by
        rw [hexp2, hexp3]; ring
      _ = _ := by ring
  have hBv_Q₂_W :
      B_v * Q₂ = B_W₀ * (G₂ * bivHomog n_pq q G₀ W₁ - G₀ ^ n_0 * R₂_F) := by
    apply hinj
    change am (B_v * Q₂) = am (B_W₀ * (G₂ * bivHomog n_pq q G₀ W₁ - G₀ ^ n_0 * R₂_F))
    rw [RingHom.map_mul, RingHom.map_mul, RingHom.map_sub, RingHom.map_mul,
      RingHom.map_mul, RingHom.map_pow,
      bivHomog_frac_eval m_uv v₀ (le_max_right _ _) hG₀,
      bivHomog_frac_eval W₀.natDegree W₀ (le_refl _) hG₀,
      bivHomog_frac_eval n_pq q hq_deg_le hG₀,
      hX1_aeval, hX1_aeval, hX1_aeval, ham_Q₂, hR₂_frac, hMF_am]
    change ((am G₀) ^ m_uv * φ (am (Polynomial.aeval (X 1) v₀))) *
        (-(am G₀) ^ (d - 1) * am G₂ * φ (am (X 0 * Polynomial.aeval (X 1) W₀))) =
      ((am G₀) ^ W₀.natDegree * φ (am (Polynomial.aeval (X 1) W₀))) *
        (am G₂ * ((am G₀) ^ n_pq * φ (am (Polynomial.aeval (X 1) q))) -
          (am G₀) ^ n_0 * (((am G₀) ^ (d - m_uv) * am G₂) * φ (am (sweepT₂ q v₀))))
    have hexp1 : (am G₀) ^ m_uv * (am G₀) ^ (d - 1) = (am G₀) ^ (d - 1 + m_uv) := by
      rw [← pow_add]; congr 1; omega
    have hexp2 : (am G₀) ^ W₀.natDegree * (am G₀) ^ n_pq = (am G₀) ^ (d - 1 + m_uv) := by
      rw [← pow_add]; congr 1; dsimp [n_pq, d, m_uv, W₀]; omega
    have hexp3 : (am G₀) ^ W₀.natDegree * ((am G₀) ^ n_0 * (am G₀) ^ (d - m_uv)) =
        (am G₀) ^ (d - 1 + m_uv) := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp [n_0, d, m_uv, W₀]; omega
    have hT₂_split : φ (am (sweepT₂ q v₀)) =
        φ (am (Polynomial.aeval (X 1) q)) +
          φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) v₀)) := by
      simp only [sweepT₂, map_add, map_mul]
    have hXW_split : φ (am (X 0 * Polynomial.aeval (X 1) W₀)) =
        φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) W₀)) := by
      simp only [map_mul]
    rw [hT₂_split, hXW_split]
    calc ((am G₀) ^ m_uv * φ (am (Polynomial.aeval (X 1) v₀))) *
          (-(am G₀) ^ (d - 1) * am G₂ *
            (φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) W₀))))
        = - ((am G₀) ^ m_uv * (am G₀) ^ (d - 1)) * am G₂ *
            φ (am (Polynomial.aeval (X 1) W₀)) *
            (φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) v₀))) := by ring
      _ = - (am G₀) ^ (d - 1 + m_uv) * am G₂ *
            φ (am (Polynomial.aeval (X 1) W₀)) *
            (φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) v₀))) := by rw [hexp1]
      _ = ((am G₀) ^ W₀.natDegree * (am G₀) ^ n_pq) * am G₂ *
            φ (am (Polynomial.aeval (X 1) W₀)) * φ (am (Polynomial.aeval (X 1) q)) -
          ((am G₀) ^ W₀.natDegree * ((am G₀) ^ n_0 * (am G₀) ^ (d - m_uv))) * am G₂ *
            φ (am (Polynomial.aeval (X 1) W₀)) *
            (φ (am (Polynomial.aeval (X 1) q)) +
              φ (am (X 0)) * φ (am (Polynomial.aeval (X 1) v₀))) := by
        rw [hexp2, hexp3]; ring
      _ = _ := by ring
  have hBW₀_dvd_Q₂ : B_W₀ ∣ Q₂ :=
    dvd_of_isRelPrime_dvd_mul_left_both hrel_BuBv
      ⟨G₂ * bivHomog n_pq p G₀ W₁ - G₀ ^ n_0 * R₁_F, hBu_Q₂_W⟩
      ⟨G₂ * bivHomog n_pq q G₀ W₁ - G₀ ^ n_0 * R₂_F, hBv_Q₂_W⟩
  rcases hBW₀_dvd_Q₂ with ⟨Q_γ, hQ₂_W⟩
  have hBW₀_ne : B_W₀ ≠ 0 := fun h0 => hQ₂_ne (by rw [hQ₂_W, h0, zero_mul])
  have hQγ_ne : Q_γ ≠ 0 := fun h0 => hQ₂_ne (by rw [hQ₂_W, h0, mul_zero])
  have hrel_G_BW₀ : IsRelPrime G₀ B_W₀ :=
    isRelPrime_bivHomog_of_coeff_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hW₀_ne) hrel_GW
  have hBW₀_dvd_JF : B_W₀ ∣ J_F :=
    dvd_of_isRelPrime_dvd_mul_left hrel_G_BW₀.symm
      (dvd_trans ⟨Q_γ, hQ₂_W⟩ hQ₂_dvd_GJ)
  have hBu_Qγ : B_u * Q_γ = G₂ * bivHomog n_pq p G₀ W₁ - G₀ ^ n_0 * R₁_F := by
    apply mul_left_cancel₀ hBW₀_ne
    calc B_W₀ * (B_u * Q_γ) = B_u * (B_W₀ * Q_γ) := by ring
      _ = B_u * Q₂ := by rw [← hQ₂_W]
      _ = B_W₀ * (G₂ * bivHomog n_pq p G₀ W₁ - G₀ ^ n_0 * R₁_F) := hBu_Q₂_W
  have hBv_Qγ : B_v * Q_γ = G₂ * bivHomog n_pq q G₀ W₁ - G₀ ^ n_0 * R₂_F := by
    apply mul_left_cancel₀ hBW₀_ne
    calc B_W₀ * (B_v * Q_γ) = B_v * (B_W₀ * Q_γ) := by ring
      _ = B_v * Q₂ := by rw [← hQ₂_W]
      _ = B_W₀ * (G₂ * bivHomog n_pq q G₀ W₁ - G₀ ^ n_0 * R₂_F) := hBv_Q₂_W
  exact ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, hG₂_ne⟩, ⟨hstar1, hrel_BuBv⟩, ⟨rfl, hQ₂_ne⟩,
    hQ₂_pull, hdual_bal, hQ₂_dvd_GJ, ⟨hQ₂_W, hQγ_ne, hrel_G_BW₀, hBW₀_dvd_JF⟩,
    ⟨hBu_Qγ, hBv_Qγ⟩⟩

/-- **Universal Non-Unit Theorem for the Reduced Sweep-Eliminant Derivative (`¬ IsUnit Q₂`)**:
Over any algebraically closed characteristic-zero field `L`, for **every** non-collinear polynomial
curve `(p, q)` with primitive tangent-parallel velocity `(u₀, v₀)` and **100% of two-sided
birational pairs `(φ, Ψ) ∈ Cr₂(L) × Cr₂(L)`**, the reduced sweep-eliminant derivative `Q₂` is
**never** a unit in `L[x, y]`. -/
theorem universal_reduced_sweepEliminant_not_isUnit
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M F₁ F₂ G₀ W₁ Q₂ B_W₀ Q_γ : MvPolynomial (Fin 2) L}
    (hM : M ≠ 0) (hG₀ : G₀ ≠ 0)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)))))
    (hK : IsPlanarKellerPair F₁ F₂)
    (hφ_w : φ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) W₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) G₀)
    (hQ₂_pull :
      let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
      let m_uv := max u₀.natDegree v₀.natDegree
      let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
      φ.symm (am Q₂) =
        - (φ.symm (am G₀)) ^ (m_uv - 1) * φ.symm (am (MvPolynomial.aeval ![F₁, F₂] M)) *
          am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀))
    (hBW₀_eq : B_W₀ = bivHomog (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree
        (u₀ * v₀.derivative - v₀ * u₀.derivative) G₀ W₁)
    (hQ₂_W : Q₂ = B_W₀ * Q_γ) :
    ¬ IsUnit Q₂ := by
  intro hQ₂_unit
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  let M_F := MvPolynomial.aeval ![F₁, F₂] M
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hG₀F : am G₀ ≠ 0 := fun h0 => hG₀ (hinj (h0.trans (map_zero am).symm))
  have hMF_ne : M_F ≠ 0 :=
    fun h0 => hM (aeval_injective_of_isPlanarKellerPair hK (h0.trans (map_zero _).symm))
  have hMFF_ne : am M_F ≠ 0 := fun h0 => hMF_ne (hinj (h0.trans (map_zero am).symm))
  have hMs_ne : φ.symm (am M_F) ≠ 0 :=
    fun h0 => hMFF_ne (φ.symm.injective (h0.trans (map_zero _).symm))
  have hGs_ne : φ.symm (am G₀) ≠ 0 :=
    fun h0 => hG₀F (φ.symm.injective (h0.trans (map_zero _).symm))
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hgW_ne : (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀ : MvPolynomial (Fin 2) L) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero 0)
      (fun h0 => hW₀_ne (aeval_X_one_injective (h0.trans (map_zero _).symm)))
  have hgWF_ne : am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) ≠ 0 :=
    fun h0 => hgW_ne (hinj (h0.trans (map_zero am).symm))
  -- gammaValuation of γ * W₀(w) equals 1
  have hval_gW : gammaValuation (am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀)) = 1 := by
    rw [gammaValuation_algebraMap hgW_ne,
      gammaOrdPoly_mul (MvPolynomial.X_ne_zero 0)
        (fun h0 => hW₀_ne (aeval_X_one_injective (h0.trans (map_zero _).symm))),
      gammaOrdPoly_X_zero]
    have hW_ev : evalGammaZero
        (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) W₀) ≠ 0 := by
      have h : evalGammaZero
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) W₀) = W₀ := by
        let p1 : Polynomial L →ₐ[L] Polynomial L :=
          evalGammaZero.comp (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
        let p2 : Polynomial L →ₐ[L] Polynomial L := AlgHom.id L (Polynomial L)
        have hp : p1 = p2 := by apply Polynomial.algHom_ext; simp [p1, p2, evalGammaZero]
        exact congrArg (fun ψ => ψ W₀) hp
      rw [h]; exact hW₀_ne
    rw [(evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hW_ev).2]
    norm_num
  -- φ⁻¹(am M_F) ∈ tangentSweepSubfield and φ⁻¹(am Q₂) = am (C c_Q) ∈ tangentSweepSubfield
  have hS_eq : kellerSubfield F₁ F₂ =
      Subfield.map φ.toRingEquiv.toRingHom (tangentSweepSubfield p q u₀ v₀) :=
    kellerSubfield_eq_map_sweepSubfield_of_twoSided_cremona hwr hpar hu₀ φ Ψ hF₁ hF₂
  have hMF_mem_K : am M_F ∈ kellerSubfield F₁ F₂ :=
    (mem_kellerSubfield_iff hK _).mpr ⟨M, 1, one_ne_zero, by dsimp [am, M_F]; simp⟩
  rw [hS_eq] at hMF_mem_K
  rcases hMF_mem_K with ⟨z_M, hz_M, hz_M_eq⟩
  have hsymm_M : φ.symm (am M_F) = z_M := by
    rw [← hz_M_eq]; exact φ.symm_apply_apply z_M
  obtain ⟨c_Q, hc_Q_ne, hQ₂_C⟩ := exists_eq_C_of_isUnit_mvPoly hQ₂_unit
  have hQs_C : φ.symm (am Q₂) = am (MvPolynomial.C c_Q) := by
    rw [hQ₂_C]
    have hCa : am (MvPolynomial.C c_Q) = algebraMap L _ c_Q := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hCa, AlgEquiv.commutes]
  -- Key observation: φ.symm (am G₀) ^ (m_uv - 1) ALWAYS has gammaValuation = 0!
  obtain ⟨⟨hm_pos, _⟩, _, ⟨hW₀_lo, _⟩, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  have hGs_pow_val : gammaValuation ((φ.symm (am G₀)) ^ (m_uv - 1)) = 0 := by
    by_cases hm1 : m_uv - 1 = 0
    · rw [hm1, pow_zero]
      have h1_am : (1 : FractionRing (MvPolynomial (Fin 2) L)) = am 1 := (map_one am).symm
      rw [h1_am, gammaValuation_algebraMap one_ne_zero]
      have h1_ev : evalGammaZero (1 : MvPolynomial (Fin 2) L) ≠ 0 := by simp
      rw [(evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp h1_ev).2]
      norm_num
    · have hW₀_pos : 0 < W₀.natDegree := by dsimp [m_uv, W₀] at hm1 ⊢; omega
      obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root W₀
        (by rw [Polynomial.degree_eq_natDegree hW₀_ne]; exact_mod_cast ne_of_gt hW₀_pos)
      have hβ_eval : W₀.eval β = 0 := hβ_root
      have hdvd_lin := bivHomog_mod_linear_factor W₀.natDegree W₀ (le_refl _) G₀ W₁ β
      rw [hβ_eval, map_zero, zero_mul, sub_zero, ← hBW₀_eq] at hdvd_lin
      have hBW₀_unit : IsUnit B_W₀ := isUnit_of_mul_isUnit_left (hQ₂_W ▸ hQ₂_unit)
      have hlin_unit : IsUnit (W₁ - MvPolynomial.C β * G₀) :=
        isUnit_of_dvd_unit hdvd_lin hBW₀_unit
      obtain ⟨c₁, hc₁_ne, hlin_C⟩ := exists_eq_C_of_isUnit_mvPoly hlin_unit
      have hφ_lin : φ (am (X 1 - MvPolynomial.C β)) = am (MvPolynomial.C c₁) / am G₀ := by
        have hCβ : φ (am (MvPolynomial.C β)) = am (MvPolynomial.C β) := by
          have hCa : am (MvPolynomial.C β) = algebraMap L _ β := by
            rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L),
              MvPolynomial.algebraMap_eq]
          rw [hCa, AlgEquiv.commutes]
        rw [RingHom.map_sub am, map_sub,
          hφ_w, hCβ, ← hlin_C, RingHom.map_sub am, RingHom.map_mul am]
        change am W₁ / am G₀ - am (MvPolynomial.C β) =
          (am W₁ - am (MvPolynomial.C β) * am G₀) / am G₀
        rw [sub_div, mul_div_cancel_right₀ _ hG₀F]
      have hsymm_lin :
          am (X 1 - MvPolynomial.C β) = am (MvPolynomial.C c₁) / φ.symm (am G₀) := by
        have := congrArg φ.symm hφ_lin
        rw [AlgEquiv.symm_apply_apply, map_div₀] at this
        have hCc₁ : φ.symm (am (MvPolynomial.C c₁)) = am (MvPolynomial.C c₁) := by
          have hCa : am (MvPolynomial.C c₁) = algebraMap L _ c₁ := by
            rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L),
              MvPolynomial.algebraMap_eq]
          rw [hCa, AlgEquiv.commutes]
        rw [hCc₁] at this
        exact this
      have h2_ev : evalGammaZero (X 1 - MvPolynomial.C β : MvPolynomial (Fin 2) L) ≠ 0 := by
        have : evalGammaZero (X 1 - MvPolynomial.C β : MvPolynomial (Fin 2) L) =
            Polynomial.X - Polynomial.C β := by
          simp [evalGammaZero]
        rw [this]
        exact Polynomial.X_sub_C_ne_zero β
      have hX1β_ne : (X 1 - MvPolynomial.C β : MvPolynomial (Fin 2) L) ≠ 0 :=
        fun h0 => h2_ev (by rw [h0, map_zero])
      have hX1βF_ne : am (X 1 - MvPolynomial.C β) ≠ 0 :=
        fun h0 => hX1β_ne (hinj (h0.trans (map_zero am).symm))
      have hGs_eq : φ.symm (am G₀) = am (MvPolynomial.C c₁) / am (X 1 - MvPolynomial.C β) := by
        apply mul_left_cancel₀ hX1βF_ne
        calc am (X 1 - MvPolynomial.C β) * φ.symm (am G₀)
            = (am (MvPolynomial.C c₁) / φ.symm (am G₀)) * φ.symm (am G₀) := by rw [hsymm_lin]
          _ = am (MvPolynomial.C c₁) := div_mul_cancel₀ _ hGs_ne
          _ = am (X 1 - MvPolynomial.C β) *
                (am (MvPolynomial.C c₁) / am (X 1 - MvPolynomial.C β)) :=
              (mul_div_cancel₀ _ hX1βF_ne).symm
      have hGs_val0 : gammaValuation (φ.symm (am G₀)) = 0 := by
        have hCc₁_ne : (MvPolynomial.C c₁ : MvPolynomial (Fin 2) L) ≠ 0 :=
          MvPolynomial.C_ne_zero.mpr hc₁_ne
        rw [gammaValuation_eq_sub hCc₁_ne hX1β_ne hGs_eq]
        have h1_ev : evalGammaZero (MvPolynomial.C c₁ : MvPolynomial (Fin 2) L) ≠ 0 := by
          have : evalGammaZero (MvPolynomial.C c₁ : MvPolynomial (Fin 2) L) = Polynomial.C c₁ := by
            simp [evalGammaZero]
          rw [this]; exact Polynomial.C_ne_zero.mpr hc₁_ne
        rw [(evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp h1_ev).2,
          (evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp h2_ev).2, sub_self]
      have hpow_val : ∀ k : ℕ, (φ.symm (am G₀)) ^ k ≠ 0 ∧
          gammaValuation ((φ.symm (am G₀)) ^ k) = 0 := by
        intro k
        induction k with
        | zero =>
          refine ⟨one_ne_zero, ?_⟩
          have h1_am : (1 : FractionRing (MvPolynomial (Fin 2) L)) = am 1 := (map_one am).symm
          rw [pow_zero, h1_am, gammaValuation_algebraMap one_ne_zero]
          have h1_ev : evalGammaZero (1 : MvPolynomial (Fin 2) L) ≠ 0 := by simp
          rw [(evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp h1_ev).2]
          norm_num
        | succ k ih =>
          refine ⟨pow_ne_zero (k + 1) hGs_ne, ?_⟩
          rw [pow_succ, gammaValuation_mul ih.1 hGs_ne, ih.2, hGs_val0, add_zero]
      exact (hpow_val (m_uv - 1)).2
  -- Final parity contradiction on `φ.symm (am Q₂)`!
  have hQs_val0 : gammaValuation (φ.symm (am Q₂)) = 0 := by
    rw [hQs_C]
    have hCc_ne : (MvPolynomial.C c_Q : MvPolynomial (Fin 2) L) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr hc_Q_ne
    rw [gammaValuation_algebraMap hCc_ne]
    have h_ev : evalGammaZero (MvPolynomial.C c_Q : MvPolynomial (Fin 2) L) ≠ 0 := by
      have : evalGammaZero (MvPolynomial.C c_Q : MvPolynomial (Fin 2) L) = Polynomial.C c_Q := by
        simp [evalGammaZero]
      rw [this]; exact Polynomial.C_ne_zero.mpr hc_Q_ne
    rw [(evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp h_ev).2]
    norm_num
  have hneg_Ms_mem : - φ.symm (am M_F) ∈ tangentSweepSubfield p q u₀ v₀ := by
    rw [hsymm_M]; exact Subfield.neg_mem _ hz_M
  have hneg_Ms_ne : - φ.symm (am M_F) ≠ 0 := neg_ne_zero.mpr hMs_ne
  obtain ⟨m_val, hm_val⟩ :=
    even_gammaValuation_of_mem_sweepSubfield hwr hpar hu₀ hneg_Ms_mem hneg_Ms_ne
  have hpull_eq : φ.symm (am Q₂) =
      ((φ.symm (am G₀)) ^ (m_uv - 1) * (- φ.symm (am M_F))) *
        am (X 0 * Polynomial.aeval (X (1 : Fin 2)) W₀) := by
    have h := hQ₂_pull; dsimp only at h; rw [h]; ring
  have hGs_pow_ne : (φ.symm (am G₀)) ^ (m_uv - 1) ≠ 0 := pow_ne_zero _ hGs_ne
  have hval_rhs := hQs_val0
  rw [hpull_eq,
    gammaValuation_mul (mul_ne_zero hGs_pow_ne hneg_Ms_ne) hgWF_ne,
    gammaValuation_mul hGs_pow_ne hneg_Ms_ne,
    hGs_pow_val, hm_val, hval_gW] at hval_rhs
  omega

/-- **Universal Squarefree-Denominator Coprimality & Direct `numJac` Divisibility**:
Over any characteristic-zero field `L`, whenever the post-Cremona inverse denominator `M` is
squarefree in `L[u₁, u₂]`, the reduced sweep-eliminant derivative `Q₂` is coprime to `G₀` and
divides `(numJac M R₁ R₂)(F₁, F₂)` directly in `L[x, y]`. -/
theorem universal_reduced_sweepEliminant_squarefree_coprime
    {L : Type*} [Field L] [CharZero L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    {M R₁ R₂ F₁ F₂ G₀ W₁ G₂ Q₂ : MvPolynomial (Fin 2) L}
    (hsqM : Squarefree M)
    (hK : IsPlanarKellerPair F₁ F₂)
    (hG₀ : G₀ ≠ 0) (hrel_GW : IsRelPrime G₀ W₁)
    (hMF_G₂ : MvPolynomial.aeval ![F₁, F₂] M =
      G₀ ^ ((v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree) * G₂)
    (hstar1 : G₂ * bivHomog (v₀ * p - u₀ * q).natDegree (v₀ * p - u₀ * q) G₀ W₁ =
      MvPolynomial.aeval ![F₁, F₂] R₁ * bivHomog (max u₀.natDegree v₀.natDegree) v₀ G₀ W₁ -
        MvPolynomial.aeval ![F₁, F₂] R₂ * bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁)
    (hdual_bal :
      ∀ (κ_inv : L), MvPolynomial.C κ_inv * jacobianBracket F₁ F₂ = 1 →
        ∀ j : Fin 2,
          (G₀ ^ ((v₀ * p - u₀ * q).natDegree - 1 - max u₀.natDegree v₀.natDegree) * G₂) * Q₂ *
            (G₀ * kellerDualDerivation κ_inv F₁ F₂ j W₁ -
              W₁ * kellerDualDerivation κ_inv F₁ F₂ j G₀) =
          MvPolynomial.aeval ![F₁, F₂]
              (M * MvPolynomial.pderiv j R₁ - R₁ * MvPolynomial.pderiv j M) *
              bivHomog (max u₀.natDegree v₀.natDegree) v₀ G₀ W₁ -
            MvPolynomial.aeval ![F₁, F₂]
              (M * MvPolynomial.pderiv j R₂ - R₂ * MvPolynomial.pderiv j M) *
              bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁)
    (hQ₂_dvd_GJ : Q₂ ∣ G₀ * MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂)) :
    IsRelPrime G₀ Q₂ ∧ Q₂ ∣ MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂) := by
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let M_F := MvPolynomial.aeval ![F₁, F₂] M
  let R₁_F := MvPolynomial.aeval ![F₁, F₂] R₁
  let R₂_F := MvPolynomial.aeval ![F₁, F₂] R₂
  let B_u := bivHomog m_uv u₀ G₀ W₁
  let B_v := bivHomog m_uv v₀ G₀ W₁
  let B_g := bivHomog d (v₀ * p - u₀ * q) G₀ W₁
  obtain ⟨⟨_, hm_le⟩, hW₀_add2, _, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨g_ne, _⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  have hrel_G_Bg : IsRelPrime G₀ B_g :=
    isRelPrime_bivHomog_of_coeff_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr g_ne) hrel_GW
  have hsq_MF : Squarefree M_F := squarefree_aeval_of_squarefree hK hsqM
  have hrel_GQ : IsRelPrime G₀ Q₂ := by
    intro d_div hdG hdQ
    by_contra hd_nu
    have hd_ne : d_div ≠ 0 := by
      rintro rfl; exact hG₀ (zero_dvd_iff.mp hdG)
    obtain ⟨π, hπ_irr, hπ_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
    have hπ_G : π ∣ G₀ := dvd_trans hπ_d hdG
    have hπ_Q : π ∣ Q₂ := dvd_trans hπ_d hdQ
    have hdm_eq1 : d - m_uv = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ d - m_uv := by omega
      have hsq_dvd : π * π ∣ M_F := by
        have h1 : π * π ∣ G₀ ^ 2 := by rw [sq]; exact mul_dvd_mul hπ_G hπ_G
        have h2 : G₀ ^ 2 ∣ G₀ ^ (d - m_uv) := pow_dvd_pow G₀ hge2
        exact dvd_trans h1 (dvd_trans h2 ⟨G₂, hMF_G₂⟩)
      exact hπ_irr.not_isUnit (hsq_MF π hsq_dvd)
    have hMF_1 : M_F = G₀ * G₂ := by
      change MvPolynomial.aeval ![F₁, F₂] M = G₀ * G₂
      rw [hMF_G₂]; change G₀ ^ (d - m_uv) * G₂ = G₀ * G₂; rw [hdm_eq1, pow_one]
    rcases hπ_G with ⟨G₀', hG₀_fac⟩
    have hnπ_G₀' : ¬ (π ∣ G₀') := fun h =>
      hπ_irr.not_isUnit (hsq_MF π (by
        rw [hMF_1, hG₀_fac]; rcases h with ⟨G₀'', rfl⟩; exact ⟨G₀'' * G₂, by ring⟩))
    have hnπ_G₂ : ¬ (π ∣ G₂) := fun h =>
      hπ_irr.not_isUnit (hsq_MF π (by
        rw [hMF_1, hG₀_fac]; rcases h with ⟨G₂', rfl⟩; exact ⟨G₀' * G₂', by ring⟩))
    rcases hK with ⟨κ, hκ⟩
    let κ_inv : L := ↑κ⁻¹
    have hC_cancel :
        (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
      rw [hκ, ← MvPolynomial.C_mul]
      change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
      rw [Units.inv_mul, map_one]
    obtain ⟨j, hnj⟩ := exists_kellerDualDerivation_not_dvd_of_irreducible hC_cancel hπ_irr
    let D := kellerDualDerivation κ_inv F₁ F₂ j
    have hD_aeval : ∀ Q_base : MvPolynomial (Fin 2) L,
        D (MvPolynomial.aeval ![F₁, F₂] Q_base) =
          MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.pderiv j Q_base) := by
      intro Q_base
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · change MvPolynomial.C κ_inv * jacobianBracket (MvPolynomial.aeval ![F₁, F₂] Q_base) F₂ = _
        rw [jacobianBracket_X_right, ← mul_assoc, mul_comm (MvPolynomial.C κ_inv),
          mul_assoc, hC_cancel, mul_one]
      · change MvPolynomial.C κ_inv * jacobianBracket F₁ (MvPolynomial.aeval ![F₁, F₂] Q_base) = _
        rw [jacobianBracket_X_left, ← mul_assoc, mul_comm (MvPolynomial.C κ_inv),
          mul_assoc, hC_cancel, mul_one]
    have hnπ_DMF : ¬ (π ∣ D M_F) := by
      have hMF_π : M_F = π * (G₀' * G₂) := by rw [hMF_1, hG₀_fac]; ring
      rw [hMF_π, Derivation.leibniz]
      intro hdvd_sum
      have hdvd_prod : π ∣ (G₀' * G₂) * D π := by
        have : (G₀' * G₂) * D π =
            (π * D (G₀' * G₂) + (G₀' * G₂) * D π) - π * D (G₀' * G₂) := by ring
        rw [this]; exact dvd_sub hdvd_sum (dvd_mul_right π _)
      rcases hπ_irr.prime.dvd_or_dvd hdvd_prod with h1 | h2
      · rcases hπ_irr.prime.dvd_or_dvd h1 with h1a | h1b
        · exact hnπ_G₀' h1a
        · exact hnπ_G₂ h1b
      · exact hnj h2
    have hbal := hdual_bal κ_inv hC_cancel j
    have hRHS_eq :
        MvPolynomial.aeval ![F₁, F₂]
            (M * MvPolynomial.pderiv j R₁ - R₁ * MvPolynomial.pderiv j M) * B_v -
          MvPolynomial.aeval ![F₁, F₂]
            (M * MvPolynomial.pderiv j R₂ - R₂ * MvPolynomial.pderiv j M) * B_u =
        M_F * (D R₁_F * B_v - D R₂_F * B_u) - (D M_F) * (G₂ * B_g) := by
      simp only [M_F, R₁_F, R₂_F, hD_aeval, map_sub, map_mul]
      have hs : R₁_F * B_v - R₂_F * B_u = G₂ * B_g := hstar1.symm
      calc (M_F * MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.pderiv j R₁) -
              R₁_F * MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.pderiv j M)) * B_v -
            (M_F * MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.pderiv j R₂) -
              R₂_F * MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.pderiv j M)) * B_u
          = M_F * (MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.pderiv j R₁) * B_v -
              MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.pderiv j R₂) * B_u) -
            MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.pderiv j M) *
              (R₁_F * B_v - R₂_F * B_u) := by ring
        _ = _ := by rw [hs]
    have hπ_MF : π ∣ M_F := by rw [hMF_1, hG₀_fac]; exact ⟨G₀' * G₂, by ring⟩
    have hπ_prod : π ∣ (D M_F) * (G₂ * B_g) := by
      have : (D M_F) * (G₂ * B_g) =
          M_F * (D R₁_F * B_v - D R₂_F * B_u) -
            ((G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ *
              (G₀ * kellerDualDerivation κ_inv F₁ F₂ j W₁ -
                W₁ * kellerDualDerivation κ_inv F₁ F₂ j G₀)) := by
        change (D M_F) * (G₂ * B_g) = M_F * (D R₁_F * B_v - D R₂_F * B_u) - _
        rw [hbal, hRHS_eq]; ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left hπ_MF _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hπ_Q _) _)
    have hπ_G₂Bg : π ∣ G₂ * B_g :=
      (hπ_irr.prime.dvd_or_dvd hπ_prod).resolve_left hnπ_DMF
    have hπ_Bg : π ∣ B_g :=
      (hπ_irr.prime.dvd_or_dvd hπ_G₂Bg).resolve_left hnπ_G₂
    exact hπ_irr.not_isUnit (hrel_G_Bg ⟨G₀', hG₀_fac⟩ hπ_Bg)
  exact ⟨hrel_GQ, dvd_of_isRelPrime_dvd_mul_left hrel_GQ.symm hQ₂_dvd_GJ⟩

/-- **Universal Squarefree-Denominator Constant-`numJac` Post-Cremona Exclusion**:
Over any algebraically closed characteristic-zero field `L`, if a post-Cremona map `Ψ ∈ Cr₂(L)` has
inverse `(R₁ / M, R₂ / M)` with `Squarefree M` and `IsUnit (numJac M R₁ R₂)` (which encompasses
every projective linear transformation `Ψ ∈ PGL₃(L)` as an immediate special case), then for
**100% of arbitrary pre-Cremona maps `φ ∈ Cr₂(L)`** and every non-collinear polynomial curve sweep,
`F = Ψ ∘ T ∘ Φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_squarefree_denom_isUnit_numJac_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {M R₁ R₂ F₁ F₂ : MvPolynomial (Fin 2) L}
    (hsqM : Squarefree M)
    (hJ_unit : IsUnit (numJac M R₁ R₂))
    (hΨ_inv0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₁ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hΨ_inv1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) R₂ /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) M)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hM : M ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsqM)
  obtain ⟨d₀, u₀, v₀, au, bv, hd₀, hu₀, hu_eq, hv_eq, hpar₀, hbez⟩ :=
    exists_primitive_velocity hpar hu
  let φ' := (velocityScalingCremona d₀ hd₀).trans φ
  have hF₁' : am F₁ = φ' (sweepFieldEmbedding hwr hpar₀ hu₀ (Ψ (am (X 0)))) := by
    change am F₁ =
      φ (velocityScalingCremona d₀ hd₀ (sweepFieldEmbedding hwr hpar₀ hu₀ (Ψ (am (X 0)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwr hpar hu hd₀ hu₀ hu_eq hv_eq hpar₀]
    exact hF₁
  have hF₂' : am F₂ = φ' (sweepFieldEmbedding hwr hpar₀ hu₀ (Ψ (am (X 1)))) := by
    change am F₂ =
      φ (velocityScalingCremona d₀ hd₀ (sweepFieldEmbedding hwr hpar₀ hu₀ (Ψ (am (X 1)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwr hpar hu hd₀ hu₀ hu_eq hv_eq hpar₀]
    exact hF₂
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ' (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, _⟩, ⟨hstar1, _⟩, _, hQ₂_pull, hdual_bal, hQ₂_dvd_GJ,
      ⟨hQ₂_W, _, _, _⟩, _⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout hwr hpar₀ hu₀ hbez φ' Ψ
      hM hΨ_inv0 hΨ_inv1 hF₁' hF₂' hK hG₀ hrel_GW hφ_w
  have hnot_unit := universal_reduced_sweepEliminant_not_isUnit hwr hpar₀ hu₀ hbez φ' Ψ
    hM hG₀ hF₁' hF₂' hK hφ_w hQ₂_pull rfl hQ₂_W
  have hQ₂_dvd_JF :=
    (universal_reduced_sweepEliminant_squarefree_coprime hwr hpar₀ hu₀ hbez hsqM hK
      hG₀ hrel_GW hMF_G₂ hstar1 hdual_bal hQ₂_dvd_GJ).2
  have hJF_unit : IsUnit (MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂)) := by
    rcases exists_eq_C_of_isUnit_mvPoly hJ_unit with ⟨cJ, hcJ_ne, hJ_C⟩
    rw [hJ_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 cJ hcJ_ne)).isUnit
  exact hnot_unit (isUnit_of_dvd_unit hQ₂_dvd_JF hJF_unit)

end UniversalReducedEliminantAndCramerBezout

/-!
## 3. Higher-Degree Non-`PGL₃` Post-Cremona Exclusions Against 100% of `Φ ∈ Cr₂(K)`
-/

section HigherDegreePostExclusions

/-- Invertible affine automorphisms `α_aff ∈ Aff₂(K) ⊂ Aut(𝔸²_K)` acting on `(U, V)`-coordinates. -/
def IsAffinePolyAut {K : Type*} [Field K]
    (α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) : Prop :=
  ∃ a₁₁ a₁₂ a₁₀ a₂₁ a₂₂ a₂₀ : K,
    a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0 ∧
    α_aff (X 0) = MvPolynomial.C a₁₁ * X 0 + MvPolynomial.C a₁₂ * X 1 + MvPolynomial.C a₁₀ ∧
    α_aff (X 1) = MvPolynomial.C a₂₁ * X 0 + MvPolynomial.C a₂₂ * X 1 + MvPolynomial.C a₂₀

/-- **Universal Two-Sided Post-Conjugation Transfer (`Aut(𝔸²_K) ∘ Ψ ∘ Aff₂(K)`)**:
If a birational transformation `Ψ ∈ Cr₂(K)` never produces a planar Keller pair across any
non-collinear polynomial curve `(p, q)`, any nonzero tangent-parallel velocity `(u, v)`, and any
pre-Cremona `φ ∈ Cr₂(K)`, then **every** double-coset conjugate
`(cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff))`
with `α_post ∈ Aut(𝔸²_K)` and `α_aff ∈ Aff₂(K)` is likewise excluded across **100% of
`φ ∈ Cr₂(K)`**. -/
theorem not_isPlanarKellerPair_of_postAut_preAff_conjugate
    {K : Type*} [Field K] [CharZero K]
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (hexcl :
      ∀ {p' q' u' v' : Polynomial K}
        (hwr' : p'.derivative * q'.derivative.derivative ≠
          q'.derivative * p'.derivative.derivative)
        (hpar' : p'.derivative * v' = q'.derivative * u') (hu' : u' ≠ 0)
        (φ' : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
        {G₁ G₂ : MvPolynomial (Fin 2) K},
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G₁ =
          φ' (sweepFieldEmbedding hwr' hpar' hu'
            (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
              (X 0)))) →
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G₂ =
          φ' (sweepFieldEmbedding hwr' hpar' hu'
            (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
              (X 1)))) →
        ¬ IsPlanarKellerPair G₁ G₂)
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans (Ψ.trans (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  -- Step 1: Absorb `α_post ∈ Aut(𝔸²_K)` into `(G₁, G₂) = α_post⁻¹(F₁, F₂)`
  let A₀ := α_post.symm (X 0)
  let A₁ := α_post.symm (X 1)
  let G₁ := MvPolynomial.aeval ![F₁, F₂] A₀
  let G₂ := MvPolynomial.aeval ![F₁, F₂] A₁
  let Ψ_aff := Ψ.trans (cremonaOfPolyAut α_aff)
  have hα_eq : ∀ P : MvPolynomial (Fin 2) K,
      MvPolynomial.aeval ![α_post (X 0), α_post (X 1)] P = α_post P := by
    let p1 : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval ![α_post (X 0), α_post (X 1)]
    have hp : p1 = α_post.toAlgHom := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [p1]
    exact fun P => congrArg (fun ψ => ψ P) hp
  have haev_am : ∀ P : MvPolynomial (Fin 2) K,
      am (MvPolynomial.aeval ![F₁, F₂] P) =
        φ (sweepFieldEmbedding hwr hpar hu (Ψ_aff (am (α_post P)))) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      have h1 : MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.C a) = MvPolynomial.C a :=
        MvPolynomial.aeval_C _ a
      have h2 : α_post (MvPolynomial.C a) = MvPolynomial.C a := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
      have hCa : am (MvPolynomial.C a) = algebraMap K _ a := by
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
      rw [h1, h2, hCa, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes]
    | add P₁ P₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
    | mul_X P₁ j ih =>
      fin_cases j
      · simp only [Fin.zero_eta, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, ih]
        congr 1
        have hX0_aut : cremonaOfPolyAut α_post (am (X 0)) = am (α_post (X 0)) :=
          cremonaOfPolyAut_algebraMap α_post (X 0)
        change am F₁ = φ (sweepFieldEmbedding hwr hpar hu (Ψ_aff (am (α_post (X 0)))))
        rw [← hX0_aut]; exact hF₁
      · simp only [Fin.mk_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero, ih]
        congr 1
        have hX1_aut : cremonaOfPolyAut α_post (am (X 1)) = am (α_post (X 1)) :=
          cremonaOfPolyAut_algebraMap α_post (X 1)
        change am F₂ = φ (sweepFieldEmbedding hwr hpar hu (Ψ_aff (am (α_post (X 1)))))
        rw [← hX1_aut]; exact hF₂
  have hG₁ : am G₁ = φ (sweepFieldEmbedding hwr hpar hu (Ψ_aff (am (X 0)))) := by
    dsimp [G₁, A₀]; rw [haev_am, AlgEquiv.apply_symm_apply]
  have hG₂ : am G₂ = φ (sweepFieldEmbedding hwr hpar hu (Ψ_aff (am (X 1)))) := by
    dsimp [G₂, A₁]; rw [haev_am, AlgEquiv.apply_symm_apply]
  have hA_id0 : MvPolynomial.aeval ![α_post (X 0), α_post (X 1)] A₀ = X 0 := by
    rw [hα_eq]; exact α_post.apply_symm_apply (X 0)
  have hA_id1 : MvPolynomial.aeval ![α_post (X 0), α_post (X 1)] A₁ = X 1 := by
    rw [hα_eq]; exact α_post.apply_symm_apply (X 1)
  have hjb_one := jacobianBracket_aeval (α_post (X 0)) (α_post (X 1)) A₀ A₁
  rw [hA_id0, hA_id1,
    show jacobianBracket (X 0 : MvPolynomial (Fin 2) K) (X 1) = 1 by
      unfold jacobianBracket; simp [pderiv_X]] at hjb_one
  have hu_ev : IsUnit (MvPolynomial.aeval ![α_post (X 0), α_post (X 1)]
      (jacobianBracket A₀ A₁)) :=
    ⟨{ val := MvPolynomial.aeval ![α_post (X 0), α_post (X 1)] (jacobianBracket A₀ A₁)
       inv := jacobianBracket (α_post (X 0)) (α_post (X 1))
       val_inv := hjb_one.symm
       inv_val := by rw [mul_comm]; exact hjb_one.symm }, rfl⟩
  have hu_jbA : IsUnit (jacobianBracket A₀ A₁) := by
    rw [hα_eq] at hu_ev
    rcases hu_ev with ⟨u_ev, hu_eq⟩
    exact ⟨Units.map α_post.symm.toRingEquiv.toRingHom.toMonoidHom u_ev, by
      change α_post.symm (u_ev : MvPolynomial (Fin 2) K) = _
      rw [hu_eq, AlgEquiv.symm_apply_apply]⟩
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu_jbA
  rcases hu_jbA with ⟨cA, hcA_u, hjbA_eq⟩
  rcases hK with ⟨κu, hjbF⟩
  have hKG : IsPlanarKellerPair G₁ G₂ := by
    refine ⟨hcA_u.unit * κu, ?_⟩
    dsimp [G₁, G₂]
    rw [jacobianBracket_aeval, hjbA_eq, hjbF, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, ← map_mul]
  -- Step 2: Absorb `α_aff ∈ Aff₂(K)` into the curve `(p', q')` and velocity `(u', v')`
  rcases haff with ⟨a₁₁, a₁₂, a₁₀, a₂₁, a₂₂, a₂₀, hdet, hα0, hα1⟩
  let p' : Polynomial K := Polynomial.C a₁₁ * p + Polynomial.C a₁₂ * q + Polynomial.C a₁₀
  let q' : Polynomial K := Polynomial.C a₂₁ * p + Polynomial.C a₂₂ * q + Polynomial.C a₂₀
  let u' : Polynomial K := Polynomial.C a₁₁ * u + Polynomial.C a₁₂ * v
  let v' : Polynomial K := Polynomial.C a₂₁ * u + Polynomial.C a₂₂ * v
  have hp'_d : p'.derivative = Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative := by
    dsimp [p']
    rw [Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
      Polynomial.derivative_C, add_zero]
  have hq'_d : q'.derivative = Polynomial.C a₂₁ * p.derivative + Polynomial.C a₂₂ * q.derivative := by
    dsimp [q']
    rw [Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
      Polynomial.derivative_C, add_zero]
  have hp'_dd : p'.derivative.derivative =
      Polynomial.C a₁₁ * p.derivative.derivative + Polynomial.C a₁₂ * q.derivative.derivative := by
    rw [hp'_d, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  have hq'_dd : q'.derivative.derivative =
      Polynomial.C a₂₁ * p.derivative.derivative + Polynomial.C a₂₂ * q.derivative.derivative := by
    rw [hq'_d, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
  have hwr' : p'.derivative * q'.derivative.derivative ≠
      q'.derivative * p'.derivative.derivative := by
    intro h0
    have hdiff0 : p'.derivative * q'.derivative.derivative -
        q'.derivative * p'.derivative.derivative = 0 := sub_eq_zero.mpr h0
    have hfac : p'.derivative * q'.derivative.derivative -
        q'.derivative * p'.derivative.derivative =
        Polynomial.C (a₁₁ * a₂₂ - a₁₂ * a₂₁) *
          (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) := by
      rw [hp'_dd, hq'_dd, hp'_d, hq'_d]
      simp only [Polynomial.C_sub, Polynomial.C_mul]
      ring
    rw [hfac] at hdiff0
    rcases mul_eq_zero.mp hdiff0 with hC0 | hwr0
    · exact hdet (Polynomial.C_eq_zero.mp hC0)
    · exact hwr (sub_eq_zero.mp hwr0)
  have hpar' : p'.derivative * v' = q'.derivative * u' := by
    apply sub_eq_zero.mp
    have hfac : p'.derivative * v' - q'.derivative * u' =
        Polynomial.C (a₁₁ * a₂₂ - a₁₂ * a₂₁) * (p.derivative * v - q.derivative * u) := by
      dsimp [u', v']
      rw [hp'_d, hq'_d]
      simp only [Polynomial.C_sub, Polynomial.C_mul]
      ring
    rw [hfac, sub_eq_zero.mpr hpar, mul_zero]
  have hu' : u' ≠ 0 := by
    intro hu'0
    have hmul_p : (Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative) * u = 0 := by
      have : (Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative) * u =
          p.derivative * u' - Polynomial.C a₁₂ * (p.derivative * v - q.derivative * u) := by
        dsimp [u']; ring
      rw [this, hu'0, sub_eq_zero.mpr hpar, mul_zero, mul_zero, sub_zero]
    have hlin1 : Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative = 0 :=
      (mul_eq_zero.mp hmul_p).resolve_right hu
    have hlin2 : Polynomial.C a₁₁ * p.derivative.derivative +
        Polynomial.C a₁₂ * q.derivative.derivative = 0 := by
      have := congrArg Polynomial.derivative hlin1
      simpa only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_zero] using this
    have hW_ne : p.derivative * q.derivative.derivative -
        q.derivative * p.derivative.derivative ≠ 0 := sub_ne_zero.mpr hwr
    have ha₁₁_0 : a₁₁ = 0 := by
      have h1 : Polynomial.C a₁₁ *
          (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) = 0 := by
        have : Polynomial.C a₁₁ *
            (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) =
          (Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative) *
            q.derivative.derivative -
          (Polynomial.C a₁₁ * p.derivative.derivative +
            Polynomial.C a₁₂ * q.derivative.derivative) * q.derivative := by ring
        rw [this, hlin1, hlin2, zero_mul, zero_mul, sub_zero]
      exact Polynomial.C_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hW_ne)
    have ha₁₂_0 : a₁₂ = 0 := by
      have h2 : Polynomial.C a₁₂ *
          (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) = 0 := by
        have : Polynomial.C a₁₂ *
            (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative) =
          p.derivative *
            (Polynomial.C a₁₁ * p.derivative.derivative +
              Polynomial.C a₁₂ * q.derivative.derivative) -
          p.derivative.derivative *
            (Polynomial.C a₁₁ * p.derivative + Polynomial.C a₁₂ * q.derivative) := by ring
        rw [this, hlin1, hlin2, mul_zero, mul_zero, sub_zero]
      exact Polynomial.C_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hW_ne)
    apply hdet
    rw [ha₁₁_0, ha₁₂_0]; ring
  have hsweep_aff : ∀ z : FractionRing (MvPolynomial (Fin 2) K),
      sweepFieldEmbedding hwr hpar hu (cremonaOfPolyAut α_aff z) =
        sweepFieldEmbedding hwr' hpar' hu' z := by
    let hom1 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) K) :=
      (sweepFieldEmbedding hwr hpar hu).toRingHom.comp (cremonaOfPolyAut α_aff).toRingHom
    let hom2 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) K) :=
      (sweepFieldEmbedding hwr' hpar' hu').toRingHom
    have heq : hom1 = hom2 := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
      apply MvPolynomial.ringHom_ext
      · intro c
        change sweepFieldEmbedding hwr hpar hu (cremonaOfPolyAut α_aff (am (MvPolynomial.C c))) =
          sweepFieldEmbedding hwr' hpar' hu' (am (MvPolynomial.C c))
        have hCa : am (MvPolynomial.C c) = algebraMap K _ c := by
          rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K), MvPolynomial.algebraMap_eq]
        rw [hCa, AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes]
      · intro i
        change sweepFieldEmbedding hwr hpar hu (cremonaOfPolyAut α_aff (am (X i))) =
          sweepFieldEmbedding hwr' hpar' hu' (am (X i))
        rw [cremonaOfPolyAut_algebraMap]
        dsimp [am]
        rw [sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap]
        congr 1
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · rw [hα0]
          dsimp [p', u', sweepT₁, sweepT₂]
          simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
            Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        · rw [hα1]
          dsimp [q', v', sweepT₁, sweepT₂]
          simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
            Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
    exact fun z => congrArg (fun ψ => ψ z) heq
  have hG₁' : am G₁ = φ (sweepFieldEmbedding hwr' hpar' hu' (Ψ (am (X 0)))) := by
    rw [hG₁]; change φ (sweepFieldEmbedding hwr hpar hu (cremonaOfPolyAut α_aff (Ψ (am (X 0))))) = _
    rw [hsweep_aff]
  have hG₂' : am G₂ = φ (sweepFieldEmbedding hwr' hpar' hu' (Ψ (am (X 1)))) := by
    rw [hG₂]; change φ (sweepFieldEmbedding hwr hpar hu (cremonaOfPolyAut α_aff (Ψ (am (X 1))))) = _
    rw [hsweep_aff]
  exact hexcl hwr' hpar' hu' φ hG₁' hG₂' hKG

private theorem exists_root_and_linear_factor_dvd_of_irreducible_dvd_bivHomog
    {L : Type*} [Field L] [IsAlgClosed L]
    {n : ℕ} {f : Polynomial L} (hf : f ≠ 0) (hdeg : f.natDegree ≤ n)
    {G₀ W₁ π : MvPolynomial (Fin 2) L}
    (hG₀ : G₀ ≠ 0) (hπ : Irreducible π) (hnπG : ¬ (π ∣ G₀))
    (hdvd : π ∣ bivHomog n f G₀ W₁) :
    ∃ β : L, f.eval β = 0 ∧ π ∣ (W₁ - MvPolynomial.C β * G₀) := by
  obtain ⟨S, hS_len, hf_eq⟩ := exists_list_linear_factors_algClosed f hf
  have hlen : S.length ≤ n := by omega
  have hfac := bivHomog_linear_factors_prod n f.leadingCoeff S hlen hG₀ W₁
  rw [← hf_eq] at hfac
  rw [hfac] at hdvd
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hnπ_CG : ¬ (π ∣ MvPolynomial.C f.leadingCoeff * G₀ ^ (n - S.length)) := by
    intro h
    rcases hπ.prime.dvd_or_dvd h with h1 | h2
    · exact hπ.not_isUnit
        (isUnit_of_dvd_unit h1 (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hlc_ne)).isUnit)
    · exact hnπG (hπ.prime.dvd_of_dvd_pow h2)
  have hdvd_prod : π ∣ (S.map (fun β => W₁ - MvPolynomial.C β * G₀)).prod :=
    (hπ.prime.dvd_or_dvd hdvd).resolve_left hnπ_CG
  have hex_mem : ∀ T : List L,
      π ∣ (T.map (fun β => W₁ - MvPolynomial.C β * G₀)).prod →
      ∃ β ∈ T, π ∣ (W₁ - MvPolynomial.C β * G₀) := by
    intro T
    induction T with
    | nil =>
      intro h1
      rw [List.map_nil, List.prod_nil] at h1
      exact False.elim (hπ.not_isUnit (isUnit_of_dvd_one h1))
    | cons β T' ih =>
      intro hcons
      rw [List.map_cons, List.prod_cons] at hcons
      rcases hπ.prime.dvd_or_dvd hcons with hhead | htail
      · exact ⟨β, List.mem_cons_self, hhead⟩
      · obtain ⟨β', hmem', hd'⟩ := ih htail
        exact ⟨β', List.mem_cons_of_mem β hmem', hd'⟩
  obtain ⟨β, hβ_mem, hπ_lin⟩ := hex_mem S hdvd_prod
  have hprod_eval : ∀ T : List L, β ∈ T →
      ((T.map (fun γ => Polynomial.X - Polynomial.C γ)).prod).eval β = 0 := by
    intro T
    induction T with
    | nil => intro h; cases h
    | cons γ T' ih =>
      intro hmem
      rw [List.map_cons, List.prod_cons, Polynomial.eval_mul]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · simp
      · rw [ih hmem', mul_zero]
  refine ⟨β, ?_, hπ_lin⟩
  nth_rw 1 [hf_eq]
  rw [Polynomial.eval_mul, hprod_eval S hβ_mem, mul_zero]

private theorem bivHomog_sq_linear_factor_dvd_of_double_root
    {L : Type*} [Field L]
    {n : ℕ} {f : Polynomial L} (hf : f ≠ 0) (hdeg : f.natDegree ≤ n)
    {β : L} (h0 : f.eval β = 0) (h1 : f.derivative.eval β = 0)
    {G₀ W₁ : MvPolynomial (Fin 2) L} (hG₀ : G₀ ≠ 0) :
    (W₁ - MvPolynomial.C β * G₀) ^ 2 ∣ bivHomog n f G₀ W₁ := by
  obtain ⟨g, hg_eq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hg_ne : g ≠ 0 := fun h => hf (by rw [hg_eq, h, mul_zero])
  have hg_eval0 : g.eval β = 0 := by
    have hdf := congrArg Polynomial.derivative hg_eq
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul] at hdf
    have hev := congrArg (Polynomial.eval β) hdf
    simpa [h1] using hev.symm
  obtain ⟨h, hh_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hg_eval0
  have hh_ne : h ≠ 0 := fun h0' => hg_ne (by rw [hh_eq, h0', mul_zero])
  have hX_ne : (Polynomial.X - Polynomial.C β : Polynomial L) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero β
  have hf_deg : f.natDegree = h.natDegree + 2 := by
    rw [hg_eq, hh_eq,
      Polynomial.natDegree_mul hX_ne (mul_ne_zero hX_ne hh_ne),
      Polynomial.natDegree_mul hX_ne hh_ne, Polynomial.natDegree_X_sub_C]
    omega
  have hh_le : h.natDegree ≤ n - 2 := by omega
  have hn_ge2 : 2 ≤ n := by omega
  refine ⟨bivHomog (n - 2) h G₀ W₁, ?_⟩
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hG₀F : am G₀ ≠ 0 := fun h0' => hG₀ (hinj (h0'.trans (map_zero am).symm))
  apply hinj
  rw [RingHom.map_mul, RingHom.map_pow,
    bivHomog_frac_eval n f hdeg hG₀ W₁,
    bivHomog_frac_eval (n - 2) h hh_le hG₀ W₁]
  have hf_aeval :
      Polynomial.aeval (am W₁ / am G₀) f =
        (am W₁ / am G₀ - am (MvPolynomial.C β)) ^ 2 *
          Polynomial.aeval (am W₁ / am G₀) h := by
    nth_rw 1 [hg_eq]
    rw [hh_eq]
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    have hCβ : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) β = am (MvPolynomial.C β) := by
      rw [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L), MvPolynomial.algebraMap_eq]
    rw [hCβ]; ring
  rw [hf_aeval, RingHom.map_sub, RingHom.map_mul]
  have hsplit : (am G₀) ^ n = (am G₀) ^ 2 * (am G₀) ^ (n - 2) := by
    rw [← pow_add]; congr 1; omega
  have hstep : am G₀ * (am W₁ / am G₀ - am (MvPolynomial.C β)) =
      am W₁ - am (MvPolynomial.C β) * am G₀ := by
    rw [mul_sub, mul_div_cancel₀ _ hG₀F]; ring
  rw [hsplit]
  calc (am G₀) ^ 2 * (am G₀) ^ (n - 2) *
        ((am W₁ / am G₀ - am (MvPolynomial.C β)) ^ 2 *
          Polynomial.aeval (am W₁ / am G₀) h)
      = (am G₀ * (am W₁ / am G₀ - am (MvPolynomial.C β))) ^ 2 *
          ((am G₀) ^ (n - 2) * Polynomial.aeval (am W₁ / am G₀) h) := by ring
    _ = _ := by rw [hstep]

private theorem pderiv_map_mvPoly_hd {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (i : Fin 2) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv i (MvPolynomial.map iKL P) =
      MvPolynomial.map iKL (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, pderiv_C, pderiv_C, map_zero]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
  | mul_X P₁ j ih =>
    rw [map_mul, MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz,
      map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, MvPolynomial.map_X, ih]
    by_cases hij : j = i
    · subst hij
      have hpK : pderiv j (X j : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
      have hpL : pderiv j (X j : MvPolynomial (Fin 2) L) = 1 := by simp [pderiv_X]
      rw [hpK, hpL, map_one]
    · have hpK : pderiv i (X j : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X, hij]
      have hpL : pderiv i (X j : MvPolynomial (Fin 2) L) = 0 := by simp [pderiv_X, hij]
      rw [hpK, hpL, map_zero]

private theorem map_aeval_X_poly_hd {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

private theorem laurentMonomial_algClosed_primitive_transfer
    {K : Type*} [Field K] [CharZero K]
    (a b c d_e : ℤ) (hdet : a * d_e - b * c = 1 ∨ a * d_e - b * c = -1)
    (hL_excl :
      ∀ {p₀ q₀ u₀ v₀ au bv : Polynomial (AlgebraicClosure K)}
        (hwr₀ : p₀.derivative * q₀.derivative.derivative ≠
          q₀.derivative * p₀.derivative.derivative)
        (hpar₀ : p₀.derivative * v₀ = q₀.derivative * u₀) (hu₀ : u₀ ≠ 0)
        (_hbez : au * u₀ + bv * v₀ = 1)
        (φ₀ : FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K)) ≃ₐ[AlgebraicClosure K]
          FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K)))
        {G₁ G₂ : MvPolynomial (Fin 2) (AlgebraicClosure K)},
        algebraMap (MvPolynomial (Fin 2) (AlgebraicClosure K))
            (FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K))) G₁ =
          φ₀ (sweepFieldEmbedding hwr₀ hpar₀ hu₀
            (laurentMonomialCremona (AlgebraicClosure K) a b c d_e hdet
              (algebraMap (MvPolynomial (Fin 2) (AlgebraicClosure K))
                (FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K))) (X 0)))) →
        algebraMap (MvPolynomial (Fin 2) (AlgebraicClosure K))
            (FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K))) G₂ =
          φ₀ (sweepFieldEmbedding hwr₀ hpar₀ hu₀
            (laurentMonomialCremona (AlgebraicClosure K) a b c d_e hdet
              (algebraMap (MvPolynomial (Fin 2) (AlgebraicClosure K))
                (FractionRing (MvPolynomial (Fin 2) (AlgebraicClosure K))) (X 1)))) →
        ¬ IsPlanarKellerPair G₁ G₂)
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K a b c d_e hdet
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K a b c d_e hdet
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let L := AlgebraicClosure K
  let iKL : K →+* L := algebraMap K L
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  let pL := p.map iKL
  let qL := q.map iKL
  let uL := u.map iKL
  let vL := v.map iKL
  have hwrL : pL.derivative * qL.derivative.derivative ≠
      qL.derivative * pL.derivative.derivative := by
    intro h0
    apply hwr
    apply Polynomial.map_injective iKL iKL.injective
    simpa only [pL, qL, Polynomial.derivative_map, Polynomial.map_mul] using h0
  have hparL : pL.derivative * vL = qL.derivative * uL := by
    dsimp only [pL, qL, uL, vL]
    rw [Polynomial.derivative_map, Polynomial.derivative_map,
      ← Polynomial.map_mul, ← Polynomial.map_mul, hpar]
  have huL : uL ≠ 0 := fun h0 =>
    hu (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  let φL := baseChangeCremona iKL φ
  have hsweep_comm : ∀ z : FractionRing (MvPolynomial (Fin 2) K),
      sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL z) =
        baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu z) := by
    let hom1 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) L) :=
      (sweepFieldEmbedding hwrL hparL huL).toRingHom.comp (baseChangeFracHom iKL)
    let hom2 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) L) :=
      (baseChangeFracHom iKL).comp (sweepFieldEmbedding hwr hpar hu).toRingHom
    have heq : hom1 = hom2 := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
      apply MvPolynomial.ringHom_ext
      · intro c_s
        change sweepFieldEmbedding hwrL hparL huL
            (baseChangeFracHom iKL (amK (MvPolynomial.C c_s))) =
          baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu (amK (MvPolynomial.C c_s)))
        rw [baseChangeFracHom_algebraMap, MvPolynomial.map_C,
          sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap,
          MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
          baseChangeFracHom_algebraMap, MvPolynomial.map_C]
      · intro i
        change sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL (amK (X i))) =
          baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu (amK (X i)))
        rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X,
          sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap,
          baseChangeFracHom_algebraMap]
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, sweepT₁,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_hd]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly_hd]; rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  let ΨK := laurentMonomialCremona K a b c d_e hdet
  let ΨL := laurentMonomialCremona L a b c d_e hdet
  have hΨ0_bc : baseChangeFracHom iKL (ΨK (amK (X 0))) = ΨL (amL (X 0)) := by
    dsimp [ΨK, ΨL, amK, amL]
    rw [laurentMonomialCremona_X_zero, laurentMonomialCremona_X_zero,
      map_mul, map_zpow₀, map_zpow₀, baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap,
      MvPolynomial.map_X, MvPolynomial.map_X]
  have hΨ1_bc : baseChangeFracHom iKL (ΨK (amK (X 1))) = ΨL (amL (X 1)) := by
    dsimp [ΨK, ΨL, amK, amL]
    rw [laurentMonomialCremona_X_one, laurentMonomialCremona_X_one,
      map_mul, map_zpow₀, map_zpow₀, baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap,
      MvPolynomial.map_X, MvPolynomial.map_X]
  obtain ⟨dL, u₀, v₀, au, bv, hdL, hu₀, huL_eq, hvL_eq, hpar₀, hbez⟩ :=
    exists_primitive_velocity hparL huL
  let φL' := (velocityScalingCremona dL hdL).trans φL
  have hFL₁ : amL (MvPolynomial.map iKL F₁) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))) := by
    change amL (MvPolynomial.map iKL F₁) =
      φL (velocityScalingCremona dL hdL (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 0)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hdL hu₀
        huL_eq hvL_eq hpar₀,
      ← hΨ0_bc, hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₁, baseChangeFracHom_algebraMap]
  have hFL₂ : amL (MvPolynomial.map iKL F₂) =
      φL' (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))) := by
    change amL (MvPolynomial.map iKL F₂) =
      φL (velocityScalingCremona dL hdL (sweepFieldEmbedding hwrL hpar₀ hu₀ (ΨL (amL (X 1)))))
    rw [← sweepFieldEmbedding_eq_velocityScalingCremona_comp hwrL hparL huL hdL hu₀
        huL_eq hvL_eq hpar₀,
      ← hΨ1_bc, hsweep_comm,
      show φL (baseChangeFracHom iKL _) = baseChangeFracHom iKL (φ _) from
        baseChangeCremona_fracHom iKL φ _,
      ← hF₂, baseChangeFracHom_algebraMap]
  have hKL : IsPlanarKellerPair (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) := by
    rcases hK with ⟨uK, huK⟩
    refine ⟨Units.map iKL.toMonoidHom uK, ?_⟩
    have hmap_jb :
        jacobianBracket (MvPolynomial.map iKL F₁) (MvPolynomial.map iKL F₂) =
          MvPolynomial.map iKL (jacobianBracket F₁ F₂) := by
      unfold jacobianBracket
      rw [pderiv_map_mvPoly_hd, pderiv_map_mvPoly_hd,
        pderiv_map_mvPoly_hd, pderiv_map_mvPoly_hd,
        map_sub, map_mul, map_mul]
    rw [hmap_jb, huK, MvPolynomial.map_C]
    rfl
  exact hL_excl hwrL hpar₀ hu₀ hbez φL' hFL₁ hFL₂ hKL

/-! ### 3B. Noether–Castelnuovo Standard Quadratic Cremona Involution `Ψ_Cr(U, V) = (1/U, 1/V)` -/

private theorem irreducible_X0_mvPoly {L : Type*} [Field L] :
    Irreducible (X 0 : MvPolynomial (Fin 2) L) := by
  have h := irreducible_linear_mvPoly (L := L) (α := 1) (β := 0) (δ := 0) (Or.inl one_ne_zero)
  simpa using h

private theorem irreducible_X1_mvPoly {L : Type*} [Field L] :
    Irreducible (X 1 : MvPolynomial (Fin 2) L) := by
  have h := irreducible_linear_mvPoly (L := L) (α := 0) (β := 1) (δ := 0) (Or.inr one_ne_zero)
  simpa using h

private theorem isRelPrime_X0_X1_mvPoly {L : Type*} [Field L] :
    IsRelPrime (X 0 : MvPolynomial (Fin 2) L) (X 1) := by
  intro d hd0 hd1
  by_contra hd_nu
  have hassoc : Associated (X 0 : MvPolynomial (Fin 2) L) d :=
    (irreducible_X0_mvPoly.dvd_iff.mp hd0).resolve_left hd_nu
  have h01 : (X 0 : MvPolynomial (Fin 2) L) ∣ X 1 := dvd_trans hassoc.dvd hd1
  rcases h01 with ⟨Q, hQ⟩
  have hev := congrArg evalGammaZero hQ
  have hL : evalGammaZero (X 1 : MvPolynomial (Fin 2) L) = Polynomial.X := by simp [evalGammaZero]
  have hR : evalGammaZero ((X 0 : MvPolynomial (Fin 2) L) * Q) = 0 := by simp [evalGammaZero]
  rw [hL, hR] at hev
  exact Polynomial.X_ne_zero hev

theorem not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticCremonaInvolution_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 0 (-1) (Or.inl (by norm_num))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 0 (-1) (Or.inl (by norm_num))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  let Ψ_Cr := laurentMonomialCremona L (-1) 0 0 (-1) (Or.inl (by norm_num))
  let M : MvPolynomial (Fin 2) L := X 0 * X 1
  let R₁ : MvPolynomial (Fin 2) L := X 1
  let R₂ : MvPolynomial (Fin 2) L := X 0
  have hX0_ne : (X 0 : MvPolynomial (Fin 2) L) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1_ne : (X 1 : MvPolynomial (Fin 2) L) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hM : M ≠ 0 := mul_ne_zero hX0_ne hX1_ne
  have hX0F_ne : am (X 0) ≠ 0 := fun h0 => hX0_ne (hinj (h0.trans (map_zero am).symm))
  have hX1F_ne : am (X 1) ≠ 0 := fun h0 => hX1_ne (hinj (h0.trans (map_zero am).symm))
  have hΨ_inv0 : Ψ_Cr.symm (am (X 0)) = am R₁ / am M := by
    change (laurentMonomialCremona L (-1) 0 0 (-1) (Or.inl (by norm_num))).symm (am (X 0)) = _
    dsimp [am, M, R₁]
    rw [laurentMonomialCremona_symm_X_zero]
    norm_num
    field_simp [hX0F_ne, hX1F_ne]
  have hΨ_inv1 : Ψ_Cr.symm (am (X 1)) = am R₂ / am M := by
    change (laurentMonomialCremona L (-1) 0 0 (-1) (Or.inl (by norm_num))).symm (am (X 1)) = _
    dsimp [am, M, R₂]
    rw [laurentMonomialCremona_symm_X_one]
    norm_num
    field_simp [hX0F_ne, hX1F_ne]
  have hsqM : Squarefree M :=
    squarefree_mul_of_isRelPrime_mvPoly
      irreducible_X0_mvPoly.squarefree
      irreducible_X1_mvPoly.squarefree
      isRelPrime_X0_X1_mvPoly
  have hsqF₁ : Squarefree F₁ := by
    have h := (squarefree_aeval_of_irreducible hK (irreducible_X0_mvPoly (L := L))).1
    simpa using h
  have hsqF₂ : Squarefree F₂ := by
    have h := (squarefree_aeval_of_irreducible hK (irreducible_X1_mvPoly (L := L))).1
    simpa using h
  have hrel_F₁F₂ : IsRelPrime F₁ F₂ := by
    have h := isRelPrime_aeval_of_isPlanarKellerPair hK (isRelPrime_X0_X1_mvPoly (L := L))
    simpa using h
  have hJ_eq : numJac M R₁ R₂ = X 0 * X 1 := by
    dsimp [M, R₁, R₂]
    unfold numJac jacobianBracket
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul]
    norm_num
    ring
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, _⟩, ⟨hstar1, hrel_BuBv⟩, ⟨_, hQ₂_ne⟩,
      hQ₂_pull, hdual_bal, hQ₂_dvd_GJ, ⟨hQ₂_W, _, _, _⟩, ⟨hBu_Qγ, hBv_Qγ⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout hwr hpar hu₀ hbez φ Ψ_Cr
      hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  have hnot_unit := universal_reduced_sweepEliminant_not_isUnit hwr hpar hu₀ hbez φ Ψ_Cr
    hM hG₀ hF₁ hF₂ hK hφ_w hQ₂_pull rfl hQ₂_W
  obtain ⟨hrel_GQ, hQ₂_dvd_JF⟩ :=
    universal_reduced_sweepEliminant_squarefree_coprime hwr hpar hu₀ hbez hsqM hK
      hG₀ hrel_GW hMF_G₂ hstar1 hdual_bal hQ₂_dvd_GJ
  obtain ⟨π, hπ, hπ_Q₂⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hQ₂_ne
  have hnπ_G₀ : ¬ (π ∣ G₀) := fun h => hπ.not_isUnit (hrel_GQ h hπ_Q₂)
  have hJF_eq : MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂) = F₁ * F₂ := by
    rw [hJ_eq]; simp
  have hMF_eq : MvPolynomial.aeval ![F₁, F₂] M = F₁ * F₂ := by
    dsimp [M]; simp
  have hR₁F_eq : MvPolynomial.aeval ![F₁, F₂] R₁ = F₂ := by dsimp [R₁]; simp
  have hR₂F_eq : MvPolynomial.aeval ![F₁, F₂] R₂ = F₁ := by dsimp [R₂]; simp
  have hπ_F₁F₂ : π ∣ F₁ * F₂ := hJF_eq ▸ dvd_trans hπ_Q₂ hQ₂_dvd_JF
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  let G₁ := G₀ ^ (d - 1 - m_uv) * G₂
  have hπ_G₂ : π ∣ G₂ := by
    have h1 : π ∣ G₀ ^ (d - m_uv) * G₂ := by
      change π ∣ G₀ ^ ((v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree) * G₂
      rw [← hMF_G₂, hMF_eq]; exact hπ_F₁F₂
    rcases hπ.prime.dvd_or_dvd h1 with hpow | hG₂
    · exact False.elim (hnπ_G₀ (hπ.prime.dvd_of_dvd_pow hpow))
    · exact hG₂
  have hπ_G₁ : π ∣ G₁ := dvd_mul_of_dvd_right hπ_G₂ _
  rcases hK with ⟨κ, hκ⟩
  let κ_inv : L := ↑κ⁻¹
  have hC_cancel : (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
    rw [hκ, ← MvPolynomial.C_mul]
    change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
    rw [Units.inv_mul, map_one]
  let D₀ := kellerDualDerivation κ_inv F₁ F₂ 0
  let D₁ := kellerDualDerivation κ_inv F₁ F₂ 1
  have hbal0 := hdual_bal κ_inv hC_cancel 0
  have hbal1 := hdual_bal κ_inv hC_cancel 1
  have hA0_1 : MvPolynomial.aeval ![F₁, F₂]
      (M * MvPolynomial.pderiv 0 R₁ - R₁ * MvPolynomial.pderiv 0 M) = - (F₂ ^ 2) := by
    dsimp [M, R₁]; simp [Derivation.leibniz, pderiv_X]; ring
  have hA0_2 : MvPolynomial.aeval ![F₁, F₂]
      (M * MvPolynomial.pderiv 0 R₂ - R₂ * MvPolynomial.pderiv 0 M) = 0 := by
    dsimp [M, R₂]; simp [Derivation.leibniz, pderiv_X]
  have hA1_1 : MvPolynomial.aeval ![F₁, F₂]
      (M * MvPolynomial.pderiv 1 R₁ - R₁ * MvPolynomial.pderiv 1 M) = 0 := by
    dsimp [M, R₁]; simp [Derivation.leibniz, pderiv_X]; ring
  have hA1_2 : MvPolynomial.aeval ![F₁, F₂]
      (M * MvPolynomial.pderiv 1 R₂ - R₂ * MvPolynomial.pderiv 1 M) = - (F₁ ^ 2) := by
    dsimp [M, R₂]; simp [Derivation.leibniz, pderiv_X]; ring
  rw [hA0_1, hA0_2, zero_mul, sub_zero] at hbal0
  rw [hA1_1, hA1_2, zero_mul, zero_sub, neg_mul, neg_neg] at hbal1
  rcases hπ.prime.dvd_or_dvd hπ_F₁F₂ with hπ_F₁ | hπ_F₂
  · -- Branch 1: `π ∣ F₁`
    have hnπ_F₂ : ¬ (π ∣ F₂) := fun h => hπ.not_isUnit (hrel_F₁F₂ hπ_F₁ h)
    have hπ_Bv : π ∣ bivHomog m_uv v₀ G₀ W₁ := by
      have hd1 : π ∣ - (F₂ ^ 2) * bivHomog m_uv v₀ G₀ W₁ := by
        change π ∣ - (F₂ ^ 2) * bivHomog (max u₀.natDegree v₀.natDegree) v₀ G₀ W₁
        rw [← hbal0]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hπ_Q₂ _) _
      have hd2 : π ∣ F₂ ^ 2 * bivHomog m_uv v₀ G₀ W₁ := by
        rcases hd1 with ⟨K₀, hK₀⟩; exact ⟨- K₀, by linear_combination - hK₀⟩
      rcases hπ.prime.dvd_or_dvd hd2 with hF2sq | hBv
      · exact False.elim (hnπ_F₂ (hπ.prime.dvd_of_dvd_pow hF2sq))
      · exact hBv
    have hnπ_Bu : ¬ (π ∣ bivHomog m_uv u₀ G₀ W₁) :=
      fun h => hπ.not_isUnit (hrel_BuBv h hπ_Bv)
    have hnπ_Qγ : ¬ (π ∣ Q_γ) := by
      intro hπ_Qγ
      have hd_GF₂ : π ∣ G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₂ := by
        have : G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₂ =
            G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
              bivHomog m_uv u₀ G₀ W₁ * Q_γ := by
          have h := hBu_Qγ
          rw [hR₁F_eq] at h
          change bivHomog m_uv u₀ G₀ W₁ * Q_γ =
            G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
              G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₂ at h
          linear_combination h
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left hπ_G₂ _) (dvd_mul_of_dvd_right hπ_Qγ _)
      rcases hπ.prime.dvd_or_dvd hd_GF₂ with hGpow | hF₂
      · exact hnπ_G₀ (hπ.prime.dvd_of_dvd_pow hGpow)
      · exact hnπ_F₂ hF₂
    have hπ_BW₀ : π ∣ bivHomog W₀.natDegree W₀ G₀ W₁ :=
      (hπ.prime.dvd_or_dvd (hQ₂_W ▸ hπ_Q₂)).resolve_right hnπ_Qγ
    obtain ⟨β, _, hπ_lin⟩ := exists_root_and_linear_factor_dvd_of_irreducible_dvd_bivHomog
      hW₀_ne (le_refl _) hG₀ hπ hnπ_G₀ hπ_BW₀
    rcases hπ_F₁ with ⟨S₁, hF₁_fac⟩
    have hnπ_S₁ : ¬ (π ∣ S₁) :=
      fun h => hπ.not_isUnit (hsqF₁ π (by rw [hF₁_fac]; rcases h with ⟨S₁', rfl⟩; exact ⟨S₁', by ring⟩))
    have hD₁_F₁ : D₁ F₁ = 0 := by
      change MvPolynomial.C κ_inv * jacobianBracket F₁ F₁ = 0
      unfold jacobianBracket; ring
    have hπ_D₁π : π ∣ D₁ π := by
      rw [hF₁_fac, Derivation.leibniz] at hD₁_F₁
      have hd : π ∣ S₁ * D₁ π := ⟨- D₁ S₁, by simp only [smul_eq_mul] at hD₁_F₁; linear_combination hD₁_F₁⟩
      exact (hπ.prime.dvd_or_dvd hd).resolve_left hnπ_S₁
    have hπ_V₁ : π ∣ (G₀ * D₁ W₁ - W₁ * D₁ G₀) := by
      rcases hπ_lin with ⟨H, hlin_eq⟩
      have hW₁_eq : W₁ = MvPolynomial.C β * G₀ + π * H := by linear_combination hlin_eq
      have hD₁_Cβ : D₁ (MvPolynomial.C β) = 0 := by
        rw [← MvPolynomial.algebraMap_eq]; exact D₁.map_algebraMap β
      have hV₁_eq : G₀ * D₁ W₁ - W₁ * D₁ G₀ =
          π * (G₀ * D₁ H - H * D₁ G₀) + (G₀ * H) * D₁ π := by
        rw [hW₁_eq, map_add, Derivation.leibniz, Derivation.leibniz, hD₁_Cβ]
        simp only [smul_eq_mul]
        ring
      rw [hV₁_eq]
      exact dvd_add (dvd_mul_right π _) (dvd_mul_of_dvd_right hπ_D₁π _)
    have hπ3_rhs : (π * π) * π ∣ (π * π) * (S₁ * S₁ * bivHomog m_uv u₀ G₀ W₁) := by
      have h1 : (π * π) * π ∣ G₁ * Q₂ * (G₀ * D₁ W₁ - W₁ * D₁ G₀) :=
        mul_dvd_mul (mul_dvd_mul hπ_G₁ hπ_Q₂) hπ_V₁
      have h2 : G₁ * Q₂ * (G₀ * D₁ W₁ - W₁ * D₁ G₀) =
          (π * π) * (S₁ * S₁ * bivHomog m_uv u₀ G₀ W₁) := by
        change (G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ *
            (G₀ * kellerDualDerivation κ_inv F₁ F₂ 1 W₁ -
              W₁ * kellerDualDerivation κ_inv F₁ F₂ 1 G₀) = _
        rw [hbal1, hF₁_fac]; ring
      rw [← h2]; exact h1
    have hπ_rem : π ∣ (S₁ * S₁) * bivHomog m_uv u₀ G₀ W₁ :=
      (mul_dvd_mul_iff_left (mul_ne_zero hπ.ne_zero hπ.ne_zero)).mp
        (by simpa [mul_assoc] using hπ3_rhs)
    rcases hπ.prime.dvd_or_dvd hπ_rem with hS1sq | hBu
    · exact hnπ_S₁ ((hπ.prime.dvd_or_dvd hS1sq).elim id id)
    · exact hnπ_Bu hBu
  · -- Branch 2: `π ∣ F₂` (symmetric)
    have hnπ_F₁ : ¬ (π ∣ F₁) := fun h => hπ.not_isUnit (hrel_F₁F₂ h hπ_F₂)
    have hπ_Bu : π ∣ bivHomog m_uv u₀ G₀ W₁ := by
      have hd1 : π ∣ F₁ ^ 2 * bivHomog m_uv u₀ G₀ W₁ := by
        change π ∣ F₁ ^ 2 * bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁
        rw [← hbal1]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hπ_Q₂ _) _
      rcases hπ.prime.dvd_or_dvd hd1 with hF1sq | hBu
      · exact False.elim (hnπ_F₁ (hπ.prime.dvd_of_dvd_pow hF1sq))
      · exact hBu
    have hnπ_Bv : ¬ (π ∣ bivHomog m_uv v₀ G₀ W₁) :=
      fun h => hπ.not_isUnit (hrel_BuBv hπ_Bu h)
    have hnπ_Qγ : ¬ (π ∣ Q_γ) := by
      intro hπ_Qγ
      have hd_GF₁ : π ∣ G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ := by
        have : G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ =
            G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) q G₀ W₁ -
              bivHomog m_uv v₀ G₀ W₁ * Q_γ := by
          have h := hBv_Qγ
          rw [hR₂F_eq] at h
          change bivHomog m_uv v₀ G₀ W₁ * Q_γ =
            G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) q G₀ W₁ -
              G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ at h
          linear_combination h
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left hπ_G₂ _) (dvd_mul_of_dvd_right hπ_Qγ _)
      rcases hπ.prime.dvd_or_dvd hd_GF₁ with hGpow | hF₁
      · exact hnπ_G₀ (hπ.prime.dvd_of_dvd_pow hGpow)
      · exact hnπ_F₁ hF₁
    have hπ_BW₀ : π ∣ bivHomog W₀.natDegree W₀ G₀ W₁ :=
      (hπ.prime.dvd_or_dvd (hQ₂_W ▸ hπ_Q₂)).resolve_right hnπ_Qγ
    obtain ⟨β, _, hπ_lin⟩ := exists_root_and_linear_factor_dvd_of_irreducible_dvd_bivHomog
      hW₀_ne (le_refl _) hG₀ hπ hnπ_G₀ hπ_BW₀
    rcases hπ_F₂ with ⟨S₂, hF₂_fac⟩
    have hnπ_S₂ : ¬ (π ∣ S₂) :=
      fun h => hπ.not_isUnit (hsqF₂ π (by rw [hF₂_fac]; rcases h with ⟨S₂', rfl⟩; exact ⟨S₂', by ring⟩))
    have hD₀_F₂ : D₀ F₂ = 0 := by
      change MvPolynomial.C κ_inv * jacobianBracket F₂ F₂ = 0
      unfold jacobianBracket; ring
    have hπ_D₀π : π ∣ D₀ π := by
      rw [hF₂_fac, Derivation.leibniz] at hD₀_F₂
      have hd : π ∣ S₂ * D₀ π := ⟨- D₀ S₂, by simp only [smul_eq_mul] at hD₀_F₂; linear_combination hD₀_F₂⟩
      exact (hπ.prime.dvd_or_dvd hd).resolve_left hnπ_S₂
    have hπ_V₀ : π ∣ (G₀ * D₀ W₁ - W₁ * D₀ G₀) := by
      rcases hπ_lin with ⟨H, hlin_eq⟩
      have hW₁_eq : W₁ = MvPolynomial.C β * G₀ + π * H := by linear_combination hlin_eq
      have hD₀_Cβ : D₀ (MvPolynomial.C β) = 0 := by
        rw [← MvPolynomial.algebraMap_eq]; exact D₀.map_algebraMap β
      have hV₀_eq : G₀ * D₀ W₁ - W₁ * D₀ G₀ =
          π * (G₀ * D₀ H - H * D₀ G₀) + (G₀ * H) * D₀ π := by
        rw [hW₁_eq, map_add, Derivation.leibniz, Derivation.leibniz, hD₀_Cβ]
        simp only [smul_eq_mul]
        ring
      rw [hV₀_eq]
      exact dvd_add (dvd_mul_right π _) (dvd_mul_of_dvd_right hπ_D₀π _)
    have hπ3_rhs : (π * π) * π ∣ (π * π) * (- (S₂ * S₂ * bivHomog m_uv v₀ G₀ W₁)) := by
      have h1 : (π * π) * π ∣ G₁ * Q₂ * (G₀ * D₀ W₁ - W₁ * D₀ G₀) :=
        mul_dvd_mul (mul_dvd_mul hπ_G₁ hπ_Q₂) hπ_V₀
      have h2 : G₁ * Q₂ * (G₀ * D₀ W₁ - W₁ * D₀ G₀) =
          (π * π) * (- (S₂ * S₂ * bivHomog m_uv v₀ G₀ W₁)) := by
        change (G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ *
            (G₀ * kellerDualDerivation κ_inv F₁ F₂ 0 W₁ -
              W₁ * kellerDualDerivation κ_inv F₁ F₂ 0 G₀) = _
        rw [hbal0, hF₂_fac]; ring
      rw [← h2]; exact h1
    have hπ_rem' : π ∣ - (S₂ * S₂ * bivHomog m_uv v₀ G₀ W₁) :=
      (mul_dvd_mul_iff_left (mul_ne_zero hπ.ne_zero hπ.ne_zero)).mp
        (by simpa [mul_assoc] using hπ3_rhs)
    have hπ_rem : π ∣ (S₂ * S₂) * bivHomog m_uv v₀ G₀ W₁ := by
      rcases hπ_rem' with ⟨K₀, hK₀⟩; exact ⟨- K₀, by linear_combination - hK₀⟩
    rcases hπ.prime.dvd_or_dvd hπ_rem with hS2sq | hBv
    · exact hnπ_S₂ ((hπ.prime.dvd_or_dvd hS2sq).elim id id)
    · exact hnπ_Bv hBv

/-- **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × Noether–Castelnuovo
Standard Quadratic Cremona Involution `Ψ_Cr(U, V) = (1/U, 1/V)` Across All Curves & Fields**:
Over **any** characteristic-zero field `K`, for **every** non-collinear polynomial curve `(p, q)` of
**any** degree, **every** nonzero tangent-parallel velocity `(u, v)` (without coprimality), and
**100% of arbitrary-depth pre-Cremona maps `φ ∈ Cr₂(K)`**, `F = Ψ_Cr ∘ T ∘ Φ` is **never** a
planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticCremonaInvolution
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K (-1) 0 0 (-1) (Or.inl (by norm_num))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K (-1) 0 0 (-1) (Or.inl (by norm_num))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  laurentMonomial_algClosed_primitive_transfer (-1) 0 0 (-1) (Or.inl (by norm_num))
    (fun {_ _ _ _ _ _} hwr₀ hpar₀ hu₀ hbez φ₀ {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticCremonaInvolution_algClosed
        hwr₀ hpar₀ hu₀ hbez φ₀ h1 h2)
    hwr hpar hu φ hF₁ hF₂

/-- **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × All Double-Coset Conjugates
`Aut(𝔸²_K) ∘ Ψ_Cr ∘ Aff₂(K)` of the Standard Quadratic Cremona Involution**:
Over **any** characteristic-zero field `K`, for **every** non-collinear polynomial curve `(p, q)`,
**every** nonzero tangent-parallel velocity `(u, v)`, **every** `φ ∈ Cr₂(K)`, **every**
`α_post ∈ Aut(𝔸²_K)`, and **every** `α_aff ∈ Aff₂(K)` (selecting any three non-concurrent lines
in `ℙ²_K` as the quadratic Cremona base triangle), `F = (α_post ∘ Ψ_Cr ∘ α_aff) ∘ T ∘ Φ` is
**never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticCremonaInvolutionWithAut
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 0 (-1) (Or.inl (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 0 (-1) (Or.inl (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_postAut_preAff_conjugate
    (laurentMonomialCremona K (-1) 0 0 (-1) (Or.inl (by norm_num)))
    (fun {_ _ _ _} hwr' hpar' hu' φ' {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticCremonaInvolution
        hwr' hpar' hu' φ' h1 h2)
    hwr hpar hu φ α_post α_aff haff hF₁ hF₂

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion Against Arbitrary `φ ∈ Cr₂(K)` and
`Aut(𝔸²_K) ∘ Ψ_Cr ∘ Aff₂(K)`**. -/
theorem speyer_canonical_arbitrary_preCremona_quadraticCremonaInvolutionWithAut_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hp : p.derivative ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 0 (-1) (Or.inl (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 0 (-1) (Or.inl (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticCremonaInvolutionWithAut
    hwr (mul_comm p.derivative q.derivative) hp φ α_post α_aff haff hF₁ hF₂

/-! ### 3C. Quadratic Projective-Fiber De Jonquières Post-Cremona `Ψ(U, V) = (1/U, (V + P(U)) / U²)` -/

private theorem dvd_of_squarefree_forall_irreducible_dvd {L : Type*} [Field L]
    {F G : MvPolynomial (Fin 2) L}
    (hsq : Squarefree F)
    (hall : ∀ σ : MvPolynomial (Fin 2) L, Irreducible σ → σ ∣ F → σ ∣ G) :
    F ∣ G := by
  revert hall hsq
  refine WfDvdMonoid.induction_on_irreducible F ?_ ?_ ?_
  · intro h0 _
    exact False.elim (not_squarefree_zero h0)
  · intro u hu _ _
    exact hu.dvd
  · intro b p _ hp ih hpb hall
    have hsq_b : Squarefree b := Squarefree.of_mul_right hpb
    have hrel_pb : IsRelPrime p b := by
      intro d hdp hdb
      by_contra hd_nu
      have hassoc : Associated p d := (hp.dvd_iff.mp hdp).resolve_left hd_nu
      exact hp.not_isUnit (hpb p (mul_dvd_mul_left p (dvd_trans hassoc.dvd hdb)))
    have hpG : p ∣ G := hall p hp (dvd_mul_right p b)
    have hbG : b ∣ G := ih hsq_b (fun σ hσ hσb => hall σ hσ (dvd_mul_of_dvd_right hσb p))
    rcases hpG with ⟨G', rfl⟩
    exact mul_dvd_mul_left p (dvd_of_isRelPrime_dvd_mul_left hrel_pb.symm hbG)

private theorem quadraticProjectiveFiber_irreducible_factor_law
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    {κ_inv : L} {F₁ F₂ G₀ W₁ G₂ Q₂ Q_γ : MvPolynomial (Fin 2) L}
    (hsqF₁ : Squarefree F₁)
    (hG₀ : G₀ ≠ 0) (hrel_GW : IsRelPrime G₀ W₁)
    (hF₁sq_G₂ : F₁ ^ 2 =
      G₀ ^ ((v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree) * G₂)
    (hstar1 : G₂ * bivHomog (v₀ * p - u₀ * q).natDegree (v₀ * p - u₀ * q) G₀ W₁ =
      F₁ * bivHomog (max u₀.natDegree v₀.natDegree) v₀ G₀ W₁ -
        F₂ * bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁)
    (hD₁_F₁ : kellerDualDerivation κ_inv F₁ F₂ 1 F₁ = 0)
    (hbal0 :
      (G₀ ^ ((v₀ * p - u₀ * q).natDegree - 1 - max u₀.natDegree v₀.natDegree) * G₂) * Q₂ *
        (G₀ * kellerDualDerivation κ_inv F₁ F₂ 0 W₁ -
          W₁ * kellerDualDerivation κ_inv F₁ F₂ 0 G₀) =
      - (F₁ ^ 2) * bivHomog (max u₀.natDegree v₀.natDegree) v₀ G₀ W₁ -
        - (2 * F₁ * F₂) * bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁)
    (hbal1 :
      (G₀ ^ ((v₀ * p - u₀ * q).natDegree - 1 - max u₀.natDegree v₀.natDegree) * G₂) * Q₂ *
        (G₀ * kellerDualDerivation κ_inv F₁ F₂ 1 W₁ -
          W₁ * kellerDualDerivation κ_inv F₁ F₂ 1 G₀) =
      - (F₁ ^ 2 * bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁))
    (hQ₂_dvd_GJ : Q₂ ∣ G₀ * (- (F₁ ^ 2)))
    (hQ₂_W : Q₂ =
      bivHomog (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree
        (u₀ * v₀.derivative - v₀ * u₀.derivative) G₀ W₁ * Q_γ)
    (hBu_Qγ : bivHomog (max u₀.natDegree v₀.natDegree) u₀ G₀ W₁ * Q_γ =
      G₂ * bivHomog ((v₀ * p - u₀ * q).natDegree - 1 + max u₀.natDegree v₀.natDegree -
          (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree) p G₀ W₁ -
        G₀ ^ (2 * max u₀.natDegree v₀.natDegree - 1 -
          (u₀ * v₀.derivative - v₀ * u₀.derivative).natDegree) * F₁)
    {π : MvPolynomial (Fin 2) L} (hπ : Irreducible π) (hπ_Q₂ : π ∣ Q₂) :
    π ∣ G₀ ∧
      (v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree = 1 ∧
      u₀.natDegree = 0 := by
  obtain ⟨⟨hm_pos, hm_le⟩, _, _, _, hu₀_deg0_law⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨g_ne, _⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  let D₀ := kellerDualDerivation κ_inv F₁ F₂ 0
  let D₁ := kellerDualDerivation κ_inv F₁ F₂ 1
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hrel_G_Bg : IsRelPrime G₀ (bivHomog d (v₀ * p - u₀ * q) G₀ W₁) :=
    isRelPrime_bivHomog_of_coeff_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr g_ne) hrel_GW
  have hG₀_dvd_F₁sq : G₀ ∣ F₁ ^ 2 := by
    have : d - m_uv = 1 + (d - 1 - m_uv) := by omega
    change G₀ ∣ F₁ ^ 2
    rw [hF₁sq_G₂]
    change G₀ ∣ G₀ ^ (d - m_uv) * G₂
    rw [this, pow_add, pow_one, mul_assoc]
    exact dvd_mul_right G₀ _
  have hπ_F₁ : π ∣ F₁ := by
    have hd1 : π ∣ G₀ * (- (F₁ ^ 2)) := dvd_trans hπ_Q₂ hQ₂_dvd_GJ
    have hd2 : π ∣ G₀ * F₁ ^ 2 := by
      rcases hd1 with ⟨K₀, hK₀⟩; exact ⟨- K₀, by linear_combination - hK₀⟩
    rcases hπ.prime.dvd_or_dvd hd2 with hπG | hπFsq
    · exact hπ.prime.dvd_of_dvd_pow (dvd_trans hπG hG₀_dvd_F₁sq)
    · exact hπ.prime.dvd_of_dvd_pow hπFsq
  rcases hπ_F₁ with ⟨S₁, hF₁_fac⟩
  have hnπ_S₁ : ¬ (π ∣ S₁) :=
    fun h => hπ.not_isUnit (hsqF₁ π (by rw [hF₁_fac]; rcases h with ⟨S₁', rfl⟩; exact ⟨S₁', by ring⟩))
  have hπ_D₁π : π ∣ D₁ π := by
    have hD : D₁ F₁ = 0 := hD₁_F₁
    rw [hF₁_fac, Derivation.leibniz] at hD
    have hd : π ∣ S₁ * D₁ π := ⟨- D₁ S₁, by simp only [smul_eq_mul] at hD; linear_combination hD⟩
    exact (hπ.prime.dvd_or_dvd hd).resolve_left hnπ_S₁
  -- Rule out Case 1: `¬ (π ∣ G₀)`
  have hπ_G₀ : π ∣ G₀ := by
    by_contra hnπ_G₀
    have hrel_πG : IsRelPrime (π * π) (G₀ ^ (d - m_uv)) := by
      intro d_c hd_π hd_G
      by_contra hd_nu
      have hd_ne : d_c ≠ 0 := by
        rintro rfl
        exact mul_ne_zero hπ.ne_zero hπ.ne_zero (zero_dvd_iff.mp hd_π)
      obtain ⟨ϖ, hϖ, hϖ_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne
      have hϖ_π : ϖ ∣ π :=
        (hϖ.prime.dvd_or_dvd (dvd_trans hϖ_d hd_π)).elim id id
      have hassoc : Associated π ϖ := (hπ.dvd_iff.mp hϖ_π).resolve_left hϖ.not_isUnit
      exact hnπ_G₀ (dvd_trans hassoc.dvd (hϖ.prime.dvd_of_dvd_pow (dvd_trans hϖ_d hd_G)))
    have hπ2_G₂ : π * π ∣ G₂ := by
      refine dvd_of_isRelPrime_dvd_mul_left hrel_πG ?_
      change π * π ∣ G₀ ^ ((v₀ * p - u₀ * q).natDegree - max u₀.natDegree v₀.natDegree) * G₂
      rw [← hF₁sq_G₂, hF₁_fac]
      exact ⟨S₁ ^ 2, by ring⟩
    have hπ2_G₁ : π * π ∣ G₀ ^ (d - 1 - m_uv) * G₂ := dvd_mul_of_dvd_right hπ2_G₂ _
    have hπ_Bu : π ∣ bivHomog m_uv u₀ G₀ W₁ := by
      have h3 : (π * π) * π ∣ (π * π) * (- (S₁ * S₁ * bivHomog m_uv u₀ G₀ W₁)) := by
        have h1 : (π * π) * π ∣
            (G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ * (G₀ * D₁ W₁ - W₁ * D₁ G₀) :=
          dvd_mul_of_dvd_left (mul_dvd_mul hπ2_G₁ hπ_Q₂) _
        have h2 : (G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ * (G₀ * D₁ W₁ - W₁ * D₁ G₀) =
            (π * π) * (- (S₁ * S₁ * bivHomog m_uv u₀ G₀ W₁)) := by
          change (G₀ ^ ((v₀ * p - u₀ * q).natDegree - 1 - max u₀.natDegree v₀.natDegree) * G₂) *
              Q₂ * (G₀ * kellerDualDerivation κ_inv F₁ F₂ 1 W₁ -
                W₁ * kellerDualDerivation κ_inv F₁ F₂ 1 G₀) = _
          rw [hbal1, hF₁_fac]; ring
        rw [← h2]; exact h1
      have hrem' : π ∣ - (S₁ * S₁ * bivHomog m_uv u₀ G₀ W₁) :=
        (mul_dvd_mul_iff_left (mul_ne_zero hπ.ne_zero hπ.ne_zero)).mp
          (by simpa [mul_assoc] using h3)
      have hrem : π ∣ (S₁ * S₁) * bivHomog m_uv u₀ G₀ W₁ := by
        rcases hrem' with ⟨K₀, hK₀⟩; exact ⟨- K₀, by linear_combination - hK₀⟩
      rcases hπ.prime.dvd_or_dvd hrem with hS1sq | hBu
      · exact False.elim (hnπ_S₁ ((hπ.prime.dvd_or_dvd hS1sq).elim id id))
      · exact hBu
    have hπ2_BuQγ : π * π ∣ bivHomog m_uv u₀ G₀ W₁ * Q_γ := by
      by_cases hπ_Qγ : π ∣ Q_γ
      · exact mul_dvd_mul hπ_Bu hπ_Qγ
      · have hπ_BW₀ : π ∣ bivHomog W₀.natDegree W₀ G₀ W₁ :=
          (hπ.prime.dvd_or_dvd (hQ₂_W ▸ hπ_Q₂)).resolve_right hπ_Qγ
        obtain ⟨β, hW₀_β, hπ_lin⟩ :=
          exists_root_and_linear_factor_dvd_of_irreducible_dvd_bivHomog
            hW₀_ne (le_refl _) hG₀ hπ hnπ_G₀ hπ_BW₀
        have hu₀_β : u₀.eval β = 0 := by
          have hmod := bivHomog_mod_linear_factor m_uv u₀ (le_max_left _ _) G₀ W₁ β
          have hd_C : π ∣ MvPolynomial.C (u₀.eval β) * G₀ ^ m_uv := by
            have : MvPolynomial.C (u₀.eval β) * G₀ ^ m_uv =
                bivHomog m_uv u₀ G₀ W₁ -
                  (bivHomog m_uv u₀ G₀ W₁ - MvPolynomial.C (u₀.eval β) * G₀ ^ m_uv) := by ring
            rw [this]; exact dvd_sub hπ_Bu (dvd_trans hπ_lin hmod)
          by_contra hne0
          rcases hπ.prime.dvd_or_dvd hd_C with hCu | hGpow
          · exact hπ.not_isUnit
              (isUnit_of_dvd_unit hCu
                (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hne0)).isUnit)
          · exact hnπ_G₀ (hπ.prime.dvd_of_dvd_pow hGpow)
        have hv₀_β_ne : v₀.eval β ≠ 0 := by
          intro hv0
          have hev := congrArg (Polynomial.eval β) hbez
          simp [hu₀_β, hv0] at hev
        have hu₀'_β : u₀.derivative.eval β = 0 := by
          have hW_ev : W₀.eval β =
              u₀.eval β * v₀.derivative.eval β - v₀.eval β * u₀.derivative.eval β := by
            dsimp [W₀]; simp
          rw [hW₀_β, hu₀_β, zero_mul, zero_sub] at hW_ev
          have h0 : v₀.eval β * u₀.derivative.eval β = 0 := neg_eq_zero.mp hW_ev.symm
          exact (mul_eq_zero.mp h0).resolve_left hv₀_β_ne
        have hlin2_Bu : (W₁ - MvPolynomial.C β * G₀) ^ 2 ∣ bivHomog m_uv u₀ G₀ W₁ :=
          bivHomog_sq_linear_factor_dvd_of_double_root (n := m_uv) (W₁ := W₁)
            hu₀ (le_max_left u₀.natDegree v₀.natDegree) hu₀_β hu₀'_β hG₀
        have hπ2_lin2 : π * π ∣ (W₁ - MvPolynomial.C β * G₀) ^ 2 := by
          rw [sq]; exact mul_dvd_mul hπ_lin hπ_lin
        exact dvd_mul_of_dvd_left (dvd_trans hπ2_lin2 hlin2_Bu) _
    have hπ2_GF₁ : π * π ∣ G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ := by
      have : G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ =
          G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
            bivHomog m_uv u₀ G₀ W₁ * Q_γ := by
        have h : bivHomog m_uv u₀ G₀ W₁ * Q_γ =
            G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
              G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ := hBu_Qγ
        linear_combination h
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left hπ2_G₂ _) hπ2_BuQγ
    have hπ_GS₁ : π ∣ G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * S₁ := by
      refine (mul_dvd_mul_iff_left hπ.ne_zero).mp ?_
      have : π * (G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * S₁) =
          G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ := by rw [hF₁_fac]; ring
      rw [this]; exact hπ2_GF₁
    rcases hπ.prime.dvd_or_dvd hπ_GS₁ with hGpow | hS₁
    · exact hnπ_G₀ (hπ.prime.dvd_of_dvd_pow hGpow)
    · exact hnπ_S₁ hS₁
  -- Rule out Case 2 (`π * π ∣ G₀`) and `2 ≤ d - m_uv` simultaneously!
  have hnπ3_F₁sq : ¬ ((π * π) * π ∣ F₁ ^ 2) := by
    intro h3
    have hrem : π ∣ S₁ * S₁ :=
      (mul_dvd_mul_iff_left (mul_ne_zero hπ.ne_zero hπ.ne_zero)).mp
        (by rw [hF₁_fac] at h3; simpa [sq, mul_left_comm, mul_assoc] using h3)
    exact hnπ_S₁ ((hπ.prime.dvd_or_dvd hrem).elim id id)
  have hkill_G₂ : ¬ (π ∣ G₂) →
      π * π ∣ (G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ * (G₀ * D₀ W₁ - W₁ * D₀ G₀) → False := by
    intro hnπ_G₂ hπ2_lhs
    have hπ2_term : π * π ∣ 2 * F₁ * F₂ * bivHomog m_uv u₀ G₀ W₁ := by
      have hF1sq_dvd : π * π ∣ F₁ ^ 2 * bivHomog m_uv v₀ G₀ W₁ := by
        rw [hF₁_fac]; exact ⟨S₁ ^ 2 * bivHomog m_uv v₀ G₀ W₁, by ring⟩
      have : 2 * F₁ * F₂ * bivHomog m_uv u₀ G₀ W₁ =
          ((G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ * (G₀ * D₀ W₁ - W₁ * D₀ G₀)) +
            F₁ ^ 2 * bivHomog m_uv v₀ G₀ W₁ := by
        change 2 * F₁ * F₂ * bivHomog m_uv u₀ G₀ W₁ =
          ((G₀ ^ ((v₀ * p - u₀ * q).natDegree - 1 - max u₀.natDegree v₀.natDegree) * G₂) *
            Q₂ * (G₀ * kellerDualDerivation κ_inv F₁ F₂ 0 W₁ -
              W₁ * kellerDualDerivation κ_inv F₁ F₂ 0 G₀)) + _
        rw [hbal0]; ring
      rw [this]; exact dvd_add hπ2_lhs hF1sq_dvd
    have hπ_rem : π ∣ MvPolynomial.C (2 : L) * (S₁ * (F₂ * bivHomog m_uv u₀ G₀ W₁)) := by
      refine (mul_dvd_mul_iff_left hπ.ne_zero).mp ?_
      have : π * (MvPolynomial.C (2 : L) * (S₁ * (F₂ * bivHomog m_uv u₀ G₀ W₁))) =
          2 * F₁ * F₂ * bivHomog m_uv u₀ G₀ W₁ := by
        rw [hF₁_fac, map_ofNat]; ring
      rw [this]; exact hπ2_term
    have h2_ne : (2 : L) ≠ 0 := two_ne_zero
    have hπ_S₁F₂Bu : π ∣ S₁ * (F₂ * bivHomog m_uv u₀ G₀ W₁) :=
      (hπ.prime.dvd_or_dvd hπ_rem).resolve_left (fun hC2 =>
        hπ.not_isUnit (isUnit_of_dvd_unit hC2
          (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ h2_ne)).isUnit))
    have hπ_F₂Bu : π ∣ F₂ * bivHomog m_uv u₀ G₀ W₁ :=
      (hπ.prime.dvd_or_dvd hπ_S₁F₂Bu).resolve_left hnπ_S₁
    have hπ_G₂Bg : π ∣ G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ := by
      have hst : G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ =
        F₁ * bivHomog m_uv v₀ G₀ W₁ - F₂ * bivHomog m_uv u₀ G₀ W₁ := hstar1
      rw [hst]
      exact dvd_sub (dvd_mul_of_dvd_left ⟨S₁, hF₁_fac⟩ _) hπ_F₂Bu
    have hπ_Bg : π ∣ bivHomog d (v₀ * p - u₀ * q) G₀ W₁ :=
      (hπ.prime.dvd_or_dvd hπ_G₂Bg).resolve_left hnπ_G₂
    exact hπ.not_isUnit (hrel_G_Bg hπ_G₀ hπ_Bg)
  have hnπ2_G₀ : ¬ (π * π ∣ G₀) := by
    intro hπ2_G
    have hnπ_G₂ : ¬ (π ∣ G₂) := fun hπG₂ =>
      hnπ3_F₁sq (dvd_trans (mul_dvd_mul hπ2_G hπG₂)
        (by
          have hexp : d - m_uv = 1 + (d - 1 - m_uv) := by omega
          rw [hF₁sq_G₂]; change G₀ * G₂ ∣ G₀ ^ (d - m_uv) * G₂
          rw [hexp, pow_add, pow_one]
          exact ⟨G₀ ^ (d - 1 - m_uv), by ring⟩))
    rcases hπ2_G with ⟨G₀'', hG₀''⟩
    have hπ_D₀G₀ : π ∣ D₀ G₀ := by
      have hGfac : G₀ = π * (π * G₀'') := by rw [hG₀'']; ring
      rw [hGfac, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]
      exact ⟨π * D₀ G₀'' + 2 * G₀'' * D₀ π, by ring⟩
    have hπ_V₀ : π ∣ (G₀ * D₀ W₁ - W₁ * D₀ G₀) :=
      dvd_sub (dvd_mul_of_dvd_left (dvd_trans (dvd_mul_left π π) ⟨G₀'', hG₀''⟩) _)
        (dvd_mul_of_dvd_right hπ_D₀G₀ _)
    exact hkill_G₂ hnπ_G₂ (mul_dvd_mul (dvd_mul_of_dvd_right hπ_Q₂ _) hπ_V₀)
  have hdm_eq1 : d - m_uv = 1 := by
    by_contra hne1
    have hnπ_G₂ : ¬ (π ∣ G₂) := fun hπG₂ =>
      hnπ3_F₁sq (by
        have h1 : π * π ∣ G₀ ^ 2 := by rw [sq]; exact mul_dvd_mul hπ_G₀ hπ_G₀
        have hk2 : d - m_uv = 2 + (d - m_uv - 2) := by omega
        have h2 : π * π ∣ G₀ ^ (d - m_uv) := by
          rw [hk2, pow_add]; exact dvd_mul_of_dvd_left h1 _
        rw [hF₁sq_G₂]; exact mul_dvd_mul h2 hπG₂)
    have hk1 : d - 1 - m_uv = 1 + (d - 1 - m_uv - 1) := by omega
    have hπ_G₁ : π ∣ G₀ ^ (d - 1 - m_uv) * G₂ := by
      have h0 : π ∣ G₀ ^ (d - 1 - m_uv) := by
        rw [hk1, pow_add, pow_one]; exact dvd_mul_of_dvd_left hπ_G₀ _
      exact dvd_mul_of_dvd_left h0 _
    exact hkill_G₂ hnπ_G₂ (dvd_mul_of_dvd_left (mul_dvd_mul hπ_G₁ hπ_Q₂) _)
  -- Deduce `u₀.natDegree = 0` in Case 3 (`π ∣ G₀`, `¬ (π * π ∣ G₀)`, `d - m_uv = 1`)
  have hF₁sq_1 : F₁ ^ 2 = G₀ * G₂ := by
    rw [hF₁sq_G₂]; change G₀ ^ (d - m_uv) * G₂ = G₀ * G₂; rw [hdm_eq1, pow_one]
  rcases hπ_G₀ with ⟨G₀', hG₀_fac⟩
  have hnπ_G₀' : ¬ (π ∣ G₀') :=
    fun h => hnπ2_G₀ (by rw [hG₀_fac]; exact mul_dvd_mul_left π h)
  have hπ_G₂ : π ∣ G₂ := by
    have hd : π ∣ G₀' * G₂ := by
      refine (mul_dvd_mul_iff_left hπ.ne_zero).mp ?_
      have : π * (G₀' * G₂) = F₁ ^ 2 := by rw [hF₁sq_1, hG₀_fac]; ring
      rw [this, hF₁_fac]; exact ⟨S₁ ^ 2, by ring⟩
    exact (hπ.prime.dvd_or_dvd hd).resolve_left hnπ_G₀'
  have hπ_G₁ : π ∣ G₀ ^ (d - 1 - m_uv) * G₂ := dvd_mul_of_dvd_right hπ_G₂ _
  have hπ_D₁G₀ : π ∣ D₁ G₀ := by
    rw [hG₀_fac, Derivation.leibniz]; simp only [smul_eq_mul]
    exact dvd_add (dvd_mul_right π _) (dvd_mul_of_dvd_right hπ_D₁π _)
  have hπ_V₁ : π ∣ (G₀ * D₁ W₁ - W₁ * D₁ G₀) :=
    dvd_sub (dvd_mul_of_dvd_left ⟨G₀', hG₀_fac⟩ _) (dvd_mul_of_dvd_right hπ_D₁G₀ _)
  have hπ_Bu : π ∣ bivHomog m_uv u₀ G₀ W₁ := by
    have h3 : (π * π) * π ∣ (π * π) * (- (S₁ * S₁ * bivHomog m_uv u₀ G₀ W₁)) := by
      have h1 : (π * π) * π ∣
          (G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ * (G₀ * D₁ W₁ - W₁ * D₁ G₀) :=
        mul_dvd_mul (mul_dvd_mul hπ_G₁ hπ_Q₂) hπ_V₁
      have h2 : (G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ * (G₀ * D₁ W₁ - W₁ * D₁ G₀) =
          (π * π) * (- (S₁ * S₁ * bivHomog m_uv u₀ G₀ W₁)) := by
        change (G₀ ^ ((v₀ * p - u₀ * q).natDegree - 1 - max u₀.natDegree v₀.natDegree) * G₂) *
            Q₂ * (G₀ * kellerDualDerivation κ_inv F₁ F₂ 1 W₁ -
              W₁ * kellerDualDerivation κ_inv F₁ F₂ 1 G₀) = _
        rw [hbal1, hF₁_fac]; ring
      rw [← h2]; exact h1
    have hrem' : π ∣ - (S₁ * S₁ * bivHomog m_uv u₀ G₀ W₁) :=
      (mul_dvd_mul_iff_left (mul_ne_zero hπ.ne_zero hπ.ne_zero)).mp
        (by simpa [mul_assoc] using h3)
    have hrem : π ∣ (S₁ * S₁) * bivHomog m_uv u₀ G₀ W₁ := by
      rcases hrem' with ⟨K₀, hK₀⟩; exact ⟨- K₀, by linear_combination - hK₀⟩
    rcases hπ.prime.dvd_or_dvd hrem with hS1sq | hBu
    · exact False.elim (hnπ_S₁ ((hπ.prime.dvd_or_dvd hS1sq).elim id id))
    · exact hBu
  have hnπ_W₁ : ¬ (π ∣ W₁) := fun h => hπ.not_isUnit (hrel_GW ⟨G₀', hG₀_fac⟩ h)
  have hu₀_top0 : u₀.coeff m_uv = 0 := by
    by_contra hne0
    have hmod := dvd_trans ⟨G₀', hG₀_fac⟩ (bivHomog_mod_first_arg m_uv u₀ G₀ W₁)
    have htop : π ∣ MvPolynomial.C (u₀.coeff m_uv) * W₁ ^ m_uv := by
      have : MvPolynomial.C (u₀.coeff m_uv) * W₁ ^ m_uv =
          bivHomog m_uv u₀ G₀ W₁ -
            (bivHomog m_uv u₀ G₀ W₁ - MvPolynomial.C (u₀.coeff m_uv) * W₁ ^ m_uv) := by ring
      rw [this]; exact dvd_sub hπ_Bu hmod
    rcases hπ.prime.dvd_or_dvd htop with hCu | hWpow
    · exact hπ.not_isUnit
        (isUnit_of_dvd_unit hCu
          (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hne0)).isUnit)
    · exact hnπ_W₁ (hπ.prime.dvd_of_dvd_pow hWpow)
  have hu₀_lt : u₀.natDegree < m_uv := by
    have hle : u₀.natDegree ≤ m_uv := le_max_left _ _
    refine lt_of_le_of_ne hle (fun heq => ?_)
    apply Polynomial.leadingCoeff_ne_zero.mpr hu₀
    rw [Polynomial.leadingCoeff, heq]; exact hu₀_top0
  exact ⟨⟨G₀', hG₀_fac⟩, hdm_eq1, hu₀_deg0_law hu₀_lt hdm_eq1⟩

theorem not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticProjectiveFiberPost_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 (-2) 1 (Or.inr (by norm_num))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu₀
        (laurentMonomialCremona L (-1) 0 (-2) 1 (Or.inr (by norm_num))
          (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  let Ψ₂ := laurentMonomialCremona L (-1) 0 (-2) 1 (Or.inr (by norm_num))
  let M : MvPolynomial (Fin 2) L := (X 0) ^ 2
  let R₁ : MvPolynomial (Fin 2) L := X 0
  let R₂ : MvPolynomial (Fin 2) L := X 1
  have hX0_ne : (X 0 : MvPolynomial (Fin 2) L) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hM : M ≠ 0 := pow_ne_zero 2 hX0_ne
  have hX0F_ne : am (X 0) ≠ 0 := fun h0 => hX0_ne (hinj (h0.trans (map_zero am).symm))
  have hΨ_inv0 : Ψ₂.symm (am (X 0)) = am R₁ / am M := by
    change (laurentMonomialCremona L (-1) 0 (-2) 1 (Or.inr (by norm_num))).symm (am (X 0)) = _
    dsimp [am, M, R₁]
    rw [laurentMonomialCremona_symm_X_zero]
    norm_num
    field_simp [hX0F_ne]
  have hΨ_inv1 : Ψ₂.symm (am (X 1)) = am R₂ / am M := by
    change (laurentMonomialCremona L (-1) 0 (-2) 1 (Or.inr (by norm_num))).symm (am (X 1)) = _
    dsimp [am, M, R₂]
    rw [laurentMonomialCremona_symm_X_one]
    norm_num
    field_simp [hX0F_ne]
  have hsqF₁_pair := squarefree_aeval_of_irreducible hK (irreducible_X0_mvPoly (L := L))
  have hsqF₁ : Squarefree F₁ := by simpa using hsqF₁_pair.1
  have hF₁_ne : F₁ ≠ 0 := fun h0 => not_squarefree_zero (h0 ▸ hsqF₁)
  have hJ_eq : numJac M R₁ R₂ = - ((X 0) ^ 2) := by
    dsimp [M, R₁, R₂]
    unfold numJac jacobianBracket
    simp only [sq, Derivation.leibniz, pderiv_X, smul_eq_mul]
    norm_num
    ring
  obtain ⟨W₁, G₀, hG₀, hrel_GW_symm, hφ_w⟩ := exists_relPrime_div_rep (φ (am (X 1)))
  have hrel_GW : IsRelPrime G₀ W₁ := hrel_GW_symm.symm
  obtain ⟨G₂, Q₂, Q_γ, ⟨hMF_G₂, _⟩, ⟨hstar1, _⟩, ⟨_, hQ₂_ne⟩,
      hQ₂_pull, hdual_bal, hQ₂_dvd_GJ, ⟨hQ₂_W, _, hrel_G_BW₀, _⟩, ⟨hBu_Qγ, _⟩⟩ :=
    universal_reduced_sweepEliminant_cramer_bezout hwr hpar hu₀ hbez φ Ψ₂
      hM hΨ_inv0 hΨ_inv1 hF₁ hF₂ hK hG₀ hrel_GW hφ_w
  have hnot_unit := universal_reduced_sweepEliminant_not_isUnit hwr hpar hu₀ hbez φ Ψ₂
    hM hG₀ hF₁ hF₂ hK hφ_w hQ₂_pull rfl hQ₂_W
  obtain ⟨⟨hm_pos, _⟩, _, _, _, _⟩ :=
    exact_velocity_wronskian_degree_laws hwr hpar hu₀ hbez
  obtain ⟨g_ne, _⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar hu₀
  let d := (v₀ * p - u₀ * q).natDegree
  let m_uv := max u₀.natDegree v₀.natDegree
  let W₀ := u₀ * v₀.derivative - v₀ * u₀.derivative
  have hW₀_ne : W₀ ≠ 0 := velocity_wronskian_ne_zero hwr hpar hu₀
  have hrel_G_Bg : IsRelPrime G₀ (bivHomog d (v₀ * p - u₀ * q) G₀ W₁) :=
    isRelPrime_bivHomog_of_coeff_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr g_ne) hrel_GW
  have hMF_eq : MvPolynomial.aeval ![F₁, F₂] M = F₁ ^ 2 := by dsimp [M]; simp
  have hR₁F_eq : MvPolynomial.aeval ![F₁, F₂] R₁ = F₁ := by dsimp [R₁]; simp
  have hR₂F_eq : MvPolynomial.aeval ![F₁, F₂] R₂ = F₂ := by dsimp [R₂]; simp
  have hJF_eq : MvPolynomial.aeval ![F₁, F₂] (numJac M R₁ R₂) = - (F₁ ^ 2) := by
    rw [hJ_eq]; simp
  have hF₁sq_G₂ : F₁ ^ 2 = G₀ ^ (d - m_uv) * G₂ := by
    rw [← hMF_eq]; exact hMF_G₂
  rcases hK with ⟨κ, hκ⟩
  let κ_inv : L := ↑κ⁻¹
  have hC_cancel : (MvPolynomial.C κ_inv : MvPolynomial (Fin 2) L) * jacobianBracket F₁ F₂ = 1 := by
    rw [hκ, ← MvPolynomial.C_mul]
    change (MvPolynomial.C ((↑κ⁻¹ : L) * (↑κ : L)) : MvPolynomial (Fin 2) L) = 1
    rw [Units.inv_mul, map_one]
  let D₁ := kellerDualDerivation κ_inv F₁ F₂ 1
  have hD₁_F₁ : D₁ F₁ = 0 := by
    change MvPolynomial.C κ_inv * jacobianBracket F₁ F₁ = 0
    unfold jacobianBracket; ring
  have hbal0 := hdual_bal κ_inv hC_cancel 0
  have hbal1 := hdual_bal κ_inv hC_cancel 1
  have hA0_1 : MvPolynomial.aeval ![F₁, F₂]
      (M * MvPolynomial.pderiv 0 R₁ - R₁ * MvPolynomial.pderiv 0 M) = - (F₁ ^ 2) := by
    dsimp [M, R₁]; simp [sq, Derivation.leibniz, pderiv_X]; ring
  have hA0_2 : MvPolynomial.aeval ![F₁, F₂]
      (M * MvPolynomial.pderiv 0 R₂ - R₂ * MvPolynomial.pderiv 0 M) = - (2 * F₁ * F₂) := by
    dsimp [M, R₂]; simp [sq, Derivation.leibniz, pderiv_X]; ring
  have hA1_1 : MvPolynomial.aeval ![F₁, F₂]
      (M * MvPolynomial.pderiv 1 R₁ - R₁ * MvPolynomial.pderiv 1 M) = 0 := by
    dsimp [M, R₁]; simp [sq, Derivation.leibniz, pderiv_X]
  have hA1_2 : MvPolynomial.aeval ![F₁, F₂]
      (M * MvPolynomial.pderiv 1 R₂ - R₂ * MvPolynomial.pderiv 1 M) = F₁ ^ 2 := by
    dsimp [M, R₂]; simp [sq, Derivation.leibniz, pderiv_X]
  rw [hA0_1, hA0_2] at hbal0
  rw [hA1_1, hA1_2, zero_mul, zero_sub] at hbal1
  have hstar1' : G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ =
      F₁ * bivHomog m_uv v₀ G₀ W₁ - F₂ * bivHomog m_uv u₀ G₀ W₁ := by
    have h := hstar1
    rw [hR₁F_eq, hR₂F_eq] at h
    exact h
  have hBu_Qγ' : bivHomog m_uv u₀ G₀ W₁ * Q_γ =
      G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
        G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ := by
    have h := hBu_Qγ
    rw [hR₁F_eq] at h
    exact h
  have hQ₂_dvd_GJ' : Q₂ ∣ G₀ * (- (F₁ ^ 2)) := hJF_eq ▸ hQ₂_dvd_GJ
  have hQ₂_factor_law :
      ∀ π : MvPolynomial (Fin 2) L, Irreducible π → π ∣ Q₂ →
        π ∣ G₀ ∧ d - m_uv = 1 ∧ u₀.natDegree = 0 :=
    fun _ hπ hπ_Q₂ =>
      quadraticProjectiveFiber_irreducible_factor_law hwr hpar hu₀ hbez hsqF₁ hG₀ hrel_GW
        hF₁sq_G₂ hstar1' hD₁_F₁ hbal0 hbal1 hQ₂_dvd_GJ' hQ₂_W hBu_Qγ' hπ hπ_Q₂
  -- Step B: Unpack `d - m_uv = 1`, `u₀ = C c_u`, `IsUnit B_W₀`, `p.natDegree = 1`, `G₀ = C c₀ * F₁`
  obtain ⟨π₀, hπ₀, hπ₀_Q₂⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hQ₂_ne
  obtain ⟨_, hdm_eq1, hu₀_deg0⟩ := hQ₂_factor_law π₀ hπ₀ hπ₀_Q₂
  let c_u : L := u₀.coeff 0
  have hu₀_C : u₀ = Polynomial.C c_u := Polynomial.eq_C_of_natDegree_eq_zero hu₀_deg0
  have hc_u_ne : c_u ≠ 0 := fun h0 => hu₀ (by rw [hu₀_C, h0, map_zero])
  have hv₀_deg : v₀.natDegree = m_uv := by
    dsimp [m_uv]; rw [hu₀_deg0, Nat.zero_max]
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hv₀_deg; omega
  have hv₀'_ne : v₀.derivative ≠ 0 := fun h0 => by
    have hc := eq_C_of_derivative_eq_zero h0
    rw [hc, Polynomial.natDegree_C] at hv₀_deg; omega
  obtain ⟨_, hv₀'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hv₀'_ne
  have hW₀_eq : W₀ = Polynomial.C c_u * v₀.derivative := by
    dsimp [W₀]; rw [hu₀_C, Polynomial.derivative_C, mul_zero, sub_zero]
  have hW₀_deg : W₀.natDegree = m_uv - 1 := by
    rw [hW₀_eq, Polynomial.natDegree_C_mul hc_u_ne, hv₀'_deg, hv₀_deg]
  have hBW₀_unit : IsUnit (bivHomog W₀.natDegree W₀ G₀ W₁) := by
    by_contra hnu
    have hne : bivHomog W₀.natDegree W₀ G₀ W₁ ≠ 0 :=
      fun h0 => hQ₂_ne (by rw [hQ₂_W, h0, zero_mul])
    obtain ⟨ϖ, hϖ, hϖ_BW₀⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
    have hϖ_G₀ := (hQ₂_factor_law ϖ hϖ (dvd_trans hϖ_BW₀ ⟨Q_γ, hQ₂_W⟩)).1
    exact hϖ.not_isUnit (hrel_G_BW₀ hϖ_G₀ hϖ_BW₀)
  obtain ⟨c_W, hc_W_ne, hBW₀_C⟩ := exists_eq_C_of_isUnit_mvPoly hBW₀_unit
  have hBu_eq : bivHomog m_uv u₀ G₀ W₁ = MvPolynomial.C c_u * G₀ ^ m_uv := by
    rw [hu₀_C,
      bivHomog_raise_deg (Nat.zero_le m_uv) (by simp : (Polynomial.C c_u).natDegree ≤ 0) G₀ W₁,
      Nat.sub_zero]
    unfold bivHomog
    simp
    ring
  have hp_deg1 : p.natDegree = 1 := by
    have hg_deriv : (v₀ * p - u₀ * q).derivative = v₀.derivative * p := by
      have hpar_C : p.derivative * v₀ = q.derivative * Polynomial.C c_u := by
        rw [← hu₀_C]; exact hpar
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
        hu₀_C, Polynomial.derivative_C, zero_mul, zero_add]
      linear_combination hpar_C
    have hg'_ne : (v₀ * p - u₀ * q).derivative ≠ 0 := fun h0 => by
      have hc := eq_C_of_derivative_eq_zero h0
      have : d = 0 := by dsimp [d]; rw [hc, Polynomial.natDegree_C]
      omega
    obtain ⟨_, hg'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hg'_ne
    have hp_ne : p ≠ 0 := fun h0 => hg'_ne (by rw [hg_deriv, h0, mul_zero])
    rw [hg_deriv, Polynomial.natDegree_mul hv₀'_ne hp_ne, hv₀'_deg, hv₀_deg] at hg'_deg
    dsimp [d] at hdm_eq1
    omega
  have hp1_ne : p.coeff 1 ≠ 0 := by
    rw [← hp_deg1]; exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hp_deg1; omega)
  have hQγ_rel :
      MvPolynomial.C c_u * Q_γ + F₁ =
        G₂ * (MvPolynomial.C (p.coeff 0) * G₀ + MvPolynomial.C (p.coeff 1) * W₁) := by
    have hn_pq : d - 1 + m_uv - W₀.natDegree = m_uv + 1 := by omega
    have hn_0 : 2 * m_uv - 1 - W₀.natDegree = m_uv := by omega
    have hBp_eq : bivHomog (m_uv + 1) p G₀ W₁ =
        G₀ ^ m_uv * (MvPolynomial.C (p.coeff 0) * G₀ + MvPolynomial.C (p.coeff 1) * W₁) := by
      rw [bivHomog_raise_deg (by omega : 1 ≤ m_uv + 1) (le_of_eq hp_deg1) G₀ W₁,
        Nat.add_sub_cancel]
      unfold bivHomog
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    have h1 := hBu_Qγ
    rw [hR₁F_eq] at h1
    change bivHomog m_uv u₀ G₀ W₁ * Q_γ =
      G₂ * bivHomog (d - 1 + m_uv - W₀.natDegree) p G₀ W₁ -
        G₀ ^ (2 * m_uv - 1 - W₀.natDegree) * F₁ at h1
    rw [hBu_eq, hn_pq, hn_0, hBp_eq] at h1
    apply mul_left_cancel₀ (pow_ne_zero m_uv hG₀)
    linear_combination h1
  have hF₁sq_1 : F₁ ^ 2 = G₀ * G₂ := by
    rw [hF₁sq_G₂, hdm_eq1, pow_one]
  have hF₁_dvd_G₂ : F₁ ∣ G₂ := by
    refine dvd_of_squarefree_forall_irreducible_dvd hsqF₁ (fun σ hσ hσ_F₁ => ?_)
    by_contra hnσ_G₂
    have hσ_G₀ : σ ∣ G₀ := by
      have hd : σ ∣ G₀ * G₂ := dvd_trans hσ_F₁ (by rw [← hF₁sq_1, sq]; exact dvd_mul_right F₁ F₁)
      exact (hσ.prime.dvd_or_dvd hd).resolve_right hnσ_G₂
    have hσ_G₂Bg : σ ∣ G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ := by
      have hst := hstar1
      rw [hR₁F_eq, hR₂F_eq] at hst
      change G₂ * bivHomog d (v₀ * p - u₀ * q) G₀ W₁ =
        F₁ * bivHomog m_uv v₀ G₀ W₁ - F₂ * bivHomog m_uv u₀ G₀ W₁ at hst
      rw [hst, hBu_eq]
      have hσ_Gpow : σ ∣ G₀ ^ m_uv := by
        have hkm : m_uv = 1 + (m_uv - 1) := by omega
        rw [hkm, pow_add, pow_one]; exact dvd_mul_of_dvd_left hσ_G₀ _
      exact dvd_sub (dvd_mul_of_dvd_left hσ_F₁ _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hσ_Gpow _) _)
    have hσ_Bg : σ ∣ bivHomog d (v₀ * p - u₀ * q) G₀ W₁ :=
      (hσ.prime.dvd_or_dvd hσ_G₂Bg).resolve_left hnσ_G₂
    exact hσ.not_isUnit (hrel_G_Bg hσ_G₀ hσ_Bg)
  have hF₁_dvd_G₀ : F₁ ∣ G₀ := by
    refine dvd_of_squarefree_forall_irreducible_dvd hsqF₁ (fun σ hσ hσ_F₁ => ?_)
    have hσ_G₂ : σ ∣ G₂ := dvd_trans hσ_F₁ hF₁_dvd_G₂
    have hσ_CuQγ : σ ∣ MvPolynomial.C c_u * Q_γ := by
      have : MvPolynomial.C c_u * Q_γ =
          G₂ * (MvPolynomial.C (p.coeff 0) * G₀ + MvPolynomial.C (p.coeff 1) * W₁) - F₁ := by
        linear_combination hQγ_rel
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hσ_G₂ _) hσ_F₁
    have hσ_Qγ : σ ∣ Q_γ :=
      (hσ.prime.dvd_or_dvd hσ_CuQγ).resolve_left (fun hCu =>
        hσ.not_isUnit (isUnit_of_dvd_unit hCu
          (Units.map MvPolynomial.C.toMonoidHom (Units.mk0 _ hc_u_ne)).isUnit))
    exact (hQ₂_factor_law σ hσ (dvd_trans hσ_Qγ ⟨bivHomog W₀.natDegree W₀ G₀ W₁, by rw [hQ₂_W, mul_comm]⟩)).1
  rcases hF₁_dvd_G₀ with ⟨U₀, hG₀_U⟩
  rcases hF₁_dvd_G₂ with ⟨U₂, hG₂_U⟩
  have hU_one : U₀ * U₂ = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hF₁_ne)
    calc F₁ ^ 2 * (U₀ * U₂) = (F₁ * U₀) * (F₁ * U₂) := by ring
      _ = G₀ * G₂ := by rw [← hG₀_U, ← hG₂_U]
      _ = F₁ ^ 2 * 1 := by rw [← hF₁sq_1, mul_one]
  have hU₀_unit : IsUnit U₀ := ⟨⟨U₀, U₂, hU_one, by rw [mul_comm]; exact hU_one⟩, rfl⟩
  obtain ⟨c₀, hc₀_ne, hU₀_C⟩ := exists_eq_C_of_isUnit_mvPoly hU₀_unit
  have hG₀_F₁ : G₀ = MvPolynomial.C c₀ * F₁ := by rw [hG₀_U, hU₀_C]; ring
  have hU₂_C : U₂ = MvPolynomial.C c₀⁻¹ := by
    have h1 : MvPolynomial.C c₀ * U₂ = 1 := by rw [← hU₀_C]; exact hU_one
    have h2 : MvPolynomial.C c₀⁻¹ * (MvPolynomial.C c₀ * U₂) = MvPolynomial.C c₀⁻¹ := by
      rw [h1, mul_one]
    rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc₀_ne, map_one, one_mul] at h2
    exact h2
  have hG₂_F₁ : G₂ = MvPolynomial.C c₀⁻¹ * F₁ := by rw [hG₂_U, hU₂_C]; ring
  -- Step C: 10-line `D₁ W₁` finale (`m_uv = 1` vs `2 ≤ m_uv`)!
  have hD₁_G₀ : D₁ G₀ = 0 := by
    have hDC : D₁ (MvPolynomial.C c₀) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]; exact D₁.map_algebraMap c₀
    rw [hG₀_F₁, Derivation.leibniz, hD₁_F₁, hDC]
    simp
  have hQ₂_D₁W₁ :
      Q₂ * D₁ W₁ = - MvPolynomial.C (c_u * c₀ ^ m_uv) * F₁ ^ m_uv := by
    have hb1 : (G₀ ^ (d - 1 - m_uv) * G₂) * Q₂ * (G₀ * D₁ W₁ - W₁ * D₁ G₀) =
        - (F₁ ^ 2 * bivHomog m_uv u₀ G₀ W₁) := hbal1
    have hd1_0 : d - 1 - m_uv = 0 := by omega
    rw [hd1_0, pow_zero, one_mul, hD₁_G₀, mul_zero, sub_zero,
      hBu_eq, hG₂_F₁, hG₀_F₁, mul_pow] at hb1
    have hCc_cancel : (MvPolynomial.C c₀⁻¹ : MvPolynomial (Fin 2) L) * MvPolynomial.C c₀ = 1 := by
      rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hc₀_ne, map_one]
    apply mul_left_cancel₀ (pow_ne_zero 2 hF₁_ne)
    have hL_eq :
        (MvPolynomial.C c₀⁻¹ * F₁) * Q₂ * ((MvPolynomial.C c₀ * F₁) * D₁ W₁) =
          F₁ ^ 2 * (Q₂ * D₁ W₁) := by
      calc (MvPolynomial.C c₀⁻¹ * F₁) * Q₂ * ((MvPolynomial.C c₀ * F₁) * D₁ W₁)
          = (MvPolynomial.C c₀⁻¹ * MvPolynomial.C c₀) * (F₁ ^ 2 * (Q₂ * D₁ W₁)) := by ring
        _ = F₁ ^ 2 * (Q₂ * D₁ W₁) := by rw [hCc_cancel, one_mul]
    have hR_eq :
        - (F₁ ^ 2 * (MvPolynomial.C c_u * ((MvPolynomial.C c₀) ^ m_uv * F₁ ^ m_uv))) =
          F₁ ^ 2 * (- MvPolynomial.C (c_u * c₀ ^ m_uv) * F₁ ^ m_uv) := by
      rw [MvPolynomial.C_mul, map_pow]; ring
    rw [hL_eq, hR_eq] at hb1
    exact hb1
  have hRHS_ne : - MvPolynomial.C (c_u * c₀ ^ m_uv) * F₁ ^ m_uv ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr
      (mul_ne_zero hc_u_ne (pow_ne_zero m_uv hc₀_ne))))
      (pow_ne_zero m_uv hF₁_ne)
  by_cases hm1 : m_uv = 1
  · -- `m_uv = 1`: `H_γ` is a unit, so `D₁ H_γ = 0`, hence `D₁ W₁ = 0`, contradiction!
    have hF₁_dvd_Qγ : F₁ ∣ Q_γ := by
      refine ⟨MvPolynomial.C c_u⁻¹ *
        (MvPolynomial.C c₀⁻¹ *
          (MvPolynomial.C (p.coeff 0) * G₀ + MvPolynomial.C (p.coeff 1) * W₁) - 1), ?_⟩
      have hCu_cancel : (MvPolynomial.C c_u : MvPolynomial (Fin 2) L) * MvPolynomial.C c_u⁻¹ = 1 := by
        rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hc_u_ne, map_one]
      apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hc_u_ne)
      have hrel' := hQγ_rel
      rw [hG₂_F₁] at hrel'
      calc MvPolynomial.C c_u * Q_γ
          = (MvPolynomial.C c₀⁻¹ * F₁) *
              (MvPolynomial.C (p.coeff 0) * G₀ + MvPolynomial.C (p.coeff 1) * W₁) - F₁ := by
            linear_combination hrel'
        _ = (MvPolynomial.C c_u * MvPolynomial.C c_u⁻¹) *
              ((MvPolynomial.C c₀⁻¹ * F₁) *
                (MvPolynomial.C (p.coeff 0) * G₀ + MvPolynomial.C (p.coeff 1) * W₁) - F₁) := by
            rw [hCu_cancel, one_mul]
        _ = _ := by ring
    rcases hF₁_dvd_Qγ with ⟨H_γ, hQγ_fac⟩
    have hH_rel :
        MvPolynomial.C c_u * H_γ + 1 =
          MvPolynomial.C (p.coeff 0) * F₁ + MvPolynomial.C (p.coeff 1 * c₀⁻¹) * W₁ := by
      apply mul_left_cancel₀ hF₁_ne
      have hrel' := hQγ_rel
      rw [hQγ_fac, hG₂_F₁, hG₀_F₁] at hrel'
      have hCc_cancel : (MvPolynomial.C c₀⁻¹ : MvPolynomial (Fin 2) L) * MvPolynomial.C c₀ = 1 := by
        rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hc₀_ne, map_one]
      rw [MvPolynomial.C_mul]
      calc F₁ * (MvPolynomial.C c_u * H_γ + 1)
          = MvPolynomial.C c_u * (F₁ * H_γ) + F₁ := by ring
        _ = (MvPolynomial.C c₀⁻¹ * F₁) *
              (MvPolynomial.C (p.coeff 0) * (MvPolynomial.C c₀ * F₁) +
                MvPolynomial.C (p.coeff 1) * W₁) := hrel'
        _ = F₁ * ((MvPolynomial.C c₀⁻¹ * MvPolynomial.C c₀) * (MvPolynomial.C (p.coeff 0) * F₁) +
              MvPolynomial.C (p.coeff 1) * MvPolynomial.C c₀⁻¹ * W₁) := by ring
        _ = _ := by rw [hCc_cancel, one_mul]
    have hQ₂_m1 := hQ₂_D₁W₁
    rw [hm1, pow_one, pow_one, hQ₂_W, hBW₀_C, hQγ_fac] at hQ₂_m1
    have hH_unit_eq :
        H_γ * (MvPolynomial.C c_W * D₁ W₁) = - MvPolynomial.C (c_u * c₀) := by
      apply mul_left_cancel₀ hF₁_ne
      linear_combination hQ₂_m1
    have hH_unit : IsUnit H_γ := by
      refine isUnit_of_mul_isUnit_left (y := MvPolynomial.C c_W * D₁ W₁) ?_
      rw [hH_unit_eq, ← map_neg]
      exact (Units.map MvPolynomial.C.toMonoidHom
        (Units.mk0 (- (c_u * c₀)) (neg_ne_zero.mpr (mul_ne_zero hc_u_ne hc₀_ne)))).isUnit
    obtain ⟨c_H, _, hH_C⟩ := exists_eq_C_of_isUnit_mvPoly hH_unit
    have hD₁_Hrel := congrArg D₁ hH_rel
    have hD₁_const : ∀ c : L, D₁ (MvPolynomial.C c) = 0 := fun c => by
      rw [← MvPolynomial.algebraMap_eq]; exact D₁.map_algebraMap c
    rw [hH_C, map_add, map_add, Derivation.map_one_eq_zero,
      Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      hD₁_F₁, hD₁_const, hD₁_const, hD₁_const, hD₁_const] at hD₁_Hrel
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hD₁_Hrel
    have hD₁W₁_0 : D₁ W₁ = 0 :=
      (mul_eq_zero.mp hD₁_Hrel.symm).resolve_left
        (MvPolynomial.C_ne_zero.mpr (mul_ne_zero hp1_ne (inv_ne_zero hc₀_ne)))
    rw [hD₁W₁_0, mul_zero] at hQ₂_D₁W₁
    exact hRHS_ne hQ₂_D₁W₁.symm
  · -- `2 ≤ m_uv`: `W₀` has a root `β ∈ L`, so `W₁ = C (β * c₀) * F₁ + C c₁`, hence `D₁ W₁ = 0`!
    have hW₀_pos : 0 < W₀.natDegree := by omega
    obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root W₀
      (by rw [Polynomial.degree_eq_natDegree hW₀_ne]; exact_mod_cast ne_of_gt hW₀_pos)
    have hβ_eval : W₀.eval β = 0 := hβ_root
    have hdvd_lin := bivHomog_mod_linear_factor W₀.natDegree W₀ (le_refl _) G₀ W₁ β
    rw [hβ_eval, map_zero, zero_mul, sub_zero] at hdvd_lin
    have hlin_unit : IsUnit (W₁ - MvPolynomial.C β * G₀) :=
      isUnit_of_dvd_unit hdvd_lin hBW₀_unit
    obtain ⟨c₁, _, hlin_C⟩ := exists_eq_C_of_isUnit_mvPoly hlin_unit
    have hW₁_eq : W₁ = MvPolynomial.C β * G₀ + MvPolynomial.C c₁ := by
      linear_combination hlin_C
    have hD₁W₁_0 : D₁ W₁ = 0 := by
      have hD₁_const : ∀ c : L, D₁ (MvPolynomial.C c) = 0 := fun c => by
        rw [← MvPolynomial.algebraMap_eq]; exact D₁.map_algebraMap c
      rw [hW₁_eq, map_add, Derivation.leibniz, hD₁_G₀, hD₁_const, hD₁_const]
      simp
    rw [hD₁W₁_0, mul_zero] at hQ₂_D₁W₁
    exact hRHS_ne hQ₂_D₁W₁.symm

/-- **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × Quadratic Projective-Fiber
Post-Cremona `Ψ₂(U, V) = (1/U, V / U²)` (Non-Squarefree `M = u₁²`) Across All Curves & Fields**:
Over **any** characteristic-zero field `K`, for **every** non-collinear polynomial curve `(p, q)`,
**every** nonzero tangent-parallel velocity `(u, v)`, and **100% of arbitrary-depth pre-Cremona
maps `φ ∈ Cr₂(K)`**, `F = Ψ₂ ∘ T ∘ Φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticProjectiveFiberPost
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K (-1) 0 (-2) 1 (Or.inr (by norm_num))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (laurentMonomialCremona K (-1) 0 (-2) 1 (Or.inr (by norm_num))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  laurentMonomial_algClosed_primitive_transfer (-1) 0 (-2) 1 (Or.inr (by norm_num))
    (fun {_ _ _ _ _ _} hwr₀ hpar₀ hu₀ hbez φ₀ {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticProjectiveFiberPost_algClosed
        hwr₀ hpar₀ hu₀ hbez φ₀ h1 h2)
    hwr hpar hu φ hF₁ hF₂

/-- **Unconditional Exclusion of Arbitrary Pre-Cremona `φ ∈ Cr₂(K)` × All Double-Coset Conjugates
`Aut(𝔸²_K) ∘ Ψ₂ ∘ Aff₂(K)` of the Quadratic Projective-Fiber De Jonquières Post-Cremona**:
Encompasses every quadratic de Jonquières transformation
`Ψ(U, V) = (1 / L(U, V), (M(U, V) + P(L(U, V))) / L(U, V)²)` (`deg P ≤ 2`, invertible affine
`(L, M) ∈ Aff₂(K)`) composed with any polynomial automorphism `α_post ∈ Aut(𝔸²_K)` (including
arbitrary-degree post-shears `(u₁, u₂) ↦ (u₁, u₂ + Q(u₁))`), against **100% of `φ ∈ Cr₂(K)`**. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticProjectiveFiberWithAut
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 (-2) 1 (Or.inr (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 (-2) 1 (Or.inr (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_postAut_preAff_conjugate
    (laurentMonomialCremona K (-1) 0 (-2) 1 (Or.inr (by norm_num)))
    (fun {_ _ _ _} hwr' hpar' hu' φ' {_ _} h1 h2 =>
      not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticProjectiveFiberPost
        hwr' hpar' hu' φ' h1 h2)
    hwr hpar hu φ α_post α_aff haff hF₁ hF₂

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion Against Arbitrary `φ ∈ Cr₂(K)` and
`Aut(𝔸²_K) ∘ Ψ₂ ∘ Aff₂(K)`**. -/
theorem speyer_canonical_arbitrary_preCremona_quadraticProjectiveFiberWithAut_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hp : p.derivative ≠ 0)
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (α_post α_aff : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (haff : IsAffinePolyAut α_aff)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 (-2) 1 (Or.inr (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative) hp
        (((cremonaOfPolyAut α_post).trans
          ((laurentMonomialCremona K (-1) 0 (-2) 1 (Or.inr (by norm_num))).trans
            (cremonaOfPolyAut α_aff)))
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticProjectiveFiberWithAut
    hwr (mul_comm p.derivative q.derivative) hp φ α_post α_aff haff hF₁ hF₂

end HigherDegreePostExclusions

/-!
## 4. Machine-Checked Complete Two-Sided Cremona Pole-Cancellation Polynomial Witness
-/

section HigherDegreePostPoleCancellationWitness

/-- **Explicit Non-Bi-Fibered Oblique Infinite-Center Pre-Cremona Map Achieving 100% Two-Sided
Pole Cancellation into `K[x, y]²`**:
`φ(γ) = x² y`, `φ(w + γ + 1) = 1 / (x y)`, `φ⁻¹(x) = γ (w + γ + 1)`,
`φ⁻¹(y) = 1 / (γ (w + γ + 1)²)`. -/
noncomputable def completeTwoSidedPoleCancelPreCremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  (cremonaOfPolyAut (transverseRulingAffineShearAut K)).trans
    (laurentMonomialCremona K 2 1 (-1) (-1) (Or.inr (by norm_num)))

/-- **Machine-Checked Complete Two-Sided Cremona Pole-Cancellation Polynomial Witness**:
1. With the quadratic projective-fiber post-Cremona `Ψ₂(U, V) = (1/U, V / U²)` (excluded by
   `not_isPlanarKellerPair_of_arbitrary_preCremona_quadraticProjectiveFiberPost`) on the shifted
   parabola `(p(w), q(w)) = (w + 1, (w + 1)²)` with Speyer velocity `(1, 2(w + 1))`, **all poles of
   both `φ` and `Ψ₂` cancel completely**, producing the genuine polynomial map
   `F₁ = x y`, `F₂ = 1 - x⁶ y⁴` with `[F₁, F₂] = 2 x⁶ y⁴` (confirming non-vacuity of Part 3C);
2. With the cubic projective-fiber post-Cremona `Ψ₃(U, V) = (1/U, V / U³)` on the cubic curve
   `(p(w), q(w)) = (w + 1, (w + 1)³)` (`deg(v p - u q) = 3`) with Speyer velocity `(1, 3(w + 1)²)`,
   **all poles of both `φ` and `Ψ₃` cancel completely**, producing the genuine polynomial map
   `F₁ = x y`, `F₂ = (x³ y² - 1)² (2 x³ y² + 1)` with Jacobian determinant
   `[F₁, F₂] = -6 x⁶ y⁴ (x³ y² - 1)` carrying the exact homogenized Wronskian factor `x³ y² - 1`. -/
theorem higherDegreePostPoleCancellation_witness {K : Type*} [Field K] [CharZero K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let φ := completeTwoSidedPoleCancelPreCremona K
    let p : Polynomial K := Polynomial.X + 1
    let q₂ : Polynomial K := (Polynomial.X + 1) ^ 2
    let u₂ : Polynomial K := 1
    let v₂ : Polynomial K := 2 * (Polynomial.X + 1)
    let q₃ : Polynomial K := (Polynomial.X + 1) ^ 3
    let u₃ : Polynomial K := 1
    let v₃ : Polynomial K := 3 * (Polynomial.X + 1) ^ 2
    let Ψ₂ := laurentMonomialCremona K (-1) 0 (-2) 1 (Or.inr (by norm_num))
    let Ψ₃ := laurentMonomialCremona K (-1) 0 (-3) 1 (Or.inr (by norm_num))
    let F₁ : MvPolynomial (Fin 2) K := X 0 * X 1
    let F₂_quad : MvPolynomial (Fin 2) K := 1 - (X 0) ^ 6 * (X 1) ^ 4
    let F₂_cub : MvPolynomial (Fin 2) K :=
      ((X 0) ^ 3 * (X 1) ^ 2 - 1) ^ 2 * (2 * (X 0) ^ 3 * (X 1) ^ 2 + 1)
    ∃ (hwr₂ : p.derivative * q₂.derivative.derivative ≠ q₂.derivative * p.derivative.derivative)
      (hpar₂ : p.derivative * v₂ = q₂.derivative * u₂) (hu₂ : u₂ ≠ 0)
      (hwr₃ : p.derivative * q₃.derivative.derivative ≠ q₃.derivative * p.derivative.derivative)
      (hpar₃ : p.derivative * v₃ = q₃.derivative * u₃) (hu₃ : u₃ ≠ 0),
      am F₁ = φ (sweepFieldEmbedding hwr₂ hpar₂ hu₂ (Ψ₂ (am (X 0)))) ∧
      am F₂_quad = φ (sweepFieldEmbedding hwr₂ hpar₂ hu₂ (Ψ₂ (am (X 1)))) ∧
      jacobianBracket F₁ F₂_quad = 2 * (X 0) ^ 6 * (X 1) ^ 4 ∧
      am F₁ = φ (sweepFieldEmbedding hwr₃ hpar₃ hu₃ (Ψ₃ (am (X 0)))) ∧
      am F₂_cub = φ (sweepFieldEmbedding hwr₃ hpar₃ hu₃ (Ψ₃ (am (X 1)))) ∧
      jacobianBracket F₁ F₂_cub = -6 * (X 0) ^ 6 * (X 1) ^ 4 * ((X 0) ^ 3 * (X 1) ^ 2 - 1) := by
  intro am φ p q₂ u₂ v₂ q₃ u₃ v₃ Ψ₂ Ψ₃ F₁ F₂_quad F₂_cub
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hp' : p.derivative = 1 := by
    dsimp [p]; rw [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one,
      add_zero]
  have hp'' : p.derivative.derivative = 0 := by rw [hp', Polynomial.derivative_one]
  have hq₂' : q₂.derivative = 2 * (Polynomial.X + 1) := by
    dsimp [q₂]
    have hsq : (Polynomial.X + 1 : Polynomial K) ^ 2 =
        (Polynomial.X + 1) * (Polynomial.X + 1) := sq _
    rw [hsq, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_one, add_zero]
    ring
  have hq₂'' : q₂.derivative.derivative = 2 := by
    rw [hq₂', Polynomial.derivative_mul, Polynomial.derivative_ofNat,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one]
    ring
  have hq₃' : q₃.derivative = 3 * (Polynomial.X + 1) ^ 2 := by
    have hcub : q₃ = q₂ * (Polynomial.X + 1) := by dsimp [q₃, q₂]; ring
    rw [hcub, Polynomial.derivative_mul, hq₂', Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_one, add_zero]
    dsimp [q₂]; ring
  have hq₃'' : q₃.derivative.derivative = 6 * (Polynomial.X + 1) := by
    have h3 : q₃.derivative = (3 : Polynomial K) * q₂ := hq₃'
    rw [h3, Polynomial.derivative_mul, Polynomial.derivative_ofNat, hq₂']
    ring
  have hwr₂ : p.derivative * q₂.derivative.derivative ≠ q₂.derivative * p.derivative.derivative := by
    rw [hp'', hp', hq₂'', one_mul, mul_zero]
    exact two_ne_zero
  have hpar₂ : p.derivative * v₂ = q₂.derivative * u₂ := by
    rw [hp', hq₂']; dsimp [u₂, v₂]; ring
  have hu₂ : u₂ ≠ 0 := one_ne_zero
  have hwr₃ : p.derivative * q₃.derivative.derivative ≠ q₃.derivative * p.derivative.derivative := by
    rw [hp'', hp', hq₃'', one_mul, mul_zero]
    intro h0
    have := congrArg (fun P => P.coeff 0) h0
    simp at this
  have hpar₃ : p.derivative * v₃ = q₃.derivative * u₃ := by
    rw [hp', hq₃']; dsimp [u₃, v₃]; ring
  have hu₃ : u₃ ≠ 0 := one_ne_zero
  have hX0_ne : (X 0 : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1_ne : (X 1 : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hxF : am (X 0) ≠ 0 := fun h0 => hX0_ne (hinj (h0.trans (map_zero am).symm))
  have hyF : am (X 1) ≠ 0 := fun h0 => hX1_ne (hinj (h0.trans (map_zero am).symm))
  let SH := transverseRulingAffineShearAut K
  let LM := laurentMonomialCremona K 2 1 (-1) (-1) (Or.inr (by norm_num))
  have hφ_X0 : φ (am (X 0)) = (am (X 0)) ^ 2 * am (X 1) := by
    change LM (cremonaOfPolyAut SH (am (X 0))) = _
    rw [cremonaOfPolyAut_algebraMap]
    have h0 : SH (X 0) = X 0 := by dsimp [SH, transverseRulingAffineShearAut]; simp
    rw [h0]
    dsimp [LM, am]
    rw [laurentMonomialCremona_X_zero]
    norm_num
  have hφ_X1 : φ (am (X 1)) =
      (1 - (am (X 0)) ^ 3 * (am (X 1)) ^ 2) / (am (X 0) * am (X 1)) - 1 := by
    change LM (cremonaOfPolyAut SH (am (X 1))) = _
    rw [cremonaOfPolyAut_algebraMap]
    have h1 : SH (X 1) = X 1 - X 0 - 1 := by dsimp [SH, transverseRulingAffineShearAut]; simp
    rw [h1, RingHom.map_sub, RingHom.map_sub, RingHom.map_one,
      map_sub, map_sub, map_one]
    have hLM1 : LM (am (X 1)) = (am (X 0))⁻¹ * (am (X 1))⁻¹ := by
      dsimp [LM, am]; rw [laurentMonomialCremona_X_one]; norm_num
    have hLM0 : LM (am (X 0)) = (am (X 0)) ^ 2 * am (X 1) := by
      dsimp [LM, am]; rw [laurentMonomialCremona_X_zero]; norm_num
    rw [hLM1, hLM0]
    field_simp [hxF, hyF]
  dsimp [am] at hφ_X0 hφ_X1 hxF hyF
  refine ⟨hwr₂, hpar₂, hu₂, hwr₃, hpar₃, hu₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [Ψ₂, F₁, p, u₂, am]
    rw [laurentMonomialCremona_X_zero]
    norm_num
    simp only [sweepFieldEmbedding_algebraMap, sweepT₁,
      MvPolynomial.aeval_X, Polynomial.aeval_X, Matrix.cons_val_zero,
      map_add, map_mul, map_one]
    rw [hφ_X0, hφ_X1]
    field_simp [hxF, hyF]
    ring
  · dsimp [Ψ₂, F₂_quad, q₂, v₂, am]
    rw [laurentMonomialCremona_X_one]
    norm_num
    simp only [map_mul, map_pow, sweepFieldEmbedding_algebraMap, sweepT₁, sweepT₂, p,
      MvPolynomial.aeval_X, Polynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_one, map_ofNat]
    rw [hφ_X0, hφ_X1]
    field_simp [hxF, hyF]
    ring
  · dsimp [F₁, F₂_quad]
    unfold jacobianBracket
    simp only [pow_succ, pow_zero, map_sub, Derivation.leibniz,
      Derivation.map_one_eq_zero, pderiv_X, Pi.single_apply, smul_eq_mul]
    simp
    ring
  · dsimp [Ψ₃, F₁, p, u₃, am]
    rw [laurentMonomialCremona_X_zero]
    norm_num
    simp only [sweepFieldEmbedding_algebraMap, sweepT₁,
      MvPolynomial.aeval_X, Polynomial.aeval_X, Matrix.cons_val_zero,
      map_add, map_mul, map_one]
    rw [hφ_X0, hφ_X1]
    field_simp [hxF, hyF]
    ring
  · dsimp [Ψ₃, F₂_cub, q₃, v₃, am]
    rw [laurentMonomialCremona_X_one]
    norm_num
    simp only [map_mul, map_pow, sweepFieldEmbedding_algebraMap, sweepT₁, sweepT₂, p,
      MvPolynomial.aeval_X, Polynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_one, map_ofNat]
    rw [hφ_X0, hφ_X1]
    field_simp [hxF, hyF]
    ring
  · dsimp [F₁, F₂_cub]
    unfold jacobianBracket
    have hp2_0 : MvPolynomial.pderiv (0 : Fin 2) (2 : MvPolynomial (Fin 2) K) = 0 := by
      rw [← map_ofNat MvPolynomial.C 2]; exact pderiv_C
    have hp2_1 : MvPolynomial.pderiv (1 : Fin 2) (2 : MvPolynomial (Fin 2) K) = 0 := by
      rw [← map_ofNat MvPolynomial.C 2]; exact pderiv_C
    simp only [pow_succ, pow_zero, map_sub, map_add, Derivation.leibniz,
      Derivation.map_one_eq_zero, hp2_0, hp2_1, pderiv_X, Pi.single_apply, smul_eq_mul]
    simp
    ring

end HigherDegreePostPoleCancellationWitness

end TruthMines.PlanarJacobianCremona
