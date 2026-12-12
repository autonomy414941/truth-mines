import TruthMines.DujellaPellianUnicity.DominantPrimePowerUnicity

/-!
# Half-Sum Quadratic-Order Reduction and Three-Sector Classification for Even Parameters

For even Dujella parameters `k = 2 * k₀` (`k₀ ≥ 2`), working directly in `ℤ[√(k^2 + 1)]` encounters
the 2-adic conductor half-square anomaly (`2^(2f - 1) ∣ (u ± v)` rather than `(2^f)^2 ∣ (u ± v)`).
Passing to the index-2 quadratic order `ℤ[(1 + √(4 * k₀^2 + 1)) / 2]` via the half-sum
coordinates `((x - y) / 2, (x + y) / 2) = (s' * a₀, s' * b₀)` (`gcd(a₀, b₀) = 1`, `k₀ = s' * M₁`)
eliminates the 2-adic conductor factor purely algebraically — without requiring `4 * k₀^2 + 1` to
be squarefree (so the reduction remains valid even when `ℤ[(1 + √(4 * k₀^2 + 1)) / 2]` has
nontrivial odd conductor inside the maximal order, e.g. `k = 732` with `732^2 + 1 = 25 * 21433`):

`a₀ * b₀ = M₁^2 * (1 + y^2)` with `IsCoprime a₀ b₀`,

so **every** prime-power square `(r^l)^2 ∣ M₁^2` — including `r = 2` — divides either `a₀` in full
or `b₀` in full, making all three primes `{2, p, q}` completely symmetric.

Using this symmetric half-sum reduction, this module establishes:

1. **Canonical Half-Sum Decomposition and Level Bounds
   (`canonicalHalfSumData`, `halfSumData_unique`, `halfSumData_level_bounds`)**:
   Every exceptional Dujella solution `(x, y)` at `k = 2 * k₀` (`k₀ ≥ 2`) admits a unique coprime
   half-sum decomposition `(s', M₁, a₀, b₀)` satisfying `k₀ ≤ M₁^2`, with equality `M₁^2 = k₀`
   forcing the explicit double-square solution `2 * k₀ = 2 * y^2 ∧ x = y * (2 * k₀ + 1)` and strict
   inequality `k₀ < M₁^2` excluding both `M₁^2 ∣ a₀` and `M₁^2 ∣ b₀`.
2. **Symmetric Three-Prime Full-Square Sector Classification
   (`three_prime_halfsum_sector_classification`, `even_three_primes_halfsum_sector_classification`)**:
   For any three pairwise distinct primes `p₁, p₂, p₃` (including `2`) and `k₀ = p₁^e₁ * p₂^e₂ * p₃^e₃`,
   and in particular for every higher 2-adic three-prime parameter `k = 2^a * p^m * q^n` (`a ≥ 2`,
   `m, n ≥ 1`), every exceptional solution either equals the explicit double-square solution
   (`k = 2 * y^2 ∧ x = y * (k + 1)`) or lies in one of the three symmetric half-sum
   full-square prime-isolation sectors (`InHalfSumIsolationSector`) with strictly positive reduced
   exponent on the isolated prime.
-/

set_option autoImplicit false

namespace TruthMines.DujellaPellianUnicity

/-! ## Half-Sum Coordinates in `ℤ[(1 + √(4 * k₀^2 + 1)) / 2]` for Even Parameters `k = 2 * k₀` -/

/-- Half-sum decomposition in `ℤ[(1 + √(4 * k₀^2 + 1)) / 2]` attached to an exceptional solution
`(x, y)` at even parameter `k = 2 * k₀`: `(x - y) / 2 = s' * a₀`, `(x + y) / 2 = s' * b₀` with
`IsCoprime a₀ b₀`, `k₀ = s' * M₁`, and `a₀ * b₀ = M₁^2 * (1 + y^2)`. -/
structure HalfSumData (k₀ x y : ℤ) where
  s' : ℤ
  M₁ : ℤ
  a₀ : ℤ
  b₀ : ℤ
  hs'_pos : 0 < s'
  hM₁_pos : 0 < M₁
  ha₀_pos : 0 < a₀
  ha₀_lt_b₀ : a₀ < b₀
  hk₀_eq : k₀ = s' * M₁
  hx_eq : x = s' * (b₀ + a₀)
  hy_eq : y = s' * (b₀ - a₀)
  hcop_ab : IsCoprime a₀ b₀
  hprod : a₀ * b₀ = M₁ ^ 2 * (1 + y ^ 2)
  hpell : (b₀ + a₀) ^ 2 - ((2 * k₀) ^ 2 + 1) * (b₀ - a₀) ^ 2 = (2 * M₁) ^ 2

/-- Uniqueness of the coprime half-sum decomposition `(s', M₁, a₀, b₀)` for fixed `(k₀, x, y)`. -/
theorem halfSumData_unique {k₀ x y : ℤ} (H₁ H₂ : HalfSumData k₀ x y) :
    H₁.s' = H₂.s' ∧ H₁.M₁ = H₂.M₁ ∧ H₁.a₀ = H₂.a₀ ∧ H₁.b₀ = H₂.b₀ := by
  have hsa : H₁.s' * H₁.a₀ = H₂.s' * H₂.a₀ := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    linear_combination -H₁.hx_eq + H₁.hy_eq + H₂.hx_eq - H₂.hy_eq
  have hsb : H₁.s' * H₁.b₀ = H₂.s' * H₂.b₀ := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    linear_combination -H₁.hx_eq - H₁.hy_eq + H₂.hx_eq + H₂.hy_eq
  have hdvd12 : H₂.s' ∣ H₁.s' := by
    rcases H₁.hcop_ab with ⟨ca, cb, hcab⟩
    refine ⟨ca * H₂.a₀ + cb * H₂.b₀, ?_⟩
    calc
      H₁.s' = H₁.s' * (ca * H₁.a₀ + cb * H₁.b₀) := by rw [hcab, mul_one]
      _ = ca * (H₁.s' * H₁.a₀) + cb * (H₁.s' * H₁.b₀) := by ring
      _ = ca * (H₂.s' * H₂.a₀) + cb * (H₂.s' * H₂.b₀) := by rw [hsa, hsb]
      _ = H₂.s' * (ca * H₂.a₀ + cb * H₂.b₀) := by ring
  have hdvd21 : H₁.s' ∣ H₂.s' := by
    rcases H₂.hcop_ab with ⟨ca, cb, hcab⟩
    refine ⟨ca * H₁.a₀ + cb * H₁.b₀, ?_⟩
    calc
      H₂.s' = H₂.s' * (ca * H₂.a₀ + cb * H₂.b₀) := by rw [hcab, mul_one]
      _ = ca * (H₂.s' * H₂.a₀) + cb * (H₂.s' * H₂.b₀) := by ring
      _ = ca * (H₁.s' * H₁.a₀) + cb * (H₁.s' * H₁.b₀) := by rw [hsa, hsb]
      _ = H₁.s' * (ca * H₁.a₀ + cb * H₁.b₀) := by ring
  have hs_eq : H₁.s' = H₂.s' :=
    le_antisymm (Int.le_of_dvd H₂.hs'_pos hdvd21) (Int.le_of_dvd H₁.hs'_pos hdvd12)
  have ha_eq : H₁.a₀ = H₂.a₀ :=
    mul_left_cancel₀ (ne_of_gt H₂.hs'_pos) (by rw [hs_eq] at hsa; exact hsa)
  have hb_eq : H₁.b₀ = H₂.b₀ :=
    mul_left_cancel₀ (ne_of_gt H₂.hs'_pos) (by rw [hs_eq] at hsb; exact hsb)
  have hM_eq : H₁.M₁ = H₂.M₁ :=
    mul_left_cancel₀ (ne_of_gt H₂.hs'_pos) (by
      calc H₂.s' * H₁.M₁ = H₁.s' * H₁.M₁ := by rw [hs_eq]
        _ = k₀ := H₁.hk₀_eq.symm
        _ = H₂.s' * H₂.M₁ := H₂.hk₀_eq)
  exact ⟨hs_eq, hM_eq, ha_eq, hb_eq⟩

private def mkReducedOfCoprimePell {k x y s k₁ u v : ℤ}
    (hs_pos : 0 < s) (hk₁_ge : 2 ≤ k₁) (hu_pos : 0 < u) (hv_pos : 0 < v) (hv_lt : v < k₁)
    (hk_eq : k = s * k₁) (hx_eq : x = s * u) (hy_eq : y = s * v)
    (hcop_uv : IsCoprime u v) (hsol : u ^ 2 - (k ^ 2 + 1) * v ^ 2 = k₁ ^ 2) :
    ReducedDujellaSolution k x y where
  s := s
  k₁ := k₁
  u := u
  v := v
  hs_pos := hs_pos
  hk₁_ge := hk₁_ge
  hu_pos := hu_pos
  hv_pos := hv_pos
  hv_lt := hv_lt
  hk_eq := hk_eq
  hx_eq := hx_eq
  hy_eq := hy_eq
  hcop_uv := hcop_uv
  hcop_vk := by
    rcases (hcop_uv.pow_left : IsCoprime (u ^ 2) v) with ⟨ca, cb, hcab⟩
    refine ⟨ca * (k ^ 2 + 1) * v + cb, ca * k₁, ?_⟩
    have hu2 : u ^ 2 = k₁ ^ 2 + (k ^ 2 + 1) * v ^ 2 := by linarith only [hsol]
    calc
      (ca * (k ^ 2 + 1) * v + cb) * v + ca * k₁ * k₁
          = ca * (k₁ ^ 2 + (k ^ 2 + 1) * v ^ 2) + cb * v := by ring
      _ = ca * u ^ 2 + cb * v := by rw [← hu2]
      _ = 1 := hcab
  hcop_uk := by
    have hcop_vk : IsCoprime v k₁ := by
      rcases (hcop_uv.pow_left : IsCoprime (u ^ 2) v) with ⟨ca, cb, hcab⟩
      refine ⟨ca * (k ^ 2 + 1) * v + cb, ca * k₁, ?_⟩
      have hu2 : u ^ 2 = k₁ ^ 2 + (k ^ 2 + 1) * v ^ 2 := by linarith only [hsol]
      calc
        (ca * (k ^ 2 + 1) * v + cb) * v + ca * k₁ * k₁
            = ca * (k₁ ^ 2 + (k ^ 2 + 1) * v ^ 2) + cb * v := by ring
        _ = ca * u ^ 2 + cb * v := by rw [← hu2]
        _ = 1 := hcab
    have hd_k1 : IsCoprime (k ^ 2 + 1) k₁ := ⟨1, -(s ^ 2 * k₁), by rw [hk_eq]; ring⟩
    have hdv_k1 : IsCoprime ((k ^ 2 + 1) * v ^ 2) k₁ :=
      IsCoprime.mul_left hd_k1 hcop_vk.pow_left
    rcases hdv_k1 with ⟨ca, cb, hcab⟩
    refine ⟨ca * u, cb - ca * k₁, ?_⟩
    have hdv : (k ^ 2 + 1) * v ^ 2 = u ^ 2 - k₁ ^ 2 := by linarith only [hsol]
    calc
      ca * u * u + (cb - ca * k₁) * k₁ = ca * (u ^ 2 - k₁ ^ 2) + cb * k₁ := by ring
      _ = ca * ((k ^ 2 + 1) * v ^ 2) + cb * k₁ := by rw [← hdv]
      _ = 1 := hcab
  hsol := hsol

/-- Every exceptional Dujella solution `(x, y)` at `k = 2 * k₀` (`k₀ ≥ 2`) admits a canonical
half-sum decomposition `HalfSumData k₀ x y` in `ℤ[(1 + √(4 * k₀^2 + 1)) / 2]`. -/
def canonicalHalfSumData {k₀ x y : ℤ} (hk₀ : 2 ≤ k₀)
    (hexc : IsExceptionalDujellaSolution (2 * k₀) x y) : HalfSumData k₀ x y := by
  have hsol_xy : x ^ 2 - ((2 * k₀) ^ 2 + 1) * y ^ 2 = (2 * k₀) ^ 2 := hexc.1
  have hx_pos : 0 < x := hexc.2.1
  have hy_pos : 0 < y := hexc.2.2.1
  have hx2_sub_y2 : (x - y) * (x + y) = 4 * (k₀ ^ 2 * (1 + y ^ 2)) := by
    linear_combination hsol_xy
  have h2_sub : (2 : ℤ) ∣ (x - y) := by
    rcases Int.even_or_odd (x - y) with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨q, by omega⟩
    · exfalso
      have hsum_odd : x + y = 2 * (q + y) + 1 := by omega
      have hprod_odd : ∃ w : ℤ, (x - y) * (x + y) = 2 * w + 1 :=
        ⟨2 * q * (q + y) + q + (q + y), by rw [hq, hsum_odd]; ring⟩
      rcases hprod_odd with ⟨w, hw⟩
      omega
  have h2_add : (2 : ℤ) ∣ (x + y) := by
    rcases h2_sub with ⟨q, hq⟩
    exact ⟨q + y, by omega⟩
  let α₀ : ℤ := (x - y) / 2
  let β₀ : ℤ := (x + y) / 2
  have hα_eq : x - y = 2 * α₀ := by
    dsimp [α₀]; rw [mul_comm]; exact (Int.ediv_mul_cancel h2_sub).symm
  have hβ_eq : x + y = 2 * β₀ := by
    dsimp [β₀]; rw [mul_comm]; exact (Int.ediv_mul_cancel h2_add).symm
  have hx_gt_y : y < x := by
    apply lt_of_sq_lt_sq_nonneg' (le_of_lt hx_pos)
    have hpos : 0 < 4 * (k₀ ^ 2 * (1 + y ^ 2)) := by positivity
    have hid : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
    linarith only [hx2_sub_y2, hpos, hid]
  have hα_pos : 0 < α₀ := by omega
  have hα_lt_β : α₀ < β₀ := by omega
  have hαβ_prod : α₀ * β₀ = k₀ ^ 2 * (1 + y ^ 2) := by
    apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
    calc
      4 * (α₀ * β₀) = (2 * α₀) * (2 * β₀) := by ring
      _ = (x - y) * (x + y) := by rw [← hα_eq, ← hβ_eq]
      _ = 4 * (k₀ ^ 2 * (1 + y ^ 2)) := hx2_sub_y2
  have hgcd := div_gcd_coprime (x := α₀) (y := β₀) (Or.inl (ne_of_gt hα_pos))
  dsimp only at hgcd
  let s' : ℤ := (Int.gcd α₀ β₀ : ℤ)
  change s' ∣ α₀ ∧ s' ∣ β₀ ∧ 0 < s' ∧ IsCoprime (α₀ / s') (β₀ / s') at hgcd
  rcases hgcd with ⟨hs'_α, hs'_β, hs'_pos, hcop_ab⟩
  let a₀ : ℤ := α₀ / s'
  let b₀ : ℤ := β₀ / s'
  have hα_s : α₀ = s' * a₀ := by
    dsimp [a₀]; rw [mul_comm]; exact (Int.ediv_mul_cancel hs'_α).symm
  have hβ_s : β₀ = s' * b₀ := by
    dsimp [b₀]; rw [mul_comm]; exact (Int.ediv_mul_cancel hs'_β).symm
  have hx_eq : x = s' * (b₀ + a₀) := by
    have : 2 * x = 2 * (s' * (b₀ + a₀)) := by
      calc 2 * x = (x + y) + (x - y) := by ring
        _ = 2 * β₀ + 2 * α₀ := by rw [hβ_eq, hα_eq]
        _ = 2 * (s' * (b₀ + a₀)) := by rw [hβ_s, hα_s]; ring
    exact mul_left_cancel₀ (by norm_num) this
  have hy_eq : y = s' * (b₀ - a₀) := by
    have : 2 * y = 2 * (s' * (b₀ - a₀)) := by
      calc 2 * y = (x + y) - (x - y) := by ring
        _ = 2 * β₀ - 2 * α₀ := by rw [hβ_eq, hα_eq]
        _ = 2 * (s' * (b₀ - a₀)) := by rw [hβ_s, hα_s]; ring
    exact mul_left_cancel₀ (by norm_num) this
  have ha₀_pos : 0 < a₀ := by
    by_contra hle
    have : s' * a₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs'_pos) (by omega)
    linarith only [hα_pos, hα_s, this]
  have ha₀_lt_b₀ : a₀ < b₀ := by
    by_contra hge
    have : s' * (b₀ - a₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs'_pos) (by omega)
    linarith only [hy_pos, hy_eq, this]
  have hcop_s_y2 : IsCoprime (s' ^ 2) (1 + y ^ 2) := by
    have h1 : IsCoprime s' (1 + y ^ 2) :=
      ⟨-(y * (b₀ - a₀)), 1, by rw [hy_eq]; ring⟩
    exact h1.pow_left
  have hs2_dvd_prod : s' ^ 2 ∣ k₀ ^ 2 * (1 + y ^ 2) :=
    ⟨a₀ * b₀, by rw [← hαβ_prod, hα_s, hβ_s]; ring⟩
  have hs2_dvd_k02 : s' ^ 2 ∣ k₀ ^ 2 :=
    dvd_of_isCoprime_dvd_mul hcop_s_y2 (by simpa [mul_comm] using hs2_dvd_prod)
  have hs'_dvd_k0 : s' ∣ k₀ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hs2_dvd_k02
  let M₁ : ℤ := k₀ / s'
  have hk₀_eq : k₀ = s' * M₁ := by
    dsimp [M₁]; rw [mul_comm]; exact (Int.ediv_mul_cancel hs'_dvd_k0).symm
  have hM₁_pos : 0 < M₁ := by
    by_contra hle
    have : s' * M₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs'_pos) (by omega)
    linarith only [hk₀, hk₀_eq, this]
  have hprod : a₀ * b₀ = M₁ ^ 2 * (1 + y ^ 2) := by
    apply mul_left_cancel₀ (by positivity : s' ^ 2 ≠ 0)
    calc
      s' ^ 2 * (a₀ * b₀) = α₀ * β₀ := by rw [hα_s, hβ_s]; ring
      _ = k₀ ^ 2 * (1 + y ^ 2) := hαβ_prod
      _ = s' ^ 2 * (M₁ ^ 2 * (1 + y ^ 2)) := by rw [hk₀_eq]; ring
  have hpell : (b₀ + a₀) ^ 2 - ((2 * k₀) ^ 2 + 1) * (b₀ - a₀) ^ 2 = (2 * M₁) ^ 2 := by
    have hy_s2 : y ^ 2 = s' ^ 2 * (b₀ - a₀) ^ 2 := by rw [hy_eq]; ring
    have hk0_s2 : k₀ ^ 2 = s' ^ 2 * M₁ ^ 2 := by rw [hk₀_eq]; ring
    have hprod' : a₀ * b₀ = M₁ ^ 2 + s' ^ 2 * M₁ ^ 2 * (b₀ - a₀) ^ 2 := by
      rw [hprod, hy_s2]; ring
    linear_combination 4 * hprod' - (4 * (b₀ - a₀) ^ 2) * hk0_s2
  exact
    { s' := s'
      M₁ := M₁
      a₀ := a₀
      b₀ := b₀
      hs'_pos := hs'_pos
      hM₁_pos := hM₁_pos
      ha₀_pos := ha₀_pos
      ha₀_lt_b₀ := ha₀_lt_b₀
      hk₀_eq := hk₀_eq
      hx_eq := hx_eq
      hy_eq := hy_eq
      hcop_ab := hcop_ab
      hprod := hprod
      hpell := hpell }

/-- Level bounds and full-square exclusion in half-sum coordinates:
for every `H : HalfSumData k₀ x y` attached to an exceptional solution at `k = 2 * k₀` (`k₀ ≥ 2`),
`k₀ ≤ H.M₁^2`, with equality `H.M₁^2 = k₀` implying the double-square form
`2 * k₀ = 2 * y^2 ∧ x = y * (2 * k₀ + 1)`, while `k₀ < H.M₁^2` excludes both `H.M₁^2 ∣ H.a₀` and
`H.M₁^2 ∣ H.b₀`. -/
theorem halfSumData_level_bounds {k₀ x y : ℤ} (hk₀ : 2 ≤ k₀)
    (hexc : IsExceptionalDujellaSolution (2 * k₀) x y)
    (H : HalfSumData k₀ x y) :
    k₀ ≤ H.M₁ ^ 2 ∧
      (H.M₁ ^ 2 = k₀ → 2 * k₀ = 2 * y ^ 2 ∧ x = y * (2 * k₀ + 1)) ∧
      (k₀ < H.M₁ ^ 2 → ¬ (H.M₁ ^ 2 ∣ H.a₀) ∧ ¬ (H.M₁ ^ 2 ∣ H.b₀)) := by
  have hk_ge4 : 4 ≤ 2 * k₀ := by omega
  have hu_pos : 0 < H.b₀ + H.a₀ := by linarith [H.ha₀_pos, H.ha₀_lt_b₀]
  have hv_pos : 0 < H.b₀ - H.a₀ := by linarith [H.ha₀_lt_b₀]
  have hy_lt : y < 2 * k₀ - 1 := hexc.2.2.2
  have hv_lt_2M : H.b₀ - H.a₀ < 2 * H.M₁ := by
    by_contra hge
    have h1 : H.s' * (2 * H.M₁) ≤ H.s' * (H.b₀ - H.a₀) :=
      mul_le_mul_of_nonneg_left (le_of_not_gt hge) (le_of_lt H.hs'_pos)
    have h2 : H.s' * (2 * H.M₁) = 2 * k₀ := by linear_combination -2 * H.hk₀_eq
    linarith [H.hy_eq]
  by_cases h2_sum : (2 : ℤ) ∣ (H.b₀ + H.a₀)
  · rcases h2_sum with ⟨u₂, hu₂⟩
    have h2_diff : (2 : ℤ) ∣ (H.b₀ - H.a₀) := ⟨u₂ - H.a₀, by linarith⟩
    rcases h2_diff with ⟨v₂, hv₂⟩
    have hu₂_pos : 0 < u₂ := by omega
    have hv₂_pos : 0 < v₂ := by omega
    have hv₂_lt : v₂ < H.M₁ := by omega
    have hM₁_ge2 : 2 ≤ H.M₁ := by omega
    have ha_uv : H.a₀ = u₂ - v₂ := by linarith
    have hb_uv : H.b₀ = u₂ + v₂ := by linarith
    have hcop_uv2 : IsCoprime u₂ v₂ := by
      rcases H.hcop_ab with ⟨ca, cb, hcab⟩
      refine ⟨ca + cb, cb - ca, ?_⟩
      calc (ca + cb) * u₂ + (cb - ca) * v₂ = ca * (u₂ - v₂) + cb * (u₂ + v₂) := by ring
        _ = ca * H.a₀ + cb * H.b₀ := by rw [← ha_uv, ← hb_uv]
        _ = 1 := hcab
    have hsol2 : u₂ ^ 2 - ((2 * k₀) ^ 2 + 1) * v₂ ^ 2 = H.M₁ ^ 2 := by
      apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
      calc
        4 * (u₂ ^ 2 - ((2 * k₀) ^ 2 + 1) * v₂ ^ 2)
            = (2 * u₂) ^ 2 - ((2 * k₀) ^ 2 + 1) * (2 * v₂) ^ 2 := by ring
        _ = (H.b₀ + H.a₀) ^ 2 - ((2 * k₀) ^ 2 + 1) * (H.b₀ - H.a₀) ^ 2 := by rw [← hu₂, ← hv₂]
        _ = (2 * H.M₁) ^ 2 := H.hpell
        _ = 4 * H.M₁ ^ 2 := by ring
    let R₂ := mkReducedOfCoprimePell (k := 2 * k₀) (x := x) (y := y)
      (s := 2 * H.s') (k₁ := H.M₁) (u := u₂) (v := v₂)
      (by linarith [H.hs'_pos]) hM₁_ge2 hu₂_pos hv₂_pos hv₂_lt
      (by linear_combination 2 * H.hk₀_eq)
      (by linear_combination H.hx_eq + H.s' * hu₂)
      (by linear_combination H.hy_eq + H.s' * hv₂)
      hcop_uv2 hsol2
    have h2le := two_mul_le_sq_reduced_level (by omega) R₂
    have h4k0_le : 4 * k₀ ≤ H.M₁ ^ 2 := by
      have h2le' : 2 * (2 * k₀) ≤ H.M₁ ^ 2 := h2le.1
      linarith
    refine ⟨by omega, ?_, ?_⟩
    · intro heq; omega
    · intro _hlt
      refine ⟨?_, ?_⟩
      · intro hdvd
        exact not_sq_dvd_sub_or_add (by omega) hexc R₂ (Or.inl rfl)
          (by change H.M₁ ^ 2 ∣ (u₂ - 1 * v₂); simpa [← ha_uv] using hdvd)
      · intro hdvd
        exact not_sq_dvd_sub_or_add (by omega) hexc R₂ (Or.inr rfl)
          (by change H.M₁ ^ 2 ∣ (u₂ - -1 * v₂); simpa [sub_neg_eq_add, ← hb_uv] using hdvd)
  · have hcop_sum_diff : IsCoprime (H.b₀ + H.a₀) (H.b₀ - H.a₀) := by
      have h2_odd := isCoprime_natPrime_of_not_dvd Nat.prime_two h2_sum
      rcases h2_odd with ⟨c2, cs, hc2s⟩
      rcases H.hcop_ab with ⟨ca, cb, hcab⟩
      refine ⟨cs + c2 * (cb + ca), c2 * (cb - ca), ?_⟩
      calc
        (cs + c2 * (cb + ca)) * (H.b₀ + H.a₀) + (c2 * (cb - ca)) * (H.b₀ - H.a₀)
            = cs * (H.b₀ + H.a₀) + c2 * 2 * (ca * H.a₀ + cb * H.b₀) := by ring
        _ = cs * (H.b₀ + H.a₀) + c2 * 2 * 1 := by rw [hcab]
        _ = 1 := by push_cast at hc2s; linear_combination hc2s
    let R₁ := mkReducedOfCoprimePell (k := 2 * k₀) (x := x) (y := y)
      (s := H.s') (k₁ := 2 * H.M₁) (u := H.b₀ + H.a₀) (v := H.b₀ - H.a₀)
      H.hs'_pos (by linarith [H.hM₁_pos]) hu_pos hv_pos hv_lt_2M
      (by linear_combination 2 * H.hk₀_eq) H.hx_eq H.hy_eq hcop_sum_diff H.hpell
    have h2le := two_mul_le_sq_reduced_level (by omega) R₁
    have hk0_le : k₀ ≤ H.M₁ ^ 2 := by
      have h1 : 2 * (2 * k₀) ≤ (2 * H.M₁) ^ 2 := h2le.1
      linarith [show (2 * H.M₁) ^ 2 = 4 * H.M₁ ^ 2 by ring]
    refine ⟨hk0_le, ?_, ?_⟩
    · intro heq
      have heq4 : (2 * H.M₁) ^ 2 = 2 * (2 * k₀) := by
        calc (2 * H.M₁) ^ 2 = 4 * H.M₁ ^ 2 := by ring
          _ = 2 * (2 * k₀) := by rw [heq]; ring
      rcases h2le.2 heq4 with ⟨hv1, hu_eq, hk_2s2, _⟩
      change H.b₀ - H.a₀ = 1 at hv1
      change H.b₀ + H.a₀ = 2 * k₀ + 1 at hu_eq
      change 2 * k₀ = 2 * H.s' ^ 2 at hk_2s2
      have hy_s : y = H.s' := by linear_combination H.hy_eq + H.s' * hv1
      exact ⟨by linear_combination hk_2s2 - 2 * (y + H.s') * hy_s,
             by linear_combination H.hx_eq + H.s' * hu_eq - (2 * k₀ + 1) * hy_s⟩
    · intro hlt
      have hgt4 : 2 * (2 * k₀) < (2 * H.M₁) ^ 2 := by
        have he : (2 * H.M₁) ^ 2 = 4 * H.M₁ ^ 2 := by ring
        linarith only [hlt, he]
      refine ⟨?_, ?_⟩
      · intro ⟨qa, hqa⟩
        exact not_half_sq_dvd_sub_or_add (m₁ := H.M₁) (by omega) hexc R₁ rfl hgt4 (Or.inl rfl)
          ⟨qa, by change (H.b₀ + H.a₀) - 1 * (H.b₀ - H.a₀) = 2 * H.M₁ ^ 2 * qa; rw [hqa]; ring⟩
      · intro ⟨qb, hqb⟩
        exact not_half_sq_dvd_sub_or_add (m₁ := H.M₁) (by omega) hexc R₁ rfl hgt4 (Or.inr rfl)
          ⟨qb, by change (H.b₀ + H.a₀) - -1 * (H.b₀ - H.a₀) = 2 * H.M₁ ^ 2 * qb; rw [hqb]; ring⟩

/-! ## Symmetric Prime-Power Split in Half-Sum Coordinates -/

/-- Full-square prime-power splitting on a coprime product `a₀ * b₀`: for ANY prime `p` (including
`p = 2`) and exponent `f`, if `IsCoprime a₀ b₀` and `((p : ℤ)^f)^2 ∣ a₀ * b₀`, then
`((p : ℤ)^f)^2 ∣ a₀` or `((p : ℤ)^f)^2 ∣ b₀`. -/
theorem prime_pow_sq_split_coprime {p f : ℕ} (hp : Nat.Prime p) {a₀ b₀ : ℤ}
    (hcop : IsCoprime a₀ b₀) (hdvd : ((p : ℤ) ^ f) ^ 2 ∣ a₀ * b₀) :
    ((p : ℤ) ^ f) ^ 2 ∣ a₀ ∨ ((p : ℤ) ^ f) ^ 2 ∣ b₀ := by
  rcases eq_or_lt_of_le (Nat.zero_le f) with hf0 | hf_pos
  · left; rw [← hf0, pow_zero, one_pow]; exact one_dvd a₀
  · have hp_ge2 : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    by_cases hpa : (p : ℤ) ∣ a₀
    · have hnpb : ¬ ((p : ℤ) ∣ b₀) := by
        intro hpb
        rcases hpa with ⟨qa, hqa⟩
        rcases hpb with ⟨qb, hqb⟩
        rcases hcop with ⟨ca, cb, hcab⟩
        have h1 : (p : ℤ) ∣ (1 : ℤ) := ⟨ca * qa + cb * qb, by rw [← hcab, hqa, hqb]; ring⟩
        have := Int.le_of_dvd (by norm_num) h1
        omega
      have hcop_pb : IsCoprime (((p : ℤ) ^ f) ^ 2) b₀ :=
        (isCoprime_natPrime_of_not_dvd hp hnpb).pow_left.pow_left
      left
      exact dvd_of_isCoprime_dvd_mul hcop_pb (by simpa [mul_comm] using hdvd)
    · have hcop_pa : IsCoprime (((p : ℤ) ^ f) ^ 2) a₀ :=
        (isCoprime_natPrime_of_not_dvd hp hpa).pow_left.pow_left
      right
      exact dvd_of_isCoprime_dvd_mul hcop_pa hdvd

lemma pos_dvd_three_primes {p₁ p₂ p₃ e₁ e₂ e₃ : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    {d : ℤ} (hd : 0 < d)
    (hdvd : d ∣ (p₁ : ℤ) ^ e₁ * (p₂ : ℤ) ^ e₂ * (p₃ : ℤ) ^ e₃) :
    ∃ f₁ f₂ f₃ : ℕ, f₁ ≤ e₁ ∧ f₂ ≤ e₂ ∧ f₃ ≤ e₃ ∧
      d = (p₁ : ℤ) ^ f₁ * (p₂ : ℤ) ^ f₂ * (p₃ : ℤ) ^ f₃ := by
  have hp₁_pos : 0 < (p₁ : ℤ) ^ e₁ := by
    have : 2 ≤ (p₁ : ℤ) := by exact_mod_cast hp₁.two_le
    positivity
  have hp₂_pos : 0 < (p₂ : ℤ) ^ e₂ := by
    have : 2 ≤ (p₁ : ℤ) := by exact_mod_cast hp₁.two_le
    have : 2 ≤ (p₂ : ℤ) := by exact_mod_cast hp₂.two_le
    positivity
  have hp₃_pos : 0 < (p₃ : ℤ) ^ e₃ := by
    have : 2 ≤ (p₃ : ℤ) := by exact_mod_cast hp₃.two_le
    positivity
  have hc12 := isCoprime_pow_of_distinct_natPrime hp₁ hp₂ h12 e₁ e₂
  have hc13 := isCoprime_pow_of_distinct_natPrime hp₁ hp₃ h13 e₁ e₃
  have hc23 := isCoprime_pow_of_distinct_natPrime hp₂ hp₃ h23 e₂ e₃
  rcases pos_dvd_mul_coprime (mul_pos hp₁_pos hp₂_pos) hp₃_pos
    (IsCoprime.mul_left hc13 hc23) hd hdvd with
    ⟨d12, d3, hd12_p, hd3_p, hd12_dvd, hd3_dvd, hd_eq1⟩
  rcases pos_dvd_mul_coprime hp₁_pos hp₂_pos hc12 hd12_p hd12_dvd with
    ⟨d1, d2, hd1_p, hd2_p, hd1_dvd, hd2_dvd, hd12_eq⟩
  rcases pos_dvd_natPrime_pow hp₁ e₁ hd1_p hd1_dvd with ⟨f₁, hf₁, rfl⟩
  rcases pos_dvd_natPrime_pow hp₂ e₂ hd2_p hd2_dvd with ⟨f₂, hf₂, rfl⟩
  rcases pos_dvd_natPrime_pow hp₃ e₃ hd3_p hd3_dvd with ⟨f₃, hf₃, rfl⟩
  exact ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃, by rw [hd_eq1, hd12_eq]⟩

lemma three_primes_triple_inj {p₁ p₂ p₃ f₁ f₂ f₃ g₁ g₂ g₃ : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (heq : (p₁ : ℤ) ^ f₁ * (p₂ : ℤ) ^ f₂ * (p₃ : ℤ) ^ f₃ =
           (p₁ : ℤ) ^ g₁ * (p₂ : ℤ) ^ g₂ * (p₃ : ℤ) ^ g₃) :
    f₁ = g₁ ∧ f₂ = g₂ ∧ f₃ = g₃ := by
  have h2_1 : 2 ≤ (p₂ : ℤ) := by exact_mod_cast hp₂.two_le
  have h3_1 : 2 ≤ (p₃ : ℤ) := by exact_mod_cast hp₃.two_le
  have hcop1_f : IsCoprime (p₁ : ℤ) ((p₂ : ℤ) ^ f₂ * (p₃ : ℤ) ^ f₃) :=
    IsCoprime.mul_right
      (by simpa using isCoprime_pow_of_distinct_natPrime hp₁ hp₂ h12 1 f₂)
      (by simpa using isCoprime_pow_of_distinct_natPrime hp₁ hp₃ h13 1 f₃)
  have hcop1_g : IsCoprime (p₁ : ℤ) ((p₂ : ℤ) ^ g₂ * (p₃ : ℤ) ^ g₃) :=
    IsCoprime.mul_right
      (by simpa using isCoprime_pow_of_distinct_natPrime hp₁ hp₂ h12 1 g₂)
      (by simpa using isCoprime_pow_of_distinct_natPrime hp₁ hp₃ h13 1 g₃)
  rcases eq_pow_of_coprime_mul_eq (a := f₁) (b := g₁) hp₁ hcop1_f hcop1_g
    (by positivity) (by positivity) (by linear_combination heq) with ⟨h1, h23_eq⟩
  have hcop2_f : IsCoprime (p₂ : ℤ) ((p₃ : ℤ) ^ f₃) := by
    simpa using isCoprime_pow_of_distinct_natPrime hp₂ hp₃ h23 1 f₃
  have hcop2_g : IsCoprime (p₂ : ℤ) ((p₃ : ℤ) ^ g₃) := by
    simpa using isCoprime_pow_of_distinct_natPrime hp₂ hp₃ h23 1 g₃
  rcases eq_pow_of_coprime_mul_eq (a := f₂) (b := g₂) hp₂ hcop2_f hcop2_g
    (by positivity) (by positivity) h23_eq with ⟨h2, h3_eq⟩
  exact ⟨h1, h2, natPrime_pow_inj hp₃ h3_eq⟩


/-- Half-sum full-square prime-isolation sector at `k = 2 * k₀`:
in half-sum coordinates `H : HalfSumData k₀ x y`, `H.M₁ = q₁^f₁ * q₂^f₂ * q₃^f₃` with `1 ≤ f₃ ≤ d₃`
and `(q₁^f₁ * q₂^f₂)^2` and `(q₃^f₃)^2` dividing opposite factors among `{H.a₀, H.b₀}`. -/
def InHalfSumIsolationSector (k₀ : ℤ) (q₁ q₂ q₃ d₁ d₂ d₃ : ℕ) (x y : ℤ) : Prop :=
  ∃ (H : HalfSumData k₀ x y) (f₁ f₂ f₃ : ℕ),
    f₁ ≤ d₁ ∧ f₂ ≤ d₂ ∧ 1 ≤ f₃ ∧ f₃ ≤ d₃ ∧
    H.M₁ = (q₁ : ℤ) ^ f₁ * (q₂ : ℤ) ^ f₂ * (q₃ : ℤ) ^ f₃ ∧
    ((((q₁ : ℤ) ^ f₁ * (q₂ : ℤ) ^ f₂) ^ 2 ∣ H.a₀ ∧ ((q₃ : ℤ) ^ f₃) ^ 2 ∣ H.b₀) ∨
     (((q₁ : ℤ) ^ f₁ * (q₂ : ℤ) ^ f₂) ^ 2 ∣ H.b₀ ∧ ((q₃ : ℤ) ^ f₃) ^ 2 ∣ H.a₀))

/-- **Symmetric Half-Sum Three-Sector Classification**:
For any three pairwise distinct primes `p₁, p₂, p₃` (including `2`) and `k₀ = p₁^e₁ * p₂^e₂ * p₃^e₃ ≥ 2`,
every exceptional Dujella solution `(x, y)` at `k = 2 * k₀` either equals the explicit double-square
solution (`2 * k₀ = 2 * y^2 ∧ x = y * (2 * k₀ + 1)`) or lies in one of the three symmetric
full-square prime-isolation sectors isolating `p₁`, `p₂`, or `p₃` with positive reduced exponent. -/
theorem three_prime_halfsum_sector_classification {p₁ p₂ p₃ e₁ e₂ e₃ : ℕ} {x y : ℤ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hk₀ : 2 ≤ (p₁ : ℤ) ^ e₁ * (p₂ : ℤ) ^ e₂ * (p₃ : ℤ) ^ e₃)
    (hexc : IsExceptionalDujellaSolution
      (2 * ((p₁ : ℤ) ^ e₁ * (p₂ : ℤ) ^ e₂ * (p₃ : ℤ) ^ e₃)) x y) :
    let k₀ := (p₁ : ℤ) ^ e₁ * (p₂ : ℤ) ^ e₂ * (p₃ : ℤ) ^ e₃
    (2 * k₀ = 2 * y ^ 2 ∧ x = y * (2 * k₀ + 1)) ∨
    InHalfSumIsolationSector k₀ p₂ p₃ p₁ e₂ e₃ e₁ x y ∨
    InHalfSumIsolationSector k₀ p₁ p₃ p₂ e₁ e₃ e₂ x y ∨
    InHalfSumIsolationSector k₀ p₁ p₂ p₃ e₁ e₂ e₃ x y := by
  intro k₀
  have hH_ex : Nonempty (HalfSumData k₀ x y) := ⟨canonicalHalfSumData hk₀ hexc⟩
  rcases hH_ex with ⟨H⟩
  have hbounds := halfSumData_level_bounds hk₀ hexc H
  rcases eq_or_lt_of_le hbounds.1 with heq | hlt
  · exact Or.inl (hbounds.2.1 heq.symm)
  · rcases hbounds.2.2 hlt with ⟨hna, hnb⟩
    have hM_dvd : H.M₁ ∣ k₀ := ⟨H.s', by linear_combination H.hk₀_eq⟩
    rcases pos_dvd_three_primes hp₁ hp₂ hp₃ h12 h13 h23 H.hM₁_pos hM_dvd with
      ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃, hM_eq⟩
    let P₁ : ℤ := ((p₁ : ℤ) ^ f₁) ^ 2
    let P₂ : ℤ := ((p₂ : ℤ) ^ f₂) ^ 2
    let P₃ : ℤ := ((p₃ : ℤ) ^ f₃) ^ 2
    have hM_sq : H.M₁ ^ 2 = P₁ * P₂ * P₃ := by
      dsimp [P₁, P₂, P₃]; rw [hM_eq]; ring
    have hP1_ab : P₁ ∣ H.a₀ * H.b₀ :=
      ⟨P₂ * P₃ * (1 + y ^ 2), by rw [H.hprod, hM_sq]; ring⟩
    have hP2_ab : P₂ ∣ H.a₀ * H.b₀ :=
      ⟨P₁ * P₃ * (1 + y ^ 2), by rw [H.hprod, hM_sq]; ring⟩
    have hP3_ab : P₃ ∣ H.a₀ * H.b₀ :=
      ⟨P₁ * P₂ * (1 + y ^ 2), by rw [H.hprod, hM_sq]; ring⟩
    have hc12 : IsCoprime P₁ P₂ :=
      (isCoprime_pow_of_distinct_natPrime hp₁ hp₂ h12 f₁ f₂).pow_left.pow_right
    have hc13 : IsCoprime P₁ P₃ :=
      (isCoprime_pow_of_distinct_natPrime hp₁ hp₃ h13 f₁ f₃).pow_left.pow_right
    have hc23 : IsCoprime P₂ P₃ :=
      (isCoprime_pow_of_distinct_natPrime hp₂ hp₃ h23 f₂ f₃).pow_left.pow_right
    have hs₁ := prime_pow_sq_split_coprime hp₁ H.hcop_ab hP1_ab
    have hs₂ := prime_pow_sq_split_coprime hp₂ H.hcop_ab hP2_ab
    have hs₃ := prime_pow_sq_split_coprime hp₃ H.hcop_ab hP3_ab
    rcases hs₁ with h1a | h1b <;> rcases hs₂ with h2a | h2b <;> rcases hs₃ with h3a | h3b
    · exfalso
      apply hna
      rw [hM_sq]
      exact mul_dvd_of_isCoprime (IsCoprime.mul_left hc13 hc23)
        (mul_dvd_of_isCoprime hc12 h1a h2a) h3a
    · right; right; right
      have h12a : ((p₁ : ℤ) ^ f₁ * (p₂ : ℤ) ^ f₂) ^ 2 ∣ H.a₀ := by
        simpa [P₁, P₂, mul_pow] using mul_dvd_of_isCoprime hc12 h1a h2a
      have hf3_pos : 1 ≤ f₃ := by
        by_contra h0
        have hf3_0 : f₃ = 0 := by omega
        apply hna
        rw [hM_sq]
        have hP3_1 : P₃ = 1 := by dsimp [P₃]; rw [hf3_0]; norm_num
        rw [hP3_1, mul_one]
        exact mul_dvd_of_isCoprime hc12 h1a h2a
      exact ⟨H, f₁, f₂, f₃, hf₁, hf₂, hf3_pos, hf₃, hM_eq, Or.inl ⟨h12a, h3b⟩⟩
    · right; right; left
      have h13a : ((p₁ : ℤ) ^ f₁ * (p₃ : ℤ) ^ f₃) ^ 2 ∣ H.a₀ := by
        simpa [P₁, P₃, mul_pow] using mul_dvd_of_isCoprime hc13 h1a h3a
      have hf2_pos : 1 ≤ f₂ := by
        by_contra h0
        have hf2_0 : f₂ = 0 := by omega
        apply hna
        rw [hM_sq]
        have hP2_1 : P₂ = 1 := by dsimp [P₂]; rw [hf2_0]; norm_num
        have heq_p : P₁ * P₂ * P₃ = P₁ * P₃ := by rw [hP2_1]; ring
        rw [heq_p]
        exact mul_dvd_of_isCoprime hc13 h1a h3a
      exact ⟨H, f₁, f₃, f₂, hf₁, hf₃, hf2_pos, hf₂, by rw [hM_eq]; ring, Or.inl ⟨h13a, h2b⟩⟩
    · right; left
      have h23b : ((p₂ : ℤ) ^ f₂ * (p₃ : ℤ) ^ f₃) ^ 2 ∣ H.b₀ := by
        simpa [P₂, P₃, mul_pow] using mul_dvd_of_isCoprime hc23 h2b h3b
      have hf1_pos : 1 ≤ f₁ := by
        by_contra h0
        have hf1_0 : f₁ = 0 := by omega
        apply hnb
        rw [hM_sq]
        have hP1_1 : P₁ = 1 := by dsimp [P₁]; rw [hf1_0]; norm_num
        rw [hP1_1, one_mul]
        exact mul_dvd_of_isCoprime hc23 h2b h3b
      exact ⟨H, f₂, f₃, f₁, hf₂, hf₃, hf1_pos, hf₁, by rw [hM_eq]; ring, Or.inr ⟨h23b, h1a⟩⟩
    · right; left
      have h23a : ((p₂ : ℤ) ^ f₂ * (p₃ : ℤ) ^ f₃) ^ 2 ∣ H.a₀ := by
        simpa [P₂, P₃, mul_pow] using mul_dvd_of_isCoprime hc23 h2a h3a
      have hf1_pos : 1 ≤ f₁ := by
        by_contra h0
        have hf1_0 : f₁ = 0 := by omega
        apply hna
        rw [hM_sq]
        have hP1_1 : P₁ = 1 := by dsimp [P₁]; rw [hf1_0]; norm_num
        rw [hP1_1, one_mul]
        exact mul_dvd_of_isCoprime hc23 h2a h3a
      exact ⟨H, f₂, f₃, f₁, hf₂, hf₃, hf1_pos, hf₁, by rw [hM_eq]; ring, Or.inl ⟨h23a, h1b⟩⟩
    · right; right; left
      have h13b : ((p₁ : ℤ) ^ f₁ * (p₃ : ℤ) ^ f₃) ^ 2 ∣ H.b₀ := by
        simpa [P₁, P₃, mul_pow] using mul_dvd_of_isCoprime hc13 h1b h3b
      have hf2_pos : 1 ≤ f₂ := by
        by_contra h0
        have hf2_0 : f₂ = 0 := by omega
        apply hnb
        rw [hM_sq]
        have hP2_1 : P₂ = 1 := by dsimp [P₂]; rw [hf2_0]; norm_num
        have heq_p : P₁ * P₂ * P₃ = P₁ * P₃ := by rw [hP2_1]; ring
        rw [heq_p]
        exact mul_dvd_of_isCoprime hc13 h1b h3b
      exact ⟨H, f₁, f₃, f₂, hf₁, hf₃, hf2_pos, hf₂, by rw [hM_eq]; ring, Or.inr ⟨h13b, h2a⟩⟩
    · right; right; right
      have h12b : ((p₁ : ℤ) ^ f₁ * (p₂ : ℤ) ^ f₂) ^ 2 ∣ H.b₀ := by
        simpa [P₁, P₂, mul_pow] using mul_dvd_of_isCoprime hc12 h1b h2b
      have hf3_pos : 1 ≤ f₃ := by
        by_contra h0
        have hf3_0 : f₃ = 0 := by omega
        apply hnb
        rw [hM_sq]
        have hP3_1 : P₃ = 1 := by dsimp [P₃]; rw [hf3_0]; norm_num
        rw [hP3_1, mul_one]
        exact mul_dvd_of_isCoprime hc12 h1b h2b
      exact ⟨H, f₁, f₂, f₃, hf₁, hf₂, hf3_pos, hf₃, hM_eq, Or.inr ⟨h12b, h3a⟩⟩
    · exfalso
      apply hnb
      rw [hM_sq]
      exact mul_dvd_of_isCoprime (IsCoprime.mul_left hc13 hc23)
        (mul_dvd_of_isCoprime hc12 h1b h2b) h3b

/-- **Three-Sector Half-Sum Reduction for All Higher 2-Adic Parameters `k = 2^a * p^m * q^n`**:
For all distinct odd primes `p, q` and all `a ≥ 2`, `m, n ≥ 1`, every exceptional Dujella solution
`(x, y)` at `k = 2^a * p^m * q^n` either equals the explicit double-square solution
(`k = 2 * y^2 ∧ x = y * (k + 1)`) or lies in one of the three symmetric half-sum prime-isolation
sectors isolating `2`, `p`, or `q`. -/
theorem even_three_primes_halfsum_sector_classification {p q a m n : ℕ} {x y : ℤ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (ha : 2 ≤ a) (_hm : 1 ≤ m) (_hn : 1 ≤ n)
    (hexc : IsExceptionalDujellaSolution ((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n) x y) :
    let k₀ := (2 : ℤ) ^ (a - 1) * (p : ℤ) ^ m * (q : ℤ) ^ n
    ((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n = 2 * y ^ 2 ∧
      x = y * ((2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n + 1)) ∨
    InHalfSumIsolationSector k₀ p q 2 m n (a - 1) x y ∨
    InHalfSumIsolationSector k₀ 2 q p (a - 1) n m x y ∨
    InHalfSumIsolationSector k₀ 2 p q (a - 1) m n x y := by
  intro k₀
  have hk_eq : (2 : ℤ) ^ a * (p : ℤ) ^ m * (q : ℤ) ^ n = 2 * k₀ := by
    dsimp [k₀]
    rcases Nat.exists_eq_add_of_le ha with ⟨a', rfl⟩
    have hsub : 2 + a' - 1 = 1 + a' := by omega
    rw [hsub, show 2 + a' = (1 + a') + 1 by omega, pow_succ']
    ring
  have hk₀_ge2 : 2 ≤ k₀ := by
    dsimp [k₀]
    have h2 : 2 ≤ (2 : ℤ) ^ (a - 1) := by
      have ha1 : 1 ≤ a - 1 := by omega
      rcases Nat.exists_eq_add_of_le ha1 with ⟨c, hc⟩
      rw [hc, pow_add, pow_one]
      have : 1 ≤ (2 : ℤ) ^ c := one_le_pow₀ (by norm_num)
      linarith
    have hp1 : 1 ≤ (p : ℤ) ^ m := by
      have : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      exact one_le_pow₀ (by omega)
    have hq1 : 1 ≤ (q : ℤ) ^ n := by
      have : 2 ≤ (q : ℤ) := by exact_mod_cast hq.two_le
      exact one_le_pow₀ (by omega)
    have h2p : 2 ≤ (2 : ℤ) ^ (a - 1) * (p : ℤ) ^ m := by nlinarith
    nlinarith
  have hexc' : IsExceptionalDujellaSolution (2 * k₀) x y := hk_eq ▸ hexc
  have hclass := three_prime_halfsum_sector_classification
    Nat.prime_two hp hq (Ne.symm hp_odd) (Ne.symm hq_odd) hpq
    (by push_cast; exact hk₀_ge2) (by push_cast; exact hexc')
  dsimp only at hclass
  push_cast at hclass
  change (2 * k₀ = 2 * y ^ 2 ∧ x = y * (2 * k₀ + 1)) ∨
    InHalfSumIsolationSector k₀ p q 2 m n (a - 1) x y ∨
    InHalfSumIsolationSector k₀ 2 q p (a - 1) n m x y ∨
    InHalfSumIsolationSector k₀ 2 p q (a - 1) m n x y at hclass
  rw [← hk_eq] at hclass
  exact hclass

end TruthMines.DujellaPellianUnicity
