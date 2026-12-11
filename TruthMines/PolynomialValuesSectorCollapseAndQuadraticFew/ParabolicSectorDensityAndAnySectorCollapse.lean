import TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew.QuadraticReciprocityAndDiscriminantObstructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.Compact

/-!
# Parabolic Sector-Density Classification, `AnySector → SectorPacking` Collapse, and Higher-Degree Cone Barriers

Building on `QuadraticReciprocityAndDiscriminantObstructions.lean` (which forces total degree `2`,
half-integral representation `2 * f(x, y) = quadIntEval a b c d e f₀ x y`, and parabolic
discriminant `b² - 4 a c = 0` for any degree-`≤ 2` polynomial bijecting `sectorSet α` onto `ℕ`),
this module establishes three main advances on Alpöge's `PolynomialValues.lean`:

1. **Unconditional Degree-`≤ 2` `SectorPacking` & Exact Diophantine Slope Formula**
   (Lew–Rosenberg, *J. Number Theory* 10 (1978), Part I, proved here in pure kernel from scratch):
   Every polynomial `f` of total degree `≤ 2` bijecting `sectorSet α` (`0 < α`) onto `ℕ` has
   `f.totalDegree = 2`, `¬ Irrational α`, and satisfies the exact slope formula
   `α = (r₀ * p²) / (1 + r₀ * p * m)` for integers `r₀ ≥ 1`, `p ≥ 1`, `m ≥ 0` with `p.Coprime m`.

2. **Cross-Clause Collapse `AnySector.DegreeTwo → SectorPacking`**:
   Identifying `(ℤ × ℤ) ∩ sector 0 (arctan α)` with `sectorSet α` for all `0 < α` eliminates Clause
   (c) (`SectorPacking`) of `PolynomialValues.lean` unconditionally:
   `Sectors ↔ AnySector.DegreeTwo` and
   `PolynomialValuesStatement ↔ FewIfBelow ∧ AnySector.DegreeTwo`.

3. **All-Degree `d ≥ 3` Homogeneous Top-Part Cone Barrier**:
   For any polynomial `f` of total degree `d ≥ 3` bijecting `sectorSet α` (`0 < α`) onto `ℕ`, its
   degree-`d` homogeneous ray polynomial `topRayPoly f d θ` is non-negative on `[0, α]` and must
   vanish at least once inside `[0, α]`.
-/

set_option autoImplicit false

namespace TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew

open scoped Classical Finset BigOperators

/-! ## Section 1: Parabolic Factorization, Fiber Collisions, and Exact Rational Slope Formula -/

/-- Every integer triple `(a, b, c)` with `1 ≤ a` and `b ^ 2 - 4 * a * c = 0` factors uniquely as
`a = r₀ * p²`, `b = 2 * r₀ * p * q`, `c = r₀ * q²` with `1 ≤ r₀`, `1 ≤ p`, and
`p.Coprime q.natAbs`. -/
lemma parabolic_primitive_factorization {a b c : ℤ} (ha : 1 ≤ a)
    (hdisc : b ^ 2 - 4 * a * c = 0) :
    ∃ (r₀ p : ℕ) (q : ℤ), 1 ≤ r₀ ∧ 1 ≤ p ∧ p.Coprime q.natAbs ∧
      a = (r₀ : ℤ) * (p : ℤ) ^ 2 ∧
      b = 2 * (r₀ : ℤ) * (p : ℤ) * q ∧
      c = (r₀ : ℤ) * q ^ 2 := by
  let two_a : ℕ := (2 * a).natAbs
  have htwo_a_pos : 1 ≤ two_a := by dsimp [two_a]; omega
  let g₀ : ℕ := Nat.gcd two_a b.natAbs
  have hg₀_pos : 1 ≤ g₀ := Nat.gcd_pos_of_pos_left _ htwo_a_pos
  let p : ℕ := two_a / g₀
  have hp_pos : 1 ≤ p :=
    Nat.div_pos (Nat.le_of_dvd htwo_a_pos (Nat.gcd_dvd_left _ _)) hg₀_pos
  have h2a_eq : 2 * a = (g₀ : ℤ) * (p : ℤ) := by
    have hnat : g₀ * p = two_a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hcast : (two_a : ℤ) = 2 * a := by
      dsimp [two_a]; rw [← Int.abs_eq_natAbs, abs_of_pos (by omega)]
    rw [← hcast, ← hnat]; push_cast; rfl
  have hg₀_dvd_b : (g₀ : ℤ) ∣ b := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  let q : ℤ := b / (g₀ : ℤ)
  have hb_eq : b = (g₀ : ℤ) * q := (Int.mul_ediv_cancel' hg₀_dvd_b).symm
  have hcop_pq : p.Coprime q.natAbs := by
    have hq_abs : g₀ * q.natAbs = b.natAbs := by
      have := congrArg Int.natAbs hb_eq
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      exact this.symm
    have h1 := Nat.coprime_div_gcd_div_gcd hg₀_pos (m := two_a) (n := b.natAbs)
    have hdiv : b.natAbs / g₀ = q.natAbs := by
      rw [← hq_abs, Nat.mul_div_cancel_left _ hg₀_pos]
    rwa [hdiv] at h1
  have hrel : (g₀ : ℤ) * q ^ 2 = 2 * (p : ℤ) * c := by
    have h4ac : b ^ 2 = 2 * (2 * a) * c := by linarith
    rw [hb_eq, h2a_eq] at h4ac
    have hmul : (g₀ : ℤ) * ((g₀ : ℤ) * q ^ 2 - 2 * (p : ℤ) * c) = 0 := by linarith
    have hg₀_ne : (g₀ : ℤ) ≠ 0 := by omega
    linarith [(mul_eq_zero.mp hmul).resolve_left hg₀_ne]
  have hp_dvd_g₀ : p ∣ g₀ := by
    have hp_dvd_prod : p ∣ g₀ * q.natAbs ^ 2 := by
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq q, hrel]
      exact ⟨2 * c, by ring⟩
    exact (hcop_pq.pow_right 2).dvd_of_dvd_mul_right hp_dvd_prod
  let k₀ : ℕ := g₀ / p
  have hg₀_eq : p * k₀ = g₀ := Nat.mul_div_cancel' hp_dvd_g₀
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra hk0
    have h0 : k₀ = 0 := Nat.eq_zero_of_not_pos hk0
    rw [h0, mul_zero] at hg₀_eq; omega
  have h2a_k : 2 * a = (k₀ : ℤ) * (p : ℤ) ^ 2 := by
    rw [h2a_eq, ← hg₀_eq]; push_cast; ring
  have h2c_k : 2 * c = (k₀ : ℤ) * q ^ 2 := by
    have : (p : ℤ) * (2 * c - (k₀ : ℤ) * q ^ 2) = 0 := by
      have hr := hrel
      rw [← hg₀_eq] at hr
      push_cast at hr
      linarith
    have hp_ne : (p : ℤ) ≠ 0 := by omega
    linarith [(mul_eq_zero.mp this).resolve_left hp_ne]
  have hk₀_even : Even k₀ := by
    rw [← Nat.not_odd_iff_even]
    intro hodd
    have h2_cop_k : (2 : ℕ).Coprime k₀ := Nat.coprime_two_left.mpr hodd
    have h2_dvd_kp : 2 ∣ k₀ * p ^ 2 := by
      apply Int.natCast_dvd_natCast.mp
      push_cast; rw [← h2a_k]; exact ⟨a, rfl⟩
    have h2_dvd_p2 : 2 ∣ p ^ 2 := h2_cop_k.dvd_of_dvd_mul_left h2_dvd_kp
    have h2_dvd_p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2_dvd_p2
    have h2_dvd_kq : 2 ∣ k₀ * q.natAbs ^ 2 := by
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq q, ← h2c_k]
      exact ⟨c, rfl⟩
    have h2_dvd_q2 : 2 ∣ q.natAbs ^ 2 := h2_cop_k.dvd_of_dvd_mul_left h2_dvd_kq
    have h2_dvd_q : 2 ∣ q.natAbs := Nat.prime_two.dvd_of_dvd_pow h2_dvd_q2
    have h2_dvd_gcd : 2 ∣ Nat.gcd p q.natAbs := Nat.dvd_gcd h2_dvd_p h2_dvd_q
    rw [hcop_pq.gcd_eq_one] at h2_dvd_gcd
    omega
  obtain ⟨r₀, hr₀_add⟩ := hk₀_even
  have hk₀_2r : k₀ = 2 * r₀ := by omega
  have hr₀_pos : 1 ≤ r₀ := by omega
  refine ⟨r₀, p, q, hr₀_pos, hp_pos, hcop_pq, ?_, ?_, ?_⟩
  · rw [hk₀_2r] at h2a_k; push_cast at h2a_k; linarith
  · rw [hb_eq, ← hg₀_eq, hk₀_2r]; push_cast; ring
  · rw [hk₀_2r] at h2c_k; push_cast at h2c_k; linarith

/-- Any quadratic `f` with `2 * f(x, y) = quadIntEval a b c d e f₀ x y`, `(a, b, c) ≠ (0, 0, 0)`,
and `b² - 4 a c = 0` that bijects `sectorSet α` (`0 < α`) onto `ℕ` must satisfy `1 ≤ a`. -/
lemma parabolic_sector_pos_lead_x {α : ℝ} (hα : 0 < α)
    {f : MvPolynomial (Fin 2) ℝ} (a b c d e f₀ : ℤ)
    (hnz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hdisc : b ^ 2 - 4 * a * c = 0)
    (hfeval : ∀ x y : ℤ, 2 * MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f =
      (quadIntEval a b c d e f₀ x y : ℝ))
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      (sectorSet α) (Set.range (Nat.cast : ℕ → ℝ))) :
    1 ≤ a := by
  have hx_nonneg : ∀ x : ℕ, 0 ≤ quadIntEval a b c d e f₀ (x : ℤ) 0 := by
    intro x
    have hx_sec : (x, (0 : ℕ)) ∈ sectorSet α := by
      show ((0 : ℕ) : ℝ) ≤ α * (x : ℝ); norm_num; exact mul_nonneg hα.le (Nat.cast_nonneg x)
    obtain ⟨n, hn⟩ := hbij.mapsTo hx_sec
    have hr := hfeval (x : ℤ) 0
    simp only [Int.cast_natCast, Int.cast_zero] at hr
    dsimp only at hn
    simp only [Nat.cast_zero] at hn
    rw [← hn] at hr
    have hq : quadIntEval a b c d e f₀ (x : ℤ) 0 = 2 * (n : ℤ) := by exact_mod_cast hr.symm
    omega
  by_cases ha_neg : a < 0
  · exfalso
    let X : ℕ := d.natAbs + f₀.natAbs + 2
    have hnn := hx_nonneg X
    unfold quadIntEval at hnn
    have hd_le : d * (X : ℤ) ≤ (d.natAbs : ℤ) * (X : ℤ) := by
      have : d ≤ (d.natAbs : ℤ) := by
        have := (abs_le.mp (le_rfl : |d| ≤ |d|)).2; rwa [Int.abs_eq_natAbs] at this
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hf_le : f₀ ≤ (f₀.natAbs : ℤ) := by
      have := (abs_le.mp (le_rfl : |f₀| ≤ |f₀|)).2; rwa [Int.abs_eq_natAbs] at this
    have ha_le : a * (X : ℤ) ^ 2 ≤ -((X : ℤ) ^ 2) := by
      have : a ≤ -1 := by omega
      nlinarith
    have hX_cast : (X : ℤ) = (d.natAbs : ℤ) + (f₀.natAbs : ℤ) + 2 := by
      change ((d.natAbs + f₀.natAbs + 2 : ℕ) : ℤ) = _; push_cast; rfl
    nlinarith [show (0 : ℤ) ≤ (d.natAbs : ℤ) by positivity,
      show (0 : ℤ) ≤ (f₀.natAbs : ℤ) by positivity]
  · by_cases ha0 : a = 0
    · exfalso
      have hb0 : b = 0 := by
        have : b ^ 2 = 0 := by rw [ha0] at hdisc; linarith
        exact sq_eq_zero_iff.mp this
      have hc_ne : c ≠ 0 := by
        rcases hnz with h | h | h
        · exact False.elim (h ha0)
        · exact False.elim (h hb0)
        · exact h
      by_cases hd0 : d = 0
      · have h10 : ((1 : ℕ), (0 : ℕ)) ∈ sectorSet α := by
          show ((0 : ℕ) : ℝ) ≤ α * ((1 : ℕ) : ℝ); simp [hα.le]
        have h20 : ((2 : ℕ), (0 : ℕ)) ∈ sectorSet α := by
          show ((0 : ℕ) : ℝ) ≤ α * ((2 : ℕ) : ℝ); norm_num; linarith
        have hf_eq : MvPolynomial.eval ![((1 : ℕ) : ℝ), ((0 : ℕ) : ℝ)] f =
            MvPolynomial.eval ![((2 : ℕ) : ℝ), ((0 : ℕ) : ℝ)] f := by
          have hr1 := hfeval 1 0
          have hr2 := hfeval 2 0
          unfold quadIntEval at hr1 hr2
          rw [ha0, hb0, hd0] at hr1 hr2
          norm_num at hr1 hr2
          simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
          linarith
        have hinj := hbij.injOn h10 h20 hf_eq
        exact absurd (congrArg Prod.fst hinj) (by decide)
      · rcases lt_or_gt_of_ne hd0 with hd_neg | hd_pos
        · let X : ℕ := f₀.natAbs + 1
          have hnn := hx_nonneg X
          unfold quadIntEval at hnn
          rw [ha0, hb0] at hnn
          have hf_le : f₀ ≤ (f₀.natAbs : ℤ) := by
            have := (abs_le.mp (le_rfl : |f₀| ≤ |f₀|)).2; rwa [Int.abs_eq_natAbs] at this
          have hX_cast : (X : ℤ) = (f₀.natAbs : ℤ) + 1 := by
            change ((f₀.natAbs + 1 : ℕ) : ℤ) = _; push_cast; rfl
          nlinarith
        · -- d ≥ 1: horizontal fibers y₁ = 0 and y₂ = d collide in sectorSet α
          let y₂ : ℕ := d.toNat
          have hy₂_cast : (y₂ : ℤ) = d := Int.toNat_of_nonneg hd_pos.le
          have hy₂_pos : 1 ≤ y₂ := by omega
          let M : ℤ := c * d + e
          obtain ⟨x₂, hx₂_eq⟩ : ∃ n : ℕ, n =
            Nat.ceil ((y₂ : ℝ) / α) + M.natAbs + 1 := ⟨_, rfl⟩
          have hx₂_sec : (x₂, y₂) ∈ sectorSet α := by
            show (y₂ : ℝ) ≤ α * (x₂ : ℝ)
            have hlt : (y₂ : ℝ) / α ≤ (x₂ : ℝ) := by
              have h1 : (y₂ : ℝ) / α ≤ (Nat.ceil ((y₂ : ℝ) / α) : ℝ) := Nat.le_ceil _
              have h2 : Nat.ceil ((y₂ : ℝ) / α) ≤ x₂ := by rw [hx₂_eq]; omega
              exact h1.trans (by exact_mod_cast h2)
            have := mul_le_mul_of_nonneg_left hlt hα.le
            rwa [mul_div_cancel₀ _ hα.ne'] at this
          have hx₁_nonneg : 0 ≤ (x₂ : ℤ) + M := by
            have hM_ge : -(M.natAbs : ℤ) ≤ M := by
              have := (abs_le.mp (le_rfl : |M| ≤ |M|)).1; rwa [Int.abs_eq_natAbs] at this
            have hx₂_ge : M.natAbs < x₂ := by rw [hx₂_eq]; omega
            have hx₂_gez : (M.natAbs : ℤ) < (x₂ : ℤ) := by exact_mod_cast hx₂_ge
            linarith
          let x₁ : ℕ := ((x₂ : ℤ) + M).toNat
          have hx₁_cast : (x₁ : ℤ) = (x₂ : ℤ) + M := Int.toNat_of_nonneg hx₁_nonneg
          have hx₁_sec : (x₁, (0 : ℕ)) ∈ sectorSet α := by
            show ((0 : ℕ) : ℝ) ≤ α * (x₁ : ℝ)
            norm_num; exact mul_nonneg hα.le (Nat.cast_nonneg x₁)
          have hq_eq : quadIntEval a b c d e f₀ (x₁ : ℤ) 0 =
              quadIntEval a b c d e f₀ (x₂ : ℤ) (y₂ : ℤ) := by
            unfold quadIntEval
            rw [ha0, hb0, hy₂_cast, hx₁_cast]
            dsimp [M]; ring
          have hf_eq : MvPolynomial.eval ![(x₁ : ℝ), ((0 : ℕ) : ℝ)] f =
              MvPolynomial.eval ![(x₂ : ℝ), (y₂ : ℝ)] f := by
            have hr1 := hfeval (x₁ : ℤ) 0
            have hr2 := hfeval (x₂ : ℤ) (y₂ : ℤ)
            simp only [Int.cast_natCast, Int.cast_zero] at hr1 hr2
            have : (quadIntEval a b c d e f₀ (x₁ : ℤ) 0 : ℝ) =
                (quadIntEval a b c d e f₀ (x₂ : ℤ) (y₂ : ℤ) : ℝ) := by exact_mod_cast hq_eq
            simp only [Nat.cast_zero]
            linarith
          have hinj := hbij.injOn hx₁_sec hx₂_sec hf_eq
          have : (0 : ℕ) = y₂ := congrArg Prod.snd hinj
          omega
    · omega

/-- For a parabolic polynomial `2 * f(x, y) = r₀ (p x + q y)² + d x + e y + f₀` (`1 ≤ r₀, 1 ≤ p`)
bijecting `sectorSet α` (`0 < α`) onto `ℕ`, the fiber slope satisfies `0 < (p : ℝ) + (q : ℝ) * α`
(the kernel ray `(-q, p)` cannot lie inside the closed sector `0 ≤ y ≤ α x`). -/
lemma parabolic_sector_pos_ray_slope {α : ℝ} (hα : 0 < α)
    {f : MvPolynomial (Fin 2) ℝ} {r₀ p : ℕ} {q d e f₀ : ℤ}
    (hp : 1 ≤ p)
    (hfeval : ∀ x y : ℤ, 2 * MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f =
      (((r₀ : ℤ) * ((p : ℤ) * x + q * y) ^ 2 + d * x + e * y + f₀ : ℤ) : ℝ))
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      (sectorSet α) (Set.range (Nat.cast : ℕ → ℝ))) :
    0 < (p : ℝ) + (q : ℝ) * α := by
  by_contra hle
  push Not at hle
  have hq_neg : q < 0 := by
    by_contra hq_nn
    push Not at hq_nn
    have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h2 : (0 : ℝ) ≤ (q : ℝ) * α := mul_nonneg (by exact_mod_cast hq_nn) hα.le
    linarith
  let m : ℕ := (-q).toNat
  have hm_cast : (m : ℤ) = -q := Int.toNat_of_nonneg (by omega)
  have hm_pos : 1 ≤ m := by omega
  have hv_sec : (p : ℝ) ≤ α * (m : ℝ) := by
    have hmr : (m : ℝ) = -(q : ℝ) := by exact_mod_cast hm_cast
    rw [hmr]; linarith
  let W : ℤ := (p : ℤ) * e - q * d
  by_cases hW0 : W = 0
  · -- Points (0, 0) and (m, p) in sectorSet α collide
    have hz0 : ((0 : ℕ), (0 : ℕ)) ∈ sectorSet α := by
      show ((0 : ℕ) : ℝ) ≤ α * ((0 : ℕ) : ℝ); simp
    have hz1 : (m, p) ∈ sectorSet α := hv_sec
    have hf_eq : MvPolynomial.eval ![((0 : ℕ) : ℝ), ((0 : ℕ) : ℝ)] f =
        MvPolynomial.eval ![(m : ℝ), (p : ℝ)] f := by
      have hr0 := hfeval 0 0
      have hr1 := hfeval (m : ℤ) (p : ℤ)
      simp only [Int.cast_zero, Int.cast_natCast] at hr0 hr1
      have hq_eq : (r₀ : ℤ) * ((p : ℤ) * 0 + q * 0) ^ 2 + d * 0 + e * 0 + f₀ =
          (r₀ : ℤ) * ((p : ℤ) * (m : ℤ) + q * (p : ℤ)) ^ 2 + d * (m : ℤ) + e * (p : ℤ) + f₀ := by
        rw [hm_cast]
        have hW : (p : ℤ) * e - q * d = 0 := hW0
        linear_combination -hW
      have : (((r₀ : ℤ) * ((p : ℤ) * 0 + q * 0) ^ 2 + d * 0 + e * 0 + f₀ : ℤ) : ℝ) =
          (((r₀ : ℤ) * ((p : ℤ) * (m : ℤ) + q * (p : ℤ)) ^ 2 + d * (m : ℤ) + e * (p : ℤ) + f₀ : ℤ) : ℝ) := by
        exact_mod_cast hq_eq
      simp only [Nat.cast_zero]
      linarith
    have hinj := hbij.injOn hz0 hz1 hf_eq
    have : 0 = p := congrArg Prod.snd hinj
    omega
  · rcases lt_or_gt_of_ne hW0 with hW_neg | hW_pos
    · -- Along k • (m, p) ∈ sectorSet α, 2 * f(k m, k p) = k W + f₀ < 0 for large k
      let k : ℕ := f₀.natAbs + 1
      have hsec : (k * m, k * p) ∈ sectorSet α := by
        show ((k * p : ℕ) : ℝ) ≤ α * ((k * m : ℕ) : ℝ)
        push_cast
        calc
          (k : ℝ) * (p : ℝ) ≤ (k : ℝ) * (α * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hv_sec (Nat.cast_nonneg k)
          _ = α * ((k : ℝ) * (m : ℝ)) := by ring
      obtain ⟨n, hn⟩ := hbij.mapsTo hsec
      have hr := hfeval ((k * m : ℕ) : ℤ) ((k * p : ℕ) : ℤ)
      simp only [Int.cast_natCast] at hr
      dsimp only at hn
      rw [← hn] at hr
      have hval : (r₀ : ℤ) * ((p : ℤ) * ((k * m : ℕ) : ℤ) + q * ((k * p : ℕ) : ℤ)) ^ 2 +
          d * ((k * m : ℕ) : ℤ) + e * ((k * p : ℕ) : ℤ) + f₀ = 2 * (n : ℤ) := by
        exact_mod_cast hr.symm
      have hsimp : (r₀ : ℤ) * ((p : ℤ) * ((k * m : ℕ) : ℤ) + q * ((k * p : ℕ) : ℤ)) ^ 2 +
          d * ((k * m : ℕ) : ℤ) + e * ((k * p : ℕ) : ℤ) + f₀ = (k : ℤ) * W + f₀ := by
        push_cast; rw [hm_cast]; dsimp [W]; ring
      rw [hsimp] at hval
      have hf_le : f₀ ≤ (f₀.natAbs : ℤ) := by
        have := (abs_le.mp (le_rfl : |f₀| ≤ |f₀|)).2; rwa [Int.abs_eq_natAbs] at this
      have hk_cast : (k : ℤ) = (f₀.natAbs : ℤ) + 1 := by
        change ((f₀.natAbs + 1 : ℕ) : ℤ) = _; push_cast; rfl
      nlinarith
    · -- W ≥ 1: collide line p x + q y = 0 with line p x + q y = W * p
      let w_nat : ℕ := W.toNat
      have hw_cast : (w_nat : ℤ) = W := Int.toNat_of_nonneg hW_pos.le
      let M : ℤ := (r₀ : ℤ) * W * (p : ℤ) ^ 2 + d
      let k₂ : ℕ := M.natAbs + 1
      have hk₁_nn : 0 ≤ M + (k₂ : ℤ) := by
        have hM_ge : -(M.natAbs : ℤ) ≤ M := by
          have := (abs_le.mp (le_rfl : |M| ≤ |M|)).1; rwa [Int.abs_eq_natAbs] at this
        have hk₂_c : (k₂ : ℤ) = (M.natAbs : ℤ) + 1 := by
          change ((M.natAbs + 1 : ℕ) : ℤ) = _; push_cast; rfl
        linarith
      let k₁ : ℕ := (M + (k₂ : ℤ)).toNat
      have hk₁_cast : (k₁ : ℤ) = M + (k₂ : ℤ) := Int.toNat_of_nonneg hk₁_nn
      let z₁ : ℕ × ℕ := (k₁ * m, k₁ * p)
      let z₂ : ℕ × ℕ := (w_nat + k₂ * m, k₂ * p)
      have hz₁_sec : z₁ ∈ sectorSet α := by
        show ((k₁ * p : ℕ) : ℝ) ≤ α * ((k₁ * m : ℕ) : ℝ)
        push_cast
        calc
          (k₁ : ℝ) * (p : ℝ) ≤ (k₁ : ℝ) * (α * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hv_sec (Nat.cast_nonneg k₁)
          _ = α * ((k₁ : ℝ) * (m : ℝ)) := by ring
      have hz₂_sec : z₂ ∈ sectorSet α := by
        show ((k₂ * p : ℕ) : ℝ) ≤ α * ((w_nat + k₂ * m : ℕ) : ℝ)
        push_cast
        have hw_nn : (0 : ℝ) ≤ α * (w_nat : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg w_nat)
        have hk_le : (k₂ : ℝ) * (p : ℝ) ≤ (k₂ : ℝ) * (α * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hv_sec (Nat.cast_nonneg k₂)
        linarith
      have hne : z₁ ≠ z₂ := by
        intro hEq
        have h1 : (z₁.1 : ℤ) = (z₂.1 : ℤ) := by rw [hEq]
        have h2 : (z₁.2 : ℤ) = (z₂.2 : ℤ) := by rw [hEq]
        have hL : (p : ℤ) * (z₁.1 : ℤ) + q * (z₁.2 : ℤ) =
            (p : ℤ) * (z₂.1 : ℤ) + q * (z₂.2 : ℤ) := by rw [h1, h2]
        have hL1 : (p : ℤ) * (z₁.1 : ℤ) + q * (z₁.2 : ℤ) = 0 := by
          change (p : ℤ) * ((k₁ * m : ℕ) : ℤ) + q * ((k₁ * p : ℕ) : ℤ) = 0
          push_cast; rw [hm_cast]; ring
        have hL2 : (p : ℤ) * (z₂.1 : ℤ) + q * (z₂.2 : ℤ) = (p : ℤ) * W := by
          change (p : ℤ) * ((w_nat + k₂ * m : ℕ) : ℤ) + q * ((k₂ * p : ℕ) : ℤ) = (p : ℤ) * W
          push_cast; rw [hm_cast, hw_cast]; ring
        rw [hL1, hL2] at hL
        have hp_pos_z : (0 : ℤ) < (p : ℤ) := by omega
        nlinarith
      have hf_eq : MvPolynomial.eval ![(z₁.1 : ℝ), (z₁.2 : ℝ)] f =
          MvPolynomial.eval ![(z₂.1 : ℝ), (z₂.2 : ℝ)] f := by
        have hr1 := hfeval (z₁.1 : ℤ) (z₁.2 : ℤ)
        have hr2 := hfeval (z₂.1 : ℤ) (z₂.2 : ℤ)
        simp only [Int.cast_natCast] at hr1 hr2
        have hq_eq : (r₀ : ℤ) * ((p : ℤ) * (z₁.1 : ℤ) + q * (z₁.2 : ℤ)) ^ 2 +
              d * (z₁.1 : ℤ) + e * (z₁.2 : ℤ) + f₀ =
            (r₀ : ℤ) * ((p : ℤ) * (z₂.1 : ℤ) + q * (z₂.2 : ℤ)) ^ 2 +
              d * (z₂.1 : ℤ) + e * (z₂.2 : ℤ) + f₀ := by
          change (r₀ : ℤ) * ((p : ℤ) * ((k₁ * m : ℕ) : ℤ) + q * ((k₁ * p : ℕ) : ℤ)) ^ 2 +
              d * ((k₁ * m : ℕ) : ℤ) + e * ((k₁ * p : ℕ) : ℤ) + f₀ =
            (r₀ : ℤ) * ((p : ℤ) * ((w_nat + k₂ * m : ℕ) : ℤ) + q * ((k₂ * p : ℕ) : ℤ)) ^ 2 +
              d * ((w_nat + k₂ * m : ℕ) : ℤ) + e * ((k₂ * p : ℕ) : ℤ) + f₀
          push_cast
          rw [hm_cast, hw_cast, hk₁_cast]
          dsimp [M, W]; ring
        have : (((r₀ : ℤ) * ((p : ℤ) * (z₁.1 : ℤ) + q * (z₁.2 : ℤ)) ^ 2 +
              d * (z₁.1 : ℤ) + e * (z₁.2 : ℤ) + f₀ : ℤ) : ℝ) =
            (((r₀ : ℤ) * ((p : ℤ) * (z₂.1 : ℤ) + q * (z₂.2 : ℤ)) ^ 2 +
              d * (z₂.1 : ℤ) + e * (z₂.2 : ℤ) + f₀ : ℤ) : ℝ) := by exact_mod_cast hq_eq
        linarith
      exact hne (hbij.injOn hz₁_sec hz₂_sec hf_eq)

/-- Finite triangular slice `{z ∈ sectorSet α | p z.1 + q z.2 ≤ K}` indexed row-by-row over `y`. -/
noncomputable def parabolicSliceFinset (α : ℝ) (p : ℕ) (q : ℤ) (K : ℕ) : Finset (ℕ × ℕ) :=
  let H : ℕ := Nat.floor ((α * (K : ℝ)) / ((p : ℝ) + (q : ℝ) * α))
  (Finset.range (H + 1)).biUnion fun y =>
    (Finset.Icc (Nat.ceil ((y : ℝ) / α))
      (Nat.floor (((K : ℝ) - (q : ℝ) * (y : ℝ)) / (p : ℝ)))).map
      ⟨fun x => (x, y), fun _ _ h => (Prod.mk.inj h).1⟩

lemma mem_parabolicSliceFinset_iff {α : ℝ} (hα : 0 < α) {p : ℕ} (hp : 1 ≤ p) {q : ℤ}
    (hδ : 0 < (p : ℝ) + (q : ℝ) * α) (K : ℕ) (z : ℕ × ℕ) :
    z ∈ parabolicSliceFinset α p q K ↔
      z ∈ sectorSet α ∧ (p : ℤ) * (z.1 : ℤ) + q * (z.2 : ℤ) ≤ (K : ℤ) := by
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let δ : ℝ := (p : ℝ) + (q : ℝ) * α
  let H : ℕ := Nat.floor ((α * (K : ℝ)) / δ)
  have hrow_bounds : ∀ y : ℕ, y ≤ H →
      0 ≤ (y : ℝ) / α ∧ (y : ℝ) / α ≤ ((K : ℝ) - (q : ℝ) * (y : ℝ)) / (p : ℝ) := by
    intro y hy
    have h1 : 0 ≤ (y : ℝ) / α := div_nonneg (Nat.cast_nonneg y) hα.le
    have hH_nn : 0 ≤ (α * (K : ℝ)) / δ := div_nonneg (by positivity) hδ.le
    have hy_r : (y : ℝ) ≤ (α * (K : ℝ)) / δ :=
      (show (y : ℝ) ≤ (H : ℝ) by exact_mod_cast hy).trans (Nat.floor_le hH_nn)
    have hδy : δ * (y : ℝ) ≤ α * (K : ℝ) := by
      have := (le_div_iff₀ hδ).mp hy_r
      linarith
    have hpy : (p : ℝ) * (y : ℝ) ≤ α * ((K : ℝ) - (q : ℝ) * (y : ℝ)) := by
      dsimp [δ] at hδy; linarith
    refine ⟨h1, ?_⟩
    rw [div_le_div_iff₀ hα hp_r]
    linarith
  constructor
  · intro hmem
    unfold parabolicSliceFinset at hmem
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_Icc] at hmem
    obtain ⟨y, hy_lt, x, ⟨hx_lo, hx_hi⟩, hzx⟩ := hmem
    have hy_le : y ≤ H := Nat.lt_succ_iff.mp hy_lt
    obtain ⟨hA_nn, hAB⟩ := hrow_bounds y hy_le
    have hB_nn : 0 ≤ ((K : ℝ) - (q : ℝ) * (y : ℝ)) / (p : ℝ) := hA_nn.trans hAB
    have hx_ge : (y : ℝ) / α ≤ (x : ℝ) := Nat.ceil_le.mp hx_lo
    have hx_le : (x : ℝ) ≤ ((K : ℝ) - (q : ℝ) * (y : ℝ)) / (p : ℝ) :=
      (Nat.le_floor_iff hB_nn).mp hx_hi
    rw [← hzx]
    refine ⟨?_, ?_⟩
    · show (y : ℝ) ≤ α * (x : ℝ)
      have := (div_le_iff₀ hα).mp hx_ge
      linarith
    · have hlin_r : (p : ℝ) * (x : ℝ) + (q : ℝ) * (y : ℝ) ≤ (K : ℝ) := by
        have := (le_div_iff₀ hp_r).mp hx_le
        linarith
      exact_mod_cast hlin_r
  · rintro ⟨hz_sec, hz_lin⟩
    have hy_sec : (z.2 : ℝ) ≤ α * (z.1 : ℝ) := hz_sec
    have hz_lin_r : (p : ℝ) * (z.1 : ℝ) + (q : ℝ) * (z.2 : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast hz_lin
    have h1 : (p : ℝ) * (z.2 : ℝ) ≤ (p : ℝ) * (α * (z.1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hy_sec hp_r.le
    have h2 : α * ((p : ℝ) * (z.1 : ℝ) + (q : ℝ) * (z.2 : ℝ)) ≤ α * (K : ℝ) :=
      mul_le_mul_of_nonneg_left hz_lin_r hα.le
    have hδy : δ * (z.2 : ℝ) ≤ α * (K : ℝ) := by dsimp [δ]; linarith
    have hy_div : (z.2 : ℝ) ≤ (α * (K : ℝ)) / δ :=
      (le_div_iff₀ hδ).mpr (by linarith)
    have hH_nn : 0 ≤ (α * (K : ℝ)) / δ := div_nonneg (by positivity) hδ.le
    have hy_le : z.2 ≤ H := (Nat.le_floor_iff hH_nn).mpr hy_div
    obtain ⟨hA_nn, hAB⟩ := hrow_bounds z.2 hy_le
    have hB_nn : 0 ≤ ((K : ℝ) - (q : ℝ) * (z.2 : ℝ)) / (p : ℝ) := hA_nn.trans hAB
    unfold parabolicSliceFinset
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Finset.mem_Icc]
    refine ⟨z.2, Nat.lt_succ_of_le hy_le, z.1, ⟨?_, ?_⟩, Prod.eta z⟩
    · exact Nat.ceil_le.mpr ((div_le_iff₀ hα).mpr (by linarith))
    · exact (Nat.le_floor_iff hB_nn).mpr ((le_div_iff₀ hp_r).mpr (by linarith))

lemma two_mul_sum_range_cast (N : ℕ) :
    2 * (∑ y ∈ Finset.range (N + 1), (y : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

lemma card_Icc_ceil_floor_approx {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    |(↑((Finset.Icc (Nat.ceil A) (Nat.floor B)).card) : ℝ) - (B - A)| ≤ 1 := by
  have hB : 0 ≤ B := hA.trans hAB
  let a := Nat.ceil A
  let b := Nat.floor B
  have ha_ge : A ≤ (a : ℝ) := Nat.le_ceil A
  have ha_lt : (a : ℝ) < A + 1 := Nat.ceil_lt_add_one hA
  have hb_le : (b : ℝ) ≤ B := Nat.floor_le hB
  have hb_gt : B - 1 < (b : ℝ) := Nat.sub_one_lt_floor B
  have hab_lt : (a : ℝ) < (b : ℝ) + 2 := by linarith
  have hab_nat : a ≤ b + 1 := by
    have : a < b + 2 := by exact_mod_cast hab_lt
    omega
  have hcard : (Finset.Icc a b).card = b + 1 - a := Nat.card_Icc a b
  rw [show (Finset.Icc (Nat.ceil A) (Nat.floor B)).card = b + 1 - a from hcard]
  rw [Nat.cast_sub hab_nat]
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- Geometric lattice-point asymptotic for `parabolicSliceFinset α p q K`:
`|(card : ℝ) - (α / (2 p (p + q α))) K²| ≤ C₁ K + C₀`. -/
lemma parabolicSliceFinset_card_approx {α : ℝ} (hα : 0 < α) {p : ℕ} (hp : 1 ≤ p) {q : ℤ}
    (hδ : 0 < (p : ℝ) + (q : ℝ) * α) :
    ∃ C₁ C₀ : ℝ, ∀ K : ℕ,
      |((parabolicSliceFinset α p q K).card : ℝ) -
        (α / (2 * (p : ℝ) * ((p : ℝ) + (q : ℝ) * α))) * (K : ℝ) ^ 2| ≤
        C₁ * (K : ℝ) + C₀ := by
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let δ : ℝ := (p : ℝ) + (q : ℝ) * α
  refine ⟨2 + α / δ, 2 + δ / α, fun K => ?_⟩
  let H_real : ℝ := (α * (K : ℝ)) / δ
  have hH_nn : 0 ≤ H_real := div_nonneg (by positivity) hδ.le
  let H : ℕ := Nat.floor H_real
  have hH_le : (H : ℝ) ≤ H_real := Nat.floor_le hH_nn
  have hH_gt : H_real - 1 < (H : ℝ) := Nat.sub_one_lt_floor H_real
  let rowSet : ℕ → Finset (ℕ × ℕ) := fun y =>
    (Finset.Icc (Nat.ceil ((y : ℝ) / α))
      (Nat.floor (((K : ℝ) - (q : ℝ) * (y : ℝ)) / (p : ℝ)))).map
      ⟨fun x => (x, y), fun _ _ h => (Prod.mk.inj h).1⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (H + 1)) : Set ℕ) rowSet := by
    intro y₁ _ y₂ _ hne
    change Disjoint (rowSet y₁) (rowSet y₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [rowSet, Finset.mem_map] at hz₁ hz₂
    obtain ⟨x₁, _, rfl⟩ := hz₁
    obtain ⟨x₂, _, hEq⟩ := hz₂
    exact hne (Prod.mk.inj hEq).2.symm
  have hcard_eq : (parabolicSliceFinset α p q K).card =
      ∑ y ∈ Finset.range (H + 1), (rowSet y).card := by
    unfold parabolicSliceFinset
    exact Finset.card_biUnion hdisj
  let len : ℕ → ℝ := fun y => ((K : ℝ) - (q : ℝ) * (y : ℝ)) / (p : ℝ) - (y : ℝ) / α
  have hrow_err : ∀ y ∈ Finset.range (H + 1), |((rowSet y).card : ℝ) - len y| ≤ 1 := by
    intro y hy
    have hy_le : y ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
    have hA_nn : 0 ≤ (y : ℝ) / α := div_nonneg (Nat.cast_nonneg y) hα.le
    have hy_r : (y : ℝ) ≤ H_real := (show (y : ℝ) ≤ (H : ℝ) by exact_mod_cast hy_le).trans hH_le
    have hδy : δ * (y : ℝ) ≤ α * (K : ℝ) := by
      have := (le_div_iff₀ hδ).mp hy_r; linarith
    have hAB : (y : ℝ) / α ≤ ((K : ℝ) - (q : ℝ) * (y : ℝ)) / (p : ℝ) := by
      rw [div_le_div_iff₀ hα hp_r]; dsimp [δ] at hδy; linarith
    simp only [rowSet, Finset.card_map]
    exact card_Icc_ceil_floor_approx hA_nn hAB
  have hsum_err : |((parabolicSliceFinset α p q K).card : ℝ) -
      ∑ y ∈ Finset.range (H + 1), len y| ≤ (H : ℝ) + 1 := by
    rw [hcard_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc
      |∑ y ∈ Finset.range (H + 1), (((rowSet y).card : ℝ) - len y)|
        ≤ ∑ y ∈ Finset.range (H + 1), |((rowSet y).card : ℝ) - len y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ Finset.range (H + 1), (1 : ℝ) := Finset.sum_le_sum hrow_err
      _ = (H : ℝ) + 1 := by simp [Finset.sum_const, Finset.card_range]
  have hsum_len : ∑ y ∈ Finset.range (H + 1), len y =
      ((H : ℝ) + 1) * ((K : ℝ) / (p : ℝ)) -
        (δ / (2 * (p : ℝ) * α)) * ((H : ℝ) * ((H : ℝ) + 1)) := by
    have hlen_rw : ∀ y : ℕ, len y = (K : ℝ) / (p : ℝ) - (δ / ((p : ℝ) * α)) * (y : ℝ) := by
      intro y; dsimp [len, δ]; field_simp [hp_r.ne', hα.ne']; ring
    simp_rw [hlen_rw]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    push_cast
    have hg := two_mul_sum_range_cast H
    have hsum_y : ∑ x ∈ Finset.range (H + 1), (x : ℝ) = (H : ℝ) * ((H : ℝ) + 1) / 2 := by
      linarith
    rw [hsum_y]
    ring
  let θ : ℝ := H_real - (H : ℝ)
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ_le : θ ≤ 1 := by dsimp [θ]; linarith
  have hH_sub : (H : ℝ) = H_real - θ := by dsimp [θ]; ring
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hclean_diff : (∑ y ∈ Finset.range (H + 1), len y) -
      (α / (2 * (p : ℝ) * δ)) * (K : ℝ) ^ 2 =
      (K : ℝ) / (2 * (p : ℝ)) + ((1 - θ) * θ * δ) / (2 * (p : ℝ) * α) := by
    rw [hsum_len, hH_sub]
    change (((α * (K : ℝ)) / δ - θ) + 1) * ((K : ℝ) / (p : ℝ)) -
        (δ / (2 * (p : ℝ) * α)) * (((α * (K : ℝ)) / δ - θ) * (((α * (K : ℝ)) / δ - θ) + 1)) -
        (α / (2 * (p : ℝ) * δ)) * (K : ℝ) ^ 2 =
      (K : ℝ) / (2 * (p : ℝ)) + ((1 - θ) * θ * δ) / (2 * (p : ℝ) * α)
    field_simp [hp_r.ne', hα.ne', hδ_ne]
    ring
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hterm1 : (K : ℝ) / (2 * (p : ℝ)) ≤ (K : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hterm2_nn : 0 ≤ ((1 - θ) * θ * δ) / (2 * (p : ℝ) * α) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by linarith) hθ_nn) hδ.le
    · positivity
  have hterm2_le : ((1 - θ) * θ * δ) / (2 * (p : ℝ) * α) ≤ δ / α := by
    rw [div_le_div_iff₀ (by positivity) hα]
    have hθ_prod : (1 - θ) * θ ≤ 1 := by nlinarith
    have h1 : (1 - θ) * θ * δ * α ≤ 1 * δ * α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_prod hδ.le) hα.le
    have h2 : δ * α ≤ δ * (2 * (p : ℝ) * α) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
    linarith
  have hlen_err : |(∑ y ∈ Finset.range (H + 1), len y) -
      (α / (2 * (p : ℝ) * δ)) * (K : ℝ) ^ 2| ≤ (K : ℝ) + δ / α := by
    rw [hclean_diff, abs_le]
    have hK_div_nn : 0 ≤ (K : ℝ) / (2 * (p : ℝ)) := by positivity
    constructor <;> linarith [hδ.le, div_nonneg hδ.le hα.le, Nat.cast_nonneg (α := ℝ) K]
  have hH_bound : (H : ℝ) + 1 ≤ (α / δ) * (K : ℝ) + 1 := by
    have : H_real = (α / δ) * (K : ℝ) := by dsimp [H_real]; ring
    linarith
  have htri := abs_add_le
    (((parabolicSliceFinset α p q K).card : ℝ) - ∑ y ∈ Finset.range (H + 1), len y)
    ((∑ y ∈ Finset.range (H + 1), len y) - (α / (2 * (p : ℝ) * δ)) * (K : ℝ) ^ 2)
  have hsum_eq : (((parabolicSliceFinset α p q K).card : ℝ) - ∑ y ∈ Finset.range (H + 1), len y) +
      ((∑ y ∈ Finset.range (H + 1), len y) - (α / (2 * (p : ℝ) * δ)) * (K : ℝ) ^ 2) =
      ((parabolicSliceFinset α p q K).card : ℝ) - (α / (2 * (p : ℝ) * δ)) * (K : ℝ) ^ 2 := by
    ring
  rw [hsum_eq] at htri
  linarith

/-- Bijection value-counting asymptotic for `parabolicSliceFinset α p q K`:
when `2 * f(x, y) = r₀ (p x + q y)² + d x + e y + f₀` bijects `sectorSet α` onto `ℕ`,
`|(card : ℝ) - (r₀ / 2) K²| ≤ C₁ K + C₀`. -/
lemma parabolicSliceFinset_card_quad_approx {α : ℝ} (hα : 0 < α)
    {f : MvPolynomial (Fin 2) ℝ} {r₀ p : ℕ} {q d e f₀ : ℤ}
    (hr₀ : 1 ≤ r₀) (hp : 1 ≤ p) (hδ : 0 < (p : ℝ) + (q : ℝ) * α)
    (hfeval : ∀ x y : ℤ, 2 * MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f =
      (((r₀ : ℤ) * ((p : ℤ) * x + q * y) ^ 2 + d * x + e * y + f₀ : ℤ) : ℝ))
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      (sectorSet α) (Set.range (Nat.cast : ℕ → ℝ))) :
    ∃ C₁ C₀ : ℝ, ∀ K : ℕ,
      |((parabolicSliceFinset α p q K).card : ℝ) - ((r₀ : ℝ) / 2) * (K : ℝ) ^ 2| ≤
        C₁ * (K : ℝ) + C₀ := by
  let δ : ℝ := (p : ℝ) + (q : ℝ) * α
  let μ : ℝ := min (p : ℝ) δ
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hμ_pos : 0 < μ := lt_min hp_r hδ
  -- Linear coordinate bound x ≤ L(z) / μ on sectorSet α
  have hx_le_L : ∀ z ∈ sectorSet α,
      μ * (z.1 : ℝ) ≤ (((p : ℤ) * (z.1 : ℤ) + q * (z.2 : ℤ) : ℤ) : ℝ) := by
    intro z hz
    have hz_sec : (z.2 : ℝ) ≤ α * (z.1 : ℝ) := hz
    push_cast
    by_cases hq : 0 ≤ q
    · have hqr : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have h1 : μ * (z.1 : ℝ) ≤ (p : ℝ) * (z.1 : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg z.1)
      have h2 : (0 : ℝ) ≤ (q : ℝ) * (z.2 : ℝ) := mul_nonneg hqr (Nat.cast_nonneg z.2)
      linarith
    · push Not at hq
      have hqr : (q : ℝ) < 0 := by exact_mod_cast hq
      have h1 : (q : ℝ) * (α * (z.1 : ℝ)) ≤ (q : ℝ) * (z.2 : ℝ) :=
        mul_le_mul_of_nonpos_left hz_sec hqr.le
      have h2 : μ * (z.1 : ℝ) ≤ δ * (z.1 : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg z.1)
      dsimp [δ] at h2; linarith
  let B₁ : ℝ := (|(d : ℝ)| + |(e : ℝ)| * α) / μ + 1
  have hB₁_pos : 0 < B₁ := by
    have : 0 ≤ (|(d : ℝ)| + |(e : ℝ)| * α) / μ := div_nonneg (by positivity) hμ_pos.le
    dsimp [B₁]; linarith
  let B₀ : ℝ := |(f₀ : ℝ)| + 1
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; positivity
  have hlin_err : ∀ z ∈ sectorSet α,
      let L : ℝ := (((p : ℤ) * (z.1 : ℤ) + q * (z.2 : ℤ) : ℤ) : ℝ)
      |(d : ℝ) * (z.1 : ℝ) + (e : ℝ) * (z.2 : ℝ) + (f₀ : ℝ)| ≤ B₁ * L + B₀ := by
    intro z hz L
    have hL_ge : μ * (z.1 : ℝ) ≤ L := hx_le_L z hz
    have hL_nn : 0 ≤ L := (mul_nonneg hμ_pos.le (Nat.cast_nonneg z.1)).trans hL_ge
    have hx_div : (z.1 : ℝ) ≤ L / μ := (le_div_iff₀ hμ_pos).mpr (by linarith)
    have hy_div : (z.2 : ℝ) ≤ α * (L / μ) :=
      hz.trans (mul_le_mul_of_nonneg_left hx_div hα.le)
    have h1 : |(d : ℝ) * (z.1 : ℝ)| ≤ |(d : ℝ)| * (L / μ) := by
      have hz1_abs : |(z.1 : ℝ)| = (z.1 : ℝ) := abs_of_nonneg (Nat.cast_nonneg z.1)
      rw [abs_mul, hz1_abs]
      exact mul_le_mul_of_nonneg_left hx_div (abs_nonneg _)
    have h2 : |(e : ℝ) * (z.2 : ℝ)| ≤ |(e : ℝ)| * (α * (L / μ)) := by
      have hz2_abs : |(z.2 : ℝ)| = (z.2 : ℝ) := abs_of_nonneg (Nat.cast_nonneg z.2)
      rw [abs_mul, hz2_abs]
      exact mul_le_mul_of_nonneg_left hy_div (abs_nonneg _)
    have htri1 := abs_add_le ((d : ℝ) * (z.1 : ℝ) + (e : ℝ) * (z.2 : ℝ)) (f₀ : ℝ)
    have htri2 := abs_add_le ((d : ℝ) * (z.1 : ℝ)) ((e : ℝ) * (z.2 : ℝ))
    have hcomb : |(d : ℝ)| * (L / μ) + |(e : ℝ)| * (α * (L / μ)) =
        ((|(d : ℝ)| + |(e : ℝ)| * α) / μ) * L := by
      field_simp [hμ_pos.ne']
    dsimp [B₁, B₀]
    linarith
  obtain ⟨K₀, hK₀_eq⟩ : ∃ n : ℕ, n = Nat.ceil (B₁ + B₀) + 2 := ⟨_, rfl⟩
  have hK₀_ge : B₁ + B₀ < (K₀ : ℝ) := by
    rw [hK₀_eq]; push_cast; linarith [Nat.le_ceil (B₁ + B₀)]
  refine ⟨B₁ + (r₀ : ℝ) * (K₀ : ℝ) + 2,
    B₀ + (r₀ : ℝ) * (K₀ : ℝ) ^ 2 + B₁ * (K₀ : ℝ) + 4, fun K => ?_⟩
  -- Upper bound on (parabolicSliceFinset α p q K).card for every K : ℕ
  obtain ⟨M_hi, hM_hi_eq⟩ : ∃ n : ℕ,
    n = Nat.floor (((r₀ : ℝ) * (K : ℝ) ^ 2 + B₁ * (K : ℝ) + B₀) / 2) := ⟨_, rfl⟩
  have hhi_nn : 0 ≤ ((r₀ : ℝ) * (K : ℝ) ^ 2 + B₁ * (K : ℝ) + B₀) / 2 := by positivity
  have hcard_le : ((parabolicSliceFinset α p q K).card : ℝ) ≤
      ((r₀ : ℝ) / 2) * (K : ℝ) ^ 2 + (B₁ / 2) * (K : ℝ) + (B₀ / 2 + 1) := by
    let ψ : ↥(parabolicSliceFinset α p q K) → Fin (M_hi + 1) := fun z =>
      let hmem := (mem_parabolicSliceFinset_iff hα hp hδ K z.1).mp z.2
      let hrange := hbij.mapsTo hmem.1
      ⟨Classical.choose hrange, by
        have hn : ((Classical.choose hrange : ℕ) : ℝ) =
            MvPolynomial.eval ![(z.1.1 : ℝ), (z.1.2 : ℝ)] f :=
          Classical.choose_spec hrange
        have hr := hfeval (z.1.1 : ℤ) (z.1.2 : ℤ)
        simp only [Int.cast_natCast] at hr
        let Lz : ℤ := (p : ℤ) * (z.1.1 : ℤ) + q * (z.1.2 : ℤ)
        have hLz_nn : 0 ≤ (Lz : ℝ) :=
          (mul_nonneg hμ_pos.le (Nat.cast_nonneg z.1.1)).trans (hx_le_L z.1 hmem.1)
        have hLz_le : (Lz : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmem.2
        have hLz_sq : (Lz : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := sq_le_sq' (by linarith) hLz_le
        have herr := hlin_err z.1 hmem.1
        have herr_le : (d : ℝ) * (z.1.1 : ℝ) + (e : ℝ) * (z.1.2 : ℝ) + (f₀ : ℝ) ≤
            B₁ * (K : ℝ) + B₀ :=
          (le_abs_self _).trans (herr.trans (by nlinarith))
        have h2f_le : 2 * MvPolynomial.eval ![(z.1.1 : ℝ), (z.1.2 : ℝ)] f ≤
            (r₀ : ℝ) * (K : ℝ) ^ 2 + B₁ * (K : ℝ) + B₀ := by
          rw [hr]; push_cast
          have hLz_r : (Lz : ℝ) = (p : ℝ) * (z.1.1 : ℝ) + (q : ℝ) * (z.1.2 : ℝ) := by
            change (((p : ℤ) * (z.1.1 : ℤ) + q * (z.1.2 : ℤ) : ℤ) : ℝ) = _
            push_cast; rfl
          have hsq_le : (r₀ : ℝ) * ((p : ℝ) * (z.1.1 : ℝ) + (q : ℝ) * (z.1.2 : ℝ)) ^ 2 ≤
              (r₀ : ℝ) * (K : ℝ) ^ 2 := by
            rw [← hLz_r]
            exact mul_le_mul_of_nonneg_left hLz_sq (Nat.cast_nonneg r₀)
          linarith
        have hn_r : ((Classical.choose hrange : ℕ) : ℝ) ≤
            ((r₀ : ℝ) * (K : ℝ) ^ 2 + B₁ * (K : ℝ) + B₀) / 2 := by linarith
        have hn_le : Classical.choose hrange ≤ M_hi := by
          rw [hM_hi_eq]; exact (Nat.le_floor_iff hhi_nn).mpr hn_r
        exact Nat.lt_succ_of_le hn_le⟩
    have hψ_inj : Function.Injective ψ := by
      intro z₁ z₂ hEq
      have hn_eq : (ψ z₁).1 = (ψ z₂).1 := congrArg Fin.val hEq
      have hm₁ := ((mem_parabolicSliceFinset_iff hα hp hδ K z₁.1).mp z₁.2).1
      have hm₂ := ((mem_parabolicSliceFinset_iff hα hp hδ K z₂.1).mp z₂.2).1
      have hv₁ : ((ψ z₁).1 : ℝ) = MvPolynomial.eval ![(z₁.1.1 : ℝ), (z₁.1.2 : ℝ)] f :=
        Classical.choose_spec (hbij.mapsTo hm₁)
      have hv₂ : ((ψ z₂).1 : ℝ) = MvPolynomial.eval ![(z₂.1.1 : ℝ), (z₂.1.2 : ℝ)] f :=
        Classical.choose_spec (hbij.mapsTo hm₂)
      have hf_eq : MvPolynomial.eval ![(z₁.1.1 : ℝ), (z₁.1.2 : ℝ)] f =
          MvPolynomial.eval ![(z₂.1.1 : ℝ), (z₂.1.2 : ℝ)] f := by
        rw [← hv₁, ← hv₂, hn_eq]
      exact Subtype.ext (hbij.injOn hm₁ hm₂ hf_eq)
    have hcard_fin := Fintype.card_le_of_injective ψ hψ_inj
    simp only [Fintype.card_coe, Fintype.card_fin] at hcard_fin
    have hcard_r : ((parabolicSliceFinset α p q K).card : ℝ) ≤ (M_hi : ℝ) + 1 := by
      exact_mod_cast hcard_fin
    have hM_le : (M_hi : ℝ) ≤ ((r₀ : ℝ) * (K : ℝ) ^ 2 + B₁ * (K : ℝ) + B₀) / 2 := by
      rw [hM_hi_eq]; exact Nat.floor_le hhi_nn
    linarith
  -- Lower bound on (parabolicSliceFinset α p q K).card
  have hp1_K : 0 ≤ (B₁ + (r₀ : ℝ) * (K₀ : ℝ) + 2) * (K : ℝ) :=
    mul_nonneg (by positivity) (Nat.cast_nonneg K)
  have hp2_K : (B₁ / 2) * (K : ℝ) ≤ (B₁ + (r₀ : ℝ) * (K₀ : ℝ) + 2) * (K : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (r₀ : ℝ) * (K₀ : ℝ) by positivity])
      (Nat.cast_nonneg K)
  have hp3_K0 : 0 ≤ (r₀ : ℝ) * (K₀ : ℝ) ^ 2 := by positivity
  have hp4_BK0 : 0 ≤ B₁ * (K₀ : ℝ) := mul_nonneg hB₁_pos.le (Nat.cast_nonneg K₀)
  by_cases hK_small : K ≤ K₀
  · have hKr : (K : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK_small
    have hKsq : (K : ℝ) ^ 2 ≤ (K₀ : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) K]) hKr
    have hrK_le : ((r₀ : ℝ) / 2) * (K : ℝ) ^ 2 ≤ (r₀ : ℝ) * (K₀ : ℝ) ^ 2 := by
      have h1 : (r₀ : ℝ) * (K : ℝ) ^ 2 ≤ (r₀ : ℝ) * (K₀ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hKsq (Nat.cast_nonneg r₀)
      have h2 : (0 : ℝ) ≤ (r₀ : ℝ) * (K₀ : ℝ) ^ 2 := hp3_K0
      linarith
    rw [abs_le]
    constructor
    · have hcard_nn : (0 : ℝ) ≤ ((parabolicSliceFinset α p q K).card : ℝ) := by positivity
      linarith
    · linarith
  · push Not at hK_small
    have hKr_gt : (K₀ : ℝ) < (K : ℝ) := by exact_mod_cast hK_small
    have hr1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
    have hlo_val_pos : 0 < ((r₀ : ℝ) * ((K : ℝ) + 1) ^ 2 - B₁ * ((K : ℝ) + 1) - B₀) / 2 := by
      have hK1 : B₁ + B₀ + 1 < (K : ℝ) + 1 := by linarith
      have : ((K : ℝ) + 1) ^ 2 ≤ (r₀ : ℝ) * ((K : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg ((K : ℝ) + 1)]
      nlinarith
    obtain ⟨M_lo, hM_lo_eq⟩ : ∃ n : ℕ,
      n = Nat.floor (((r₀ : ℝ) * ((K : ℝ) + 1) ^ 2 - B₁ * ((K : ℝ) + 1) - B₀) / 2) := ⟨_, rfl⟩
    have hM_lo_gt : ((r₀ : ℝ) * ((K : ℝ) + 1) ^ 2 - B₁ * ((K : ℝ) + 1) - B₀) / 2 - 1 <
        (M_lo : ℝ) := by
      rw [hM_lo_eq]; exact Nat.sub_one_lt_floor _
    -- Every n < M_lo has a preimage inside parabolicSliceFinset α p q K
    have hsurj_slice : ∀ n ∈ Finset.range M_lo,
        ∃ z ∈ parabolicSliceFinset α p q K,
          MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f = (n : ℝ) := by
      intro n hn_mem
      have hn_lt : (n : ℝ) <
          ((r₀ : ℝ) * ((K : ℝ) + 1) ^ 2 - B₁ * ((K : ℝ) + 1) - B₀) / 2 := by
        have h1 : (n : ℝ) < (M_lo : ℝ) := by exact_mod_cast Finset.mem_range.mp hn_mem
        have h2 : (M_lo : ℝ) ≤
            ((r₀ : ℝ) * ((K : ℝ) + 1) ^ 2 - B₁ * ((K : ℝ) + 1) - B₀) / 2 := by
          rw [hM_lo_eq]; exact Nat.floor_le hlo_val_pos.le
        exact h1.trans_le h2
      obtain ⟨z, hz_sec, hfz⟩ := hbij.surjOn (Set.mem_range_self n)
      dsimp only at hfz
      refine ⟨z, (mem_parabolicSliceFinset_iff hα hp hδ K z).mpr ⟨hz_sec, ?_⟩, hfz⟩
      by_contra hgt
      push Not at hgt
      have hLz_ge : (K : ℝ) + 1 ≤ (((p : ℤ) * (z.1 : ℤ) + q * (z.2 : ℤ) : ℤ) : ℝ) := by
        have : (K : ℤ) + 1 ≤ (p : ℤ) * (z.1 : ℤ) + q * (z.2 : ℤ) := by omega
        exact_mod_cast this
      let Lr : ℝ := (((p : ℤ) * (z.1 : ℤ) + q * (z.2 : ℤ) : ℤ) : ℝ)
      have herr := hlin_err z hz_sec
      have herr_ge : -(B₁ * Lr + B₀) ≤ (d : ℝ) * (z.1 : ℝ) + (e : ℝ) * (z.2 : ℝ) + (f₀ : ℝ) :=
        (abs_le.mp herr).1
      have hr := hfeval (z.1 : ℤ) (z.2 : ℤ)
      simp only [Int.cast_natCast] at hr
      rw [hfz] at hr
      have h2n_ge : (r₀ : ℝ) * Lr ^ 2 - B₁ * Lr - B₀ ≤ 2 * (n : ℝ) := by
        have hLr_eq : Lr = (p : ℝ) * (z.1 : ℝ) + (q : ℝ) * (z.2 : ℝ) := by
          change (((p : ℤ) * (z.1 : ℤ) + q * (z.2 : ℤ) : ℤ) : ℝ) = _
          push_cast; rfl
        rw [hr]; push_cast; rw [← hLr_eq]
        linarith
      -- Since Lr ≥ K + 1 > B₁, r₀ * Lr² - B₁ * Lr is increasing
      have hmono : (r₀ : ℝ) * ((K : ℝ) + 1) ^ 2 - B₁ * ((K : ℝ) + 1) ≤
          (r₀ : ℝ) * Lr ^ 2 - B₁ * Lr := by
        have hdiff : ((r₀ : ℝ) * Lr ^ 2 - B₁ * Lr) -
            ((r₀ : ℝ) * ((K : ℝ) + 1) ^ 2 - B₁ * ((K : ℝ) + 1)) =
            (Lr - ((K : ℝ) + 1)) * ((r₀ : ℝ) * (Lr + ((K : ℝ) + 1)) - B₁) := by ring
        have hfac1 : 0 ≤ Lr - ((K : ℝ) + 1) := by dsimp [Lr]; linarith
        have hfac2 : 0 ≤ (r₀ : ℝ) * (Lr + ((K : ℝ) + 1)) - B₁ := by
          have hsum_ge : B₁ < Lr + ((K : ℝ) + 1) := by dsimp [Lr]; linarith
          nlinarith
        linarith [mul_nonneg hfac1 hfac2]
      linarith
    -- Injectively map Finset.range M_lo into parabolicSliceFinset α p q K
    let φ : ↥(Finset.range M_lo) → ↥(parabolicSliceFinset α p q K) := fun n =>
      ⟨Classical.choose (hsurj_slice n.1 n.2),
        (Classical.choose_spec (hsurj_slice n.1 n.2)).1⟩
    have hφ_inj : Function.Injective φ := by
      intro n₁ n₂ hEq
      have hz_eq : (φ n₁).1 = (φ n₂).1 := congrArg Subtype.val hEq
      have hv₁ : MvPolynomial.eval ![((φ n₁).1.1 : ℝ), ((φ n₁).1.2 : ℝ)] f = (n₁.1 : ℝ) :=
        (Classical.choose_spec (hsurj_slice n₁.1 n₁.2)).2
      have hv₂ : MvPolynomial.eval ![((φ n₂).1.1 : ℝ), ((φ n₂).1.2 : ℝ)] f = (n₂.1 : ℝ) :=
        (Classical.choose_spec (hsurj_slice n₂.1 n₂.2)).2
      rw [hz_eq, hv₂] at hv₁
      exact Subtype.ext (by exact_mod_cast hv₁.symm)
    have hcard_ge_nat := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_coe, Finset.card_range] at hcard_ge_nat
    have hcard_ge : (M_lo : ℝ) ≤ ((parabolicSliceFinset α p q K).card : ℝ) := by
      exact_mod_cast hcard_ge_nat
    rw [abs_le]
    constructor
    · have hexp : ((r₀ : ℝ) * ((K : ℝ) + 1) ^ 2 - B₁ * ((K : ℝ) + 1) - B₀) / 2 - 1 =
          ((r₀ : ℝ) / 2) * (K : ℝ) ^ 2 + (r₀ : ℝ) * (K : ℝ) - (B₁ / 2) * (K : ℝ) +
          (r₀ : ℝ) / 2 - B₁ / 2 - B₀ / 2 - 1 := by ring
      have hrK_nn : 0 ≤ (r₀ : ℝ) * (K : ℝ) := by positivity
      have hBK_ge : B₁ / 2 ≤ (B₁ / 2) * (K : ℝ) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
          have : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg K₀
          have : 1 ≤ K := by omega
          exact_mod_cast this
        calc
          B₁ / 2 = (B₁ / 2) * 1 := (mul_one _).symm
          _ ≤ (B₁ / 2) * (K : ℝ) := mul_le_mul_of_nonneg_left hK1 (by linarith)
      have hB1K_le : B₁ * (K : ℝ) ≤ (B₁ + (r₀ : ℝ) * (K₀ : ℝ) + 2) * (K : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (r₀ : ℝ) * (K₀ : ℝ) by positivity])
          (Nat.cast_nonneg K)
      linarith
    · linarith

lemma eq_of_sq_diff_le_linear {A B C₁ C₀ : ℝ}
    (h : ∀ K : ℕ, |(A - B) * (K : ℝ) ^ 2| ≤ C₁ * (K : ℝ) + C₀) :
    A = B := by
  by_contra hne
  let ε : ℝ := |A - B|
  have hε_pos : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
  let K : ℕ := Nat.ceil ((|C₁| + |C₀| + 1) / ε) + 1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith [Nat.le_ceil ((|C₁| + |C₀| + 1) / ε)]
  have hK_div : (|C₁| + |C₀| + 1) / ε < (K : ℝ) := by
    dsimp [K]; push_cast; linarith [Nat.le_ceil ((|C₁| + |C₀| + 1) / ε)]
  have hεK : |C₁| + |C₀| + 1 < ε * (K : ℝ) := by
    have := (div_lt_iff₀ hε_pos).mp hK_div; linarith
  have hK_bound := h K
  rw [abs_mul, abs_sq] at hK_bound
  change ε * (K : ℝ) ^ 2 ≤ C₁ * (K : ℝ) + C₀ at hK_bound
  have hC1 : C₁ * (K : ℝ) ≤ |C₁| * (K : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith)
  have hC0 : C₀ ≤ |C₀| * (K : ℝ) := by
    calc
      C₀ ≤ |C₀| := le_abs_self C₀
      _ = |C₀| * 1 := (mul_one _).symm
      _ ≤ |C₀| * (K : ℝ) := mul_le_mul_of_nonneg_left hK_ge1 (abs_nonneg C₀)
  have hlow : (|C₁| + |C₀| + 1) * (K : ℝ) < (ε * (K : ℝ)) * (K : ℝ) :=
    mul_lt_mul_of_pos_right hεK (by linarith)
  nlinarith

/-- **Exact Parabolic Diophantine Slope Classification**:
Whenever `f` of total degree `≤ 2` bijects `sectorSet α` (`0 < α`) onto `ℕ`, there exist integers
`r₀ ≥ 1`, `p ≥ 1`, and `m ≥ 0` with `p.Coprime m` such that
`α = ((r₀ * p ^ 2 : ℕ) : ℝ) / ((1 + r₀ * p * m : ℕ) : ℝ)`. -/
theorem parabolic_sector_exact_slope {α : ℝ} (hα : 0 < α)
    {f : MvPolynomial (Fin 2) ℝ} (hdeg_le : f.totalDegree ≤ 2)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      (sectorSet α) (Set.range (Nat.cast : ℕ → ℝ))) :
    f.totalDegree = 2 ∧
      ∃ r₀ p m : ℕ, 1 ≤ r₀ ∧ 1 ≤ p ∧ p.Coprime m ∧
        α = ((r₀ * p ^ 2 : ℕ) : ℝ) / ((1 + r₀ * p * m : ℕ) : ℝ) := by
  have hdeg_ge : 2 ≤ f.totalDegree := sectorPacking_two_le_totalDegree hα hbij
  have hdeg : f.totalDegree = 2 := le_antisymm hdeg_le hdeg_ge
  have hint : ∀ z ∈ sectorSet α,
      MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f ∈ Set.range (Int.cast : ℤ → ℝ) := by
    intro z hz
    obtain ⟨n, hn⟩ := hbij.mapsTo hz
    exact ⟨(n : ℤ), by simpa using hn⟩
  obtain ⟨a, b, c, d, e, f₀, hnz, hfeval⟩ := exists_half_int_quad_of_sector_int hα hdeg hint
  have hdisc : b ^ 2 - 4 * a * c = 0 := sector_quad_discr_eq_zero hα a b c d e f₀ hfeval hbij
  have ha_pos : 1 ≤ a := parabolic_sector_pos_lead_x hα a b c d e f₀ hnz hdisc hfeval hbij
  obtain ⟨r₀, p, q, hr₀, hp, hcop, ha_eq, hb_eq, hc_eq⟩ :=
    parabolic_primitive_factorization ha_pos hdisc
  have hfeval_par : ∀ x y : ℤ, 2 * MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f =
      (((r₀ : ℤ) * ((p : ℤ) * x + q * y) ^ 2 + d * x + e * y + f₀ : ℤ) : ℝ) := by
    intro x y
    rw [hfeval x y]
    have hq_id : quadIntEval a b c d e f₀ x y =
        (r₀ : ℤ) * ((p : ℤ) * x + q * y) ^ 2 + d * x + e * y + f₀ := by
      unfold quadIntEval
      rw [ha_eq, hb_eq, hc_eq]; ring
    exact_mod_cast hq_id
  have hδ : 0 < (p : ℝ) + (q : ℝ) * α :=
    parabolic_sector_pos_ray_slope hα hp hfeval_par hbij
  obtain ⟨C₁, C₀, hgeom⟩ := parabolicSliceFinset_card_approx hα hp hδ
  obtain ⟨D₁, D₀, hquad⟩ := parabolicSliceFinset_card_quad_approx hα hr₀ hp hδ hfeval_par hbij
  have hlead_eq : α / (2 * (p : ℝ) * ((p : ℝ) + (q : ℝ) * α)) = (r₀ : ℝ) / 2 := by
    refine eq_of_sq_diff_le_linear (C₁ := C₁ + D₁) (C₀ := C₀ + D₀) fun K => ?_
    have h1 := hgeom K
    have h2 := hquad K
    have htri := abs_sub ((parabolicSliceFinset α p q K).card : ℝ)
      ((α / (2 * (p : ℝ) * ((p : ℝ) + (q : ℝ) * α))) * (K : ℝ) ^ 2)
    have hdiff : ((α / (2 * (p : ℝ) * ((p : ℝ) + (q : ℝ) * α))) - (r₀ : ℝ) / 2) * (K : ℝ) ^ 2 =
        (((parabolicSliceFinset α p q K).card : ℝ) - ((r₀ : ℝ) / 2) * (K : ℝ) ^ 2) -
        (((parabolicSliceFinset α p q K).card : ℝ) -
          (α / (2 * (p : ℝ) * ((p : ℝ) + (q : ℝ) * α))) * (K : ℝ) ^ 2) := by ring
    rw [hdiff]
    calc
      |(((parabolicSliceFinset α p q K).card : ℝ) - ((r₀ : ℝ) / 2) * (K : ℝ) ^ 2) -
          (((parabolicSliceFinset α p q K).card : ℝ) -
            (α / (2 * (p : ℝ) * ((p : ℝ) + (q : ℝ) * α))) * (K : ℝ) ^ 2)|
        ≤ |((parabolicSliceFinset α p q K).card : ℝ) - ((r₀ : ℝ) / 2) * (K : ℝ) ^ 2| +
            |((parabolicSliceFinset α p q K).card : ℝ) -
              (α / (2 * (p : ℝ) * ((p : ℝ) + (q : ℝ) * α))) * (K : ℝ) ^ 2| :=
          abs_sub _ _
      _ ≤ (D₁ * (K : ℝ) + D₀) + (C₁ * (K : ℝ) + C₀) := add_le_add h2 h1
      _ = (C₁ + D₁) * (K : ℝ) + (C₀ + D₀) := by ring
  have hp_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hr₀_r : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
  have hdenom_ne : 2 * (p : ℝ) * ((p : ℝ) + (q : ℝ) * α) ≠ 0 := by positivity
  have hlin_α : (1 - (r₀ : ℝ) * (p : ℝ) * (q : ℝ)) * α = (r₀ : ℝ) * (p : ℝ) ^ 2 := by
    have hmul : 2 * α = (r₀ : ℝ) * (2 * (p : ℝ) * ((p : ℝ) + (q : ℝ) * α)) := by
      have := (div_eq_div_iff hdenom_ne (by norm_num : (2 : ℝ) ≠ 0)).mp hlead_eq
      linarith
    linarith [show (r₀ : ℝ) * (2 * (p : ℝ) * ((p : ℝ) + (q : ℝ) * α)) =
      2 * (r₀ : ℝ) * (p : ℝ) ^ 2 + 2 * (r₀ : ℝ) * (p : ℝ) * (q : ℝ) * α by ring]
  have hrhs_pos : 0 < (r₀ : ℝ) * (p : ℝ) ^ 2 := by positivity
  have hcoeff_pos : 0 < 1 - (r₀ : ℝ) * (p : ℝ) * (q : ℝ) := by
    by_contra hnp
    push Not at hnp
    have : (1 - (r₀ : ℝ) * (p : ℝ) * (q : ℝ)) * α ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnp hα.le
    linarith
  have hq_nonpos : q ≤ 0 := by
    by_contra hq_pos
    push Not at hq_pos
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hprod_ge : (1 : ℝ) ≤ (r₀ : ℝ) * (p : ℝ) * (q : ℝ) := by
      have : (1 : ℝ) ≤ (r₀ : ℝ) * (p : ℝ) := one_le_mul_of_one_le_of_one_le hr₀_r hp1
      exact one_le_mul_of_one_le_of_one_le this hq1
    linarith
  let m : ℕ := q.natAbs
  have hq_eq_neg_m : (q : ℝ) = -(m : ℝ) := by
    have h1 : q = -(m : ℤ) := by
      dsimp [m]; rw [← Int.abs_eq_natAbs, abs_of_nonpos hq_nonpos]; ring
    exact_mod_cast h1
  refine ⟨hdeg, r₀, p, m, hr₀, hp, hcop, ?_⟩
  have hdenom_cast : ((1 + r₀ * p * m : ℕ) : ℝ) = 1 - (r₀ : ℝ) * (p : ℝ) * (q : ℝ) := by
    push_cast; rw [hq_eq_neg_m]; ring
  have hnum_cast : ((r₀ * p ^ 2 : ℕ) : ℝ) = (r₀ : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
  rw [hnum_cast, hdenom_cast]
  exact eq_div_of_mul_eq hcoeff_pos.ne' (by rw [mul_comm]; exact hlin_α)

/-- **Unconditional Degree-`≤ 2` `SectorPacking` Theorem**:
Every polynomial `f : MvPolynomial (Fin 2) ℝ` of total degree `≤ 2` bijecting
`{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}` (`0 < α`) onto `ℕ` has `f.totalDegree = 2` and rational
slope (`¬ Irrational α`). -/
theorem sectorPacking_of_totalDegree_le_two {α : ℝ} (hα : 0 < α)
    {f : MvPolynomial (Fin 2) ℝ} (hdeg_le : f.totalDegree ≤ 2)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * (z.1 : ℝ)} (Set.range (Nat.cast : ℕ → ℝ))) :
    f.totalDegree = 2 ∧ ¬ Irrational α := by
  obtain ⟨hdeg, r₀, p, m, _, _, _, hα_eq⟩ := parabolic_sector_exact_slope hα hdeg_le hbij
  refine ⟨hdeg, ?_⟩
  rw [Irrational, not_not]
  refine ⟨((r₀ * p ^ 2 : ℕ) : ℚ) / ((1 + r₀ * p * m : ℕ) : ℚ), ?_⟩
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact hα_eq.symm

/-! ## Section 2: Polar Sector Identification & `AnySector.DegreeTwo → SectorPacking` Collapse -/

/-- Exact lattice-point identification between Alpöge's polar sector `sector 0 (Real.arctan α)`
(`0 < α`) on `ℤ × ℤ` and the first-quadrant linear cone `0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ α * z.1`. -/
theorem int_mem_sector_zero_arctan_iff {α : ℝ} (hα : 0 < α) (z : ℤ × ℤ) :
    ((z.1 : ℝ), (z.2 : ℝ)) ∈ Arithmetic.Deduction.AnySector.sector 0 (Real.arctan α) ↔
      0 ≤ z.1 ∧ 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * (z.1 : ℝ) := by
  have hatan_pos : 0 < Real.arctan α := Real.arctan_pos.mpr hα
  have hatan_lt : Real.arctan α < Real.pi / 2 := Real.arctan_lt_pi_div_two α
  constructor
  · rintro ⟨r, θ, hr_nn, hθ_nn, hθ_le, hEq⟩
    have hx_eq : (z.1 : ℝ) = r * Real.cos θ := (Prod.mk.inj hEq).1
    have hy_eq : (z.2 : ℝ) = r * Real.sin θ := (Prod.mk.inj hEq).2
    have hθ_lt_pi2 : θ < Real.pi / 2 := hθ_le.trans_lt hatan_lt
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt_pi2⟩
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith [Real.pi_pos])
    have hx_nn : (0 : ℝ) ≤ (z.1 : ℝ) := by rw [hx_eq]; exact mul_nonneg hr_nn hcos_pos.le
    have hy_nn : (0 : ℝ) ≤ (z.2 : ℝ) := by rw [hy_eq]; exact mul_nonneg hr_nn hsin_nn
    have hdiff_sin : 0 ≤ Real.sin (Real.arctan α - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_sub, Real.sin_arctan, Real.cos_arctan] at hdiff_sin
    have hsqrt_pos : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsin_le : Real.sin θ ≤ α * Real.cos θ := by
      have hmul := mul_nonneg hdiff_sin hsqrt_pos.le
      have hsimp : (α / Real.sqrt (1 + α ^ 2) * Real.cos θ -
          1 / Real.sqrt (1 + α ^ 2) * Real.sin θ) * Real.sqrt (1 + α ^ 2) =
          α * Real.cos θ - Real.sin θ := by
        field_simp [hsqrt_pos.ne']
      linarith
    refine ⟨by exact_mod_cast hx_nn, by exact_mod_cast hy_nn, ?_⟩
    rw [hx_eq, hy_eq]
    calc
      r * Real.sin θ ≤ r * (α * Real.cos θ) := mul_le_mul_of_nonneg_left hsin_le hr_nn
      _ = α * (r * Real.cos θ) := by ring
  · rintro ⟨hz1_nn, hz2_nn, hz_sec⟩
    let x : ℝ := (z.1 : ℝ)
    let y : ℝ := (z.2 : ℝ)
    have hx_nn : 0 ≤ x := by show (0 : ℝ) ≤ (z.1 : ℝ); exact_mod_cast hz1_nn
    have hy_nn : 0 ≤ y := by show (0 : ℝ) ≤ (z.2 : ℝ); exact_mod_cast hz2_nn
    have hz_sec_xy : y ≤ α * x := hz_sec
    by_cases hx0 : z.1 = 0
    · have hx_zero : x = 0 := by show (z.1 : ℝ) = 0; rw [hx0]; simp
      have hy_zero : y = 0 := le_antisymm (by rw [hx_zero, mul_zero] at hz_sec_xy; exact hz_sec_xy) hy_nn
      refine ⟨0, 0, le_rfl, le_rfl, hatan_pos.le, ?_⟩
      change (x, y) = _
      rw [hx_zero, hy_zero]; simp
    · have hx_pos : 0 < x := lt_of_le_of_ne hx_nn (by
        intro h; apply hx0
        have hz0 : (z.1 : ℝ) = 0 := h.symm
        exact_mod_cast hz0)
      let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
      let θ : ℝ := Real.arctan (y / x)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hθ_nn : 0 ≤ θ := by
        have : Real.arctan 0 ≤ Real.arctan (y / x) :=
          Real.arctan_mono (div_nonneg hy_nn hx_pos.le)
        simpa [θ] using this
      have hθ_le : θ ≤ Real.arctan α :=
        Real.arctan_mono ((div_le_iff₀ hx_pos).mpr hz_sec)
      have hsqrt_div : Real.sqrt (1 + (y / x) ^ 2) = r / x := by
        have h1 : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by
          field_simp [hx_pos.ne']
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hx_pos.le]
      refine ⟨r, θ, hr_pos.le, hθ_nn, hθ_le, ?_⟩
      change (x, y) = (r * Real.cos θ, r * Real.sin θ)
      dsimp [θ]
      rw [Real.cos_arctan, Real.sin_arctan, hsqrt_div]
      ext <;> dsimp
      · field_simp [hx_pos.ne', hr_pos.ne']
      · field_simp [hx_pos.ne', hr_pos.ne']

/-- **Unconditional Cross-Clause Implication `AnySector.DegreeTwo → SectorPacking`**:
Clause (b) (`AnySector.DegreeTwo`) of Alpöge's `PolynomialValues.lean` unconditionally implies
Clause (c) (`SectorPacking.SectorPacking`). -/
theorem anySector_degreeTwo_implies_sectorPacking :
    Arithmetic.Deduction.AnySector.DegreeTwo →
      Arithmetic.Deduction.SectorPacking.SectorPacking := by
  intro hdeg_any α f hα hbij_nat
  have hbij_int : Set.BijOn (fun z : ℤ × ℤ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈
        Arithmetic.Deduction.AnySector.sector 0 (Real.arctan α)}
      (Set.range (Nat.cast : ℕ → ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨hz1, hz2, hsec⟩ := (int_mem_sector_zero_arctan_iff hα z).mp hz
      let p : ℕ × ℕ := (z.1.toNat, z.2.toNat)
      have hp1 : (p.1 : ℤ) = z.1 := Int.toNat_of_nonneg hz1
      have hp2 : (p.2 : ℤ) = z.2 := Int.toNat_of_nonneg hz2
      have hp_sec : p ∈ {w : ℕ × ℕ | (w.2 : ℝ) ≤ α * (w.1 : ℝ)} := by
        show (p.2 : ℝ) ≤ α * (p.1 : ℝ)
        have h1 : (p.1 : ℝ) = (z.1 : ℝ) := by exact_mod_cast hp1
        have h2 : (p.2 : ℝ) = (z.2 : ℝ) := by exact_mod_cast hp2
        rw [h1, h2]; exact hsec
      have hmap := hbij_nat.mapsTo hp_sec
      have hev : MvPolynomial.eval ![(p.1 : ℝ), (p.2 : ℝ)] f =
          MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
        have h1 : (p.1 : ℝ) = (z.1 : ℝ) := by exact_mod_cast hp1
        have h2 : (p.2 : ℝ) = (z.2 : ℝ) := by exact_mod_cast hp2
        rw [h1, h2]
      dsimp only
      rwa [← hev]
    · intro z₁ hz₁ z₂ hz₂ hfeq
      obtain ⟨hz11, hz12, hsec1⟩ := (int_mem_sector_zero_arctan_iff hα z₁).mp hz₁
      obtain ⟨hz21, hz22, hsec2⟩ := (int_mem_sector_zero_arctan_iff hα z₂).mp hz₂
      let p₁ : ℕ × ℕ := (z₁.1.toNat, z₁.2.toNat)
      let p₂ : ℕ × ℕ := (z₂.1.toNat, z₂.2.toNat)
      have hp11 : (p₁.1 : ℤ) = z₁.1 := Int.toNat_of_nonneg hz11
      have hp12 : (p₁.2 : ℤ) = z₁.2 := Int.toNat_of_nonneg hz12
      have hp21 : (p₂.1 : ℤ) = z₂.1 := Int.toNat_of_nonneg hz21
      have hp22 : (p₂.2 : ℤ) = z₂.2 := Int.toNat_of_nonneg hz22
      have hp1_sec : p₁ ∈ {w : ℕ × ℕ | (w.2 : ℝ) ≤ α * (w.1 : ℝ)} := by
        show (p₁.2 : ℝ) ≤ α * (p₁.1 : ℝ)
        have h1 : (p₁.1 : ℝ) = (z₁.1 : ℝ) := by exact_mod_cast hp11
        have h2 : (p₁.2 : ℝ) = (z₁.2 : ℝ) := by exact_mod_cast hp12
        rw [h1, h2]; exact hsec1
      have hp2_sec : p₂ ∈ {w : ℕ × ℕ | (w.2 : ℝ) ≤ α * (w.1 : ℝ)} := by
        show (p₂.2 : ℝ) ≤ α * (p₂.1 : ℝ)
        have h1 : (p₂.1 : ℝ) = (z₂.1 : ℝ) := by exact_mod_cast hp21
        have h2 : (p₂.2 : ℝ) = (z₂.2 : ℝ) := by exact_mod_cast hp22
        rw [h1, h2]; exact hsec2
      have hev1 : MvPolynomial.eval ![(p₁.1 : ℝ), (p₁.2 : ℝ)] f =
          MvPolynomial.eval ![(z₁.1 : ℝ), (z₁.2 : ℝ)] f := by
        have h1 : (p₁.1 : ℝ) = (z₁.1 : ℝ) := by exact_mod_cast hp11
        have h2 : (p₁.2 : ℝ) = (z₁.2 : ℝ) := by exact_mod_cast hp12
        rw [h1, h2]
      have hev2 : MvPolynomial.eval ![(p₂.1 : ℝ), (p₂.2 : ℝ)] f =
          MvPolynomial.eval ![(z₂.1 : ℝ), (z₂.2 : ℝ)] f := by
        have h1 : (p₂.1 : ℝ) = (z₂.1 : ℝ) := by exact_mod_cast hp21
        have h2 : (p₂.2 : ℝ) = (z₂.2 : ℝ) := by exact_mod_cast hp22
        rw [h1, h2]
      have hp_eq : p₁ = p₂ := hbij_nat.injOn hp1_sec hp2_sec (by rw [hev1, hev2]; exact hfeq)
      ext
      · rw [← hp11, ← hp21, hp_eq]
      · rw [← hp12, ← hp22, hp_eq]
    · intro r hr
      obtain ⟨p, hp_sec, hfp⟩ := hbij_nat.surjOn hr
      refine ⟨((p.1 : ℤ), (p.2 : ℤ)), ?_, ?_⟩
      · exact (int_mem_sector_zero_arctan_iff hα ((p.1 : ℤ), (p.2 : ℤ))).mpr
          ⟨Nat.cast_nonneg p.1, Nat.cast_nonneg p.2, by simpa using hp_sec⟩
      · simpa using hfp
  have hdeg2 : f.totalDegree = 2 :=
    hdeg_any 0 (Real.arctan α) f (Real.arctan_pos.mpr hα) hbij_int
  exact sectorPacking_of_totalDegree_le_two hα hdeg2.le hbij_nat

/-- **Exact Collapse of `PolynomialValues.Sectors`**:
`Sectors` (`AnySector.DegreeTwo ∧ SectorPacking`) is unconditionally equivalent to
`AnySector.DegreeTwo` alone. -/
theorem polynomialValues_sectors_iff_anySector_degreeTwo :
    Sectors ↔ Arithmetic.Deduction.AnySector.DegreeTwo :=
  ⟨fun h => h.1, fun h => ⟨h, anySector_degreeTwo_implies_sectorPacking h⟩⟩

/-- **Two-Clause Collapse of `PolynomialValues.Statement`**:
Alpöge's three-clause `PolynomialValuesStatement` reduces without weakening to the two clauses
`FewIfBelow ∧ AnySector.DegreeTwo`. -/
theorem polynomialValuesStatement_iff_fewIfBelow_and_degreeTwo :
    PolynomialValuesStatement ↔
      Arithmetic.Deduction.BinaryValues.FewIfBelow ∧
        Arithmetic.Deduction.AnySector.DegreeTwo := by
  unfold PolynomialValuesStatement FewValues
  rw [polynomialValues_sectors_iff_anySector_degreeTwo]

/-! ## Section 3: All-Degree `d ≥ 3` Homogeneous Top-Part Cone Barrier -/

/-- The degree-`d` homogeneous ray polynomial `f_d(1, θ) = ∑_{m₀ + m₁ = d} coeff(m) θ^{m₁}`
governing the leading `x^d` growth of `f(x, y)` along slope `θ = y / x`. -/
noncomputable def topRayPoly (f : MvPolynomial (Fin 2) ℝ) (d : ℕ) (θ : ℝ) : ℝ :=
  ∑ m ∈ f.support with m 0 + m 1 = d, f.coeff m * θ ^ m 1

lemma topRayPoly_continuous (f : MvPolynomial (Fin 2) ℝ) (d : ℕ) :
    Continuous (topRayPoly f d) := by
  unfold topRayPoly
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_pow (m 1))

lemma eval_sub_topRayPoly_bound {α : ℝ}
    (f : MvPolynomial (Fin 2) ℝ) {d : ℕ} (hd : 1 ≤ d) (hdeg : f.totalDegree = d) :
    ∃ C_sub : ℝ, 0 ≤ C_sub ∧ ∀ x y : ℝ, 1 ≤ x → 0 ≤ y → y ≤ α * x →
      |MvPolynomial.eval ![x, y] f - x ^ d * topRayPoly f d (y / x)| ≤ C_sub * x ^ (d - 1) := by
  let M_α : ℝ := max 1 α
  have hM_pos : 1 ≤ M_α := le_max_left 1 α
  let subSet : Finset (Fin 2 →₀ ℕ) := {m ∈ f.support | ¬(m 0 + m 1 = d)}
  let C_sub : ℝ := ∑ m ∈ subSet, |f.coeff m| * M_α ^ m 1
  have hC_nn : 0 ≤ C_sub :=
    Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (by positivity)
  refine ⟨C_sub, hC_nn, fun x y hx1 hy0 hy_sec => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rw [MvPolynomial.eval_eq']
  have hsplit := (Finset.sum_filter_add_sum_filter_not f.support (fun m => m 0 + m 1 = d)
    (fun m => f.coeff m * ∏ i : Fin 2, (![x, y] i) ^ m i)).symm
  rw [hsplit]
  have htop_eq : (∑ m ∈ f.support with m 0 + m 1 = d,
      f.coeff m * ∏ i : Fin 2, (![x, y] i) ^ m i) = x ^ d * topRayPoly f d (y / x) := by
    unfold topRayPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmd : m 0 + m 1 = d := (Finset.mem_filter.mp hm).2
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hy_div : y = x * (y / x) := by field_simp [hx_pos.ne']
    calc
      f.coeff m * (x ^ m 0 * y ^ m 1)
        = f.coeff m * (x ^ m 0 * (x * (y / x)) ^ m 1) := by conv_lhs => rw [hy_div]
      _ = (x ^ m 0 * x ^ m 1) * (f.coeff m * (y / x) ^ m 1) := by rw [mul_pow]; ring
      _ = x ^ d * (f.coeff m * (y / x) ^ m 1) := by rw [← pow_add, hmd]
  rw [htop_eq, add_sub_cancel_left]
  calc
    |∑ m ∈ subSet, f.coeff m * ∏ i : Fin 2, (![x, y] i) ^ m i|
      ≤ ∑ m ∈ subSet, |f.coeff m * ∏ i : Fin 2, (![x, y] i) ^ m i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ subSet, (|f.coeff m| * M_α ^ m 1) * x ^ (d - 1) := by
        refine Finset.sum_le_sum fun m hm => ?_
        obtain ⟨hm_supp, hm_ne⟩ := Finset.mem_filter.mp hm
        have hm_le_d : m 0 + m 1 ≤ d := by
          have h1 : m.sum (fun _ n => n) ≤ d := hdeg ▸ MvPolynomial.le_totalDegree hm_supp
          simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h1
        have hm_le_sub : m 0 + m 1 ≤ d - 1 := by omega
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ m 0),
          abs_of_nonneg (by positivity : 0 ≤ y ^ m 1)]
        have hy_le_Mx : y ≤ M_α * x :=
          hy_sec.trans (mul_le_mul_of_nonneg_right (le_max_right 1 α) hx_pos.le)
        have hy_pow : y ^ m 1 ≤ (M_α * x) ^ m 1 := pow_le_pow_left₀ hy0 hy_le_Mx (m 1)
        have hx_pow : x ^ (m 0 + m 1) ≤ x ^ (d - 1) := pow_le_pow_right₀ hx1 hm_le_sub
        calc
          |f.coeff m| * (x ^ m 0 * y ^ m 1)
            ≤ |f.coeff m| * (x ^ m 0 * (M_α * x) ^ m 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hy_pow (by positivity)) (abs_nonneg _)
          _ = (|f.coeff m| * M_α ^ m 1) * x ^ (m 0 + m 1) := by
              rw [mul_pow, pow_add]; ring
          _ ≤ (|f.coeff m| * M_α ^ m 1) * x ^ (d - 1) :=
              mul_le_mul_of_nonneg_left hx_pow (by positivity)
    _ = C_sub * x ^ (d - 1) := by
        dsimp [C_sub]; rw [Finset.sum_mul]

/-- If `f` of total degree `d ≥ 1` maps `sectorSet α` (`0 < α`) into `[0, ∞)`, then its top
homogeneous ray polynomial `topRayPoly f d` is non-negative everywhere on `[0, α]`. -/
theorem higher_degree_topRayPoly_nonneg {α : ℝ} (_hα : 0 < α)
    (f : MvPolynomial (Fin 2) ℝ) {d : ℕ} (hd : 1 ≤ d) (hdeg : f.totalDegree = d)
    (hnn : ∀ z ∈ sectorSet α, 0 ≤ MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f) :
    ∀ θ ∈ Set.Icc 0 α, 0 ≤ topRayPoly f d θ := by
  obtain ⟨C_sub, hC_nn, hbound⟩ := eval_sub_topRayPoly_bound (α := α) f hd hdeg
  have hrat_nn : ∀ p q : ℕ, 1 ≤ q → (p : ℝ) ≤ α * (q : ℝ) →
      0 ≤ topRayPoly f d ((p : ℝ) / (q : ℝ)) := by
    intro p q hq hp_sec
    have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_r
    by_contra hneg
    push Not at hneg
    let ε : ℝ := -topRayPoly f d ((p : ℝ) / (q : ℝ))
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    let k : ℕ := Nat.ceil ((C_sub + 1) / ε) + 1
    have hk_ge1 : 1 ≤ k := by dsimp [k]; omega
    have hk_gt : (C_sub + 1) / ε < (k : ℝ) := by
      dsimp [k]; push_cast; linarith [Nat.le_ceil ((C_sub + 1) / ε)]
    have hεk : C_sub + 1 < ε * (k : ℝ) := by
      rw [mul_comm]; exact (div_lt_iff₀ hε_pos).mp hk_gt
    have hz_sec : (k * q, k * p) ∈ sectorSet α := by
      show ((k * p : ℕ) : ℝ) ≤ α * ((k * q : ℕ) : ℝ)
      push_cast
      calc
        (k : ℝ) * (p : ℝ) ≤ (k : ℝ) * (α * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hp_sec (Nat.cast_nonneg k)
        _ = α * ((k : ℝ) * (q : ℝ)) := by ring
    have hf_nn := hnn (k * q, k * p) hz_sec
    let x : ℝ := ((k * q : ℕ) : ℝ)
    let y : ℝ := ((k * p : ℕ) : ℝ)
    have hx_ge_k : (k : ℝ) ≤ x := by
      dsimp [x]; push_cast
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have hx_ge1 : 1 ≤ x := (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_ge1).trans hx_ge_k
    have hy_div : y / x = (p : ℝ) / (q : ℝ) := by
      dsimp [x, y]; push_cast
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      field_simp [hk_ne, hq_pos.ne']
    have hb := hbound x y hx_ge1 (by dsimp [y]; positivity) hz_sec
    rw [hy_div] at hb
    have hf_le : MvPolynomial.eval ![x, y] f ≤
        x ^ d * topRayPoly f d ((p : ℝ) / (q : ℝ)) + C_sub * x ^ (d - 1) := by
      linarith [(abs_le.mp hb).2]
    have hxd_split : x ^ d = x * x ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hεx : C_sub + 1 < ε * x :=
      hεk.trans_le (mul_le_mul_of_nonneg_left hx_ge_k hε_pos.le)
    have hpow_pos : 0 < x ^ (d - 1) := by positivity
    have hneg_rhs : x ^ d * topRayPoly f d ((p : ℝ) / (q : ℝ)) + C_sub * x ^ (d - 1) < 0 := by
      rw [hxd_split]
      have : x * x ^ (d - 1) * topRayPoly f d ((p : ℝ) / (q : ℝ)) + C_sub * x ^ (d - 1) =
          (C_sub - ε * x) * x ^ (d - 1) := by dsimp [ε]; ring
      rw [this]
      exact mul_neg_of_neg_of_pos (by linarith) hpow_pos
    linarith
  intro θ hθ
  by_contra hneg
  push Not at hneg
  let ε : ℝ := -topRayPoly f d θ / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hcont := (topRayPoly_continuous f d).continuousAt (x := θ)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ_c, hδ_c_pos, hclose⟩ := hcont ε hε_pos
  let q : ℕ := Nat.ceil (1 / δ_c) + 1
  have hq_pos : 1 ≤ q := by dsimp [q]; omega
  have hq_r_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hinv_lt : 1 / (q : ℝ) < δ_c := by
    have hgt : 1 / δ_c < (q : ℝ) := by
      dsimp [q]; push_cast; linarith [Nat.le_ceil (1 / δ_c)]
    rw [div_lt_iff₀ hq_r_pos]
    have := (div_lt_iff₀ hδ_c_pos).mp hgt
    linarith
  let p : ℕ := Nat.floor (θ * (q : ℝ))
  have hθq_nn : 0 ≤ θ * (q : ℝ) := mul_nonneg hθ.1 hq_r_pos.le
  have hp_le : (p : ℝ) ≤ θ * (q : ℝ) := Nat.floor_le hθq_nn
  have hp_gt : θ * (q : ℝ) - 1 < (p : ℝ) := Nat.sub_one_lt_floor (θ * (q : ℝ))
  have hp_sec : (p : ℝ) ≤ α * (q : ℝ) :=
    hp_le.trans (mul_le_mul_of_nonneg_right hθ.2 hq_r_pos.le)
  have hdist : dist ((p : ℝ) / (q : ℝ)) θ < δ_c := by
    rw [Real.dist_eq, abs_lt]
    have h1 : θ - 1 / (q : ℝ) < (p : ℝ) / (q : ℝ) := by
      rw [lt_div_iff₀ hq_r_pos]; field_simp [hq_r_pos.ne']; linarith
    have h2 : (p : ℝ) / (q : ℝ) ≤ θ := (div_le_iff₀ hq_r_pos).mpr hp_le
    exact ⟨by linarith, by linarith⟩
  have hval_close := hclose hdist
  rw [Real.dist_eq] at hval_close
  have hrat_ge0 := hrat_nn p q hq_pos hp_sec
  have hval_lt : topRayPoly f d ((p : ℝ) / (q : ℝ)) < topRayPoly f d θ + ε :=
    by linarith [(abs_lt.mp hval_close).2]
  dsimp [ε] at hval_lt
  linarith

/-- No polynomial `f` of total degree `d ≥ 3` whose top homogeneous ray polynomial satisfies
`δ ≤ topRayPoly f d θ` (`0 < δ`) across `[0, α]` can map `sectorSet α` (`0 < α`) onto `ℕ`. -/
theorem higher_degree_pos_top_part_not_surjOn_sector {α : ℝ} (_hα : 0 < α)
    (f : MvPolynomial (Fin 2) ℝ) {d : ℕ} (hd : 3 ≤ d) (hdeg : f.totalDegree = d)
    {δ : ℝ} (hδ : 0 < δ) (htop_ge : ∀ θ ∈ Set.Icc 0 α, δ ≤ topRayPoly f d θ) :
    ¬ Set.SurjOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      (sectorSet α) (Set.range (Nat.cast : ℕ → ℝ)) := by
  intro hsurj
  obtain ⟨C_sub, hC_nn, hbound⟩ := eval_sub_topRayPoly_bound (α := α) f (by omega) hdeg
  obtain ⟨X₀, hX₀_eq⟩ : ∃ n : ℕ, n = Nat.ceil (2 * C_sub / δ) + 1 := ⟨_, rfl⟩
  have hX₀_pos : 1 ≤ X₀ := by rw [hX₀_eq]; omega
  have hX₀_gt : 2 * C_sub / δ < (X₀ : ℝ) := by
    rw [hX₀_eq]; push_cast; linarith [Nat.le_ceil (2 * C_sub / δ)]
  have hlow_cube : ∀ z ∈ sectorSet α, X₀ ≤ z.1 →
      (δ / 2) * (z.1 : ℝ) ^ 3 ≤ MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
    intro z hz hx_ge
    let x : ℝ := (z.1 : ℝ)
    let y : ℝ := (z.2 : ℝ)
    have hx_ge_X₀ : (X₀ : ℝ) ≤ x := Nat.cast_le.mpr hx_ge
    have hx_ge1 : 1 ≤ x := (show (1 : ℝ) ≤ (X₀ : ℝ) by exact_mod_cast hX₀_pos).trans hx_ge_X₀
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
    have hy_nn : 0 ≤ y := Nat.cast_nonneg z.2
    have hθ_mem : y / x ∈ Set.Icc 0 α :=
      ⟨div_nonneg hy_nn hx_pos.le, (div_le_iff₀ hx_pos).mpr hz⟩
    have htop := htop_ge (y / x) hθ_mem
    have hb := hbound x y hx_ge1 hy_nn hz
    have hf_ge : x ^ d * topRayPoly f d (y / x) - C_sub * x ^ (d - 1) ≤
        MvPolynomial.eval ![x, y] f := by
      linarith [(abs_le.mp hb).1]
    have hC_le : C_sub ≤ (δ / 2) * x := by
      have h1 : 2 * C_sub < δ * (X₀ : ℝ) := by
        rw [mul_comm δ]; exact (div_lt_iff₀ hδ).mp hX₀_gt
      have h2 : δ * (X₀ : ℝ) ≤ δ * x := mul_le_mul_of_nonneg_left hx_ge_X₀ hδ.le
      linarith
    have hxd_split : x ^ d = x * x ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hpow_ge : x ^ 3 ≤ x ^ d := pow_le_pow_right₀ hx_ge1 hd
    have hstep1 : (δ / 2) * x ^ d ≤ x ^ d * topRayPoly f d (y / x) - C_sub * x ^ (d - 1) := by
      have htop_x : δ * x ^ d ≤ x ^ d * topRayPoly f d (y / x) := by
        rw [mul_comm (x ^ d)]; exact mul_le_mul_of_nonneg_right htop (by positivity)
      have hsub_x : C_sub * x ^ (d - 1) ≤ (δ / 2) * x ^ d := by
        rw [hxd_split]
        calc
          C_sub * x ^ (d - 1) ≤ ((δ / 2) * x) * x ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
          _ = (δ / 2) * (x * x ^ (d - 1)) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hpow_ge (by positivity)).trans (hstep1.trans hf_ge)
  let A_int : ℕ := Nat.ceil α + 1
  obtain ⟨K, hK_eq⟩ : ∃ n : ℕ,
    n = max X₀ (Nat.ceil (4 * ((A_int : ℝ) + 1) / δ)) + 2 := ⟨_, rfl⟩
  have hK_ge_X₀ : X₀ ≤ K := by
    rw [hK_eq]; exact (le_max_left _ _).trans (Nat.le_add_right _ 2)
  have hK_pos : 1 ≤ K := hX₀_pos.trans hK_ge_X₀
  have hK_gt_bound : 4 * ((A_int : ℝ) + 1) / δ < (K : ℝ) := by
    have h1 : Nat.ceil (4 * ((A_int : ℝ) + 1) / δ) < K := by
      rw [hK_eq]
      exact lt_of_le_of_lt (le_max_right _ _) (Nat.lt_add_of_pos_right (by decide))
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
  obtain ⟨N, hN_eq⟩ : ∃ n : ℕ, n = Nat.floor ((δ / 4) * (K : ℝ) ^ 3) := ⟨_, rfl⟩
  have hN_nn : 0 ≤ (δ / 4) * (K : ℝ) ^ 3 := by positivity
  have hN_le : (N : ℝ) ≤ (δ / 4) * (K : ℝ) ^ 3 := by rw [hN_eq]; exact Nat.floor_le hN_nn
  have hN_gt : (δ / 4) * (K : ℝ) ^ 3 < (N : ℝ) + 1 := by
    rw [hN_eq]; exact Nat.lt_floor_add_one _
  let Box : Finset (ℕ × ℕ) := (Finset.range K) ×ˢ (Finset.range (A_int * K))
  have hpre_in_box : ∀ n ∈ Finset.range (N + 1),
      ∃ z ∈ Box, MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f = (n : ℝ) := by
    intro n hn_mem
    have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_mem)
    obtain ⟨z, hz_sec, hfz⟩ := hsurj (Set.mem_range_self n)
    dsimp only at hfz
    refine ⟨z, Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, hfz⟩
    · by_contra hx_ge_K
      push Not at hx_ge_K
      have hcube := hlow_cube z hz_sec (hK_ge_X₀.trans hx_ge_K)
      rw [hfz] at hcube
      have hK_le_z : (K : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast hx_ge_K
      have hK3_le : (K : ℝ) ^ 3 ≤ (z.1 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hK_le_z 3
      have h1 : (δ / 2) * (K : ℝ) ^ 3 ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hK3_le (by positivity)).trans hcube
      have hK3_pos : 0 < (K : ℝ) ^ 3 := by positivity
      nlinarith
    · have hx_lt_K : z.1 < K := by
        by_contra hx_ge_K
        push Not at hx_ge_K
        have hcube := hlow_cube z hz_sec (hK_ge_X₀.trans hx_ge_K)
        rw [hfz] at hcube
        have hK_le_z : (K : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast hx_ge_K
        have hK3_le : (K : ℝ) ^ 3 ≤ (z.1 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hK_le_z 3
        have h1 : (δ / 2) * (K : ℝ) ^ 3 ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hK3_le (by positivity)).trans hcube
        have hK3_pos : 0 < (K : ℝ) ^ 3 := by positivity
        nlinarith
      have hz2_lt_r : (z.2 : ℝ) < (A_int : ℝ) * (K : ℝ) := by
        have hα_lt_A : α < (A_int : ℝ) := by
          dsimp [A_int]; push_cast; linarith [Nat.le_ceil α]
        have hx_lt_r : (z.1 : ℝ) < (K : ℝ) := by exact_mod_cast hx_lt_K
        calc
          (z.2 : ℝ) ≤ α * (z.1 : ℝ) := hz_sec
          _ ≤ (A_int : ℝ) * (z.1 : ℝ) :=
            mul_le_mul_of_nonneg_right hα_lt_A.le (Nat.cast_nonneg z.1)
          _ < (A_int : ℝ) * (K : ℝ) :=
            mul_lt_mul_of_pos_left hx_lt_r (by dsimp [A_int]; positivity)
      exact_mod_cast hz2_lt_r
  let φ : ↥(Finset.range (N + 1)) → ↥Box := fun n =>
    ⟨Classical.choose (hpre_in_box n.1 n.2),
      (Classical.choose_spec (hpre_in_box n.1 n.2)).1⟩
  have hφ_inj : Function.Injective φ := by
    intro n₁ n₂ hEq
    have hz_eq : (φ n₁).1 = (φ n₂).1 := congrArg Subtype.val hEq
    have hv₁ : MvPolynomial.eval ![((φ n₁).1.1 : ℝ), ((φ n₁).1.2 : ℝ)] f = (n₁.1 : ℝ) :=
      (Classical.choose_spec (hpre_in_box n₁.1 n₁.2)).2
    have hv₂ : MvPolynomial.eval ![((φ n₂).1.1 : ℝ), ((φ n₂).1.2 : ℝ)] f = (n₂.1 : ℝ) :=
      (Classical.choose_spec (hpre_in_box n₂.1 n₂.2)).2
    rw [hz_eq, hv₂] at hv₁
    exact Subtype.ext (by exact_mod_cast hv₁.symm)
  have hcard_le := Fintype.card_le_of_injective φ hφ_inj
  simp only [Fintype.card_coe, Finset.card_range, Box, Finset.card_product] at hcard_le
  have hcard_r : (N : ℝ) + 1 ≤ (A_int : ℝ) * (K : ℝ) ^ 2 := by
    have hr : ((N + 1 : ℕ) : ℝ) ≤ ((K * (A_int * K) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    push_cast at hr
    linarith [show (K : ℝ) * ((A_int : ℝ) * (K : ℝ)) = (A_int : ℝ) * (K : ℝ) ^ 2 by ring]
  have hδK : 4 * ((A_int : ℝ) + 1) < δ * (K : ℝ) := by
    rw [mul_comm δ]; exact (div_lt_iff₀ hδ).mp hK_gt_bound
  have hK2_pos : 0 < (K : ℝ) ^ 2 := by positivity
  have hstrict : (A_int : ℝ) * (K : ℝ) ^ 2 < (δ / 4) * (K : ℝ) ^ 3 := by
    have : ((A_int : ℝ) + 1) * (K : ℝ) ^ 2 < ((δ / 4) * (K : ℝ)) * (K : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) hK2_pos
    nlinarith
  linarith

/-- **All-Degree `d ≥ 3` Cone-Vanishing Barrier on `SectorPacking`**:
For every polynomial `f` of total degree `d ≥ 3` bijecting `sectorSet α` (`0 < α`) onto `ℕ`, its
top homogeneous ray polynomial `topRayPoly f f.totalDegree` is non-negative across `[0, α]` and
must vanish at some ray slope `θ₀ ∈ [0, α]`. -/
theorem higher_degree_sectorPacking_forces_cone_zero {α : ℝ} (hα : 0 < α)
    (f : MvPolynomial (Fin 2) ℝ) (hd : 3 ≤ f.totalDegree)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      (sectorSet α) (Set.range (Nat.cast : ℕ → ℝ))) :
    (∀ θ ∈ Set.Icc 0 α, 0 ≤ topRayPoly f f.totalDegree θ) ∧
      (∃ θ₀ ∈ Set.Icc 0 α, topRayPoly f f.totalDegree θ₀ = 0) := by
  have hnn_eval : ∀ z ∈ sectorSet α, 0 ≤ MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
    intro z hz
    obtain ⟨n, hn⟩ := hbij.mapsTo hz
    dsimp only at hn
    rw [← hn]
    exact Nat.cast_nonneg n
  have hnn_top := higher_degree_topRayPoly_nonneg hα f (by omega) rfl hnn_eval
  refine ⟨hnn_top, ?_⟩
  have hne_Icc : (Set.Icc 0 α).Nonempty := Set.nonempty_Icc.mpr hα.le
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hne_Icc (topRayPoly_continuous f f.totalDegree).continuousOn
  refine ⟨θ₀, hθ₀_mem, ?_⟩
  have hge0 : 0 ≤ topRayPoly f f.totalDegree θ₀ := hnn_top θ₀ hθ₀_mem
  by_contra hne0
  have hpos : 0 < topRayPoly f f.totalDegree θ₀ := lt_of_le_of_ne hge0 (Ne.symm hne0)
  have hmin_all : ∀ θ ∈ Set.Icc 0 α,
      topRayPoly f f.totalDegree θ₀ ≤ topRayPoly f f.totalDegree θ :=
    isMinOn_iff.mp hθ₀_min
  exact higher_degree_pos_top_part_not_surjOn_sector hα f hd rfl hpos hmin_all hbij.surjOn

end TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew
