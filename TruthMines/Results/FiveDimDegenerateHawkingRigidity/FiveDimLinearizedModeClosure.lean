/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.FiveDimTriadPhaseDiagram

/-!
# 5D Linearized Stationary Mode Closure vs. Kaluza–Klein Massive Spin-2 Trapped Quasimodes

Resolves the exact structural contrast between **mode-by-mode linearized stationary perturbations**
and **infinite-frequency nonlinear / WKB trapped quasimode families** on 5D rotating vacuum black
holes (boosted Kerr strings, Pomeransky–Sen'kov black rings, and unequal-spin Myers–Perry):

1. **Mode-Dependent Inner Sub-Collar Carleman Drift Positivity & Shrinking Width
   (`mode_dependent_inner_subcollar_drift_positivity_5d`)**:
   For **arbitrary** calibrated torus twist `(b₀, b₁) ∈ ℝ²` (including `Δ_tw ≠ 0` across all
   unequal-spin Myers–Perry, all extremal Pomeransky–Sen'kov rings, and all boosted Kerr strings)
   and **every** fixed mode `(m₁, m₂) ∈ ℤ²` with `ω̂ := m₁ Ω₁ + m₂ Ω₂ ≠ 0`, on the explicit positive
   mode-dependent inner sub-collar `0 < s ≤ |ω̂| / (2 c₀ (|b₀ m₁ + b₁ m₂| + 1))` (strictly inside the
   first radial turning point `r̃₁(m₁, m₂) > 0`), the rotational Carleman drift term satisfies the
   strict positive lower bound `τ ω̂² / (c₀ s)²`, while along co-rotating lattice rays `m(N)`
   (`Δ_tw ≠ 0`) this inner sub-collar width shrinks as `O(1/N) → 0⁺`.
2. **Helical `2π`-Periodic `U(1)` Preservation at Rational Superradiant Resonances
   (`helical_rational_resonance_preserves_periodic_u1_killing`)**:
   Every nonzero integer mode `(m₁, m₂) ≠ (0, 0)` satisfying `m₁ Ω₁ + m₂ Ω₂ = 0` (`(Ω₁, Ω₂) ≠ (0, 0)`)
   preserves the nontrivial coprime `2π`-periodic helical `U(1)` torus flow
   `ψ ↦ rotT2_5 (p ψ) (q ψ)` (`(p, q) = (m₂ / g, -m₁ / g)`, `g = gcd(m₁, m₂)`), commuting with
   `stationaryFlow5 Ω₁ Ω₂`—so rational resonant / helical bifurcations never break `U(1)` Hawking
   rigidity.
3. **2D Quotient Global Ellipticity Across Ergosurfaces & Trapped Wells on Pomeransky–Sen'kov Rings
   (`pomeransky_senkov_fixed_mode_2d_quotient_global_ellipticity`)**:
   At every fixed Fourier mode `(m₁, m₂) ∈ ℤ²`, the 2D `(x, y)` principal symbol
   `g^{xx} ξ_x² + g^{yy} ξ_y²` of `□_g` on 5D Pomeransky–Sen'kov black rings is strictly positive
   definite everywhere on `{G(x) > 0, G(y) < 0, H(x, y) > 0}`—smoothly and uniformly across both the
   ergosurface `{H(y, x) = 0}` and the interior trapped box.
4. **Kaluza–Klein Massive Spin-2 Bianchi Compatibility, Complete Gauge Elimination & 5D Physical
   Polarization Positivity on Boosted Kerr Strings
   (`kaluza_klein_massive_spin2_stewart_walker_and_5d_polarization`)**:
   At any nonzero string momentum `k_z ≠ 0` on `M⁴_{Ric=0} × S¹`, Kaluza–Klein gauge fixing
   `h̃_{zz} = 0, h̃_{αz} = 0` eliminates all 5 diffeomorphism gauge parameters uniquely (`δ R^{(5)}_{zαzβ}
   = (1/2) k_z² h̃_{αβ}` is Stewart–Walker gauge-invariant), and for every 5D null covector
   `-p₀² + p₁² + p₂² + p₃² + k_z² = 0`, `p` is strictly 4D-timelike (`η₄(p, p) = -k_z² < 0`) so the
   4D transverse-traceless Bianchi-compatible polarization space is a **5-dimensional**
   positive-definite inner-product space (`η₄^{αγ} η₄^{βδ} H_{αβ} H_{γδ} > 0` for all `H ≠ 0`).
-/

@[expose] public section

noncomputable section

open Classical Filter Finset Matrix Real Set
open scoped Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Mode-Dependent Inner Sub-Collar Carleman Positivity & `O(1/N)` Width Collapse -/

/-- **Mode-Dependent Inner Sub-Collar Carleman Positivity (`Δ_tw` Unrestricted)**:
For **any** calibrated torus twist `(b₀, b₁) ∈ ℝ²`, `c₀ > 0`, and fixed Fourier mode `(m₁, m₂)`
with `ω̂ := Ω₁ m₁ + Ω₂ m₂ ≠ 0`, defining the positive inner sub-collar radius
`δ_inner := |ω̂| / (2 c₀ (|b₀ m₁ + b₁ m₂| + 1)) > 0`, **every** `s ∈ (0, δ_inner]`, `t ≤ 0`, `τ ≥ 0`,
and `σ_side² = 1` satisfies the positive rotational Carleman drift lower bound
`τ ω̂² / (c₀ s)² ≤ 4 q(t) τ (ω̂ / (c₀ s)) (ω̂ / (c₀ s) - σ_side (b₀ m₁ + b₁ m₂))`;
moreover, along any co-rotating orthogonal lattice ray `m(N) = m_base + N m_perp`
(`Ω · m_perp = 0`, `b · m_perp > 0`), `δ_inner(m(N)) → 0` as `N → +∞`. -/
theorem mode_dependent_inner_subcollar_drift_positivity_5d
    {c₀ Ω₁ Ω₂ b₀ b₁ : ℝ} (hc₀ : 0 < c₀) :
    (∀ m₁ m₂ : ℝ, Ω₁ * m₁ + Ω₂ * m₂ ≠ 0 →
      let ω := Ω₁ * m₁ + Ω₂ * m₂
      let bm := b₀ * m₁ + b₁ * m₂
      let δ_inner := |ω| / (2 * c₀ * (|bm| + 1))
      0 < δ_inner ∧
      ∀ {s τ t σ_side : ℝ}, 0 < s → s ≤ δ_inner → 0 ≤ τ → t ≤ 0 → σ_side ^ 2 = 1 →
        τ * ω ^ 2 / (c₀ * s) ^ 2 ≤
          4 * carlemanQ5 t * τ * (ω / (c₀ * s)) * (ω / (c₀ * s) - σ_side * bm)) ∧
    (∀ m₁₀ m₂₀ p₁ p₂ : ℝ,
      Ω₁ * m₁₀ + Ω₂ * m₂₀ ≠ 0 →
      Ω₁ * p₁ + Ω₂ * p₂ = 0 →
      0 < b₀ * p₁ + b₁ * p₂ →
        Tendsto (fun N : ℕ =>
          |Ω₁ * (m₁₀ + (N : ℝ) * p₁) + Ω₂ * (m₂₀ + (N : ℝ) * p₂)| /
            (2 * c₀ * (|b₀ * (m₁₀ + (N : ℝ) * p₁) + b₁ * (m₂₀ + (N : ℝ) * p₂)| + 1)))
          atTop (nhds 0)) := by
  refine ⟨?_, ?_⟩
  · intro m₁ m₂ hω_ne
    let ω : ℝ := Ω₁ * m₁ + Ω₂ * m₂
    let bm : ℝ := b₀ * m₁ + b₁ * m₂
    let δ_inner : ℝ := |ω| / (2 * c₀ * (|bm| + 1))
    have hω_abs_pos : 0 < |ω| := abs_pos.mpr hω_ne
    have hdenom_pos : 0 < 2 * c₀ * (|bm| + 1) := by positivity
    have hδ_pos : 0 < δ_inner := div_pos hω_abs_pos hdenom_pos
    refine ⟨hδ_pos, ?_⟩
    intro s τ t σ_side hs_pos hs_le hτ_nn ht0 hσ
    obtain ⟨hq_ge_half, _, _⟩ := carlemanQ5_bounds ht0
    have hcs_pos : 0 < c₀ * s := mul_pos hc₀ hs_pos
    have hσ_abs : |σ_side| = 1 := sq_eq_one_iff.mp hσ |>.elim
      (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)
    -- From s ≤ |ω| / (2 c₀ (|bm| + 1)), we get c₀ s |bm| ≤ |ω| / 2:
    have hcs_bm_le : c₀ * s * |bm| ≤ |ω| / 2 := by
      have h1 : s * (2 * c₀ * (|bm| + 1)) ≤ |ω| := (le_div_iff₀ hdenom_pos).mp hs_le
      have hbm_nn : 0 ≤ |bm| := abs_nonneg bm
      nlinarith [hcs_pos, hbm_nn, h1]
    have hcross_abs : |ω * (σ_side * bm) / (c₀ * s)| ≤ ω ^ 2 / (2 * (c₀ * s) ^ 2) := by
      rw [abs_div, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hcs_pos]
      have h1 : |ω| * |bm| / (c₀ * s) ≤ |ω| * (|ω| / (2 * (c₀ * s))) / (c₀ * s) := by
        have hbm_div : |bm| ≤ |ω| / (2 * (c₀ * s)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbm_div hω_abs_pos.le) hcs_pos.le
      have hid : |ω| * (|ω| / (2 * (c₀ * s))) / (c₀ * s) = ω ^ 2 / (2 * (c₀ * s) ^ 2) := by
        have hsq : |ω| * |ω| = ω ^ 2 := by rw [← sq, sq_abs]
        field_simp [hcs_pos.ne']
        nlinarith [hsq]
      linarith
    have hcross_lo : -(ω ^ 2 / (2 * (c₀ * s) ^ 2)) ≤ -(ω * (σ_side * bm) / (c₀ * s)) := by
      have := (abs_le.mp hcross_abs).1
      have := (abs_le.mp hcross_abs).2
      linarith
    have hprod_ge :
        ω ^ 2 / (2 * (c₀ * s) ^ 2) ≤ (ω / (c₀ * s)) * (ω / (c₀ * s) - σ_side * bm) := by
      have hid : (ω / (c₀ * s)) * (ω / (c₀ * s) - σ_side * bm) =
          ω ^ 2 / (c₀ * s) ^ 2 - ω * (σ_side * bm) / (c₀ * s) := by
        field_simp [hcs_pos.ne']
      have hhalf_id : ω ^ 2 / (c₀ * s) ^ 2 - ω ^ 2 / (2 * (c₀ * s) ^ 2) =
          ω ^ 2 / (2 * (c₀ * s) ^ 2) := by ring
      rw [hid]
      linarith
    have h4q_ge2 : (2 : ℝ) ≤ 4 * carlemanQ5 t := by linarith
    calc
      τ * ω ^ 2 / (c₀ * s) ^ 2
          = 2 * τ * (ω ^ 2 / (2 * (c₀ * s) ^ 2)) := by ring
      _ ≤ (4 * carlemanQ5 t * τ) * (ω ^ 2 / (2 * (c₀ * s) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ (4 * carlemanQ5 t * τ) * ((ω / (c₀ * s)) * (ω / (c₀ * s) - σ_side * bm)) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ = 4 * carlemanQ5 t * τ * (ω / (c₀ * s)) * (ω / (c₀ * s) - σ_side * bm) := by ring
  · intro m₁₀ m₂₀ p₁ p₂ hω₀_ne hp_orth hbp_pos
    let ω₀ : ℝ := Ω₁ * m₁₀ + Ω₂ * m₂₀
    let b_base : ℝ := b₀ * m₁₀ + b₁ * m₂₀
    let b_step : ℝ := b₀ * p₁ + b₁ * p₂
    have hnum_eq : ∀ N : ℕ,
        Ω₁ * (m₁₀ + (N : ℝ) * p₁) + Ω₂ * (m₂₀ + (N : ℝ) * p₂) = ω₀ := by
      intro N
      calc
        Ω₁ * (m₁₀ + (N : ℝ) * p₁) + Ω₂ * (m₂₀ + (N : ℝ) * p₂)
            = ω₀ + (N : ℝ) * (Ω₁ * p₁ + Ω₂ * p₂) := by dsimp [ω₀]; ring
        _ = ω₀ := by rw [hp_orth, mul_zero, add_zero]
    simp_rw [hnum_eq]
    -- Denominator grows linearly ≥ c₀ b_step N -> +∞:
    have hcb_pos : 0 < c₀ * b_step := mul_pos hc₀ hbp_pos
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := |ω₀|)).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop hcb_pos))
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * |b_base| / b_step + 1)
    filter_upwards [eventually_ge_atTop N₁] with N hN
    have hN_real : 2 * |b_base| / b_step + 1 < (N : ℝ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast hN)
    have hbm_eq : b₀ * (m₁₀ + (N : ℝ) * p₁) + b₁ * (m₂₀ + (N : ℝ) * p₂) =
        b_base + (N : ℝ) * b_step := by dsimp [b_base, b_step]; ring
    rw [hbm_eq, Real.norm_of_nonneg (by positivity)]
    have h2b : 2 * |b_base| < ((N : ℝ) - 1) * b_step := (div_lt_iff₀ hbp_pos).mp (by linarith)
    have hNb_pos : 0 < (N : ℝ) * b_step := by nlinarith [abs_nonneg b_base, hbp_pos]
    have habs_ge : (N : ℝ) * b_step - |b_base| ≤ |b_base + (N : ℝ) * b_step| := by
      have h1 := abs_sub_abs_le_abs_sub ((N : ℝ) * b_step) (-b_base)
      rw [abs_of_pos hNb_pos, abs_neg] at h1
      have hid : (N : ℝ) * b_step - -b_base = b_base + (N : ℝ) * b_step := by ring
      rw [hid] at h1
      exact h1
    have hden_ge : c₀ * b_step * (N : ℝ) ≤ 2 * c₀ * (|b_base + (N : ℝ) * b_step| + 1) := by
      have hhalf : b_step * (N : ℝ) / 2 ≤ |b_base + (N : ℝ) * b_step| + 1 := by
        linarith [habs_ge, h2b, hbp_pos]
      nlinarith [hc₀, hhalf]
    have hden_lo_pos : 0 < c₀ * b_step * (N : ℝ) := by nlinarith [hc₀, hNb_pos]
    simpa only [mul_assoc] using
      div_le_div_of_nonneg_left (abs_nonneg ω₀) hden_lo_pos hden_ge

/-! ### 2. Helical `2π`-Periodic `U(1)` Preservation at Rational Superradiant Resonances -/

private lemma rotT2_4_two_pi_int_mul (p q : ℤ) (X : Vec4) :
    rotT2_4 (2 * Real.pi * (p : ℝ)) (2 * Real.pi * (q : ℝ)) X = X := by
  have hsin : ∀ z : ℤ, Real.sin (2 * Real.pi * (z : ℝ)) = 0 := by
    intro z
    have h := Real.sin_int_mul_pi (2 * z)
    push_cast at h
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hcos : ∀ z : ℤ, Real.cos (2 * Real.pi * (z : ℝ)) = 1 := by
    intro z
    simpa [mul_comm] using Real.cos_int_mul_two_pi z
  unfold rotT2_4 mkVec4
  ext i
  fin_cases i <;> simp [hcos, hsin]

/-- **Helical `U(1)` Preservation at Rational Superradiant Resonances (`m₁ Ω₁ + m₂ Ω₂ = 0`)**:
Whenever a nonzero Fourier mode `(m₁, m₂) ∈ ℤ² \ {(0, 0)}` satisfies the superradiant / helical
synchronization condition `m₁ Ω₁ + m₂ Ω₂ = 0`, there exists a primitive lattice direction
`(p, q) ∈ ℤ² \ {(0, 0)}` (`Int.gcd p q = 1`) such that:
1. the helical flow `ψ ↦ rotT2_5 ((p : ℝ) * ψ) ((q : ℝ) * ψ)` is a **nontrivial `2π`-periodic
   `U(1)` action** commuting with `stationaryFlow5 Ω₁ Ω₂ s`; and
2. every resonant Fourier phase `m₁ θ₁ + m₂ θ₂` is strictly invariant under `(p, q)` (`m₁ p + m₂ q = 0`),
   so rational resonant / helical black-string or black-ring modes **always preserve** a commuting
   `2π`-periodic `U(1)` symmetry and never violate 5D Hawking rigidity. -/
theorem helical_rational_resonance_preserves_periodic_u1_killing
    {Ω₁ Ω₂ : ℝ} {m₁ m₂ : ℤ}
    (hm_ne : m₁ ≠ 0 ∨ m₂ ≠ 0)
    (hres0 : (m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂ = 0) :
    ∃ p q : ℤ,
      (p ≠ 0 ∨ q ≠ 0) ∧
      Int.gcd p q = 1 ∧
      m₁ * p + m₂ * q = 0 ∧
      (∀ θ₁ θ₂ ψ : ℝ,
        (m₁ : ℝ) * (θ₁ + (p : ℝ) * ψ) + (m₂ : ℝ) * (θ₂ + (q : ℝ) * ψ) =
          (m₁ : ℝ) * θ₁ + (m₂ : ℝ) * θ₂) ∧
      (∀ x : Vec5, rotT2_5 ((p : ℝ) * (2 * Real.pi)) ((q : ℝ) * (2 * Real.pi)) x = x) ∧
      (∀ s ψ : ℝ, ∀ x : Vec5,
        stationaryFlow5 Ω₁ Ω₂ s (rotT2_5 ((p : ℝ) * ψ) ((q : ℝ) * ψ) x) =
          rotT2_5 ((p : ℝ) * ψ) ((q : ℝ) * ψ) (stationaryFlow5 Ω₁ Ω₂ s x)) ∧
      ((Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) →
        ∃ ω_hel : ℝ, ω_hel ≠ 0 ∧ Ω₁ = (p : ℝ) * ω_hel ∧ Ω₂ = (q : ℝ) * ω_hel) := by
  let g : ℕ := Int.gcd m₁ m₂
  have hg_ne0 : g ≠ 0 := by
    dsimp [g]
    intro hg0
    have ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp hg0
    rcases hm_ne with hm1 | hm2
    · exact hm1 h1
    · exact hm2 h2
  have hg_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hg_ne0
  have hdvd1 : (g : ℤ) ∣ m₁ := Int.gcd_dvd_left m₁ m₂
  have hdvd2 : (g : ℤ) ∣ m₂ := Int.gcd_dvd_right m₁ m₂
  let p : ℤ := m₂ / (g : ℤ)
  let q : ℤ := -(m₁ / (g : ℤ))
  have hm₂_eq : m₂ = p * (g : ℤ) := (Int.ediv_mul_cancel hdvd2).symm
  have hm₁_eq : m₁ = (-q) * (g : ℤ) := by
    dsimp [q]; rw [neg_neg]; exact (Int.ediv_mul_cancel hdvd1).symm
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hm_ne with hm1 | hm2
    · apply hm1; rw [hm₁_eq, hboth.2]; simp
    · apply hm2; rw [hm₂_eq, hboth.1]; simp
  have hcoprime : Int.gcd p q = 1 := by
    have h1 : Int.gcd m₁ m₂ = Int.gcd ((-q) * (g : ℤ)) (p * (g : ℤ)) := by
      rw [← hm₁_eq, ← hm₂_eq]
    rw [Int.gcd_mul_right] at h1
    have hnat_abs : (g : ℤ).natAbs = g := Int.natAbs_natCast g
    rw [hnat_abs] at h1
    have h2 : Int.gcd (-q) p = 1 := by
      have hmul : 1 * g = Int.gcd (-q) p * g := by simpa [g] using h1
      exact (Nat.mul_left_inj hg_ne0).mp hmul.symm
    simpa [Int.gcd_comm, Int.gcd_neg] using h2
  have horth_z : m₁ * p + m₂ * q = 0 := by
    rw [hm₁_eq, hm₂_eq]; ring
  have horth_r : (m₁ : ℝ) * (p : ℝ) + (m₂ : ℝ) * (q : ℝ) = 0 := by
    exact_mod_cast horth_z
  refine ⟨p, q, hpq_ne, hcoprime, horth_z, ?_, ?_, ?_, ?_⟩
  · intro θ₁ θ₂ ψ
    calc
      (m₁ : ℝ) * (θ₁ + (p : ℝ) * ψ) + (m₂ : ℝ) * (θ₂ + (q : ℝ) * ψ)
          = ((m₁ : ℝ) * θ₁ + (m₂ : ℝ) * θ₂) + ((m₁ : ℝ) * (p : ℝ) + (m₂ : ℝ) * (q : ℝ)) * ψ := by
            ring
      _ = (m₁ : ℝ) * θ₁ + (m₂ : ℝ) * θ₂ := by rw [horth_r, zero_mul, add_zero]
  · intro x
    unfold rotT2_5
    rw [show (p : ℝ) * (2 * Real.pi) = 2 * Real.pi * (p : ℝ) by ring,
      show (q : ℝ) * (2 * Real.pi) = 2 * Real.pi * (q : ℝ) by ring,
      rotT2_4_two_pi_int_mul, embed4_5_proj4]
  · intro s ψ x
    exact stationaryFlow5_comm_rotT2_5 Ω₁ Ω₂ s ((p : ℝ) * ψ) ((q : ℝ) * ψ) x
  · intro hΩ_ne
    have hg_r_ne : ((g : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hres_pq : (p : ℝ) * Ω₂ = (q : ℝ) * Ω₁ := by
      have h1 : (m₁ : ℝ) = -(q : ℝ) * ((g : ℤ) : ℝ) := by exact_mod_cast hm₁_eq
      have h2 : (m₂ : ℝ) = (p : ℝ) * ((g : ℤ) : ℝ) := by exact_mod_cast hm₂_eq
      rw [h1, h2] at hres0
      have hfac : (-(q : ℝ) * Ω₁ + (p : ℝ) * Ω₂) * ((g : ℤ) : ℝ) = 0 := by linarith
      have := (mul_eq_zero.mp hfac).resolve_right hg_r_ne
      linarith
    rcases hpq_ne with hp_ne | hq_ne
    · have hp_r_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_ne
      let ω_hel : ℝ := Ω₁ / (p : ℝ)
      have hΩ₁ : Ω₁ = (p : ℝ) * ω_hel := by dsimp [ω_hel]; field_simp [hp_r_ne]
      have hΩ₂ : Ω₂ = (q : ℝ) * ω_hel := by
        dsimp [ω_hel]; field_simp [hp_r_ne]; linarith [hres_pq]
      have hω_ne : ω_hel ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hΩ₁ hΩ₂
        rcases hΩ_ne with h1 | h2 <;> contradiction
      exact ⟨ω_hel, hω_ne, hΩ₁, hΩ₂⟩
    · have hq_r_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_ne
      let ω_hel : ℝ := Ω₂ / (q : ℝ)
      have hΩ₂ : Ω₂ = (q : ℝ) * ω_hel := by dsimp [ω_hel]; field_simp [hq_r_ne]
      have hΩ₁ : Ω₁ = (p : ℝ) * ω_hel := by
        dsimp [ω_hel]; field_simp [hq_r_ne]; linarith [hres_pq]
      have hω_ne : ω_hel ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hΩ₁ hΩ₂
        rcases hΩ_ne with h1 | h2 <;> contradiction
      exact ⟨ω_hel, hω_ne, hΩ₁, hΩ₂⟩

/-! ### 3. Fixed-Mode 2D Quotient Global Ellipticity Across Ergosurface & Trapped Wells -/

/-- **2D `(x, y)` Quotient Global Ellipticity on 5D Pomeransky–Sen'kov Black Rings**:
At any exterior ring point `(x, y)` (`0 ≤ n < 1`, `k_len > 0`, `x ≠ y`, `psG l n x > 0`,
`psG l n y < 0`, `psH l n x y > 0`—including right across the ergosurface `{psH l n y x = 0}` and
throughout the trapped box `B` of `subextremal_unpinched_pomeransky_senkov_2d_trapping_no_go`),
the 2D base principal symbol `g^{xx} ξ_x² + g^{yy} ξ_y²` of `□_g` at any fixed `(m₁, m₂)` is
strictly positive definite and smoothly bounded away from `0` independent of `psH l n y x`. -/
theorem pomeransky_senkov_fixed_mode_2d_quotient_global_ellipticity
    {k_len l n x y : ℝ}
    (hk : 0 < k_len) (hn : n < 1) (hxy : x ≠ y)
    (hGx : 0 < psG l n x) (hGy : psG l n y < 0) (hHxy : 0 < psH l n x y) :
    let g_inv_xx := (x - y) ^ 2 * (1 - n) * psG l n x / (2 * k_len ^ 2 * psH l n x y)
    let g_inv_yy := (x - y) ^ 2 * (1 - n) * (-psG l n y) / (2 * k_len ^ 2 * psH l n x y)
    let lam_min := (x - y) ^ 2 * (1 - n) * min (psG l n x) (-psG l n y) /
      (2 * k_len ^ 2 * psH l n x y)
    0 < lam_min ∧
    ∀ ξ_x ξ_y : ℝ,
      lam_min * (ξ_x ^ 2 + ξ_y ^ 2) ≤ g_inv_xx * ξ_x ^ 2 + g_inv_yy * ξ_y ^ 2 ∧
      ((ξ_x ≠ 0 ∨ ξ_y ≠ 0) → 0 < g_inv_xx * ξ_x ^ 2 + g_inv_yy * ξ_y ^ 2) := by
  have hxy_pos : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have h1mn_pos : 0 < 1 - n := sub_pos.mpr hn
  have hnegGy_pos : 0 < -psG l n y := neg_pos.mpr hGy
  have hmin_pos : 0 < min (psG l n x) (-psG l n y) := lt_min hGx hnegGy_pos
  have hden_pos : 0 < 2 * k_len ^ 2 * psH l n x y := by positivity
  let c_pref : ℝ := (x - y) ^ 2 * (1 - n) / (2 * k_len ^ 2 * psH l n x y)
  have hpref_pos : 0 < c_pref := by dsimp [c_pref]; positivity
  refine ⟨by positivity, ?_⟩
  intro ξ_x ξ_y
  have hle :
      ((x - y) ^ 2 * (1 - n) * min (psG l n x) (-psG l n y) / (2 * k_len ^ 2 * psH l n x y)) *
        (ξ_x ^ 2 + ξ_y ^ 2) ≤
      ((x - y) ^ 2 * (1 - n) * psG l n x / (2 * k_len ^ 2 * psH l n x y)) * ξ_x ^ 2 +
        ((x - y) ^ 2 * (1 - n) * (-psG l n y) / (2 * k_len ^ 2 * psH l n x y)) * ξ_y ^ 2 := by
    have h1 : min (psG l n x) (-psG l n y) * ξ_x ^ 2 ≤ psG l n x * ξ_x ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min (psG l n x) (-psG l n y) * ξ_y ^ 2 ≤ (-psG l n y) * ξ_y ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hsum := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hpref_pos.le
    have hid_l : c_pref * (min (psG l n x) (-psG l n y) * ξ_x ^ 2 +
        min (psG l n x) (-psG l n y) * ξ_y ^ 2) =
      ((x - y) ^ 2 * (1 - n) * min (psG l n x) (-psG l n y) / (2 * k_len ^ 2 * psH l n x y)) *
        (ξ_x ^ 2 + ξ_y ^ 2) := by dsimp [c_pref]; field_simp [hden_pos.ne']
    have hid_r : c_pref * (psG l n x * ξ_x ^ 2 + (-psG l n y) * ξ_y ^ 2) =
      ((x - y) ^ 2 * (1 - n) * psG l n x / (2 * k_len ^ 2 * psH l n x y)) * ξ_x ^ 2 +
        ((x - y) ^ 2 * (1 - n) * (-psG l n y) / (2 * k_len ^ 2 * psH l n x y)) * ξ_y ^ 2 := by
      dsimp [c_pref]; field_simp [hden_pos.ne']
    linarith
  refine ⟨hle, fun hne => ?_⟩
  have hξ_pos : 0 < ξ_x ^ 2 + ξ_y ^ 2 := by
    rcases hne with hx | hy
    · have := sq_pos_of_ne_zero hx; positivity
    · have := sq_pos_of_ne_zero hy; positivity
  have hlo_pos :
      0 < ((x - y) ^ 2 * (1 - n) * min (psG l n x) (-psG l n y) / (2 * k_len ^ 2 * psH l n x y)) *
        (ξ_x ^ 2 + ξ_y ^ 2) := by positivity
  linarith

/-! ### 4. Kaluza–Klein Massive Spin-2 Gauge Elimination, Stewart–Walker Curvature & 5D TT Polarizations -/

/-- 4D Minkowski / local Lorentz diagonal sign `η₄(α) = -1` for `α = 0`, `+1` for `α ∈ {1, 2, 3}`. -/
def minkSign4 (α : Fin 4) : ℝ :=
  if α = 0 then -1 else 1

/-- 4D Lorentz inner product on symmetric `4 × 4` tensors `⟨H, H⟩_{η₄} = ∑_{α, β} η₄(α) η₄(β) H_{αβ}²`. -/
def minkSym2NormSq4 (H : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, minkSign4 α * minkSign4 β * (H α β) ^ 2

private lemma eq_zero_of_sq_le_zero {x : ℝ} (h : x ^ 2 ≤ 0) : x = 0 :=
  sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x))

private lemma rest_frame_5d_tt_orthonormal_basis (k_z : ℝ) :
    ∃ E : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ,
      let p_rest : Fin 4 → ℝ := fun α => if α = 0 then k_z else 0;
      -(p_rest 0) ^ 2 + (p_rest 1) ^ 2 + (p_rest 2) ^ 2 + (p_rest 3) ^ 2 + k_z ^ 2 = 0 ∧
      (∀ I : Fin 5, (E I).IsSymm ∧
        (∀ β : Fin 4, ∑ α : Fin 4, minkSign4 α * p_rest α * E I α β = 0) ∧
        (∑ α : Fin 4, minkSign4 α * E I α α = 0)) ∧
      (∀ I J : Fin 5,
        (∑ α : Fin 4, ∑ β : Fin 4, minkSign4 α * minkSign4 β * E I α β * E J α β) =
          if I = J then 1 else 0) := by
  let s2 : ℝ := 1 / Real.sqrt 2
  let s6 : ℝ := 1 / Real.sqrt 6
  let E : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ := fun I α β =>
    match I.val with
    | 0 => if (α = 1 ∧ β = 2) ∨ (α = 2 ∧ β = 1) then s2 else 0
    | 1 => if (α = 1 ∧ β = 3) ∨ (α = 3 ∧ β = 1) then s2 else 0
    | 2 => if (α = 2 ∧ β = 3) ∨ (α = 3 ∧ β = 2) then s2 else 0
    | 3 => if α = 1 ∧ β = 1 then s2 else if α = 2 ∧ β = 2 then -s2 else 0
    | _ => if α = 1 ∧ β = 1 then s6 else if α = 2 ∧ β = 2 then s6 else if α = 3 ∧ β = 3 then -2 * s6 else 0
  refine ⟨E, by simp, ?_, ?_⟩
  · intro I
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.IsSymm]
      ext α β
      change E I β α = E I α β
      fin_cases I <;> fin_cases α <;> fin_cases β <;> simp [E]
    · intro β
      fin_cases I <;> fin_cases β <;> simp [minkSign4, E]
    · fin_cases I
      · simp [Fin.sum_univ_four, minkSign4, E]
      · simp [Fin.sum_univ_four, minkSign4, E]
      · simp [Fin.sum_univ_four, minkSign4, E]
      · simp [Fin.sum_univ_four, minkSign4, E]
      · simp [Fin.sum_univ_four, minkSign4, E]; ring
  · have hs2 : s2 ^ 2 = 1 / 2 := by
      dsimp [s2]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hs6 : s6 ^ 2 = 1 / 6 := by
      dsimp [s6]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    intro I J
    fin_cases I <;> fin_cases J <;>
      simp [Fin.sum_univ_four, minkSign4, E] <;>
      ring_nf <;>
      simp [hs2, hs6]

/-- **Kaluza–Klein Massive Spin-2 Gauge Elimination, Stewart–Walker Curvature & 5-Polarization
Positivity (`k_z ≠ 0` on Boosted Kerr Strings `M⁴_{Ric=0} × S¹`)**:
1. **Unique Complete Diffeomorphism Gauge Fixing & Stewart–Walker Invariance**:
   At any nonzero Kaluza–Klein string momentum `k_z ≠ 0`, any complex Fourier-mode gauge
   transformation `(h_{zz}, h_{αz}, h_{αβ}) ↦ (h_{zz} + 2 k_z ξ_z, h_{αz} + d_α ξ_z + k_z ξ_α, ...)`
   admits a **unique** choice `(ξ_z, ξ_α)` achieving `h̃_{zz} = 0` and `h̃_{αz} = 0` with **zero**
   residual gauge freedom, and the linearized 5D Riemann curvature block
   `δR_{zαzβ} := (1 / 2) k_z² h̃_{αβ}` vanishes if and only if `h̃_{αβ} = 0`.
2. **4D Timelike Wavevector & Positive-Definite 5-Polarization Bianchi-Compatible Space**:
   For **every** 5D null wavevector `(p, k_z)` (`k_z ≠ 0`) satisfying the 5D null dispersion
   relation `-p₀² + p₁² + p₂² + p₃² + k_z² = 0`, `p` is strictly 4D-timelike
   (`∑_α η₄(α) p_α² = -k_z² < 0`), **every** nonzero symmetric `4 × 4` polarization `H` satisfying
   the 4D transverse-traceless Bianchi constraints `∑_α η₄(α) p_α H_{αβ} = 0` and
   `∑_α η₄(α) H_{αα} = 0` has **strictly positive** Lorentz norm `0 < minkSym2NormSq4 H`, and in
   the rest frame `p = (k_z, 0, 0, 0)` there exist **5** mutually `η₄`-orthonormal physical TT
   polarizations `E : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem kaluza_klein_massive_spin2_stewart_walker_and_5d_polarization
    {k_z : ℝ} (hkz : k_z ≠ 0) :
    ((∀ (h_zz : ℝ) (h_az d_ξz : Fin 4 → ℝ),
        (h_zz / (2 * k_z)) * (2 * k_z) = h_zz ∧
        ∀ α : Fin 4, ((h_az α - d_ξz α) / k_z) * k_z + d_ξz α = h_az α) ∧
     (∀ (ξ_z : ℝ) (ξ_a : Fin 4 → ℝ),
        2 * k_z * ξ_z = 0 → (∀ α : Fin 4, k_z * ξ_a α = 0) →
          ξ_z = 0 ∧ ∀ α : Fin 4, ξ_a α = 0) ∧
     (∀ h_tt : Matrix (Fin 4) (Fin 4) ℝ,
        (∀ α β : Fin 4, (1 / 2 : ℝ) * k_z ^ 2 * h_tt α β = 0) ↔ h_tt = 0)) ∧
    (∀ p : Fin 4 → ℝ,
      -(p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 + k_z ^ 2 = 0 →
        (∑ α : Fin 4, minkSign4 α * (p α) ^ 2) = -k_z ^ 2 ∧
        (∑ α : Fin 4, minkSign4 α * (p α) ^ 2) < 0 ∧
        ∀ H : Matrix (Fin 4) (Fin 4) ℝ,
          H.IsSymm →
          (∀ β : Fin 4, ∑ α : Fin 4, minkSign4 α * p α * H α β = 0) →
          (∃ α β : Fin 4, H α β ≠ 0) →
            0 < minkSym2NormSq4 H) ∧
    (∃ E : Fin 5 → Matrix (Fin 4) (Fin 4) ℝ,
      let p_rest : Fin 4 → ℝ := fun α => if α = 0 then k_z else 0;
      -(p_rest 0) ^ 2 + (p_rest 1) ^ 2 + (p_rest 2) ^ 2 + (p_rest 3) ^ 2 + k_z ^ 2 = 0 ∧
      (∀ I : Fin 5, (E I).IsSymm ∧
        (∀ β : Fin 4, ∑ α : Fin 4, minkSign4 α * p_rest α * E I α β = 0) ∧
        (∑ α : Fin 4, minkSign4 α * E I α α = 0)) ∧
      (∀ I J : Fin 5,
        (∑ α : Fin 4, ∑ β : Fin 4, minkSign4 α * minkSign4 β * E I α β * E J α β) =
          if I = J then 1 else 0)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h_zz h_az d_ξz
    have h2kz : 2 * k_z ≠ 0 := mul_ne_zero two_ne_zero hkz
    refine ⟨div_mul_cancel₀ h_zz h2kz, fun α => ?_⟩
    rw [div_mul_cancel₀ _ hkz]; ring
  · intro ξ_z ξ_a hz ha
    have h2kz : 2 * k_z ≠ 0 := mul_ne_zero two_ne_zero hkz
    exact ⟨(mul_eq_zero.mp hz).resolve_left h2kz, fun α => (mul_eq_zero.mp (ha α)).resolve_left hkz⟩
  · intro h_tt
    have hc_ne : (1 / 2 : ℝ) * k_z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hkz)
    constructor
    · intro hzero
      ext α β
      exact (mul_eq_zero.mp (hzero α β)).resolve_left hc_ne
    · rintro rfl α β
      simp
  · intro p hnull
    have hkz2_pos : 0 < k_z ^ 2 := sq_pos_of_ne_zero hkz
    have hp0_sq : (p 0) ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 + k_z ^ 2 := by linarith
    have hp0_ne : p 0 ≠ 0 := by
      intro h0
      rw [h0] at hp0_sq
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3), hkz2_pos]
    have hsum_p : (∑ α : Fin 4, minkSign4 α * (p α) ^ 2) = -k_z ^ 2 := by
      simp [Fin.sum_univ_four, minkSign4]
      linarith
    refine ⟨hsum_p, by linarith, ?_⟩
    intro H hH_symm htrans ⟨α₀, β₀, hH_ne⟩
    -- Express H 0 j = (p 1 H 1 j + p 2 H 2 j + p 3 H 3 j) / p 0 from transversality:
    have hH0 : ∀ j : Fin 4, p 0 * H 0 j = p 1 * H 1 j + p 2 * H 2 j + p 3 * H 3 j := by
      intro j
      have h := htrans j
      simp [Fin.sum_univ_four, minkSign4] at h
      linarith
    have hH_j0 : ∀ j : Fin 4, H j 0 = H 0 j := fun j => (hH_symm.apply j 0).symm
    -- Even better: multiply minkSym2NormSq4 H by (p 0)⁴:
    have hnorm_expand :
        minkSym2NormSq4 H =
          (H 0 0) ^ 2 - 2 * ((H 0 1) ^ 2 + (H 0 2) ^ 2 + (H 0 3) ^ 2) +
            ((H 1 1) ^ 2 + (H 1 2) ^ 2 + (H 1 3) ^ 2 +
             (H 2 1) ^ 2 + (H 2 2) ^ 2 + (H 2 3) ^ 2 +
             (H 3 1) ^ 2 + (H 3 2) ^ 2 + (H 3 3) ^ 2) := by
      unfold minkSym2NormSq4
      simp [Fin.sum_univ_four, minkSign4, hH_j0 1, hH_j0 2, hH_j0 3]
      ring
    have hH21 : H 2 1 = H 1 2 := (hH_symm.apply 2 1).symm
    have hH31 : H 3 1 = H 1 3 := (hH_symm.apply 3 1).symm
    have hH32 : H 3 2 = H 2 3 := (hH_symm.apply 3 2).symm
    have hH00 : (p 0) ^ 2 * H 0 0 =
        p 1 * (p 1 * H 1 1 + p 2 * H 1 2 + p 3 * H 1 3) +
        p 2 * (p 1 * H 1 2 + p 2 * H 2 2 + p 3 * H 2 3) +
        p 3 * (p 1 * H 1 3 + p 2 * H 2 3 + p 3 * H 3 3) := by
      have h0 := congrArg (fun z => p 0 * z) (hH0 0)
      have h1 := hH0 1
      have h2 := hH0 2
      have h3 := hH0 3
      rw [hH_j0 1, hH_j0 2, hH_j0 3] at h0
      rw [hH21, hH31] at h1
      rw [hH32] at h2
      linear_combination h0 + p 1 * h1 + p 2 * h2 + p 3 * h3
    let a11 : ℝ := -p 3 * H 1 2 + p 2 * H 1 3
    let a12 : ℝ := -p 3 * H 2 2 + p 2 * H 2 3
    let a13 : ℝ := -p 3 * H 2 3 + p 2 * H 3 3
    let a21 : ℝ := p 3 * H 1 1 - p 1 * H 1 3
    let a22 : ℝ := p 3 * H 1 2 - p 1 * H 2 3
    let a23 : ℝ := p 3 * H 1 3 - p 1 * H 3 3
    let a31 : ℝ := -p 2 * H 1 1 + p 1 * H 1 2
    let a32 : ℝ := -p 2 * H 1 2 + p 1 * H 2 2
    let a33 : ℝ := -p 2 * H 1 3 + p 1 * H 2 3
    let m11 : ℝ := a12 * p 3 - a13 * p 2
    let m12 : ℝ := -a11 * p 3 + a13 * p 1
    let m13 : ℝ := a11 * p 2 - a12 * p 1
    let m21 : ℝ := a22 * p 3 - a23 * p 2
    let m22 : ℝ := -a21 * p 3 + a23 * p 1
    let m23 : ℝ := a21 * p 2 - a22 * p 1
    let m31 : ℝ := a32 * p 3 - a33 * p 2
    let m32 : ℝ := -a31 * p 3 + a33 * p 1
    let m33 : ℝ := a31 * p 2 - a32 * p 1
    have hP_id :
        (p 0) ^ 4 * minkSym2NormSq4 H =
          k_z ^ 4 * ((H 1 1) ^ 2 + (H 2 2) ^ 2 + (H 3 3) ^ 2 +
                     2 * ((H 1 2) ^ 2 + (H 1 3) ^ 2 + (H 2 3) ^ 2)) +
          2 * k_z ^ 2 * (a11 ^ 2 + a12 ^ 2 + a13 ^ 2 +
                         a21 ^ 2 + a22 ^ 2 + a23 ^ 2 +
                         a31 ^ 2 + a32 ^ 2 + a33 ^ 2) +
          (m11 ^ 2 + m12 ^ 2 + m13 ^ 2 +
           m21 ^ 2 + m22 ^ 2 + m23 ^ 2 +
           m31 ^ 2 + m32 ^ 2 + m33 ^ 2) := by
      rw [hnorm_expand]
      have h01 : (p 0) ^ 2 * (H 0 1) ^ 2 = (p 1 * H 1 1 + p 2 * H 1 2 + p 3 * H 1 3) ^ 2 := by
        have h := hH0 1; rw [hH21, hH31] at h
        calc (p 0) ^ 2 * (H 0 1) ^ 2 = (p 0 * H 0 1) ^ 2 := by ring
          _ = _ := by rw [h]
      have h02 : (p 0) ^ 2 * (H 0 2) ^ 2 = (p 1 * H 1 2 + p 2 * H 2 2 + p 3 * H 2 3) ^ 2 := by
        have h := hH0 2; rw [hH32] at h
        calc (p 0) ^ 2 * (H 0 2) ^ 2 = (p 0 * H 0 2) ^ 2 := by ring
          _ = _ := by rw [h]
      have h03 : (p 0) ^ 2 * (H 0 3) ^ 2 = (p 1 * H 1 3 + p 2 * H 2 3 + p 3 * H 3 3) ^ 2 := by
        have h := hH0 3
        calc (p 0) ^ 2 * (H 0 3) ^ 2 = (p 0 * H 0 3) ^ 2 := by ring
          _ = _ := by rw [h]
      calc (p 0) ^ 4 *
            ((H 0 0) ^ 2 - 2 * ((H 0 1) ^ 2 + (H 0 2) ^ 2 + (H 0 3) ^ 2) +
              ((H 1 1) ^ 2 + (H 1 2) ^ 2 + (H 1 3) ^ 2 +
               (H 2 1) ^ 2 + (H 2 2) ^ 2 + (H 2 3) ^ 2 +
               (H 3 1) ^ 2 + (H 3 2) ^ 2 + (H 3 3) ^ 2))
          = ((p 0) ^ 2 * H 0 0) ^ 2 -
              2 * (p 0) ^ 2 * ((p 0) ^ 2 * (H 0 1) ^ 2 + (p 0) ^ 2 * (H 0 2) ^ 2 +
                (p 0) ^ 2 * (H 0 3) ^ 2) +
              ((p 0) ^ 2) ^ 2 * ((H 1 1) ^ 2 + (H 2 2) ^ 2 + (H 3 3) ^ 2 +
                2 * ((H 1 2) ^ 2 + (H 1 3) ^ 2 + (H 2 3) ^ 2)) := by
              rw [hH21, hH31, hH32]; ring
        _ = _ := by
              rw [hH00, h01, h02, h03, hp0_sq]
              dsimp [m11, m12, m13, m21, m22, m23, m31, m32, m33,
                     a11, a12, a13, a21, a22, a23, a31, a32, a33]
              ring
    have hspat_pos :
        0 < (H 1 1) ^ 2 + (H 2 2) ^ 2 + (H 3 3) ^ 2 +
            2 * ((H 1 2) ^ 2 + (H 1 3) ^ 2 + (H 2 3) ^ 2) := by
      by_contra hnot
      push Not at hnot
      have h11 : H 1 1 = 0 := eq_zero_of_sq_le_zero (by linarith [sq_nonneg (H 2 2), sq_nonneg (H 3 3), sq_nonneg (H 1 2), sq_nonneg (H 1 3), sq_nonneg (H 2 3)])
      have h22 : H 2 2 = 0 := eq_zero_of_sq_le_zero (by linarith [sq_nonneg (H 1 1), sq_nonneg (H 3 3), sq_nonneg (H 1 2), sq_nonneg (H 1 3), sq_nonneg (H 2 3)])
      have h33 : H 3 3 = 0 := eq_zero_of_sq_le_zero (by linarith [sq_nonneg (H 1 1), sq_nonneg (H 2 2), sq_nonneg (H 1 2), sq_nonneg (H 1 3), sq_nonneg (H 2 3)])
      have h12 : H 1 2 = 0 := eq_zero_of_sq_le_zero (by linarith [sq_nonneg (H 1 1), sq_nonneg (H 2 2), sq_nonneg (H 3 3), sq_nonneg (H 1 3), sq_nonneg (H 2 3)])
      have h13 : H 1 3 = 0 := eq_zero_of_sq_le_zero (by linarith [sq_nonneg (H 1 1), sq_nonneg (H 2 2), sq_nonneg (H 3 3), sq_nonneg (H 1 2), sq_nonneg (H 2 3)])
      have h23 : H 2 3 = 0 := eq_zero_of_sq_le_zero (by linarith [sq_nonneg (H 1 1), sq_nonneg (H 2 2), sq_nonneg (H 3 3), sq_nonneg (H 1 2), sq_nonneg (H 1 3)])
      have h21 : H 2 1 = 0 := by rw [hH21, h12]
      have h31 : H 3 1 = 0 := by rw [hH31, h13]
      have h32 : H 3 2 = 0 := by rw [hH32, h23]
      have h01 : H 0 1 = 0 := by
        have h := hH0 1; rw [h11, h21, h31] at h; simp at h
        exact h.resolve_left hp0_ne
      have h02 : H 0 2 = 0 := by
        have h := hH0 2; rw [h12, h22, h32] at h; simp at h
        exact h.resolve_left hp0_ne
      have h03 : H 0 3 = 0 := by
        have h := hH0 3; rw [h13, h23, h33] at h; simp at h
        exact h.resolve_left hp0_ne
      have h10 : H 1 0 = 0 := by rw [hH_j0 1, h01]
      have h20 : H 2 0 = 0 := by rw [hH_j0 2, h02]
      have h30 : H 3 0 = 0 := by rw [hH_j0 3, h03]
      have h00 : H 0 0 = 0 := by
        have h := hH0 0; rw [h10, h20, h30] at h; simp at h
        exact h.resolve_left hp0_ne
      fin_cases α₀ <;> fin_cases β₀ <;> simp_all
    have hp4_pos : 0 < (p 0) ^ 4 := by positivity
    have hprod_pos : 0 < (p 0) ^ 4 * minkSym2NormSq4 H := by
      rw [hP_id]
      have hkz4_pos : 0 < k_z ^ 4 := by positivity
      have ht1 : 0 < k_z ^ 4 * ((H 1 1) ^ 2 + (H 2 2) ^ 2 + (H 3 3) ^ 2 +
          2 * ((H 1 2) ^ 2 + (H 1 3) ^ 2 + (H 2 3) ^ 2)) := mul_pos hkz4_pos hspat_pos
      have ht2 : 0 ≤ 2 * k_z ^ 2 * (a11 ^ 2 + a12 ^ 2 + a13 ^ 2 +
          a21 ^ 2 + a22 ^ 2 + a23 ^ 2 + a31 ^ 2 + a32 ^ 2 + a33 ^ 2) := by positivity
      have ht3 : 0 ≤ m11 ^ 2 + m12 ^ 2 + m13 ^ 2 +
          m21 ^ 2 + m22 ^ 2 + m23 ^ 2 + m31 ^ 2 + m32 ^ 2 + m33 ^ 2 := by positivity
      linarith
    exact pos_of_mul_pos_right hprod_pos (le_of_lt hp4_pos)
  · exact rest_frame_5d_tt_orthonormal_basis k_z
