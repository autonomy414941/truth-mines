module

public import TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics.Decay
public import TruthMines.Results.WeylBlackLens.Statement.Boundary
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Standard Rotation Planes at Infinity (§10.1)

Formalizes §10.1 of the `B1` differentiated asymptotic flatness pillar `(W3)`:
1. Asymptotic linearization of exterior `C²` maps `F : Vec4 → Vec4` with `O(l^{-1-α})`
   second-derivative decay (ray integration + 2-segment sphere comparison on `S³`),
   orthogonality `Aᵀ * A = 1` for asymptotic isometries, and composition law.
2. Torus-equivariant coordinate averaging `Z̃(Z) = ∫_{[0,1]²} A_θᵀ F_θ(Z) dθ`,
   exact equivariance, asymptotic identity, global exterior injectivity, and faithfulness
   of the linear representation `A : T² → O(4)`.
3. Simultaneous orthogonal block-diagonalization of commuting `4×4` skew-symmetric real
   matrices, classification of `C¹` torus representations `A : T² → SO(4)`, unimodularity
   `|m₁ n₂ - m₂ n₁| = 1` of faithful `T² → SO(4)` weight matrices, and `GL₂(ℤ)` re-basing
   into standard rotation planes matching `End.left.standard = (0, 1)` and
   `End.right.standard = (1, 0)`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics

noncomputable section

open Set Filter Topology Matrix Real
open TruthMines.Results.WeylBlackLens

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-! ## Basic Euclidean geometry on `Vec4` -/

theorem dot_e4 (u : Vec4) (m : Fin 4) : u ⬝ᵥ e4 m = u m := by
  simp [dotProduct, e4, Pi.single_apply]

theorem e4_dot_e4 (m : Fin 4) : e4 m ⬝ᵥ e4 m = 1 := by
  simp [dotProduct, e4, Pi.single_apply]

theorem rad4_pos_of_ne_zero {u : Vec4} (hu : u ≠ 0) : 0 < rad4 u := by
  have hsum : 0 < ∑ i : Fin 4, (u i) ^ 2 := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin 4, (u i) ^ 2 = 0 :=
      le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).mp h0
    apply hu; ext i
    exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  exact Real.sqrt_pos.mpr hsum

theorem abs_coord_le_rad4 (u : Vec4) (i : Fin 4) : |u i| ≤ rad4 u := by
  rw [rad4]
  have h1 : (u i) ^ 2 ≤ ∑ j : Fin 4, (u j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h1)

theorem sum_abs_le_two_rad4 (u : Vec4) : ∑ i : Fin 4, |u i| ≤ 2 * rad4 u := by
  have hsq : (∑ i : Fin 4, |u i|) ^ 2 ≤ 4 * (rad4 u) ^ 2 := by
    rw [rad4_sq, Fin.sum_univ_four, Fin.sum_univ_four]
    have h0 := sq_abs (u 0); have h1 := sq_abs (u 1)
    have h2 := sq_abs (u 2); have h3 := sq_abs (u 3)
    nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 0| - |u 2|), sq_nonneg (|u 0| - |u 3|),
      sq_nonneg (|u 1| - |u 2|), sq_nonneg (|u 1| - |u 3|), sq_nonneg (|u 2| - |u 3|)]
  have hle : ∑ i : Fin 4, |u i| ≤ Real.sqrt (4 * (rad4 u) ^ 2) :=
    Real.le_sqrt_of_sq_le hsq
  have hrt : Real.sqrt (4 * (rad4 u) ^ 2) = 2 * rad4 u := by
    rw [show (4 : ℝ) * (rad4 u) ^ 2 = (2 * rad4 u) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith [rad4_nonneg u])
  linarith

theorem rad4_sub_ge' (u v : Vec4) : rad4 u - rad4 v ≤ rad4 (u - v) := by
  have h := rad4_add_le (u - v) v
  have hEq : u - v + v = u := sub_add_cancel u v
  rw [hEq] at h; linarith

theorem rad4_neg (u : Vec4) : rad4 (-u) = rad4 u := by
  simp only [rad4, Pi.neg_apply, neg_sq]

/-- Pigeonhole on `S³`: for any two unit vectors `u, v`, some coordinate axis `m`
satisfies `u m ^ 2 + v m ^ 2 ≤ 1 / 2`. -/
theorem exists_coord_sq_sum_le_half {u v : Vec4} (hu : rad4 u = 1) (hv : rad4 v = 1) :
    ∃ m : Fin 4, u m ^ 2 + v m ^ 2 ≤ 1 / 2 := by
  by_contra h
  push Not at h
  have hsum : ∑ m : Fin 4, (u m ^ 2 + v m ^ 2) > 2 := by
    have h1 := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin 4))
      (fun m _ => h m)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  have heq : ∑ m : Fin 4, (u m ^ 2 + v m ^ 2) = 2 := by
    rw [Finset.sum_add_distrib, ← rad4_sq u, ← rad4_sq v, hu, hv]; norm_num
  linarith

/-- Any straight segment from a unit vector `u` with `u m ^ 2 ≤ 1 / 2` to the basis vector
`e4 m` stays at radius at least `1 / 3` from the origin. -/
theorem rad4_seg_e4_ge {u : Vec4} {m : Fin 4} {t : ℝ}
    (hu : rad4 u = 1) (hum : u m ^ 2 ≤ 1 / 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / 3 ≤ rad4 ((1 - t) • u + t • e4 m) := by
  have hsq_u : ∑ i : Fin 4, (u i) ^ 2 = 1 := by rw [← rad4_sq u, hu]; norm_num
  have hsq_e : ∑ i : Fin 4, (e4 m i) ^ 2 = 1 := by rw [← rad4_sq (e4 m), rad4_e4]; norm_num
  have hdot : ∑ i : Fin 4, u i * e4 m i = u m := dot_e4 u m
  have hsum : ∑ i : Fin 4, ((1 - t) * u i + t * e4 m i) ^ 2 =
      (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * u m := by
    have h1 : ∀ i : Fin 4, ((1 - t) * u i + t * e4 m i) ^ 2 =
        (1 - t) ^ 2 * (u i) ^ 2 + t ^ 2 * (e4 m i) ^ 2 + 2 * t * (1 - t) * (u i * e4 m i) :=
      fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsq_u, hsq_e, hdot]
    ring
  have hum_lb : -(3 / 4 : ℝ) ≤ u m := by nlinarith
  have hprod : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have hquad : 1 / 9 ≤ (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * u m := by
    have hstep : 2 * t * (1 - t) * (-(3 / 4 : ℝ)) ≤ 2 * t * (1 - t) * u m :=
      mul_le_mul_of_nonneg_left hum_lb (by linarith)
    nlinarith [sq_nonneg (2 * t - 1)]
  rw [rad4]
  have hgoal : (1 / 3 : ℝ) ^ 2 ≤ ∑ i : Fin 4, (((1 - t) • u + t • e4 m) i) ^ 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]; linarith
  exact Real.le_sqrt_of_sq_le hgoal

/-! ## §10.1 Part 1: Asymptotic linearization of exterior `C²` maps -/

/-- Directional derivative along a segment via partial derivatives `D4`, yielding a clean
mean-value bound `|g (p + v) - g p| ≤ 2 * rad4 v * B`. -/
theorem segment_mvt_vec4 {g : Vec4 → ℝ} {p v : Vec4} {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => g (p + s • v)) (∑ i : Fin 4, v i * D4 i g (p + t • v)) t)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4, |D4 i g (p + t • v)| ≤ B) :
    |g (p + v) - g p| ≤ 2 * rad4 v * B := by
  let φ : ℝ → ℝ := fun s => g (p + s • v)
  have hcont : ContinuousOn φ (Icc 0 1) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (Ioo 0 1) :=
    fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope φ zero_lt_one hcont hdiff
  have hdc : deriv φ c = ∑ i : Fin 4, v i * D4 i g (p + c • v) :=
    (hderiv c (Ioo_subset_Icc_self hc)).deriv
  rw [hdc, sub_zero, div_one] at hmv
  have hφ1 : φ 1 = g (p + v) := by simp [φ]
  have hφ0 : φ 0 = g p := by simp [φ]
  rw [hφ1, hφ0] at hmv
  rw [← hmv]
  calc |∑ i : Fin 4, v i * D4 i g (p + c • v)|
      ≤ ∑ i : Fin 4, |v i * D4 i g (p + c • v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, |v i| * B := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbd c (Ioo_subset_Icc_self hc) i) (abs_nonneg _)
    _ = (∑ i : Fin 4, |v i|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * rad4 v) * B := mul_le_mul_of_nonneg_right (sum_abs_le_two_rad4 v) hB

/-- Helper: `HasDerivAt` of a function along a ray `r ↦ g (r • u)` from `D4` chain rule. -/
theorem ray_mvt_decay {g : Vec4 → ℝ} {u : Vec4} {R₀ α C : ℝ}
    (hu : rad4 u = 1) (hR₀ : 0 < R₀) (hα : 0 < α) (hC : 0 ≤ C)
    (hderiv : ∀ r > R₀,
      HasDerivAt (fun s => g (s • u)) (∑ i : Fin 4, u i * D4 i g (r • u)) r)
    (hbd : ∀ r > R₀, ∀ i : Fin 4, |D4 i g (r • u)| ≤ C * r ^ (-1 - α))
    {r₁ r₂ : ℝ} (hr₁ : R₀ < r₁) (hr₁₂ : r₁ ≤ r₂) :
    |g (r₂ • u) - g (r₁ • u)| ≤ (2 * C / α) * r₁ ^ (-α) := by
  let φ : ℝ → ℝ := fun r => g (r • u)
  let ψ : ℝ → ℝ := fun r => (2 * C / α) * r ^ (-α)
  have h1 : ∀ r ∈ Icc r₁ r₂,
      HasDerivAt (fun s => φ s + ψ s)
        ((∑ i : Fin 4, u i * D4 i g (r • u)) - 2 * C * r ^ (-1 - α)) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (lt_trans hR₀ hr₁) hr.1
    have hφ := hderiv r (lt_of_lt_of_le hr₁ hr.1)
    have hψ : HasDerivAt ψ (-(2 * C * r ^ (-1 - α))) r := by
      have hp := Real.hasDerivAt_rpow_const (p := -α) (Or.inl hr_pos.ne')
      have hm := hp.const_mul (2 * C / α)
      convert hm using 1
      have hαne : α ≠ 0 := hα.ne'
      have hexp : -α - 1 = -1 - α := by ring
      rw [hexp]; field_simp [hαne]
    simpa [sub_eq_add_neg] using! hφ.add hψ
  have h2 : ∀ r ∈ Icc r₁ r₂,
      HasDerivAt (fun s => ψ s - φ s)
        (-(2 * C * r ^ (-1 - α)) - ∑ i : Fin 4, u i * D4 i g (r • u)) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (lt_trans hR₀ hr₁) hr.1
    have hφ := hderiv r (lt_of_lt_of_le hr₁ hr.1)
    have hψ : HasDerivAt ψ (-(2 * C * r ^ (-1 - α))) r := by
      have hp := Real.hasDerivAt_rpow_const (p := -α) (Or.inl hr_pos.ne')
      have hm := hp.const_mul (2 * C / α)
      convert hm using 1
      have hαne : α ≠ 0 := hα.ne'
      have hexp : -α - 1 = -1 - α := by ring
      rw [hexp]; field_simp [hαne]
    exact hψ.sub hφ
  have hgrad_bd : ∀ r ∈ Icc r₁ r₂, |∑ i : Fin 4, u i * D4 i g (r • u)| ≤ 2 * C * r ^ (-1 - α) := by
    intro r hr
    have hrgt : R₀ < r := lt_of_lt_of_le hr₁ hr.1
    calc |∑ i : Fin 4, u i * D4 i g (r • u)|
        ≤ ∑ i : Fin 4, |u i * D4 i g (r • u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 4, |u i| * (C * r ^ (-1 - α)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hbd r hrgt i) (abs_nonneg _)
      _ = (∑ i : Fin 4, |u i|) * (C * r ^ (-1 - α)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * rad4 u) * (C * r ^ (-1 - α)) :=
            mul_le_mul_of_nonneg_right (sum_abs_le_two_rad4 u)
              (mul_nonneg hC (Real.rpow_nonneg (lt_of_lt_of_le (lt_trans hR₀ hr₁) hr.1).le _))
      _ = 2 * C * r ^ (-1 - α) := by rw [hu]; ring
  have hanti1 : AntitoneOn (fun s => φ s + ψ s) (Icc r₁ r₂) :=
    antitoneOn_of_deriv_nonpos (convex_Icc r₁ r₂)
      (fun r hr => (h1 r hr).continuousAt.continuousWithinAt)
      (fun r hr => (h1 r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [(h1 r (interior_subset hr)).deriv]
        have := (abs_le.mp (hgrad_bd r (interior_subset hr))).2
        linarith)
  have hanti2 : AntitoneOn (fun s => ψ s - φ s) (Icc r₁ r₂) :=
    antitoneOn_of_deriv_nonpos (convex_Icc r₁ r₂)
      (fun r hr => (h2 r hr).continuousAt.continuousWithinAt)
      (fun r hr => (h2 r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [(h2 r (interior_subset hr)).deriv]
        have := (abs_le.mp (hgrad_bd r (interior_subset hr))).1
        linarith)
  have hle1 := hanti1 (left_mem_Icc.mpr hr₁₂) (right_mem_Icc.mpr hr₁₂) hr₁₂
  have hle2 := hanti2 (left_mem_Icc.mpr hr₁₂) (right_mem_Icc.mpr hr₁₂) hr₁₂
  have hψ2_nn : 0 ≤ ψ r₂ :=
    mul_nonneg (div_nonneg (by linarith) hα.le)
      (Real.rpow_nonneg (lt_of_lt_of_le (lt_trans hR₀ hr₁) hr₁₂).le _)
  rw [abs_le]
  constructor <;> dsimp only [φ, ψ] at hle1 hle2 hψ2_nn ⊢ <;> linarith

/-- Hypothesis bundle for an exterior `C²` map `F : Vec4 → Vec4` with `O(l^{-1-α})`
second partial derivatives on `ext4 R₀`. -/
structure ExteriorC2Map (F : Vec4 → Vec4) (R₀ α C : ℝ) : Prop where
  hR₀ : 1 ≤ R₀
  hα : 0 < α
  hC : 0 ≤ C
  seg_F : ∀ (p v : Vec4) (k : Fin 4), (∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ ext4 R₀) →
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => F (p + s • v) k)
        (∑ i : Fin 4, v i * D4 i (fun W => F W k) (p + t • v)) t
  seg_DF : ∀ (p v : Vec4) (k j : Fin 4), (∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ ext4 R₀) →
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => D4 j (fun W => F W k) (p + s • v))
        (∑ i : Fin 4, v i * D4 i (fun W => D4 j (fun X => F X k) W) (p + t • v)) t
  ray_DF : ∀ (u : Vec4) (k j : Fin 4), rad4 u = 1 → ∀ r > R₀,
    HasDerivAt (fun s => D4 j (fun W => F W k) (s • u))
      (∑ i : Fin 4, u i * D4 i (fun W => D4 j (fun X => F X k) W) (r • u)) r
  d2_bd : ∀ Z ∈ ext4 R₀, ∀ i j k : Fin 4,
    |D4 i (fun W => D4 j (fun X => F X k) W) Z| ≤ C * (rad4 Z) ^ (-1 - α)

/-- **§10.1 Asymptotic Linearization Theorem**:
Every exterior `C²` map `F : Vec4 → Vec4` with `D² F = O(l^{-1-α})` has a unique constant
limiting Jacobian `A : Mat4` such that `DF(Z) = A + O(l^{-α})` uniformly on `ext4 R₀`,
and `F(Z) = A *ᵥ Z + O(l^{1 - β})` (`β = min α (1/2)`) on `ext4 (2 * R₀)`. -/
theorem ExteriorC2Map.exists_linear_limit {F : Vec4 → Vec4} {R₀ α C : ℝ}
    (H : ExteriorC2Map F R₀ α C) :
    ∃ A : Mat4,
      (∀ Z ∈ ext4 R₀, ∀ k j : Fin 4,
        |D4 j (fun W => F W k) Z - A k j| ≤ (2 * C / α) * (rad4 Z) ^ (-α)) ∧
      (∃ C₁ ≥ 0, ∀ Z ∈ ext4 (4 * R₀), ∀ k : Fin 4,
        |F Z k - (A *ᵥ Z) k| ≤ C₁ * (rad4 Z) ^ (1 - min α (1 / 2))) := by
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one H.hR₀
  -- Step 1: Along each unit ray `u`, `r ↦ D4 j (F · k) (r • u)` is Cauchy at infinity,
  -- hence converges to a limit `L u k j`.
  have hray_cauchy : ∀ (u : Vec4) (k j : Fin 4), rad4 u = 1 →
      ∃ L : ℝ, Tendsto (fun r : ℝ => D4 j (fun W => F W k) (r • u)) atTop (𝓝 L) ∧
        ∀ r > R₀, |D4 j (fun W => F W k) (r • u) - L| ≤ (2 * C / α) * r ^ (-α) := by
    intro u k j hu
    have hbd_ray : ∀ r₁ r₂ : ℝ, R₀ < r₁ → r₁ ≤ r₂ →
        |D4 j (fun W => F W k) (r₂ • u) - D4 j (fun W => F W k) (r₁ • u)| ≤
          (2 * C / α) * r₁ ^ (-α) := by
      intro r₁ r₂ hr₁ hr₁₂
      refine ray_mvt_decay hu hR₀_pos H.hα H.hC (H.ray_DF u k j hu) ?_ hr₁ hr₁₂
      intro r hr i
      have hr_pos : 0 < r := lt_trans hR₀_pos hr
      have hmem : r • u ∈ ext4 R₀ := by
        show R₀ < rad4 (r • u); rw [rad4_smul, abs_of_pos hr_pos, hu, mul_one]; exact hr
      simpa [rad4_smul, abs_of_pos hr_pos, hu, mul_one] using H.d2_bd (r • u) hmem i j k
    have hcauchy : CauchySeq (fun n : ℕ => D4 j (fun W => F W k) (((n : ℝ) + R₀ + 1) • u)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have htend : Tendsto (fun n : ℕ => (2 * C / α) * ((n : ℝ) + R₀ + 1) ^ (-α)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) + R₀ + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
        simpa using ((tendsto_rpow_neg_atTop H.hα).comp h1).const_mul (2 * C / α)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [Real.dist_eq]
      wlog hmn : m ≤ n generalizing m n
      · rw [abs_sub_comm]; exact this n hn m hm (le_of_not_ge hmn)
      have hm_gt : R₀ < (m : ℝ) + R₀ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hle : (m : ℝ) + R₀ + 1 ≤ (n : ℝ) + R₀ + 1 := by
        have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        linarith
      have h1 := hbd_ray _ _ hm_gt hle
      have h2 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg (by linarith [H.hC]) H.hα.le)
        (Real.rpow_nonneg (lt_trans hR₀_pos hm_gt).le _))] at h2
      rw [abs_sub_comm]; exact lt_of_le_of_lt h1 h2
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hbd_L : ∀ r > R₀, |D4 j (fun W => F W k) (r • u) - L| ≤ (2 * C / α) * r ^ (-α) := by
      intro r hr
      have hlim : Tendsto (fun n : ℕ => |D4 j (fun W => F W k) (((n : ℝ) + R₀ + 1) • u) -
          D4 j (fun W => F W k) (r • u)|) atTop (𝓝 |L - D4 j (fun W => F W k) (r • u)|) :=
        (hL.sub tendsto_const_nhds).abs
      have hev : ∀ᶠ n : ℕ in atTop,
          |D4 j (fun W => F W k) (((n : ℝ) + R₀ + 1) • u) - D4 j (fun W => F W k) (r • u)| ≤
            (2 * C / α) * r ^ (-α) := by
        obtain ⟨N, hN⟩ := exists_nat_gt r
        refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
        have hle : r ≤ (n : ℝ) + R₀ + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        exact hbd_ray r ((n : ℝ) + R₀ + 1) hr hle
      have hres := le_of_tendsto hlim hev
      rwa [abs_sub_comm] at hres
    have htend_R : Tendsto (fun r : ℝ => D4 j (fun W => F W k) (r • u)) atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht : Tendsto (fun r : ℝ => (2 * C / α) * r ^ (-α)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop H.hα).const_mul (2 * C / α)
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ht) ε hε
      refine ⟨max M (R₀ + 1), fun r hr => ?_⟩
      have hrgt : R₀ < r := by linarith [le_max_right M (R₀ + 1)]
      have hrm : M ≤ r := le_trans (le_max_left M (R₀ + 1)) hr
      rw [Real.dist_eq]
      have h1 := hbd_L r hrgt
      have h2 := hM r hrm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg (by linarith [H.hC]) H.hα.le)
        (Real.rpow_nonneg (lt_trans hR₀_pos hrgt).le _))] at h2
      exact lt_of_le_of_lt h1 h2
    exact ⟨L, htend_R, hbd_L⟩
  -- Step 2: Sphere comparison — the limit `L` is independent of the unit direction `u`.
  let A : Mat4 := fun k j => (hray_cauchy (e4 0) k j (rad4_e4 0)).choose
  have hA_eq : ∀ (u : Vec4) (k j : Fin 4), rad4 u = 1 →
      ∀ r > R₀, |D4 j (fun W => F W k) (r • u) - A k j| ≤ (2 * C / α) * r ^ (-α) := by
    intro u k j hu
    obtain ⟨Lu, hLu_tend, hLu_bd⟩ := hray_cauchy u k j hu
    have hA_tend := (hray_cauchy (e4 0) k j (rad4_e4 0)).choose_spec.1
    have hLu_eq_A : Lu = A k j := by
      -- Compare `u` and `e4 0` via a common coordinate axis `e4 m` with `u m ^ 2 + (e4 0) m ^ 2 ≤ 1/2`.
      obtain ⟨m, hm⟩ := exists_coord_sq_sum_le_half hu (rad4_e4 0)
      have hum : u m ^ 2 ≤ 1 / 2 := by linarith [sq_nonneg (e4 0 m)]
      have he0m : (e4 0 m) ^ 2 ≤ 1 / 2 := by linarith [sq_nonneg (u m)]
      have hseg_cmp : ∀ (v : Vec4), rad4 v = 1 → v m ^ 2 ≤ 1 / 2 →
          ∀ R > 3 * R₀,
            |D4 j (fun W => F W k) (R • e4 m) - D4 j (fun W => F W k) (R • v)| ≤
              4 * C * (R / 3) ^ (-1 - α) * R := by
        intro v hv hvm R hR
        have hR_pos : 0 < R := by linarith
        have hpath : ∀ t ∈ Icc (0 : ℝ) 1, (R • v) + t • (R • (e4 m - v)) ∈ ext4 R₀ := by
          intro t ht
          have heq : (R • v) + t • (R • (e4 m - v)) = R • ((1 - t) • v + t • e4 m) := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          rw [heq]; show R₀ < rad4 _
          rw [rad4_smul, abs_of_pos hR_pos]
          have hge := rad4_seg_e4_ge hv hvm ht.1 ht.2
          nlinarith
        have h1 := segment_mvt_vec4 (p := R • v) (v := R • (e4 m - v))
          (B := C * (R / 3) ^ (-1 - α))
          (mul_nonneg H.hC (Real.rpow_nonneg (by positivity) _))
          (H.seg_DF (R • v) (R • (e4 m - v)) k j hpath)
          (fun t ht i => by
            have hmem := hpath t ht
            have hbd := H.d2_bd _ hmem i j k
            have heq : (R • v) + t • (R • (e4 m - v)) = R • ((1 - t) • v + t • e4 m) := by
              ext l; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
            have hrad : R / 3 ≤ rad4 ((R • v) + t • (R • (e4 m - v))) := by
              rw [heq, rad4_smul, abs_of_pos hR_pos]
              have := rad4_seg_e4_ge hv hvm ht.1 ht.2
              nlinarith
            exact hbd.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hrad (by linarith [H.hα])) H.hC))
        have hend : (R • v) + (R • (e4 m - v)) = R • e4 m := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        rw [hend] at h1
        have hrad_diff : rad4 (R • (e4 m - v)) ≤ 2 * R := by
          rw [rad4_smul, abs_of_pos hR_pos]
          have h2 := rad4_add_le (e4 m) (-v)
          rw [rad4_e4, rad4_neg, hv] at h2
          have : e4 m - v = e4 m + (-v) := sub_eq_add_neg _ _
          rw [this]; nlinarith
        calc |D4 j (fun W => F W k) (R • e4 m) - D4 j (fun W => F W k) (R • v)|
            ≤ 2 * rad4 (R • (e4 m - v)) * (C * (R / 3) ^ (-1 - α)) := h1
          _ ≤ 2 * (2 * R) * (C * (R / 3) ^ (-1 - α)) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (mul_nonneg H.hC (Real.rpow_nonneg (by positivity) _))
          _ = 4 * C * (R / 3) ^ (-1 - α) * R := by ring
      have hdiff_zero : Tendsto (fun R : ℝ =>
          D4 j (fun W => F W k) (R • u) - D4 j (fun W => F W k) (R • e4 0)) atTop (𝓝 0) := by
        have hdom : Tendsto (fun R : ℝ => 8 * C * (3 : ℝ) ^ (1 + α) * R ^ (-α)) atTop (𝓝 0) := by
          simpa using (tendsto_rpow_neg_atTop H.hα).const_mul (8 * C * (3 : ℝ) ^ (1 + α))
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [Ioi_mem_atTop (3 * R₀)] with R hR
        have hR_gt : 3 * R₀ < R := Set.mem_Ioi.mp hR
        have hR_pos : 0 < R := by linarith
        have h1 := hseg_cmp u hu hum R hR_gt
        have h2 := hseg_cmp (e4 0) (rad4_e4 0) he0m R hR_gt
        have htri : |D4 j (fun W => F W k) (R • u) - D4 j (fun W => F W k) (R • e4 0)| ≤
            |D4 j (fun W => F W k) (R • e4 m) - D4 j (fun W => F W k) (R • u)| +
            |D4 j (fun W => F W k) (R • e4 m) - D4 j (fun W => F W k) (R • e4 0)| := by
          have hsp : D4 j (fun W => F W k) (R • u) - D4 j (fun W => F W k) (R • e4 0) =
              (D4 j (fun W => F W k) (R • e4 m) - D4 j (fun W => F W k) (R • e4 0)) -
              (D4 j (fun W => F W k) (R • e4 m) - D4 j (fun W => F W k) (R • u)) := by ring
          rw [hsp]
          exact (abs_sub _ _).trans_eq (add_comm _ _)
        have hpow : (R / 3) ^ (-1 - α) * R = (3 : ℝ) ^ (1 + α) * R ^ (-α) := by
          rw [Real.div_rpow hR_pos.le (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
            show -(-1 - α) = 1 + α by ring]
          calc R ^ (-1 - α) * (3 : ℝ) ^ (1 + α) * R
              = (3 : ℝ) ^ (1 + α) * (R ^ (-1 - α) * R ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = (3 : ℝ) ^ (1 + α) * R ^ (-α) := by
                  rw [← Real.rpow_add hR_pos, show (-1 - α) + (1 : ℝ) = -α by ring]
        rw [Real.norm_eq_abs]
        calc |D4 j (fun W => F W k) (R • u) - D4 j (fun W => F W k) (R • e4 0)|
            ≤ 8 * C * ((R / 3) ^ (-1 - α) * R) := by linarith [htri, h1, h2]
          _ = 8 * C * (3 : ℝ) ^ (1 + α) * R ^ (-α) := by rw [hpow]; ring
      have hdiff_lim := hLu_tend.sub hA_tend
      have hsub0 : Lu - A k j = 0 := tendsto_nhds_unique hdiff_lim hdiff_zero
      linarith
    rw [← hLu_eq_A]; exact hLu_bd
  -- Step 3: Uniform Jacobian bound on `ext4 R₀`.
  have hDF_unif : ∀ Z ∈ ext4 R₀, ∀ k j : Fin 4,
      |D4 j (fun W => F W k) Z - A k j| ≤ (2 * C / α) * (rad4 Z) ^ (-α) := by
    intro Z hZ k j
    have hr_pos : 0 < rad4 Z := lt_trans hR₀_pos hZ
    let u : Vec4 := (rad4 Z)⁻¹ • Z
    have hu : rad4 u = 1 := by
      rw [rad4_smul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    have hZeq : (rad4 Z) • u = Z := by
      simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    simpa [hZeq] using hA_eq u k j hu (rad4 Z) hZ
  -- Step 4: Integrate `G(Z) = F(Z) - A *ᵥ Z` from `2 R₀ • e4 0` to `Z` on `ext4 (4 * R₀)`.
  let β : ℝ := min α (1 / 2)
  have hβ_pos : 0 < β := lt_min H.hα (by norm_num)
  have hβ_le_α : β ≤ α := min_le_left _ _
  have hβ_le_half : β ≤ 1 / 2 := min_le_right _ _
  let K0 : ℝ := 2 * C / α
  have hK0_nn : 0 ≤ K0 := div_nonneg (by linarith [H.hC]) H.hα.le
  let Z0 : Vec4 := (4 * R₀) • e4 0
  let B0 : ℝ := ∑ k : Fin 4, |F Z0 k - (A *ᵥ Z0) k|
  have hB0_nn : 0 ≤ B0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1β_pos : 0 < 1 - β := by linarith
  let C₁ : ℝ := B0 + 16 * K0 * (3 : ℝ) ^ β / (1 - β)
  refine ⟨A, hDF_unif, C₁, by positivity, ?_⟩
  intro Z hZ k
  have hr_gt : 4 * R₀ < rad4 Z := hZ
  have hr_pos : 0 < rad4 Z := by linarith
  have hr_ge1 : 1 ≤ rad4 Z := by linarith [H.hR₀]
  let r : ℝ := rad4 Z
  let u : Vec4 := r⁻¹ • Z
  have hu : rad4 u = 1 := by
    rw [rad4_smul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  have hZeq : r • u = Z := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  let G : Vec4 → ℝ := fun W => F W k - (A *ᵥ W) k
  have hG_seg_bd : ∀ (p v : Vec4) (ρ : ℝ), R₀ < ρ →
      (∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ rad4 (p + t • v)) →
      |G (p + v) - G p| ≤ 2 * rad4 v * (K0 * ρ ^ (-β)) := by
    intro p v ρ hρ hrad_ge
    have hρ_pos : 0 < ρ := lt_trans hR₀_pos hρ
    have hρ_ge1 : 1 ≤ ρ := le_trans H.hR₀ hρ.le
    have hpath : ∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ ext4 R₀ :=
      fun t ht => lt_of_lt_of_le hρ (hrad_ge t ht)
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => G (p + s • v))
          (∑ i : Fin 4, v i * (D4 i (fun W => F W k) (p + t • v) - A k i)) t := by
      intro t ht
      have hF := H.seg_F p v k hpath t ht
      have hlin : HasDerivAt (fun s => (A *ᵥ (p + s • v)) k) (∑ i : Fin 4, v i * A k i) t := by
        have hlin_eq : (fun s => (A *ᵥ (p + s • v)) k) =
            fun s => (A *ᵥ p) k + s * ∑ i : Fin 4, v i * A k i := by
          ext s; simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Fin.sum_univ_four]; ring
        rw [hlin_eq]
        simpa using! ((hasDerivAt_id' t).mul_const (∑ i : Fin 4, v i * A k i)).const_add ((A *ᵥ p) k)
      have hsub := hF.sub hlin
      convert hsub using 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    let φ : ℝ → ℝ := fun s => G (p + s • v)
    have hcont : ContinuousOn φ (Icc 0 1) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Ioo (0 : ℝ) 1) :=
      fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope φ zero_lt_one hcont hdiff
    have hdc := (hderiv c (Ioo_subset_Icc_self hc)).deriv
    rw [hdc, sub_zero, div_one] at hmv
    have hφ1 : φ 1 = G (p + v) := by simp [φ]
    have hφ0 : φ 0 = G p := by simp [φ]
    rw [hφ1, hφ0] at hmv
    rw [← hmv]
    calc |∑ i : Fin 4, v i * (D4 i (fun W => F W k) (p + c • v) - A k i)|
        ≤ ∑ i : Fin 4, |v i * (D4 i (fun W => F W k) (p + c • v) - A k i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 4, |v i| * (K0 * ρ ^ (-β)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have h1 := hDF_unif _ (hpath c (Ioo_subset_Icc_self hc)) k i
            have h2 : rad4 (p + c • v) ^ (-α) ≤ ρ ^ (-β) := by
              calc rad4 (p + c • v) ^ (-α) ≤ rad4 (p + c • v) ^ (-β) :=
                    Real.rpow_le_rpow_of_exponent_le (le_trans hρ_ge1 (hrad_ge c (Ioo_subset_Icc_self hc)))
                      (by linarith)
                _ ≤ ρ ^ (-β) :=
                    Real.rpow_le_rpow_of_nonpos hρ_pos (hrad_ge c (Ioo_subset_Icc_self hc)) (by linarith)
            exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hK0_nn)) (abs_nonneg _)
      _ = (∑ i : Fin 4, |v i|) * (K0 * ρ ^ (-β)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * rad4 v * (K0 * ρ ^ (-β)) :=
            mul_le_mul_of_nonneg_right (sum_abs_le_two_rad4 v)
              (mul_nonneg hK0_nn (Real.rpow_nonneg hρ_pos.le _))
  -- Step 4a: Radial step from `4 R₀ • u` to `r • u = Z`.
  have hradial : |G Z - G ((4 * R₀) • u)| ≤ (2 * K0 / (1 - β)) * r ^ (1 - β) := by
    let φ : ℝ → ℝ := fun s => G (s • u)
    let ψ : ℝ → ℝ := fun s => (2 * K0 / (1 - β)) * s ^ (1 - β)
    have h1β : 0 < 1 - β := by linarith
    have hφ_d : ∀ s ∈ Icc (4 * R₀) r,
        HasDerivAt φ (∑ i : Fin 4, u i * (D4 i (fun W => F W k) (s • u) - A k i)) s := by
      intro s hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have hpath : ∀ t ∈ Icc (0 : ℝ) 1, (s • u) + t • (0 : Vec4) ∈ ext4 R₀ := by
        intro t _; show R₀ < rad4 _; simp only [smul_zero, add_zero, rad4_smul, abs_of_pos hs_pos, hu, mul_one]
        linarith [hs.1]
      -- Use segment `(4*R₀) • u + t • ((r - 4*R₀) • u)` instead? Better: directly reparameterize via `seg_F`.
      have hF : HasDerivAt (fun x => F (x • u) k)
          (∑ i : Fin 4, u i * D4 i (fun W => F W k) (s • u)) s := by
        have hseg := H.seg_F ((s - 1 / 2) • u) u k (fun t ht => by
          have heq : (s - 1 / 2) • u + t • u = (s - 1 / 2 + t) • u := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [heq]; show R₀ < rad4 _
          have hpos : 0 < s - 1 / 2 + t := by linarith [hs.1, ht.1, H.hR₀]
          rw [rad4_smul, abs_of_pos hpos, hu, mul_one]; linarith [hs.1, ht.1, H.hR₀])
          (1 / 2) (by constructor <;> norm_num)
        have hpt : (s - 1 / 2) • u + (1 / 2 : ℝ) • u = s • u := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hseg' : HasDerivAt (fun s_1 => F ((s - 1 / 2) • u + s_1 • u) k)
            (∑ i : Fin 4, u i * D4 i (fun W => F W k) (s • u)) (s - (s - 1 / 2)) := by
          have h12 : s - (s - 1 / 2) = 1 / 2 := by ring
          rw [h12, ← hpt]; exact hseg
        have hcomp := hseg'.comp s ((hasDerivAt_id' s).sub_const (s - 1 / 2))
        change HasDerivAt (fun x => F ((s - 1 / 2) • u + (x - (s - 1 / 2)) • u) k) _ s at hcomp
        have hfun : (fun x => F ((s - 1 / 2) • u + (x - (s - 1 / 2)) • u) k) = fun x => F (x • u) k := by
          ext x; congr 1; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hfun, mul_one] at hcomp
        exact hcomp
      have hlin : HasDerivAt (fun x => (A *ᵥ (x • u)) k) (∑ i : Fin 4, u i * A k i) s := by
        have hlin_eq : (fun x => (A *ᵥ (x • u)) k) = fun x => x * ∑ i : Fin 4, u i * A k i := by
          ext x; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
        rw [hlin_eq]; simpa using! (hasDerivAt_id' s).mul_const (∑ i : Fin 4, u i * A k i)
      convert hF.sub hlin using 1
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    have hψ_d : ∀ s ∈ Icc (4 * R₀) r, HasDerivAt ψ (2 * K0 * s ^ (-β)) s := by
      intro s hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have hp := Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hs_pos.ne')
      convert hp.const_mul (2 * K0 / (1 - β)) using 1
      have hne : 1 - β ≠ 0 := h1β.ne'
      have hexp : 1 - β - 1 = -β := by ring
      rw [hexp]; field_simp [hne]
    have hgrad_bd : ∀ s ∈ Icc (4 * R₀) r,
        |∑ i : Fin 4, u i * (D4 i (fun W => F W k) (s • u) - A k i)| ≤ 2 * K0 * s ^ (-β) := by
      intro s hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have hs_ge1 : 1 ≤ s := by linarith [hs.1, H.hR₀]
      have hmem : s • u ∈ ext4 R₀ := by
        show R₀ < rad4 _; rw [rad4_smul, abs_of_pos hs_pos, hu, mul_one]; linarith [hs.1]
      calc |∑ i : Fin 4, u i * (D4 i (fun W => F W k) (s • u) - A k i)|
          ≤ ∑ i : Fin 4, |u i * (D4 i (fun W => F W k) (s • u) - A k i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 4, |u i| * (K0 * s ^ (-β)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have h1 := hDF_unif (s • u) hmem k i
              rw [rad4_smul, abs_of_pos hs_pos, hu, mul_one] at h1
              have h2 : s ^ (-α) ≤ s ^ (-β) := Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith)
              exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hK0_nn)) (abs_nonneg _)
        _ = (∑ i : Fin 4, |u i|) * (K0 * s ^ (-β)) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * rad4 u * (K0 * s ^ (-β)) :=
              mul_le_mul_of_nonneg_right (sum_abs_le_two_rad4 u)
                (mul_nonneg hK0_nn (Real.rpow_nonneg hs_pos.le _))
        _ = 2 * K0 * s ^ (-β) := by rw [hu]; ring
    have hmono1 : MonotoneOn (fun s => ψ s - φ s) (Icc (4 * R₀) r) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s hs => ((hψ_d s hs).sub (hφ_d s hs)).continuousAt.continuousWithinAt)
        (fun s hs => ((hψ_d s (interior_subset hs)).sub (hφ_d s (interior_subset hs))).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [((hψ_d s (interior_subset hs)).fun_sub (hφ_d s (interior_subset hs))).deriv]
          have := (abs_le.mp (hgrad_bd s (interior_subset hs))).2; linarith)
    have hmono2 : MonotoneOn (fun s => ψ s + φ s) (Icc (4 * R₀) r) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s hs => ((hψ_d s hs).add (hφ_d s hs)).continuousAt.continuousWithinAt)
        (fun s hs => ((hψ_d s (interior_subset hs)).add (hφ_d s (interior_subset hs))).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [((hψ_d s (interior_subset hs)).fun_add (hφ_d s (interior_subset hs))).deriv]
          have := (abs_le.mp (hgrad_bd s (interior_subset hs))).1; linarith)
    have h1 := hmono1 (left_mem_Icc.mpr hr_gt.le) (right_mem_Icc.mpr hr_gt.le) hr_gt.le
    have h2 := hmono2 (left_mem_Icc.mpr hr_gt.le) (right_mem_Icc.mpr hr_gt.le) hr_gt.le
    have hψ0_nn : 0 ≤ ψ (4 * R₀) :=
      mul_nonneg (div_nonneg (by linarith) h1β.le) (Real.rpow_nonneg (by positivity) _)
    rw [← hZeq, abs_le]
    constructor <;> dsimp only [φ, ψ] at h1 h2 hψ0_nn ⊢ <;> linarith
  -- Step 4b: Angular 2-segment step on sphere of radius `4 * R₀` from `Z0` to `(4 * R₀) • u`.
  have hang : |G ((4 * R₀) • u) - G Z0| ≤ 8 * K0 * (3 : ℝ) ^ β * r ^ (1 - β) := by
    obtain ⟨m, hm⟩ := exists_coord_sq_sum_le_half hu (rad4_e4 0)
    have hum : u m ^ 2 ≤ 1 / 2 := by linarith [sq_nonneg (e4 0 m)]
    have he0m : (e4 0 m) ^ 2 ≤ 1 / 2 := by linarith [sq_nonneg (u m)]
    have hseg : ∀ (v : Vec4), rad4 v = 1 → v m ^ 2 ≤ 1 / 2 →
        |G ((4 * R₀) • e4 m) - G ((4 * R₀) • v)| ≤ 4 * K0 * (3 : ℝ) ^ β * (4 * R₀) ^ (1 - β) := by
      intro v hv hvm
      have h1 := hG_seg_bd ((4 * R₀) • v) ((4 * R₀) • (e4 m - v)) (4 * R₀ / 3) (by linarith)
        (fun t ht => by
          have heq : (4 * R₀) • v + t • ((4 * R₀) • (e4 m - v)) =
              (4 * R₀) • ((1 - t) • v + t • e4 m) := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          rw [heq, rad4_smul, abs_of_pos (by positivity)]
          have := rad4_seg_e4_ge hv hvm ht.1 ht.2
          nlinarith)
      have hend : (4 * R₀) • v + (4 * R₀) • (e4 m - v) = (4 * R₀) • e4 m := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [hend] at h1
      have hrad_d : rad4 ((4 * R₀) • (e4 m - v)) ≤ 2 * (4 * R₀) := by
        rw [rad4_smul, abs_of_pos (by positivity)]
        have h2 := rad4_add_le (e4 m) (-v)
        rw [rad4_e4, rad4_neg, hv] at h2
        rw [sub_eq_add_neg]; nlinarith
      have hpow : (4 * R₀) * (4 * R₀ / 3) ^ (-β) = (3 : ℝ) ^ β * (4 * R₀) ^ (1 - β) := by
        rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_neg]
        calc (4 * R₀) * ((4 * R₀) ^ (-β) * (3 : ℝ) ^ β)
            = (3 : ℝ) ^ β * ((4 * R₀) ^ (1 : ℝ) * (4 * R₀) ^ (-β)) := by rw [Real.rpow_one]; ring
          _ = (3 : ℝ) ^ β * (4 * R₀) ^ (1 - β) := by
                rw [← Real.rpow_add (by positivity), show (1 : ℝ) + -β = 1 - β by ring]
      calc |G ((4 * R₀) • e4 m) - G ((4 * R₀) • v)|
          ≤ 2 * rad4 ((4 * R₀) • (e4 m - v)) * (K0 * (4 * R₀ / 3) ^ (-β)) := h1
        _ ≤ 2 * (2 * (4 * R₀)) * (K0 * (4 * R₀ / 3) ^ (-β)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * K0 * ((4 * R₀) * (4 * R₀ / 3) ^ (-β)) := by ring
        _ = 4 * K0 * (3 : ℝ) ^ β * (4 * R₀) ^ (1 - β) := by rw [hpow]; ring
    have ha := hseg u hu hum
    have hb := hseg (e4 0) (rad4_e4 0) he0m
    have htri : |G ((4 * R₀) • u) - G Z0| ≤
        |G ((4 * R₀) • e4 m) - G ((4 * R₀) • u)| + |G ((4 * R₀) • e4 m) - G Z0| := by
      have hsp : G ((4 * R₀) • u) - G Z0 =
          (G ((4 * R₀) • e4 m) - G Z0) - (G ((4 * R₀) • e4 m) - G ((4 * R₀) • u)) := by ring
      rw [hsp]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    have hmon : (4 * R₀) ^ (1 - β) ≤ r ^ (1 - β) :=
      Real.rpow_le_rpow (by positivity) hr_gt.le (by linarith)
    calc |G ((4 * R₀) • u) - G Z0| ≤ 8 * K0 * (3 : ℝ) ^ β * (4 * R₀) ^ (1 - β) := by linarith
      _ ≤ 8 * K0 * (3 : ℝ) ^ β * r ^ (1 - β) := mul_le_mul_of_nonneg_left hmon (by positivity)
  -- Combine base + angular + radial bounds.
  have hbase : |G Z0| ≤ B0 * r ^ (1 - β) := by
    have h1 : |G Z0| ≤ B0 :=
      Finset.single_le_sum (fun i _ => abs_nonneg (F Z0 i - (A *ᵥ Z0) i)) (Finset.mem_univ k)
    have h2 : (1 : ℝ) ≤ r ^ (1 - β) := Real.one_le_rpow hr_ge1 (by linarith)
    calc |G Z0| ≤ B0 * 1 := by linarith
      _ ≤ B0 * r ^ (1 - β) := mul_le_mul_of_nonneg_left h2 hB0_nn
  have htri : |G Z| ≤ |G Z - G ((4 * R₀) • u)| + |G ((4 * R₀) • u) - G Z0| + |G Z0| := by
    have h1 := abs_add_le (G Z - G ((4 * R₀) • u)) (G ((4 * R₀) • u))
    have h2 := abs_add_le (G ((4 * R₀) • u) - G Z0) (G Z0)
    simp only [sub_add_cancel] at h1 h2; linarith
  have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ β := Real.one_le_rpow (by norm_num) hβ_pos.le
  have hcoef : 2 * K0 / (1 - β) + 8 * K0 * (3 : ℝ) ^ β ≤ 16 * K0 * (3 : ℝ) ^ β / (1 - β) := by
    have h1β : 0 < 1 - β := by linarith
    have h1β_le : 1 - β ≤ 1 := by linarith
    rw [le_div_iff₀ h1β]
    have hstep1 : 2 * K0 / (1 - β) * (1 - β) = 2 * K0 := div_mul_cancel₀ _ h1β.ne'
    have hstep2 : 8 * K0 * (3 : ℝ) ^ β * (1 - β) ≤ 8 * K0 * (3 : ℝ) ^ β :=
      mul_le_of_le_one_right (by positivity) h1β_le
    nlinarith
  have hr_nn : 0 ≤ r ^ (1 - β) := Real.rpow_nonneg hr_pos.le _
  have hcomb : (B0 + (2 * K0 / (1 - β) + 8 * K0 * (3 : ℝ) ^ β)) * r ^ (1 - β) ≤ C₁ * r ^ (1 - β) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) hr_nn
  show |G Z| ≤ C₁ * r ^ (1 - β)
  linarith [htri, hradial, hang, hbase, hcomb]

/-- Orthogonality of the asymptotic Jacobian `A` of an asymptotic isometry `F`:
if `(DF Z)ᵀ * g (F Z) * (DF Z) = g Z`, `DF Z → A`, `g Z → 1`, and `rad4 (F Z) → ∞`,
then `Aᵀ * A = 1`. -/
theorem asymptotic_isometry_orthogonal {F : Vec4 → Vec4} {g : Vec4 → Mat4} {A : Mat4}
    (hDF : Tendsto (fun R : ℝ => (fun k j => D4 j (fun W => F W k) (R • e4 0)) : ℝ → Mat4)
      atTop (𝓝 A))
    (hF_top : Tendsto (fun R : ℝ => rad4 (F (R • e4 0))) atTop atTop)
    (hg : ∀ Z_seq : ℝ → Vec4, Tendsto (fun R => rad4 (Z_seq R)) atTop atTop →
      Tendsto (fun R => g (Z_seq R)) atTop (𝓝 1))
    (hiso : ∀ᶠ R : ℝ in atTop,
      let J : Mat4 := fun k j => D4 j (fun W => F W k) (R • e4 0)
      Jᵀ * g (F (R • e4 0)) * J = g (R • e4 0)) :
    Aᵀ * A = 1 := by
  have hrad_id : Tendsto (fun R : ℝ => rad4 (R • e4 0)) atTop atTop := by
    refine tendsto_id.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    change R = rad4 (R • e4 0); rw [rad4_smul, abs_of_pos hR, rad4_e4, mul_one]
  have hg1 : Tendsto (fun R => g (R • e4 0)) atTop (𝓝 1) := hg _ hrad_id
  have hg2 : Tendsto (fun R => g (F (R • e4 0))) atTop (𝓝 1) := hg _ hF_top
  have hcontT : Continuous (fun M : Mat4 => Mᵀ) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp (continuous_apply j)
  have hDF_T : Tendsto (fun R : ℝ => ((fun k j => D4 j (fun W => F W k) (R • e4 0)) : Mat4)ᵀ)
      atTop (𝓝 Aᵀ) := (hcontT.tendsto A).comp hDF
  have hlhs : Tendsto (fun R : ℝ =>
      let J : Mat4 := fun k j => D4 j (fun W => F W k) (R • e4 0)
      Jᵀ * g (F (R • e4 0)) * J) atTop (𝓝 (Aᵀ * 1 * A)) :=
    (hDF_T.mul hg2).mul hDF
  have heq : Aᵀ * 1 * A = 1 := tendsto_nhds_unique hlhs (hg1.congr' (hiso.mono fun _ h => h.symm))
  simpa using heq

/-- Composition law for asymptotic linear limits: if `DF(Z) → A` and `DG(Z) → B` as `rad4 Z → ∞`,
and `D(F ∘ G)(Z) = DF(G Z) * DG(Z)` with `rad4 (G Z) → ∞`, then `D(F ∘ G) → A * B`. -/
theorem asymptotic_comp_limit {DF DG DFG : Vec4 → Mat4} {G : Vec4 → Vec4} {A B : Mat4}
    (hDF : ∀ Z_seq : ℝ → Vec4, Tendsto (fun R => rad4 (Z_seq R)) atTop atTop →
      Tendsto (fun R => DF (Z_seq R)) atTop (𝓝 A))
    (hDG : Tendsto (fun R : ℝ => DG (R • e4 0)) atTop (𝓝 B))
    (hG_top : Tendsto (fun R : ℝ => rad4 (G (R • e4 0))) atTop atTop)
    (hchain : ∀ᶠ R : ℝ in atTop, DFG (R • e4 0) = DF (G (R • e4 0)) * DG (R • e4 0)) :
    Tendsto (fun R : ℝ => DFG (R • e4 0)) atTop (𝓝 (A * B)) := by
  have h1 := (hDF (fun R => G (R • e4 0)) hG_top).mul hDG
  exact h1.congr' (hchain.mono fun _ h => h.symm)

/-! ## §10.1 Part 2: Equivariant Coordinate Averaging `Z̃` and Faithfulness -/

/-- The torus-equivariant averaged coordinates
`Z̃(Z) = ∫₀¹ ∫₀¹ A(t₁, t₂)ᵀ *ᵥ F(t₁, t₂, Z) dt₂ dt₁`. -/
def equivariantAvg (A : ℝ → ℝ → Mat4) (F : ℝ → ℝ → Vec4 → Vec4) (Z : Vec4) : Vec4 :=
  fun k => ∫ t₁ in (0 : ℝ)..1, ∫ t₂ in (0 : ℝ)..1, ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k

/-- Helper: shifting a `1`-periodic function by `s` leaves `∫ t in 0..1, f (t + s)` unchanged. -/
theorem intervalIntegral_periodic_shift {f : ℝ → ℝ} (hf : Function.Periodic f 1) (s : ℝ) :
    ∫ t in (0 : ℝ)..1, f (t + s) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_add_right f s]
  simpa [add_comm] using! hf.intervalIntegral_add_eq s 0

/-- Helper: pulling a constant matrix multiplication `M *ᵥ _` out of a `1`-interval integral. -/
theorem intervalIntegral_mulVec (M : Mat4) (g : ℝ → Vec4)
    (hg : ∀ j : Fin 4, IntervalIntegrable (fun t => g t j) MeasureTheory.volume 0 1) (k : Fin 4) :
    ∫ t in (0 : ℝ)..1, (M *ᵥ g t) k = (M *ᵥ fun j => ∫ t in (0 : ℝ)..1, g t j) k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [intervalIntegral.integral_finsetSum fun j _ => (hg j).const_mul (M k j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact intervalIntegral.integral_const_mul (M k j) (fun t => g t j)

/-- **Exact Equivariance of Averaged Coordinates**:
`Z̃(F s₁ s₂ Z) = A s₁ s₂ *ᵥ Z̃(Z)` for all `(s₁, s₂) ∈ ℝ²`. -/
private theorem orth_mul_transpose {Q : Mat4} (h : Qᵀ * Q = 1) : Q * Qᵀ = 1 := by
  have hdet : Q.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h
    simp [Matrix.det_mul, Matrix.det_transpose, h0] at this
  have hinv : Q⁻¹ = Qᵀ := by
    calc Q⁻¹ = 1 * Q⁻¹ := (Matrix.one_mul _).symm
      _ = (Qᵀ * Q) * Q⁻¹ := by rw [h]
      _ = Qᵀ * (Q * Q⁻¹) := Matrix.mul_assoc _ _ _
      _ = Qᵀ * 1 := by rw [Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hdet)]
      _ = Qᵀ := Matrix.mul_one _
  rw [← hinv]
  exact Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hdet)

theorem equivariantAvg_equivariant {A : ℝ → ℝ → Mat4} {F : ℝ → ℝ → Vec4 → Vec4}
    (hA_per1 : ∀ t₁ t₂, A (t₁ + 1) t₂ = A t₁ t₂)
    (hA_per2 : ∀ t₁ t₂, A t₁ (t₂ + 1) = A t₁ t₂)
    (hA_mul : ∀ t₁ t₂ s₁ s₂, A (t₁ + s₁) (t₂ + s₂) = A t₁ t₂ * A s₁ s₂)
    (hA_orth : ∀ t₁ t₂, (A t₁ t₂)ᵀ * A t₁ t₂ = 1)
    (hF_per1 : ∀ t₁ t₂ Z, F (t₁ + 1) t₂ Z = F t₁ t₂ Z)
    (hF_per2 : ∀ t₁ t₂ Z, F t₁ (t₂ + 1) Z = F t₁ t₂ Z)
    (hF_act : ∀ t₁ t₂ s₁ s₂ Z, F t₁ t₂ (F s₁ s₂ Z) = F (t₁ + s₁) (t₂ + s₂) Z)
    (hcont : ∀ Z, Continuous (fun p : ℝ × ℝ => (A p.1 p.2)ᵀ *ᵥ F p.1 p.2 Z))
    (s₁ s₂ : ℝ) (Z : Vec4) :
    equivariantAvg A F (F s₁ s₂ Z) = A s₁ s₂ *ᵥ equivariantAvg A F Z := by
  have hA_trans : ∀ t₁ t₂, (A t₁ t₂)ᵀ = A s₁ s₂ * (A (t₁ + s₁) (t₂ + s₂))ᵀ := by
    intro t₁ t₂
    have hmul : A (t₁ + s₁) (t₂ + s₂) = A t₁ t₂ * A s₁ s₂ := hA_mul t₁ t₂ s₁ s₂
    have horth : A s₁ s₂ * (A s₁ s₂)ᵀ = 1 := by
      have h1 := hA_orth s₁ s₂
      exact orth_mul_transpose h1
    calc (A t₁ t₂)ᵀ = 1 * (A t₁ t₂)ᵀ := (Matrix.one_mul _).symm
      _ = (A s₁ s₂ * (A s₁ s₂)ᵀ) * (A t₁ t₂)ᵀ := by rw [horth]
      _ = A s₁ s₂ * ((A s₁ s₂)ᵀ * (A t₁ t₂)ᵀ) := by rw [Matrix.mul_assoc]
      _ = A s₁ s₂ * (A t₁ t₂ * A s₁ s₂)ᵀ := by rw [Matrix.transpose_mul]
      _ = A s₁ s₂ * (A (t₁ + s₁) (t₂ + s₂))ᵀ := by rw [hmul]
  have hcont_inner : ∀ t₁ j,
      IntervalIntegrable (fun t₂ => ((A (t₁ + s₁) (t₂ + s₂))ᵀ *ᵥ F (t₁ + s₁) (t₂ + s₂) Z) j)
        MeasureTheory.volume 0 1 := by
    intro t₁ j
    have hc : Continuous (fun t₂ : ℝ => ((A (t₁ + s₁) (t₂ + s₂))ᵀ *ᵥ F (t₁ + s₁) (t₂ + s₂) Z) j) :=
      (continuous_apply j).comp ((hcont Z).comp (continuous_const.prodMk (continuous_id.add continuous_const)))
    exact hc.intervalIntegrable 0 1
  have hcont_inner0 : ∀ t₁ j,
      IntervalIntegrable (fun t₂ => ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) j) MeasureTheory.volume 0 1 := by
    intro t₁ j
    have hc : Continuous (fun t₂ : ℝ => ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) j) :=
      (continuous_apply j).comp ((hcont Z).comp (continuous_const.prodMk continuous_id))
    exact hc.intervalIntegrable 0 1
  have hshift2 : ∀ t₁ j,
      ∫ t₂ in (0 : ℝ)..1, ((A (t₁ + s₁) (t₂ + s₂))ᵀ *ᵥ F (t₁ + s₁) (t₂ + s₂) Z) j =
      ∫ t₂ in (0 : ℝ)..1, ((A (t₁ + s₁) t₂)ᵀ *ᵥ F (t₁ + s₁) t₂ Z) j := by
    intro t₁ j
    exact intervalIntegral_periodic_shift
      (f := fun t₂ => ((A (t₁ + s₁) t₂)ᵀ *ᵥ F (t₁ + s₁) t₂ Z) j)
      (fun t₂ => by dsimp only; rw [hA_per2, hF_per2]) s₂
  have hcont_outer : ∀ j,
      IntervalIntegrable (fun t₁ => ∫ t₂ in (0 : ℝ)..1, ((A (t₁ + s₁) t₂)ᵀ *ᵥ F (t₁ + s₁) t₂ Z) j)
        MeasureTheory.volume 0 1 := by
    intro j
    have hc : Continuous (fun t₁ : ℝ => ∫ t₂ in (0 : ℝ)..1, ((A (t₁ + s₁) t₂)ᵀ *ᵥ F (t₁ + s₁) t₂ Z) j) := by
      have h2 : Continuous (Function.uncurry fun t₁ t₂ =>
          ((A (t₁ + s₁) t₂)ᵀ *ᵥ F (t₁ + s₁) t₂ Z) j) :=
        (continuous_apply j).comp ((hcont Z).comp
          (((continuous_fst.add continuous_const).prodMk continuous_snd)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 1
    exact hc.intervalIntegrable 0 1
  ext k
  simp only [equivariantAvg]
  have hstep1 : ∀ t₁ t₂,
      ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ (F s₁ s₂ Z)) k =
      (A s₁ s₂ *ᵥ ((A (t₁ + s₁) (t₂ + s₂))ᵀ *ᵥ F (t₁ + s₁) (t₂ + s₂) Z)) k := by
    intro t₁ t₂
    rw [hF_act, hA_trans t₁ t₂, Matrix.mulVec_mulVec]
  simp_rw [hstep1]
  have hstep2 : ∀ t₁,
      ∫ t₂ in (0 : ℝ)..1, (A s₁ s₂ *ᵥ ((A (t₁ + s₁) (t₂ + s₂))ᵀ *ᵥ F (t₁ + s₁) (t₂ + s₂) Z)) k =
      (A s₁ s₂ *ᵥ fun j => ∫ t₂ in (0 : ℝ)..1, ((A (t₁ + s₁) t₂)ᵀ *ᵥ F (t₁ + s₁) t₂ Z) j) k := by
    intro t₁
    rw [intervalIntegral_mulVec (A s₁ s₂) _ (hcont_inner t₁) k]
    congr 1; ext j; exact hshift2 t₁ j
  simp_rw [hstep2]
  rw [intervalIntegral_mulVec (A s₁ s₂) _ hcont_outer k]
  congr 1; ext j
  exact intervalIntegral_periodic_shift
    (f := fun t₁ => ∫ t₂ in (0 : ℝ)..1, ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) j)
    (fun t₁ => by dsimp only; simp_rw [hA_per1, hF_per1]) s₁

/-- **Asymptotic Identity of Averaged Coordinates**:
If `|((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k - Z k| ≤ C * (rad4 Z) ^ (1 - β)` uniformly on `[0, 1]²`,
then `|Z̃(Z) k - Z k| ≤ C * (rad4 Z) ^ (1 - β)`. -/
theorem equivariantAvg_sub_id_le {A : ℝ → ℝ → Mat4} {F : ℝ → ℝ → Vec4 → Vec4}
    {Z : Vec4} {B : ℝ} (_hB : 0 ≤ B)
    (hcont : Continuous (fun p : ℝ × ℝ => (A p.1 p.2)ᵀ *ᵥ F p.1 p.2 Z))
    (hbd : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ∀ k : Fin 4,
      |((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k - Z k| ≤ B)
    (k : Fin 4) :
    |equivariantAvg A F Z k - Z k| ≤ B := by
  have hinner : ∀ t₁ ∈ Icc (0 : ℝ) 1,
      |(∫ t₂ in (0 : ℝ)..1, ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k) - Z k| ≤ B := by
    intro t₁ ht₁
    have hc : Continuous (fun t₂ : ℝ => ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k - Z k) :=
      ((continuous_apply k).comp (hcont.comp (continuous_const.prodMk continuous_id))).sub continuous_const
    have hint : IntervalIntegrable (fun t₂ => ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k) MeasureTheory.volume 0 1 :=
      ((continuous_apply k).comp (hcont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1
    have heq : (∫ t₂ in (0 : ℝ)..1, ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k) - Z k =
        ∫ t₂ in (0 : ℝ)..1, (((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k - Z k) := by
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const]; simp
    rw [heq]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := B) (f := fun t₂ => ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k - Z k) (fun t₂ ht₂ => by
        rw [Set.uIoc_of_le zero_le_one] at ht₂
        rw [Real.norm_eq_abs]; exact hbd t₁ ht₁ t₂ ⟨ht₂.1.le, ht₂.2⟩ k)
    simpa [Real.norm_eq_abs] using hnorm
  have hc_outer : Continuous (fun t₁ : ℝ => ∫ t₂ in (0 : ℝ)..1, ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun t₁ t₂ => ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k) from
        (continuous_apply k).comp hcont) 0 1
  have heq : equivariantAvg A F Z k - Z k =
      ∫ t₁ in (0 : ℝ)..1, ((∫ t₂ in (0 : ℝ)..1, ((A t₁ t₂)ᵀ *ᵥ F t₁ t₂ Z) k) - Z k) := by
    rw [equivariantAvg, intervalIntegral.integral_sub (hc_outer.intervalIntegrable 0 1)
      intervalIntegrable_const]
    simp
  rw [heq]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := B) (fun t₁ ht₁ => by
      rw [Set.uIoc_of_le zero_le_one] at ht₁
      rw [Real.norm_eq_abs]; exact hinner t₁ ⟨ht₁.1.le, ht₁.2⟩)
  simpa [Real.norm_eq_abs] using hnorm

/-- **Global Exterior Injectivity of Near-Identity Maps**:
If `Z̃ : Vec4 → Vec4` is a `C¹` map on `ext4 R₁` with `|D4 j (Z̃ · k - id · k) Z| ≤ 1 / 100`
on `ext4 R₁`, then `Z̃` is injective on `ext4 (3 * R₁)`. -/
theorem near_id_injOn_ext4 {Ztilde : Vec4 → Vec4} {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hseg : ∀ (p v : Vec4) (k : Fin 4), (∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ ext4 R₁) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => Ztilde (p + s • v) k - (p + s • v) k)
          (∑ i : Fin 4, v i * D4 i (fun W => Ztilde W k - W k) (p + t • v)) t)
    (hbd : ∀ Z ∈ ext4 R₁, ∀ i k : Fin 4, |D4 i (fun W => Ztilde W k - W k) Z| ≤ 1 / 100) :
    Set.InjOn Ztilde (ext4 (3 * R₁)) := by
  intro Z₁ hZ₁ Z₂ hZ₂ heq
  by_contra hne
  have hd_pos : 0 < rad4 (Z₂ - Z₁) := rad4_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
  -- Check whether the direct segment `Z₁ → Z₂` stays in `ext4 R₁`; if not, route via a
  -- point `M` perpendicular/radial so both segments stay in `ext4 R₁` with total length `≤ 4 * rad4 (Z₂ - Z₁)`.
  let E : Vec4 → Vec4 := fun W => fun k => Ztilde W k - W k
  have hE_eq : E Z₂ - E Z₁ = -(Z₂ - Z₁) := by
    ext k; simp only [E, Pi.sub_apply, Pi.neg_apply, heq]; ring
  have hE_seg : ∀ (p v : Vec4), (∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ ext4 R₁) →
      rad4 (E (p + v) - E p) ≤ (1 / 25 : ℝ) * rad4 v := by
    intro p v hpath
    have hcomp : ∀ k : Fin 4, |E (p + v) k - E p k| ≤ (1 / 50 : ℝ) * rad4 v := by
      intro k
      have h1 := segment_mvt_vec4 (g := fun W => E W k) (p := p) (v := v) (B := 1 / 100)
        (by norm_num) (hseg p v k hpath) (fun t ht i => hbd _ (hpath t ht) i k)
      linarith
    have hsq : ∑ k : Fin 4, (E (p + v) k - E p k) ^ 2 ≤ ((1 / 25 : ℝ) * rad4 v) ^ 2 := by
      calc ∑ k : Fin 4, (E (p + v) k - E p k) ^ 2
          ≤ ∑ _k : Fin 4, ((1 / 50 : ℝ) * rad4 v) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcomp k) 2
        _ = 4 * ((1 / 50 : ℝ) * rad4 v) ^ 2 := by simp
        _ = ((1 / 25 : ℝ) * rad4 v) ^ 2 := by ring
    calc rad4 (E (p + v) - E p) = Real.sqrt (∑ k : Fin 4, (E (p + v) k - E p k) ^ 2) := rfl
      _ ≤ Real.sqrt (((1 / 25 : ℝ) * rad4 v) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (1 / 25 : ℝ) * rad4 v := Real.sqrt_sq (mul_nonneg (by norm_num) (rad4_nonneg v))
  by_cases hdir : ∀ t ∈ Icc (0 : ℝ) 1, Z₁ + t • (Z₂ - Z₁) ∈ ext4 R₁
  · have h1 := hE_seg Z₁ (Z₂ - Z₁) hdir
    rw [add_sub_cancel, hE_eq, rad4_neg] at h1
    linarith
  · -- Direct segment entered the ball `rad4 ≤ R₁`, so `rad4 (Z₂ - Z₁) ≥ 4 * R₁`!
    push Not at hdir
    obtain ⟨t₀, ht₀, hleR⟩ := hdir
    have hrad_le : rad4 (Z₁ + t₀ • (Z₂ - Z₁)) ≤ R₁ := not_lt.mp hleR
    have hdist_ge : 4 * R₁ ≤ rad4 (Z₂ - Z₁) := by
      have h1 : rad4 Z₁ - t₀ * rad4 (Z₂ - Z₁) ≤ rad4 (Z₁ + t₀ • (Z₂ - Z₁)) := by
        have := rad4_sub_ge' Z₁ (-(t₀ • (Z₂ - Z₁)))
        rw [sub_neg_eq_add, rad4_neg, rad4_smul, abs_of_nonneg ht₀.1] at this; exact this
      have h2 : rad4 Z₂ - (1 - t₀) * rad4 (Z₂ - Z₁) ≤ rad4 (Z₁ + t₀ • (Z₂ - Z₁)) := by
        have hEq : Z₂ - (1 - t₀) • (Z₂ - Z₁) = Z₁ + t₀ • (Z₂ - Z₁) := by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have := rad4_sub_ge' Z₂ ((1 - t₀) • (Z₂ - Z₁))
        rw [hEq, rad4_smul, abs_of_nonneg (by linarith [ht₀.2])] at this; exact this
      have hZ1 : 3 * R₁ < rad4 Z₁ := hZ₁
      have hZ2 : 3 * R₁ < rad4 Z₂ := hZ₂
      linarith
    -- Pick a unit basis vector `e4 m` with `(u₁ m)^2 + (u₂ m)^2 ≤ 1/2` where `u_i = Z_i / rad4 Z_i`,
    -- and route `Z₁ → r₁ • e4 m → r₂ • e4 m → Z₂` (3 exterior segments!).
    let r₁ := rad4 Z₁; let r₂ := rad4 Z₂
    have hr₁_pos : 0 < r₁ := by linarith [show 3 * R₁ < r₁ from hZ₁]
    have hr₂_pos : 0 < r₂ := by linarith [show 3 * R₁ < r₂ from hZ₂]
    let u₁ := r₁⁻¹ • Z₁; let u₂ := r₂⁻¹ • Z₂
    have hu₁ : rad4 u₁ = 1 := by
      rw [rad4_smul, abs_of_pos (inv_pos.mpr hr₁_pos), inv_mul_cancel₀ hr₁_pos.ne']
    have hu₂ : rad4 u₂ = 1 := by
      rw [rad4_smul, abs_of_pos (inv_pos.mpr hr₂_pos), inv_mul_cancel₀ hr₂_pos.ne']
    obtain ⟨m, hm⟩ := exists_coord_sq_sum_le_half hu₁ hu₂
    have hm1 : u₁ m ^ 2 ≤ 1 / 2 := by linarith [sq_nonneg (u₂ m)]
    have hm2 : u₂ m ^ 2 ≤ 1 / 2 := by linarith [sq_nonneg (u₁ m)]
    let P₁ : Vec4 := r₁ • e4 m
    let P₂ : Vec4 := r₂ • e4 m
    have hP1 : ∀ t ∈ Icc (0 : ℝ) 1, Z₁ + t • (P₁ - Z₁) ∈ ext4 R₁ := by
      intro t ht
      have heq : Z₁ + t • (P₁ - Z₁) = r₁ • ((1 - t) • u₁ + t • e4 m) := by
        ext i; simp only [P₁, u₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hr₁_pos.ne']; ring
      rw [heq]; show R₁ < rad4 _
      rw [rad4_smul, abs_of_pos hr₁_pos]
      have := rad4_seg_e4_ge hu₁ hm1 ht.1 ht.2
      nlinarith [show 3 * R₁ < r₁ from hZ₁]
    have hP12 : ∀ t ∈ Icc (0 : ℝ) 1, P₁ + t • (P₂ - P₁) ∈ ext4 R₁ := by
      intro t ht
      have heq : P₁ + t • (P₂ - P₁) = ((1 - t) * r₁ + t * r₂) • e4 m := by
        ext i; simp only [P₁, P₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]; show R₁ < rad4 _
      have hpos : 3 * R₁ < (1 - t) * r₁ + t * r₂ := by
        have hr1_gt : 3 * R₁ < r₁ := hZ₁
        have hr2_gt : 3 * R₁ < r₂ := hZ₂
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          nlinarith [ht.2, mul_pos ht_pos (show 0 < r₂ - 3 * R₁ by linarith)]
      rw [rad4_smul, abs_of_pos (by linarith), rad4_e4, mul_one]; linarith
    have hP2 : ∀ t ∈ Icc (0 : ℝ) 1, P₂ + t • (Z₂ - P₂) ∈ ext4 R₁ := by
      intro t ht
      have heq : P₂ + t • (Z₂ - P₂) = r₂ • ((1 - (1 - t)) • u₂ + (1 - t) • e4 m) := by
        ext i; simp only [P₂, u₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hr₂_pos.ne']; ring
      rw [heq]; show R₁ < rad4 _
      rw [rad4_smul, abs_of_pos hr₂_pos]
      have := rad4_seg_e4_ge (t := 1 - t) hu₂ hm2 (by linarith [ht.2]) (by linarith [ht.1])
      have hr2_gt : 3 * R₁ < r₂ := hZ₂
      nlinarith
    have hs1 := hE_seg Z₁ (P₁ - Z₁) hP1
    have hs2 := hE_seg P₁ (P₂ - P₁) hP12
    have hs3 := hE_seg P₂ (Z₂ - P₂) hP2
    rw [add_sub_cancel] at hs1 hs2 hs3
    have htri : rad4 (E Z₂ - E Z₁) ≤ rad4 (E P₁ - E Z₁) + rad4 (E P₂ - E P₁) + rad4 (E Z₂ - E P₂) := by
      have h1 := rad4_add_le (E P₁ - E Z₁) (E P₂ - E P₁)
      have h2 := rad4_add_le ((E P₁ - E Z₁) + (E P₂ - E P₁)) (E Z₂ - E P₂)
      have hEq : (E P₁ - E Z₁) + (E P₂ - E P₁) + (E Z₂ - E P₂) = E Z₂ - E Z₁ := by ext i; simp
      rw [hEq] at h2; linarith
    have hradP1 : rad4 P₁ = r₁ := by rw [rad4_smul, abs_of_pos hr₁_pos, rad4_e4, mul_one]
    have hradP2 : rad4 P₂ = r₂ := by rw [rad4_smul, abs_of_pos hr₂_pos, rad4_e4, mul_one]
    have hlen1 : rad4 (P₁ - Z₁) ≤ 2 * r₁ := by
      rw [sub_eq_add_neg]; exact (rad4_add_le P₁ (-Z₁)).trans (by rw [rad4_neg, hradP1]; linarith)
    have hlen2 : rad4 (P₂ - P₁) ≤ r₁ + r₂ := by
      rw [sub_eq_add_neg]; exact (rad4_add_le P₂ (-P₁)).trans (by rw [rad4_neg, hradP1, hradP2]; linarith)
    have hlen3 : rad4 (Z₂ - P₂) ≤ 2 * r₂ := by
      rw [sub_eq_add_neg]; exact (rad4_add_le Z₂ (-P₂)).trans (by rw [rad4_neg, hradP2]; linarith)
    have hr12_le : r₁ + r₂ ≤ (3 / 2 : ℝ) * rad4 (Z₂ - Z₁) := by
      have h1 : r₁ - t₀ * rad4 (Z₂ - Z₁) ≤ R₁ := by
        have := rad4_sub_ge' Z₁ (-(t₀ • (Z₂ - Z₁)))
        rw [sub_neg_eq_add, rad4_neg, rad4_smul, abs_of_nonneg ht₀.1] at this; linarith
      have h2 : r₂ - (1 - t₀) * rad4 (Z₂ - Z₁) ≤ R₁ := by
        have hEq : Z₂ - (1 - t₀) • (Z₂ - Z₁) = Z₁ + t₀ • (Z₂ - Z₁) := by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have := rad4_sub_ge' Z₂ ((1 - t₀) • (Z₂ - Z₁))
        rw [hEq, rad4_smul, abs_of_nonneg (by linarith [ht₀.2])] at this; linarith
      linarith
    rw [hE_eq, rad4_neg] at htri
    linarith

/-- **Faithfulness of the Asymptotic Linear Representation**:
If `Z̃` is equivariant (`Z̃(F s₁ s₂ Z) = A s₁ s₂ *ᵥ Z̃(Z)`), injective on `ext4 R₂`,
and `F` is effective on `ext4 R₃`, then `A s₁ s₂ = 1` implies `s₁, s₂ ∈ ℤ`. -/
theorem linear_rep_faithful {A : ℝ → ℝ → Mat4} {F : ℝ → ℝ → Vec4 → Vec4} {Ztilde : Vec4 → Vec4}
    {R₂ R₃ : ℝ} (hR : R₂ ≤ R₃)
    (hequiv : ∀ s₁ s₂ Z, Ztilde (F s₁ s₂ Z) = A s₁ s₂ *ᵥ Ztilde Z)
    (hinj : Set.InjOn Ztilde (ext4 R₂))
    (hmaps : ∀ s₁ s₂, ∀ Z ∈ ext4 R₃, F s₁ s₂ Z ∈ ext4 R₂)
    (heff : ∀ s₁ s₂, (∀ Z ∈ ext4 R₃, F s₁ s₂ Z = Z) → (∃ m : ℤ, s₁ = m) ∧ (∃ n : ℤ, s₂ = n))
    {s₁ s₂ : ℝ} (h1 : A s₁ s₂ = 1) :
    (∃ m : ℤ, s₁ = m) ∧ (∃ n : ℤ, s₂ = n) := by
  refine heff s₁ s₂ fun Z hZ => ?_
  have hZ2 : Z ∈ ext4 R₂ := lt_of_le_of_lt hR hZ
  have hFZ2 : F s₁ s₂ Z ∈ ext4 R₂ := hmaps s₁ s₂ Z hZ
  have hEq : Ztilde (F s₁ s₂ Z) = Ztilde Z := by
    rw [hequiv, h1, Matrix.one_mulVec]
  exact hinj hFZ2 hZ2 hEq

/-! ## §10.1 Part 3: Simultaneous Orthogonal Block-Diagonalization and Unimodular Standard Planes -/

/-- Standard `4×4` skew-symmetric block-diagonal matrix with plane frequencies `(a, b)`. -/
def skewBlock (a b : ℝ) : Mat4 := fun i j =>
  match i, j with
  | 0, 1 => -a
  | 1, 0 => a
  | 2, 3 => -b
  | 3, 2 => b
  | _, _ => 0

/-- Standard `4×4` block-diagonal rotation matrix with plane angles `(a, b)`. -/
def blockRot (a b : ℝ) : Mat4 := fun i j =>
  match i, j with
  | 0, 0 => Real.cos a
  | 0, 1 => -Real.sin a
  | 1, 0 => Real.sin a
  | 1, 1 => Real.cos a
  | 2, 2 => Real.cos b
  | 2, 3 => -Real.sin b
  | 3, 2 => Real.sin b
  | 3, 3 => Real.cos b
  | _, _ => 0

theorem blockRot_zero : blockRot 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockRot]

theorem blockRot_add (a₁ b₁ a₂ b₂ : ℝ) :
    blockRot (a₁ + a₂) (b₁ + b₂) = blockRot a₁ b₁ * blockRot a₂ b₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockRot, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_add, Real.sin_add] <;> ring

theorem blockRot_transpose (a b : ℝ) : (blockRot a b)ᵀ = blockRot (-a) (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockRot, Real.cos_neg, Real.sin_neg]

theorem blockRot_mul_transpose (a b : ℝ) : blockRot a b * (blockRot a b)ᵀ = 1 := by
  rw [blockRot_transpose, ← blockRot_add, add_neg_cancel, add_neg_cancel, blockRot_zero]

theorem hasDerivAt_blockRot_entry (a b t : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s => blockRot (s * a) (s * b) i j)
      ((skewBlock a b * blockRot (t * a) (t * b)) i j) t := by
  have hca : HasDerivAt (fun s => Real.cos (s * a)) (-Real.sin (t * a) * a) t := by
    have h := (Real.hasDerivAt_cos (t * a)).comp t (by simpa using! (hasDerivAt_id' t).mul_const a)
    exact h
  have hsa : HasDerivAt (fun s => Real.sin (s * a)) (Real.cos (t * a) * a) t := by
    have h := (Real.hasDerivAt_sin (t * a)).comp t (by simpa using! (hasDerivAt_id' t).mul_const a)
    exact h
  have hcb : HasDerivAt (fun s => Real.cos (s * b)) (-Real.sin (t * b) * b) t := by
    have h := (Real.hasDerivAt_cos (t * b)).comp t (by simpa using! (hasDerivAt_id' t).mul_const b)
    exact h
  have hsb : HasDerivAt (fun s => Real.sin (s * b)) (Real.cos (t * b) * b) t := by
    have h := (Real.hasDerivAt_sin (t * b)).comp t (by simpa using! (hasDerivAt_id' t).mul_const b)
    exact h
  fin_cases i <;> fin_cases j <;>
    simp [blockRot, skewBlock, Matrix.mul_apply, Fin.sum_univ_four]
  · simpa [mul_comm] using! hca
  · simpa [mul_comm] using! hsa.neg
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · simpa [mul_comm] using! hsa
  · simpa [mul_comm] using! hca
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · simpa [mul_comm] using! hcb
  · simpa [mul_comm] using! hsb.neg
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · simpa [mul_comm] using! hsb
  · simpa [mul_comm] using! hcb

/-- Helper: dot product of `Vec4` vectors. -/
private theorem dot_skew_self {X : Mat4} (hX : Xᵀ = -X) (v : Vec4) : v ⬝ᵥ (X *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (X *ᵥ v) = (Xᵀ *ᵥ v) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hX, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (X *ᵥ v) v] at h1
  linarith

private theorem dot_skew_symm {X : Mat4} (hX : Xᵀ = -X) (u v : Vec4) :
    u ⬝ᵥ (X *ᵥ v) = -(v ⬝ᵥ (X *ᵥ u)) := by
  have h1 : u ⬝ᵥ (X *ᵥ v) = (Xᵀ *ᵥ u) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h1, hX, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

private theorem neg_sq_isHermitian {X : Mat4} (hX : Xᵀ = -X) : (-(X * X)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.transpose_mul, hX]

/-- Extending an orthonormal pair `(v₁, v₂)` in `ℝ⁴` to an orthogonal matrix `Q` whose first two
columns are `v₁, v₂`. -/
private theorem extend_orthonormal_pair_vec4 {v₁ v₂ : Vec4}
    (h11 : v₁ ⬝ᵥ v₁ = 1) (h22 : v₂ ⬝ᵥ v₂ = 1) (h12 : v₁ ⬝ᵥ v₂ = 0) :
    ∃ v₃ v₄ : Vec4,
      v₃ ⬝ᵥ v₃ = 1 ∧ v₄ ⬝ᵥ v₄ = 1 ∧
      v₁ ⬝ᵥ v₃ = 0 ∧ v₂ ⬝ᵥ v₃ = 0 ∧
      v₁ ⬝ᵥ v₄ = 0 ∧ v₂ ⬝ᵥ v₄ = 0 ∧ v₃ ⬝ᵥ v₄ = 0 := by
  -- Project standard basis vectors onto `span{v₁, v₂}⊥`:
  let P : Vec4 → Vec4 := fun x => x - (v₁ ⬝ᵥ x) • v₁ - (v₂ ⬝ᵥ x) • v₂
  have hP1 : ∀ x, v₁ ⬝ᵥ P x = 0 := fun x => by
    simp only [P, dotProduct_sub, dotProduct_smul, smul_eq_mul, h11, h12]; ring
  have hP2 : ∀ x, v₂ ⬝ᵥ P x = 0 := fun x => by
    simp only [P, dotProduct_sub, dotProduct_smul, smul_eq_mul, h22, dotProduct_comm v₂ v₁, h12]; ring
  -- `∑ m, (P (e4 m)) ⬝ᵥ (P (e4 m)) = 4 - 2 = 2 > 0`, so some `P (e4 m)` is nonzero.
  have hsum_P : ∑ m : Fin 4, P (e4 m) ⬝ᵥ P (e4 m) = 2 := by
    have hterm : ∀ m : Fin 4, P (e4 m) ⬝ᵥ P (e4 m) = 1 - (v₁ m) ^ 2 - (v₂ m) ^ 2 := by
      intro m
      have he1 : v₁ ⬝ᵥ e4 m = v₁ m := dot_e4 v₁ m
      have he2 : v₂ ⬝ᵥ e4 m = v₂ m := dot_e4 v₂ m
      have hee : e4 m ⬝ᵥ e4 m = 1 := e4_dot_e4 m
      simp only [P, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, h11, h22, h12, dotProduct_comm v₂ v₁, dotProduct_comm (e4 m) v₁,
        dotProduct_comm (e4 m) v₂, he1, he2, hee]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hv1 : ∑ m : Fin 4, (v₁ m) ^ 2 = 1 := by
      simpa [dotProduct, sq] using h11
    have hv2 : ∑ m : Fin 4, (v₂ m) ^ 2 = 1 := by
      simpa [dotProduct, sq] using h22
    rw [hv1, hv2]; norm_num
  have hex3 : ∃ m : Fin 4, 0 < P (e4 m) ⬝ᵥ P (e4 m) := by
    by_contra h
    push Not at h
    have hle : ∑ m : Fin 4, P (e4 m) ⬝ᵥ P (e4 m) ≤ 0 := Finset.sum_nonpos fun m _ => h m
    linarith
  obtain ⟨m₃, hm₃⟩ := hex3
  let n₃ := Real.sqrt (P (e4 m₃) ⬝ᵥ P (e4 m₃))
  have hn₃_pos : 0 < n₃ := Real.sqrt_pos.mpr hm₃
  let v₃ : Vec4 := n₃⁻¹ • P (e4 m₃)
  have h33 : v₃ ⬝ᵥ v₃ = 1 := by
    simp only [v₃, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hsq : n₃ * n₃ = P (e4 m₃) ⬝ᵥ P (e4 m₃) := Real.mul_self_sqrt hm₃.le
    field_simp [hn₃_pos.ne']; linarith
  have h13 : v₁ ⬝ᵥ v₃ = 0 := by simp [v₃, dotProduct_smul, hP1]
  have h23 : v₂ ⬝ᵥ v₃ = 0 := by simp [v₃, dotProduct_smul, hP2]
  -- Now project onto `span{v₁, v₂, v₃}⊥`: sum of squared norms is `4 - 3 = 1 > 0`.
  let Q : Vec4 → Vec4 := fun x => P x - (v₃ ⬝ᵥ x) • v₃
  have hQ1 : ∀ x, v₁ ⬝ᵥ Q x = 0 := fun x => by
    simp [Q, dotProduct_sub, dotProduct_smul, hP1, h13]
  have hQ2 : ∀ x, v₂ ⬝ᵥ Q x = 0 := fun x => by
    simp [Q, dotProduct_sub, dotProduct_smul, hP2, h23]
  have hQ3 : ∀ x, v₃ ⬝ᵥ Q x = 0 := fun x => by
    have h3P : v₃ ⬝ᵥ P x = v₃ ⬝ᵥ x := by
      simp only [P, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_comm v₃ v₁, dotProduct_comm v₃ v₂, h13, h23]; ring
    simp [Q, dotProduct_sub, dotProduct_smul, h3P, h33]
  have hsum_Q : ∑ m : Fin 4, Q (e4 m) ⬝ᵥ Q (e4 m) = 1 := by
    have hterm : ∀ m : Fin 4, Q (e4 m) ⬝ᵥ Q (e4 m) = P (e4 m) ⬝ᵥ P (e4 m) - (v₃ m) ^ 2 := by
      intro m
      have he3 : v₃ ⬝ᵥ e4 m = v₃ m := dot_e4 v₃ m
      have h3P : v₃ ⬝ᵥ P (e4 m) = v₃ m := by
        simp only [P, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          dotProduct_comm v₃ v₁, dotProduct_comm v₃ v₂, h13, h23, he3]; ring
      simp only [Q, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, h33, dotProduct_comm (P (e4 m)) v₃, h3P, he3]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, hsum_P]
    have hv3 : ∑ m : Fin 4, (v₃ m) ^ 2 = 1 := by simpa [dotProduct, sq] using h33
    rw [hv3]; norm_num
  have hex4 : ∃ m : Fin 4, 0 < Q (e4 m) ⬝ᵥ Q (e4 m) := by
    by_contra h
    push Not at h
    have hle : ∑ m : Fin 4, Q (e4 m) ⬝ᵥ Q (e4 m) ≤ 0 := Finset.sum_nonpos fun m _ => h m
    linarith
  obtain ⟨m₄, hm₄⟩ := hex4
  let n₄ := Real.sqrt (Q (e4 m₄) ⬝ᵥ Q (e4 m₄))
  have hn₄_pos : 0 < n₄ := Real.sqrt_pos.mpr hm₄
  let v₄ : Vec4 := n₄⁻¹ • Q (e4 m₄)
  have h44 : v₄ ⬝ᵥ v₄ = 1 := by
    simp only [v₄, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hsq : n₄ * n₄ = Q (e4 m₄) ⬝ᵥ Q (e4 m₄) := Real.mul_self_sqrt hm₄.le
    field_simp [hn₄_pos.ne']; linarith
  exact ⟨v₃, v₄, h33, h44, h13, h23,
    by simp [v₄, dotProduct_smul, hQ1], by simp [v₄, dotProduct_smul, hQ2],
    by simp [v₄, dotProduct_smul, hQ3]⟩

/-- Building an orthogonal matrix `Q` from 4 orthonormal columns `(v₀, v₁, v₂, v₃)`. -/
private def ofCols4 (v₀ v₁ v₂ v₃ : Vec4) : Mat4 :=
  fun i j => match j with
    | 0 => v₀ i
    | 1 => v₁ i
    | 2 => v₂ i
    | 3 => v₃ i

private theorem ofCols4_orth {v₀ v₁ v₂ v₃ : Vec4}
    (h00 : v₀ ⬝ᵥ v₀ = 1) (h11 : v₁ ⬝ᵥ v₁ = 1) (h22 : v₂ ⬝ᵥ v₂ = 1) (h33 : v₃ ⬝ᵥ v₃ = 1)
    (h01 : v₀ ⬝ᵥ v₁ = 0) (h02 : v₀ ⬝ᵥ v₂ = 0) (h03 : v₀ ⬝ᵥ v₃ = 0)
    (h12 : v₁ ⬝ᵥ v₂ = 0) (h13 : v₁ ⬝ᵥ v₃ = 0) (h23 : v₂ ⬝ᵥ v₃ = 0) :
    (ofCols4 v₀ v₁ v₂ v₃)ᵀ * ofCols4 v₀ v₁ v₂ v₃ = 1 := by
  ext i j
  have h10 : v₁ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm]; exact h01
  have h20 : v₂ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm]; exact h02
  have h30 : v₃ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm]; exact h03
  have h21 : v₂ ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm]; exact h12
  have h31 : v₃ ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm]; exact h13
  have h32 : v₃ ⬝ᵥ v₂ = 0 := by rw [dotProduct_comm]; exact h23
  fin_cases i <;> fin_cases j <;>
    simp only [ofCols4, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      show ∀ u v : Vec4, ∑ k : Fin 4, u k * v k = u ⬝ᵥ v from fun _ _ => rfl,
      h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] <;>
    simp

/-- Any `4×4` real symmetric matrix `S` has a unit eigenvector `v` (`v ⬝ᵥ v = 1`, `S *ᵥ v = μ • v`). -/
private theorem exists_unit_eigenvector {S : Mat4} (hS : S.IsHermitian) :
    ∃ (v : Vec4) (μ : ℝ), v ⬝ᵥ v = 1 ∧ S *ᵥ v = μ • v := by
  let b := hS.eigenvectorBasis
  let v : Vec4 := fun i => (b 0).ofLp i
  refine ⟨v, hS.eigenvalues 0, ?_, ?_⟩
  · have hn : ‖b 0‖ = 1 := b.orthonormal.1 0
    have hsq : ∑ i : Fin 4, (v i) ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq (b 0)
      rw [hn, one_pow] at h1
      simpa [v, Real.norm_eq_abs, sq_abs] using h1.symm
    simpa [dotProduct, sq] using hsq
  · have hm := hS.mulVec_eigenvectorBasis 0
    simpa [v] using hm

/-- Every `4×4` real skew-symmetric matrix `X` has an invariant 2D plane spanned by orthonormal
`(v₁, v₂)` on which `X *ᵥ v₁ = a • v₂` and `X *ᵥ v₂ = -a • v₁`. -/
private theorem exists_invariant_plane_skew {X : Mat4} (hX : Xᵀ = -X) :
    ∃ (v₁ v₂ : Vec4) (a : ℝ),
      v₁ ⬝ᵥ v₁ = 1 ∧ v₂ ⬝ᵥ v₂ = 1 ∧ v₁ ⬝ᵥ v₂ = 0 ∧
      X *ᵥ v₁ = a • v₂ ∧ X *ᵥ v₂ = (-a) • v₁ := by
  obtain ⟨v₁, lam, hv1, heig⟩ := exists_unit_eigenvector (neg_sq_isHermitian hX)
  have hlam_nn : 0 ≤ lam := by
    have h1 : (X *ᵥ v₁) ⬝ᵥ (X *ᵥ v₁) = lam := by
      have h2 : (X *ᵥ v₁) ⬝ᵥ (X *ᵥ v₁) = v₁ ⬝ᵥ ((-(X * X)) *ᵥ v₁) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, Matrix.neg_mulVec,
          Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_dotProduct, dotProduct_neg, dotProduct_comm]
      rw [h2, heig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
    rw [← h1]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_cases h0 : lam = 0
  · subst h0
    have hXv1 : X *ᵥ v₁ = 0 := by
      have h1 : (X *ᵥ v₁) ⬝ᵥ (X *ᵥ v₁) = 0 := by
        have h2 : (X *ᵥ v₁) ⬝ᵥ (X *ᵥ v₁) = v₁ ⬝ᵥ ((-(X * X)) *ᵥ v₁) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, Matrix.neg_mulVec,
            Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_dotProduct, dotProduct_neg, dotProduct_comm]
        rw [h2, heig, zero_smul, dotProduct_zero]
      ext i
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg ((X *ᵥ v₁) j))).mp h1
      exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
    -- Pick any unit vector `w` orthogonal to `v₁`; if `X *ᵥ w = 0`, done with `a = 0`;
    -- otherwise `X *ᵥ w` is orthogonal to `v₁` and we get a non-trivial plane from `w` or restrict!
    -- Even simpler: if `X = 0`, pick any `v₂ ⊥ v₁`; if `X ≠ 0`, pick an eigenvector of `-X²` with `lam > 0`!
    by_cases hX0 : X = 0
    · -- Pick any unit `v₂` orthogonal to `v₁` using `e4 m` projection.
      let P : Vec4 → Vec4 := fun x => x - (v₁ ⬝ᵥ x) • v₁
      have hsum : ∑ m : Fin 4, P (e4 m) ⬝ᵥ P (e4 m) = 3 := by
        have hterm : ∀ m : Fin 4, P (e4 m) ⬝ᵥ P (e4 m) = 1 - (v₁ m) ^ 2 := by
          intro m
          have he : v₁ ⬝ᵥ e4 m = v₁ m := dot_e4 v₁ m
          have hee : e4 m ⬝ᵥ e4 m = 1 := e4_dot_e4 m
          simp only [P, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, hv1, dotProduct_comm (e4 m) v₁, he, hee]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        have hv1' : ∑ m : Fin 4, (v₁ m) ^ 2 = 1 := by simpa [dotProduct, sq] using hv1
        rw [hv1']; norm_num
      have hex : ∃ m : Fin 4, 0 < P (e4 m) ⬝ᵥ P (e4 m) := by
        by_contra h; push Not at h
        have := Finset.sum_nonpos (s := Finset.univ) (fun m _ => h m); linarith
      obtain ⟨m, hm⟩ := hex
      let n := Real.sqrt (P (e4 m) ⬝ᵥ P (e4 m))
      have hn : 0 < n := Real.sqrt_pos.mpr hm
      let v₂ : Vec4 := n⁻¹ • P (e4 m)
      refine ⟨v₁, v₂, 0, hv1, ?_, ?_, by simp [hX0], by simp [hX0]⟩
      · simp only [v₂, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hsq : n * n = P (e4 m) ⬝ᵥ P (e4 m) := Real.mul_self_sqrt hm.le
        field_simp [hn.ne']; linarith
      · simp only [v₂, P, dotProduct_smul, dotProduct_sub, smul_eq_mul, hv1]; ring
    · -- `X ≠ 0`, so `-(X * X) ≠ 0`, hence has a nonzero eigenvalue `μ > 0`!
      have hS_ne : -(X * X) ≠ 0 := by
        intro hS0
        apply hX0; ext i j
        have hdiag := congrFun (congrFun hS0 j) j
        simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.zero_apply, neg_eq_zero] at hdiag
        have hsum : ∑ k : Fin 4, (X k j) ^ 2 = 0 := by
          have htr : ∀ k, X j k = -X k j := fun k => by
            have := congrFun (congrFun hX k) j; simpa [Matrix.transpose_apply] using this
          simpa [htr, sq] using hdiag
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (X k j))).mp hsum
        exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
      have hS := neg_sq_isHermitian hX
      -- Some `k : Fin 4` has `hS.eigenvalues k ≠ 0`.
      have hex_k : ∃ k : Fin 4, hS.eigenvalues k ≠ 0 := by
        by_contra h; push Not at h
        have hspec := hS.spectral_theorem
        have hdiag0 : (diagonal (RCLike.ofReal ∘ hS.eigenvalues) : Mat4) = 0 := by
          ext i j; by_cases hij : i = j <;> simp [hij, h]
        rw [hdiag0, map_zero] at hspec
        exact hS_ne hspec
      obtain ⟨k, hk⟩ := hex_k
      let u₁ : Vec4 := fun i => (hS.eigenvectorBasis k).ofLp i
      have hu1 : u₁ ⬝ᵥ u₁ = 1 := by
        have hn := hS.eigenvectorBasis.orthonormal.1 k
        have hsq := EuclideanSpace.norm_sq_eq (hS.eigenvectorBasis k)
        rw [hn, one_pow] at hsq
        simpa [u₁, dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq.symm
      have heig' : (-(X * X)) *ᵥ u₁ = hS.eigenvalues k • u₁ := by
        simpa [u₁] using hS.mulVec_eigenvectorBasis k
      have hμ_pos : 0 < hS.eigenvalues k := by
        have h1 : (X *ᵥ u₁) ⬝ᵥ (X *ᵥ u₁) = hS.eigenvalues k := by
          have h2 : (X *ᵥ u₁) ⬝ᵥ (X *ᵥ u₁) = u₁ ⬝ᵥ ((-(X * X)) *ᵥ u₁) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, Matrix.neg_mulVec,
              Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_dotProduct, dotProduct_neg, dotProduct_comm]
          rw [h2, heig', dotProduct_smul, hu1, smul_eq_mul, mul_one]
        have hnn : 0 ≤ hS.eigenvalues k := by rw [← h1]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        exact lt_of_le_of_ne hnn (Ne.symm hk)
      let a := Real.sqrt (hS.eigenvalues k)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hμ_pos
      let u₂ : Vec4 := a⁻¹ • (X *ᵥ u₁)
      have hu22 : u₂ ⬝ᵥ u₂ = 1 := by
        have h1 : (X *ᵥ u₁) ⬝ᵥ (X *ᵥ u₁) = hS.eigenvalues k := by
          have h2 : (X *ᵥ u₁) ⬝ᵥ (X *ᵥ u₁) = u₁ ⬝ᵥ ((-(X * X)) *ᵥ u₁) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, Matrix.neg_mulVec,
              Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_dotProduct, dotProduct_neg, dotProduct_comm]
          rw [h2, heig', dotProduct_smul, hu1, smul_eq_mul, mul_one]
        simp only [u₂, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1]
        have hsq : a * a = hS.eigenvalues k := Real.mul_self_sqrt hμ_pos.le
        field_simp [ha_pos.ne']; linarith
      have hu12 : u₁ ⬝ᵥ u₂ = 0 := by
        simp [u₂, dotProduct_smul, dot_skew_self hX u₁]
      have hXu1 : X *ᵥ u₁ = a • u₂ := by
        simp [u₂, smul_smul, mul_inv_cancel₀ ha_pos.ne']
      have hXu2 : X *ᵥ u₂ = (-a) • u₁ := by
        have hXX : X *ᵥ (X *ᵥ u₁) = -(hS.eigenvalues k • u₁) := by
          have := heig'
          rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec] at this
          simpa using congrArg Neg.neg this
        simp only [u₂, Matrix.mulVec_smul, hXX, smul_neg, smul_smul]
        have hsq : a * a = hS.eigenvalues k := Real.mul_self_sqrt hμ_pos.le
        have hcoef : -(a⁻¹ * hS.eigenvalues k) = -a := by field_simp [ha_pos.ne']; linarith
        rw [← neg_smul, hcoef]
      exact ⟨u₁, u₂, a, hu1, hu22, hu12, hXu1, hXu2⟩
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm h0)
    let a := Real.sqrt lam
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hlam_pos
    let v₂ : Vec4 := a⁻¹ • (X *ᵥ v₁)
    have hv22 : v₂ ⬝ᵥ v₂ = 1 := by
      have h1 : (X *ᵥ v₁) ⬝ᵥ (X *ᵥ v₁) = lam := by
        have h2 : (X *ᵥ v₁) ⬝ᵥ (X *ᵥ v₁) = v₁ ⬝ᵥ ((-(X * X)) *ᵥ v₁) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, Matrix.neg_mulVec,
            Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_dotProduct, dotProduct_neg, dotProduct_comm]
        rw [h2, heig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
      simp only [v₂, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1]
      have hsq : a * a = lam := Real.mul_self_sqrt hlam_pos.le
      field_simp [ha_pos.ne']; linarith
    have hv12 : v₁ ⬝ᵥ v₂ = 0 := by
      simp [v₂, dotProduct_smul, dot_skew_self hX v₁]
    have hXv1 : X *ᵥ v₁ = a • v₂ := by
      simp [v₂, smul_smul, mul_inv_cancel₀ ha_pos.ne']
    have hXv2 : X *ᵥ v₂ = (-a) • v₁ := by
      have hXX : X *ᵥ (X *ᵥ v₁) = -(lam • v₁) := by
        have := heig
        rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec] at this
        simpa using congrArg Neg.neg this
      simp only [v₂, Matrix.mulVec_smul, hXX, smul_neg, smul_smul]
      have hsq : a * a = lam := Real.mul_self_sqrt hlam_pos.le
      have hcoef : -(a⁻¹ * lam) = -a := by field_simp [ha_pos.ne']; linarith
      rw [← neg_smul, hcoef]
    exact ⟨v₁, v₂, a, hv1, hv22, hv12, hXv1, hXv2⟩

/-- Helper: if `Q = ofCols4 v₀ v₁ v₂ v₃` is orthogonal, `X` is skew-symmetric, and
`X *ᵥ v₀ = a • v₁`, `X *ᵥ v₁ = (-a) • v₀`, then `Qᵀ * X * Q = skewBlock a b` for `b = v₃ ⬝ᵥ (X *ᵥ v₂)`. -/
private theorem skew_block_of_invariant_plane {X : Mat4} (hX : Xᵀ = -X)
    {v₀ v₁ v₂ v₃ : Vec4} {a : ℝ}
    (h00 : v₀ ⬝ᵥ v₀ = 1) (h11 : v₁ ⬝ᵥ v₁ = 1) (_h22 : v₂ ⬝ᵥ v₂ = 1) (_h33 : v₃ ⬝ᵥ v₃ = 1)
    (h01 : v₀ ⬝ᵥ v₁ = 0) (h02 : v₀ ⬝ᵥ v₂ = 0) (h03 : v₀ ⬝ᵥ v₃ = 0)
    (h12 : v₁ ⬝ᵥ v₂ = 0) (h13 : v₁ ⬝ᵥ v₃ = 0) (_h23 : v₂ ⬝ᵥ v₃ = 0)
    (hX0 : X *ᵥ v₀ = a • v₁) (hX1 : X *ᵥ v₁ = (-a) • v₀) :
    (ofCols4 v₀ v₁ v₂ v₃)ᵀ * X * ofCols4 v₀ v₁ v₂ v₃ = skewBlock a (v₃ ⬝ᵥ (X *ᵥ v₂)) := by
  let Q := ofCols4 v₀ v₁ v₂ v₃
  have hentry : ∀ i j : Fin 4, (Qᵀ * X * Q) i j =
      (match i with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃) ⬝ᵥ
        (X *ᵥ match j with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, ofCols4, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four] <;> ring
  have h10 : v₁ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm]; exact h01
  have h20 : v₂ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm]; exact h02
  have h30 : v₃ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm]; exact h03
  have h21 : v₂ ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm]; exact h12
  have h31 : v₃ ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm]; exact h13
  ext i j
  rw [hentry]
  fin_cases i <;> fin_cases j <;> simp [skewBlock]
  · exact dot_skew_self hX v₀
  · rw [hX1, dotProduct_smul, h00, smul_eq_mul, mul_one]
  · rw [dot_skew_symm hX, hX0, dotProduct_smul, h21, smul_eq_mul, mul_zero, neg_zero]
  · rw [dot_skew_symm hX, hX0, dotProduct_smul, h31, smul_eq_mul, mul_zero, neg_zero]
  · rw [hX0, dotProduct_smul, h11, smul_eq_mul, mul_one]
  · exact dot_skew_self hX v₁
  · rw [dot_skew_symm hX, hX1, dotProduct_smul, h20, smul_eq_mul, mul_zero, neg_zero]
  · rw [dot_skew_symm hX, hX1, dotProduct_smul, h30, smul_eq_mul, mul_zero, neg_zero]
  · rw [hX0, dotProduct_smul, h21, smul_eq_mul, mul_zero]
  · rw [hX1, dotProduct_smul, h20, smul_eq_mul, mul_zero]
  · exact dot_skew_self hX v₂
  · rw [dot_skew_symm hX]
  · rw [hX0, dotProduct_smul, h31, smul_eq_mul, mul_zero]
  · rw [hX1, dotProduct_smul, h30, smul_eq_mul, mul_zero]
  · exact dot_skew_self hX v₃

/-- **Simultaneous Orthogonal Block-Diagonalization of Commuting `4×4` Skew-Symmetric Matrices**:
For any `X₁, X₂ : Mat4` with `X₁ᵀ = -X₁`, `X₂ᵀ = -X₂`, and `X₁ * X₂ = X₂ * X₁`,
there exists an orthogonal matrix `Q` (`Qᵀ * Q = 1`) simultaneously putting `X₁` and `X₂`
into `skewBlock` form. -/
theorem simultaneous_skew_block_diag {X₁ X₂ : Mat4}
    (h1 : X₁ᵀ = -X₁) (h2 : X₂ᵀ = -X₂) (hcomm : X₁ * X₂ = X₂ * X₁) :
    ∃ Q : Mat4, Qᵀ * Q = 1 ∧ ∃ a₁ b₁ a₂ b₂ : ℝ,
      Qᵀ * X₁ * Q = skewBlock a₁ b₁ ∧ Qᵀ * X₂ * Q = skewBlock a₂ b₂ := by
  -- Step 1: First block-diagonalize `X₁` via `Q₀`.
  obtain ⟨u₀, u₁, a₁, hu00, hu11, hu01, hX10, hX11⟩ := exists_invariant_plane_skew h1
  obtain ⟨u₂, u₃, hu22, hu33, hu02, hu12, hu03, hu13, hu23⟩ :=
    extend_orthonormal_pair_vec4 hu00 hu11 hu01
  let Q₀ := ofCols4 u₀ u₁ u₂ u₃
  have hQ₀_orth : Q₀ᵀ * Q₀ = 1 :=
    ofCols4_orth hu00 hu11 hu22 hu33 hu01 hu02 hu03 hu12 hu13 hu23
  have hQ₀_orth' : Q₀ * Q₀ᵀ = 1 := orth_mul_transpose hQ₀_orth
  let b₁ : ℝ := u₃ ⬝ᵥ (X₁ *ᵥ u₂)
  have hY1 : Q₀ᵀ * X₁ * Q₀ = skewBlock a₁ b₁ :=
    skew_block_of_invariant_plane h1 hu00 hu11 hu22 hu33 hu01 hu02 hu03 hu12 hu13 hu23 hX10 hX11
  let Y₂ : Mat4 := Q₀ᵀ * X₂ * Q₀
  have hY2_skew : Y₂ᵀ = -Y₂ := by
    simp only [Y₂, Matrix.transpose_mul, Matrix.transpose_transpose, h2, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  have hY_comm : skewBlock a₁ b₁ * Y₂ = Y₂ * skewBlock a₁ b₁ := by
    rw [← hY1]
    calc Q₀ᵀ * X₁ * Q₀ * (Q₀ᵀ * X₂ * Q₀)
        = Q₀ᵀ * X₁ * (Q₀ * Q₀ᵀ) * X₂ * Q₀ := by simp only [Matrix.mul_assoc]
      _ = Q₀ᵀ * (X₁ * X₂) * Q₀ := by rw [hQ₀_orth', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q₀ᵀ * (X₂ * X₁) * Q₀ := by rw [hcomm]
      _ = Q₀ᵀ * X₂ * (Q₀ * Q₀ᵀ) * X₁ * Q₀ := by rw [hQ₀_orth', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Q₀ᵀ * X₂ * Q₀) * (Q₀ᵀ * X₁ * Q₀) := by simp only [Matrix.mul_assoc]
  -- Step 2: Case split on `a₁ ^ 2 ≠ b₁ ^ 2` vs `a₁ ^ 2 = b₁ ^ 2`.
  by_cases hab : a₁ ^ 2 ≠ b₁ ^ 2
  · -- Off-diagonal `2×2` block of `Y₂` must vanish automatically from `skewBlock a₁ b₁ * Y₂ = Y₂ * skewBlock a₁ b₁`!
    have hsq_comm : (skewBlock a₁ b₁ * skewBlock a₁ b₁) * Y₂ =
        Y₂ * (skewBlock a₁ b₁ * skewBlock a₁ b₁) := by
      calc skewBlock a₁ b₁ * skewBlock a₁ b₁ * Y₂
          = skewBlock a₁ b₁ * (skewBlock a₁ b₁ * Y₂) := by rw [Matrix.mul_assoc]
        _ = skewBlock a₁ b₁ * (Y₂ * skewBlock a₁ b₁) := by rw [hY_comm]
        _ = (skewBlock a₁ b₁ * Y₂) * skewBlock a₁ b₁ := by rw [← Matrix.mul_assoc]
        _ = (Y₂ * skewBlock a₁ b₁) * skewBlock a₁ b₁ := by rw [hY_comm]
        _ = Y₂ * (skewBlock a₁ b₁ * skewBlock a₁ b₁) := by rw [Matrix.mul_assoc]
    have hdiag_sq : skewBlock a₁ b₁ * skewBlock a₁ b₁ =
        diagonal ![-(a₁ ^ 2), -(a₁ ^ 2), -(b₁ ^ 2), -(b₁ ^ 2)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [skewBlock, Matrix.mul_apply, Fin.sum_univ_four, sq]
    rw [hdiag_sq] at hsq_comm
    have hY2_zero : ∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨
        ((i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 1)) → Y₂ i j = 0 := by
      intro i j hij
      have he := congrFun (congrFun hsq_comm i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
      have hfac : (b₁ ^ 2 - a₁ ^ 2) * Y₂ i j = 0 := by
        rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at he <;> linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hab.symm)
    have hY2_skew_entry : ∀ i j : Fin 4, Y₂ j i = -Y₂ i j := fun i j => by
      have := congrFun (congrFun hY2_skew i) j; simpa [Matrix.transpose_apply] using this
    have hY2_diag : ∀ i : Fin 4, Y₂ i i = 0 := fun i => by
      have := hY2_skew_entry i i; linarith
    refine ⟨Q₀, hQ₀_orth, a₁, b₁, Y₂ 1 0, Y₂ 3 2, hY1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewBlock]
    · exact hY2_diag 0
    · exact hY2_skew_entry 1 0
    · exact hY2_zero 0 2 (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)
    · exact hY2_zero 0 3 (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩)
    · rfl
    · exact hY2_diag 1
    · exact hY2_zero 1 2 (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩)
    · exact hY2_zero 1 3 (Or.inl ⟨Or.inr rfl, Or.inr rfl⟩)
    · exact hY2_zero 2 0 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
    · exact hY2_zero 2 1 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
    · exact hY2_diag 2
    · exact hY2_skew_entry 3 2
    · exact hY2_zero 3 0 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
    · exact hY2_zero 3 1 (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)
    · rfl
    · exact hY2_diag 3
  · -- Case 2: `a₁ ^ 2 = b₁ ^ 2`.
    push Not at hab
    by_cases ha0 : a₁ = 0
    · -- Then `a₁ = 0` and `b₁ = 0`, so `X₁ = 0`! Just block-diagonalize `X₂`!
      have hb0 : b₁ = 0 := by nlinarith
      have hX1_zero : X₁ = 0 := by
        have hsb0 : skewBlock a₁ b₁ = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [skewBlock, ha0, hb0]
        calc X₁ = (Q₀ * Q₀ᵀ) * X₁ * (Q₀ * Q₀ᵀ) := by rw [hQ₀_orth', Matrix.one_mul, Matrix.mul_one]
          _ = Q₀ * (Q₀ᵀ * X₁ * Q₀) * Q₀ᵀ := by simp only [Matrix.mul_assoc]
          _ = Q₀ * skewBlock a₁ b₁ * Q₀ᵀ := by rw [hY1]
          _ = 0 := by rw [hsb0, Matrix.mul_zero, Matrix.zero_mul]
      obtain ⟨w₀, w₁, a₂, hw00, hw11, hw01, hX20, hX21⟩ := exists_invariant_plane_skew h2
      obtain ⟨w₂, w₃, hw22, hw33, hw02, hw12, hw03, hw13, hw23⟩ :=
        extend_orthonormal_pair_vec4 hw00 hw11 hw01
      let Q := ofCols4 w₀ w₁ w₂ w₃
      refine ⟨Q, ofCols4_orth hw00 hw11 hw22 hw33 hw01 hw02 hw03 hw12 hw13 hw23,
        0, 0, a₂, w₃ ⬝ᵥ (X₂ *ᵥ w₂), ?_, ?_⟩
      · rw [hX1_zero, Matrix.mul_zero, Matrix.zero_mul]
        ext i j; fin_cases i <;> fin_cases j <;> simp [skewBlock]
      · exact skew_block_of_invariant_plane h2 hw00 hw11 hw22 hw33 hw01 hw02 hw03 hw12 hw13 hw23 hX20 hX21
    · -- `a₁ ≠ 0` and `a₁ ^ 2 = b₁ ^ 2`: let `J = a₁⁻¹ • X₁`. Then `Jᵀ = -J`, `J * J = -1`,
      -- and `T = -(J * X₂)` is symmetric and commutes with `J`!
      let J : Mat4 := a₁⁻¹ • X₁
      have hJ_skew : Jᵀ = -J := by simp [J, h1]
      have hJ_sq : J * J = -1 := by
        have hY1_sq : (Q₀ᵀ * X₁ * Q₀) * (Q₀ᵀ * X₁ * Q₀) = -(a₁ ^ 2) • (1 : Mat4) := by
          rw [hY1]; ext i j; fin_cases i <;> fin_cases j <;>
            simp [skewBlock, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith
        have hX1_sq : X₁ * X₁ = -(a₁ ^ 2) • (1 : Mat4) := by
          calc X₁ * X₁ = Q₀ * (Q₀ᵀ * X₁ * Q₀ * (Q₀ᵀ * X₁ * Q₀)) * Q₀ᵀ := by
                have : Q₀ * (Q₀ᵀ * X₁ * Q₀ * (Q₀ᵀ * X₁ * Q₀)) * Q₀ᵀ =
                    (Q₀ * Q₀ᵀ) * X₁ * (Q₀ * Q₀ᵀ) * X₁ * (Q₀ * Q₀ᵀ) := by simp only [Matrix.mul_assoc]
                rw [this, hQ₀_orth', Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
            _ = Q₀ * (-(a₁ ^ 2) • (1 : Mat4)) * Q₀ᵀ := by rw [hY1_sq]
            _ = -(a₁ ^ 2) • (Q₀ * Q₀ᵀ) := by simp
            _ = -(a₁ ^ 2) • (1 : Mat4) := by rw [hQ₀_orth']
        simp only [J, Matrix.smul_mul, Matrix.mul_smul, hX1_sq, smul_smul]
        ext i j; simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
        have : a₁⁻¹ * (a₁⁻¹ * -(a₁ ^ 2)) = -1 := by field_simp [ha0]
        rw [this]; ring
      have hJ_comm : J * X₂ = X₂ * J := by
        simp [J, hcomm]
      let T : Mat4 := -(J * X₂)
      have hT_herm : T.IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        simp [T, Matrix.transpose_mul, hJ_skew, h2, hJ_comm]
      obtain ⟨w₀, μ, hw00, hTw0⟩ := exists_unit_eigenvector hT_herm
      let w₁ : Vec4 := J *ᵥ w₀
      have hw11 : w₁ ⬝ᵥ w₁ = 1 := by
        have h : w₁ ⬝ᵥ w₁ = w₀ ⬝ᵥ ((-(J * J)) *ᵥ w₀) := by
          simp only [w₁]
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ_skew, Matrix.neg_mulVec,
            Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_dotProduct, dotProduct_neg, dotProduct_comm]
        rw [h, hJ_sq, neg_neg, Matrix.one_mulVec, hw00]
      have hw01 : w₀ ⬝ᵥ w₁ = 0 := dot_skew_self hJ_skew w₀
      have hJw1 : J *ᵥ w₁ = -w₀ := by
        simp [w₁, Matrix.mulVec_mulVec, hJ_sq, Matrix.neg_mulVec]
      have hX1_w0 : X₁ *ᵥ w₀ = a₁ • w₁ := by
        simp [w₁, J, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ ha0]
      have hX1_w1 : X₁ *ᵥ w₁ = (-a₁) • w₀ := by
        have : X₁ = a₁ • J := by simp [J, smul_smul, mul_inv_cancel₀ ha0]
        rw [this, Matrix.smul_mulVec, hJw1, smul_neg, neg_smul]
      have hX2_w0 : X₂ *ᵥ w₀ = μ • w₁ := by
        have h1 : J *ᵥ (T *ᵥ w₀) = X₂ *ᵥ w₀ := by
          simp only [T, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
            ← Matrix.mul_assoc, hJ_sq, Matrix.neg_mul, Matrix.one_mul, neg_neg]
        rw [← h1, hTw0, Matrix.mulVec_smul]
      have hX2_w1 : X₂ *ᵥ w₁ = (-μ) • w₀ := by
        calc X₂ *ᵥ w₁ = (X₂ * J) *ᵥ w₀ := by simp [w₁, Matrix.mulVec_mulVec]
          _ = (J * X₂) *ᵥ w₀ := by rw [← hJ_comm]
          _ = -(T *ᵥ w₀) := by simp [T, Matrix.neg_mulVec]
          _ = (-μ) • w₀ := by rw [hTw0, neg_smul]
      obtain ⟨w₂, w₃, hw22, hw33, hw02, hw12, hw03, hw13, hw23⟩ :=
        extend_orthonormal_pair_vec4 hw00 hw11 hw01
      let Q := ofCols4 w₀ w₁ w₂ w₃
      refine ⟨Q, ofCols4_orth hw00 hw11 hw22 hw33 hw01 hw02 hw03 hw12 hw13 hw23,
        a₁, w₃ ⬝ᵥ (X₁ *ᵥ w₂), μ, w₃ ⬝ᵥ (X₂ *ᵥ w₂),
        skew_block_of_invariant_plane h1 hw00 hw11 hw22 hw33 hw01 hw02 hw03 hw12 hw13 hw23 hX1_w0 hX1_w1,
        skew_block_of_invariant_plane h2 hw00 hw11 hw22 hw33 hw01 hw02 hw03 hw12 hw13 hw23 hX2_w0 hX2_w1⟩

/-- Uniqueness of 1-parameter matrix ODE: if `B(0) = 1`, `B(t + s) = B(t) * B(s)`, and
`B'(0) = skewBlock a b`, then `B(t) = blockRot (t * a) (t * b)`. -/
theorem one_param_skewBlock_eq_blockRot {B : ℝ → Mat4} {a b : ℝ}
    (hB0 : B 0 = 1) (hB_add : ∀ t s, B (t + s) = B t * B s)
    (hB_deriv0 : ∀ i j : Fin 4, HasDerivAt (fun s => B s i j) (skewBlock a b i j) 0) :
    ∀ t : ℝ, B t = blockRot (t * a) (t * b) := by
  -- Show `M(t) := blockRot (-t * a) (-t * b) * B(t)` has zero derivative everywhere!
  have hB_deriv : ∀ t : ℝ, ∀ i j : Fin 4,
      HasDerivAt (fun s => B s i j) ((skewBlock a b * B t) i j) t := by
    intro t i j
    have heq : (fun s => B s i j) = fun s => ∑ k : Fin 4, B (s - t) i k * B t k j := by
      ext s
      have h := hB_add (s - t) t
      rw [sub_add_cancel] at h
      rw [h, Matrix.mul_apply]
    rw [heq]
    have hdt : HasDerivAt (fun s => s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => by
      have hb0 : HasDerivAt (fun s => B s i k) (skewBlock a b i k) (t - t) := by
        rw [sub_self]; exact hB_deriv0 i k
      exact (HasDerivAt.comp (h₂ := fun s => B s i k) (h := fun s => s - t) t hb0 hdt).mul_const (B t k j)
    change HasDerivAt (fun s => ∑ k : Fin 4, B (s - t) i k * B t k j) _ t at hsum
    convert hsum using 1
    simp [Matrix.mul_apply]
  let M : ℝ → Mat4 := fun t => blockRot (t * (-a)) (t * (-b)) * B t
  have hM_deriv : ∀ t : ℝ, ∀ i j : Fin 4, HasDerivAt (fun s => M s i j) 0 t := by
    intro t i j
    have heq : (fun s => M s i j) = fun s => ∑ k : Fin 4, blockRot (s * (-a)) (s * (-b)) i k * B s k j := by
      ext s; simp [M, Matrix.mul_apply]
    rw [heq]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hasDerivAt_blockRot_entry (-a) (-b) t i k).fun_mul (hB_deriv t k j)
    have hzero : ∑ k : Fin 4, ((skewBlock (-a) (-b) * blockRot (t * -a) (t * -b)) i k * B t k j +
        blockRot (t * -a) (t * -b) i k * (skewBlock a b * B t) k j) = 0 := by
      have hcomm : skewBlock (-a) (-b) * blockRot (t * -a) (t * -b) =
          -(blockRot (t * -a) (t * -b) * skewBlock a b) := by
        ext p q; fin_cases p <;> fin_cases q <;>
          simp [skewBlock, blockRot, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
      have hmat : (skewBlock (-a) (-b) * blockRot (t * -a) (t * -b)) * B t +
          blockRot (t * -a) (t * -b) * (skewBlock a b * B t) = 0 := by
        rw [hcomm, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
      have hent := congrFun (congrFun hmat i) j
      simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using hent
    rw [← hzero]; exact hsum
  have hM_const : ∀ t : ℝ, M t = 1 := by
    intro t; ext i j
    have hconst := is_const_of_deriv_eq_zero (fun s => (hM_deriv s i j).differentiableAt)
      (fun s => (hM_deriv s i j).deriv) t 0
    have hM0 : M 0 = 1 := by simp [M, blockRot_zero, hB0]
    rw [hconst, hM0]
  intro t
  have h1 := hM_const t
  have hmul := congrArg (fun X => blockRot (t * a) (t * b) * X) h1
  simp only [M, ← Matrix.mul_assoc, Matrix.mul_one] at hmul
  have hinv : blockRot (t * a) (t * b) * blockRot (t * (-a)) (t * (-b)) = 1 := by
    rw [← blockRot_add, show t * a + t * (-a) = 0 by ring, show t * b + t * (-b) = 0 by ring,
      blockRot_zero]
  rw [hinv, Matrix.one_mul] at hmul
  exact hmul

/-- **Classification of `C¹` `T² → O(4)` Representations**:
Any `C¹` homomorphism `A : ℝ → ℝ → Mat4` into `O(4)` is orthogonally conjugate to
`blockRot (t₁ * a₁ + t₂ * a₂) (t₁ * b₁ + t₂ * b₂)`. -/
theorem torus_rep_blockRot {A : ℝ → ℝ → Mat4}
    (hA0 : A 0 0 = 1)
    (hA_add : ∀ t₁ t₂ s₁ s₂, A (t₁ + s₁) (t₂ + s₂) = A t₁ t₂ * A s₁ s₂)
    (hA_orth : ∀ t₁ t₂, (A t₁ t₂)ᵀ * A t₁ t₂ = 1)
    (X₁ X₂ : Mat4)
    (hX₁ : ∀ i j : Fin 4, HasDerivAt (fun s => A s 0 i j) (X₁ i j) 0)
    (hX₂ : ∀ i j : Fin 4, HasDerivAt (fun s => A 0 s i j) (X₂ i j) 0) :
    ∃ Q : Mat4, Qᵀ * Q = 1 ∧ ∃ a₁ b₁ a₂ b₂ : ℝ,
      ∀ t₁ t₂ : ℝ, Qᵀ * A t₁ t₂ * Q = blockRot (t₁ * a₁ + t₂ * a₂) (t₁ * b₁ + t₂ * b₂) := by
  have hskew : ∀ (γ : ℝ → Mat4) (X : Mat4), γ 0 = 1 → (∀ t, (γ t)ᵀ * γ t = 1) →
      (∀ i j : Fin 4, HasDerivAt (fun s => γ s i j) (X i j) 0) → Xᵀ = -X := by
    intro γ X hγ0 hγo hγd
    ext i j
    have hconst : ∀ t, ∑ k : Fin 4, γ t k i * γ t k j = (1 : Mat4) i j := fun t => by
      have := congrFun (congrFun (hγo t) i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    have hd : HasDerivAt (fun s => ∑ k : Fin 4, γ s k i * γ s k j)
        (∑ k : Fin 4, (X k i * γ 0 k j + γ 0 k i * X k j)) 0 :=
      HasDerivAt.fun_sum fun k _ => (hγd k i).fun_mul (hγd k j)
    have hd0 : HasDerivAt (fun s => ∑ k : Fin 4, γ s k i * γ s k j) 0 0 := by
      simp_rw [hconst]; exact hasDerivAt_const 0 _
    have heq := hd.unique hd0
    have h1 : ∑ k : Fin 4, (X k i * (1 : Mat4) k j + (1 : Mat4) k i * X k j) = X j i + X i j := by
      rw [Finset.sum_add_distrib]
      simp [Matrix.one_apply]
    rw [hγ0, h1] at heq
    simp only [Matrix.transpose_apply, Matrix.neg_apply]; linarith
  have hX1_skew : X₁ᵀ = -X₁ := hskew (fun s => A s 0) X₁ hA0 (fun s => hA_orth s 0) hX₁
  have hX2_skew : X₂ᵀ = -X₂ := hskew (fun s => A 0 s) X₂ hA0 (fun s => hA_orth 0 s) hX₂
  have hA_comm : ∀ t₁ t₂, A t₁ 0 * A 0 t₂ = A 0 t₂ * A t₁ 0 := fun t₁ t₂ => by
    rw [← hA_add, ← hA_add, add_zero, zero_add, add_zero, zero_add]
  have hX_comm : X₁ * X₂ = X₂ * X₁ := by
    -- Differentiate `A t 0 * A 0 s = A 0 s * A t 0` in `t` at `0`, then in `s` at `0`.
    have hstep1 : ∀ s : ℝ, X₁ * A 0 s = A 0 s * X₁ := by
      intro s; ext i j
      have hdL : HasDerivAt (fun t => (A t 0 * A 0 s) i j) ((X₁ * A 0 s) i j) 0 := by
        simp only [Matrix.mul_apply]
        exact HasDerivAt.fun_sum fun k _ => (hX₁ i k).mul_const (A 0 s k j)
      have hdR : HasDerivAt (fun t => (A 0 s * A t 0) i j) ((A 0 s * X₁) i j) 0 := by
        simp only [Matrix.mul_apply]
        exact HasDerivAt.fun_sum fun k _ => (hX₁ k j).const_mul (A 0 s i k)
      have heq : (fun t => (A t 0 * A 0 s) i j) = fun t => (A 0 s * A t 0) i j := by
        ext t; rw [hA_comm]
      rw [heq] at hdL
      exact hdL.unique hdR
    ext i j
    have hdL : HasDerivAt (fun s => (X₁ * A 0 s) i j) ((X₁ * X₂) i j) 0 := by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun k _ => (hX₂ k j).const_mul (X₁ i k)
    have hdR : HasDerivAt (fun s => (A 0 s * X₁) i j) ((X₂ * X₁) i j) 0 := by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun k _ => (hX₂ i k).mul_const (X₁ k j)
    have heq : (fun s => (X₁ * A 0 s) i j) = fun s => (A 0 s * X₁) i j := by
      ext s; rw [hstep1]
    rw [heq] at hdL
    exact hdL.unique hdR
  obtain ⟨Q, hQ_orth, a₁, b₁, a₂, b₂, hQ1, hQ2⟩ :=
    simultaneous_skew_block_diag hX1_skew hX2_skew hX_comm
  have hQ_orth' : Q * Qᵀ = 1 := orth_mul_transpose hQ_orth
  have hB1 : ∀ t₁ : ℝ, Qᵀ * A t₁ 0 * Q = blockRot (t₁ * a₁) (t₁ * b₁) := by
    refine one_param_skewBlock_eq_blockRot (B := fun t => Qᵀ * A t 0 * Q)
      (by rw [hA0, Matrix.mul_one, hQ_orth])
      (fun t s => by
        have h := hA_add t 0 s 0; rw [add_zero] at h
        calc Qᵀ * A (t + s) 0 * Q = Qᵀ * (A t 0 * A s 0) * Q := by rw [h]
          _ = Qᵀ * A t 0 * (Q * Qᵀ) * A s 0 * Q := by rw [hQ_orth', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Qᵀ * A t 0 * Q) * (Qᵀ * A s 0 * Q) := by simp only [Matrix.mul_assoc])
      (fun i j => by
        rw [← hQ1]
        have heq : (fun s => (Qᵀ * A s 0 * Q) i j) =
            fun s => ∑ p : Fin 4, ∑ q : Fin 4, Q p i * A s 0 p q * Q q j := by
          ext s; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [heq]
        have hd := HasDerivAt.fun_sum (u := Finset.univ) fun (p : Fin 4) _ =>
          HasDerivAt.fun_sum (u := Finset.univ) fun (q : Fin 4) _ =>
            ((hX₁ p q).const_mul (Q p i)).mul_const (Q q j)
        convert hd using 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm])
  have hB2 : ∀ t₂ : ℝ, Qᵀ * A 0 t₂ * Q = blockRot (t₂ * a₂) (t₂ * b₂) := by
    refine one_param_skewBlock_eq_blockRot (B := fun t => Qᵀ * A 0 t * Q)
      (by rw [hA0, Matrix.mul_one, hQ_orth])
      (fun t s => by
        have h := hA_add 0 t 0 s; rw [add_zero] at h
        calc Qᵀ * A 0 (t + s) * Q = Qᵀ * (A 0 t * A 0 s) * Q := by rw [h]
          _ = Qᵀ * A 0 t * (Q * Qᵀ) * A 0 s * Q := by rw [hQ_orth', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Qᵀ * A 0 t * Q) * (Qᵀ * A 0 s * Q) := by simp only [Matrix.mul_assoc])
      (fun i j => by
        rw [← hQ2]
        have heq : (fun s => (Qᵀ * A 0 s * Q) i j) =
            fun s => ∑ p : Fin 4, ∑ q : Fin 4, Q p i * A 0 s p q * Q q j := by
          ext s; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [heq]
        have hd := HasDerivAt.fun_sum (u := Finset.univ) fun (p : Fin 4) _ =>
          HasDerivAt.fun_sum (u := Finset.univ) fun (q : Fin 4) _ =>
            ((hX₂ p q).const_mul (Q p i)).mul_const (Q q j)
        convert hd using 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm])
  refine ⟨Q, hQ_orth, a₁, b₁, a₂, b₂, fun t₁ t₂ => ?_⟩
  have hsplit : A t₁ t₂ = A t₁ 0 * A 0 t₂ := by
    have := hA_add t₁ 0 0 t₂; simpa using this
  calc Qᵀ * A t₁ t₂ * Q = Qᵀ * (A t₁ 0 * A 0 t₂) * Q := by rw [hsplit]
    _ = Qᵀ * A t₁ 0 * (Q * Qᵀ) * A 0 t₂ * Q := by rw [hQ_orth', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Qᵀ * A t₁ 0 * Q) * (Qᵀ * A 0 t₂ * Q) := by simp only [Matrix.mul_assoc]
    _ = blockRot (t₁ * a₁) (t₁ * b₁) * blockRot (t₂ * a₂) (t₂ * b₂) := by rw [hB1, hB2]
    _ = blockRot (t₁ * a₁ + t₂ * a₂) (t₁ * b₁ + t₂ * b₂) := (blockRot_add _ _ _ _).symm

/-- `blockRot θ φ = 1` iff both angles are integer multiples of `2 * π`. -/
theorem blockRot_eq_one_iff (θ φ : ℝ) :
    blockRot θ φ = 1 ↔ (∃ m : ℤ, θ = m * (2 * π)) ∧ (∃ n : ℤ, φ = n * (2 * π)) := by
  constructor
  · intro h
    have h00 : Real.cos θ = 1 := by
      have := congrFun (congrFun h 0) 0; simpa [blockRot] using this
    have h22 : Real.cos φ = 1 := by
      have := congrFun (congrFun h 2) 2; simpa [blockRot] using this
    rw [Real.cos_eq_one_iff] at h00 h22
    exact ⟨h00.imp fun m hm => hm.symm, h22.imp fun n hn => hn.symm⟩
  · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
    have hc1 : Real.cos ((m : ℝ) * (2 * π)) = 1 := by rw [Real.cos_eq_one_iff]; exact ⟨m, rfl⟩
    have hs1 : Real.sin ((m : ℝ) * (2 * π)) = 0 := by
      have h := Real.sin_sq_add_cos_sq ((m : ℝ) * (2 * π))
      rw [hc1] at h; nlinarith
    have hc2 : Real.cos ((n : ℝ) * (2 * π)) = 1 := by rw [Real.cos_eq_one_iff]; exact ⟨n, rfl⟩
    have hs2 : Real.sin ((n : ℝ) * (2 * π)) = 0 := by
      have h := Real.sin_sq_add_cos_sq ((n : ℝ) * (2 * π))
      rw [hc2] at h; nlinarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [blockRot, hc1, hs1, hc2, hs2]

/-- **Unimodularity of Faithful `T² → SO(4)` Weight Matrices**:
If `blockRot (t₁ * a₁ + t₂ * a₂) (t₁ * b₁ + t₂ * b₂) = 1` iff `t₁, t₂ ∈ ℤ`, then
`a_i = 2 π m_i`, `b_i = 2 π n_i` with `m₁ * n₂ - m₂ * n₁ = 1 ∨ m₁ * n₂ - m₂ * n₁ = -1`. -/
theorem faithful_torus_unimodular {a₁ b₁ a₂ b₂ : ℝ}
    (hfaith : ∀ t₁ t₂ : ℝ,
      blockRot (t₁ * a₁ + t₂ * a₂) (t₁ * b₁ + t₂ * b₂) = 1 ↔
        (∃ m : ℤ, t₁ = m) ∧ (∃ n : ℤ, t₂ = n)) :
    ∃ m₁ n₁ m₂ n₂ : ℤ,
      a₁ = m₁ * (2 * π) ∧ b₁ = n₁ * (2 * π) ∧
      a₂ = m₂ * (2 * π) ∧ b₂ = n₂ * (2 * π) ∧
      |m₁ * n₂ - m₂ * n₁| = 1 := by
  have h10 : blockRot a₁ b₁ = 1 := by
    have := (hfaith 1 0).mpr ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩
    simpa using this
  have h01 : blockRot a₂ b₂ = 1 := by
    have := (hfaith 0 1).mpr ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
    simpa using this
  obtain ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ := (blockRot_eq_one_iff a₁ b₁).mp h10
  obtain ⟨⟨m₂, hm₂⟩, ⟨n₂, hn₂⟩⟩ := (blockRot_eq_one_iff a₂ b₂).mp h01
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hker : ∀ t₁ t₂ : ℝ,
      ((∃ p : ℤ, t₁ * m₁ + t₂ * m₂ = p) ∧ (∃ q : ℤ, t₁ * n₁ + t₂ * n₂ = q)) ↔
        (∃ m : ℤ, t₁ = m) ∧ (∃ n : ℤ, t₂ = n) := by
    intro t₁ t₂
    rw [← hfaith t₁ t₂, blockRot_eq_one_iff, hm₁, hn₁, hm₂, hn₂]
    constructor
    · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      exact ⟨⟨p, by linear_combination (2 * π) * hp⟩, ⟨q, by linear_combination (2 * π) * hq⟩⟩
    · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
      refine ⟨⟨p, mul_right_cancel₀ h2π ?_⟩, ⟨q, mul_right_cancel₀ h2π ?_⟩⟩ <;> linarith
  let D : ℤ := m₁ * n₂ - m₂ * n₁
  have hD_ne : D ≠ 0 := by
    intro hD0
    -- If `D = 0`, pick a non-integer `(t₁, t₂)` in the kernel of the integer matrix.
    by_cases hm_zero : m₁ = 0 ∧ m₂ = 0
    · by_cases hn_zero : n₁ = 0 ∧ n₂ = 0
      · obtain ⟨⟨m, hm⟩, _⟩ := (hker (1 / 2) 0).mp
          ⟨⟨0, by simp [hm_zero.1, hm_zero.2]⟩, ⟨0, by simp [hn_zero.1, hn_zero.2]⟩⟩
        have : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 1)
        omega
      · -- `(n₂ / 2, -n₁ / 2)` or `(1/2, 0)` if `n₁ = 0`!
        by_cases hn1 : n₁ = 0
        · obtain ⟨⟨m, hm⟩, _⟩ := (hker (1 / 2) 0).mp
            ⟨⟨0, by simp [hm_zero.1, hm_zero.2]⟩, ⟨0, by simp [hn1]⟩⟩
          have : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 1)
          omega
        · let s : ℝ := (2 * (n₁ : ℝ))⁻¹
          have h1 : (-(n₂ : ℝ) * s) * n₁ + ((n₁ : ℝ) * s) * n₂ = 0 := by ring
          obtain ⟨_, ⟨k, hk⟩⟩ := (hker (-(n₂ : ℝ) * s) ((n₁ : ℝ) * s)).mp
            ⟨⟨0, by simp [hm_zero.1, hm_zero.2]⟩, ⟨0, by simpa using h1⟩⟩
          have hns : (n₁ : ℝ) * s = 1 / 2 := by
            dsimp only [s]; field_simp [Int.cast_ne_zero.mpr hn1]
          have : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 1)
          omega
    · by_cases hm1 : m₁ = 0
      · have hm2 : m₂ ≠ 0 := fun h => hm_zero ⟨hm1, h⟩
        have hn1 : n₁ = 0 := by
          have : -m₂ * n₁ = 0 := by dsimp only [D] at hD0; rw [hm1, zero_mul, zero_sub, ← neg_mul] at hD0; exact hD0
          exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hm2)
        obtain ⟨⟨m, hm⟩, _⟩ := (hker (1 / 2) 0).mp ⟨⟨0, by simp [hm1]⟩, ⟨0, by simp [hn1]⟩⟩
        have : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 1)
        omega
      · let s : ℝ := (2 * (m₁ : ℝ))⁻¹
        have hm1_r : (m₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm1
        have hD_r : (m₁ : ℝ) * n₂ - (m₂ : ℝ) * n₁ = 0 := by exact_mod_cast hD0
        have h1 : (-(m₂ : ℝ) * s) * m₁ + ((m₁ : ℝ) * s) * m₂ = 0 := by ring
        have h2 : (-(m₂ : ℝ) * s) * n₁ + ((m₁ : ℝ) * s) * n₂ = 0 := by
          have : (-(m₂ : ℝ) * s) * n₁ + ((m₁ : ℝ) * s) * n₂ = ((m₁ : ℝ) * n₂ - m₂ * n₁) * s := by ring
          rw [this, hD_r, zero_mul]
        obtain ⟨_, ⟨k, hk⟩⟩ := (hker (-(m₂ : ℝ) * s) ((m₁ : ℝ) * s)).mp
          ⟨⟨0, by simpa using h1⟩, ⟨0, by simpa using h2⟩⟩
        have hms : (m₁ : ℝ) * s = 1 / 2 := by dsimp only [s]; field_simp [hm1_r]
        have : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 1)
        omega
  have hD_r : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
  -- Plug in the two columns of the inverse matrix `(n₂/D, -n₁/D)` and `(-m₂/D, m₁/D)`.
  have hcol1 : (∃ a : ℤ, (n₂ : ℝ) / D = a) ∧ (∃ b : ℤ, -(n₁ : ℝ) / D = b) := by
    refine (hker ((n₂ : ℝ) / D) (-(n₁ : ℝ) / D)).mp ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
    · have : (n₂ : ℝ) / D * m₁ + -(n₁ : ℝ) / D * m₂ = ((m₁ : ℝ) * n₂ - m₂ * n₁) / D := by ring
      rw [this]; have hDeq : (m₁ : ℝ) * n₂ - m₂ * n₁ = (D : ℝ) := by dsimp only [D]; push_cast; ring
      rw [hDeq, div_self hD_r]; norm_num
    · ring
  have hcol2 : (∃ c : ℤ, -(m₂ : ℝ) / D = c) ∧ (∃ d : ℤ, (m₁ : ℝ) / D = d) := by
    refine (hker (-(m₂ : ℝ) / D) ((m₁ : ℝ) / D)).mp ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩
    · ring
    · have : -(m₂ : ℝ) / D * n₁ + (m₁ : ℝ) / D * n₂ = ((m₁ : ℝ) * n₂ - m₂ * n₁) / D := by ring
      rw [this]; have hDeq : (m₁ : ℝ) * n₂ - m₂ * n₁ = (D : ℝ) := by dsimp only [D]; push_cast; ring
      rw [hDeq, div_self hD_r]; norm_num
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcol1
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hcol2
  have ha' : n₂ = a * D := by exact_mod_cast (div_eq_iff hD_r).mp ha
  have hb' : -n₁ = b * D := by exact_mod_cast (div_eq_iff hD_r).mp hb
  have hc' : -m₂ = c * D := by exact_mod_cast (div_eq_iff hD_r).mp hc
  have hd' : m₁ = d * D := by exact_mod_cast (div_eq_iff hD_r).mp hd
  have hD_sq : D = (d * a - c * b) * D * D := by
    have h1 : m₁ * n₂ - m₂ * n₁ = (d * D) * (a * D) - (-(c * D)) * (-(b * D)) := by
      rw [← ha', ← hd', ← hb', ← hc']; ring
    have : D = m₁ * n₂ - m₂ * n₁ := rfl
    linarith
  have hD_unit : (d * a - c * b) * D = 1 := by
    have h1 : ((d * a - c * b) * D - 1) * D = 0 := by linarith
    have h2 := (mul_eq_zero.mp h1).resolve_right hD_ne
    linarith
  have hD_abs : |D| = 1 := by
    have h1 := Int.eq_one_or_neg_one_of_mul_eq_one' hD_unit
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  exact ⟨m₁, n₁, m₂, n₂, hm₁, hn₁, hm₂, hn₂, hD_abs⟩

/-- **Standard Rotation-Plane Re-basing Theorem (§10.1)**:
Given any faithful `C¹` `1`-periodic torus representation `A : ℝ → ℝ → Mat4` into `O(4)`,
there exist an orthogonal change of Cartesian frame `Q ∈ O(4)` and a unimodular integer
lattice basis `W_inv = !![d₁₁, d₁₂; d₂₁, d₂₂] ∈ GL₂(ℤ)` (`|d₁₁ d₂₂ - d₁₂ d₂₁| = 1`) such that
the re-based torus action is literally the standard block rotation:
`Qᵀ * A (d₁₁ φ₁ + d₁₂ φ₂) (d₂₁ φ₁ + d₂₂ φ₂) * Q = blockRot (2π φ₁) (2π φ₂)`.
In this standard lattice basis, the Killing generators `(1, 0) = End.right.standard` and
`(0, 1) = End.left.standard` act purely in the `(Z₁, Z₂)` and `(Z₃, Z₄)` planes respectively. -/
theorem standard_rotation_planes_rebasing {A : ℝ → ℝ → Mat4}
    (hA0 : A 0 0 = 1)
    (hA_add : ∀ t₁ t₂ s₁ s₂, A (t₁ + s₁) (t₂ + s₂) = A t₁ t₂ * A s₁ s₂)
    (hA_orth : ∀ t₁ t₂, (A t₁ t₂)ᵀ * A t₁ t₂ = 1)
    (X₁ X₂ : Mat4)
    (hX₁ : ∀ i j : Fin 4, HasDerivAt (fun s => A s 0 i j) (X₁ i j) 0)
    (hX₂ : ∀ i j : Fin 4, HasDerivAt (fun s => A 0 s i j) (X₂ i j) 0)
    (hfaith : ∀ t₁ t₂ : ℝ, A t₁ t₂ = 1 ↔ (∃ m : ℤ, t₁ = m) ∧ (∃ n : ℤ, t₂ = n)) :
    ∃ (Q : Mat4) (d₁₁ d₁₂ d₂₁ d₂₂ : ℤ),
      Qᵀ * Q = 1 ∧ |d₁₁ * d₂₂ - d₁₂ * d₂₁| = 1 ∧
      ∀ φ₁ φ₂ : ℝ,
        Qᵀ * A (d₁₁ * φ₁ + d₁₂ * φ₂) (d₂₁ * φ₁ + d₂₂ * φ₂) * Q =
          blockRot (2 * π * φ₁) (2 * π * φ₂) := by
  obtain ⟨Q, hQ_orth, a₁, b₁, a₂, b₂, hconj⟩ :=
    torus_rep_blockRot hA0 hA_add hA_orth X₁ X₂ hX₁ hX₂
  have hQ_orth' : Q * Qᵀ = 1 := orth_mul_transpose hQ_orth
  have hfaith_br : ∀ t₁ t₂ : ℝ,
      blockRot (t₁ * a₁ + t₂ * a₂) (t₁ * b₁ + t₂ * b₂) = 1 ↔
        (∃ m : ℤ, t₁ = m) ∧ (∃ n : ℤ, t₂ = n) := by
    intro t₁ t₂
    rw [← hconj t₁ t₂, ← hfaith t₁ t₂]
    constructor
    · intro h
      calc A t₁ t₂ = (Q * Qᵀ) * A t₁ t₂ * (Q * Qᵀ) := by rw [hQ_orth', Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Qᵀ * A t₁ t₂ * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * 1 * Qᵀ := by rw [h]
        _ = 1 := by rw [Matrix.mul_one, hQ_orth']
    · intro h; rw [h, Matrix.mul_one, hQ_orth]
  obtain ⟨m₁, n₁, m₂, n₂, ha₁, hb₁, ha₂, hb₂, hdet⟩ := faithful_torus_unimodular hfaith_br
  let D : ℤ := m₁ * n₂ - m₂ * n₁
  have hD_sq : D * D = 1 := by
    dsimp only [D]
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet with h | h <;> rw [h] <;> norm_num
  -- Unimodular inverse matrix: `W_inv = D * !![n₂, -m₂; -n₁, m₁]`.
  let d₁₁ : ℤ := D * n₂
  let d₁₂ : ℤ := -D * m₂
  let d₂₁ : ℤ := -D * n₁
  let d₂₂ : ℤ := D * m₁
  refine ⟨Q, d₁₁, d₁₂, d₂₁, d₂₂, hQ_orth, ?_, ?_⟩
  · have h1 : d₁₁ * d₂₂ - d₁₂ * d₂₁ = D * D * D := by
      dsimp only [d₁₁, d₁₂, d₂₁, d₂₂, D]; ring
    rw [h1, hD_sq, one_mul]; exact hdet
  · intro φ₁ φ₂
    rw [hconj, ha₁, hb₁, ha₂, hb₂]
    have hD_r : (D : ℝ) * (D : ℝ) = 1 := by exact_mod_cast hD_sq
    have h1 : ((d₁₁ : ℝ) * φ₁ + (d₁₂ : ℝ) * φ₂) * ((m₁ : ℝ) * (2 * π)) +
        ((d₂₁ : ℝ) * φ₁ + (d₂₂ : ℝ) * φ₂) * ((m₂ : ℝ) * (2 * π)) = 2 * π * φ₁ := by
      have hid : ((d₁₁ : ℝ) * φ₁ + (d₁₂ : ℝ) * φ₂) * ((m₁ : ℝ) * (2 * π)) +
          ((d₂₁ : ℝ) * φ₁ + (d₂₂ : ℝ) * φ₂) * ((m₂ : ℝ) * (2 * π)) =
          ((D : ℝ) * (D : ℝ)) * (2 * π * φ₁) := by
        dsimp only [d₁₁, d₁₂, d₂₁, d₂₂, D]; push_cast; ring
      rw [hid, hD_r, one_mul]
    have h2 : ((d₁₁ : ℝ) * φ₁ + (d₁₂ : ℝ) * φ₂) * ((n₁ : ℝ) * (2 * π)) +
        ((d₂₁ : ℝ) * φ₁ + (d₂₂ : ℝ) * φ₂) * ((n₂ : ℝ) * (2 * π)) = 2 * π * φ₂ := by
      have hid : ((d₁₁ : ℝ) * φ₁ + (d₁₂ : ℝ) * φ₂) * ((n₁ : ℝ) * (2 * π)) +
          ((d₂₁ : ℝ) * φ₁ + (d₂₂ : ℝ) * φ₂) * ((n₂ : ℝ) * (2 * π)) =
          ((D : ℝ) * (D : ℝ)) * (2 * π * φ₂) := by
        dsimp only [d₁₁, d₁₂, d₂₁, d₂₂, D]; push_cast; ring
      rw [hid, hD_r, one_mul]
    rw [h1, h2]

end

end TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics
