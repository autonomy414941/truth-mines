module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Results.QuinticDelPezzoManin.Statement
public import TruthMines.Results.QuinticDelPezzoManin.Model

/-!
# Real Tamagawa Density, Cremona Chamber Invariance, and 3D Cone Volumes

This module establishes the archimedean properties of Peyre's real Tamagawa density `tauInfty d`
for every non-square integer `d : ℤ`, together with the birational Cremona invariance equating all
three `S₃`-Weyl chamber integrals to `tauInfty d` and the 3D homogeneous cone volume formula:

1. **Integrability and strict positivity (`integrable_tauIntegrand`, `tauInfty_pos`)**:
   Using a horizontal 1D majorant in `u` for fixed `v` (combining local logarithmic integrability
   near `v² = d` when `d > 0` with `O(|v|^{-2} log |v|)` decay for `|v| > 2 (|d| + 1)`), the
   anticanonical real density integrand is `Integrable` on `ℝ × ℝ` and `0 < tauInfty d`.
2. **1D Möbius / Cremona chamber invariance (`integral_chamberIntegrand_eq_tauInfty`)**:
   For fixed `v` with `v² ≠ d`, the 1D Möbius involution `u ↦ (u v - d) / (u - v)` satisfies the
   exact Jacobian identity
   `(|v² - d| / (u - v)²) · chamberIntegrand 0 d ((u v - d)/(u - v), v) = chamberIntegrand 1 d (u, v)`,
   while `(u, v) ↦ (v, u)` maps `chamberIntegrand 2` to `chamberIntegrand 1`. Hence every Weyl
   chamber `k ∈ Fin 3` has 2D real integral equal to `tauInfty d`.
3. **3D normalized cone volume (`volume_cone3D_sum_signs`)**:
   Under `z₁ = z₀ u`, `z₂ = z₀ v` (`z₀ > 0`; cf. `coneHeight3D_scale`, while the minus sign on the
   second coordinate is incorporated in `toCone3D` in `CuspTruncation.lean`), the 3D normalized
   torsor chamber region `Cone3D k d (+1) ∪ Cone3D k d (-1)` integrates over
   `0 < z₀ ≤ (chamberDenom k d u v)^{-1/3}` to `(1 / 3) · tauInfty d`, so summing over `k ∈ Fin 3`
   yields `tauInfty d`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Classical

@[expose] public section

noncomputable section

namespace QuinticDelPezzoManin

/-- Anticanonical real Tamagawa integrand on `ℝ × ℝ` whose integral is `tauInfty d`. -/
def tauIntegrand (d : ℤ) (u : ℝ × ℝ) : ℝ :=
  (max (1 : ℝ) (max |u.1| |u.2|) * max |u.1 * u.2 - (d : ℝ)| |u.1 - u.2|)⁻¹

lemma tauInfty_eq_integral (d : ℤ) : tauInfty d = ∫ u : ℝ × ℝ, tauIntegrand d u := rfl

/-- Projective chamber denominator `F_k(u, v)` in affine coordinates `(z₁, z₂) = (z₀ u, z₀ v)`. -/
def chamberDenom (k : Fin 3) (d : ℤ) (u v : ℝ) : ℝ :=
  let phi := |u - v|
  let psi0 := |u * v - (d : ℝ)|
  let psi1 := |u - v| * |u|
  let psi2 := |u - v| * |v|
  let th0 := |u - v| * |u * v|
  let th1 := |v| * |u * v - (d : ℝ)|
  let th2 := |u| * |u * v - (d : ℝ)|
  let base := max phi (max psi0 (max psi1 psi2))
  match k with
  | ⟨0, _⟩ => max base (max th1 th2)
  | ⟨1, _⟩ => max base (max th0 th2)
  | ⟨2, _⟩ => max base (max th0 th1)

/-- 2D Weyl-chamber real density integrand `(F_k(u, v))⁻¹` on `ℝ × ℝ`. -/
def chamberIntegrand (k : Fin 3) (d : ℤ) (u : ℝ × ℝ) : ℝ :=
  (chamberDenom k d u.1 u.2)⁻¹

private lemma real_mul_max {a b c : ℝ} (ha : 0 ≤ a) :
    a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h ha)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h ha)]

private lemma real_max_mul {a b c : ℝ} (hc : 0 ≤ c) :
    max a b * c = max (a * c) (b * c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h hc)]



/-- Chamber `0` denominator coincides identically with the `tauInfty` denominator. -/
lemma chamberDenom_zero_eq (d : ℤ) (u v : ℝ) :
    chamberDenom 0 d u v =
      max (1 : ℝ) (max |u| |v|) * max |u * v - (d : ℝ)| |u - v| := by
  unfold chamberDenom
  dsimp only
  have hnn : 0 ≤ max |u * v - (d : ℝ)| |u - v| := le_max_of_le_left (abs_nonneg _)
  rw [real_max_mul hnn, one_mul, real_max_mul hnn,
    real_mul_max (abs_nonneg _), real_mul_max (abs_nonneg _)]
  simp only [mul_comm |u| |u - v|, mul_comm |v| |u - v|]
  simp only [max_left_comm, max_comm]

lemma chamberIntegrand_zero_eq (d : ℤ) :
    chamberIntegrand 0 d = tauIntegrand d := by
  ext ⟨u, v⟩
  unfold chamberIntegrand tauIntegrand
  rw [chamberDenom_zero_eq]

/-- Chamber `2` denominator is obtained from Chamber `1` by swapping `(u, v) ↔ (v, u)`. -/
lemma chamberDenom_two_eq_swap (d : ℤ) (u v : ℝ) :
    chamberDenom 2 d u v = chamberDenom 1 d v u := by
  unfold chamberDenom
  dsimp only
  rw [abs_sub_comm u v, mul_comm u v]
  simp only [max_left_comm, max_comm]

/-- Exact Cremona Jacobian identity for Chamber `1`: for `u ≠ v` and `v² ≠ d`,
`chamberDenom 0 d ((u v - d)/(u - v), v) = (|v² - d| / (u - v)²) · chamberDenom 1 d u v`. -/
lemma chamberDenom_cremona_one (d : ℤ) {u v : ℝ} (huv : u ≠ v) :
    chamberDenom 0 d ((u * v - (d : ℝ)) / (u - v)) v =
      (|v ^ 2 - (d : ℝ)| / (u - v) ^ 2) * chamberDenom 1 d u v := by
  have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
  have habs_pos : 0 < |u - v| := abs_pos.mpr hsub_ne
  rw [chamberDenom_zero_eq]
  have h1 : (u * v - (d : ℝ)) / (u - v) - v = (v ^ 2 - (d : ℝ)) / (u - v) := by
    field_simp [hsub_ne]; ring
  have h2 : ((u * v - (d : ℝ)) / (u - v)) * v - (d : ℝ) = u * (v ^ 2 - (d : ℝ)) / (u - v) := by
    field_simp [hsub_ne]; ring
  rw [h1, h2, abs_div, abs_div, abs_div, abs_mul]
  have hmax_right :
      max (|u| * |v ^ 2 - (d : ℝ)| / |u - v|) (|v ^ 2 - (d : ℝ)| / |u - v|) =
        (|v ^ 2 - (d : ℝ)| / |u - v|) * max |u| 1 := by
    have hrew1 : |u| * |v ^ 2 - (d : ℝ)| / |u - v| = (|v ^ 2 - (d : ℝ)| / |u - v|) * |u| := by ring
    have hrew2 : |v ^ 2 - (d : ℝ)| / |u - v| = (|v ^ 2 - (d : ℝ)| / |u - v|) * 1 := by ring
    conv_lhs => rw [hrew1]; rhs; rw [hrew2]
    rw [← real_mul_max (by positivity)]
  have hmax_left :
      max (1 : ℝ) (max (|u * v - (d : ℝ)| / |u - v|) |v|) =
        |u - v|⁻¹ * max |u - v| (max |u * v - (d : ℝ)| (|u - v| * |v|)) := by
    rw [real_mul_max (inv_nonneg.mpr habs_pos.le),
      real_mul_max (inv_nonneg.mpr habs_pos.le),
      inv_mul_cancel₀ habs_pos.ne',
      div_eq_inv_mul,
      inv_mul_cancel_left₀ habs_pos.ne']
  rw [hmax_left, hmax_right]
  have hsq : |u - v|⁻¹ * ((|v ^ 2 - (d : ℝ)| / |u - v|)) = |v ^ 2 - (d : ℝ)| / (u - v) ^ 2 := by
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm |u - v|⁻¹, mul_assoc, ← mul_inv,
      ← sq, sq_abs, ← div_eq_mul_inv]
  calc (|u - v|⁻¹ * max |u - v| (max |u * v - (d : ℝ)| (|u - v| * |v|))) *
          ((|v ^ 2 - (d : ℝ)| / |u - v|) * max |u| 1)
      = (|u - v|⁻¹ * (|v ^ 2 - (d : ℝ)| / |u - v|)) *
          (max |u - v| (max |u * v - (d : ℝ)| (|u - v| * |v|)) * max |u| 1) := by ring
    _ = (|v ^ 2 - (d : ℝ)| / (u - v) ^ 2) * chamberDenom 1 d u v := by
      rw [hsq]
      congr 1
      unfold chamberDenom
      dsimp only
      have hm1 : 0 ≤ max |u| (1 : ℝ) := le_max_of_le_right zero_le_one
      rw [real_max_mul hm1, real_max_mul hm1,
        real_mul_max (abs_nonneg _), real_mul_max (abs_nonneg _),
        real_mul_max (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      simp only [mul_one, abs_mul]
      have hth0 : |u - v| * |v| * |u| = |u - v| * (|u| * |v|) := by ring
      have hth2 : |u * v - (d : ℝ)| * |u| = |u| * |u * v - (d : ℝ)| := by ring
      rw [hth0, hth2]
      simp only [max_left_comm, max_comm]

/-! ### One-Dimensional Möbius Involution Integral Identity -/

private lemma hasDerivAt_mobius (v c : ℝ) {u : ℝ} (hu : u ≠ v) :
    HasDerivAt (fun x : ℝ => v + c / (x - v)) (-c / (u - v) ^ 2) u := by
  have hsub : HasDerivAt (fun x : ℝ => x - v) 1 u := (hasDerivAt_id u).sub_const v
  have hinv : HasDerivAt (fun x : ℝ => (x - v)⁻¹) (-(1 : ℝ) / (u - v) ^ 2) u :=
    hsub.inv (sub_ne_zero.mpr hu)
  have hmul : HasDerivAt (fun x : ℝ => c * (x - v)⁻¹) (c * (-(1 : ℝ) / (u - v) ^ 2)) u :=
    hinv.const_mul c
  have hadd : HasDerivAt (fun x : ℝ => v + c * (x - v)⁻¹) (0 + c * (-(1 : ℝ) / (u - v) ^ 2)) u :=
    (hasDerivAt_const u v).add hmul
  convert hadd using 1
  · ext x; rw [div_eq_mul_inv]
  · ring

private lemma injOn_mobius (v : ℝ) {c : ℝ} (hc : c ≠ 0) (s : Set ℝ) (hvs : v ∉ s) :
    InjOn (fun x : ℝ => v + c / (x - v)) s := by
  intro x hx y hy hxy
  have hxv : x - v ≠ 0 := sub_ne_zero.mpr fun h => hvs (h ▸ hx)
  have hyv : y - v ≠ 0 := sub_ne_zero.mpr fun h => hvs (h ▸ hy)
  have hdiv : c / (x - v) = c / (y - v) := add_left_cancel hxy
  have hinv : (x - v)⁻¹ = (y - v)⁻¹ := mul_left_cancel₀ hc (by simpa [div_eq_mul_inv] using hdiv)
  have hsub : x - v = y - v := inv_injective hinv
  linarith

private lemma image_mobius_Ioi_of_pos (v : ℝ) {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ => v + c / (x - v)) '' Ioi v = Ioi v := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : 0 < c / (x - v) := div_pos hc (sub_pos.mpr hx)
    linarith
  · intro hy
    refine ⟨v + c / (y - v), ?_, ?_⟩
    · have : 0 < c / (y - v) := div_pos hc (sub_pos.mpr hy)
      linarith
    · have hyv : y - v ≠ 0 := (sub_pos.mpr hy).ne'
      field_simp [hyv, hc.ne']
      ring

private lemma image_mobius_Iio_of_pos (v : ℝ) {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ => v + c / (x - v)) '' Iio v = Iio v := by
  ext y
  simp only [mem_image, mem_Iio]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : c / (x - v) < 0 := div_neg_of_pos_of_neg hc (sub_neg.mpr hx)
    linarith
  · intro hy
    refine ⟨v + c / (y - v), ?_, ?_⟩
    · have : c / (y - v) < 0 := div_neg_of_pos_of_neg hc (sub_neg.mpr hy)
      linarith
    · have hyv : y - v ≠ 0 := (sub_neg.mpr hy).ne
      field_simp [hyv, hc.ne']
      ring

private lemma image_mobius_Ioi_of_neg (v : ℝ) {c : ℝ} (hc : c < 0) :
    (fun x : ℝ => v + c / (x - v)) '' Ioi v = Iio v := by
  ext y
  simp only [mem_image, mem_Ioi, mem_Iio]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : c / (x - v) < 0 := div_neg_of_neg_of_pos hc (sub_pos.mpr hx)
    linarith
  · intro hy
    refine ⟨v + c / (y - v), ?_, ?_⟩
    · have : 0 < c / (y - v) := div_pos_of_neg_of_neg hc (sub_neg.mpr hy)
      linarith
    · have hyv : y - v ≠ 0 := (sub_neg.mpr hy).ne
      field_simp [hyv, hc.ne]
      ring

private lemma image_mobius_Iio_of_neg (v : ℝ) {c : ℝ} (hc : c < 0) :
    (fun x : ℝ => v + c / (x - v)) '' Iio v = Ioi v := by
  ext y
  simp only [mem_image, mem_Iio, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : 0 < c / (x - v) := div_pos_of_neg_of_neg hc (sub_neg.mpr hx)
    linarith
  · intro hy
    refine ⟨v + c / (y - v), ?_, ?_⟩
    · have : c / (y - v) < 0 := div_neg_of_neg_of_pos hc (sub_pos.mpr hy)
      linarith
    · have hyv : y - v ≠ 0 := (sub_pos.mpr hy).ne'
      field_simp [hyv, hc.ne]
      ring

private lemma univ_ae_eq_Iio_union_Ioi (v : ℝ) :
    (Iio v ∪ Ioi v : Set ℝ) =ᵐ[volume] (univ : Set ℝ) := by
  have hcompl : (univ \ (Iio v ∪ Ioi v) : Set ℝ) = {v} := by
    ext x
    simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, true_and, not_or, not_lt,
      mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
  change ∀ᵐ x ∂volume, (x ∈ Iio v ∪ Ioi v) = (x ∈ (univ : Set ℝ))
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ ((x ∈ Iio v ∪ Ioi v) = (x ∈ (univ : Set ℝ)))} ⊆ {v} := by
    intro x hx
    rw [← hcompl]
    simp only [eq_iff_iff, mem_univ, iff_true] at hx
    exact ⟨trivial, hx⟩
  exact measure_mono_null hsub (measure_singleton v)

private lemma integral_mobius_one_dim (v : ℝ) {c : ℝ} (hc : c ≠ 0) (g : ℝ → ℝ) :
    (Integrable (fun u : ℝ => (|c| / (u - v) ^ 2) * g (v + c / (u - v))) ↔ Integrable g) ∧
      ∫ u : ℝ, (|c| / (u - v) ^ 2) * g (v + c / (u - v)) = ∫ y : ℝ, g y := by
  let f : ℝ → ℝ := fun u => v + c / (u - v)
  let F : ℝ → ℝ := fun u => |-c / (u - v) ^ 2| • g (f u)
  have hF_eq : (fun u : ℝ => (|c| / (u - v) ^ 2) * g (v + c / (u - v))) = F := by
    ext u
    dsimp [F, f]
    rw [abs_div, abs_neg, abs_pow, sq_abs]
  rw [hF_eq]
  have hdisj : Disjoint (Iio v) (Ioi v) :=
    disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr (le_of_lt (mem_Iio.mp hx1)) (mem_Ioi.mp hx2)
  have hae : (Iio v ∪ Ioi v : Set ℝ) =ᵐ[volume] univ := univ_ae_eq_Iio_union_Ioi v
  have hint_Ioi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hasDerivAt_mobius v c (ne_of_gt hu)).hasDerivWithinAt)
    (injOn_mobius v hc (Ioi v) (fun h => lt_irrefl v h)) g
  have hint_Iio := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iio
    (fun u hu => (hasDerivAt_mobius v c (ne_of_lt hu)).hasDerivWithinAt)
    (injOn_mobius v hc (Iio v) (fun h => lt_irrefl v h)) g
  have heq_Ioi := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hasDerivAt_mobius v c (ne_of_gt hu)).hasDerivWithinAt)
    (injOn_mobius v hc (Ioi v) (fun h => lt_irrefl v h)) g
  have heq_Iio := integral_image_eq_integral_abs_deriv_smul measurableSet_Iio
    (fun u hu => (hasDerivAt_mobius v c (ne_of_lt hu)).hasDerivWithinAt)
    (injOn_mobius v hc (Iio v) (fun h => lt_irrefl v h)) g
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · rw [image_mobius_Ioi_of_neg v hneg] at hint_Ioi heq_Ioi
    rw [image_mobius_Iio_of_neg v hneg] at hint_Iio heq_Iio
    have hiff : Integrable F ↔ Integrable g := by
      rw [← integrableOn_univ, ← integrableOn_univ (f := g),
        ← integrableOn_congr_set_ae hae, ← integrableOn_congr_set_ae hae,
        integrableOn_union, integrableOn_union]
      exact ⟨fun ⟨h1, h2⟩ => ⟨hint_Ioi.mpr h2, hint_Iio.mpr h1⟩,
        fun ⟨h1, h2⟩ => ⟨hint_Iio.mp h2, hint_Ioi.mp h1⟩⟩
    refine ⟨hiff, ?_⟩
    by_cases hg : Integrable g
    · have hF : Integrable F := hiff.mpr hg
      rw [← setIntegral_univ, ← setIntegral_univ (f := g),
        ← setIntegral_congr_set hae, ← setIntegral_congr_set hae,
        setIntegral_union hdisj measurableSet_Ioi (hF.integrableOn) (hF.integrableOn),
        setIntegral_union hdisj measurableSet_Ioi (hg.integrableOn) (hg.integrableOn),
        ← heq_Iio, ← heq_Ioi, add_comm]
    · have hF : ¬ Integrable F := fun h => hg (hiff.mp h)
      rw [integral_undef hF, integral_undef hg]
  · exact (hc rfl).elim
  · rw [image_mobius_Ioi_of_pos v hpos] at hint_Ioi heq_Ioi
    rw [image_mobius_Iio_of_pos v hpos] at hint_Iio heq_Iio
    have hiff : Integrable F ↔ Integrable g := by
      rw [← integrableOn_univ, ← integrableOn_univ (f := g),
        ← integrableOn_congr_set_ae hae, ← integrableOn_congr_set_ae hae,
        integrableOn_union, integrableOn_union]
      exact ⟨fun ⟨h1, h2⟩ => ⟨hint_Iio.mpr h1, hint_Ioi.mpr h2⟩,
        fun ⟨h1, h2⟩ => ⟨hint_Iio.mp h1, hint_Ioi.mp h2⟩⟩
    refine ⟨hiff, ?_⟩
    by_cases hg : Integrable g
    · have hF : Integrable F := hiff.mpr hg
      rw [← setIntegral_univ, ← setIntegral_univ (f := g),
        ← setIntegral_congr_set hae, ← setIntegral_congr_set hae,
        setIntegral_union hdisj measurableSet_Ioi (hF.integrableOn) (hF.integrableOn),
        setIntegral_union hdisj measurableSet_Ioi (hg.integrableOn) (hg.integrableOn),
        ← heq_Iio, ← heq_Ioi]
    · have hF : ¬ Integrable F := fun h => hg (hiff.mp h)
      rw [integral_undef hF, integral_undef hg]

/-! ### Weighted Integrability, Positivity of `tauInfty`, and Three-Chamber Invariance -/

/-- Weighted 2D majorant controlling `tauIntegrand`, `chamberIntegrand`, and all 3D cusp and
chamber-boundary sliver volume integrals with explicit power savings. -/
def sliverMajorant (d : ℤ) (p : ℝ × ℝ) : ℝ :=
  (1 + |p.1 - p.2| ^ (-(1 / 8 : ℝ))) *
    (1 + |p.2 ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
    ((chamberDenom 0 d p.1 p.2) ^ (-(7 / 8 : ℝ)) +
      (chamberDenom 0 d p.1 p.2) ^ (-(17 / 16 : ℝ)))

lemma sliverMajorant_nonneg (d : ℤ) (p : ℝ × ℝ) : 0 ≤ sliverMajorant d p := by
  unfold sliverMajorant
  have hD : 0 ≤ chamberDenom 0 d p.1 p.2 := by
    rw [chamberDenom_zero_eq]
    exact mul_nonneg (le_max_of_le_left zero_le_one) (le_max_of_le_left (abs_nonneg _))
  positivity

private lemma one_le_abs_cast_of_ne_zero {d : ℤ} (hd : d ≠ 0) : (1 : ℝ) ≤ |(d : ℝ)| := by
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hle : d ≤ -1 := by omega
    have hcast : (d : ℝ) ≤ -1 := by exact_mod_cast hle
    rw [abs_of_neg (by linarith)]
    linarith
  · have hge : 1 ≤ d := by omega
    have hcast : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hge
    rw [abs_of_pos (by linarith)]
    linarith

private lemma abs_meas {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable fun x => |f x| :=
  continuous_abs.measurable.comp hf

private def shearEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun z := (z.2, -z.2 + z.1)
  invFun w := (w.1 + w.2, w.1)
  left_inv := fun ⟨u, v⟩ => by simp
  right_inv := fun ⟨v, w⟩ => by simp
  measurable_toFun := measurable_snd.prodMk (measurable_snd.neg.add measurable_fst)
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_fst

private lemma measurePreserving_shearEquiv :
    MeasurePreserving shearEquiv (volume : Measure (ℝ × ℝ)) volume :=
  measurePreserving_prod_neg_add_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))

private lemma rpow_neg_le_sum_7_8_17_16 {x θ : ℝ} (hx : 0 ≤ x)
    (h1 : 7 / 8 ≤ θ) (h2 : θ ≤ 17 / 16) :
    x ^ (-θ) ≤ x ^ (-(7 / 8 : ℝ)) + x ^ (-(17 / 16 : ℝ)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hθ : -θ ≠ 0 := by linarith
    rw [Real.zero_rpow hθ, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), add_zero]
  · rcases le_or_gt 1 x with hx1 | hx1
    · have hle : x ^ (-θ) ≤ x ^ (-(7 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hnn : 0 ≤ x ^ (-(17 / 16 : ℝ)) := Real.rpow_nonneg hx_pos.le _
      linarith
    · have hle : x ^ (-θ) ≤ x ^ (-(17 / 16 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hx1.le (by linarith)
      have hnn : 0 ≤ x ^ (-(7 / 8 : ℝ)) := Real.rpow_nonneg hx_pos.le _
      linarith

private lemma rpow_neg_anti {a b p : ℝ} (ha : 0 < a) (h : a ≤ b) (hp : 0 ≤ p) :
    b ^ (-p) ≤ a ^ (-p) := by
  have hb : 0 < b := lt_of_lt_of_le ha h
  rw [Real.rpow_neg hb.le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha p) (Real.rpow_le_rpow ha.le h hp)

private lemma one_le_const_mul_rpow_neg {x B p : ℝ} (hx : 0 < x) (hle : x ≤ B) (hp : 0 ≤ p) :
    1 ≤ B ^ p * x ^ (-p) := by
  rw [Real.rpow_neg hx.le]
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  rw [← div_eq_mul_inv, one_le_div hxp]
  exact Real.rpow_le_rpow hx.le hle hp

private lemma rpow_neg_sub_le {x B p q : ℝ} (hx : 0 < x) (hle : x ≤ B) (hpq : p ≤ q) :
    x ^ (-p) ≤ B ^ (q - p) * x ^ (-q) := by
  have hexp : -p = (q - p) + (-q) := by ring
  rw [hexp, Real.rpow_add hx]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hx.le hle (by linarith)) (Real.rpow_nonneg hx.le _)

private lemma min_le_rpow_convex {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min a b ≤ a ^ θ * b ^ (1 - θ) := by
  have hm : 0 < min a b := lt_min ha hb
  calc min a b = (min a b) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ = (min a b) ^ (θ + (1 - θ)) := by ring_nf
    _ = (min a b) ^ θ * (min a b) ^ (1 - θ) := Real.rpow_add hm θ (1 - θ)
    _ ≤ a ^ θ * b ^ (1 - θ) :=
      mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) h0)
        (Real.rpow_le_rpow hm.le (min_le_right _ _) (by linarith))
        (by positivity) (by positivity)

/-- Pointwise equivalence of all three Weyl-chamber denominators via the Plücker syzygy
`(u - v) u v = u (u v - d) - v (u v - d) + d (u - v)`. -/
lemma chamberDenom_le_mul_zero (k : Fin 3) (d : ℤ) (u v : ℝ) :
    chamberDenom k d u v ≤ (|(d : ℝ)| + 2) * chamberDenom 0 d u v := by
  have hD0_nn : 0 ≤ chamberDenom 0 d u v := by
    rw [chamberDenom_zero_eq]
    exact mul_nonneg (le_max_of_le_left zero_le_one) (le_max_of_le_left (abs_nonneg _))
  have h1_le : (1 : ℝ) ≤ |(d : ℝ)| + 2 := by linarith [abs_nonneg (d : ℝ)]
  have hbase : max |u - v| (max |u * v - (d : ℝ)| (max (|u - v| * |u|) (|u - v| * |v|))) ≤
      (|(d : ℝ)| + 2) * chamberDenom 0 d u v := by
    have h0 : max |u - v| (max |u * v - (d : ℝ)| (max (|u - v| * |u|) (|u - v| * |v|))) ≤
        chamberDenom 0 d u v := by
      unfold chamberDenom; dsimp only; exact le_max_left _ _
    exact le_trans h0 (le_mul_of_one_le_left hD0_nn h1_le)
  have hphi : |u - v| ≤ chamberDenom 0 d u v := by
    unfold chamberDenom; dsimp only
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hth1 : |v| * |u * v - (d : ℝ)| ≤ chamberDenom 0 d u v := by
    unfold chamberDenom; dsimp only
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hth2 : |u| * |u * v - (d : ℝ)| ≤ chamberDenom 0 d u v := by
    unfold chamberDenom; dsimp only
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hth1_mul : |v| * |u * v - (d : ℝ)| ≤ (|(d : ℝ)| + 2) * chamberDenom 0 d u v :=
    le_trans hth1 (le_mul_of_one_le_left hD0_nn h1_le)
  have hth2_mul : |u| * |u * v - (d : ℝ)| ≤ (|(d : ℝ)| + 2) * chamberDenom 0 d u v :=
    le_trans hth2 (le_mul_of_one_le_left hD0_nn h1_le)
  have hth0 : |u - v| * |u * v| ≤ (|(d : ℝ)| + 2) * chamberDenom 0 d u v := by
    have hsyz : (u - v) * (u * v) =
        u * (u * v - (d : ℝ)) - v * (u * v - (d : ℝ)) + (d : ℝ) * (u - v) := by ring
    calc |u - v| * |u * v| = |(u - v) * (u * v)| := (abs_mul _ _).symm
      _ = |u * (u * v - (d : ℝ)) - v * (u * v - (d : ℝ)) + (d : ℝ) * (u - v)| := by rw [hsyz]
      _ ≤ |u * (u * v - (d : ℝ)) - v * (u * v - (d : ℝ))| + |(d : ℝ) * (u - v)| := abs_add_le _ _
      _ ≤ |u * (u * v - (d : ℝ))| + |v * (u * v - (d : ℝ))| + |(d : ℝ) * (u - v)| := by
          linarith [abs_sub (u * (u * v - (d : ℝ))) (v * (u * v - (d : ℝ)))]
      _ = |u| * |u * v - (d : ℝ)| + |v| * |u * v - (d : ℝ)| + |(d : ℝ)| * |u - v| := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ chamberDenom 0 d u v + chamberDenom 0 d u v + |(d : ℝ)| * chamberDenom 0 d u v := by
          nlinarith [abs_nonneg (d : ℝ)]
      _ = (|(d : ℝ)| + 2) * chamberDenom 0 d u v := by ring
  fin_cases k <;> dsimp only
  · exact le_mul_of_one_le_left hD0_nn h1_le
  · change max (max |u - v| (max |u * v - (d : ℝ)| (max (|u - v| * |u|) (|u - v| * |v|))))
        (max (|u - v| * |u * v|) (|u| * |u * v - (d : ℝ)|)) ≤ _
    exact max_le hbase (max_le hth0 hth2_mul)
  · change max (max |u - v| (max |u * v - (d : ℝ)| (max (|u - v| * |u|) (|u - v| * |v|))))
        (max (|u - v| * |u * v|) (|v| * |u * v - (d : ℝ)|)) ≤ _
    exact max_le hbase (max_le hth0 hth1_mul)

lemma chamberDenom_zero_le_mul (k : Fin 3) (d : ℤ) (u v : ℝ) :
    chamberDenom 0 d u v ≤ (|(d : ℝ)| + 2) * chamberDenom k d u v := by
  have hDk_nn : 0 ≤ chamberDenom k d u v := by
    fin_cases k <;> {
      unfold chamberDenom; dsimp only
      exact le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    }
  have h1_le : (1 : ℝ) ≤ |(d : ℝ)| + 2 := by linarith [abs_nonneg (d : ℝ)]
  fin_cases k <;> dsimp only
  · exact le_mul_of_one_le_left hDk_nn h1_le
  · have hD1_nn : 0 ≤ chamberDenom 1 d u v := hDk_nn
    have hbase : max |u - v| (max |u * v - (d : ℝ)| (max (|u - v| * |u|) (|u - v| * |v|))) ≤
        (|(d : ℝ)| + 2) * chamberDenom 1 d u v := by
      have h0 : max |u - v| (max |u * v - (d : ℝ)| (max (|u - v| * |u|) (|u - v| * |v|))) ≤
          chamberDenom 1 d u v := by
        unfold chamberDenom; dsimp only; exact le_max_left _ _
      exact le_trans h0 (le_mul_of_one_le_left hD1_nn h1_le)
    have hphi : |u - v| ≤ chamberDenom 1 d u v := by
      unfold chamberDenom; dsimp only; exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hth0 : |u - v| * |u * v| ≤ chamberDenom 1 d u v := by
      unfold chamberDenom; dsimp only; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hth2 : |u| * |u * v - (d : ℝ)| ≤ chamberDenom 1 d u v := by
      unfold chamberDenom; dsimp only; exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hth2_mul : |u| * |u * v - (d : ℝ)| ≤ (|(d : ℝ)| + 2) * chamberDenom 1 d u v :=
      le_trans hth2 (le_mul_of_one_le_left hD1_nn h1_le)
    have hth1 : |v| * |u * v - (d : ℝ)| ≤ (|(d : ℝ)| + 2) * chamberDenom 1 d u v := by
      have hsyz : v * (u * v - (d : ℝ)) =
          u * (u * v - (d : ℝ)) - (u - v) * (u * v) + (d : ℝ) * (u - v) := by ring
      calc |v| * |u * v - (d : ℝ)| = |v * (u * v - (d : ℝ))| := (abs_mul _ _).symm
        _ = |u * (u * v - (d : ℝ)) - (u - v) * (u * v) + (d : ℝ) * (u - v)| := by rw [hsyz]
        _ ≤ |u * (u * v - (d : ℝ)) - (u - v) * (u * v)| + |(d : ℝ) * (u - v)| := abs_add_le _ _
        _ ≤ |u * (u * v - (d : ℝ))| + |(u - v) * (u * v)| + |(d : ℝ) * (u - v)| := by
            linarith [abs_sub (u * (u * v - (d : ℝ))) ((u - v) * (u * v))]
        _ = |u| * |u * v - (d : ℝ)| + |u - v| * |u * v| + |(d : ℝ)| * |u - v| := by
            rw [abs_mul u (u * v - (d : ℝ)), abs_mul (u - v) (u * v), abs_mul (d : ℝ) (u - v)]
        _ ≤ (|(d : ℝ)| + 2) * chamberDenom 1 d u v := by
            nlinarith [abs_nonneg (d : ℝ)]
    change max (max |u - v| (max |u * v - (d : ℝ)| (max (|u - v| * |u|) (|u - v| * |v|))))
        (max (|v| * |u * v - (d : ℝ)|) (|u| * |u * v - (d : ℝ)|)) ≤ _
    exact max_le hbase (max_le hth1 hth2_mul)
  · have hD2_nn : 0 ≤ chamberDenom 2 d u v := hDk_nn
    have hbase : max |u - v| (max |u * v - (d : ℝ)| (max (|u - v| * |u|) (|u - v| * |v|))) ≤
        (|(d : ℝ)| + 2) * chamberDenom 2 d u v := by
      have h0 : max |u - v| (max |u * v - (d : ℝ)| (max (|u - v| * |u|) (|u - v| * |v|))) ≤
          chamberDenom 2 d u v := by
        unfold chamberDenom; dsimp only; exact le_max_left _ _
      exact le_trans h0 (le_mul_of_one_le_left hD2_nn h1_le)
    have hphi : |u - v| ≤ chamberDenom 2 d u v := by
      unfold chamberDenom; dsimp only; exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hth0 : |u - v| * |u * v| ≤ chamberDenom 2 d u v := by
      unfold chamberDenom; dsimp only; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hth1 : |v| * |u * v - (d : ℝ)| ≤ chamberDenom 2 d u v := by
      unfold chamberDenom; dsimp only; exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hth1_mul : |v| * |u * v - (d : ℝ)| ≤ (|(d : ℝ)| + 2) * chamberDenom 2 d u v :=
      le_trans hth1 (le_mul_of_one_le_left hD2_nn h1_le)
    have hth2 : |u| * |u * v - (d : ℝ)| ≤ (|(d : ℝ)| + 2) * chamberDenom 2 d u v := by
      have hsyz : u * (u * v - (d : ℝ)) =
          (u - v) * (u * v) + v * (u * v - (d : ℝ)) - (d : ℝ) * (u - v) := by ring
      calc |u| * |u * v - (d : ℝ)| = |u * (u * v - (d : ℝ))| := (abs_mul _ _).symm
        _ = |(u - v) * (u * v) + v * (u * v - (d : ℝ)) - (d : ℝ) * (u - v)| := by rw [hsyz]
        _ ≤ |(u - v) * (u * v) + v * (u * v - (d : ℝ))| + |(d : ℝ) * (u - v)| := abs_sub _ _
        _ ≤ |(u - v) * (u * v)| + |v * (u * v - (d : ℝ))| + |(d : ℝ) * (u - v)| := by
            linarith [abs_add_le ((u - v) * (u * v)) (v * (u * v - (d : ℝ)))]
        _ = |u - v| * |u * v| + |v| * |u * v - (d : ℝ)| + |(d : ℝ)| * |u - v| := by
            rw [abs_mul (u - v) (u * v), abs_mul v (u * v - (d : ℝ)), abs_mul (d : ℝ) (u - v)]
        _ ≤ (|(d : ℝ)| + 2) * chamberDenom 2 d u v := by
            nlinarith [abs_nonneg (d : ℝ)]
    change max (max |u - v| (max |u * v - (d : ℝ)| (max (|u - v| * |u|) (|u - v| * |v|))))
        (max (|v| * |u * v - (d : ℝ)|) (|u| * |u * v - (d : ℝ)|)) ≤ _
    exact max_le hbase (max_le hth1_mul hth2)

private lemma integrable_abs_sub_rpow_Icc {p : ℝ} (hp : -1 < p) (a M : ℝ) (hM : 0 < M) :
    Integrable ((Icc (-M) M).indicator fun x : ℝ => |x - a| ^ p) := by
  rw [integrable_indicator_iff measurableSet_Icc]
  have hsub : Icc (-M) M ⊆ Ioo (a - (M + |a| + 1)) (a + (M + |a| + 1)) := by
    intro x hx
    rw [mem_Icc] at hx; rw [mem_Ioo]
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]; constructor <;> linarith
    · rw [abs_of_neg ha]; constructor <;> linarith
  refine IntegrableOn.mono_set ?_ hsub
  set L : ℝ := M + |a| + 1
  have hL : 0 < L := by positivity
  have hpos : IntegrableOn (fun t : ℝ => t ^ p) (Ioo 0 L) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hL).mpr hp
  have hneg : IntegrableOn (fun t : ℝ => (-t) ^ p) (Ioo (-L) 0) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun t : ℝ => t ^ p) measurableEmbedding_neg (s := Ioo 0 L)
    have hpre : Neg.neg ⁻¹' Ioo (0 : ℝ) L = Ioo (-L) 0 := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> (intro h; constructor <;> linarith)
    rw [hpre] at hcomp
    exact hcomp.mpr hpos
  have hae_union : (Ioo (-L) 0 ∪ Ioo 0 L : Set ℝ) =ᵐ[volume] Ioo (-L) L := by
    have hcompl : (Ioo (-L) L \ (Ioo (-L) 0 ∪ Ioo 0 L) : Set ℝ) = {0} := by
      ext t
      simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, mem_singleton_iff]
      constructor
      · rintro ⟨⟨ht1, ht2⟩, hleft, hright⟩
        by_contra hne
        rcases lt_trichotomy t 0 with hlt | rfl | hgt
        · exact hleft ⟨ht1, hlt⟩
        · exact hne rfl
        · exact hright ⟨hgt, ht2⟩
      · rintro rfl
        exact ⟨⟨by linarith, hL⟩, fun h => lt_irrefl 0 h.2, fun h => lt_irrefl 0 h.1⟩
    change ∀ᵐ t ∂volume, (t ∈ Ioo (-L) 0 ∪ Ioo 0 L) = (t ∈ Ioo (-L) L)
    rw [ae_iff]
    have hsub0 : {t : ℝ | ¬ ((t ∈ Ioo (-L) 0 ∪ Ioo 0 L) = (t ∈ Ioo (-L) L))} ⊆ {0} := by
      intro t ht; rw [← hcompl]
      have ht' : ¬ ((t ∈ Ioo (-L) 0 ∪ Ioo 0 L) ↔ (t ∈ Ioo (-L) L)) := by
        change ¬ ((t ∈ Ioo (-L) 0 ∪ Ioo 0 L) = (t ∈ Ioo (-L) L)) at ht
        rwa [eq_iff_iff] at ht
      by_cases h1 : t ∈ Ioo (-L) 0 ∪ Ioo 0 L
      · exfalso
        have h2 : t ∈ Ioo (-L) L := by
          rcases h1 with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩ <;> exact ⟨by linarith, by linarith⟩
        exact ht' ⟨fun _ => h2, fun _ => h1⟩
      · have h2 : t ∈ Ioo (-L) L := by tauto
        exact ⟨h2, h1⟩
    exact measure_mono_null hsub0 (measure_singleton 0)
  have habs_center : IntegrableOn (fun t : ℝ => |t| ^ p) (Ioo (-L) L) := by
    rw [← integrableOn_congr_set_ae hae_union, integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine hneg.congr_fun (fun t ht => ?_) measurableSet_Ioo
      rw [abs_of_neg ht.2]
    · refine hpos.congr_fun (fun t ht => ?_) measurableSet_Ioo
      rw [abs_of_pos ht.1]
  have hshift :=
    (measurePreserving_add_right (volume : Measure ℝ) (-a)).integrableOn_comp_preimage
      (f := fun t : ℝ => |t| ^ p) (measurableEmbedding_addRight (-a)) (s := Ioo (-L) L)
  have hpre_shift : (fun x : ℝ => x + -a) ⁻¹' Ioo (-L) L = Ioo (a - L) (a + L) := by
    ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> (intro h; constructor <;> linarith)
  rw [hpre_shift] at hshift
  simpa only [Function.comp_def, ← sub_eq_add_neg] using hshift.mpr habs_center

private lemma integrable_abs_rpow_compl_Icc {p c : ℝ} (hp : p < -1) (hc : 0 < c) :
    Integrable ((Icc (-c) c)ᶜ.indicator fun x : ℝ => |x| ^ p) := by
  rw [integrable_indicator_iff measurableSet_Icc.compl]
  have heq_set : (Icc (-c) c)ᶜ = Iio (-c) ∪ Ioi c := by
    ext x; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  rw [heq_set, integrableOn_union]
  have hpos : IntegrableOn (fun x : ℝ => x ^ p) (Ioi c) := integrableOn_Ioi_rpow_of_lt hp hc
  refine ⟨?_, ?_⟩
  · have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun x : ℝ => x ^ p) measurableEmbedding_neg (s := Ioi c)
    have hpre : Neg.neg ⁻¹' Ioi c = Iio (-c) := by
      ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> (intro h; linarith)
    rw [hpre] at hcomp
    refine (hcomp.mpr hpos).congr_fun (fun x hx => ?_) measurableSet_Iio
    dsimp only [Function.comp_apply]
    rw [abs_of_neg (lt_trans hx (neg_lt_zero.mpr hc))]
  · refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos (lt_trans hc hx)]

private lemma measurable_chamberDenom (k : Fin 3) (d : ℤ) :
    Measurable fun p : ℝ × ℝ => chamberDenom k d p.1 p.2 := by
  have hphi : Measurable fun p : ℝ × ℝ => |p.1 - p.2| := abs_meas (measurable_fst.sub measurable_snd)
  have hpsi0 : Measurable fun p : ℝ × ℝ => |p.1 * p.2 - (d : ℝ)| :=
    abs_meas ((measurable_fst.mul measurable_snd).sub (measurable_const : Measurable fun _ : ℝ × ℝ => (d : ℝ)))
  have hpsi1 := hphi.mul (abs_meas measurable_fst)
  have hpsi2 := hphi.mul (abs_meas measurable_snd)
  have hth0 := hphi.mul (abs_meas (measurable_fst.mul measurable_snd))
  have hth1 := (abs_meas measurable_snd).mul hpsi0
  have hth2 := (abs_meas measurable_fst).mul hpsi0
  have hbase := hphi.max (hpsi0.max (hpsi1.max hpsi2))
  fin_cases k
  · exact hbase.max (hth1.max hth2)
  · exact hbase.max (hth0.max hth2)
  · exact hbase.max (hth0.max hth1)

private lemma measurable_chamberIntegrand (k : Fin 3) (d : ℤ) :
    Measurable (chamberIntegrand k d) :=
  (measurable_chamberDenom k d).inv

private lemma measurable_tauIntegrand (d : ℤ) : Measurable (tauIntegrand d) := by
  rw [← chamberIntegrand_zero_eq]
  exact measurable_chamberIntegrand 0 d

private lemma measurable_sliverMajorant (d : ℤ) : Measurable (sliverMajorant d) := by
  unfold sliverMajorant
  have h1 : Measurable fun p : ℝ × ℝ => 1 + |p.1 - p.2| ^ (-(1 / 8 : ℝ)) :=
    measurable_const.add ((abs_meas (measurable_fst.sub measurable_snd)).pow_const _)
  have h2 : Measurable fun p : ℝ × ℝ => 1 + |p.2 ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) :=
    measurable_const.add ((abs_meas ((measurable_snd.pow_const 2).sub (measurable_const : Measurable fun _ : ℝ × ℝ => (d : ℝ)))).pow_const _)
  have hD := measurable_chamberDenom 0 d
  exact (h1.mul h2).mul ((hD.pow_const _).add (hD.pow_const _))

private lemma abs_sq_sub_rpow_neg_le {d : ℤ} (hd : d ≠ 0) {q : ℝ} (hq : 0 ≤ q) (v : ℝ) :
    |v ^ 2 - (d : ℝ)| ^ (-q) ≤
      1 + |v - Real.sqrt (max 0 (d : ℝ))| ^ (-q) +
        |v - (-Real.sqrt (max 0 (d : ℝ)))| ^ (-q) := by
  set s : ℝ := Real.sqrt (max 0 (d : ℝ))
  have hnn1 : 0 ≤ |v - s| ^ (-q) := Real.rpow_nonneg (abs_nonneg _) _
  have hnn2 : 0 ≤ |v - (-s)| ^ (-q) := Real.rpow_nonneg (abs_nonneg _) _
  by_cases hv0 : v ^ 2 - (d : ℝ) = 0
  · rw [hv0, abs_zero]
    rcases eq_or_lt_of_le hq with rfl | hq_pos
    · norm_num
    · rw [Real.zero_rpow (by linarith : -q ≠ 0)]; linarith
  · have hd_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := one_le_abs_cast_of_ne_zero hd
    rcases lt_trichotomy (d : ℝ) 0 with hd_neg | hd_zero | hd_pos
    · have hge1 : 1 ≤ |v ^ 2 - (d : ℝ)| := by
        rw [abs_of_neg hd_neg] at hd_ge1
        have : 1 ≤ v ^ 2 - (d : ℝ) := by nlinarith [sq_nonneg v]
        exact le_trans this (le_abs_self _)
      have hle1 : |v ^ 2 - (d : ℝ)| ^ (-q) ≤ 1 := by
        calc |v ^ 2 - (d : ℝ)| ^ (-q) ≤ |v ^ 2 - (d : ℝ)| ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
          _ = 1 := Real.rpow_zero _
      linarith
    · exact (Int.cast_ne_zero.mpr hd hd_zero).elim
    · have hs_sq : s ^ 2 = (d : ℝ) := by
        dsimp [s]; rw [max_eq_right hd_pos.le, Real.sq_sqrt hd_pos.le]
      have hs_ge1 : 1 ≤ s := by
        rw [abs_of_pos hd_pos] at hd_ge1
        dsimp [s]; rw [max_eq_right hd_pos.le]
        exact Real.one_le_sqrt.mpr hd_ge1
      have hfac : |v ^ 2 - (d : ℝ)| = |v - s| * |v - (-s)| := by
        rw [← hs_sq, ← abs_mul]; congr 1; ring
      have habs_pos : 0 < |v ^ 2 - (d : ℝ)| := abs_pos.mpr hv0
      rcases le_or_gt 0 v with hv_sgn | hv_sgn
      · have hplus_ge1 : 1 ≤ |v - (-s)| := by
          rw [sub_neg_eq_add, abs_of_pos (by linarith)]
          linarith
        have hvs_pos : 0 < |v - s| := by
          by_contra h
          have h0 : |v - s| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg _)
          rw [hfac, h0, zero_mul] at habs_pos
          exact lt_irrefl 0 habs_pos
        have hge : |v - s| ≤ |v ^ 2 - (d : ℝ)| := by
          rw [hfac]; exact le_mul_of_one_le_right hvs_pos.le hplus_ge1
        have hle := rpow_neg_anti hvs_pos hge hq
        linarith
      · have hminus_ge1 : 1 ≤ |v - s| := by
          rw [abs_of_neg (by linarith)]
          linarith
        have hvs_pos : 0 < |v - (-s)| := by
          by_contra h
          have h0 : |v - (-s)| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg _)
          rw [hfac, h0, mul_zero] at habs_pos
          exact lt_irrefl 0 habs_pos
        have hge : |v - (-s)| ≤ |v ^ 2 - (d : ℝ)| := by
          rw [hfac]; exact le_mul_of_one_le_left hvs_pos.le hminus_ge1
        have hle := rpow_neg_anti hvs_pos hge hq
        linarith

private lemma volume_roots_sq_eq_zero (d : ℤ) :
    (volume : Measure ℝ) {v : ℝ | v ^ 2 - (d : ℝ) = 0} = 0 := by
  let s : ℝ := Real.sqrt (max 0 (d : ℝ))
  have hsub : {v : ℝ | v ^ 2 - (d : ℝ) = 0} ⊆ ({s} ∪ {-s} : Set ℝ) := by
    intro v hv
    have hvd : v ^ 2 = (d : ℝ) := sub_eq_zero.mp hv
    have hd_nn : 0 ≤ (d : ℝ) := by rw [← hvd]; exact sq_nonneg v
    have hs_sq : s ^ 2 = (d : ℝ) := by
      dsimp [s]; rw [max_eq_right hd_nn, Real.sq_sqrt hd_nn]
    have hdiff : (v - s) * (v + s) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact Or.inl (mem_singleton_iff.mpr (sub_eq_zero.mp h1))
    · exact Or.inr (mem_singleton_iff.mpr (by linarith))
  exact measure_mono_null hsub (measure_union_null (measure_singleton s) (measure_singleton (-s)))

private lemma volume_diag_union_roots_zero (d : ℤ) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2 ∨ p.2 ^ 2 - (d : ℝ) = 0} = 0 := by
  have hN1 : (volume : Measure (ℝ × ℝ)) ((univ : Set ℝ) ×ˢ {v : ℝ | v ^ 2 - (d : ℝ) = 0}) = 0 := by
    change (volume.prod volume) ((univ : Set ℝ) ×ˢ {v : ℝ | v ^ 2 - (d : ℝ) = 0}) = 0
    rw [Measure.prod_prod, volume_roots_sq_eq_zero d, mul_zero]
  have hN2_img : (volume : Measure (ℝ × ℝ)) ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0 := by
    change (volume.prod volume) ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0
    rw [Measure.prod_prod, measure_singleton (0 : ℝ), mul_zero]
  have hN2 : (volume : Measure (ℝ × ℝ)) (shearEquiv ⁻¹' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))) = 0 := by
    rw [measurePreserving_shearEquiv.measure_preimage
      ((MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet)]
    exact hN2_img
  have hsub : {p : ℝ × ℝ | p.1 = p.2 ∨ p.2 ^ 2 - (d : ℝ) = 0} ⊆
      shearEquiv ⁻¹' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ∪
        ((univ : Set ℝ) ×ˢ {v : ℝ | v ^ 2 - (d : ℝ) = 0}) := by
    rintro ⟨u, v⟩ (huv | hv)
    · left
      change (v, -v + u) ∈ (univ : Set ℝ) ×ˢ ({0} : Set ℝ)
      refine ⟨trivial, ?_⟩
      dsimp only at huv
      rw [mem_singleton_iff]
      linarith
    · right
      exact ⟨trivial, hv⟩
  exact measure_mono_null hsub (measure_union_null hN2 hN1)

set_option maxHeartbeats 800000 in
/-- `sliverMajorant d` is Lebesgue-integrable on `ℝ × ℝ` for every `d ≠ 0`. -/
theorem integrable_sliverMajorant {d : ℤ} (hd : d ≠ 0) :
    Integrable (sliverMajorant d) := by
  set R : ℝ := 2 * (|(d : ℝ)| + 1)
  have hd_abs_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := one_le_abs_cast_of_ne_zero hd
  have hR_ge4 : 4 ≤ R := by dsimp [R]; linarith
  have hR_pos : 0 < R := by linarith
  let s : ℝ := Real.sqrt (max 0 (d : ℝ))
  let p_box : ℝ × ℝ → ℝ := fun p =>
    if p.1 ∈ Icc (-(2 * R)) (2 * R) ∧ p.2 ∈ Icc (-R) R then sliverMajorant d p else 0
  let p_strip : ℝ × ℝ → ℝ := fun p =>
    if p.1 ∈ (Icc (-(2 * R)) (2 * R))ᶜ ∧ p.2 ∈ Icc (-R) R then sliverMajorant d p else 0
  let p_diag : ℝ × ℝ → ℝ := fun p =>
    if p.2 ∈ (Icc (-R) R)ᶜ ∧ (-p.2 + p.1) ∈ Icc (-1 : ℝ) 1 then sliverMajorant d p else 0
  let p_far : ℝ × ℝ → ℝ := fun p =>
    if p.2 ∈ (Icc (-R) R)ᶜ ∧ (-p.2 + p.1) ∈ (Icc (-1 : ℝ) 1)ᶜ then sliverMajorant d p else 0
  have hsplit : sliverMajorant d = fun p => ((p_box p + p_strip p) + p_diag p) + p_far p := by
    ext ⟨u, v⟩
    dsimp [p_box, p_strip, p_diag, p_far]
    by_cases hv : v ∈ Icc (-R) R
    · have hv_not : v ∉ (Icc (-R) R)ᶜ := fun h => h hv
      by_cases hu : u ∈ Icc (-(2 * R)) (2 * R)
      · have hu_not : u ∉ (Icc (-(2 * R)) (2 * R))ᶜ := fun h => h hu
        simp [hv, hv_not, hu, hu_not]
      · have hu_c : u ∈ (Icc (-(2 * R)) (2 * R))ᶜ := hu
        simp [hv, hv_not, hu, hu_c]
    · have hv_c : v ∈ (Icc (-R) R)ᶜ := hv
      by_cases hw : (-v + u) ∈ Icc (-1 : ℝ) 1
      · have hw_not : (-v + u) ∉ (Icc (-1 : ℝ) 1)ᶜ := fun h => h hw
        simp [hv, hv_c, hw, hw_not]
      · have hw_c : (-v + u) ∈ (Icc (-1 : ℝ) 1)ᶜ := hw
        simp [hv, hv_c, hw, hw_c]
  -- Piece 1: p_box
  have hint_box : Integrable p_box := by
    set C_box : ℝ :=
      ((3 * R) ^ (1 / 8 : ℝ) + 1) * ((2 * R ^ 2) ^ (1 / 8 : ℝ) + 1) *
        ((6 * R ^ 3) ^ (3 / 16 : ℝ) + 1) * (R + 1) ^ (17 / 32 : ℝ)
    let gu : ℝ → ℝ := (Icc (-(3 * R)) (3 * R)).indicator fun w => |w| ^ (-(21 / 32 : ℝ))
    let gv : ℝ → ℝ := (Icc (-R) R).indicator fun v =>
      C_box * (1 + |v - s| ^ (-(21 / 32 : ℝ)) + |v - (-s)| ^ (-(21 / 32 : ℝ)))
    have hgu : Integrable gu := by
      simpa [sub_zero] using
        integrable_abs_sub_rpow_Icc (p := -(21 / 32 : ℝ)) (by norm_num) 0 (3 * R) (by positivity)
    have hgv : Integrable gv := by
      have h1 : Integrable ((Icc (-R) R).indicator fun _ : ℝ => (1 : ℝ)) := by
        rw [integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      have h2 := integrable_abs_sub_rpow_Icc (p := -(21 / 32 : ℝ)) (by norm_num) s R hR_pos
      have h3 := integrable_abs_sub_rpow_Icc (p := -(21 / 32 : ℝ)) (by norm_num) (-s) R hR_pos
      refine (((h1.add h2).add h3).const_mul C_box).congr (ae_of_all _ fun v => ?_)
      dsimp [gv]
      by_cases hv : v ∈ Icc (-R) R <;> simp [hv, add_assoc]
    have hprod_gv_gu : Integrable (fun q : ℝ × ℝ => gv q.1 * gu q.2) := hgv.smul_prod hgu
    have hcomp : Integrable (fun p : ℝ × ℝ => gv p.2 * gu (-p.2 + p.1)) :=
      (measurePreserving_shearEquiv.integrable_comp_emb shearEquiv.measurableEmbedding).mpr
        hprod_gv_gu
    have hm : Measurable p_box :=
      Measurable.ite
        ((measurableSet_Icc.preimage measurable_fst).inter
          (measurableSet_Icc.preimage measurable_snd))
        (measurable_sliverMajorant d) measurable_const
    have hae_nonnull : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 ∧ p.2 ^ 2 - (d : ℝ) ≠ 0 := by
      rw [ae_iff]
      have hsub : {p : ℝ × ℝ | ¬ (p.1 ≠ p.2 ∧ p.2 ^ 2 - (d : ℝ) ≠ 0)} ⊆
          {p : ℝ × ℝ | p.1 = p.2 ∨ p.2 ^ 2 - (d : ℝ) = 0} := by
        rintro ⟨u, v⟩ h
        change ¬ (u ≠ v ∧ v ^ 2 - (d : ℝ) ≠ 0) at h
        by_cases h1 : u = v
        · exact Or.inl h1
        · exact Or.inr (by tauto)
      exact measure_mono_null hsub (volume_diag_union_roots_zero d)
    refine hcomp.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hae_nonnull] with ⟨u, v⟩ ⟨huv, hv_sq⟩
    have hnn : 0 ≤ p_box (u, v) := by
      dsimp [p_box]; split_ifs; exact sliverMajorant_nonneg d (u, v); exact le_rfl
    rw [Real.norm_of_nonneg hnn]
    dsimp [p_box]
    split_ifs with hbox
    · rcases hbox with ⟨hu_in, hv_in⟩
      have hu_abs : |u| ≤ 2 * R := abs_le.mpr hu_in
      have hv_abs : |v| ≤ R := abs_le.mpr hv_in
      have hw_in : -v + u ∈ Icc (-(3 * R)) (3 * R) := by
        rw [mem_Icc] at hu_in hv_in ⊢; constructor <;> linarith
      have huv_pos : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr huv)
      have hvsq_pos : 0 < |v ^ 2 - (d : ℝ)| := abs_pos.mpr hv_sq
      have huv_le : |u - v| ≤ 3 * R := by
        calc |u - v| ≤ |u| + |v| := abs_sub u v
          _ ≤ 3 * R := by linarith
      have hvsq_le : |v ^ 2 - (d : ℝ)| ≤ 2 * R ^ 2 := by
        have hd_le_R : |(d : ℝ)| ≤ R ^ 2 := by
          have : |(d : ℝ)| ≤ R := by dsimp [R]; linarith
          nlinarith
        calc |v ^ 2 - (d : ℝ)| ≤ |v ^ 2| + |(d : ℝ)| := abs_sub _ _
          _ = |v| ^ 2 + |(d : ℝ)| := by rw [abs_pow]
          _ ≤ R ^ 2 + R ^ 2 := by nlinarith [abs_nonneg v]
          _ = 2 * R ^ 2 := by ring
      set D0 : ℝ := chamberDenom 0 d u v
      set M : ℝ := max |u * v - (d : ℝ)| |u - v|
      have hM_pos : 0 < M := lt_of_lt_of_le huv_pos (le_max_right _ _)
      have hM_le_D0 : M ≤ D0 := by
        dsimp [D0]; rw [chamberDenom_zero_eq]
        exact le_mul_of_one_le_left hM_pos.le (le_max_left _ _)
      have hD0_pos : 0 < D0 := lt_of_lt_of_le hM_pos hM_le_D0
      have hD0_le : D0 ≤ 6 * R ^ 3 := by
        dsimp [D0]; rw [chamberDenom_zero_eq]
        have hm1 : max (1 : ℝ) (max |u| |v|) ≤ 2 * R :=
          max_le (by linarith) (max_le hu_abs (by linarith))
        have hm2 : max |u * v - (d : ℝ)| |u - v| ≤ 3 * R ^ 2 := by
          refine max_le ?_ (by nlinarith)
          calc |u * v - (d : ℝ)| ≤ |u * v| + |(d : ℝ)| := abs_sub _ _
            _ = |u| * |v| + |(d : ℝ)| := by rw [abs_mul]
            _ ≤ (2 * R) * R + R := by
                have : |(d : ℝ)| ≤ R := by dsimp [R]; linarith
                nlinarith [abs_nonneg u, abs_nonneg v]
            _ ≤ 3 * R ^ 2 := by nlinarith
        calc max (1 : ℝ) (max |u| |v|) * max |u * v - (d : ℝ)| |u - v|
            ≤ (2 * R) * (3 * R ^ 2) := mul_le_mul hm1 hm2 (by positivity) (by positivity)
          _ = 6 * R ^ 3 := by ring
      have hprod_bound : (R + 1)⁻¹ * (|v ^ 2 - (d : ℝ)| * |u - v|) ≤ D0 ^ 2 := by
        have hv2_eq : v ^ 2 - (d : ℝ) = v * (v - u) + (u * v - (d : ℝ)) := by ring
        have hv2_le : |v ^ 2 - (d : ℝ)| ≤ (R + 1) * M := by
          rw [hv2_eq]
          calc |v * (v - u) + (u * v - (d : ℝ))|
              ≤ |v * (v - u)| + |u * v - (d : ℝ)| := abs_add_le _ _
            _ = |v| * |u - v| + |u * v - (d : ℝ)| := by rw [abs_mul, abs_sub_comm]
            _ ≤ R * M + 1 * M := by
                have h1 : |u - v| ≤ M := le_max_right _ _
                have h2 : |u * v - (d : ℝ)| ≤ M := le_max_left _ _
                nlinarith [abs_nonneg v]
            _ = (R + 1) * M := by ring
        have h1 : |v ^ 2 - (d : ℝ)| * |u - v| ≤ (R + 1) * D0 ^ 2 := by
          calc |v ^ 2 - (d : ℝ)| * |u - v|
              ≤ ((R + 1) * M) * M :=
                mul_le_mul hv2_le (le_max_right _ _) huv_pos.le (by positivity)
            _ = (R + 1) * M ^ 2 := by ring
            _ ≤ (R + 1) * D0 ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM_pos.le hM_le_D0 2) (by positivity)
        have hR1_pos : 0 < (R + 1)⁻¹ := by positivity
        calc (R + 1)⁻¹ * (|v ^ 2 - (d : ℝ)| * |u - v|)
            ≤ (R + 1)⁻¹ * ((R + 1) * D0 ^ 2) := mul_le_mul_of_nonneg_left h1 hR1_pos.le
          _ = D0 ^ 2 := inv_mul_cancel_left₀ (by positivity) _
      have hD0_17 : D0 ^ (-(17 / 16 : ℝ)) ≤
          (R + 1) ^ (17 / 32 : ℝ) *
            (|v ^ 2 - (d : ℝ)| ^ (-(17 / 32 : ℝ)) * |u - v| ^ (-(17 / 32 : ℝ))) := by
        have hbase_pos : 0 < (R + 1)⁻¹ * (|v ^ 2 - (d : ℝ)| * |u - v|) := by positivity
        have hr := rpow_neg_anti hbase_pos hprod_bound (p := (17 / 32 : ℝ)) (by norm_num)
        have hD2 : (D0 ^ 2) ^ (-(17 / 32 : ℝ)) = D0 ^ (-(17 / 16 : ℝ)) := by
          rw [← Real.rpow_natCast D0 2, ← Real.rpow_mul hD0_pos.le]
          norm_num
        rw [hD2] at hr
        have hrhs : ((R + 1)⁻¹ * (|v ^ 2 - (d : ℝ)| * |u - v|)) ^ (-(17 / 32 : ℝ)) =
            (R + 1) ^ (17 / 32 : ℝ) *
              (|v ^ 2 - (d : ℝ)| ^ (-(17 / 32 : ℝ)) * |u - v| ^ (-(17 / 32 : ℝ))) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hvsq_pos.le huv_pos.le,
            Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
        rwa [hrhs] at hr
      have hfac1 : 1 + |u - v| ^ (-(1 / 8 : ℝ)) ≤
          ((3 * R) ^ (1 / 8 : ℝ) + 1) * |u - v| ^ (-(1 / 8 : ℝ)) := by
        have := one_le_const_mul_rpow_neg huv_pos huv_le (p := (1 / 8 : ℝ)) (by norm_num)
        linarith
      have hfac2 : 1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) ≤
          ((2 * R ^ 2) ^ (1 / 8 : ℝ) + 1) * |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) := by
        have := one_le_const_mul_rpow_neg hvsq_pos hvsq_le (p := (1 / 8 : ℝ)) (by norm_num)
        linarith
      have hfac3 : D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)) ≤
          ((6 * R ^ 3) ^ (3 / 16 : ℝ) + 1) * D0 ^ (-(17 / 16 : ℝ)) := by
        have hsub := rpow_neg_sub_le hD0_pos hD0_le (p := (7 / 8 : ℝ)) (q := (17 / 16 : ℝ))
          (by norm_num)
        have hexp : (17 / 16 : ℝ) - 7 / 8 = 3 / 16 := by norm_num
        rw [hexp] at hsub
        linarith
      have hcomb_u : |u - v| ^ (-(1 / 8 : ℝ)) * |u - v| ^ (-(17 / 32 : ℝ)) =
          |u - v| ^ (-(21 / 32 : ℝ)) := by
        rw [← Real.rpow_add huv_pos]; norm_num
      have hcomb_v : |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) * |v ^ 2 - (d : ℝ)| ^ (-(17 / 32 : ℝ)) =
          |v ^ 2 - (d : ℝ)| ^ (-(21 / 32 : ℝ)) := by
        rw [← Real.rpow_add hvsq_pos]; norm_num
      have hmaj : sliverMajorant d (u, v) ≤
          C_box * |v ^ 2 - (d : ℝ)| ^ (-(21 / 32 : ℝ)) * |u - v| ^ (-(21 / 32 : ℝ)) := by
        unfold sliverMajorant
        dsimp only
        have h12 := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
        have h34 := le_trans hfac3
          (mul_le_mul_of_nonneg_left hD0_17 (by positivity))
        have hall := mul_le_mul h12 h34 (by positivity) (by positivity)
        calc (1 + |u - v| ^ (-(1 / 8 : ℝ))) * (1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
                (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)))
            ≤ (((3 * R) ^ (1 / 8 : ℝ) + 1) * |u - v| ^ (-(1 / 8 : ℝ)) *
                (((2 * R ^ 2) ^ (1 / 8 : ℝ) + 1) * |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)))) *
                (((6 * R ^ 3) ^ (3 / 16 : ℝ) + 1) *
                  ((R + 1) ^ (17 / 32 : ℝ) *
                    (|v ^ 2 - (d : ℝ)| ^ (-(17 / 32 : ℝ)) * |u - v| ^ (-(17 / 32 : ℝ))))) := hall
          _ = C_box * (|v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) * |v ^ 2 - (d : ℝ)| ^ (-(17 / 32 : ℝ))) *
                (|u - v| ^ (-(1 / 8 : ℝ)) * |u - v| ^ (-(17 / 32 : ℝ))) := by
              dsimp [C_box]; ring
          _ = C_box * |v ^ 2 - (d : ℝ)| ^ (-(21 / 32 : ℝ)) * |u - v| ^ (-(21 / 32 : ℝ)) := by
              rw [hcomb_v, hcomb_u]
      have hv_split := abs_sq_sub_rpow_neg_le hd (q := (21 / 32 : ℝ)) (by norm_num) v
      have hgv_eq : gv v =
          C_box * (1 + |v - s| ^ (-(21 / 32 : ℝ)) + |v - (-s)| ^ (-(21 / 32 : ℝ))) := by
        simp [gv, hv_in]
      have hgu_eq : gu (-v + u) = |u - v| ^ (-(21 / 32 : ℝ)) := by
        have habs_eq : |-v + u| = |u - v| := by congr 1; ring
        simp [gu, hw_in, habs_eq]
      rw [hgv_eq, hgu_eq]
      refine le_trans hmaj ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv_split (by positivity)) (by positivity)
    · exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
        (Set.indicator_nonneg (fun _ _ => by positivity) _)
  -- Piece 2: p_strip (|u| > 2R, |v| ≤ R)
  have hint_strip : Integrable p_strip := by
    let gu : ℝ → ℝ := (Icc (-(2 * R)) (2 * R))ᶜ.indicator fun u => 8 * |u| ^ (-(7 / 4 : ℝ))
    let gv : ℝ → ℝ := (Icc (-R) R).indicator fun v =>
      2 + |v - s| ^ (-(1 / 8 : ℝ)) + |v - (-s)| ^ (-(1 / 8 : ℝ))
    have hgu : Integrable gu := by
      refine ((integrable_abs_rpow_compl_Icc (p := -(7 / 4 : ℝ)) (by norm_num)
        (by positivity : 0 < 2 * R)).const_mul 8).congr (ae_of_all _ fun u => ?_)
      dsimp [gu]; by_cases hu : u ∈ (Icc (-(2 * R)) (2 * R))ᶜ <;> simp [hu]
    have hgv : Integrable gv := by
      have h1 : Integrable ((Icc (-R) R).indicator fun _ : ℝ => (2 : ℝ)) := by
        rw [integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      have h2 := integrable_abs_sub_rpow_Icc (p := -(1 / 8 : ℝ)) (by norm_num) s R hR_pos
      have h3 := integrable_abs_sub_rpow_Icc (p := -(1 / 8 : ℝ)) (by norm_num) (-s) R hR_pos
      refine ((h1.add h2).add h3).congr (ae_of_all _ fun v => ?_)
      dsimp [gv]; by_cases hv : v ∈ Icc (-R) R <;> simp [hv, add_assoc]
    have hm : Measurable p_strip :=
      Measurable.ite
        ((measurableSet_Icc.compl.preimage measurable_fst).inter
          (measurableSet_Icc.preimage measurable_snd))
        (measurable_sliverMajorant d) measurable_const
    have hprod_gu_gv : Integrable (fun p : ℝ × ℝ => gu p.1 * gv p.2) := hgu.smul_prod hgv
    refine hprod_gu_gv.mono' hm.aestronglyMeasurable (ae_of_all _ fun ⟨u, v⟩ => ?_)
    have hnn : 0 ≤ p_strip (u, v) := by
      dsimp [p_strip]; split_ifs; exact sliverMajorant_nonneg d (u, v); exact le_rfl
    rw [Real.norm_of_nonneg hnn]
    dsimp [p_strip]
    split_ifs with hst
    · rcases hst with ⟨hu_out, hv_in⟩
      have hv_abs : |v| ≤ R := abs_le.mpr hv_in
      have hu_gt : 2 * R < |u| := by
        rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hu_out
        rcases hu_out with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h
      have huv_ge : |u| / 2 ≤ |u - v| := by
        have := abs_sub_abs_le_abs_sub u v
        linarith
      have huv_ge1 : 1 ≤ |u - v| := by linarith
      have hfac1 : 1 + |u - v| ^ (-(1 / 8 : ℝ)) ≤ 2 := by
        have : |u - v| ^ (-(1 / 8 : ℝ)) ≤ 1 := by
          calc |u - v| ^ (-(1 / 8 : ℝ)) ≤ |u - v| ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le huv_ge1 (by norm_num)
            _ = 1 := Real.rpow_zero _
        linarith
      have hfac2 : 1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) ≤ gv v := by
        have hv_split := abs_sq_sub_rpow_neg_le hd (q := (1 / 8 : ℝ)) (by norm_num) v
        simp only [gv, indicator_of_mem hv_in]
        linarith
      have hD0_ge : |u| ^ 2 / 2 ≤ chamberDenom 0 d u v := by
        rw [chamberDenom_zero_eq]
        have hm1 : |u| ≤ max (1 : ℝ) (max |u| |v|) := le_max_of_le_right (le_max_left _ _)
        have hm2 : |u| / 2 ≤ max |u * v - (d : ℝ)| |u - v| :=
          le_trans huv_ge (le_max_right _ _)
        calc |u| ^ 2 / 2 = |u| * (|u| / 2) := by ring
          _ ≤ _ := mul_le_mul hm1 hm2 (by positivity) (by positivity)
      have hD0_ge1 : 1 ≤ chamberDenom 0 d u v := by nlinarith
      have hfac3 : (chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) +
          (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)) ≤ 4 * |u| ^ (-(7 / 4 : ℝ)) := by
        have h17_le : (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)) ≤
            (chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hD0_ge1 (by norm_num)
        have hu2_pos : 0 < |u| ^ 2 / 2 := by nlinarith
        have h78 := rpow_neg_anti hu2_pos hD0_ge (p := (7 / 8 : ℝ)) (by norm_num)
        have hrew : (|u| ^ 2 / 2) ^ (-(7 / 8 : ℝ)) = 2 ^ (7 / 8 : ℝ) * |u| ^ (-(7 / 4 : ℝ)) := by
          have : |u| ^ 2 / 2 = (2 : ℝ)⁻¹ * |u| ^ 2 := by ring
          rw [this, Real.mul_rpow (by norm_num) (by positivity),
            Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            ← Real.rpow_natCast |u| 2, ← Real.rpow_mul (abs_nonneg u)]
          norm_num
        have h2_le : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [hrew] at h78
        have hu_nn : 0 ≤ |u| ^ (-(7 / 4 : ℝ)) := Real.rpow_nonneg (abs_nonneg u) _
        nlinarith
      have hgu_eq : gu u = 8 * |u| ^ (-(7 / 4 : ℝ)) := by simp [gu, hu_out]
      rw [hgu_eq]
      unfold sliverMajorant; dsimp only
      have h13 : (1 + |u - v| ^ (-(1 / 8 : ℝ))) *
          ((chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) + (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ))) ≤
          8 * |u| ^ (-(7 / 4 : ℝ)) := by
        calc _ ≤ 2 * (4 * |u| ^ (-(7 / 4 : ℝ))) :=
              mul_le_mul hfac1 hfac3 (by positivity) (by norm_num)
          _ = 8 * |u| ^ (-(7 / 4 : ℝ)) := by ring
      have hgv_nn : 0 ≤ gv v := Set.indicator_nonneg (fun _ _ => by positivity) _
      calc (1 + |u - v| ^ (-(1 / 8 : ℝ))) * (1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
              ((chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) +
                (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)))
          = ((1 + |u - v| ^ (-(1 / 8 : ℝ))) *
              ((chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) +
                (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)))) *
              (1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) := by ring
        _ ≤ (8 * |u| ^ (-(7 / 4 : ℝ))) * gv v :=
            mul_le_mul h13 hfac2 (by positivity) (by positivity)
    · exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
        (Set.indicator_nonneg (fun _ _ => by positivity) _)
  -- Piece 3: p_diag (|v| > R, |-v + u| ≤ 1)
  have hint_diag : Integrable p_diag := by
    let gv : ℝ → ℝ := (Icc (-R) R)ᶜ.indicator fun v => 16 * |v| ^ (-(21 / 8 : ℝ))
    let gw : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator fun w => 1 + |w| ^ (-(1 / 8 : ℝ))
    have hgv : Integrable gv := by
      refine ((integrable_abs_rpow_compl_Icc (p := -(21 / 8 : ℝ)) (by norm_num) hR_pos).const_mul
        16).congr (ae_of_all _ fun v => ?_)
      dsimp [gv]; by_cases hv : v ∈ (Icc (-R) R)ᶜ <;> simp [hv]
    have hgw : Integrable gw := by
      have h1 : Integrable ((Icc (-1 : ℝ) 1).indicator fun _ : ℝ => (1 : ℝ)) := by
        rw [integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      have h2 : Integrable ((Icc (-1 : ℝ) 1).indicator fun w : ℝ => |w| ^ (-(1 / 8 : ℝ))) := by
        simpa [sub_zero] using
          integrable_abs_sub_rpow_Icc (p := -(1 / 8 : ℝ)) (by norm_num) 0 1 zero_lt_one
      refine (h1.add h2).congr (ae_of_all _ fun w => ?_)
      dsimp [gw]; by_cases hw : w ∈ Icc (-1 : ℝ) 1 <;> simp [hw]
    have hprod_gv_gw : Integrable (fun q : ℝ × ℝ => gv q.1 * gw q.2) := hgv.smul_prod hgw
    have hcomp : Integrable (fun p : ℝ × ℝ => gv p.2 * gw (-p.2 + p.1)) :=
      (measurePreserving_shearEquiv.integrable_comp_emb shearEquiv.measurableEmbedding).mpr
        hprod_gv_gw
    have hm : Measurable p_diag :=
      Measurable.ite
        ((measurableSet_Icc.compl.preimage measurable_snd).inter
          (measurableSet_Icc.preimage (measurable_snd.neg.add measurable_fst)))
        (measurable_sliverMajorant d) measurable_const
    refine hcomp.mono' hm.aestronglyMeasurable (ae_of_all _ fun ⟨u, v⟩ => ?_)
    have hnn : 0 ≤ p_diag (u, v) := by
      dsimp [p_diag]; split_ifs; exact sliverMajorant_nonneg d (u, v); exact le_rfl
    rw [Real.norm_of_nonneg hnn]
    dsimp [p_diag]
    split_ifs with hdg
    · rcases hdg with ⟨hv_out, hw_in⟩
      have hv_gt : R < |v| := by
        rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hv_out
        rcases hv_out with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h
      have hv_pos : 0 < |v| := lt_trans hR_pos hv_gt
      have hw_abs : |u - v| ≤ 1 := by
        have : |-v + u| ≤ 1 := abs_le.mpr hw_in
        rwa [show -v + u = u - v by ring] at this
      have hvsq_ge1 : 1 ≤ |v ^ 2 - (d : ℝ)| := by
        have hd_le : |(d : ℝ)| ≤ R := by dsimp [R]; linarith
        have hv2 : R ^ 2 ≤ v ^ 2 := by
          rw [← sq_abs v]
          exact pow_le_pow_left₀ hR_pos.le hv_gt.le 2
        have h4R : 4 * R ≤ R ^ 2 := by nlinarith
        have : 1 ≤ v ^ 2 - (d : ℝ) := by
          have := le_abs_self (d : ℝ)
          linarith
        exact le_trans this (le_abs_self _)
      have hfac2 : 1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) ≤ 2 := by
        have : |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) ≤ 1 := by
          calc |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) ≤ |v ^ 2 - (d : ℝ)| ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hvsq_ge1 (by norm_num)
            _ = 1 := Real.rpow_zero _
        linarith
      have hu_ge : |v| / 2 ≤ |u| := by
        have := abs_sub_abs_le_abs_sub v u
        rw [abs_sub_comm] at this
        linarith
      have huv_d : |v| ^ 2 / 4 ≤ |u * v - (d : ℝ)| := by
        have htri : |u * v| - |(d : ℝ)| ≤ |u * v - (d : ℝ)| := abs_sub_abs_le_abs_sub _ _
        rw [abs_mul] at htri
        have huv_prod : |v| ^ 2 / 2 ≤ |u| * |v| := by nlinarith
        have hd_le : |(d : ℝ)| ≤ |v| ^ 2 / 4 := by
          have : 2 * |(d : ℝ)| ≤ R := by dsimp [R]; linarith
          nlinarith
        linarith
      have hD0_ge : |v| ^ 3 / 4 ≤ chamberDenom 0 d u v := by
        rw [chamberDenom_zero_eq]
        have hm1 : |v| ≤ max (1 : ℝ) (max |u| |v|) := le_max_of_le_right (le_max_right _ _)
        have hm2 : |v| ^ 2 / 4 ≤ max |u * v - (d : ℝ)| |u - v| :=
          le_trans huv_d (le_max_left _ _)
        calc |v| ^ 3 / 4 = |v| * (|v| ^ 2 / 4) := by ring
          _ ≤ _ := mul_le_mul hm1 hm2 (by positivity) (by positivity)
      have hD0_ge1 : 1 ≤ chamberDenom 0 d u v := by
        have : 64 ≤ |v| ^ 3 := by nlinarith
        linarith
      have hfac3 : (chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) +
          (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)) ≤ 8 * |v| ^ (-(21 / 8 : ℝ)) := by
        have h17_le : (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)) ≤
            (chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hD0_ge1 (by norm_num)
        have hv3_pos : 0 < |v| ^ 3 / 4 := by positivity
        have h78 := rpow_neg_anti hv3_pos hD0_ge (p := (7 / 8 : ℝ)) (by norm_num)
        have hrew : (|v| ^ 3 / 4) ^ (-(7 / 8 : ℝ)) = 4 ^ (7 / 8 : ℝ) * |v| ^ (-(21 / 8 : ℝ)) := by
          have : |v| ^ 3 / 4 = (4 : ℝ)⁻¹ * |v| ^ 3 := by ring
          rw [this, Real.mul_rpow (by norm_num) (by positivity),
            Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            ← Real.rpow_natCast |v| 3, ← Real.rpow_mul (abs_nonneg v)]
          norm_num
        have h4_le : (4 : ℝ) ^ (7 / 8 : ℝ) ≤ 4 := by
          calc (4 : ℝ) ^ (7 / 8 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := Real.rpow_one 4
        rw [hrew] at h78
        have hv_nn : 0 ≤ |v| ^ (-(21 / 8 : ℝ)) := Real.rpow_nonneg (abs_nonneg v) _
        nlinarith
      have hgv_eq : gv v = 16 * |v| ^ (-(21 / 8 : ℝ)) := by simp [gv, hv_out]
      have hgw_eq : gw (-v + u) = 1 + |u - v| ^ (-(1 / 8 : ℝ)) := by
        have habs_eq : |-v + u| = |u - v| := by congr 1; ring
        simp [gw, hw_in, habs_eq]
      rw [hgv_eq, hgw_eq]
      unfold sliverMajorant; dsimp only
      have h23 : (1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
          ((chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) + (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ))) ≤
          16 * |v| ^ (-(21 / 8 : ℝ)) := by
        calc _ ≤ 2 * (8 * |v| ^ (-(21 / 8 : ℝ))) :=
              mul_le_mul hfac2 hfac3 (by positivity) (by norm_num)
          _ = 16 * |v| ^ (-(21 / 8 : ℝ)) := by ring
      calc (1 + |u - v| ^ (-(1 / 8 : ℝ))) * (1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
              ((chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) +
                (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)))
          = ((1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
              ((chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) +
                (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)))) *
              (1 + |u - v| ^ (-(1 / 8 : ℝ))) := by ring
        _ ≤ (16 * |v| ^ (-(21 / 8 : ℝ))) * (1 + |u - v| ^ (-(1 / 8 : ℝ))) :=
            mul_le_mul_of_nonneg_right h23 (by positivity)
    · exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
        (Set.indicator_nonneg (fun _ _ => by positivity) _)
  -- Piece 4: p_far (|v| > R, |-v + u| > 1)
  have hint_far : Integrable p_far := by
    let u1 : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator fun _ => (16 : ℝ)
    let v1 : ℝ → ℝ := (Icc (-R) R)ᶜ.indicator fun v => |v| ^ (-(7 / 4 : ℝ))
    let u2 : ℝ → ℝ := (Icc (-1 : ℝ) 1)ᶜ.indicator fun u => |u| ^ (-(21 / 16 : ℝ))
    let v2 : ℝ → ℝ := (Icc (-R) R)ᶜ.indicator fun v => 16 * |v| ^ (-(21 / 16 : ℝ))
    have hu1 : Integrable u1 := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hv1 : Integrable v1 := integrable_abs_rpow_compl_Icc (by norm_num) hR_pos
    have hu2 : Integrable u2 := integrable_abs_rpow_compl_Icc (by norm_num) zero_lt_one
    have hv2 : Integrable v2 := by
      refine ((integrable_abs_rpow_compl_Icc (p := -(21 / 16 : ℝ)) (by norm_num) hR_pos).const_mul
        16).congr (ae_of_all _ fun v => ?_)
      dsimp [v2]; by_cases hv : v ∈ (Icc (-R) R)ᶜ <;> simp [hv]
    have hm : Measurable p_far :=
      Measurable.ite
        ((measurableSet_Icc.compl.preimage measurable_snd).inter
          (measurableSet_Icc.compl.preimage (measurable_snd.neg.add measurable_fst)))
        (measurable_sliverMajorant d) measurable_const
    have hprod_far : Integrable (fun p : ℝ × ℝ => u1 p.1 * v1 p.2 + u2 p.1 * v2 p.2) :=
      (hu1.smul_prod hv1).add (hu2.smul_prod hv2)
    refine hprod_far.mono' hm.aestronglyMeasurable (ae_of_all _ fun ⟨u, v⟩ => ?_)
    have hnn : 0 ≤ p_far (u, v) := by
      dsimp [p_far]; split_ifs; exact sliverMajorant_nonneg d (u, v); exact le_rfl
    rw [Real.norm_of_nonneg hnn]
    dsimp [p_far]
    split_ifs with hfr
    · rcases hfr with ⟨hv_out, hw_out⟩
      have hv_gt : R < |v| := by
        rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hv_out
        rcases hv_out with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h
      have hv_pos : 0 < |v| := lt_trans hR_pos hv_gt
      have hw_gt1 : 1 < |u - v| := by
        rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hw_out
        rcases hw_out with h | h
        · have : u - v < -1 := by linarith
          rw [abs_of_neg (by linarith)]; linarith
        · have : 1 < u - v := by linarith
          rw [abs_of_pos (by linarith)]; exact this
      have hfac1 : 1 + |u - v| ^ (-(1 / 8 : ℝ)) ≤ 2 := by
        have : |u - v| ^ (-(1 / 8 : ℝ)) ≤ 1 := by
          calc |u - v| ^ (-(1 / 8 : ℝ)) ≤ |u - v| ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hw_gt1.le (by norm_num)
            _ = 1 := Real.rpow_zero _
        linarith
      have hvsq_ge1 : 1 ≤ |v ^ 2 - (d : ℝ)| := by
        have hd_le : |(d : ℝ)| ≤ R := by dsimp [R]; linarith
        have hv2 : R ^ 2 ≤ v ^ 2 := by
          rw [← sq_abs v]
          exact pow_le_pow_left₀ hR_pos.le hv_gt.le 2
        have h4R : 4 * R ≤ R ^ 2 := by nlinarith
        have : 1 ≤ v ^ 2 - (d : ℝ) := by
          have := le_abs_self (d : ℝ)
          linarith
        exact le_trans this (le_abs_self _)
      have hfac2 : 1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) ≤ 2 := by
        have : |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) ≤ 1 := by
          calc |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) ≤ |v ^ 2 - (d : ℝ)| ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hvsq_ge1 (by norm_num)
            _ = 1 := Real.rpow_zero _
        linarith
      by_cases hu_in1 : u ∈ Icc (-1 : ℝ) 1
      · have hu_abs : |u| ≤ 1 := abs_le.mpr hu_in1
        have huv_ge : |v| / 2 ≤ |u - v| := by
          have := abs_sub_abs_le_abs_sub v u
          rw [abs_sub_comm] at this
          linarith
        have hD0_ge : |v| ^ 2 / 2 ≤ chamberDenom 0 d u v := by
          rw [chamberDenom_zero_eq]
          calc |v| ^ 2 / 2 = |v| * (|v| / 2) := by ring
            _ ≤ _ := mul_le_mul (le_max_of_le_right (le_max_right _ _))
                (le_trans huv_ge (le_max_right _ _)) (by positivity) (by positivity)
        have hD0_ge1 : 1 ≤ chamberDenom 0 d u v := by nlinarith
        have h17_le : (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)) ≤
            (chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hD0_ge1 (by norm_num)
        have h78 := rpow_neg_anti (by positivity : 0 < |v| ^ 2 / 2) hD0_ge
          (p := (7 / 8 : ℝ)) (by norm_num)
        have hrew : (|v| ^ 2 / 2) ^ (-(7 / 8 : ℝ)) = 2 ^ (7 / 8 : ℝ) * |v| ^ (-(7 / 4 : ℝ)) := by
          have : |v| ^ 2 / 2 = (2 : ℝ)⁻¹ * |v| ^ 2 := by ring
          rw [this, Real.mul_rpow (by norm_num) (by positivity),
            Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            ← Real.rpow_natCast |v| 2, ← Real.rpow_mul (abs_nonneg v)]
          norm_num
        have h2_le : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [hrew] at h78
        have hfac3 : (chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) +
            (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)) ≤ 4 * |v| ^ (-(7 / 4 : ℝ)) := by
          have hv_nn : 0 ≤ |v| ^ (-(7 / 4 : ℝ)) := Real.rpow_nonneg (abs_nonneg v) _
          nlinarith
        have hmaj : sliverMajorant d (u, v) ≤ 16 * |v| ^ (-(7 / 4 : ℝ)) := by
          unfold sliverMajorant; dsimp only
          have h12 : (1 + |u - v| ^ (-(1 / 8 : ℝ))) * (1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) ≤ 4 :=
            by nlinarith [Real.rpow_nonneg (abs_nonneg (u - v)) (-(1 / 8 : ℝ)),
              Real.rpow_nonneg (abs_nonneg (v ^ 2 - (d : ℝ))) (-(1 / 8 : ℝ))]
          calc _ ≤ 4 * (4 * |v| ^ (-(7 / 4 : ℝ))) :=
                mul_le_mul h12 hfac3 (by positivity) (by norm_num)
            _ = 16 * |v| ^ (-(7 / 4 : ℝ)) := by ring
        have ht1 : u1 u * v1 v = 16 * |v| ^ (-(7 / 4 : ℝ)) := by simp [u1, v1, hu_in1, hv_out]
        have ht2 : 0 ≤ u2 u * v2 v :=
          mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
            (Set.indicator_nonneg (fun _ _ => by positivity) _)
        linarith
      · have hu_gt1 : 1 < |u| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hu_in1
          rcases hu_in1 with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h
        have huv_prod : 2 * |(d : ℝ)| < |u| * |v| := by
          calc 2 * |(d : ℝ)| < 1 * R := by dsimp [R]; linarith
            _ < |u| * |v| := mul_lt_mul'' hu_gt1 hv_gt zero_le_one hR_pos.le
        have huv_d : |u| * |v| / 2 ≤ |u * v - (d : ℝ)| := by
          have htri := abs_sub_abs_le_abs_sub (u * v) (d : ℝ)
          rw [abs_mul] at htri
          linarith
        have hgeom : |u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ) ≤ max (1 : ℝ) (max |u| |v|) := by
          have hM_nn : 0 ≤ max |u| |v| := le_max_of_le_left (abs_nonneg u)
          have hmax_uv : |u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ) ≤ max |u| |v| := by
            calc |u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ)
                ≤ (max |u| |v|) ^ (1 / 2 : ℝ) * (max |u| |v|) ^ (1 / 2 : ℝ) :=
                  mul_le_mul (Real.rpow_le_rpow (abs_nonneg u) (le_max_left _ _) (by norm_num))
                    (Real.rpow_le_rpow (abs_nonneg v) (le_max_right _ _) (by norm_num))
                    (by positivity) (by positivity)
              _ = (max |u| |v|) ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) :=
                  (Real.rpow_add' hM_nn (by norm_num)).symm
              _ = max |u| |v| := by norm_num
          exact le_trans hmax_uv (le_max_right _ _)
        have hD0_ge : (|u| ^ (3 / 2 : ℝ) * |v| ^ (3 / 2 : ℝ)) / 2 ≤ chamberDenom 0 d u v := by
          rw [chamberDenom_zero_eq]
          have hu32 : |u| ^ (1 / 2 : ℝ) * |u| = |u| ^ (3 / 2 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one |u|]
            rw [← Real.rpow_add (by positivity : 0 < |u|)]; norm_num
          have hv32 : |v| ^ (1 / 2 : ℝ) * |v| = |v| ^ (3 / 2 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one |v|]
            rw [← Real.rpow_add hv_pos]; norm_num
          calc (|u| ^ (3 / 2 : ℝ) * |v| ^ (3 / 2 : ℝ)) / 2
              = (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ)) * (|u| * |v| / 2) := by
                rw [← hu32, ← hv32]; ring
            _ ≤ _ := mul_le_mul hgeom (le_trans huv_d (le_max_left _ _))
                (by positivity) (by positivity)
        have hD0_ge1 : 1 ≤ chamberDenom 0 d u v := by
          have hu1_ge : (1 : ℝ) ≤ |u| ^ (3 / 2 : ℝ) := Real.one_le_rpow hu_gt1.le (by norm_num)
          have hv4 : (4 : ℝ) ≤ |v| ^ (3 / 2 : ℝ) := by
            calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
              _ ≤ |v| ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) zero_le_one
              _ ≤ |v| ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          nlinarith
        have h17_le : (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)) ≤
            (chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hD0_ge1 (by norm_num)
        have hpos_uv : 0 < (|u| ^ (3 / 2 : ℝ) * |v| ^ (3 / 2 : ℝ)) / 2 := by
          have : 0 < |u| := by linarith
          positivity
        have h78 := rpow_neg_anti hpos_uv hD0_ge (p := (7 / 8 : ℝ)) (by norm_num)
        have hrew : ((|u| ^ (3 / 2 : ℝ) * |v| ^ (3 / 2 : ℝ)) / 2) ^ (-(7 / 8 : ℝ)) =
            2 ^ (7 / 8 : ℝ) * (|u| ^ (-(21 / 16 : ℝ)) * |v| ^ (-(21 / 16 : ℝ))) := by
          have : (|u| ^ (3 / 2 : ℝ) * |v| ^ (3 / 2 : ℝ)) / 2 =
              (2 : ℝ)⁻¹ * (|u| ^ (3 / 2 : ℝ) * |v| ^ (3 / 2 : ℝ)) := by ring
          rw [this, Real.mul_rpow (by norm_num) (by positivity),
            Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (abs_nonneg u), ← Real.rpow_mul (abs_nonneg v)]
          norm_num
        have h2_le : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [hrew] at h78
        have hfac3 : (chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) +
            (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ)) ≤
            4 * (|u| ^ (-(21 / 16 : ℝ)) * |v| ^ (-(21 / 16 : ℝ))) := by
          have huv_nn : 0 ≤ |u| ^ (-(21 / 16 : ℝ)) * |v| ^ (-(21 / 16 : ℝ)) := by positivity
          nlinarith
        have hmaj : sliverMajorant d (u, v) ≤
            |u| ^ (-(21 / 16 : ℝ)) * (16 * |v| ^ (-(21 / 16 : ℝ))) := by
          unfold sliverMajorant; dsimp only
          have h12 : (1 + |u - v| ^ (-(1 / 8 : ℝ))) * (1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) ≤ 4 :=
            by nlinarith [Real.rpow_nonneg (abs_nonneg (u - v)) (-(1 / 8 : ℝ)),
              Real.rpow_nonneg (abs_nonneg (v ^ 2 - (d : ℝ))) (-(1 / 8 : ℝ))]
          calc _ ≤ 4 * (4 * (|u| ^ (-(21 / 16 : ℝ)) * |v| ^ (-(21 / 16 : ℝ)))) :=
                mul_le_mul h12 hfac3 (by positivity) (by norm_num)
            _ = |u| ^ (-(21 / 16 : ℝ)) * (16 * |v| ^ (-(21 / 16 : ℝ))) := by ring
        have hu_out1 : u ∈ (Icc (-1 : ℝ) 1)ᶜ := hu_in1
        have ht2 : u2 u * v2 v = |u| ^ (-(21 / 16 : ℝ)) * (16 * |v| ^ (-(21 / 16 : ℝ))) := by
          simp [u2, v2, hu_out1, hv_out]
        have ht1 : 0 ≤ u1 u * v1 v :=
          mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
            (Set.indicator_nonneg (fun _ _ => by positivity) _)
        linarith
    · have h1 : 0 ≤ u1 u * v1 v :=
        mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
          (Set.indicator_nonneg (fun _ _ => by positivity) _)
      have h2 : 0 ≤ u2 u * v2 v :=
        mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)
          (Set.indicator_nonneg (fun _ _ => by positivity) _)
      linarith
  rw [hsplit]
  exact ((hint_box.add hint_strip).add hint_diag).add hint_far

/-- `tauIntegrand d` is Lebesgue-integrable on `ℝ × ℝ` for every `d ≠ 0`. -/
theorem integrable_tauIntegrand {d : ℤ} (hd : d ≠ 0) :
    Integrable (tauIntegrand d) := by
  refine (integrable_sliverMajorant hd).mono' (measurable_tauIntegrand d).aestronglyMeasurable
    (ae_of_all _ fun ⟨u, v⟩ => ?_)
  have hD0_nn : 0 ≤ chamberDenom 0 d u v := by
    rw [chamberDenom_zero_eq]
    exact mul_nonneg (le_max_of_le_left zero_le_one) (le_max_of_le_left (abs_nonneg _))
  have htau_eq : tauIntegrand d (u, v) = (chamberDenom 0 d u v) ^ (-1 : ℝ) := by
    rw [← chamberIntegrand_zero_eq]; unfold chamberIntegrand
    rw [Real.rpow_neg_one]
  have hnn : 0 ≤ tauIntegrand d (u, v) := by
    rw [← chamberIntegrand_zero_eq]; unfold chamberIntegrand
    exact inv_nonneg.mpr hD0_nn
  rw [Real.norm_of_nonneg hnn, htau_eq]
  have hsum := rpow_neg_le_sum_7_8_17_16 hD0_nn (θ := 1) (by norm_num) (by norm_num)
  have hf1 : 1 ≤ 1 + |u - v| ^ (-(1 / 8 : ℝ)) :=
    le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hf2 : 1 ≤ 1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) :=
    le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  unfold sliverMajorant; dsimp only
  calc (chamberDenom 0 d u v) ^ (-1 : ℝ)
      ≤ 1 * ((chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) +
          (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ))) := by rw [one_mul]; exact hsum
    _ ≤ ((1 + |u - v| ^ (-(1 / 8 : ℝ))) * (1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)))) *
          ((chamberDenom 0 d u v) ^ (-(7 / 8 : ℝ)) +
            (chamberDenom 0 d u v) ^ (-(17 / 16 : ℝ))) :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hf1 hf2) (by positivity)

/-- Strict positivity of Peyre's real Tamagawa density `tauInfty d > 0` for every `d ≠ 0`. -/
theorem tauInfty_pos {d : ℤ} (hd : d ≠ 0) : 0 < tauInfty d := by
  rw [tauInfty_eq_integral]
  set K : Set (ℝ × ℝ) := Icc (1 : ℝ) 2 ×ˢ Icc (-2 : ℝ) (-1)
  set c0 : ℝ := (2 * (4 + |(d : ℝ)|))⁻¹
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hK_vol : (volume : Measure (ℝ × ℝ)) K = 1 := by
    change (volume.prod volume) (Icc (1 : ℝ) 2 ×ˢ Icc (-2 : ℝ) (-1)) = 1
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hK_fin : (volume : Measure (ℝ × ℝ)) K ≠ ⊤ := by rw [hK_vol]; exact ENNReal.one_ne_top
  have htau_nn : ∀ p : ℝ × ℝ, 0 ≤ tauIntegrand d p := fun ⟨u, v⟩ => by
    unfold tauIntegrand
    exact inv_nonneg.mpr (mul_nonneg (le_max_of_le_left zero_le_one)
      (le_max_of_le_left (abs_nonneg _)))
  have hle_on_K : ∀ p ∈ K, c0 ≤ tauIntegrand d p := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [mem_Icc] at hu hv
    have hu_abs : |u| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hv_abs : |v| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have huv_pos : 0 < |u - v| := abs_pos.mpr (by linarith)
    have hm1 : max (1 : ℝ) (max |u| |v|) ≤ 2 := max_le (by norm_num) (max_le hu_abs hv_abs)
    have hm2 : max |u * v - (d : ℝ)| |u - v| ≤ 4 + |(d : ℝ)| := by
      have huv_le4 : |u - v| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine max_le ?_ (by linarith [abs_nonneg (d : ℝ)])
      calc |u * v - (d : ℝ)| ≤ |u * v| + |(d : ℝ)| := abs_sub _ _
        _ = |u| * |v| + |(d : ℝ)| := by rw [abs_mul]
        _ ≤ 2 * 2 + |(d : ℝ)| := by nlinarith [abs_nonneg u, abs_nonneg v]
        _ = 4 + |(d : ℝ)| := by ring
    have hden_pos : 0 < max (1 : ℝ) (max |u| |v|) * max |u * v - (d : ℝ)| |u - v| :=
      mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (lt_of_lt_of_le huv_pos (le_max_right _ _))
    have hden_le : max (1 : ℝ) (max |u| |v|) * max |u * v - (d : ℝ)| |u - v| ≤
        2 * (4 + |(d : ℝ)|) :=
      mul_le_mul hm1 hm2 (le_max_of_le_left (abs_nonneg _)) (by norm_num)
    unfold tauIntegrand; dsimp only [c0]
    exact inv_anti₀ hden_pos hden_le
  have hint_tau := integrable_tauIntegrand hd
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => c0) K := integrableOn_const (hs := hK_fin)
  have hset_le : ∫ p in K, c0 ≤ ∫ p in K, tauIntegrand d p :=
    setIntegral_mono_on hconst_int hint_tau.integrableOn hK_meas hle_on_K
  have hint_le : ∫ p in K, tauIntegrand d p ≤ ∫ p, tauIntegrand d p :=
    setIntegral_le_integral hint_tau (ae_of_all _ htau_nn)
  have hconst_val : ∫ _ in K, c0 = c0 := by
    rw [setIntegral_const, Measure.real, hK_vol, ENNReal.toReal_one, one_smul]
  linarith

/-- Every Weyl-chamber integrand `chamberIntegrand k d` is Lebesgue-integrable on `ℝ × ℝ`. -/
theorem integrable_chamberIntegrand (k : Fin 3) {d : ℤ} (hd : d ≠ 0) :
    Integrable (chamberIntegrand k d) := by
  refine ((integrable_tauIntegrand hd).const_mul (|(d : ℝ)| + 2)).mono'
    (measurable_chamberIntegrand k d).aestronglyMeasurable (ae_of_all _ fun ⟨u, v⟩ => ?_)
  have hDk_nn : 0 ≤ chamberDenom k d u v := by
    fin_cases k <;> {
      unfold chamberDenom; dsimp only
      exact le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    }
  have hnn : 0 ≤ chamberIntegrand k d (u, v) := inv_nonneg.mpr hDk_nn
  rw [Real.norm_of_nonneg hnn]
  rcases eq_or_lt_of_le hDk_nn with hzero | hDk_pos
  · unfold chamberIntegrand; dsimp only
    rw [← hzero, inv_zero]
    have htau_nn : 0 ≤ tauIntegrand d (u, v) := by
      rw [← chamberIntegrand_zero_eq]; unfold chamberIntegrand
      exact inv_nonneg.mpr (by
        rw [chamberDenom_zero_eq]
        exact mul_nonneg (le_max_of_le_left zero_le_one) (le_max_of_le_left (abs_nonneg _)))
    positivity
  · have hbound := chamberDenom_zero_le_mul k d u v
    have hD0_pos : 0 < chamberDenom 0 d u v := by
      by_contra h
      have hD0_zero : chamberDenom 0 d u v = 0 := by
        have hD0_nn : 0 ≤ chamberDenom 0 d u v := by
          rw [chamberDenom_zero_eq]
          exact mul_nonneg (le_max_of_le_left zero_le_one) (le_max_of_le_left (abs_nonneg _))
        linarith
      have hle0 := chamberDenom_le_mul_zero k d u v
      rw [hD0_zero, mul_zero] at hle0
      linarith
    have hinv := inv_anti₀ hD0_pos hbound
    rw [mul_inv] at hinv
    have hrew : (|(d : ℝ)| + 2) * tauIntegrand d (u, v) =
        (|(d : ℝ)| + 2) * (chamberDenom 0 d u v)⁻¹ := by
      rw [← chamberIntegrand_zero_eq]; rfl
    rw [hrew]
    unfold chamberIntegrand; dsimp only
    have hK_pos : 0 < |(d : ℝ)| + 2 := by positivity
    calc (chamberDenom k d u v)⁻¹
        = (|(d : ℝ)| + 2) * ((|(d : ℝ)| + 2)⁻¹ * (chamberDenom k d u v)⁻¹) := by
          rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
      _ ≤ (|(d : ℝ)| + 2) * (chamberDenom 0 d u v)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hK_pos.le

/-- **Three-Chamber Cremona Invariance**:
Every Weyl chamber `k ∈ Fin 3` has 2D real density integral equal to `tauInfty d`. -/
theorem integral_chamberIntegrand_eq_tauInfty (k : Fin 3) {d : ℤ} (hd : d ≠ 0) :
    ∫ p : ℝ × ℝ, chamberIntegrand k d p = tauInfty d := by
  have h1_eq : ∫ p : ℝ × ℝ, chamberIntegrand 1 d p = tauInfty d := by
    rw [tauInfty_eq_integral, ← chamberIntegrand_zero_eq]
    change ∫ p : ℝ × ℝ, chamberIntegrand 1 d p ∂(volume.prod volume) =
      ∫ p : ℝ × ℝ, chamberIntegrand 0 d p ∂(volume.prod volume)
    rw [MeasureTheory.integral_prod_symm _ (integrable_chamberIntegrand 1 hd),
      MeasureTheory.integral_prod_symm _ (integrable_chamberIntegrand 0 hd)]
    refine integral_congr_ae ?_
    have hae_v : ∀ᵐ v : ℝ ∂volume, v ^ 2 - (d : ℝ) ≠ 0 := by
      rw [ae_iff]
      have : {v : ℝ | ¬ v ^ 2 - (d : ℝ) ≠ 0} = {v : ℝ | v ^ 2 - (d : ℝ) = 0} := by
        ext v; simp
      rw [this]; exact volume_roots_sq_eq_zero d
    filter_upwards [hae_v] with v hv
    set c : ℝ := v ^ 2 - (d : ℝ)
    have hae_u : (fun u : ℝ => chamberIntegrand 1 d (u, v)) =ᵐ[volume]
        fun u : ℝ => (|c| / (u - v) ^ 2) * chamberIntegrand 0 d (v + c / (u - v), v) := by
      have hu_ne : ∀ᵐ u : ℝ ∂volume, u ≠ v := by
        rw [ae_iff]
        have : {u : ℝ | ¬ u ≠ v} = {v} := by ext u; simp
        rw [this]; exact measure_singleton v
      filter_upwards [hu_ne] with u huv
      have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
      have hmob_eq : v + c / (u - v) = (u * v - (d : ℝ)) / (u - v) := by
        dsimp [c]; field_simp [hsub_ne]; ring
      rw [hmob_eq]
      unfold chamberIntegrand; dsimp only
      rw [chamberDenom_cremona_one d huv]
      have hjac_ne : |c| / (u - v) ^ 2 ≠ 0 :=
        div_ne_zero (abs_ne_zero.mpr hv) (pow_ne_zero 2 hsub_ne)
      rw [mul_inv, mul_inv_cancel_left₀ hjac_ne]
    rw [integral_congr_ae hae_u]
    exact (integral_mobius_one_dim v hv (fun y => chamberIntegrand 0 d (y, v))).2
  fin_cases k
  · change ∫ p : ℝ × ℝ, chamberIntegrand 0 d p = tauInfty d
    rw [chamberIntegrand_zero_eq, tauInfty_eq_integral]
  · exact h1_eq
  · change ∫ p : ℝ × ℝ, chamberIntegrand 2 d p = tauInfty d
    have hswap_eq : chamberIntegrand 2 d = fun p : ℝ × ℝ => chamberIntegrand 1 d p.swap := by
      ext ⟨u, v⟩; unfold chamberIntegrand; dsimp only; rw [chamberDenom_two_eq_swap]; rfl
    rw [hswap_eq]
    have hmp := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    change ∫ p : ℝ × ℝ, chamberIntegrand 1 d p.swap ∂(volume.prod volume) = tauInfty d
    rw [hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding (chamberIntegrand 1 d)]
    exact h1_eq

/-! ### Three-Dimensional Normalized Torsor Cones and Truncation / Sliver Volumes -/

/-- Homogeneous degree-3 real height functional on `(z₀, (z₁, z₂)) ∈ ℝ × (ℝ × ℝ)` corresponding to
`chamberHeight k / B`. -/
def coneHeight3D (k : Fin 3) (d : ℤ) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  let phi := z.1 ^ 2 * |z.2.1 - z.2.2|
  let psi0 := z.1 * |z.2.1 * z.2.2 - (d : ℝ) * z.1 ^ 2|
  let psi1 := z.1 * |z.2.1 - z.2.2| * |z.2.1|
  let psi2 := z.1 * |z.2.1 - z.2.2| * |z.2.2|
  let th0 := |z.2.1 - z.2.2| * |z.2.1 * z.2.2|
  let th1 := |z.2.2| * |z.2.1 * z.2.2 - (d : ℝ) * z.1 ^ 2|
  let th2 := |z.2.1| * |z.2.1 * z.2.2 - (d : ℝ) * z.1 ^ 2|
  let base := max phi (max psi0 (max psi1 psi2))
  match k with
  | ⟨0, _⟩ => max base (max th1 th2)
  | ⟨1, _⟩ => max base (max th0 th2)
  | ⟨2, _⟩ => max base (max th0 th1)

lemma coneHeight3D_scale (k : Fin 3) (d : ℤ) {z0 : ℝ} (hz0 : 0 ≤ z0) (u v : ℝ) :
    coneHeight3D k d (z0, (z0 * u, z0 * v)) = z0 ^ 3 * chamberDenom k d u v := by
  have hz_abs : |z0| = z0 := abs_of_nonneg hz0
  have hphi : z0 ^ 2 * |z0 * u - z0 * v| = z0 ^ 3 * |u - v| := by
    rw [← mul_sub, abs_mul, hz_abs]; ring
  have hpsi0 : z0 * |(z0 * u) * (z0 * v) - (d : ℝ) * z0 ^ 2| =
      z0 ^ 3 * |u * v - (d : ℝ)| := by
    have : (z0 * u) * (z0 * v) - (d : ℝ) * z0 ^ 2 = z0 ^ 2 * (u * v - (d : ℝ)) := by ring
    rw [this, abs_mul, abs_pow, hz_abs]; ring
  have hpsi1 : z0 * |z0 * u - z0 * v| * |z0 * u| = z0 ^ 3 * (|u - v| * |u|) := by
    rw [← mul_sub, abs_mul, abs_mul, hz_abs]; ring
  have hpsi2 : z0 * |z0 * u - z0 * v| * |z0 * v| = z0 ^ 3 * (|u - v| * |v|) := by
    rw [← mul_sub, abs_mul, abs_mul, hz_abs]; ring
  have hth0 : |z0 * u - z0 * v| * |(z0 * u) * (z0 * v)| = z0 ^ 3 * (|u - v| * |u * v|) := by
    have : (z0 * u) * (z0 * v) = z0 ^ 2 * (u * v) := by ring
    rw [← mul_sub, this, abs_mul, abs_mul, abs_pow, hz_abs]; ring
  have hth1 : |z0 * v| * |(z0 * u) * (z0 * v) - (d : ℝ) * z0 ^ 2| =
      z0 ^ 3 * (|v| * |u * v - (d : ℝ)|) := by
    have : (z0 * u) * (z0 * v) - (d : ℝ) * z0 ^ 2 = z0 ^ 2 * (u * v - (d : ℝ)) := by ring
    rw [this, abs_mul, abs_mul, abs_pow, hz_abs]; ring
  have hth2 : |z0 * u| * |(z0 * u) * (z0 * v) - (d : ℝ) * z0 ^ 2| =
      z0 ^ 3 * (|u| * |u * v - (d : ℝ)|) := by
    have : (z0 * u) * (z0 * v) - (d : ℝ) * z0 ^ 2 = z0 ^ 2 * (u * v - (d : ℝ)) := by ring
    rw [this, abs_mul, abs_mul, abs_pow, hz_abs]; ring
  have hz3 : 0 ≤ z0 ^ 3 := pow_nonneg hz0 3
  fin_cases k <;> {
    unfold coneHeight3D chamberDenom
    dsimp only
    rw [hphi, hpsi0, hpsi1, hpsi2]
    try rw [hth0]
    try rw [hth1]
    try rw [hth2]
    simp only [← real_mul_max hz3]
  }

/-- Normalized 3D torsor chamber cone for a given sign of `m₀` (`posSign = true` for `m₀ > 0`,
`posSign = false` for `m₀ < 0`). -/
def Cone3D (k : Fin 3) (d : ℤ) (posSign : Bool) : Set (ℝ × (ℝ × ℝ)) :=
  {z | 0 < z.1 ∧ (if posSign then z.2.2 < z.2.1 else z.2.1 < z.2.2) ∧ coneHeight3D k d z ≤ 1}

/-- Union of the two signed normalized 3D torsor chamber cones. -/
def Cone3DBoth (k : Fin 3) (d : ℤ) : Set (ℝ × (ℝ × ℝ)) :=
  {z | 0 < z.1 ∧ z.2.1 ≠ z.2.2 ∧ coneHeight3D k d z ≤ 1}

/-- Excluded cusp and chamber-boundary sliver region inside `Cone3D k d posSign`. -/
def Cone3DBad (k : Fin 3) (d : ℤ) (posSign : Bool) (W T2 : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {z ∈ Cone3D k d posSign |
    z.1 < W⁻¹ ∨ W < z.1 ∨ |z.2.1 - z.2.2| < W⁻¹ ∨
      |z.2.1 - z.2.2| * |z.2.2 ^ 2 - (d : ℝ) * z.1 ^ 2| ≤ T2⁻¹ ∨
      |z.2.1 - z.2.2| * |z.2.1 ^ 2 - (d : ℝ) * z.1 ^ 2| ≤ T2⁻¹}

/-- Every non-cuspidal point of `Cone3D` lies inside `[W⁻¹, W] × [-W², W²] × [-W², W²]`. -/
lemma cone3D_good_bounds {k : Fin 3} {d : ℤ} {posSign : Bool} {W : ℝ} (hW : 1 ≤ W)
    {z : ℝ × (ℝ × ℝ)} (hz : z ∈ Cone3D k d posSign)
    (h1 : ¬ z.1 < W⁻¹) (h2 : ¬ W < z.1) (h3 : ¬ |z.2.1 - z.2.2| < W⁻¹) :
    W⁻¹ ≤ z.1 ∧ z.1 ≤ W ∧ |z.2.1 - z.2.2| ≤ W ^ 2 ∧ |z.2.1| ≤ W ^ 2 ∧ |z.2.2| ≤ W ^ 2 := by
  have hz0_ge : W⁻¹ ≤ z.1 := not_lt.mp h1
  have hz0_le : z.1 ≤ W := not_lt.mp h2
  have hdiff_ge : W⁻¹ ≤ |z.2.1 - z.2.2| := not_lt.mp h3
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hbase_le : max (z.1 ^ 2 * |z.2.1 - z.2.2|)
      (max (z.1 * |z.2.1 * z.2.2 - (d : ℝ) * z.1 ^ 2|)
        (max (z.1 * |z.2.1 - z.2.2| * |z.2.1|) (z.1 * |z.2.1 - z.2.2| * |z.2.2|))) ≤ 1 := by
    have hch := hz.2.2
    fin_cases k <;> {
      unfold coneHeight3D at hch; dsimp only at hch
      exact le_trans (le_max_left _ _) hch
    }
  have hphi_le : z.1 ^ 2 * |z.2.1 - z.2.2| ≤ 1 := le_trans (le_max_left _ _) hbase_le
  have hpsi1_le : z.1 * |z.2.1 - z.2.2| * |z.2.1| ≤ 1 :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbase_le))
  have hpsi2_le : z.1 * |z.2.1 - z.2.2| * |z.2.2| ≤ 1 :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hbase_le))
  have hprod_ge : (W ^ 2)⁻¹ ≤ z.1 * |z.2.1 - z.2.2| := by
    calc (W ^ 2)⁻¹ = W⁻¹ * W⁻¹ := by rw [sq, mul_inv]
      _ ≤ z.1 * |z.2.1 - z.2.2| := mul_le_mul hz0_ge hdiff_ge (by positivity) hz.1.le
  have hsq_ge : (W ^ 2)⁻¹ ≤ z.1 ^ 2 := by
    calc (W ^ 2)⁻¹ = W⁻¹ * W⁻¹ := by rw [sq, mul_inv]
      _ ≤ z.1 * z.1 := mul_le_mul hz0_ge hz0_ge (by positivity) hz.1.le
      _ = z.1 ^ 2 := (sq z.1).symm
  have hdiff_le : |z.2.1 - z.2.2| ≤ W ^ 2 := by
    have := mul_le_mul_of_nonneg_right hsq_ge (abs_nonneg (z.2.1 - z.2.2))
    have hle1 : (W ^ 2)⁻¹ * |z.2.1 - z.2.2| ≤ 1 := le_trans this hphi_le
    calc |z.2.1 - z.2.2| = W ^ 2 * ((W ^ 2)⁻¹ * |z.2.1 - z.2.2|) := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hW_pos.ne'), one_mul]
      _ ≤ W ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = W ^ 2 := mul_one _
  have hz1_le : |z.2.1| ≤ W ^ 2 := by
    have := mul_le_mul_of_nonneg_right hprod_ge (abs_nonneg z.2.1)
    have hle1 : (W ^ 2)⁻¹ * |z.2.1| ≤ 1 := le_trans this hpsi1_le
    calc |z.2.1| = W ^ 2 * ((W ^ 2)⁻¹ * |z.2.1|) := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hW_pos.ne'), one_mul]
      _ ≤ W ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = W ^ 2 := mul_one _
  have hz2_le : |z.2.2| ≤ W ^ 2 := by
    have := mul_le_mul_of_nonneg_right hprod_ge (abs_nonneg z.2.2)
    have hle1 : (W ^ 2)⁻¹ * |z.2.2| ≤ 1 := le_trans this hpsi2_le
    calc |z.2.2| = W ^ 2 * ((W ^ 2)⁻¹ * |z.2.2|) := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hW_pos.ne'), one_mul]
      _ ≤ W ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = W ^ 2 := mul_one _
  exact ⟨hz0_ge, hz0_le, hdiff_le, hz1_le, hz2_le⟩

private lemma measurable_coneHeight3D (k : Fin 3) (d : ℤ) : Measurable (coneHeight3D k d) := by
  have hz0 : Measurable fun z : ℝ × (ℝ × ℝ) => z.1 := measurable_fst
  have hz1 : Measurable fun z : ℝ × (ℝ × ℝ) => z.2.1 := measurable_fst.comp measurable_snd
  have hz2 : Measurable fun z : ℝ × (ℝ × ℝ) => z.2.2 := measurable_snd.comp measurable_snd
  have hdiff := abs_meas (hz1.sub hz2)
  have hd_const : Measurable fun _ : ℝ × (ℝ × ℝ) => (d : ℝ) := measurable_const
  have hquad := abs_meas ((hz1.mul hz2).sub (hd_const.mul (hz0.pow_const 2)))
  have hphi := (hz0.pow_const 2).mul hdiff
  have hpsi0 := hz0.mul hquad
  have hpsi1 := (hz0.mul hdiff).mul (abs_meas hz1)
  have hpsi2 := (hz0.mul hdiff).mul (abs_meas hz2)
  have hth0 := hdiff.mul (abs_meas (hz1.mul hz2))
  have hth1 := (abs_meas hz2).mul hquad
  have hth2 := (abs_meas hz1).mul hquad
  have hbase := hphi.max (hpsi0.max (hpsi1.max hpsi2))
  fin_cases k
  · exact hbase.max (hth1.max hth2)
  · exact hbase.max (hth0.max hth2)
  · exact hbase.max (hth0.max hth1)

lemma measurableSet_Cone3D (k : Fin 3) (d : ℤ) (posSign : Bool) :
    MeasurableSet (Cone3D k d posSign) := by
  unfold Cone3D
  have h1 : MeasurableSet {z : ℝ × (ℝ × ℝ) | 0 < z.1} := measurableSet_Ioi.preimage measurable_fst
  have h2 : MeasurableSet {z : ℝ × (ℝ × ℝ) | if posSign then z.2.2 < z.2.1 else z.2.1 < z.2.2} := by
    cases posSign <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact measurableSet_lt (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)
    · exact measurableSet_lt (measurable_snd.comp measurable_snd)
        (measurable_fst.comp measurable_snd)
  have h3 : MeasurableSet {z : ℝ × (ℝ × ℝ) | coneHeight3D k d z ≤ 1} :=
    measurableSet_Iic.preimage (measurable_coneHeight3D k d)
  exact h1.inter (h2.inter h3)

lemma measurableSet_Cone3DBoth (k : Fin 3) (d : ℤ) :
    MeasurableSet (Cone3DBoth k d) := by
  have heq : Cone3DBoth k d = Cone3D k d true ∪ Cone3D k d false := by
    ext ⟨z0, z1, z2⟩
    simp only [Cone3DBoth, Cone3D, mem_union, ↓reduceIte, Bool.false_eq_true]
    constructor
    · rintro ⟨hz0, hne, hch⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hz0, hlt, hch⟩
      · exact Or.inl ⟨hz0, hgt, hch⟩
    · rintro (⟨hz0, hgt, hch⟩ | ⟨hz0, hlt, hch⟩)
      · exact ⟨hz0, hgt.ne', hch⟩
      · exact ⟨hz0, hlt.ne, hch⟩
  rw [heq]
  exact (measurableSet_Cone3D k d true).union (measurableSet_Cone3D k d false)

lemma measurableSet_Cone3DBad (k : Fin 3) (d : ℤ) (posSign : Bool) (W T2 : ℝ) :
    MeasurableSet (Cone3DBad k d posSign W T2) := by
  have hz0 : Measurable fun z : ℝ × (ℝ × ℝ) => z.1 := measurable_fst
  have hz1 : Measurable fun z : ℝ × (ℝ × ℝ) => z.2.1 := measurable_fst.comp measurable_snd
  have hz2 : Measurable fun z : ℝ × (ℝ × ℝ) => z.2.2 := measurable_snd.comp measurable_snd
  have hdiff := abs_meas (hz1.sub hz2)
  have hm1 : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.1 < W⁻¹} := measurableSet_Iio.preimage hz0
  have hm2 : MeasurableSet {z : ℝ × (ℝ × ℝ) | W < z.1} := measurableSet_Ioi.preimage hz0
  have hm3 : MeasurableSet {z : ℝ × (ℝ × ℝ) | |z.2.1 - z.2.2| < W⁻¹} :=
    measurableSet_Iio.preimage hdiff
  have hd_const : Measurable fun _ : ℝ × (ℝ × ℝ) => (d : ℝ) := measurable_const
  have hm4 : MeasurableSet {z : ℝ × (ℝ × ℝ) |
      |z.2.1 - z.2.2| * |z.2.2 ^ 2 - (d : ℝ) * z.1 ^ 2| ≤ T2⁻¹} :=
    measurableSet_Iic.preimage
      (hdiff.mul (abs_meas ((hz2.pow_const 2).sub (hd_const.mul (hz0.pow_const 2)))))
  have hm5 : MeasurableSet {z : ℝ × (ℝ × ℝ) |
      |z.2.1 - z.2.2| * |z.2.1 ^ 2 - (d : ℝ) * z.1 ^ 2| ≤ T2⁻¹} :=
    measurableSet_Iic.preimage
      (hdiff.mul (abs_meas ((hz1.pow_const 2).sub (hd_const.mul (hz0.pow_const 2)))))
  exact (measurableSet_Cone3D k d posSign).inter (hm1.union (hm2.union (hm3.union (hm4.union hm5))))

private lemma lintegral_scale_1d {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : ℝ, g x = ENNReal.ofReal c * ∫⁻ u : ℝ, g (c * u) := by
  have hmap := Real.map_volume_mul_left hc.ne'
  have hl : ∫⁻ x : ℝ, g x ∂(Measure.map (fun u => c * u) volume) =
      ∫⁻ u : ℝ, g (c * u) :=
    lintegral_map hg (measurable_const_mul c)
  rw [hmap, lintegral_smul_measure, smul_eq_mul, abs_inv, abs_of_pos hc] at hl
  rw [← hl, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul]

private lemma lintegral_scale_2d {c : ℝ} (hc : 0 < c) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q : ℝ × ℝ, g q = ENNReal.ofReal (c ^ 2) * ∫⁻ p : ℝ × ℝ, g (c * p.1, c * p.2) := by
  change ∫⁻ q : ℝ × ℝ, g q ∂(volume.prod volume) =
    ENNReal.ofReal (c ^ 2) * ∫⁻ p : ℝ × ℝ, g (c * p.1, c * p.2) ∂(volume.prod volume)
  rw [lintegral_prod _ hg.aemeasurable]
  have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, g (x, y) = ENNReal.ofReal c * ∫⁻ v : ℝ, g (x, c * v) :=
    fun x => lintegral_scale_1d hc (hg.comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  have hm_v : Measurable fun x : ℝ => ∫⁻ v : ℝ, g (x, c * v) :=
    Measurable.lintegral_prod_right'
      (hg.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
  rw [lintegral_const_mul (ENNReal.ofReal c) hm_v, lintegral_scale_1d hc hm_v,
    ← mul_assoc, ← ENNReal.ofReal_mul hc.le, ← sq]
  congr 1
  have hcomp_m : Measurable fun p : ℝ × ℝ => g (c * p.1, c * p.2) :=
    hg.comp ((measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd))
  rw [lintegral_prod _ hcomp_m.aemeasurable]

/-- Master Tonelli identity expressing the 3D Lebesgue measure of any measurable subset
`S ⊆ {z : ℝ × (ℝ × ℝ) | 0 < z.1}` in projective coordinates `(z₀, u, v)`. -/
private lemma volume_eq_lintegral_proj {S : Set (ℝ × (ℝ × ℝ))} (hS : MeasurableSet S)
    (hpos : ∀ z ∈ S, 0 < z.1) :
    (volume : Measure (ℝ × (ℝ × ℝ))) S =
      ∫⁻ p : ℝ × ℝ, ∫⁻ z0 : ℝ,
        if 0 < z0 ∧ (z0, (z0 * p.1, z0 * p.2)) ∈ S then ENNReal.ofReal (z0 ^ 2) else 0 := by
  rw [← lintegral_indicator_one hS]
  change ∫⁻ z : ℝ × (ℝ × ℝ), S.indicator 1 z ∂(volume.prod (volume : Measure (ℝ × ℝ))) = _
  rw [lintegral_prod _ (measurable_one.indicator hS).aemeasurable]
  let F_unc : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    if 0 < q.1 ∧ (q.1, (q.1 * q.2.1, q.1 * q.2.2)) ∈ S then ENNReal.ofReal (q.1 ^ 2) else 0
  have hF_meas : Measurable F_unc := by
    have hcond1 : MeasurableSet {q : ℝ × (ℝ × ℝ) | 0 < q.1} :=
      measurableSet_Ioi.preimage measurable_fst
    have hmap : Measurable fun q : ℝ × (ℝ × ℝ) => (q.1, (q.1 * q.2.1, q.1 * q.2.2)) :=
      measurable_fst.prodMk ((measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.mul (measurable_snd.comp measurable_snd)))
    have hcond2 : MeasurableSet {q : ℝ × (ℝ × ℝ) | (q.1, (q.1 * q.2.1, q.1 * q.2.2)) ∈ S} :=
      hS.preimage hmap
    exact Measurable.ite (hcond1.inter hcond2)
      (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)) measurable_const
  have hslice : ∀ z0 : ℝ,
      ∫⁻ q : ℝ × ℝ, S.indicator 1 (z0, q) = ∫⁻ p : ℝ × ℝ, F_unc (z0, p) := by
    intro z0
    by_cases hz0 : 0 < z0
    · have hm_slice : Measurable fun q : ℝ × ℝ => S.indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (z0, q) :=
        (measurable_one.indicator hS).comp (measurable_const.prodMk measurable_id)
      have hm_scaled : Measurable fun p : ℝ × ℝ =>
          S.indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (z0, (z0 * p.1, z0 * p.2)) :=
        hm_slice.comp (((measurable_const_mul z0).comp measurable_fst).prodMk
          ((measurable_const_mul z0).comp measurable_snd))
      rw [lintegral_scale_2d hz0 hm_slice, ← lintegral_const_mul (ENNReal.ofReal (z0 ^ 2)) hm_scaled]
      congr 1; ext p
      dsimp [F_unc]
      by_cases hp : (z0, (z0 * p.1, z0 * p.2)) ∈ S <;> simp [hz0, hp]
    · have hzero_l : ∀ q : ℝ × ℝ, S.indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (z0, q) = 0 := by
        intro q
        by_cases hq : (z0, q) ∈ S
        · exact (hz0 (hpos (z0, q) hq)).elim
        · simp [hq]
      have hzero_r : ∀ p : ℝ × ℝ, F_unc (z0, p) = 0 := by
        intro p; dsimp [F_unc]; simp [hz0]
      simp_rw [hzero_l, hzero_r]
  simp_rw [hslice]
  have hprod1 := lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
    F_unc hF_meas.aemeasurable
  have hprod2 := lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
    F_unc hF_meas.aemeasurable
  calc (∫⁻ x : ℝ, ∫⁻ p : ℝ × ℝ, F_unc (x, p) ∂volume ∂volume)
      = ∫⁻ q : ℝ × (ℝ × ℝ), F_unc q ∂(volume.prod volume) := hprod1.symm
    _ = ∫⁻ p : ℝ × ℝ, ∫⁻ z0 : ℝ, F_unc (z0, p) ∂volume ∂volume := hprod2
    _ = _ := rfl

private lemma lintegral_z0_sq_Ioc {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ z0 : ℝ, if 0 < z0 ∧ z0 ≤ R then ENNReal.ofReal (z0 ^ 2) else 0) =
      ENNReal.ofReal (R ^ 3 / 3) := by
  have hind : (fun z0 : ℝ => if 0 < z0 ∧ z0 ≤ R then ENNReal.ofReal (z0 ^ 2) else 0) =
      (Ioc 0 R).indicator fun z0 => ENNReal.ofReal (z0 ^ 2) := by
    ext z0; by_cases h : 0 < z0 ∧ z0 ≤ R <;> simp [Set.indicator, mem_Ioc, h]
  rw [hind, lintegral_indicator measurableSet_Ioc]
  have hint_on : IntegrableOn (fun z0 : ℝ => z0 ^ 2) (Ioc 0 R) :=
    (continuous_pow 2).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun z0 => sq_nonneg z0),
    ← intervalIntegral.integral_of_le hR, integral_pow]
  norm_num

/-- **3D Normalized Torsor Cone Volume Identity**:
For every chamber `k ∈ Fin 3` and every `d ≠ 0`, both signed cones have finite 3D Lebesgue volume
and `volume.real (Cone3D k d true) + volume.real (Cone3D k d false) = (1 / 3) * tauInfty d`. -/
theorem volume_cone3D_sum_signs (k : Fin 3) {d : ℤ} (hd : d ≠ 0) :
    volume (Cone3D k d true) < ⊤ ∧ volume (Cone3D k d false) < ⊤ ∧
      volume.real (Cone3D k d true) + volume.real (Cone3D k d false) =
        (1 / 3 : ℝ) * tauInfty d := by
  have hboth_eq : volume (Cone3DBoth k d) =
      ENNReal.ofReal ((1 / 3 : ℝ) * tauInfty d) := by
    rw [volume_eq_lintegral_proj (measurableSet_Cone3DBoth k d) (fun z hz => hz.1)]
    have hae_diag : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ p.2 := by
      have h0 := volume_diag_union_roots_zero d
      have hsub : {p : ℝ × ℝ | ¬ p.1 ≠ p.2} ⊆
          {p : ℝ × ℝ | p.1 = p.2 ∨ p.2 ^ 2 - (d : ℝ) = 0} := by
        intro p hp; exact Or.inl (not_ne_iff.mp hp)
      rw [ae_iff]; exact measure_mono_null hsub h0
    have hl_congr :
        (∫⁻ p : ℝ × ℝ, ∫⁻ z0 : ℝ,
          if 0 < z0 ∧ (z0, (z0 * p.1, z0 * p.2)) ∈ Cone3DBoth k d
          then ENNReal.ofReal (z0 ^ 2) else 0) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((1 / 3 : ℝ) * chamberIntegrand k d p) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_diag] with ⟨u, v⟩ huv
      set D : ℝ := chamberDenom k d u v
      have hD_pos : 0 < D := by
        have hphi : |u - v| ≤ D := by
          fin_cases k <;> {
            dsimp [D]; unfold chamberDenom; dsimp only
            exact le_trans (le_max_left _ _) (le_max_left _ _)
          }
        exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr huv)) hphi
      set R : ℝ := D ^ (-(1 / 3 : ℝ))
      have hR_pos : 0 < R := Real.rpow_pos_of_pos hD_pos _
      have hR3 : R ^ 3 = D⁻¹ := by
        dsimp [R]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hD_pos.le]
        norm_num
        exact Real.rpow_neg_one D
      have hcond_eq : ∀ z0 : ℝ,
          (0 < z0 ∧ (z0, (z0 * u, z0 * v)) ∈ Cone3DBoth k d) ↔ (0 < z0 ∧ z0 ≤ R) := by
        intro z0
        constructor
        · rintro ⟨hz0, _, _, hch⟩
          rw [coneHeight3D_scale k d hz0.le u v] at hch
          refine ⟨hz0, ?_⟩
          have hz3_le : z0 ^ 3 ≤ R ^ 3 := by
            calc z0 ^ 3 = (z0 ^ 3 * D) * D⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hD_pos.ne', mul_one]
              _ ≤ 1 * D⁻¹ := mul_le_mul_of_nonneg_right hch (inv_nonneg.mpr hD_pos.le)
              _ = R ^ 3 := by rw [one_mul, hR3]
          by_contra hgt
          have hlt : R < z0 := lt_of_not_ge hgt
          have : R ^ 3 < z0 ^ 3 := pow_lt_pow_left₀ hlt hR_pos.le (by norm_num)
          linarith
        · rintro ⟨hz0, hle⟩
          refine ⟨hz0, hz0, ?_, ?_⟩
          · intro heq
            exact huv (mul_left_cancel₀ hz0.ne' heq)
          · rw [coneHeight3D_scale k d hz0.le u v]
            have hz3_le : z0 ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hz0.le hle 3
            rw [hR3] at hz3_le
            calc z0 ^ 3 * D ≤ D⁻¹ * D := mul_le_mul_of_nonneg_right hz3_le hD_pos.le
              _ = 1 := inv_mul_cancel₀ hD_pos.ne'
      simp_rw [hcond_eq]
      rw [lintegral_z0_sq_Ioc hR_pos.le, hR3]
      unfold chamberIntegrand; dsimp only [D]
      congr 1; ring
    rw [hl_congr]
    have hint := (integrable_chamberIntegrand k hd).const_mul (1 / 3 : ℝ)
    have hnn : ∀ p : ℝ × ℝ, 0 ≤ (1 / 3 : ℝ) * chamberIntegrand k d p := fun ⟨u, v⟩ => by
      have hDk_nn : 0 ≤ chamberDenom k d u v := by
        fin_cases k <;> {
          unfold chamberDenom; dsimp only
          exact le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
        }
      exact mul_nonneg (by norm_num) (inv_nonneg.mpr hDk_nn)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
      integral_const_mul, integral_chamberIntegrand_eq_tauInfty k hd]
  have hunion : Cone3DBoth k d = Cone3D k d true ∪ Cone3D k d false := by
    ext ⟨z0, z1, z2⟩
    simp only [Cone3DBoth, Cone3D, mem_union, ↓reduceIte, Bool.false_eq_true]
    constructor
    · rintro ⟨hz0, hne, hch⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hz0, hlt, hch⟩
      · exact Or.inl ⟨hz0, hgt, hch⟩
    · rintro (⟨hz0, hgt, hch⟩ | ⟨hz0, hlt, hch⟩)
      · exact ⟨hz0, hgt.ne', hch⟩
      · exact ⟨hz0, hlt.ne, hch⟩
  have hdisj : Disjoint (Cone3D k d true) (Cone3D k d false) := by
    rw [disjoint_left]
    rintro ⟨z0, z1, z2⟩ h1 h2
    simp only [Cone3D, ↓reduceIte, Bool.false_eq_true] at h1 h2
    linarith [h1.2.1, h2.2.1]
  have hboth_fin : volume (Cone3DBoth k d) < ⊤ := by
    rw [hboth_eq]; exact ENNReal.ofReal_lt_top
  have htrue_fin : volume (Cone3D k d true) < ⊤ :=
    lt_of_le_of_lt (measure_mono (hunion ▸ subset_union_left)) hboth_fin
  have hfalse_fin : volume (Cone3D k d false) < ⊤ :=
    lt_of_le_of_lt (measure_mono (hunion ▸ subset_union_right)) hboth_fin
  refine ⟨htrue_fin, hfalse_fin, ?_⟩
  rw [← measureReal_union hdisj (measurableSet_Cone3D k d false) htrue_fin.ne hfalse_fin.ne,
    ← hunion, Measure.real, hboth_eq,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (tauInfty_pos hd).le)]

/-- **Quantitative 3D Cusp and Chamber-Boundary Sliver Volume Bound**:
For every `d ≠ 0`, there exists `C > 0` such that for every chamber `k ∈ Fin 3`, sign `posSign`,
and cutoffs `W, T2 ≥ 1`,
`volume.real (Cone3DBad k d posSign W T2) ≤ C * (W ^ (-1/8) + T2 ^ (-1/8))`. -/
theorem volume_cone3DBad_le {d : ℤ} (hd : d ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin 3) (posSign : Bool) (W T2 : ℝ),
      1 ≤ W → 1 ≤ T2 →
        volume.real (Cone3DBad k d posSign W T2) ≤
          C * (W ^ (-(1 / 8 : ℝ)) + T2 ^ (-(1 / 8 : ℝ))) := by
  set Kd : ℝ := |(d : ℝ)| + 2
  have hKd_ge2 : 2 ≤ Kd := by dsimp [Kd]; linarith [abs_nonneg (d : ℝ)]
  have hKd_pos : 0 < Kd := by linarith
  set Imaj : ℝ := ∫ p : ℝ × ℝ, sliverMajorant d p
  have hImaj_nn : 0 ≤ Imaj := integral_nonneg (fun p => sliverMajorant_nonneg d p)
  have hImaj1_pos : 0 < Imaj + 1 := by linarith
  refine ⟨3 * Kd ^ 2 * (Imaj + 1), by positivity, ?_⟩
  intro k posSign W T2 hW hT2
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hT2_pos : 0 < T2 := lt_of_lt_of_le zero_lt_one hT2
  have hbad_fin : volume (Cone3DBad k d posSign W T2) < ⊤ := by
    obtain ⟨ht, hf, _⟩ := volume_cone3D_sum_signs k hd
    have hsub : Cone3DBad k d posSign W T2 ⊆ Cone3D k d posSign := fun _ hz => hz.1
    cases posSign
    · exact lt_of_le_of_lt (measure_mono hsub) hf
    · exact lt_of_le_of_lt (measure_mono hsub) ht
  let g_dom : ℝ × ℝ → ℝ := fun p =>
    Kd ^ 2 * (W ^ (-(1 / 8 : ℝ)) * (3 * sliverMajorant d p) +
      T2 ^ (-(1 / 8 : ℝ)) * (sliverMajorant d p + sliverMajorant d p.swap))
  have hswap_int : Integrable (fun p : ℝ × ℝ => sliverMajorant d p.swap) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr (integrable_sliverMajorant hd)
  have hswap_eq : ∫ p : ℝ × ℝ, sliverMajorant d p.swap = Imaj :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding (sliverMajorant d)
  have hg_int : Integrable g_dom := by
    have hm := integrable_sliverMajorant hd
    exact (((hm.const_mul 3).const_mul (W ^ (-(1 / 8 : ℝ)))).add
      ((hm.add hswap_int).const_mul (T2 ^ (-(1 / 8 : ℝ))))).const_mul (Kd ^ 2)
  have hg_nn : ∀ p : ℝ × ℝ, 0 ≤ g_dom p := fun p => by
    dsimp [g_dom]
    have h1 := sliverMajorant_nonneg d p
    have h2 := sliverMajorant_nonneg d p.swap
    positivity
  have hae_good : ∀ᵐ p : ℝ × ℝ ∂volume,
      p.1 ≠ p.2 ∧ p.2 ^ 2 - (d : ℝ) ≠ 0 ∧ p.1 ^ 2 - (d : ℝ) ≠ 0 := by
    have hN_uv := volume_diag_union_roots_zero d
    have hN_u : (volume : Measure (ℝ × ℝ)) ({u : ℝ | u ^ 2 - (d : ℝ) = 0} ×ˢ (univ : Set ℝ)) = 0 := by
      change (volume.prod volume) ({u : ℝ | u ^ 2 - (d : ℝ) = 0} ×ˢ (univ : Set ℝ)) = 0
      rw [Measure.prod_prod, volume_roots_sq_eq_zero d, zero_mul]
    rw [ae_iff]
    have hsub : {p : ℝ × ℝ | ¬ (p.1 ≠ p.2 ∧ p.2 ^ 2 - (d : ℝ) ≠ 0 ∧ p.1 ^ 2 - (d : ℝ) ≠ 0)} ⊆
        {p : ℝ × ℝ | p.1 = p.2 ∨ p.2 ^ 2 - (d : ℝ) = 0} ∪
          ({u : ℝ | u ^ 2 - (d : ℝ) = 0} ×ˢ (univ : Set ℝ)) := by
      rintro ⟨u, v⟩ h
      change ¬ (u ≠ v ∧ v ^ 2 - (d : ℝ) ≠ 0 ∧ u ^ 2 - (d : ℝ) ≠ 0) at h
      by_cases h1 : u = v
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : v ^ 2 - (d : ℝ) = 0
        · exact Or.inl (Or.inr h2)
        · have h3 : u ^ 2 - (d : ℝ) = 0 := by tauto
          exact Or.inr ⟨h3, trivial⟩
    exact measure_mono_null hsub (measure_union_null hN_uv hN_u)
  have hvol_le : volume (Cone3DBad k d posSign W T2) ≤
      ENNReal.ofReal (∫ p : ℝ × ℝ, g_dom p) := by
    rw [volume_eq_lintegral_proj (measurableSet_Cone3DBad k d posSign W T2)
      (fun z hz => hz.1.1),
      ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_good] with ⟨u, v⟩ ⟨huv, hv_sq, hu_sq⟩
    set D : ℝ := chamberDenom k d u v
    set D0 : ℝ := chamberDenom 0 d u v
    have huv_pos : 0 < |u - v| := abs_pos.mpr (sub_ne_zero.mpr huv)
    have hvsq_pos : 0 < |v ^ 2 - (d : ℝ)| := abs_pos.mpr hv_sq
    have husq_pos : 0 < |u ^ 2 - (d : ℝ)| := abs_pos.mpr hu_sq
    have hD_pos : 0 < D := by
      have hphi : |u - v| ≤ D := by
        fin_cases k <;> {
          dsimp [D]; unfold chamberDenom; dsimp only
          exact le_trans (le_max_left _ _) (le_max_left _ _)
        }
      exact lt_of_lt_of_le huv_pos hphi
    have hD0_pos : 0 < D0 := by
      dsimp [D0]; rw [chamberDenom_zero_eq]
      exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (lt_of_lt_of_le huv_pos (le_max_right _ _))
    have hD0_le_Kd : Kd⁻¹ * D0 ≤ D := by
      have h := chamberDenom_zero_le_mul k d u v
      calc Kd⁻¹ * D0 ≤ Kd⁻¹ * (Kd * D) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hKd_pos.le)
        _ = D := inv_mul_cancel_left₀ hKd_pos.ne' D
    have hD_rpow_le : ∀ θ : ℝ, 7 / 8 ≤ θ → θ ≤ 17 / 16 →
        D ^ (-θ) ≤ Kd ^ 2 * (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ))) := by
      intro θ hθ1 hθ2
      have h1 := rpow_neg_anti (by positivity : 0 < Kd⁻¹ * D0) hD0_le_Kd (by linarith : 0 ≤ θ)
      have hrew : (Kd⁻¹ * D0) ^ (-θ) = Kd ^ θ * D0 ^ (-θ) := by
        rw [Real.mul_rpow (by positivity) hD0_pos.le,
          Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
      rw [hrew] at h1
      have hKd_pow : Kd ^ θ ≤ Kd ^ 2 := by
        rw [← Real.rpow_natCast Kd 2]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
      have hsum := rpow_neg_le_sum_7_8_17_16 hD0_pos.le hθ1 hθ2
      calc D ^ (-θ) ≤ Kd ^ θ * D0 ^ (-θ) := h1
        _ ≤ Kd ^ 2 * (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ))) :=
            mul_le_mul hKd_pow hsum (by positivity) (by positivity)
    set R : ℝ := D ^ (-(1 / 3 : ℝ))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos hD_pos _
    have hR3 : R ^ 3 = D⁻¹ := by
      dsimp [R]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hD_pos.le]; norm_num
      exact Real.rpow_neg_one D
    let f_ind : ℝ → ℝ → ℝ≥0∞ := fun B z0 =>
      if 0 < z0 ∧ z0 ≤ B then ENNReal.ofReal (z0 ^ 2) else 0
    let f2_ind : ℝ → ℝ≥0∞ := fun z0 =>
      if D < W ^ (-3 : ℝ) then f_ind R z0 else 0
    let R1 : ℝ := min (W⁻¹) R
    let R3 : ℝ := min ((W * |u - v|)⁻¹) R
    let R4 : ℝ := min ((T2 * |u - v| * |v ^ 2 - (d : ℝ)|) ^ (-(1 / 3 : ℝ))) R
    let R5 : ℝ := min ((T2 * |u - v| * |u ^ 2 - (d : ℝ)|) ^ (-(1 / 3 : ℝ))) R
    have hpt : ∀ z0 : ℝ,
        (if 0 < z0 ∧ (z0, (z0 * u, z0 * v)) ∈ Cone3DBad k d posSign W T2
          then ENNReal.ofReal (z0 ^ 2) else 0) ≤
        f_ind R1 z0 + (f2_ind z0 + (f_ind R3 z0 + (f_ind R4 z0 + f_ind R5 z0))) := by
      intro z0
      by_cases hbad : 0 < z0 ∧ (z0, (z0 * u, z0 * v)) ∈ Cone3DBad k d posSign W T2
      · rw [if_pos hbad]
        rcases hbad with ⟨hz0, hcone, hcases⟩
        have hz_le_R : z0 ≤ R := by
          have hch := hcone.2.2
          rw [coneHeight3D_scale k d hz0.le u v] at hch
          have hz3 : z0 ^ 3 ≤ R ^ 3 := by
            calc z0 ^ 3 = (z0 ^ 3 * D) * D⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hD_pos.ne', mul_one]
              _ ≤ 1 * D⁻¹ := mul_le_mul_of_nonneg_right hch (inv_nonneg.mpr hD_pos.le)
              _ = R ^ 3 := by rw [one_mul, hR3]
          by_contra hgt
          linarith [pow_lt_pow_left₀ (lt_of_not_ge hgt) hR_pos.le (n := 3) (by norm_num)]
        rcases hcases with hc1 | hc2 | hc3 | hc4 | hc5
        · have h1 : 0 < z0 ∧ z0 ≤ R1 := ⟨hz0, le_min hc1.le hz_le_R⟩
          have hev : f_ind R1 z0 = ENNReal.ofReal (z0 ^ 2) := if_pos h1
          rw [← hev]; exact le_self_add
        · have hDW : D < W ^ (-3 : ℝ) := by
            have hW_lt_R : W < R := lt_of_lt_of_le hc2 hz_le_R
            have hW3 : W ^ 3 < R ^ 3 := pow_lt_pow_left₀ hW_lt_R hW_pos.le (by norm_num)
            rw [hR3] at hW3
            rw [Real.rpow_neg hW_pos.le, show W ^ (3 : ℝ) = W ^ 3 by norm_cast]
            calc D = (D⁻¹)⁻¹ := (inv_inv D).symm
              _ < (W ^ 3)⁻¹ := inv_strictAnti₀ (pow_pos hW_pos 3) hW3
          have hev : f2_ind z0 = ENNReal.ofReal (z0 ^ 2) := by
            dsimp [f2_ind, f_ind]; rw [if_pos hDW, if_pos ⟨hz0, hz_le_R⟩]
          rw [← hev]; exact le_add_of_le_right le_self_add
        · have hdiff_z : |z0 * u - z0 * v| = z0 * |u - v| := by
            rw [← mul_sub, abs_mul, abs_of_pos hz0]
          rw [hdiff_z] at hc3
          have hz_le3 : z0 ≤ (W * |u - v|)⁻¹ := by
            have hmul : z0 * (W * |u - v|) ≤ 1 := by
              calc z0 * (W * |u - v|) = W * (z0 * |u - v|) := by ring
                _ ≤ W * W⁻¹ := mul_le_mul_of_nonneg_left hc3.le hW_pos.le
                _ = 1 := mul_inv_cancel₀ hW_pos.ne'
            have hWu_pos : 0 < W * |u - v| := mul_pos hW_pos huv_pos
            calc z0 = (z0 * (W * |u - v|)) * (W * |u - v|)⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hWu_pos.ne', mul_one]
              _ ≤ 1 * (W * |u - v|)⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hWu_pos.le)
              _ = (W * |u - v|)⁻¹ := one_mul _
          have hev : f_ind R3 z0 = ENNReal.ofReal (z0 ^ 2) := if_pos ⟨hz0, le_min hz_le3 hz_le_R⟩
          rw [← hev]; exact le_add_of_le_right (le_add_of_le_right le_self_add)
        · have hrew4 : |z0 * u - z0 * v| * |(z0 * v) ^ 2 - (d : ℝ) * z0 ^ 2| =
              z0 ^ 3 * (|u - v| * |v ^ 2 - (d : ℝ)|) := by
            have : (z0 * v) ^ 2 - (d : ℝ) * z0 ^ 2 = z0 ^ 2 * (v ^ 2 - (d : ℝ)) := by ring
            rw [← mul_sub, this, abs_mul, abs_mul, abs_pow, abs_of_pos hz0]; ring
          rw [hrew4] at hc4
          set A4 : ℝ := T2 * |u - v| * |v ^ 2 - (d : ℝ)|
          have hA4_pos : 0 < A4 := by dsimp [A4]; positivity
          have hz3_le4 : z0 ^ 3 ≤ A4⁻¹ := by
            have hmul : z0 ^ 3 * A4 ≤ 1 := by
              dsimp [A4]
              calc z0 ^ 3 * (T2 * |u - v| * |v ^ 2 - (d : ℝ)|)
                  = T2 * (z0 ^ 3 * (|u - v| * |v ^ 2 - (d : ℝ)|)) := by ring
                _ ≤ T2 * T2⁻¹ := mul_le_mul_of_nonneg_left hc4 hT2_pos.le
                _ = 1 := mul_inv_cancel₀ hT2_pos.ne'
            calc z0 ^ 3 = (z0 ^ 3 * A4) * A4⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hA4_pos.ne', mul_one]
              _ ≤ 1 * A4⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hA4_pos.le)
              _ = A4⁻¹ := one_mul _
          have hz_le4 : z0 ≤ A4 ^ (-(1 / 3 : ℝ)) := by
            have hcube : (A4 ^ (-(1 / 3 : ℝ))) ^ 3 = A4⁻¹ := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hA4_pos.le]; norm_num
              exact Real.rpow_neg_one A4
            rw [← hcube] at hz3_le4
            by_contra hgt
            linarith [pow_lt_pow_left₀ (lt_of_not_ge hgt) (Real.rpow_nonneg hA4_pos.le _)
              (n := 3) (by norm_num)]
          have hev : f_ind R4 z0 = ENNReal.ofReal (z0 ^ 2) := if_pos ⟨hz0, le_min hz_le4 hz_le_R⟩
          rw [← hev]
          exact le_add_of_le_right (le_add_of_le_right (le_add_of_le_right le_self_add))
        · have hrew5 : |z0 * u - z0 * v| * |(z0 * u) ^ 2 - (d : ℝ) * z0 ^ 2| =
              z0 ^ 3 * (|u - v| * |u ^ 2 - (d : ℝ)|) := by
            have : (z0 * u) ^ 2 - (d : ℝ) * z0 ^ 2 = z0 ^ 2 * (u ^ 2 - (d : ℝ)) := by ring
            rw [← mul_sub, this, abs_mul, abs_mul, abs_pow, abs_of_pos hz0]; ring
          rw [hrew5] at hc5
          set A5 : ℝ := T2 * |u - v| * |u ^ 2 - (d : ℝ)|
          have hA5_pos : 0 < A5 := by dsimp [A5]; positivity
          have hz3_le5 : z0 ^ 3 ≤ A5⁻¹ := by
            have hmul : z0 ^ 3 * A5 ≤ 1 := by
              dsimp [A5]
              calc z0 ^ 3 * (T2 * |u - v| * |u ^ 2 - (d : ℝ)|)
                  = T2 * (z0 ^ 3 * (|u - v| * |u ^ 2 - (d : ℝ)|)) := by ring
                _ ≤ T2 * T2⁻¹ := mul_le_mul_of_nonneg_left hc5 hT2_pos.le
                _ = 1 := mul_inv_cancel₀ hT2_pos.ne'
            calc z0 ^ 3 = (z0 ^ 3 * A5) * A5⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ hA5_pos.ne', mul_one]
              _ ≤ 1 * A5⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hA5_pos.le)
              _ = A5⁻¹ := one_mul _
          have hz_le5 : z0 ≤ A5 ^ (-(1 / 3 : ℝ)) := by
            have hcube : (A5 ^ (-(1 / 3 : ℝ))) ^ 3 = A5⁻¹ := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hA5_pos.le]; norm_num
              exact Real.rpow_neg_one A5
            rw [← hcube] at hz3_le5
            by_contra hgt
            linarith [pow_lt_pow_left₀ (lt_of_not_ge hgt) (Real.rpow_nonneg hA5_pos.le _)
              (n := 3) (by norm_num)]
          have hev : f_ind R5 z0 = ENNReal.ofReal (z0 ^ 2) := if_pos ⟨hz0, le_min hz_le5 hz_le_R⟩
          rw [← hev]
          exact le_add_of_le_right (le_add_of_le_right (le_add_of_le_right le_add_self))
      · rw [if_neg hbad]; exact bot_le
    refine le_trans (lintegral_mono hpt) ?_
    have hm_ind : ∀ B : ℝ, Measurable (f_ind B) := fun B =>
      Measurable.ite (measurableSet_Ioi.inter measurableSet_Iic)
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)) measurable_const
    have hm2 : Measurable f2_ind := by
      dsimp [f2_ind]
      by_cases h : D < W ^ (-3 : ℝ)
      · simp_rw [if_pos h]; exact hm_ind R
      · simp_rw [if_neg h]; exact measurable_const
    rw [lintegral_add_left (hm_ind R1),
      lintegral_add_left hm2,
      lintegral_add_left (hm_ind R3),
      lintegral_add_left (hm_ind R4)]
    dsimp [f_ind]
    rw [lintegral_z0_sq_Ioc (le_min (by positivity) hR_pos.le),
      lintegral_z0_sq_Ioc (le_min (by positivity) hR_pos.le),
      lintegral_z0_sq_Ioc (le_min (by positivity) hR_pos.le),
      lintegral_z0_sq_Ioc (le_min (by positivity) hR_pos.le)]
    have hl2 : (∫⁻ z0 : ℝ, f2_ind z0) =
        ENNReal.ofReal (if D < W ^ (-3 : ℝ) then R ^ 3 / 3 else 0) := by
      dsimp [f2_ind, f_ind]
      by_cases h : D < W ^ (-3 : ℝ)
      · simp_rw [if_pos h]; exact lintegral_z0_sq_Ioc hR_pos.le
      · simp_rw [if_neg h]; simp
    rw [hl2]
    have hnn2 : 0 ≤ (if D < W ^ (-3 : ℝ) then R ^ 3 / 3 else 0) := by
      split_ifs <;> positivity
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add hnn2 (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcube_min : ∀ a : ℝ, 0 ≤ a → (min a R) ^ 3 ≤ min (a ^ 3) (D⁻¹) := by
      intro a ha
      rw [← hR3]
      exact le_min (pow_le_pow_left₀ (le_min ha hR_pos.le) (min_le_left _ _) 3)
        (pow_le_pow_left₀ (le_min ha hR_pos.le) (min_le_right _ _) 3)
    have hf1_nn : 1 ≤ (1 + |u - v| ^ (-(1 / 8 : ℝ))) * (1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) :=
      one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (Real.rpow_nonneg huv_pos.le _))
        (le_add_of_nonneg_right (Real.rpow_nonneg hvsq_pos.le _))
    have hT1 : R1 ^ 3 / 3 ≤ Kd ^ 2 * W ^ (-(1 / 8 : ℝ)) * sliverMajorant d (u, v) := by
      have hc := le_trans (hcube_min (W⁻¹) (by positivity))
        (min_le_rpow_convex (by positivity) (inv_pos.mpr hD_pos) (θ := 1 / 8)
          (by norm_num) (by norm_num))
      have hrew : ((W⁻¹) ^ 3) ^ (1 / 8 : ℝ) * (D⁻¹) ^ (1 - (1 / 8 : ℝ)) =
          W ^ (-(3 / 8 : ℝ)) * D ^ (-(7 / 8 : ℝ)) := by
        rw [← Real.rpow_natCast (W⁻¹) 3, ← Real.rpow_mul (by positivity),
          Real.inv_rpow hW_pos.le, ← Real.rpow_neg hW_pos.le,
          Real.inv_rpow hD_pos.le, ← Real.rpow_neg hD_pos.le]
        norm_num
      rw [hrew] at hc
      have hW38 : W ^ (-(3 / 8 : ℝ)) ≤ W ^ (-(1 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
      have hD78 := hD_rpow_le (7 / 8) le_rfl (by norm_num)
      have hprod := mul_le_mul hW38 hD78 (by positivity) (by positivity)
      unfold sliverMajorant; dsimp only
      have h1 : R1 ^ 3 / 3 ≤ R1 ^ 3 := by
        linarith [pow_nonneg (le_min (inv_nonneg.mpr hW_pos.le) hR_pos.le) 3]
      calc R1 ^ 3 / 3 ≤ W ^ (-(1 / 8 : ℝ)) * (Kd ^ 2 * (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)))) :=
            le_trans h1 (le_trans hc hprod)
        _ = Kd ^ 2 * W ^ (-(1 / 8 : ℝ)) * (1 * (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hf1_nn (by positivity)) (by positivity)
    have hT2_bound : (if D < W ^ (-3 : ℝ) then R ^ 3 / 3 else 0) ≤
        Kd ^ 2 * W ^ (-(1 / 8 : ℝ)) * sliverMajorant d (u, v) := by
      split_ifs with hDW
      · have hr : 1 ≤ (W ^ (-3 : ℝ)) ^ (1 / 16 : ℝ) * D ^ (-(1 / 16 : ℝ)) :=
          one_le_const_mul_rpow_neg hD_pos hDW.le (p := 1 / 16) (by norm_num)
        have hW316 : (W ^ (-3 : ℝ)) ^ (1 / 16 : ℝ) ≤ W ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_mul hW_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
        have hD17 : D⁻¹ ≤ W ^ (-(1 / 8 : ℝ)) * D ^ (-(17 / 16 : ℝ)) := by
          calc D⁻¹ = 1 * D ^ (-1 : ℝ) := by rw [one_mul, Real.rpow_neg_one]
            _ ≤ ((W ^ (-3 : ℝ)) ^ (1 / 16 : ℝ) * D ^ (-(1 / 16 : ℝ))) * D ^ (-1 : ℝ) :=
                mul_le_mul_of_nonneg_right hr (by positivity)
            _ = (W ^ (-3 : ℝ)) ^ (1 / 16 : ℝ) * (D ^ (-(1 / 16 : ℝ)) * D ^ (-1 : ℝ)) := by ring
            _ = (W ^ (-3 : ℝ)) ^ (1 / 16 : ℝ) * D ^ (-(17 / 16 : ℝ)) := by
                rw [← Real.rpow_add hD_pos]; norm_num
            _ ≤ W ^ (-(1 / 8 : ℝ)) * D ^ (-(17 / 16 : ℝ)) :=
                mul_le_mul_of_nonneg_right hW316 (by positivity)
        have hD_fin := le_trans hD17
          (mul_le_mul_of_nonneg_left (hD_rpow_le (17 / 16) (by norm_num) le_rfl) (by positivity))
        rw [hR3]
        unfold sliverMajorant; dsimp only
        calc D⁻¹ / 3 ≤ D⁻¹ := by linarith [inv_pos.mpr hD_pos]
          _ ≤ W ^ (-(1 / 8 : ℝ)) * (Kd ^ 2 * (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)))) := hD_fin
          _ = Kd ^ 2 * W ^ (-(1 / 8 : ℝ)) * (1 * (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hf1_nn (by positivity)) (by positivity)
      · have := sliverMajorant_nonneg d (u, v); positivity
    have hT3 : R3 ^ 3 / 3 ≤ Kd ^ 2 * W ^ (-(1 / 8 : ℝ)) * sliverMajorant d (u, v) := by
      have hc := le_trans (hcube_min ((W * |u - v|)⁻¹) (by positivity))
        (min_le_rpow_convex (by positivity) (inv_pos.mpr hD_pos) (θ := 1 / 24)
          (by norm_num) (by norm_num))
      have hrew : (((W * |u - v|)⁻¹) ^ 3) ^ (1 / 24 : ℝ) * (D⁻¹) ^ (1 - (1 / 24 : ℝ)) =
          W ^ (-(1 / 8 : ℝ)) * |u - v| ^ (-(1 / 8 : ℝ)) * D ^ (-(23 / 24 : ℝ)) := by
        rw [← Real.rpow_natCast ((W * |u - v|)⁻¹) 3, ← Real.rpow_mul (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          Real.mul_rpow hW_pos.le huv_pos.le,
          Real.inv_rpow hD_pos.le, ← Real.rpow_neg hD_pos.le]
        norm_num
      rw [hrew] at hc
      have hD23 := hD_rpow_le (23 / 24) (by norm_num) (by norm_num)
      have h1 : R3 ^ 3 / 3 ≤ R3 ^ 3 := by
        linarith [pow_nonneg (le_min (by positivity : 0 ≤ (W * |u - v|)⁻¹) hR_pos.le) 3]
      have hu_le : |u - v| ^ (-(1 / 8 : ℝ)) ≤
          (1 + |u - v| ^ (-(1 / 8 : ℝ))) * (1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) := by
        calc |u - v| ^ (-(1 / 8 : ℝ))
            ≤ (1 + |u - v| ^ (-(1 / 8 : ℝ))) * 1 := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (Real.rpow_nonneg hvsq_pos.le _)) (by positivity)
      unfold sliverMajorant; dsimp only
      calc R3 ^ 3 / 3
          ≤ W ^ (-(1 / 8 : ℝ)) * |u - v| ^ (-(1 / 8 : ℝ)) *
              (Kd ^ 2 * (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)))) :=
            le_trans h1 (le_trans hc (mul_le_mul_of_nonneg_left hD23 (by positivity)))
        _ = Kd ^ 2 * W ^ (-(1 / 8 : ℝ)) *
              (|u - v| ^ (-(1 / 8 : ℝ)) * (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hu_le (by positivity)) (by positivity)
    have hT4 : R4 ^ 3 / 3 ≤ Kd ^ 2 * T2 ^ (-(1 / 8 : ℝ)) * sliverMajorant d (u, v) := by
      set A4 : ℝ := T2 * |u - v| * |v ^ 2 - (d : ℝ)|
      have hA4_pos : 0 < A4 := by dsimp [A4]; positivity
      have hA4_cube : (A4 ^ (-(1 / 3 : ℝ))) ^ 3 = A4⁻¹ := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hA4_pos.le]; norm_num
        exact Real.rpow_neg_one A4
      have hc := hcube_min (A4 ^ (-(1 / 3 : ℝ))) (by positivity)
      rw [hA4_cube] at hc
      have hc2 := le_trans hc (min_le_rpow_convex (inv_pos.mpr hA4_pos) (inv_pos.mpr hD_pos)
        (θ := 1 / 8) (by norm_num) (by norm_num))
      have hrew : (A4⁻¹) ^ (1 / 8 : ℝ) * (D⁻¹) ^ (1 - (1 / 8 : ℝ)) =
          T2 ^ (-(1 / 8 : ℝ)) * (|u - v| ^ (-(1 / 8 : ℝ)) * |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
            D ^ (-(7 / 8 : ℝ)) := by
        dsimp [A4]
        have hexp78 : -(1 - (1 / 8 : ℝ)) = -(7 / 8 : ℝ) := by norm_num
        rw [Real.inv_rpow hA4_pos.le, ← Real.rpow_neg hA4_pos.le,
          Real.mul_rpow (by positivity) hvsq_pos.le,
          Real.mul_rpow hT2_pos.le huv_pos.le,
          Real.inv_rpow hD_pos.le, ← Real.rpow_neg hD_pos.le, hexp78]
        ring
      rw [hrew] at hc2
      have hD78 := hD_rpow_le (7 / 8) le_rfl (by norm_num)
      have huv_le : |u - v| ^ (-(1 / 8 : ℝ)) * |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) ≤
          (1 + |u - v| ^ (-(1 / 8 : ℝ))) * (1 + |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) :=
        mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
          (by positivity) (by positivity)
      have h1 : R4 ^ 3 / 3 ≤ R4 ^ 3 := by
        have hR4_nn : 0 ≤ R4 := le_min (Real.rpow_nonneg hA4_pos.le (-(1 / 3 : ℝ))) hR_pos.le
        linarith [pow_nonneg hR4_nn 3]
      unfold sliverMajorant; dsimp only
      calc R4 ^ 3 / 3
          ≤ T2 ^ (-(1 / 8 : ℝ)) * (|u - v| ^ (-(1 / 8 : ℝ)) * |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
              (Kd ^ 2 * (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)))) :=
            le_trans h1 (le_trans hc2 (mul_le_mul_of_nonneg_left hD78 (by positivity)))
        _ = Kd ^ 2 * T2 ^ (-(1 / 8 : ℝ)) *
              ((|u - v| ^ (-(1 / 8 : ℝ)) * |v ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
                (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right huv_le (by positivity)) (by positivity)
    have hT5 : R5 ^ 3 / 3 ≤ Kd ^ 2 * T2 ^ (-(1 / 8 : ℝ)) * sliverMajorant d (v, u) := by
      set A5 : ℝ := T2 * |u - v| * |u ^ 2 - (d : ℝ)|
      have hA5_pos : 0 < A5 := by dsimp [A5]; positivity
      have hA5_cube : (A5 ^ (-(1 / 3 : ℝ))) ^ 3 = A5⁻¹ := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hA5_pos.le]; norm_num
        exact Real.rpow_neg_one A5
      have hc := hcube_min (A5 ^ (-(1 / 3 : ℝ))) (by positivity)
      rw [hA5_cube] at hc
      have hc2 := le_trans hc (min_le_rpow_convex (inv_pos.mpr hA5_pos) (inv_pos.mpr hD_pos)
        (θ := 1 / 8) (by norm_num) (by norm_num))
      have hrew : (A5⁻¹) ^ (1 / 8 : ℝ) * (D⁻¹) ^ (1 - (1 / 8 : ℝ)) =
          T2 ^ (-(1 / 8 : ℝ)) * (|v - u| ^ (-(1 / 8 : ℝ)) * |u ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
            D ^ (-(7 / 8 : ℝ)) := by
        dsimp [A5]
        have hexp78 : -(1 - (1 / 8 : ℝ)) = -(7 / 8 : ℝ) := by norm_num
        rw [Real.inv_rpow hA5_pos.le, ← Real.rpow_neg hA5_pos.le,
          Real.mul_rpow (by positivity) husq_pos.le,
          Real.mul_rpow hT2_pos.le huv_pos.le, abs_sub_comm u v,
          Real.inv_rpow hD_pos.le, ← Real.rpow_neg hD_pos.le, hexp78]
        ring
      rw [hrew] at hc2
      have hD0_symm : chamberDenom 0 d v u = D0 := by
        dsimp [D0]; rw [chamberDenom_zero_eq, chamberDenom_zero_eq,
          max_comm |v| |u|, mul_comm v u, abs_sub_comm v u]
      have hD78 := hD_rpow_le (7 / 8) le_rfl (by norm_num)
      have huv_le : |v - u| ^ (-(1 / 8 : ℝ)) * |u ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ)) ≤
          (1 + |v - u| ^ (-(1 / 8 : ℝ))) * (1 + |u ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) :=
        mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
          (by positivity) (by positivity)
      have h1 : R5 ^ 3 / 3 ≤ R5 ^ 3 := by
        have hR5_nn : 0 ≤ R5 := le_min (Real.rpow_nonneg hA5_pos.le (-(1 / 3 : ℝ))) hR_pos.le
        linarith [pow_nonneg hR5_nn 3]
      unfold sliverMajorant; dsimp only; rw [hD0_symm]
      calc R5 ^ 3 / 3
          ≤ T2 ^ (-(1 / 8 : ℝ)) * (|v - u| ^ (-(1 / 8 : ℝ)) * |u ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
              (Kd ^ 2 * (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)))) :=
            le_trans h1 (le_trans hc2 (mul_le_mul_of_nonneg_left hD78 (by positivity)))
        _ = Kd ^ 2 * T2 ^ (-(1 / 8 : ℝ)) *
              ((|v - u| ^ (-(1 / 8 : ℝ)) * |u ^ 2 - (d : ℝ)| ^ (-(1 / 8 : ℝ))) *
                (D0 ^ (-(7 / 8 : ℝ)) + D0 ^ (-(17 / 16 : ℝ)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right huv_le (by positivity)) (by positivity)
    dsimp [g_dom]
    linarith
  have hreal_le : volume.real (Cone3DBad k d posSign W T2) ≤ ∫ p : ℝ × ℝ, g_dom p := by
    rw [Measure.real]
    exact (ENNReal.toReal_le_toReal hbad_fin.ne ENNReal.ofReal_ne_top).mpr hvol_le |>.trans
      (by rw [ENNReal.toReal_ofReal (integral_nonneg hg_nn)])
  have hint_eval : ∫ p : ℝ × ℝ, g_dom p =
      Kd ^ 2 * (W ^ (-(1 / 8 : ℝ)) * (3 * Imaj) + T2 ^ (-(1 / 8 : ℝ)) * (2 * Imaj)) := by
    have hm := integrable_sliverMajorant hd
    have hpart1 : Integrable fun p : ℝ × ℝ => W ^ (-(1 / 8 : ℝ)) * (3 * sliverMajorant d p) :=
      (hm.const_mul 3).const_mul _
    have hpart2 : Integrable fun p : ℝ × ℝ =>
        T2 ^ (-(1 / 8 : ℝ)) * (sliverMajorant d p + sliverMajorant d p.swap) :=
      (hm.add hswap_int).const_mul _
    dsimp [g_dom]
    rw [integral_const_mul, integral_add hpart1 hpart2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add hm hswap_int, hswap_eq]
    ring
  rw [hint_eval] at hreal_le
  have hW_nn : 0 ≤ W ^ (-(1 / 8 : ℝ)) := by positivity
  have hT2_nn : 0 ≤ T2 ^ (-(1 / 8 : ℝ)) := by positivity
  have hKd2_nn : 0 ≤ Kd ^ 2 := sq_nonneg Kd
  have hdiff_nn : 0 ≤ 3 * Kd ^ 2 * (Imaj + 1) * (W ^ (-(1 / 8 : ℝ)) + T2 ^ (-(1 / 8 : ℝ))) -
      Kd ^ 2 * (W ^ (-(1 / 8 : ℝ)) * (3 * Imaj) + T2 ^ (-(1 / 8 : ℝ)) * (2 * Imaj)) := by
    have heq_alg : 3 * Kd ^ 2 * (Imaj + 1) * (W ^ (-(1 / 8 : ℝ)) + T2 ^ (-(1 / 8 : ℝ))) -
        Kd ^ 2 * (W ^ (-(1 / 8 : ℝ)) * (3 * Imaj) + T2 ^ (-(1 / 8 : ℝ)) * (2 * Imaj)) =
      Kd ^ 2 * (3 * W ^ (-(1 / 8 : ℝ)) + T2 ^ (-(1 / 8 : ℝ)) * (Imaj + 3)) := by ring
    rw [heq_alg]
    positivity
  linarith

end QuinticDelPezzoManin
