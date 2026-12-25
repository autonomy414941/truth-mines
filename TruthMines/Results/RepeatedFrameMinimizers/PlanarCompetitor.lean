module

public import TruthMines.Results.RepeatedFrameMinimizers.Defs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A two-line tilt and its bisector

Take `k` copies each of two unit vectors with inner product `-a`, and one more vector
on their internal bisector. Applying convex interpolation in the exponent to the energy
formula at `a = 1/(2k)` gives a uniform interval of strict improvement.
-/

@[expose] public section

namespace TruthMines.Results.RepeatedFrameMinimizers

open scoped RealInnerProductSpace

private lemma power_interpolation {t p : ℝ} (ht : 0 < t) (hp : 3 / 2 ≤ p) (hp' : p ≤ 2) :
    t ^ p ≤ t ^ (2 : ℕ) + 2 * (2 - p) * (t * Real.sqrt t - t ^ (2 : ℕ)) := by
  have hc := (convexOn_rpow_left ht).2 (Set.mem_univ (3 / 2 : ℝ)) (Set.mem_univ 2)
    (show 0 ≤ 2 * (2 - p) by linarith) (show 0 ≤ 2 * p - 3 by linarith) (by ring)
  simp only [smul_eq_mul] at hc
  rw [show 2 * (2 - p) * (3 / 2) + (2 * p - 3) * 2 = p by ring,
      show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow, Real.rpow_two] at hc
  linarith

private lemma small_overlap_bound {t p : ℝ} (ht : 0 < t) (hp : 3 / 2 ≤ p) (hp' : p ≤ 2) :
    t ^ p ≤ t ^ (2 : ℕ) + (2 - p) * t / 2 := by
  have h : Real.sqrt t - t ≤ 1 / 4 := by
    nlinarith [Real.sq_sqrt ht.le, sq_nonneg (Real.sqrt t - 1 / 2)]
  have he : t * Real.sqrt t - t ^ (2 : ℕ) ≤ t / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  linarith only [power_interpolation ht hp hp', mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hp')]

private lemma bisector_bound {t p : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hp : 3 / 2 ≤ p) (hp' : p < 2) :
    t ^ p < t ^ (2 : ℕ) + (2 - p) / 4 := by
  have h : Real.sqrt t < (1 + t) / 2 := by
    nlinarith [Real.sq_sqrt ht.le, sq_pos_of_ne_zero (sub_ne_zero.mpr ht'.ne)]
  have he : t * Real.sqrt t - t ^ (2 : ℕ) < 1 / 8 := by
    nlinarith [mul_lt_mul_of_pos_left h ht, sq_nonneg (t - 1 / 2)]
  linarith only [power_interpolation ht hp hp'.le,
    mul_lt_mul_of_pos_left he (sub_pos.mpr hp')]

/-- Energy formula for the tilt family, with all pairs ordered and the diagonal included. -/
theorem planar_tilt_energy (k : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (p : ℝ) :
    ∃ X : Fin (2 * k + 1) → EuclideanSpace ℝ (Fin 2), IsUnitConfig X ∧
      framePotential p X = 2 * (k : ℝ) ^ 2 + 1 + 2 * (k : ℝ) ^ 2 * a ^ p +
        4 * (k : ℝ) * (Real.sqrt ((1 - a) / 2)) ^ p := by
  let c := Real.sqrt ((1 - a) / 2)
  let s := Real.sqrt ((1 + a) / 2)
  have hc : c ^ 2 = (1 - a) / 2 := Real.sq_sqrt (by linarith)
  have hs : s ^ 2 = (1 + a) / 2 := Real.sq_sqrt (by linarith)
  let x : EuclideanSpace ℝ (Fin 2) := !₂[c, s]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[c, -s]
  let z : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hxx : ⟪x, x⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, dotProduct, Fin.sum_univ_two]
    nlinarith
  have hyy : ⟪y, y⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [y, dotProduct, Fin.sum_univ_two]
    nlinarith
  have hzz : ⟪z, z⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [z, dotProduct, Fin.sum_univ_two]
  have hxy : ⟪x, y⟫ = -a := by
    simp [x, y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    nlinarith
  have hxz : ⟪x, z⟫ = c := by
    simp [x, z, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hyz : ⟪y, z⟫ = c := by
    simp [y, z, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  let e : Fin (2 * k + 1) ≃ (Fin k ⊕ Fin k) ⊕ Unit :=
    Fintype.equivOfCardEq (by simp [two_mul])
  let Y : (Fin k ⊕ Fin k) ⊕ Unit → EuclideanSpace ℝ (Fin 2) :=
    Sum.elim (Sum.elim (fun _ ↦ x) (fun _ ↦ y)) (fun _ ↦ z)
  refine ⟨Y ∘ e, ?_, ?_⟩
  · intro i
    rw [norm_eq_sqrt_real_inner, Function.comp_apply]
    rcases e i with (i | i) | i <;> simp only [Y, Sum.elim_inl, Sum.elim_inr, hxx, hyy, hzz, Real.sqrt_one]
  · have hsum : ∀ f : ((Fin k ⊕ Fin k) ⊕ Unit) → ℝ,
        ∑ i, f (e i) = ∑ j, f j := fun f ↦ e.sum_comp f
    unfold framePotential
    simp only [Function.comp_apply]
    rw [hsum fun u ↦ ∑ j, ‖⟪Y u, Y (e j)⟫‖ ^ p]
    simp_rw [fun u ↦ hsum (fun v ↦ ‖⟪Y u, Y v⟫‖ ^ p)]
    have hyx := (real_inner_comm x y).trans hxy
    have hzx := (real_inner_comm x z).trans hxz
    have hzy := (real_inner_comm y z).trans hyz
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    simp only [Fintype.sum_sum_type, Y, Sum.elim_inl, Sum.elim_inr, hxx, hyy, hzz, hxy,
      hxz, hyz, hyx, hzx, hzy, Real.norm_eq_abs, abs_neg, abs_one, abs_of_pos ha,
      abs_of_nonneg hc0, Real.one_rpow]
    simp [c]
    ring

/-- An explicit strict competitor for `2 - 1/(3k) ≤ p < 2` in the plane. -/
theorem planar_tilt_improves (𝕜 : Type*) [RCLike 𝕜] {k : ℕ} (hk : 0 < k)
    {p : ℝ} (hp : 2 - 1 / (3 * (k : ℝ)) ≤ p) (hp' : p < 2) :
    ∃ X : Fin (2 * k + 1) → EuclideanSpace 𝕜 (Fin 2), IsUnitConfig X ∧
      framePotential p X < 2 * (k : ℝ) ^ 2 + 2 * k + 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  let a := 1 / (2 * (k : ℝ))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hpa : 3 / 2 ≤ p := by
    have h : 1 / (3 * (k : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  let c := Real.sqrt ((1 - a) / 2)
  have hc : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hc2 : c ^ 2 = (1 - a) / 2 := Real.sq_sqrt (by linarith)
  have hc' : c < 1 := by nlinarith
  obtain ⟨X, hX, he⟩ := planar_tilt_energy k ha ha' p
  refine ⟨embedRealConfig 𝕜 X, isUnitConfig_embedRealConfig hX, ?_⟩
  rw [framePotential_embedRealConfig, he]
  have hδ : (2 - p) * (3 * (k : ℝ)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (by linarith)
  have hA := mul_le_mul_of_nonneg_left (small_overlap_bound ha hpa hp'.le)
    (show 0 ≤ 2 * (k : ℝ) ^ 2 by positivity)
  have hC := mul_lt_mul_of_pos_left (bisector_bound hc hc' hpa hp')
    (show 0 < 4 * (k : ℝ) by positivity)
  rw [hc2] at hC
  change _ + 4 * (k : ℝ) * c ^ p < _
  have hid : 2 * (k : ℝ) ^ 2 * (a ^ 2 + (2 - p) * a / 2) +
      4 * (k : ℝ) * ((1 - a) / 2 + (2 - p) / 4) =
      2 * (k : ℝ) - 1 / 2 + (2 - p) * (3 * k) / 2 := by
    unfold a
    field_simp
    ring
  linarith only [hA, hC, hid, hδ]

end TruthMines.Results.RepeatedFrameMinimizers
