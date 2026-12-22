import TruthMines.NeumannSlicing.Cap
import TruthMines.NeumannSlicing.Entries
import TruthMines.NeumannSlicing.LatticeOverlap
import TruthMines.NeumannSlicing.Dimensions
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# A Neumann counting bound uniform in the dimension

For every bounded measurable set in every dimension `d ≥ 2` and every positive energy the
variational Neumann count is at least `27/50` of the Weyl term. The fractions `2/(d+2)` of
Kröger and `4 ω_{d-1} / ((d+1) ω_d)` of `neumann_slicing` tend to zero as `d` grows.
-/

open MeasureTheory Finset Module Filter Topology
open scoped Real InnerProductSpace Pointwise

noncomputable section
namespace TruthMines.NeumannSlicing

open NeumannCount

variable {n k : ℕ} {ι : Type*} [Fintype ι] {Ω : Set (Space (n+1))}

namespace Mesh

variable {M : Mesh} {N : ℝ} {m : ℕ} {q : ι → Fin n → ℝ}

/-- Trace of the square of the lowered potential of a cell. -/
theorem cellOp_sq_trace (hN : 0 < N) (hq : OnLattice N q) (hb : ∀ c, ∑ i, q c i ^ 2 ≤ 1)
    (hΩ : M.Covers N m Ω) {G : ℝ}
    (hG : ∀ k, ∑ p : ι × ι, (if q p.2 - q p.1 = k then
      (1 - ∑ i, q p.1 i * q p.2 i)^2 else 0) ≤ G) (j : ℕ) :
    reTrace (cellOp hΩ q j ∘ₗ cellOp hΩ q j) ≤
      ((2 * π * N)^n)⁻¹ * (G * (M.step * volume.real (Ω ∩ M.cell n j))) +
        M.shift^2 * Fintype.card ι := by
  set V := (2 * π * N)^n
  have hV : 0 < V := by positivity
  set T := potential hΩ q j
  have h1 : cellOp hΩ q j ∘ₗ cellOp hΩ q j = (((V⁻¹)^2 : ℝ) : ℂ) • (T ∘ₗ T) -
      ((2 * V⁻¹ * M.shift : ℝ) : ℂ) • T + ((M.shift^2 : ℝ) : ℂ) • LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp only [cellOp, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, V]
    push_cast
    module
  have h2 : reTrace (cellOp hΩ q j ∘ₗ cellOp hΩ q j) = (V⁻¹)^2 * reTrace (T ∘ₗ T) -
      2 * V⁻¹ * M.shift * reTrace T + M.shift^2 * Fintype.card ι := by
    rw [h1]
    simp only [reTrace, map_add, map_sub, map_smul, LinearMap.trace_id, smul_eq_mul,
      Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, finrank_euclideanSpace,
      Complex.natCast_re]
  have h3 : 0 ≤ reTrace T := by
    rw [potential_trace]
    exact mul_nonneg measureReal_nonneg (sum_nonneg fun c _ => by linarith [hb c])
  have h4 := mul_le_mul_of_nonneg_left (potential_sq_trace hN hq hΩ hG j)
    (show 0 ≤ (V⁻¹)^2 by positivity)
  have h5 : (V⁻¹)^2 * (G * (M.step * V * volume.real (Ω ∩ M.cell n j))) =
      V⁻¹ * (G * (M.step * volume.real (Ω ∩ M.cell n j))) := by
    field_simp
  have h6 : 0 ≤ 2 * V⁻¹ * M.shift * reTrace T := by
    have := M.shift_nonneg
    positivity
  rw [h2]
  linarith

end Mesh

/-- Coefficient of the mesh error after capping at speed `w`. -/
private def capError (w : ℝ) : ℝ :=
  6 * w⁻¹ + (w^3)⁻¹ + (11 + (2 * (w^2)⁻¹ + (w^4)⁻¹)^2) * w^2

open Mesh in
/-- One mesh and `J` copies, for the capped potential. -/
private lemma copies_cap {M : Mesh} {N : ℝ} {m : ℕ} {q : ι → Fin n → ℝ} (hN : 0 < N)
    (hq : OnLattice N q) (hb : ∀ c, ∑ i, q c i ^ 2 ≤ 1)
    (hm : MeasurableSet Ω) (hΩ : M.Covers N m Ω)
    (hθ : ∫ t in (0:ℝ)..1, M.θ.slope t ^ 2 ≤ 1 + M.step) (hs : M.step ≤ 1/12)
    (hk : ∀ S, Negative (fun a => (form hΩ q a a).re) S → finrank ℂ S ≤ k) {G : ℝ}
    (hG : ∀ k, ∑ p : ι × ι, (if q p.2 - q p.1 = k then
      (1 - ∑ i, q p.1 i * q p.2 i)^2 else 0) ≤ G) {w : ℝ} (hw : 0 < w)
    (hw1 : w * M.step ≤ 1) (J : ℕ) :
    J * (w⁻¹ * (((2 * π * N)^n)⁻¹ * (volume.real Ω * ∑ c, (1 - ∑ i, q c i ^ 2))) -
        (4 * w^3)⁻¹ * (((2 * π * N)^n)⁻¹ * (G * volume.real Ω)) * (1 + 4 * M.step)) ≤
      π * (J * k + Fintype.card ι) + capError w * M.step^2 * Fintype.card ι * (J * m) := by
  set V := (2 * π * N)^n
  have hV : 0 < V := by positivity
  have hp := M.step_pos
  have hh := M.height_pos
  have hle := M.height_le
  set r : ℝ := (Fintype.card ι : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  set B : ℝ := 2 * (w^2)⁻¹ + (w^4)⁻¹
  have h := copies_path hΩ hk (R := fun j => capOp w M.height (cellOp hΩ q j)) (B := B)
    (C := V * w) (mul_pos hw hh) ((mul_le_mul_of_nonneg_left hle hw.le).trans hw1)
    (fun j => capOp_symm (cellOp_symm hΩ j)) (fun j => capOp_upper hw hh (cellOp_symm hΩ j))
    (fun j => capOp_norm hw hh (cellOp_norm hN hq hb hΩ hs j)) (mul_pos hV hw)
    (fun a => (form_le hN hq hb hm hΩ hθ hs a).trans
      ((mul_le_mul_of_nonneg_left (capOp_energy hw hh (cellOp_symm hΩ) m a) hV.le).trans_eq
        (mul_assoc _ _ _).symm)) J
  simp only [capOp_trace, sum_sub_distrib, ← mul_sum] at h
  rw [cellOp_trace_sum hm hΩ] at h
  have hsq : ∑ j ∈ range m, reTrace (cellOp hΩ q j ∘ₗ cellOp hΩ q j) ≤
      V⁻¹ * (G * (M.step * volume.real Ω)) + m * (M.shift^2 * r) := by
    refine (sum_le_sum fun j _ => cellOp_sq_trace hN hq hb hΩ hG j).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← volume_pieces hm hΩ,
      sum_const, card_range, nsmul_eq_mul]
  have hc : 0 ≤ (4 * w^3 * M.height)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsq hc
  have hst : (4 * w^3 * M.height)⁻¹ * M.step = (4 * w^3)⁻¹ * (1 + 4 * M.step) := by
    rw [height_eq]
    field_simp
  have h2 : (4 * w^3 * M.height)⁻¹ * (V⁻¹ * (G * (M.step * volume.real Ω))) =
      (4 * w^3)⁻¹ * (V⁻¹ * (G * volume.real Ω)) * (1 + 4 * M.step) := by
    linear_combination (V⁻¹ * (G * volume.real Ω)) * hst
  have h3 : (4 * w^3 * M.height)⁻¹ * M.shift^2 ≤ (w^3)⁻¹ * M.step^2 := by
    have h4 : M.shift^2 ≤ (6 * M.step^2)^2 := pow_le_pow_left₀ M.shift_nonneg M.shift_le 2
    calc _ ≤ (4 * w^3 * M.height)⁻¹ * (6 * M.step^2)^2 := mul_le_mul_of_nonneg_left h4 hc
      _ = ((4 * w^3 * M.height)⁻¹ * M.step) * (36 * M.step^3) := by ring
      _ = (w^3)⁻¹ * (9 * M.step * (1 + 4 * M.step)) * M.step^2 := by rw [hst, mul_inv]; ring
      _ ≤ (w^3)⁻¹ * 1 * M.step^2 := by
        have : 9 * M.step * (1 + 4 * M.step) ≤ 1 := by nlinarith
        gcongr
      _ = _ := by ring
  have h5 : w⁻¹ * M.shift ≤ w⁻¹ * (6 * M.step^2) :=
    mul_le_mul_of_nonneg_left M.shift_le (inv_pos.mpr hw).le
  have h6 : (w * M.height)^2 ≤ w^2 * M.step^2 := by
    rw [mul_pow]
    have := pow_le_pow_left₀ hh.le hle 2
    gcongr
  have hmr : 0 ≤ (J:ℝ) * m * r := by positivity
  have e3 := mul_le_mul_of_nonneg_right h3 hmr
  have e5 := mul_le_mul_of_nonneg_right h5 hmr
  have e6 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ (11 + B^2) * ((J:ℝ) * m * r) by positivity)
  have e1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg J : (0:ℝ) ≤ J)
  rw [mul_add, h2] at e1
  unfold capError
  change _ ≤ π * (J * k + r) + (6 * w⁻¹ + (w^3)⁻¹ + (11 + B^2) * w^2) * M.step^2 * r * (J * m)
  linarith

/-- The bound for a fixed set of frequencies, after removing copies and mesh. -/
private lemma fixed_frequencies_cap (hm : MeasurableSet Ω) {N : ℝ} (hN : 0 < N)
    {q : ι → Fin n → ℝ} (hq : OnLattice N q) (hb : ∀ c, ∑ i, q c i ^ 2 ≤ 1) {o T : ℝ}
    (hT : 0 < T) (hbox : ∀ x ∈ Ω, (o < x 0 ∧ x 0 ≤ o + T) ∧
      ∀ i : Fin n, -(π * N) < x i.succ ∧ x i.succ ≤ π * N) (hk : ¬ ManyBelow Ω 1 k) {G : ℝ}
    (hG : ∀ k, ∑ p : ι × ι, (if q p.2 - q p.1 = k then
      (1 - ∑ i, q p.1 i * q p.2 i)^2 else 0) ≤ G) {w : ℝ} (hw : 0 < w) :
    w⁻¹ * (((2 * π * N)^n)⁻¹ * (volume.real Ω * ∑ c, (1 - ∑ i, q c i ^ 2))) -
      (4 * w^3)⁻¹ * (((2 * π * N)^n)⁻¹ * (G * volume.real Ω)) ≤ π * k := by
  set A := w⁻¹ * (((2 * π * N)^n)⁻¹ * (volume.real Ω * ∑ c, (1 - ∑ i, q c i ^ 2)))
  set E := (4 * w^3)⁻¹ * (((2 * π * N)^n)⁻¹ * (G * volume.real Ω))
  set r : ℝ := (Fintype.card ι : ℝ)
  set D := capError w * T^2 * r + 4 * E * T
  refine le_of_errors (r := π * r) (D := D) (m₀ := max (12 * T) (w * T)) fun m J hm1 hJ => ?_
  have hm2 : 12 * T ≤ m := (le_max_left _ _).trans hm1
  have hm3 : w * T ≤ m := (le_max_right _ _).trans hm1
  have hm0 : (0:ℝ) < m := by linarith
  have hJ0 : (0:ℝ) < J := by exact_mod_cast hJ
  obtain ⟨M, hs, hθ, hc⟩ := exists_mesh hT hbox hm0
  have h := copies_cap (k := k) hN hq hb hm hc hθ (by rw [hs, div_le_iff₀ hm0]; linarith)
    (fun S hS => by
      by_contra hcon
      exact hk (many_of_negative hc hS (not_le.mp hcon))) hG hw
    (by rw [hs, ← mul_div_assoc, div_le_one hm0]; exact hm3) J
  rw [hs] at h
  change J * (A - E * (1 + 4 * (T / m))) ≤
    π * (J * k + r) + capError w * (T / m)^2 * r * (J * m) at h
  have h2 : J * (π * k + π * r / J + D / m) - J * (A - E) =
      π * (J * k + r) + capError w * (T / m)^2 * r * (J * m) -
        J * (A - E * (1 + 4 * (T / m))) := by
    simp only [D]
    field_simp
    ring
  exact le_of_mul_le_mul_left (sub_nonneg.mp (h2 ▸ sub_nonneg.mpr h)) hJ0

private lemma square_moment (n : ℕ) [NeZero n] {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Metric.ball (0 : Space n) R, (R^2 - ‖x‖^2)^2 =
      R^n * ballMass n 1 * (R^4 * (8 / (((n:ℝ) + 2) * (n + 4)))) := by
  rw [second_moment n hR, mass_formula n hR]
  field_simp
  ring

private lemma wide_limit (n : ℕ) : Tendsto (fun N : ℕ => wide n N) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).add
    (tendsto_const_div_atTop_nhds_zero_nat (√(n:ℝ)))
  rwa [add_zero] at h

private lemma unit_energy_cap [NeZero n] (hm : MeasurableSet Ω) (hΩ : Bornology.IsBounded Ω)
    {w : ℝ} (hw : 0 < w)
    (hk : π * k < volume.real Ω / (2 * π)^n * (w⁻¹ * (ballMass n 1 * (2 / ((n:ℝ)+2))) -
      (4 * w^3)⁻¹ * (overlapRatio * (ballMass n 1 * (8 / (((n:ℝ) + 2) * (n + 4))))))) :
    ManyBelow Ω 1 k := by
  by_contra hcon
  obtain ⟨ρ, hρ0, hρ⟩ := hΩ.exists_pos_norm_lt
  let g : ℕ → ℝ := fun N => overlapRatio *
    ∫ x in Metric.ball (0 : Space n) (wide n N), ((wide n N)^2 - ‖x‖^2)^2
  have hg : Tendsto g atTop
      (𝓝 (overlapRatio * (ballMass n 1 * (8 / (((n:ℝ) + 2) * (n + 4)))))) := by
    have h0 (N : ℕ) : g N = overlapRatio * ((wide n N)^n * ballMass n 1 *
        ((wide n N)^4 * (8 / (((n:ℝ) + 2) * (n + 4))))) := by
      simp only [g]
      rw [square_moment n (by unfold wide; positivity)]
    rw [show g = _ from funext h0]
    have h1 := wide_limit n
    have h2 := ((((h1.pow n).mul_const (ballMass n 1)).mul
      ((h1.pow 4).mul_const (8 / (((n:ℝ) + 2) * (n + 4)))))).const_mul overlapRatio
    simpa only [one_pow, one_mul] using h2
  have hlim := (((lattice_limit (n := n)).const_mul w⁻¹).sub
    (hg.const_mul (4 * w^3)⁻¹)).const_mul (volume.real Ω / (2 * π)^n)
  obtain ⟨N, hN1, hN2, hN3⟩ := ((hlim.eventually (lt_mem_nhds hk)).and
    ((eventually_gt_atTop 0).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop ρ))).exists
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN2
  have := (frequencies_finite (n := n) hN2).fintype
  let q : ↑(frequencies n N) → Fin n → ℝ := Subtype.val
  have hq : OnLattice (N:ℝ) q := ⟨Subtype.val_injective, fun c => frequencies_coord c.2⟩
  have hπN : ρ ≤ π * N := by nlinarith [Real.pi_gt_three]
  have habs (x : Space (n+1)) (hx : x ∈ Ω) (i : Fin (n+1)) : |x i| < ρ := by
    have h := (PiLp.norm_apply_le x i).trans_lt (hρ x hx)
    rwa [Real.norm_eq_abs] at h
  have h := fixed_frequencies_cap (k := k) hm hN0 hq (fun c => (frequencies_lt c.2).le)
    (o := -ρ) (T := 2 * ρ) (by linarith) (fun x hx => by
      refine ⟨⟨(abs_lt.mp (habs x hx 0)).1, by linarith [(abs_lt.mp (habs x hx 0)).2]⟩,
        fun i => ?_⟩
      have := abs_lt.mp (habs x hx i.succ)
      constructor <;> linarith) hcon
    (lattice_overlap hN0 hq fun c => frequencies_lt c.2) hw
  rw [tsum_fintype] at hN1
  refine absurd (hN1.trans_le (le_trans (le_of_eq ?_) h)) (lt_irrefl _)
  change _ = w⁻¹ * (((2 * π * N)^n)⁻¹ *
    (volume.real Ω * ∑ c : ↑(frequencies n N), (1 - freqSq c.1))) -
      (4 * w^3)⁻¹ * (((2 * π * N)^n)⁻¹ * ((N:ℝ)^n * g N * volume.real Ω))
  rw [mul_pow (2 * π) (N:ℝ) n]
  field_simp

/-- Log-convexity of the Gamma function, for volumes of consecutive unit balls. -/
private lemma ball_square (n : ℕ) :
    ((n:ℝ) + 1) * ballMass (n+1) 1 ^ 2 ≤ 2 * π * ballMass n 1 ^ 2 := by
  have hx : (0:ℝ) < (n:ℝ)/2 + 1/2 := by positivity
  set a := Real.Gamma ((n:ℝ)/2 + 1/2)
  set b := Real.Gamma ((n:ℝ)/2 + 1)
  have ha : 0 < a := Real.Gamma_pos_of_pos hx
  have hb : 0 < b := Real.Gamma_pos_of_pos (by positivity)
  have hc : Real.Gamma ((((n+1 : ℕ):ℝ))/2 + 1) = ((n:ℝ)/2 + 1/2) * a := by
    rw [← Real.Gamma_add_one hx.ne']
    congr 1
    push_cast
    ring
  have hlog : b^2 ≤ a * (((n:ℝ)/2 + 1/2) * a) := by
    have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx
      (show (0:ℝ) < (n:ℝ)/2 + 1/2 + 1 by positivity) (show (0:ℝ) < 1/2 by norm_num)
      (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    rw [Real.Gamma_add_one hx.ne', show 1/2 * ((n:ℝ)/2 + 1/2) + 1/2 * ((n:ℝ)/2 + 1/2 + 1) =
      (n:ℝ)/2 + 1 by ring, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul ha.le] at h
    have h2 := pow_le_pow_left₀ hb.le h 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hπ : √π^2 = π := Real.sq_sqrt Real.pi_pos.le
  rw [ball_gamma, ball_gamma, hc, div_pow, div_pow, pow_succ √π n, mul_pow (√π^n), hπ,
    ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hP : 0 ≤ (√π^n)^2 * π * ((n:ℝ) + 1) := by positivity
  have := mul_le_mul_of_nonneg_left hlog hP
  calc _ = (√π^n)^2 * π * ((n:ℝ) + 1) * b^2 := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- The constant: with the speed `w² = 3 C / (n+4)` two thirds of the trace remain. -/
private lemma uniform_constant (n : ℕ) : ∃ w : ℝ, 0 < w ∧
    27/50 * (ballMass (n+1) 1 / 2) ≤ w⁻¹ * (ballMass n 1 * (2 / ((n:ℝ)+2))) -
      (4 * w^3)⁻¹ * (overlapRatio * (ballMass n 1 * (8 / (((n:ℝ) + 2) * (n + 4))))) := by
  have hC : 0 < overlapRatio := by norm_num [overlapRatio]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  set w := √(3 * overlapRatio / (n + 4))
  have hw : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw2 : w^2 = 3 * overlapRatio / (n + 4) := Real.sq_sqrt (by positivity)
  have hv : 0 ≤ ballMass n 1 := measureReal_nonneg
  have hv' : 0 ≤ ballMass (n+1) 1 := measureReal_nonneg
  refine ⟨w, hw, ?_⟩
  have h1 : w⁻¹ * (ballMass n 1 * (2 / ((n:ℝ)+2))) -
      (4 * w^3)⁻¹ * (overlapRatio * (ballMass n 1 * (8 / (((n:ℝ) + 2) * (n + 4))))) =
      4 * ballMass n 1 / (3 * (n + 2) * w) := by
    have h2 : overlapRatio = w^2 * (n + 4) / 3 := by rw [hw2]; field_simp
    rw [h2]
    field_simp
    ring
  rw [h1, le_div_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  have h3 := ball_square n
  have h4 : (27/50 * (ballMass (n+1) 1 / 2) * (3 * ((n:ℝ) + 2) * w))^2 =
      (81/100)^2 * (3 * overlapRatio) * (((n:ℝ) + 2)^2 / ((n + 4) * (n + 1))) *
        ((n + 1) * ballMass (n+1) 1 ^ 2) := by
    rw [mul_pow, mul_pow (3 * ((n:ℝ) + 2)), hw2]
    field_simp
    ring
  have h5 : ((n:ℝ) + 2)^2 / ((n + 4) * (n + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [h4]
  have hπ := Real.pi_lt_d4
  calc _ ≤ (81/100)^2 * (3 * overlapRatio) * 1 * (2 * π * ballMass n 1 ^ 2) := by gcongr
    _ = ((81/100)^2 * (3 * overlapRatio) * 2 * π) * ballMass n 1 ^ 2 := by ring
    _ ≤ 16 * ballMass n 1 ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      norm_num [overlapRatio]
      linarith
    _ = _ := by ring

/-- **Neumann counting bound, uniform in the dimension.** Let `Ω` be a bounded measurable
set in dimension `d ≥ 2` and `Λ > 0`. Every integer `k` strictly below `27/50` of the Weyl
term admits `k+1` smooth functions on `Ω` spanning a space of energy below `Λ`. -/
theorem neumann_uniform {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Space d)} (hm : MeasurableSet Ω)
    (hΩ : Bornology.IsBounded Ω) {Λ : ℝ} (hΛ : 0 < Λ)
    (hk : (k : ℝ) < 27/50 *
      (volume.real Ω * volume.real (Metric.ball (0 : Space d) 1) * (√Λ / (2*π))^d)) :
    ManyBelow Ω Λ k := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hs : 0 < √Λ := Real.sqrt_pos.mpr hΛ
  obtain ⟨w, hw, hc⟩ := uniform_constant n
  rw [← Real.sq_sqrt hΛ.le]
  refine many_scale hΩ hs (unit_energy_cap (hm.const_smul₀ _) (hΩ.smul₀ _) hw ?_)
  have hvol : volume.real (√Λ • Ω) = √Λ^(n+1) * volume.real Ω := by
    rw [Measure.real, Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]
    rfl
  rw [hvol]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  refine (mul_lt_mul_of_pos_left hk Real.pi_pos).trans_eq ?_
  change π * (27/50 * (volume.real Ω * ballMass (n+1) 1 * (√Λ / (2*π))^(n+1))) = _
  rw [div_pow, pow_succ (2 * π)]
  field_simp

end TruthMines.NeumannSlicing
