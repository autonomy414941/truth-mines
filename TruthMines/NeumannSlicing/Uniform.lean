import TruthMines.NeumannSlicing.Entries
import TruthMines.NeumannSlicing.LatticeOverlap
import TruthMines.NeumannSlicing.Dimensions
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# A Neumann counting bound from the second moment

For every bounded measurable set in every dimension `d ≥ 2` and every positive energy the
variational Neumann count is at least `momentFraction d` times the Weyl term
(`neumann_moment`). This is larger than the fraction of `neumann_slicing` from dimension four
on, and it is at least `159/250` in every dimension (`neumann_uniform`). The fractions
`2/(d+2)` of Kröger and `4 ω_{d-1} / ((d+1) ω_d)` of `neumann_slicing` tend to zero.
-/

open MeasureTheory Finset Module Filter Topology
open scoped Real InnerProductSpace Pointwise

noncomputable section
namespace TruthMines.NeumannSlicing

open NeumannCount

section Scale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A path energy in rescaled time. -/
private lemma scale_energy {w h : ℝ} (hw : w ≠ 0) (P : ℕ → E →ₗ[ℂ] E) (m : ℕ) (a : ℕ → E) :
    pathEnergy h P m a = w * pathEnergy (w * h) (fun j => ((w⁻¹ : ℝ) : ℂ) • P j) m a := by
  rw [pathEnergy, pathEnergy, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  field_simp

private lemma scale_trace (w : ℝ) (P : E →ₗ[ℂ] E) :
    reTrace (((w⁻¹ : ℝ) : ℂ) • P) = w⁻¹ * reTrace P ∧
      reTrace ((((w⁻¹ : ℝ) : ℂ) • P) ∘ₗ (((w⁻¹ : ℝ) : ℂ) • P)) =
        (w^2)⁻¹ * reTrace (P ∘ₗ P) := by
  refine ⟨by simp only [reTrace, map_smul, smul_eq_mul, Complex.re_ofReal_mul], ?_⟩
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← Complex.ofReal_mul]
  simp only [reTrace, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  congr 1
  rw [pow_two, mul_inv]

end Scale

variable {n k : ℕ} {ι : Type*} [Fintype ι] {Ω : Set (Space (n+1))}

namespace Mesh

variable {M : Mesh} {N : ℝ} {m : ℕ} {q : ι → Fin n → ℝ}

/-- Trace of the square of the potential of a cell. -/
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

/-- Coefficient of the mesh error in time rescaled by `w`. -/
private def scaleError (w : ℝ) : ℝ :=
  6 * w⁻¹ + 4 * (w^3)⁻¹ + (9 + 4 * (2 * (w^2)⁻¹)^2) * w^2

open Mesh in
/-- One mesh and `J` copies, with the quadratic angle. -/
private lemma copies_moment {M : Mesh} {N : ℝ} {m : ℕ} {q : ι → Fin n → ℝ} (hN : 0 < N)
    (hq : OnLattice N q) (hb : ∀ c, ∑ i, q c i ^ 2 ≤ 1)
    (hm : MeasurableSet Ω) (hΩ : M.Covers N m Ω)
    (hθ : ∫ t in (0:ℝ)..1, M.θ.slope t ^ 2 ≤ 1 + M.step) (hs : M.step ≤ 1/12)
    (hk : ∀ S, Negative (fun a => (form hΩ q a a).re) S → finrank ℂ S ≤ k) {G : ℝ}
    (hG : ∀ k, ∑ p : ι × ι, (if q p.2 - q p.1 = k then
      (1 - ∑ i, q p.1 i * q p.2 i)^2 else 0) ≤ G) {w : ℝ} (hw : 0 < w)
    (hw1 : w * M.step ≤ 1) (J : ℕ) :
    J * (w⁻¹ * (((2 * π * N)^n)⁻¹ * (volume.real Ω * ∑ c, (1 - ∑ i, q c i ^ 2))) -
        (w^3)⁻¹ * (((2 * π * N)^n)⁻¹ * (G * volume.real Ω)) * (1 + 4 * M.step)) ≤
      4/3 * (J * k + Fintype.card ι) + scaleError w * M.step^2 * Fintype.card ι * (J * m) := by
  set V := (2 * π * N)^n
  have hV : 0 < V := by positivity
  have hp := M.step_pos
  have hh := M.height_pos
  have hle := M.height_le
  set r : ℝ := (Fintype.card ι : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  set B : ℝ := 2 * (w^2)⁻¹
  have hwi : 0 < w⁻¹ := inv_pos.mpr hw
  have hsym (j : ℕ) : (((w⁻¹ : ℝ) : ℂ) • cellOp hΩ q j).IsSymmetric := fun x y => by
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      cellOp_symm hΩ j x y]
  have h := copies_path hΩ hk (R := fun j => ((w⁻¹ : ℝ) : ℂ) • cellOp hΩ q j) (B := B)
    (C := V * w) (mul_pos hw hh) ((mul_le_mul_of_nonneg_left hle hw.le).trans hw1) quadPhase
    hsym (fun j => square_rate (mul_pos hw hh) (hsym j)) (fun j v => by
      rw [LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hwi.le]
      refine (mul_le_mul_of_nonneg_left (cellOp_norm hN hq hb hΩ hs j v) hwi.le).trans_eq ?_
      simp only [B]
      field_simp) (mul_pos hV hw)
    (fun a => (form_le hN hq hb hm hΩ hθ hs a).trans_eq (by
      rw [scale_energy hw.ne' _ m a]
      change V * (w * _) = _
      ring)) J
  have hco : (w * M.height)⁻¹ * (w^2)⁻¹ = (w^3 * M.height)⁻¹ := by
    rw [← mul_inv]
    congr 1
    ring
  simp only [(scale_trace _ _).1, (scale_trace _ _).2, sum_sub_distrib, ← mul_sum] at h
  rw [← mul_assoc (w * M.height)⁻¹, hco] at h
  rw [cellOp_trace_sum hm hΩ] at h
  have hsq : ∑ j ∈ range m, reTrace (cellOp hΩ q j ∘ₗ cellOp hΩ q j) ≤
      V⁻¹ * (G * (M.step * volume.real Ω)) + m * (M.shift^2 * r) := by
    refine (sum_le_sum fun j _ => cellOp_sq_trace hN hq hb hΩ hG j).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← volume_pieces hm hΩ,
      sum_const, card_range, nsmul_eq_mul]
  have hc : 0 ≤ (w^3 * M.height)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsq hc
  have hst : (w^3 * M.height)⁻¹ * M.step = (w^3)⁻¹ * (1 + 4 * M.step) := by
    rw [height_eq]
    field_simp
  have h2 : (w^3 * M.height)⁻¹ * (V⁻¹ * (G * (M.step * volume.real Ω))) =
      (w^3)⁻¹ * (V⁻¹ * (G * volume.real Ω)) * (1 + 4 * M.step) := by
    linear_combination (V⁻¹ * (G * volume.real Ω)) * hst
  have h3 : (w^3 * M.height)⁻¹ * M.shift^2 ≤ 4 * (w^3)⁻¹ * M.step^2 := by
    have h4 : M.shift^2 ≤ (6 * M.step^2)^2 := pow_le_pow_left₀ M.shift_nonneg M.shift_le 2
    calc _ ≤ (w^3 * M.height)⁻¹ * (6 * M.step^2)^2 := mul_le_mul_of_nonneg_left h4 hc
      _ = ((w^3 * M.height)⁻¹ * M.step) * (36 * M.step^3) := by ring
      _ = 4 * (w^3)⁻¹ * (9 * M.step * (1 + 4 * M.step)) * M.step^2 := by rw [hst]; ring
      _ ≤ 4 * (w^3)⁻¹ * 1 * M.step^2 := by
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
  have e6 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ (9 + 4 * B^2) * ((J:ℝ) * m * r) by positivity)
  have e1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg J : (0:ℝ) ≤ J)
  rw [mul_add, h2] at e1
  unfold scaleError
  change _ ≤ 2 * (2/3) * _ + (1 + 2 * 4 + 4 * B^2) * _ * _ * _ at h
  change _ ≤ 4/3 * (J * k + r) +
    (6 * w⁻¹ + 4 * (w^3)⁻¹ + (9 + 4 * B^2) * w^2) * M.step^2 * r * (J * m)
  linarith

/-- The bound for a fixed set of frequencies, after removing copies and mesh. -/
private lemma fixed_frequencies_moment (hm : MeasurableSet Ω) {N : ℝ} (hN : 0 < N)
    {q : ι → Fin n → ℝ} (hq : OnLattice N q) (hb : ∀ c, ∑ i, q c i ^ 2 ≤ 1) {o T : ℝ}
    (hT : 0 < T) (hbox : ∀ x ∈ Ω, (o < x 0 ∧ x 0 ≤ o + T) ∧
      ∀ i : Fin n, -(π * N) < x i.succ ∧ x i.succ ≤ π * N) (hk : ¬ ManyBelow Ω 1 k) {G : ℝ}
    (hG : ∀ k, ∑ p : ι × ι, (if q p.2 - q p.1 = k then
      (1 - ∑ i, q p.1 i * q p.2 i)^2 else 0) ≤ G) {w : ℝ} (hw : 0 < w) :
    w⁻¹ * (((2 * π * N)^n)⁻¹ * (volume.real Ω * ∑ c, (1 - ∑ i, q c i ^ 2))) -
      (w^3)⁻¹ * (((2 * π * N)^n)⁻¹ * (G * volume.real Ω)) ≤ 4/3 * k := by
  set A := w⁻¹ * (((2 * π * N)^n)⁻¹ * (volume.real Ω * ∑ c, (1 - ∑ i, q c i ^ 2)))
  set E := (w^3)⁻¹ * (((2 * π * N)^n)⁻¹ * (G * volume.real Ω))
  set r : ℝ := (Fintype.card ι : ℝ)
  set D := scaleError w * T^2 * r + 4 * E * T
  refine le_of_errors (r := 4/3 * r) (D := D) (m₀ := max (12 * T) (w * T)) fun m J hm1 hJ => ?_
  have hm2 : 12 * T ≤ m := (le_max_left _ _).trans hm1
  have hm3 : w * T ≤ m := (le_max_right _ _).trans hm1
  have hm0 : (0:ℝ) < m := by linarith
  have hJ0 : (0:ℝ) < J := by exact_mod_cast hJ
  obtain ⟨M, hs, hθ, hc⟩ := exists_mesh hT hbox hm0
  have h := copies_moment (k := k) hN hq hb hm hc hθ (by rw [hs, div_le_iff₀ hm0]; linarith)
    (fun S hS => by
      by_contra hcon
      exact hk (many_of_negative hc hS (not_le.mp hcon))) hG hw
    (by rw [hs, ← mul_div_assoc, div_le_one hm0]; exact hm3) J
  rw [hs] at h
  change J * (A - E * (1 + 4 * (T / m))) ≤
    4/3 * (J * k + r) + scaleError w * (T / m)^2 * r * (J * m) at h
  have h2 : J * (4/3 * k + 4/3 * r / J + D / m) - J * (A - E) =
      4/3 * (J * k + r) + scaleError w * (T / m)^2 * r * (J * m) -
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

private lemma unit_energy_moment [NeZero n] (hm : MeasurableSet Ω) (hΩ : Bornology.IsBounded Ω)
    {w : ℝ} (hw : 0 < w)
    (hk : 4/3 * k < volume.real Ω / (2 * π)^n * (w⁻¹ * (ballMass n 1 * (2 / ((n:ℝ)+2))) -
      (w^3)⁻¹ * (overlapRatio * (ballMass n 1 * (8 / (((n:ℝ) + 2) * (n + 4))))))) :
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
    (hg.const_mul (w^3)⁻¹)).const_mul (volume.real Ω / (2 * π)^n)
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
  have h := fixed_frequencies_moment (k := k) hm hN0 hq (fun c => (frequencies_lt c.2).le)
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
      (w^3)⁻¹ * (((2 * π * N)^n)⁻¹ * ((N:ℝ)^n * g N * volume.real Ω))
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

/-- Fraction of the Weyl term in dimension `d`:
`2π ω_{d-1} √(d+3) / ((d+1) √(12 C) ω_d)` with `C = overlapRatio`. -/
def momentFraction (d : ℕ) : ℝ :=
  2 * π * ballMass (d-1) 1 * √((d:ℝ) + 3) / ((d + 1) * √(12 * overlapRatio) * ballMass d 1)

private lemma ratio_pos : 0 < overlapRatio := by norm_num [overlapRatio]

/-- The best speed is `w² = 12 C / (n+4)`. Then two thirds of the trace remain. -/
private lemma best_speed (n : ℕ) : ∃ w : ℝ, 0 < w ∧
    w⁻¹ * (ballMass n 1 * (2 / ((n:ℝ)+2))) -
      (w^3)⁻¹ * (overlapRatio * (ballMass n 1 * (8 / (((n:ℝ) + 2) * (n + 4))))) =
    4/3 * (momentFraction (n+1) * ballMass (n+1) 1 / (2 * π)) := by
  have hC := ratio_pos
  have hs : 0 < √(12 * overlapRatio) := Real.sqrt_pos.mpr (by positivity)
  have ht : 0 < √((n:ℝ) + 4) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : √(12 * overlapRatio)^2 = 12 * overlapRatio := Real.sq_sqrt (by positivity)
  have ht2 : √((n:ℝ) + 4)^2 = n + 4 := Real.sq_sqrt (by positivity)
  have hv : ballMass (n+1) 1 ≠ 0 := (mass_pos (n+1) one_pos).ne'
  refine ⟨√(12 * overlapRatio) / √((n:ℝ) + 4), by positivity, ?_⟩
  have e1 : ((n+1 : ℕ) : ℝ) + 3 = n + 4 := by push_cast; ring
  have e2 : ((n+1 : ℕ) : ℝ) + 1 = n + 2 := by push_cast; ring
  rw [momentFraction, Nat.add_sub_cancel, e1, e2]
  have e3 : ((√(12 * overlapRatio) / √((n:ℝ) + 4))^3)⁻¹ =
      (√(12 * overlapRatio) / √((n:ℝ) + 4))⁻¹ * ((n + 4) / (12 * overlapRatio)) := by
    rw [pow_succ', mul_inv, div_pow, hs2, ht2, inv_div (12 * overlapRatio)]
  rw [e3]
  field_simp
  ring

/-- **Neumann counting bound from the second moment.** Let `Ω` be a bounded measurable set in
dimension `d ≥ 2` and `Λ > 0`. Every integer `k` strictly below `momentFraction d` times the
Weyl term admits `k+1` smooth functions on `Ω` spanning a space of energy below `Λ`. -/
theorem neumann_moment {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Space d)} (hm : MeasurableSet Ω)
    (hΩ : Bornology.IsBounded Ω) {Λ : ℝ} (hΛ : 0 < Λ)
    (hk : (k : ℝ) < momentFraction d *
      (volume.real Ω * volume.real (Metric.ball (0 : Space d) 1) * (√Λ / (2*π))^d)) :
    ManyBelow Ω Λ k := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hs : 0 < √Λ := Real.sqrt_pos.mpr hΛ
  obtain ⟨w, hw, hc⟩ := best_speed n
  rw [← Real.sq_sqrt hΛ.le]
  refine many_scale hΩ hs (unit_energy_moment (hm.const_smul₀ _) (hΩ.smul₀ _) hw ?_)
  have hvol : volume.real (√Λ • Ω) = √Λ^(n+1) * volume.real Ω := by
    rw [Measure.real, Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]
    rfl
  rw [hvol, hc]
  refine (mul_lt_mul_of_pos_left hk (by norm_num : (0:ℝ) < 4/3)).trans_eq ?_
  change 4/3 * (momentFraction (n+1) *
    (volume.real Ω * ballMass (n+1) 1 * (√Λ / (2*π))^(n+1))) = _
  rw [div_pow, pow_succ (2 * π)]
  field_simp

/-- The fraction is bounded below uniformly in the dimension. The infimum of the lower bound
used here is `√(π / (6 C)) = 0.63635…`, its limit as `d` grows. -/
theorem uniform_le_momentFraction {d : ℕ} (hd : 1 ≤ d) : 159/250 ≤ momentFraction d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hC := ratio_pos
  have hv : 0 < ballMass (n+1) 1 := mass_pos (n+1) one_pos
  have hv' : 0 ≤ ballMass n 1 := measureReal_nonneg
  have hs : 0 < √(12 * overlapRatio) := Real.sqrt_pos.mpr (by positivity)
  rw [momentFraction, Nat.add_sub_cancel, le_div_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  have hs2 : √(12 * overlapRatio)^2 = 12 * overlapRatio := Real.sq_sqrt (by positivity)
  have ht2 : √(((n+1 : ℕ):ℝ) + 3)^2 = n + 4 := by
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have h3 := ball_square n
  have h5 : ((n:ℝ) + 2)^2 ≤ (n + 4) * (n + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hπ := Real.pi_gt_d2
  have h6 : (159/250)^2 * (12 * overlapRatio) ≤ 2 * π := by
    norm_num [overlapRatio]
    linarith
  calc (159/250 * ((((n+1 : ℕ):ℝ) + 1) * √(12 * overlapRatio) * ballMass (n+1) 1))^2 =
      (159/250)^2 * (12 * overlapRatio) * (((n:ℝ) + 2)^2 * ballMass (n+1) 1 ^ 2) := by
        rw [show (159/250 * ((((n+1 : ℕ):ℝ) + 1) * √(12 * overlapRatio) * ballMass (n+1) 1))^2 =
          (159/250)^2 * √(12 * overlapRatio)^2 * (((n:ℝ) + 2)^2 * ballMass (n+1) 1 ^ 2) by
            push_cast; ring, hs2]
    _ ≤ 2 * π * ((n + 4) * (n + 1) * ballMass (n+1) 1 ^ 2) := by gcongr
    _ = 2 * π * (n + 4) * ((n + 1) * ballMass (n+1) 1 ^ 2) := by ring
    _ ≤ 2 * π * (n + 4) * (2 * π * ballMass n 1 ^ 2) := by gcongr
    _ = _ := by
      rw [mul_pow, ht2]
      ring

/-- From dimension four on the new fraction exceeds that of `neumann_slicing`. -/
theorem slicing_lt_moment {d : ℕ} (hd : 4 ≤ d) : slicingFraction d < momentFraction d := by
  have hC := ratio_pos
  have hv : 0 < ballMass d 1 := mass_pos d one_pos
  have hv' : 0 < ballMass (d-1) 1 := mass_pos (d-1) one_pos
  have hs : 0 < √(12 * overlapRatio) := Real.sqrt_pos.mpr (by positivity)
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h : 2 * √(12 * overlapRatio) < π * √((d:ℝ) + 3) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hπ : (3.14:ℝ)^2 < π^2 := by
      have := Real.pi_gt_d2
      gcongr
    norm_num [overlapRatio] at hπ ⊢
    nlinarith
  rw [slicingFraction, momentFraction, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 < 2 * ballMass (d-1) 1 * ((d + 1) * ballMass d 1) := by positivity
  calc _ = 2 * ballMass (d-1) 1 * ((d + 1) * ballMass d 1) * (2 * √(12 * overlapRatio)) := by ring
    _ < 2 * ballMass (d-1) 1 * ((d + 1) * ballMass d 1) * (π * √((d:ℝ) + 3)) :=
      mul_lt_mul_of_pos_left h hp
    _ = _ := by ring

/-- **Neumann counting bound, uniform in the dimension.** Let `Ω` be a bounded measurable
set in dimension `d ≥ 2` and `Λ > 0`. Every integer `k` strictly below `159/250` of the Weyl
term admits `k+1` smooth functions on `Ω` spanning a space of energy below `Λ`. -/
theorem neumann_uniform {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Space d)} (hm : MeasurableSet Ω)
    (hΩ : Bornology.IsBounded Ω) {Λ : ℝ} (hΛ : 0 < Λ)
    (hk : (k : ℝ) < 159/250 *
      (volume.real Ω * volume.real (Metric.ball (0 : Space d) 1) * (√Λ / (2*π))^d)) :
    ManyBelow Ω Λ k :=
  neumann_moment hd hm hΩ hΛ (hk.trans_le (mul_le_mul_of_nonneg_right
    (uniform_le_momentFraction (by omega)) (by positivity)))

end TruthMines.NeumannSlicing
