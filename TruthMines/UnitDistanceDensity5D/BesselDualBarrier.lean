import TruthMines.UnitDistanceDensity5D.BesselExtremalProfile
import TruthMines.UnitDistanceDensity5D.SpectralDual

/-!
# Exact Bessel Duality and Complete-Positivity / Low-Arity BQC Obstruction Theorems in `ℝ⁵`

Proves machine-checked optimality and obstruction theorems for the spectral, doubly-nonnegative
(`DNN` / Schrijver `ϑ'`), Boolean-quadric, hypermetric, and centered-shell LP/SDP hierarchies for
unit-distance-avoiding sets in `ℝ⁵`:

1. **Exact Radial-Derivative LP Barrier (`radialDual_ge_besselDualOpt`)**:
   Every radial-derivative certificate `(B, c5, c3, cCos)` with `H(0) ≥ 1` and `∀ t > 0, H(t) ≥ 0`
   satisfies `besselDualOpt ≤ B` (hence `1 / 24 < 4223448501 / 10^11 < B`). Combined with
   `extremalProfile` and `radialThirdScaleDeriv_unbounded`, `B₅* = besselDualOpt` is the exact
   infimum of all bounded radial-derivative Fourier certificates in `ℝ⁵`, and no such certificate
   can reach `1 / 24` (`χ_m(ℝ⁵) ≥ 25`).
2. **Master 5D Dual Correlation Kernel & General Cut Duality (`dualCorrKernel`, `generalCutDual_ge_besselDualOpt`)**:
   Constructs the isotropic 5D correlation kernel `M*(u, v) = B₅* · F*(‖u - v‖)` from the three-atom
   spectral witness `(w₀, w₁, w_∞)` at `{0, y₀, ∞}` and proves that augmenting the radial-derivative
   LP with **any** finite collection of 5D configuration cuts `C` satisfying `0 ≤ C.dualExpectation`
   still forces `besselDualOpt ≤ B`.
3. **Arbitrary-Arity Doubly-Nonnegative (`DNN` / `ϑ'`) SDP Barrier (`dualCorrKernel_doublyNonnegative`, `dnnCut_dualExpectation_nonneg`)**:
   For every arity `m ≥ 1` and every `pts : Fin m → Space5`, `(M*(pts i, pts j))` is symmetric,
   positive semidefinite (`dualCorrKernel_posSemidef`), entrywise nonnegative (`0 ≤ M*(u, v)` via
   the global minimum theorem `omega5_ge_besselRoot5D`), and vanishes identically on unit-distance
   pairs (`dist u v = 1 → M*(u, v) = 0`).
4. **Universal 3-Point Avoiding Boolean Quadric Polytope (`BQP₃`) Realization (`exists_threePoint_avoiding_probDist`)**:
   For every three-point set `pts : Fin 3 → Space5`, `M*|_{pts}` is realized explicitly as
   `𝔼[X Xᵀ]` of a genuine probability distribution supported on unit-distance-avoiding `{0, 1}³`
   indicators, ruling out all homogeneous and inhomogeneous 3-point avoiding cuts in `ℝ⁵`.
5. **Universal 4-Point Hypermetric (`m ≤ 4`), Injective Odd-Chain, and 5D Regular-Polytope Shell Barriers**:
   Every integer hypermetric cut `b : Fin m → ℤ` of arity `m ≤ 4` (including all `pythT` cuts),
   every injective alternating-sign chain of odd arity `2k + 1`, and all centered 5D
   regular-polytope unit-distance shells (5-simplex, 5-orthoplex, `D₅` root shell, 5-demihypercube,
   5-cube, Johnson `J(6, 3)`, and equatorial 600-cell) have nonnegative expectation under `M*`.
   The companion module `HypermetricBarrier` extends the integer hypermetric result to arbitrary
   arity, including repeated points and unrestricted coefficient sums.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity5D

noncomputable section

open Finset

/-! ## Closed-Form Extremal Dual Weights `(w₀, w₁, w_∞)` -/

/-- Zero-frequency dual weight `w₀ = B₅* = 3 cos y₀ / D`. -/
def dualWeightZero : ℝ := besselDualOpt

/-- Resonant spherical-shell dual weight `w₁ = (y₀² - 3) / D` at frequency `‖ξ‖ = y₀`. -/
def dualWeightShell : ℝ := (besselRoot5D ^ 2 - 3) / besselDualDen

/-- Asymptotic tail ("Bernoulli nugget") dual weight `w_∞ = y₀² cos y₀ / D`. -/
def dualWeightInf : ℝ := (besselRoot5D ^ 2 * Real.cos besselRoot5D) / besselDualDen

theorem dualWeightZero_pos : 0 < dualWeightZero := besselDualOpt_pos

theorem dualWeightShell_pos : 0 < dualWeightShell :=
  div_pos besselRoot5D_sq_sub_three_pos besselDualDen_pos

theorem dualWeightInf_pos : 0 < dualWeightInf := by
  unfold dualWeightInf
  have hc : 0 < Real.cos besselRoot5D := lt_trans (by norm_num) cos_besselRoot5D_bounds.1
  have hy : 0 < besselRoot5D ^ 2 := sq_pos_of_pos besselRoot5D_pos
  exact div_pos (mul_pos hy hc) besselDualDen_pos

theorem dualWeights_sum_eq_one :
    dualWeightZero + dualWeightShell + dualWeightInf = 1 := by
  unfold dualWeightZero besselDualOpt dualWeightShell dualWeightInf
  have hne : besselDualDen ≠ 0 := besselDualDen_pos.ne'
  rw [← add_div, ← add_div, div_eq_one_iff_eq hne]
  unfold besselDualDen
  ring

theorem dualWeights_omega5_zero :
    dualWeightZero + dualWeightShell * omega5 besselRoot5D = 0 := by
  unfold dualWeightZero besselDualOpt dualWeightShell
  rw [omega5_besselRoot5D_eq]
  have hne1 : besselRoot5D ^ 2 - 3 ≠ 0 := besselRoot5D_sq_sub_three_pos.ne'
  have hne2 : besselDualDen ≠ 0 := besselDualDen_pos.ne'
  field_simp [hne1, hne2]
  ring

theorem dualWeights_sinc_zero :
    dualWeightZero + dualWeightShell * Real.sinc besselRoot5D = 0 := by
  rw [sinc_besselRoot5D_eq]
  exact dualWeights_omega5_zero

theorem dualWeights_cos_eq :
    dualWeightZero + dualWeightShell * Real.cos besselRoot5D - dualWeightInf = 0 := by
  unfold dualWeightZero besselDualOpt dualWeightShell dualWeightInf
  have hne : besselDualDen ≠ 0 := besselDualDen_pos.ne'
  field_simp [hne]
  ring

theorem dualWeightInf_add_zero_gt_half :
    (1 / 2 : ℝ) < dualWeightInf + dualWeightZero := by
  unfold dualWeightInf dualWeightZero besselDualOpt
  have hden : 0 < besselDualDen := besselDualDen_pos
  rw [← add_div, lt_div_iff₀ hden]
  unfold besselDualDen
  have hy_hi := besselRoot5D_lt_rat
  have hy_pos := besselRoot5D_pos
  have hc_lo := cos_besselRoot5D_bounds.1
  have hy2_hi : besselRoot5D ^ 2 < (57634591970 / 10000000000 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith) hy_hi
  nlinarith [sq_nonneg besselRoot5D]

theorem dualWeightShell_lt_half : dualWeightShell < (1 / 2 : ℝ) := by
  have hsum := dualWeights_sum_eq_one
  have hgt := dualWeightInf_add_zero_gt_half
  linarith

/-! ## Asymptotic Odd-Multiple-of-`π` Evaluation and Exact Radial-Derivative Barrier -/

/-- Along `t_k = (2k + 1)π → ∞`, `cos t_k = -1` and every `O(1 / t)` remainder vanishes, forcing
`0 ≤ L - cCos` whenever `0 ≤ L + c5 * omega5 t + c3 * sinc t + cCos * cos t + R t` for all `t > 0`. -/
theorem sub_cCos_nonneg_of_decaying_tail {L c5 c3 cCos : ℝ} {R : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hR_decay : ∀ {t : ℝ}, 1 ≤ t → |R t| ≤ M / t)
    (h_pos : ∀ t : ℝ, 0 < t →
      0 ≤ L + c5 * omega5 t + c3 * Real.sinc t + cCos * Real.cos t + R t) :
    0 ≤ L - cCos := by
  by_contra hneg
  push Not at hneg
  let ε : ℝ := (cCos - L) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let C_num : ℝ := 6 * |c5| + M + 1
  have hC_pos : 0 < C_num := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (C_num / (2 * Real.pi * ε) + 1)
  let t : ℝ := (2 * (k : ℝ) + 1) * Real.pi
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have ht_ge3 : 3 ≤ t := by
    dsimp [t]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have ht_pos : 0 < t := by linarith
  have ht_ge1 : 1 ≤ t := by linarith
  have hsin_t : Real.sin t = 0 := by
    have hrew : t = Real.pi + (k : ℝ) * (2 * Real.pi) := by dsimp [t]; ring
    rw [hrew, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
  have hcos_t : Real.cos t = -1 := by
    have hrew : t = Real.pi + (k : ℝ) * (2 * Real.pi) := by dsimp [t]; ring
    rw [hrew, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hsinc_t : Real.sinc t = 0 := by
    rw [Real.sinc_of_ne_zero ht_pos.ne', hsin_t, zero_div]
  have hom5_t : |c5 * omega5 t| ≤ 6 * |c5| / t := by
    rw [abs_mul]
    have htail := abs_omega5_le_tail ht_pos
    have hle : 3 * (t + 1) / t ^ 3 ≤ 6 / t := by
      rw [div_le_div_iff₀ (pow_pos ht_pos 3) ht_pos]
      have hfac : 6 * t ^ 3 - 3 * (t + 1) * t = 3 * t * ((t - 1) * (2 * t + 1)) := by ring
      have hnn : 0 ≤ 3 * t * ((t - 1) * (2 * t + 1)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      linarith
    have h1 : |c5| * |omega5 t| ≤ |c5| * (6 / t) :=
      mul_le_mul_of_nonneg_left (htail.trans hle) (abs_nonneg c5)
    calc |c5| * |omega5 t| ≤ |c5| * (6 / t) := h1
      _ = 6 * |c5| / t := by ring
  have hRt : |R t| ≤ M / t := hR_decay ht_ge1
  have ht_large : C_num / ε < t := by
    have h2piε : 0 < 2 * Real.pi * ε := by positivity
    have hk' : C_num / (2 * Real.pi * ε) < (k : ℝ) := by linarith
    have hmul : C_num < (k : ℝ) * (2 * Real.pi * ε) := (div_lt_iff₀ h2piε).mp hk'
    have hdiv : C_num / ε < 2 * (k : ℝ) * Real.pi := by
      rw [div_lt_iff₀ hε_pos]; linarith
    dsimp [t]; linarith
  have hsum_lt_ε : (6 * |c5| + M) / t < ε := by
    rw [div_lt_iff₀ ht_pos]
    have := (div_lt_iff₀ hε_pos).mp ht_large
    dsimp [C_num] at this
    linarith
  have heval := h_pos t ht_pos
  rw [hsinc_t, mul_zero, add_zero, hcos_t, mul_neg_one] at heval
  have hub1 : c5 * omega5 t ≤ 6 * |c5| / t := (le_abs_self _).trans hom5_t
  have hub2 : R t ≤ M / t := (le_abs_self _).trans hRt
  have hcomb : 6 * |c5| / t + M / t = (6 * |c5| + M) / t := (add_div _ _ _).symm
  dsimp [ε] at hsum_lt_ε
  linarith

/-- **Exact Radial-Derivative LP Barrier in `ℝ⁵`**:
Every radial-derivative dual certificate `(B, c5, c3, cCos)` satisfying
`1 ≤ dualProfile B c5 c3 cCos [] 0` and `∀ t > 0, 0 ≤ dualProfile B c5 c3 cCos [] t` obeys
`besselDualOpt ≤ B`. -/
theorem radialDual_ge_besselDualOpt {B c5 c3 cCos : ℝ}
    (h_zero : 1 ≤ dualProfile B c5 c3 cCos [] 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c5 c3 cCos [] t) :
    besselDualOpt ≤ B := by
  have h0 : 1 ≤ B + c5 + c3 + cCos := by
    simpa [dualProfile] using h_zero
  have hy0 : 0 ≤ B + c5 * omega5 besselRoot5D + c3 * Real.sinc besselRoot5D +
      cCos * Real.cos besselRoot5D := by
    simpa [dualProfile] using h_pos besselRoot5D besselRoot5D_pos
  have hinf : 0 ≤ B - cCos := by
    refine sub_cCos_nonneg_of_decaying_tail (L := B) (c5 := c5) (c3 := c3) (cCos := cCos)
      (R := fun _ => 0) (M := 0) le_rfl (fun _ => by simp) (fun t ht => ?_)
    have hp := h_pos t ht
    simpa [dualProfile] using hp
  have hw0 : 0 < dualWeightZero := dualWeightZero_pos
  have hw1 : 0 < dualWeightShell := dualWeightShell_pos
  have hwinf : 0 < dualWeightInf := dualWeightInf_pos
  have hsum := dualWeights_sum_eq_one
  have hom5 := dualWeights_omega5_zero
  have hsinc := dualWeights_sinc_zero
  have hcos := dualWeights_cos_eq
  have hlin :
      dualWeightZero * (B + c5 + c3 + cCos) +
        dualWeightShell * (B + c5 * omega5 besselRoot5D + c3 * Real.sinc besselRoot5D +
          cCos * Real.cos besselRoot5D) +
        dualWeightInf * (B - cCos) =
      (dualWeightZero + dualWeightShell + dualWeightInf) * B +
        c5 * (dualWeightZero + dualWeightShell * omega5 besselRoot5D) +
        c3 * (dualWeightZero + dualWeightShell * Real.sinc besselRoot5D) +
        cCos * (dualWeightZero + dualWeightShell * Real.cos besselRoot5D - dualWeightInf) := by
    ring
  rw [hsum, hom5, hsinc, hcos] at hlin
  simp only [one_mul, mul_zero, add_zero] at hlin
  have hge : dualWeightZero * 1 ≤
      dualWeightZero * (B + c5 + c3 + cCos) +
        dualWeightShell * (B + c5 * omega5 besselRoot5D + c3 * Real.sinc besselRoot5D +
          cCos * Real.cos besselRoot5D) +
        dualWeightInf * (B - cCos) := by
    nlinarith
  unfold dualWeightZero at hge hlin
  linarith

/-- No radial-derivative certificate in `ℝ⁵` can cross the 25-coloring threshold `1 / 24`. -/
theorem radialDual_gt_one_div_24 {B c5 c3 cCos : ℝ}
    (h_zero : 1 ≤ dualProfile B c5 c3 cCos [] 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c5 c3 cCos [] t) :
    (1 / 24 : ℝ) < B := by
  have hge := radialDual_ge_besselDualOpt h_zero h_pos
  have hgt := besselDualOpt_gt_rat
  linarith

/-! ## Master 5D Dual Correlation Kernel `dualCorrKernel` & General Cut Duality -/

/-- Normalized 5D extremal radial correlation `F*(r)`: `1` at `r = 0`, and
`w₀ + w₁ Ω₅(y₀ r)` for `r ≠ 0`. -/
def dualNormCorr (r : ℝ) : ℝ :=
  if r = 0 then 1 else dualWeightZero + dualWeightShell * omega5 (besselRoot5D * r)

/-- The 5D extremal correlation kernel `M*(u, v) = B₅* · F*(dist u v)` on `ℝ⁵ × ℝ⁵`. -/
def dualCorrKernel (u v : Space5) : ℝ :=
  besselDualOpt * dualNormCorr (dist u v)

@[simp]
theorem dualNormCorr_zero : dualNormCorr 0 = 1 := by simp [dualNormCorr]

theorem dualNormCorr_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    dualNormCorr r = dualWeightZero + dualWeightShell * omega5 (besselRoot5D * r) := by
  simp [dualNormCorr, hr]

@[simp]
theorem dualCorrKernel_self (u : Space5) : dualCorrKernel u u = besselDualOpt := by
  simp [dualCorrKernel]

theorem dualCorrKernel_symm (u v : Space5) : dualCorrKernel u v = dualCorrKernel v u := by
  simp [dualCorrKernel, dist_comm]

theorem dualNormCorr_nonneg (r : ℝ) : 0 ≤ dualNormCorr r := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [dualNormCorr_of_ne_zero hr]
    have hge := omega5_ge_besselRoot5D (besselRoot5D * r)
    have hw1 := dualWeightShell_pos
    have h0 := dualWeights_omega5_zero
    nlinarith

theorem dualNormCorr_le_one (r : ℝ) : dualNormCorr r ≤ 1 := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [dualNormCorr_of_ne_zero hr]
    have hle : omega5 (besselRoot5D * r) ≤ 1 := (abs_le.mp (abs_omega5_le_one _)).2
    have hw1 := dualWeightShell_pos
    have hwinf := dualWeightInf_pos
    have hsum := dualWeights_sum_eq_one
    nlinarith

theorem dualNormCorr_one : dualNormCorr 1 = 0 := by
  rw [dualNormCorr_of_ne_zero one_ne_zero, mul_one]
  exact dualWeights_omega5_zero

theorem dualCorrKernel_nonneg (u v : Space5) : 0 ≤ dualCorrKernel u v :=
  mul_nonneg besselDualOpt_pos.le (dualNormCorr_nonneg _)

theorem dualCorrKernel_le_diag (u v : Space5) : dualCorrKernel u v ≤ besselDualOpt :=
  mul_le_of_le_one_right besselDualOpt_pos.le (dualNormCorr_le_one _)

theorem dualCorrKernel_unit_eq_zero {u v : Space5} (h : dist u v = 1) :
    dualCorrKernel u v = 0 := by
  unfold dualCorrKernel
  rw [h, dualNormCorr_one, mul_zero]

private theorem eqKernel_posSemidef {α : Type*} [DecidableEq α] {m : ℕ}
    (pts : Fin m → α) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * (if pts i = pts j then (1 : ℝ) else 0) := by
  let S : Finset α := Finset.univ.image pts
  have hfiber :
      (∑ p ∈ S, (∑ i ∈ Finset.univ.filter (fun i : Fin m => pts i = p), z i) ^ 2) =
        ∑ i : Fin m, ∑ j : Fin m, z i * z j * (if pts i = pts j then (1 : ℝ) else 0) := by
    have hsq : ∀ p : α,
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => pts i = p), z i) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m,
            if pts i = p ∧ pts j = p then z i * z j else 0 := by
      intro p
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : pts i = p <;> by_cases hj : pts j = p <;> simp [hi, hj]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : pts i = pts j
    · have hmem : pts i ∈ S := Finset.mem_image_of_mem pts (Finset.mem_univ i)
      have hsingle :
          (∑ p ∈ S, if pts i = p ∧ pts j = p then z i * z j else 0) = z i * z j := by
        rw [Finset.sum_eq_single (pts i)]
        · simp [hij]
        · intro p _ hpne
          simp [ Ne.symm hpne]
        · intro hnot; exact (hnot hmem).elim
      rw [hsingle]
      simp only [hij, ↓reduceIte, mul_one]
    · have hzero :
          (∑ p ∈ S, if pts i = p ∧ pts j = p then z i * z j else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hi : pts i = p
        · have hj : pts j ≠ p := fun h => hij (hi.trans h.symm)
          simp [hi, hj]
        · simp [hi]
      rw [hzero]
      simp only [hij, ↓reduceIte, mul_zero]
  rw [← hfiber]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Positive Semidefiniteness of `dualCorrKernel` on Arbitrary Finite Subsets of `ℝ⁵`**. -/
theorem dualCorrKernel_posSemidef {m : ℕ} (pts : Fin m → Space5) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * dualCorrKernel (pts i) (pts j) := by
  classical
  have hdecomp : ∀ i j : Fin m,
      dualNormCorr (dist (pts i) (pts j)) =
        dualWeightZero + dualWeightShell * omega5 (besselRoot5D * dist (pts i) (pts j)) +
          dualWeightInf * (if pts i = pts j then (1 : ℝ) else 0) := by
    intro i j
    by_cases hij : pts i = pts j
    · simp only [hij, dist_self, dualNormCorr_zero, mul_zero, omega5_zero, mul_one, ↓reduceIte]
      exact dualWeights_sum_eq_one.symm
    · have hd_ne : dist (pts i) (pts j) ≠ 0 := dist_ne_zero.mpr hij
      rw [dualNormCorr_of_ne_zero hd_ne]
      simp only [hij, ↓reduceIte, mul_zero, add_zero]
  have hexp :
      (∑ i : Fin m, ∑ j : Fin m, z i * z j * dualCorrKernel (pts i) (pts j)) =
        besselDualOpt * (dualWeightZero * (∑ i : Fin m, z i) ^ 2 +
          dualWeightShell *
            (∑ i : Fin m, ∑ j : Fin m,
              z i * z j * omega5 (besselRoot5D * dist (pts i) (pts j))) +
          dualWeightInf *
            (∑ i : Fin m, ∑ j : Fin m,
              z i * z j * (if pts i = pts j then (1 : ℝ) else 0))) := by
    unfold dualCorrKernel
    simp_rw [hdecomp]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexp]
  have h1 : 0 ≤ (∑ i : Fin m, z i) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      z i * z j * omega5 (besselRoot5D * dist (pts i) (pts j)) :=
    omega5_matrix_posSemidef besselRoot5D_pos.le pts z
  have h3 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      z i * z j * (if pts i = pts j then (1 : ℝ) else 0) :=
    eqKernel_posSemidef pts z
  have hw0 := dualWeightZero_pos.le
  have hw1 := dualWeightShell_pos.le
  have hwinf := dualWeightInf_pos.le
  have hB := besselDualOpt_pos.le
  positivity

/-- A general 5D quadratic configuration cut supported on `pts : Fin arity → Space5` with
matrix `coeff : Fin arity → Fin arity → ℝ` and nonnegative dual weight `weight ≥ 0`. -/
structure AvoidingCut5D where
  arity : ℕ
  pts : Fin arity → Space5
  coeff : Fin arity → Fin arity → ℝ
  weight : ℝ
  weight_nonneg : 0 ≤ weight

/-- Isotropic `SO(5)` radial Fourier response of `C` at frequency `t ≥ 0` (dropping unit-distance
pairs or keeping them — note `omega5` at `dist = 1` vanishes against `(w₀, w₁)` either way; here we
include all non-unit pairs `dist (pts i) (pts j) ≠ 1`, or all pairs since `dualNormCorr 1 = 0`). -/
def AvoidingCut5D.response (C : AvoidingCut5D) (t : ℝ) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity,
    if dist (C.pts i) (C.pts j) = 1 then 0
    else C.coeff i j * omega5 (dist (C.pts i) (C.pts j) * t)

/-- Expectation `∑ i, ∑ j, C.coeff i j * dualCorrKernel (C.pts i) (C.pts j)` of `C` under `M*`. -/
def AvoidingCut5D.dualExpectation (C : AvoidingCut5D) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity,
    C.coeff i j * dualCorrKernel (C.pts i) (C.pts j)

/-- Exact duality identity linking `C.response` at `{0, y₀, ∞}` to `C.dualExpectation`. -/
theorem AvoidingCut5D.weighted_response_eq_dualExpectation (C : AvoidingCut5D) :
    besselDualOpt *
      (dualWeightZero * C.response 0 +
        dualWeightShell * C.response besselRoot5D +
        dualWeightInf *
          (∑ i : Fin C.arity, ∑ j : Fin C.arity,
            if dist (C.pts i) (C.pts j) = 0 then C.coeff i j else 0)) =
      C.dualExpectation := by
  unfold AvoidingCut5D.response AvoidingCut5D.dualExpectation dualCorrKernel
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hd0 : dist (C.pts i) (C.pts j) = 0
  · simp only [hd0, zero_ne_one, ↓reduceIte, zero_mul, omega5_zero, mul_one, dualNormCorr_zero]
    calc besselDualOpt *
          (dualWeightZero * C.coeff i j + dualWeightShell * C.coeff i j + dualWeightInf * C.coeff i j)
      _ = besselDualOpt * ((dualWeightZero + dualWeightShell + dualWeightInf) * C.coeff i j) := by
        ring
      _ = C.coeff i j * besselDualOpt := by
        rw [dualWeights_sum_eq_one, one_mul, mul_comm]
  · by_cases hd1 : dist (C.pts i) (C.pts j) = 1
    · simp only [hd1, one_ne_zero, ↓reduceIte, dualNormCorr_one]
      ring
    · simp only [hd0, hd1, ↓reduceIte, mul_zero, omega5_zero, mul_one, add_zero,
        dualNormCorr_of_ne_zero hd0, mul_comm (dist (C.pts i) (C.pts j)) besselRoot5D]
      ring

/-- **Master General-Cut 5D Spectral Dual Barrier**:
For **any** finite family `cuts : List AvoidingCut5D` of 5D configuration cuts whose expectations
under `dualCorrKernel` are nonnegative (`∀ C ∈ cuts, 0 ≤ C.dualExpectation`), any dual profile
`H(t) = B + c5 * omega5 t + c3 * sinc t + cCos * cos t - ∑ C.weight * C.response t` satisfying
`1 ≤ H(0)` and `∀ t > 0, 0 ≤ H(t)` obeys `besselDualOpt ≤ B`. -/
theorem generalCutDual_ge_besselDualOpt {B c5 c3 cCos : ℝ}
    (cuts : List AvoidingCut5D)
    (h_cuts_ok : ∀ C ∈ cuts, 0 ≤ C.dualExpectation)
    (h_zero : 1 ≤ B + c5 + c3 + cCos - (cuts.map fun C => C.weight * C.response 0).sum)
    (h_pos : ∀ t : ℝ, 0 < t →
      0 ≤ B + c5 * omega5 t + c3 * Real.sinc t + cCos * Real.cos t -
        (cuts.map fun C => C.weight * C.response t).sum) :
    besselDualOpt ≤ B := by
  let diagSum (C : AvoidingCut5D) : ℝ :=
    ∑ i : Fin C.arity, ∑ j : Fin C.arity,
      if dist (C.pts i) (C.pts j) = 0 then C.coeff i j else 0
  let R (t : ℝ) : ℝ :=
    -((cuts.map fun C => C.weight * (C.response t - diagSum C)).sum)
  let M_cut (C : AvoidingCut5D) : ℝ :=
    C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity,
      if dist (C.pts i) (C.pts j) = 0 then 0
      else |C.coeff i j| * (6 / dist (C.pts i) (C.pts j))
  have hC_decay : ∀ (C : AvoidingCut5D) {t : ℝ}, 1 ≤ t →
      |C.weight * (C.response t - diagSum C)| ≤ M_cut C / t := by
    intro C t ht1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hdiff : C.response t - diagSum C =
        ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          if dist (C.pts i) (C.pts j) = 0 ∨ dist (C.pts i) (C.pts j) = 1 then 0
          else C.coeff i j * omega5 (dist (C.pts i) (C.pts j) * t) := by
      dsimp [AvoidingCut5D.response, diagSum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : dist (C.pts i) (C.pts j) = 0
      · simp [h0]
      · by_cases h1 : dist (C.pts i) (C.pts j) = 1 <;> simp [h0, h1]
    rw [hdiff, abs_mul, abs_of_nonneg C.weight_nonneg]
    dsimp [M_cut]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.weight_nonneg
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases h0 : dist (C.pts i) (C.pts j) = 0
    · simp [h0]
    · simp only [h0, false_or, ↓reduceIte]
      have hd_pos : 0 < dist (C.pts i) (C.pts j) :=
        lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      by_cases h1 : dist (C.pts i) (C.pts j) = 1
      · simp only [h1, ↓reduceIte, abs_zero]
        positivity
      · simp only [h1, ↓reduceIte, abs_mul]
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        let x : ℝ := dist (C.pts i) (C.pts j) * t
        have hx_pos : 0 < x := mul_pos hd_pos ht_pos
        by_cases hx1 : x ≤ 1
        · have hle1 : |omega5 x| ≤ 1 := abs_omega5_le_one x
          have h1_le : (1 : ℝ) ≤ 6 / dist (C.pts i) (C.pts j) / t := by
            rw [div_div, le_div_iff₀ hx_pos]
            dsimp [x]; linarith
          exact hle1.trans h1_le
        · push Not at hx1
          have htail := abs_omega5_le_tail hx_pos
          have hle6 : 3 * (x + 1) / x ^ 3 ≤ 6 / x := by
            rw [div_le_div_iff₀ (pow_pos hx_pos 3) hx_pos]
            have hfac : 6 * x ^ 3 - 3 * (x + 1) * x = 3 * x * ((x - 1) * (2 * x + 1)) := by ring
            have hnn : 0 ≤ 3 * x * ((x - 1) * (2 * x + 1)) :=
              mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
            linarith
          have heq : 6 / dist (C.pts i) (C.pts j) / t = 6 / x := by
            dsimp [x]; rw [div_div]
          rw [heq]
          exact htail.trans hle6
  have hM_nn : ∀ C : AvoidingCut5D, 0 ≤ M_cut C := by
    intro C
    dsimp [M_cut]
    refine mul_nonneg C.weight_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    by_cases h0 : dist (C.pts i) (C.pts j) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hd_pos : 0 < dist (C.pts i) (C.pts j) := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      positivity
  have hlist_decay : ∀ (cs : List AvoidingCut5D) {t : ℝ}, 1 ≤ t →
      |(cs.map fun C => C.weight * (C.response t - diagSum C)).sum| ≤
        (cs.map M_cut).sum / t := by
    intro cs t ht1
    induction cs with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons, add_div]
      exact (abs_add_le _ _).trans (add_le_add (hC_decay C ht1) ih)
  have hlist_M_nn : ∀ cs : List AvoidingCut5D, 0 ≤ (cs.map M_cut).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons C rest ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (hM_nn C) ih
  let D_tot : ℝ := (cuts.map fun C => C.weight * diagSum C).sum
  have hinf : 0 ≤ (B - D_tot) - cCos := by
    refine sub_cCos_nonneg_of_decaying_tail (L := B - D_tot) (c5 := c5) (c3 := c3) (cCos := cCos)
      (R := R) (M := (cuts.map M_cut).sum) (hlist_M_nn cuts)
      (fun ht1 => by dsimp [R]; rw [abs_neg]; exact hlist_decay cuts ht1) (fun t ht => ?_)
    have hp := h_pos t ht
    have hsplit : (cuts.map fun C => C.weight * C.response t).sum =
        D_tot + (cuts.map fun C => C.weight * (C.response t - diagSum C)).sum := by
      dsimp [D_tot]
      clear hp h_zero h_pos h_cuts_ok R
      induction cuts with
      | nil => simp
      | cons C rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    dsimp [R]
    linarith
  have hy0 := h_pos besselRoot5D besselRoot5D_pos
  have hw0 := dualWeightZero_pos
  have hw1 := dualWeightShell_pos
  have hwinf := dualWeightInf_pos
  have hcuts_exp :
      besselDualOpt *
        (dualWeightZero * (cuts.map fun C => C.weight * C.response 0).sum +
          dualWeightShell * (cuts.map fun C => C.weight * C.response besselRoot5D).sum +
          dualWeightInf * D_tot) =
        (cuts.map fun C => C.weight * C.dualExpectation).sum := by
    dsimp [D_tot]
    clear hinf hy0 h_zero h_pos h_cuts_ok R
    induction cuts with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hC := C.weighted_response_eq_dualExpectation
      have hlin :
          besselDualOpt *
            (dualWeightZero * (C.weight * C.response 0 + (rest.map fun D => D.weight * D.response 0).sum) +
              dualWeightShell * (C.weight * C.response besselRoot5D +
                (rest.map fun D => D.weight * D.response besselRoot5D).sum) +
              dualWeightInf * (C.weight * diagSum C + (rest.map fun D => D.weight * diagSum D).sum)) =
          C.weight * (besselDualOpt *
            (dualWeightZero * C.response 0 + dualWeightShell * C.response besselRoot5D +
              dualWeightInf * diagSum C)) +
          besselDualOpt *
            (dualWeightZero * (rest.map fun D => D.weight * D.response 0).sum +
              dualWeightShell * (rest.map fun D => D.weight * D.response besselRoot5D).sum +
              dualWeightInf * (rest.map fun D => D.weight * diagSum D).sum) := by
        ring
      rw [hlin, hC, ih]
  have hcuts_nn : 0 ≤ (cuts.map fun C => C.weight * C.dualExpectation).sum := by
    have haux : ∀ cs : List AvoidingCut5D,
        (∀ C ∈ cs, 0 ≤ C.dualExpectation) →
        0 ≤ (cs.map fun C => C.weight * C.dualExpectation).sum := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons C rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg
          (mul_nonneg C.weight_nonneg (hcs C List.mem_cons_self))
          (ih fun D hD => hcs D (List.mem_cons_of_mem C hD))
    exact haux cuts h_cuts_ok
  have hsum := dualWeights_sum_eq_one
  have hom5 := dualWeights_omega5_zero
  have hsinc := dualWeights_sinc_zero
  have hcos := dualWeights_cos_eq
  have hcomb :
      dualWeightZero * (B + c5 + c3 + cCos - (cuts.map fun C => C.weight * C.response 0).sum) +
        dualWeightShell * (B + c5 * omega5 besselRoot5D + c3 * Real.sinc besselRoot5D +
          cCos * Real.cos besselRoot5D -
          (cuts.map fun C => C.weight * C.response besselRoot5D).sum) +
        dualWeightInf * ((B - D_tot) - cCos) =
      (dualWeightZero + dualWeightShell + dualWeightInf) * B +
        c5 * (dualWeightZero + dualWeightShell * omega5 besselRoot5D) +
        c3 * (dualWeightZero + dualWeightShell * Real.sinc besselRoot5D) +
        cCos * (dualWeightZero + dualWeightShell * Real.cos besselRoot5D - dualWeightInf) -
        (dualWeightZero * (cuts.map fun C => C.weight * C.response 0).sum +
          dualWeightShell * (cuts.map fun C => C.weight * C.response besselRoot5D).sum +
          dualWeightInf * D_tot) := by
    ring
  rw [hsum, hom5, hsinc, hcos] at hcomb
  simp only [one_mul, mul_zero, add_zero] at hcomb
  have hge1 : dualWeightZero ≤
      B - (dualWeightZero * (cuts.map fun C => C.weight * C.response 0).sum +
        dualWeightShell * (cuts.map fun C => C.weight * C.response besselRoot5D).sum +
        dualWeightInf * D_tot) := by
    nlinarith
  have hB_pos := besselDualOpt_pos
  have hcut_term_nn :
      0 ≤ dualWeightZero * (cuts.map fun C => C.weight * C.response 0).sum +
        dualWeightShell * (cuts.map fun C => C.weight * C.response besselRoot5D).sum +
        dualWeightInf * D_tot := by
    refine nonneg_of_mul_nonneg_right ?_ hB_pos
    linarith [hcuts_exp, hcuts_nn]
  unfold dualWeightZero at hge1 hcut_term_nn
  linarith

/-! ## Barrier Family A: Arbitrary-Arity Doubly-Nonnegative (`DNN` / `ϑ'`) SDP Cuts -/

/-- Any cut `C` that is nonnegative on every symmetric, positive-semidefinite, entrywise-nonnegative
matrix vanishing on unit-distance pairs automatically satisfies `0 ≤ C.dualExpectation`. -/
theorem dnnCut_dualExpectation_nonneg (C : AvoidingCut5D)
    (h_dnn : ∀ M : Fin C.arity → Fin C.arity → ℝ,
      (∀ i j, M i j = M j i) →
      (∀ i j, 0 ≤ M i j) →
      (∀ i j, dist (C.pts i) (C.pts j) = 1 → M i j = 0) →
      (∀ z : Fin C.arity → ℝ, 0 ≤ ∑ i, ∑ j, z i * z j * M i j) →
      0 ≤ ∑ i, ∑ j, C.coeff i j * M i j) :
    0 ≤ C.dualExpectation :=
  h_dnn (fun i j => dualCorrKernel (C.pts i) (C.pts j))
    (fun i j => dualCorrKernel_symm (C.pts i) (C.pts j))
    (fun i j => dualCorrKernel_nonneg (C.pts i) (C.pts j))
    (fun _ _ h => dualCorrKernel_unit_eq_zero h)
    (dualCorrKernel_posSemidef C.pts)

/-! ## Barrier Family B: Spectral Hypermetric Formula, All `m ≤ 4` Hypermetric Cuts, and Odd Chains -/

/-- The `m`-point integer hypermetric cut `S(S - 1) ≥ 0` (`S = ∑ b_i x_i`) at `pts : Fin m → Space5`. -/
def hypermetricCut5D {m : ℕ} (pts : Fin m → Space5) (b : Fin m → ℤ)
    {w : ℝ} (hw : 0 ≤ w) : AvoidingCut5D where
  arity := m
  pts := pts
  coeff := fun i j => if i = j then (b i : ℝ) ^ 2 - (b i : ℝ) else (b i : ℝ) * (b j : ℝ)
  weight := w
  weight_nonneg := hw

/-- Pointwise validity of `hypermetricCut5D` on all `{0, 1}`-valued vectors `x : Fin m → ℝ`. -/
theorem hypermetricCut5D_pointwise_nonneg {m : ℕ} (pts : Fin m → Space5) (b : Fin m → ℤ)
    {w : ℝ} (hw : 0 ≤ w) (x : Fin m → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      (hypermetricCut5D pts b hw).coeff i j * (x i * x j) := by
  have hx_sq : ∀ i : Fin m, x i * x i = x i := by
    intro i; rcases hx i with h0 | h1
    · simp [h0]
    · simp [h1]
  let S_int : ℤ := ∑ i : Fin m, if x i = 1 then b i else 0
  have hS_real : (S_int : ℝ) = ∑ i : Fin m, (b i : ℝ) * x i := by
    dsimp [S_int]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hx i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hexp :
      (∑ i : Fin m, ∑ j : Fin m,
        (hypermetricCut5D pts b hw).coeff i j * (x i * x j)) =
        (S_int : ℝ) * ((S_int : ℝ) - 1) := by
    rw [hS_real, mul_sub, mul_one, Finset.sum_mul]
    dsimp [hypermetricCut5D]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have h1 :
        (∑ j : Fin m,
          (if i = j then (b i : ℝ) ^ 2 - (b i : ℝ) else (b i : ℝ) * (b j : ℝ)) * (x i * x j)) =
        ∑ j : Fin m, ((b i : ℝ) * x i * ((b j : ℝ) * x j) -
          if i = j then (b i : ℝ) * x i else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have h1' : (b i : ℝ) * x i * ((b i : ℝ) * x i) = (b i : ℝ) ^ 2 * (x i * x i) := by ring
        rw [h1', hx_sq i]
        ring
      · simp only [hij, ↓reduceIte]; ring
    rw [h1, Finset.sum_sub_distrib]
    simp
  rw [hexp]
  have hint_nn : (0 : ℤ) ≤ S_int * (S_int - 1) := by
    by_cases h1 : 1 ≤ S_int
    · exact mul_nonneg (by omega) (by omega)
    · have hle0 : S_int ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos hle0 (by omega)
  exact_mod_cast hint_nn

/-- **Spectral Hypermetric Lower Bound on Distinct Point Configurations**:
For any injective point configuration `pts : Fin m → Space5` and integer vector `b : Fin m → ℤ`,
`dualExpectation (hypermetricCut5D pts b) ≥ B₅* * (w_∞ ∑ b_i² + w₀ (∑ b_i)² - ∑ b_i)`. -/
theorem hypermetricCut5D_dualExpectation_ge_of_injective {m : ℕ}
    {pts : Fin m → Space5} (h_inj : Function.Injective pts) (b : Fin m → ℤ)
    {w : ℝ} (hw : 0 ≤ w) :
    besselDualOpt *
      (dualWeightInf * (∑ i : Fin m, (b i : ℝ) ^ 2) +
        dualWeightZero * (∑ i : Fin m, (b i : ℝ)) ^ 2 -
        (∑ i : Fin m, (b i : ℝ))) ≤
      (hypermetricCut5D pts b hw).dualExpectation := by
  let z : Fin m → ℝ := fun i => (b i : ℝ)
  have hterm : ∀ i j : Fin m,
      (hypermetricCut5D pts b hw).coeff i j * dualCorrKernel (pts i) (pts j) =
        besselDualOpt *
          (dualWeightZero * (z i * z j) +
            dualWeightShell * (z i * z j * omega5 (besselRoot5D * dist (pts i) (pts j))) +
            if i = j then dualWeightInf * z i ^ 2 - z i else 0) := by
    intro i j
    dsimp [hypermetricCut5D, dualCorrKernel, z]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, dist_self, dualNormCorr_zero, mul_zero, omega5_zero, mul_one]
      have hsum := dualWeights_sum_eq_one
      calc ((b i : ℝ) ^ 2 - (b i : ℝ)) * besselDualOpt
        _ = besselDualOpt *
              ((dualWeightZero + dualWeightShell + dualWeightInf) * (b i : ℝ) ^ 2 - (b i : ℝ)) := by
          rw [hsum, one_mul]; ring
        _ = besselDualOpt *
              (dualWeightZero * ((b i : ℝ) * (b i : ℝ)) +
                dualWeightShell * ((b i : ℝ) * (b i : ℝ)) +
                (dualWeightInf * (b i : ℝ) ^ 2 - (b i : ℝ))) := by ring
    · have hd_ne : dist (pts i) (pts j) ≠ 0 :=
        dist_ne_zero.mpr (fun heq => hij (h_inj heq))
      simp only [hij, ↓reduceIte, dualNormCorr_of_ne_zero hd_ne]
      ring
  have hexp :
      (hypermetricCut5D pts b hw).dualExpectation =
        besselDualOpt *
          (dualWeightInf * (∑ i : Fin m, z i ^ 2) +
            dualWeightZero * (∑ i : Fin m, z i) ^ 2 -
            (∑ i : Fin m, z i) +
            dualWeightShell *
              (∑ i : Fin m, ∑ j : Fin m,
                z i * z j * omega5 (besselRoot5D * dist (pts i) (pts j)))) := by
    unfold AvoidingCut5D.dualExpectation
    change (∑ i : Fin m, ∑ j : Fin m,
      (hypermetricCut5D pts b hw).coeff i j * dualCorrKernel (pts i) (pts j)) = _
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiag :
        (∑ i : Fin m, ∑ j : Fin m, if i = j then dualWeightInf * z i ^ 2 - z i else 0) =
          dualWeightInf * (∑ i : Fin m, z i ^ 2) - ∑ i : Fin m, z i := by
      have hinner : ∀ i : Fin m,
          (∑ j : Fin m, if i = j then dualWeightInf * z i ^ 2 - z i else 0) =
            dualWeightInf * z i ^ 2 - z i := fun i => by simp
      simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hdiag, ← Finset.sum_mul, ← sq]
    ring
  rw [hexp]
  have hpsd := omega5_matrix_posSemidef besselRoot5D_pos.le pts z
  have hw1 := dualWeightShell_pos.le
  have hB := besselDualOpt_pos.le
  have hadd : 0 ≤ besselDualOpt * (dualWeightShell *
      (∑ i : Fin m, ∑ j : Fin m, z i * z j * omega5 (besselRoot5D * dist (pts i) (pts j)))) :=
    mul_nonneg hB (mul_nonneg hw1 hpsd)
  dsimp [z] at hadd ⊢
  linarith

/-- Separate the quadratic and linear moments of the integer form. -/
theorem hypermetricCut5D_dualExpectation_eq {n : ℕ} (p : Fin n → Space5) (c : Fin n → ℤ)
    {w : ℝ} (hw : 0 ≤ w) :
    (hypermetricCut5D p c hw).dualExpectation =
      (∑ i : Fin n, ∑ j : Fin n, (c i : ℝ) * (c j : ℝ) * dualCorrKernel (p i) (p j)) -
        besselDualOpt * (∑ i : Fin n, (c i : ℝ)) := by
  unfold AvoidingCut5D.dualExpectation hypermetricCut5D
  dsimp only
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n,
        (if i = j then (c i : ℝ) ^ 2 - (c i : ℝ) else (c i : ℝ) * (c j : ℝ)) *
          dualCorrKernel (p i) (p j)) =
      (∑ j : Fin n, (c i : ℝ) * (c j : ℝ) * dualCorrKernel (p i) (p j)) -
        besselDualOpt * (c i : ℝ) := by
    intro i
    have h1 :
        (∑ j : Fin n,
          (if i = j then (c i : ℝ) ^ 2 - (c i : ℝ) else (c i : ℝ) * (c j : ℝ)) *
            dualCorrKernel (p i) (p j)) =
        ∑ j : Fin n,
          ((c i : ℝ) * (c j : ℝ) * dualCorrKernel (p i) (p j) -
            if i = j then besselDualOpt * (c i : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, dualCorrKernel_self]; ring
      · simp only [hij, ↓reduceIte]; ring
    rw [h1, Finset.sum_sub_distrib]
    simp
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

/-- Coalescing duplicate points in `hypermetricCut5D` reduces `pts : Fin m → Space5` to an
injective configuration of arity `k ≤ m` with the same `dualExpectation` and coefficient sum. -/
theorem exists_injective_hypermetric_eq {m : ℕ} (pts : Fin m → Space5) (b : Fin m → ℤ)
    {w : ℝ} (hw : 0 ≤ w) :
    ∃ (k : ℕ) (_ : k ≤ m) (pts' : Fin k → Space5) (_ : Function.Injective pts') (b' : Fin k → ℤ),
      (hypermetricCut5D pts b hw).dualExpectation =
        (hypermetricCut5D pts' b' hw).dualExpectation ∧
      (∑ i, (b i : ℝ)) = ∑ u, (b' u : ℝ) := by
  classical
  let S : Finset Space5 := Finset.univ.image pts
  let k : ℕ := S.card
  have hk_le : k ≤ m := by
    calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := Fintype.card_fin m
  let e : Fin k ≃ {p // p ∈ S} := Fintype.equivOfCardEq (by simp [k])
  let pts' : Fin k → Space5 := fun u => (e u).1
  have hinj : Function.Injective pts' := fun u v huv => e.injective (Subtype.ext huv)
  let b' : Fin k → ℤ := fun u =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => pts i = pts' u), b i
  refine ⟨k, hk_le, pts', hinj, b', ?_⟩
  let φ : Fin m → Fin k := fun i =>
    e.symm ⟨pts i, Finset.mem_image_of_mem pts (Finset.mem_univ i)⟩
  have hφ_pts : ∀ i : Fin m, pts' (φ i) = pts i := fun i =>
    congr_arg Subtype.val (e.apply_symm_apply _)
  have hsum_b' : ∀ g : Fin k → ℝ,
      (∑ u : Fin k, (b' u : ℝ) * g u) = ∑ i : Fin m, (b i : ℝ) * g (φ i) := by
    intro g
    dsimp [b']
    push_cast
    simp_rw [Finset.sum_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (φ i)]
    · simp [hφ_pts i]
    · intro u _ hne
      have hpts_ne : pts i ≠ pts' u := fun h => hne (hinj ((hφ_pts i).trans h)).symm
      simp [hpts_ne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hlin_sum : (∑ u : Fin k, (b' u : ℝ)) = ∑ i : Fin m, (b i : ℝ) := by
    simpa using hsum_b' (fun _ => 1)
  have hquad_sum :
      (∑ u : Fin k, ∑ v : Fin k, (b' u : ℝ) * (b' v : ℝ) * dualCorrKernel (pts' u) (pts' v)) =
        ∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualCorrKernel (pts i) (pts j) := by
    calc ∑ u : Fin k, ∑ v : Fin k, (b' u : ℝ) * (b' v : ℝ) * dualCorrKernel (pts' u) (pts' v)
      _ = ∑ u : Fin k, (b' u : ℝ) * (∑ v : Fin k, (b' v : ℝ) * dualCorrKernel (pts' u) (pts' v)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ i : Fin m, (b i : ℝ) * (∑ v : Fin k, (b' v : ℝ) * dualCorrKernel (pts' (φ i)) (pts' v)) :=
        hsum_b' _
      _ = ∑ i : Fin m, (b i : ℝ) * (∑ j : Fin m, (b j : ℝ) * dualCorrKernel (pts' (φ i)) (pts' (φ j))) := by
        refine Finset.sum_congr rfl fun i _ => congr_arg ((b i : ℝ) * ·) (hsum_b' _)
      _ = ∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualCorrKernel (pts i) (pts j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφ_pts i, hφ_pts j]; ring
  rw [hypermetricCut5D_dualExpectation_eq, hypermetricCut5D_dualExpectation_eq,
    hlin_sum, hquad_sum]
  exact ⟨rfl, rfl⟩

/-- **Universal `m ≤ 4` Integer Hypermetric Barrier on `ℝ⁵`**:
For every arity `m ≤ 4`, every point configuration `pts : Fin m → Space5` (including all planar
and spatial 4-point `pythT` configurations), and every integer weight vector `b : Fin m → ℤ`,
`0 ≤ (hypermetricCut5D pts b hw).dualExpectation`. -/
theorem hypermetric_arity_le_four_dualExpectation_nonneg {m : ℕ} (hm : m ≤ 4)
    (pts : Fin m → Space5) (b : Fin m → ℤ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ (hypermetricCut5D pts b hw).dualExpectation := by
  obtain ⟨k, hk_m, pts', hinj, b', heq, _⟩ := exists_injective_hypermetric_eq pts b hw
  rw [heq]
  have hk4 : k ≤ 4 := hk_m.trans hm
  by_cases hall_nn : ∀ u : Fin k, 0 ≤ b' u
  · unfold AvoidingCut5D.dualExpectation hypermetricCut5D
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
    refine mul_nonneg ?_ (dualCorrKernel_nonneg _ _)
    dsimp only
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have hbu : (0 : ℤ) ≤ b' u * (b' u - 1) := by
        by_cases h1 : 1 ≤ b' u
        · exact mul_nonneg (by omega) (by omega)
        · have hz : b' u = 0 := by have := hall_nn u; omega
          simp [hz]
      have hcast : (0 : ℝ) ≤ ((b' u * (b' u - 1) : ℤ) : ℝ) := by exact_mod_cast hbu
      push_cast at hcast
      linarith
    · simp only [huv, ↓reduceIte]
      have hu : (0 : ℝ) ≤ (b' u : ℝ) := by exact_mod_cast hall_nn u
      have hv : (0 : ℝ) ≤ (b' v : ℝ) := by exact_mod_cast hall_nn v
      exact mul_nonneg hu hv
  · push Not at hall_nn
    rcases hall_nn with ⟨u₀, hu₀⟩
    have hbu₀_le : b' u₀ ≤ -1 := by omega
    have hbu₀_real : (b' u₀ : ℝ) ≤ -1 := by exact_mod_cast hbu₀_le
    have hbu₀_sq : (1 : ℝ) ≤ (b' u₀ : ℝ) ^ 2 := by nlinarith
    have hspec := hypermetricCut5D_dualExpectation_ge_of_injective hinj b' hw
    refine le_trans ?_ hspec
    refine mul_nonneg besselDualOpt_pos.le ?_
    let S : ℝ := ∑ u : Fin k, (b' u : ℝ)
    let Q : ℝ := ∑ u : Fin k, (b' u : ℝ) ^ 2
    change 0 ≤ dualWeightInf * Q + dualWeightZero * S ^ 2 - S
    by_cases hS : S ≤ 0
    · have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun u _ => sq_nonneg _
      have hS2_nn : 0 ≤ S ^ 2 := sq_nonneg S
      have hw0 := dualWeightZero_pos.le
      have hwinf := dualWeightInf_pos.le
      nlinarith
    · push Not at hS
      let R : Finset (Fin k) := Finset.univ.erase u₀
      have hcard_R : R.card ≤ 3 := by
        have h1 : R.card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_fin]
        omega
      have hcard_R_real : (R.card : ℝ) ≤ 3 := by exact_mod_cast hcard_R
      have hS_split : S = (b' u₀ : ℝ) + ∑ u ∈ R, (b' u : ℝ) := by
        dsimp [S, R]
        rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ u₀)]
      have hQ_split : Q = (b' u₀ : ℝ) ^ 2 + ∑ u ∈ R, (b' u : ℝ) ^ 2 := by
        dsimp [Q, R]
        rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ u₀)]
      -- Cauchy-Schwarz on `R`: `(∑_{u ∈ R} b'_u)^2 ≤ R.card * ∑_{u ∈ R} b'_u^2 ≤ 3 * ∑_{u ∈ R} b'_u^2`.
      have hcs : (∑ u ∈ R, (b' u : ℝ)) ^ 2 ≤ 3 * ∑ u ∈ R, (b' u : ℝ) ^ 2 := by
        have h1 : (∑ u ∈ R, (b' u : ℝ) * 1) ^ 2 ≤
            (∑ u ∈ R, (b' u : ℝ) ^ 2) * (∑ _u ∈ R, (1 : ℝ) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq R (fun u => (b' u : ℝ)) (fun _ => (1 : ℝ))
        simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h1
        have hnn : 0 ≤ ∑ u ∈ R, (b' u : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hsum_R_ge : S + 1 ≤ ∑ u ∈ R, (b' u : ℝ) := by linarith
      have hQ_ge : 1 + (S + 1) ^ 2 / 3 ≤ Q := by
        have hsq_ge : (S + 1) ^ 2 ≤ (∑ u ∈ R, (b' u : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith) hsum_R_ge
        linarith
      -- Lower-bound `w_∞` and `w_0` numerically: `w_0 > 0.0422` and `w_∞ > 0.4675`.
      have hw0_lo : (422 / 10000 : ℝ) < dualWeightZero :=
        lt_trans (by norm_num) besselDualOpt_gt_rat
      have hwinf_lo : (4675 / 10000 : ℝ) < dualWeightInf := by
        have hsum := dualWeights_sum_eq_one
        have hw0_hi : dualWeightZero < (423 / 10000 : ℝ) :=
          lt_trans besselDualOpt_lt_rat (by norm_num)
        have hw1_hi : dualWeightShell < (4902 / 10000 : ℝ) := by
          unfold dualWeightShell besselDualDen
          have hy_lo := besselRoot5D_gt_rat
          have hy_hi := besselRoot5D_lt_rat
          have hy_pos := besselRoot5D_pos
          have hc_lo := cos_besselRoot5D_bounds.1
          have hden := besselDualDen_pos
          unfold besselDualDen at hden
          rw [div_lt_iff₀ hden]
          have hy2_lo : (57634591968 / 10000000000 : ℝ) ^ 2 < besselRoot5D ^ 2 :=
            sq_lt_sq' (by linarith) hy_lo
          have hy2_hi : besselRoot5D ^ 2 < (57634591970 / 10000000000 : ℝ) ^ 2 :=
            sq_lt_sq' (by linarith) hy_hi
          nlinarith
        linarith
      have hwinf_pos := dualWeightInf_pos
      have h1 : (4675 / 10000 : ℝ) * (1 + (S + 1) ^ 2 / 3) ≤ dualWeightInf * Q :=
        mul_le_mul hwinf_lo.le hQ_ge (by positivity) hwinf_pos.le
      have h2 : (422 / 10000 : ℝ) * S ^ 2 ≤ dualWeightZero * S ^ 2 :=
        mul_le_mul_of_nonneg_right hw0_lo.le (sq_nonneg S)
      nlinarith [sq_nonneg (S - 7 / 4)]

/-- **Arbitrary Odd-Length Alternating-Chain Hypermetric Barrier on `ℝ⁵`**:
For every `k ≥ 1` and every `(2k + 1)`-point configuration `pts : Fin (2 * k + 1) → Space5` with
alternating weights `b i = (-1)^i` (`∑ b_i = 1`, `∑ b_i² = 2k + 1`),
`0 ≤ (hypermetricCut5D pts b hw).dualExpectation` (strictly positive when `pts` is injective). -/
theorem hypermetric_oddAlternatingChain_pos {k : ℕ} (hk : 1 ≤ k)
    {pts : Fin (2 * k + 1) → Space5} (h_inj : Function.Injective pts)
    {w : ℝ} (hw : 0 ≤ w) :
    0 < (hypermetricCut5D pts (fun i : Fin (2 * k + 1) => if i.1 % 2 = 0 then (1 : ℤ) else -1) hw).dualExpectation := by
  let b : Fin (2 * k + 1) → ℤ := fun i => if i.1 % 2 = 0 then 1 else -1
  have hspec := hypermetricCut5D_dualExpectation_ge_of_injective h_inj b hw
  refine lt_of_lt_of_le ?_ hspec
  refine mul_pos besselDualOpt_pos ?_
  have hsq_one : ∀ i : Fin (2 * k + 1), (b i : ℝ) ^ 2 = 1 := by
    intro i; dsimp [b]; by_cases h : i.1 % 2 = 0 <;> simp [h]
  have hQ : (∑ i : Fin (2 * k + 1), (b i : ℝ) ^ 2) = 2 * (k : ℝ) + 1 := by
    simp_rw [hsq_one]
    simp [Nat.cast_add, Nat.cast_mul]
  have hS : (∑ i : Fin (2 * k + 1), (b i : ℝ)) = 1 := by
    have hind : ∀ n : ℕ, (∑ i ∈ Finset.range (2 * n + 1),
        (if i % 2 = 0 then (1 : ℝ) else -1)) = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hrew : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
        rw [hrew, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have h1 : (2 * n + 1) % 2 = 1 := by omega
        have h2 : (2 * n + 1 + 1) % 2 = 0 := by omega
        simp [h1, h2]
    have hfin : (∑ i : Fin (2 * k + 1), (b i : ℝ)) =
        ∑ i ∈ Finset.range (2 * k + 1), (if i % 2 = 0 then (1 : ℝ) else -1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if i % 2 = 0 then (1 : ℝ) else -1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [b]
      by_cases h : i.1 % 2 = 0 <;> simp [h]
    rw [hfin, hind k]
  rw [hQ, hS]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hw0 := dualWeightZero_pos
  have hwinf_gt : (4 / 10 : ℝ) < dualWeightInf := by
    have hgt := dualWeightInf_add_zero_gt_half
    have hw0_hi : dualWeightZero < (5 / 100 : ℝ) := lt_trans besselDualOpt_lt_rat (by norm_num)
    linarith
  nlinarith

/-! ## Barrier Family C: Universal 3-Point Avoiding Boolean Quadric Polytope (`BQP₃`) Realization -/

/-- Binary `{0, 1}` real indicator value `(if x i then 1 else 0)` of a Boolean assignment `x`. -/
def boolInd {m : ℕ} (x : Fin m → Bool) (i : Fin m) : ℝ :=
  if x i then 1 else 0

private theorem forall_fin3 {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2⟩

/-- **Universal 3-Point Avoiding Probability Realization of `dualCorrKernel` on `ℝ⁵`**:
For every three-point configuration `pts : Fin 3 → Space5`, there exists a probability distribution
`p : (Fin 3 → Bool) → ℝ` (`∀ x, 0 ≤ p x`, `∑ x, p x = 1`) supported strictly on unit-distance-avoiding
assignments (`dist (pts i) (pts j) = 1 ∧ x i = true ∧ x j = true → p x = 0`) whose second-moment
matrix equals `dualCorrKernel` (`∀ i j, ∑ x, p x * (boolInd x i * boolInd x j) = dualCorrKernel (pts i) (pts j)`). -/
theorem exists_threePoint_avoiding_probDist (pts : Fin 3 → Space5) :
    ∃ p : (Fin 3 → Bool) → ℝ,
      (∀ x, 0 ≤ p x) ∧
      (∑ x : Fin 3 → Bool, p x) = 1 ∧
      (∀ (x : Fin 3 → Bool) (i j : Fin 3),
        dist (pts i) (pts j) = 1 → x i = true → x j = true → p x = 0) ∧
      (∀ i j : Fin 3,
        (∑ x : Fin 3 → Bool, p x * (boolInd x i * boolInd x j)) =
          dualCorrKernel (pts i) (pts j)) := by
  let w0 : ℝ := besselDualOpt
  let m01 : ℝ := dualCorrKernel (pts 0) (pts 1)
  let m02 : ℝ := dualCorrKernel (pts 0) (pts 2)
  let m12 : ℝ := dualCorrKernel (pts 1) (pts 2)
  -- Padberg triangle inequalities hold directly from `hypermetric_arity_le_four_dualExpectation_nonneg`!
  have htri0 : 0 ≤ w0 - m01 - m02 + m12 := by
    let b : Fin 3 → ℤ := ![-1, 1, 1]
    have h := hypermetric_arity_le_four_dualExpectation_nonneg (by decide) pts b (w := 1) zero_le_one
    unfold AvoidingCut5D.dualExpectation hypermetricCut5D at h
    simp only [Fin.sum_univ_three, Fin.isValue] at h
    have hs01 : dualCorrKernel (pts 1) (pts 0) = m01 := dualCorrKernel_symm _ _
    have hs02 : dualCorrKernel (pts 2) (pts 0) = m02 := dualCorrKernel_symm _ _
    have hs12 : dualCorrKernel (pts 2) (pts 1) = m12 := dualCorrKernel_symm _ _
    dsimp [w0, m01, m02, m12, b] at h hs01 hs02 hs12 ⊢
    norm_num [dualCorrKernel_self, hs01, hs02, hs12] at h
    linarith
  have htri1 : 0 ≤ w0 - m01 - m12 + m02 := by
    let b : Fin 3 → ℤ := ![1, -1, 1]
    have h := hypermetric_arity_le_four_dualExpectation_nonneg (by decide) pts b (w := 1) zero_le_one
    unfold AvoidingCut5D.dualExpectation hypermetricCut5D at h
    simp only [Fin.sum_univ_three, Fin.isValue] at h
    have hs01 : dualCorrKernel (pts 1) (pts 0) = m01 := dualCorrKernel_symm _ _
    have hs02 : dualCorrKernel (pts 2) (pts 0) = m02 := dualCorrKernel_symm _ _
    have hs12 : dualCorrKernel (pts 2) (pts 1) = m12 := dualCorrKernel_symm _ _
    dsimp [w0, m01, m02, m12, b] at h hs01 hs02 hs12 ⊢
    norm_num [dualCorrKernel_self, hs01, hs02, hs12] at h
    linarith
  have htri2 : 0 ≤ w0 - m02 - m12 + m01 := by
    let b : Fin 3 → ℤ := ![1, 1, -1]
    have h := hypermetric_arity_le_four_dualExpectation_nonneg (by decide) pts b (w := 1) zero_le_one
    unfold AvoidingCut5D.dualExpectation hypermetricCut5D at h
    simp only [Fin.sum_univ_three, Fin.isValue] at h
    have hs01 : dualCorrKernel (pts 1) (pts 0) = m01 := dualCorrKernel_symm _ _
    have hs02 : dualCorrKernel (pts 2) (pts 0) = m02 := dualCorrKernel_symm _ _
    have hs12 : dualCorrKernel (pts 2) (pts 1) = m12 := dualCorrKernel_symm _ _
    dsimp [w0, m01, m02, m12, b] at h hs01 hs02 hs12 ⊢
    norm_num [dualCorrKernel_self, hs01, hs02, hs12] at h
    linarith
  have hm01_nn : 0 ≤ m01 := dualCorrKernel_nonneg _ _
  have hm02_nn : 0 ≤ m02 := dualCorrKernel_nonneg _ _
  have hm12_nn : 0 ≤ m12 := dualCorrKernel_nonneg _ _
  have hm01_le : m01 ≤ w0 := dualCorrKernel_le_diag _ _
  have hm02_le : m02 ≤ w0 := dualCorrKernel_le_diag _ _
  have hm12_le : m12 ≤ w0 := dualCorrKernel_le_diag _ _
  have hw0_hi : w0 < (1 / 20 : ℝ) := lt_trans besselDualOpt_lt_rat (by norm_num)
  let t : ℝ := max 0 (max (m01 + m02 - w0) (max (m01 + m12 - w0) (m02 + m12 - w0)))
  have ht_nn : 0 ≤ t := le_max_left _ _
  have ht_ge0 : m01 + m02 - w0 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht_ge1 : m01 + m12 - w0 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have ht_ge2 : m02 + m12 - w0 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have ht_le01 : t ≤ m01 := by
    dsimp [t]
    refine max_le hm01_nn (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have ht_le02 : t ≤ m02 := by
    dsimp [t]
    refine max_le hm02_nn (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have ht_le12 : t ≤ m12 := by
    dsimp [t]
    refine max_le hm12_nn (max_le (by linarith) (max_le (by linarith) (by linarith)))
  let p : (Fin 3 → Bool) → ℝ := fun x =>
    match x 0, x 1, x 2 with
    | true, true, true => t
    | true, true, false => m01 - t
    | true, false, true => m02 - t
    | false, true, true => m12 - t
    | true, false, false => w0 - m01 - m02 + t
    | false, true, false => w0 - m01 - m12 + t
    | false, false, true => w0 - m02 - m12 + t
    | false, false, false => 1 - 3 * w0 + m01 + m02 + m12 - t
  have hsum_univ : ∀ f : (Fin 3 → Bool) → ℝ,
      (∑ x : Fin 3 → Bool, f x) =
        f ![false, false, false] + f ![false, false, true] +
        f ![false, true, false] + f ![false, true, true] +
        f ![true, false, false] + f ![true, false, true] +
        f ![true, true, false] + f ![true, true, true] := by
    intro f
    let e3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun x => (x 0, x 1, x 2)
        invFun := fun b => ![b.1, b.2.1, b.2.2]
        left_inv := fun x => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.sum_comp e3.symm f]
    simp only [e3, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp [p]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> dsimp <;> linarith
  · rw [hsum_univ p]
    dsimp [p]
    ring
  · intro x
    rw [forall_fin3]
    simp only [forall_fin3]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro hdist; rw [dist_self] at hdist; norm_num at hdist
    · intro hdist hx0 hx1
      have hm01_0 : m01 = 0 := dualCorrKernel_unit_eq_zero hdist
      have ht0 : t = 0 := le_antisymm (ht_le01.trans hm01_0.le) ht_nn
      dsimp [p]; rw [hx0, hx1]; cases x 2 <;> dsimp <;> linarith
    · intro hdist hx0 hx2
      have hm02_0 : m02 = 0 := dualCorrKernel_unit_eq_zero hdist
      have ht0 : t = 0 := le_antisymm (ht_le02.trans hm02_0.le) ht_nn
      dsimp [p]; rw [hx0, hx2]; cases x 1 <;> dsimp <;> linarith
    · intro hdist hx1 hx0
      have hm01_0 : m01 = 0 := (dualCorrKernel_symm _ _).trans (dualCorrKernel_unit_eq_zero hdist)
      have ht0 : t = 0 := le_antisymm (ht_le01.trans hm01_0.le) ht_nn
      dsimp [p]; rw [hx0, hx1]; cases x 2 <;> dsimp <;> linarith
    · intro hdist; rw [dist_self] at hdist; norm_num at hdist
    · intro hdist hx1 hx2
      have hm12_0 : m12 = 0 := dualCorrKernel_unit_eq_zero hdist
      have ht0 : t = 0 := le_antisymm (ht_le12.trans hm12_0.le) ht_nn
      dsimp [p]; rw [hx1, hx2]; cases x 0 <;> dsimp <;> linarith
    · intro hdist hx2 hx0
      have hm02_0 : m02 = 0 := (dualCorrKernel_symm _ _).trans (dualCorrKernel_unit_eq_zero hdist)
      have ht0 : t = 0 := le_antisymm (ht_le02.trans hm02_0.le) ht_nn
      dsimp [p]; rw [hx0, hx2]; cases x 1 <;> dsimp <;> linarith
    · intro hdist hx2 hx1
      have hm12_0 : m12 = 0 := (dualCorrKernel_symm _ _).trans (dualCorrKernel_unit_eq_zero hdist)
      have ht0 : t = 0 := le_antisymm (ht_le12.trans hm12_0.le) ht_nn
      dsimp [p]; rw [hx1, hx2]; cases x 0 <;> dsimp <;> linarith
    · intro hdist; rw [dist_self] at hdist; norm_num at hdist
  · have hs10 : dualCorrKernel (pts 1) (pts 0) = m01 := dualCorrKernel_symm _ _
    have hs20 : dualCorrKernel (pts 2) (pts 0) = m02 := dualCorrKernel_symm _ _
    have hs21 : dualCorrKernel (pts 2) (pts 1) = m12 := dualCorrKernel_symm _ _
    have hd0 : dualCorrKernel (pts 0) (pts 0) = w0 := dualCorrKernel_self _
    have hd1 : dualCorrKernel (pts 1) (pts 1) = w0 := dualCorrKernel_self _
    have hd2 : dualCorrKernel (pts 2) (pts 2) = w0 := dualCorrKernel_self _
    rw [forall_fin3]
    simp only [forall_fin3, hsum_univ]
    rw [hd0, hd1, hd2, hs10, hs20, hs21]
    dsimp [p, boolInd, m01, m02, m12]
    refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

/-- Every valid 3-point unit-distance-avoiding cut `C` (`C.arity = 3`) satisfies
`0 ≤ C.dualExpectation`. -/
theorem threePointAvoidingCut_dualExpectation_nonneg (C : AvoidingCut5D) (h3 : C.arity = 3)
    (h_valid : ∀ x : Fin C.arity → Bool,
      (∀ i j, dist (C.pts i) (C.pts j) = 1 → ¬(x i = true ∧ x j = true)) →
      0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity,
        C.coeff i j * (boolInd x i * boolInd x j)) :
    0 ≤ C.dualExpectation := by
  rcases C with ⟨arity, pts, coeff, weight, hw⟩
  dsimp at h3
  subst h3
  obtain ⟨p, hp_nn, _, hp_avoid, hp_mom⟩ := exists_threePoint_avoiding_probDist pts
  unfold AvoidingCut5D.dualExpectation
  dsimp only
  simp_rw [← hp_mom]
  have hrew :
      (∑ i : Fin 3, ∑ j : Fin 3,
        coeff i j * (∑ x : Fin 3 → Bool, p x * (boolInd x i * boolInd x j))) =
      ∑ x : Fin 3 → Bool, p x *
        (∑ i : Fin 3, ∑ j : Fin 3, coeff i j * (boolInd x i * boolInd x j)) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3,
            coeff i j * (∑ x : Fin 3 → Bool, p x * (boolInd x i * boolInd x j)))
      _ = ∑ i : Fin 3, ∑ x : Fin 3 → Bool, ∑ j : Fin 3,
            coeff i j * (p x * (boolInd x i * boolInd x j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ x : Fin 3 → Bool, ∑ i : Fin 3, ∑ j : Fin 3,
            coeff i j * (p x * (boolInd x i * boolInd x j)) :=
        Finset.sum_comm
      _ = ∑ x : Fin 3 → Bool, p x *
            (∑ i : Fin 3, ∑ j : Fin 3, coeff i j * (boolInd x i * boolInd x j)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases hpx : p x = 0
  · rw [hpx, zero_mul]
  · refine mul_nonneg (hp_nn x) (h_valid x fun i j hd ⟨hxi, hxj⟩ => hpx (hp_avoid x i j hd hxi hxj))

/-! ## Barrier Family D: All Centered 5D Regular-Polytope Unit-Distance Spherical Shells -/

/-- Upper bound on `dualNormCorr r` for any shell radius `r ∈ (0, 1]` via `omega5 x ≤ 3 / x²`
on `[π, 3π/2]` and antitonicity of `omega5` on `[0, y₀]`. -/
theorem dualNormCorr_le_on_shell {r x_cap : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hx_pi : Real.pi ≤ x_cap) (hx_3pi2 : x_cap ≤ 3 * Real.pi / 2)
    (hx_le : x_cap ≤ besselRoot5D * r) :
    dualNormCorr r ≤ (423 / 10000 : ℝ) + (4902 / 10000 : ℝ) * (3 / x_cap ^ 2) := by
  rw [dualNormCorr_of_ne_zero hr0.ne']
  have hx_pos : 0 < x_cap := lt_of_lt_of_le Real.pi_pos hx_pi
  have hyr_le : besselRoot5D * r ≤ besselRoot5D :=
    mul_le_of_le_one_right besselRoot5D_pos.le hr1
  have hom_anti : omega5 (besselRoot5D * r) ≤ omega5 x_cap :=
    antitoneOn_omega5_Icc_besselRoot ⟨hx_pos.le, hx_le.trans hyr_le⟩
      ⟨(mul_pos besselRoot5D_pos hr0).le, hyr_le⟩ hx_le
  have hom_ub : omega5 x_cap ≤ 3 / x_cap ^ 2 := by
    rw [omega5_of_ne_zero hx_pos.ne']
    have hsin_nonpos : Real.sin x_cap ≤ 0 := by
      rcases eq_or_lt_of_le hx_pi with rfl | hgt
      · simp
      · have h1 : 0 < x_cap - Real.pi := by linarith
        have h2 : x_cap - Real.pi < Real.pi := by linarith [Real.pi_pos]
        have hpos := Real.sin_pos_of_pos_of_lt_pi h1 h2
        have heq : Real.sin x_cap = -Real.sin (x_cap - Real.pi) := by
          have : x_cap = (x_cap - Real.pi) + Real.pi := by ring
          conv_lhs => rw [this, Real.sin_add_pi]
        linarith
    have hcos_ge : -1 ≤ Real.cos x_cap := Real.neg_one_le_cos x_cap
    have hnum_le : 3 * (Real.sin x_cap - x_cap * Real.cos x_cap) ≤ 3 * x_cap := by nlinarith
    calc 3 * (Real.sin x_cap - x_cap * Real.cos x_cap) / x_cap ^ 3
      _ ≤ (3 * x_cap) / x_cap ^ 3 := div_le_div_of_nonneg_right hnum_le (pow_pos hx_pos 3).le
      _ = 3 / x_cap ^ 2 := by field_simp [hx_pos.ne']
  have hw0_hi : dualWeightZero < (423 / 10000 : ℝ) :=
    lt_trans besselDualOpt_lt_rat (by norm_num)
  have hw1_hi : dualWeightShell < (4902 / 10000 : ℝ) := by
    unfold dualWeightShell besselDualDen
    have hy_lo := besselRoot5D_gt_rat
    have hy_hi := besselRoot5D_lt_rat
    have hy_pos := besselRoot5D_pos
    have hc_lo := cos_besselRoot5D_bounds.1
    have hden := besselDualDen_pos
    unfold besselDualDen at hden
    rw [div_lt_iff₀ hden]
    have hy2_lo : (57634591968 / 10000000000 : ℝ) ^ 2 < besselRoot5D ^ 2 :=
      sq_lt_sq' (by linarith) hy_lo
    have hy2_hi : besselRoot5D ^ 2 < (57634591970 / 10000000000 : ℝ) ^ 2 :=
      sq_lt_sq' (by linarith) hy_hi
    nlinarith
  have hw1_pos := dualWeightShell_pos
  have h3x2_pos : 0 < 3 / x_cap ^ 2 := by positivity
  nlinarith

/-- **Centered Spherical-Shell Barrier for Five-Dimensional Regular Polytopes & Kissing Shells**:
None of the centered unit-distance spherical-shell inequalities `α x₀ - ∑_{v ∈ U} x₀ x_v ≥ 0` on
`S⁴(r) ⊂ ℝ⁵` can violate `dualNormCorr`:
1. Regular 5-simplex (`|U| = 6, α = 1, r = √(5/12)`): `6 * F*(√(5/12)) < 1`.
2. Regular 5-orthoplex (`|U| = 10, α = 2`) & `D₅` kissing shell (`|U| = 40, α = 8`) at `r = √(1/2)`:
   `5 * F*(√(1/2)) < 1`.
3. Equatorial 600-cell (`|U| = 120, α = 26, r = √(1/3)`): `120 * F*(√(1/3)) < 26`
   (unlike `ℝ⁴`, where the 600-cell shell strictly improves the 4D radial-derivative bound!).
4. 5-demihypercube (`|U| = 16, α = 2`) & 5-cube (`|U| = 32, α = 4`) at `r = √(5/8)`:
   `8 * F*(√(5/8)) < 1`.
5. Johnson `J(6, 3)` shells (`|U| = 20, α = 4`) at `r = √(3/8)` and `r = √(3/4)`:
   `5 * F*(r) < 1`. -/
theorem centeredPolytopeShells5D_strictly_feasible :
    6 * dualNormCorr (Real.sqrt (5 / 12)) < 1 ∧
    5 * dualNormCorr (Real.sqrt (1 / 2)) < 1 ∧
    120 * dualNormCorr (Real.sqrt (1 / 3)) < 26 ∧
    8 * dualNormCorr (Real.sqrt (5 / 8)) < 1 ∧
    5 * dualNormCorr (Real.sqrt (3 / 8)) < 1 ∧
    5 * dualNormCorr (Real.sqrt (3 / 4)) < 1 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d4; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by
    have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have hy_lo := besselRoot5D_gt_rat
  -- 1. 5-simplex: r = √(5/12) ∈ [645/1000, 1], x_cap = 3717/1000
  have h1 : 6 * dualNormCorr (Real.sqrt (5 / 12)) < 1 := by
    have hr : (645 / 1000 : ℝ) ≤ Real.sqrt (5 / 12) ∧ Real.sqrt (5 / 12) ≤ 1 :=
      ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
       (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
    have hub := dualNormCorr_le_on_shell (x_cap := 3717 / 1000)
      (by linarith) hr.2 (by linarith) (by linarith) (by nlinarith)
    have hval : 6 * ((423 / 10000 : ℝ) + (4902 / 10000 : ℝ) * (3 / (3717 / 1000 : ℝ) ^ 2)) < 1 := by
      norm_num
    linarith
  -- 2. 5-orthoplex / D₅: r = √(1/2) ∈ [707/1000, 1], x_cap = 4074/1000
  have h2 : 5 * dualNormCorr (Real.sqrt (1 / 2)) < 1 := by
    have hr : (707 / 1000 : ℝ) ≤ Real.sqrt (1 / 2) ∧ Real.sqrt (1 / 2) ≤ 1 :=
      ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
       (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
    have hub := dualNormCorr_le_on_shell (x_cap := 4074 / 1000)
      (by linarith) hr.2 (by linarith) (by linarith) (by nlinarith)
    have hval : 5 * ((423 / 10000 : ℝ) + (4902 / 10000 : ℝ) * (3 / (4074 / 1000 : ℝ) ^ 2)) < 1 := by
      norm_num
    linarith
  -- 3. Equatorial 600-cell: r = √(1/3) ∈ [577/1000, 1], x_cap = 3325/1000
  have h3 : 120 * dualNormCorr (Real.sqrt (1 / 3)) < 26 := by
    have hr : (577 / 1000 : ℝ) ≤ Real.sqrt (1 / 3) ∧ Real.sqrt (1 / 3) ≤ 1 :=
      ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
       (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
    have hub := dualNormCorr_le_on_shell (x_cap := 3325 / 1000)
      (by linarith) hr.2 (by linarith) (by linarith) (by nlinarith)
    have hval : 120 * ((423 / 10000 : ℝ) + (4902 / 10000 : ℝ) * (3 / (3325 / 1000 : ℝ) ^ 2)) < 26 := by
      norm_num
    linarith
  -- 4. 5-demihypercube / 5-cube: r = √(5/8) ∈ [790/1000, 1], x_cap = 4553/1000
  have h4 : 8 * dualNormCorr (Real.sqrt (5 / 8)) < 1 := by
    have hr : (790 / 1000 : ℝ) ≤ Real.sqrt (5 / 8) ∧ Real.sqrt (5 / 8) ≤ 1 :=
      ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
       (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
    have hub := dualNormCorr_le_on_shell (x_cap := 4553 / 1000)
      (by linarith) hr.2 (by linarith) (by linarith) (by nlinarith)
    have hval : 8 * ((423 / 10000 : ℝ) + (4902 / 10000 : ℝ) * (3 / (4553 / 1000 : ℝ) ^ 2)) < 1 := by
      norm_num
    linarith
  -- 5. Johnson J(6, 3) at r = √(3/8) ∈ [612/1000, 1], x_cap = 3527/1000
  have h5 : 5 * dualNormCorr (Real.sqrt (3 / 8)) < 1 := by
    have hr : (612 / 1000 : ℝ) ≤ Real.sqrt (3 / 8) ∧ Real.sqrt (3 / 8) ≤ 1 :=
      ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
       (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
    have hub := dualNormCorr_le_on_shell (x_cap := 3527 / 1000)
      (by linarith) hr.2 (by linarith) (by linarith) (by nlinarith)
    have hval : 5 * ((423 / 10000 : ℝ) + (4902 / 10000 : ℝ) * (3 / (3527 / 1000 : ℝ) ^ 2)) < 1 := by
      norm_num
    linarith
  -- 6. Johnson J(6, 3) at r = √(3/4) ∈ [866/1000, 1], x_cap = 4710/1000
  have h6 : 5 * dualNormCorr (Real.sqrt (3 / 4)) < 1 := by
    have hr : (866 / 1000 : ℝ) ≤ Real.sqrt (3 / 4) ∧ Real.sqrt (3 / 4) ≤ 1 :=
      ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
       (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
    have hub := dualNormCorr_le_on_shell (x_cap := 4710 / 1000)
      (by linarith) hr.2 (by linarith) (by linarith) (by nlinarith)
    have hval : 5 * ((423 / 10000 : ℝ) + (4902 / 10000 : ℝ) * (3 / (4710 / 1000 : ℝ) ^ 2)) < 1 := by
      norm_num
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end

end TruthMines.UnitDistanceDensity5D
