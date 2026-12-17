module

public import TruthMines.YangMills4DMassGap.CorrelatorBetaDerivativeAndThermalBridge
public import TruthMines.YangMills4DMassGap.UnconditionalLoopConfinement

/-!
# Quantitative Weak-Coupling (`β → ∞`) Free-Energy Asymptotics, `O(ln β / β)` Plaquette-Defect & String-Tension Decay, and Infinite-Volume Free-Energy Limit

Upgrades the non-constructive weak-coupling (`β → ∞`) existence thresholds (`∃ β₀ > 0`) in
`PlaquetteThermodynamics`, `UnconditionalLoopConfinement`, and `ActionSusceptibilityAndThermodynamics`
to **explicit, closed-form, constructive, 4D-volume-uniform quantitative rates** across all
`N ≥ 2` and all 4D periodic tori `L`:

1. **Exact Unitary Frobenius–Defect Identity & Constructive Compact `SU(N)` Haar Frobenius-Ball
   Lower Bound** (`frobNormSq`, `frobNormSq_sub_one_of_mem_unitaryGroup`,
   `plaquetteDefect_eq_frobNormSq_div`, `plaquetteDefect_le_two_div_dim_mul_sum_frobNormSq`,
   `sunFrobBall_measureReal_ge`):
   - Proves `1 - Re Tr(W) / N = ‖W - I_N‖_F² / (2 N)` for every `W ∈ U(N)` and unitary
     bi-invariance of `‖·‖_F²`, yielding quadratic plaquette-defect subadditivity
     `1 - Re Tr(U_p) / N ≤ (2 / N) ∑_{k : Fin 4} ‖U_{e_k} - I_N‖_F²`.
   - Combines an explicit `K^{2 N²}` grid partition of `[-1, 1]^{2 N²}` with `sunHaar N` left
     translation invariance to establish the constructive polynomial Haar-measure lower bound
     `(K^{2 N²})⁻¹ ≤ (sunHaar N).real { W : SUN N | ‖W - I_N‖_F² ≤ 8 N² / K² }` for all `K ≥ 1`.

2. **Two-Sided Volume-Uniform `-Θ_N(ln β)` 4D Free-Energy Density Asymptotics & Subsequential
   Infinite-Volume Thermodynamic Limit** (`three_mul_card_link4D_eq_two_mul_card_plaquette4D`,
   `freeEnergyDensity4D_ge_grid_bound`, `freeEnergyDensity4D_ge_neg_constructive_log`,
   `freeEnergyDensity4D_twoSided_log_bounds`, `abs_freeEnergyDensity4D_sub_le`,
   `exists_subseq_thermodynamic_freeEnergyDensity4D`):
   - Establishes the volume-uniform two-sided logarithmic sandwich for `N ≥ 2`, `L_μ ≥ 2`, `β ≥ 0`:
     `-1 - (4 N² / 3) ln 2 - (2 N² / 3) ln(1 + 64 N β) ≤ freeEnergyDensity4D N L β ≤ -((N² - 1) / 12) ln(1 + 12 β / (N² - 1)) ≤ 0`.
   - Proves global 1-Lipschitz equicontinuity on `[0, ∞)` and extracts along any sequence of 4D
     periodic tori `L_k` (`L_{k,μ} ≥ 2`) a subsequence converging uniformly on every compact `[0, B]`
     to a convex, antitone, 1-Lipschitz infinite-volume free-energy density `f_∞ : ℝ → ℝ` obeying
     the same two-sided `-Θ_N(ln β)` weak-coupling asymptotics.

3. **Convexity Slope Duality, Constructive `O(ln β / β)` Plaquette-Defect & Wilson-Loop String-Tension
   Decay, and Explicit `β ≥ 1024 N⁵` Specific-Heat & Spatial-Susceptibility Thresholds**
   (`plaquetteDefect_le_neg_freeEnergyDensity4D_div_beta`,
   `plaquetteDefect_twoSided_weakCoupling_rate`, `avgPlaquette_ge_half_of_ge_explicit`,
   `specificHeat4D_and_spatialSusceptibility_ge_explicit`,
   `rectWilsonLoop_logPerArea_le_weakCoupling_rate`):
   - Uses convexity of `freeEnergyDensity4D` (`f'(β) = avgPlaquette - 1` monotone) to deduce
     `1 - avgPlaquette N L β ≤ -freeEnergyDensity4D N L β / β`, enclosing `1 - avgPlaquette`
     between `(N² - 1) / ((N² - 1) + 12 β)` and `(1 + (4 N²/3) ln 2 + (2 N²/3) ln(1 + 64 N β)) / β`.
   - Deduces the explicit closed-form coupling threshold `β ≥ 1024 N⁵` above which
     `avgPlaquette N L β ≥ 1 / 2`, `(N² - 1) / (5184 N²) ≤ specificHeat4D N L β`,
     `(N² - 1) / (3456 N² β²) ≤ (1 / (2M)³) ∑_{r < 2M} C_{O₀}(r)`, and the finite-loop
     log-per-area string tension satisfies `-ln(Re ⟨W_{(2r)×(2t)}⟩_β) / ((2r)(2t)) = O_N(ln β / β)`
     uniformly in `M, r, t, x₀`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix

/-! ### Section 1: Exact Unitary Frobenius–Defect Identity & Compact `SU(N)` Haar Frobenius-Ball Lower Bound -/

/-- Squared Frobenius norm `∑_{i, j} ‖M i j‖²` of an `N × N` complex matrix `M`. -/
noncomputable def frobNormSq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2

private theorem norm_sq_eq_re_mul_conj (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

private theorem complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reAddGroupHom f s

private theorem unit_row_norm_sq_sum {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) :
    ∑ j : Fin N, ‖W i j‖ ^ 2 = 1 := by
  have hWW : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hdiag : (W * star W) i i = 1 := by rw [hWW]; simp
  have hexp : ((W * star W) i i).re = ∑ j : Fin N, ‖W i j‖ ^ 2 := by
    have hmul : (W * star W) i i = ∑ j : Fin N, W i j * star (W i j) := by
      simp [Matrix.mul_apply, Matrix.star_apply]
    rw [hmul, complex_re_sum]
    exact Finset.sum_congr rfl fun j _ => (norm_sq_eq_re_mul_conj (W i j)).symm
  rw [← hexp, hdiag]
  simp

/-- Exact unitary Frobenius–defect identity: for every `W ∈ U(N)`,
`‖W - I_N‖_F² = 2 * (N - Re Tr(W))`. -/
theorem frobNormSq_sub_one_of_mem_unitaryGroup {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    frobNormSq (W - 1) = 2 * ((N : ℝ) - W.trace.re) := by
  unfold frobNormSq
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, ‖(W - 1) i j‖ ^ 2) = 2 - 2 * (W i i).re := by
    intro i
    have hsplit : ∀ j : Fin N,
        ‖(W - 1) i j‖ ^ 2 = ‖W i j‖ ^ 2 + (if j = i then 1 - 2 * (W i i).re else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, ↓reduceIte]
        rw [Complex.sq_norm (W j j - 1), Complex.sq_norm (W j j),
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        ring
      · have hij : i ≠ j := Ne.symm hji
        simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hji]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, unit_row_norm_sq_sum hW i]
    simp
    ring
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have htr : W.trace.re = ∑ i : Fin N, (W i i).re :=
    map_sum Complex.reAddGroupHom (fun i : Fin N => W i i) Finset.univ
  rw [← htr]
  simp
  ring

/-- For every `N ≥ 1` and `W ∈ SU(N)`, `1 - Re Tr(W) / N = ‖W - I_N‖_F² / (2 N)`. -/
theorem plaquetteDefect_eq_frobNormSq_div {N : ℕ} (hN : 1 ≤ N) (W : SUN N) :
    1 - W.1.trace.re / (N : ℝ) = frobNormSq (W.1 - 1) / (2 * (N : ℝ)) := by
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU : W.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  rw [frobNormSq_sub_one_of_mem_unitaryGroup hU]
  field_simp [hNr_ne]

/-- Right-multiplication by a unitary matrix preserves `frobNormSq`. -/
theorem frobNormSq_mul_unitary_right {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) {V : Matrix (Fin N) (Fin N) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    frobNormSq (M * V) = frobNormSq M := by
  have hVV : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  let A : Matrix (Fin N) (Fin N) ℂ := M * V
  have h1 : (∑ j : Fin N, ‖A i j‖ ^ 2) = ((A * star A) i i).re := by
    have hdiag : (A * star A) i i = ∑ j : Fin N, A i j * star (A i j) := by
      simp [Matrix.mul_apply, Matrix.star_apply]
    rw [hdiag, complex_re_sum]
    exact Finset.sum_congr rfl fun j _ => norm_sq_eq_re_mul_conj (A i j)
  have h2 : (∑ j : Fin N, ‖M i j‖ ^ 2) = ((M * star M) i i).re := by
    have hdiag : (M * star M) i i = ∑ j : Fin N, M i j * star (M i j) := by
      simp [Matrix.mul_apply, Matrix.star_apply]
    rw [hdiag, complex_re_sum]
    exact Finset.sum_congr rfl fun j _ => norm_sq_eq_re_mul_conj (M i j)
  change (∑ j : Fin N, ‖A i j‖ ^ 2) = _
  rw [h1, h2]
  have hmat : A * star A = M * star M := by
    dsimp only [A]
    rw [star_mul, Matrix.mul_assoc M V (star V * star M),
      ← Matrix.mul_assoc V (star V) (star M), hVV, Matrix.one_mul]
  rw [hmat]

/-- Left-multiplication by a unitary matrix preserves `frobNormSq`. -/
theorem frobNormSq_unitary_mul_left {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (V * M) = frobNormSq M := by
  have hVV : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  unfold frobNormSq
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let A : Matrix (Fin N) (Fin N) ℂ := V * M
  have h1 : (∑ i : Fin N, ‖A i j‖ ^ 2) = ((star A * A) j j).re := by
    have hdiag : (star A * A) j j = ∑ i : Fin N, star (A i j) * A i j := by
      simp [Matrix.mul_apply, Matrix.star_apply]
    rw [hdiag, complex_re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (star _), ← norm_sq_eq_re_mul_conj]
  have h2 : (∑ i : Fin N, ‖M i j‖ ^ 2) = ((star M * M) j j).re := by
    have hdiag : (star M * M) j j = ∑ i : Fin N, star (M i j) * M i j := by
      simp [Matrix.mul_apply, Matrix.star_apply]
    rw [hdiag, complex_re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (star _), ← norm_sq_eq_re_mul_conj]
  change (∑ i : Fin N, ‖A i j‖ ^ 2) = _
  rw [h1, h2]
  have hmat : star A * A = star M * M := by
    dsimp only [A]
    rw [star_mul, Matrix.mul_assoc (star M) (star V) (V * M),
      ← Matrix.mul_assoc (star V) V M, hVV, Matrix.one_mul]
  rw [hmat]

/-- Inversion invariance of squared Frobenius distance to the identity on `SU(N)`. -/
theorem frobNormSq_inv_sub_one {N : ℕ} (W : SUN N) :
    frobNormSq ((W⁻¹).1 - 1) = frobNormSq (W.1 - 1) := by
  have hUinv : (W⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (W⁻¹).2).1
  have hfact : (W⁻¹).1 - 1 = (1 - W.1) * (W⁻¹).1 := by
    have hmul : W.1 * (W⁻¹).1 = 1 := by
      exact congrArg Subtype.val (mul_inv_cancel W)
    rw [Matrix.sub_mul, Matrix.one_mul, hmul]
  rw [hfact, frobNormSq_mul_unitary_right (1 - W.1) hUinv]
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hneg : (1 - W.1) i j = -((W.1 - 1) i j) := by simp [Matrix.sub_apply]
  rw [hneg, norm_neg]

private theorem frobNormSq_sum4_le {N : ℕ}
    (M₁ M₂ M₃ M₄ : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (M₁ + M₂ + M₃ + M₄) ≤
      4 * (frobNormSq M₁ + frobNormSq M₂ + frobNormSq M₃ + frobNormSq M₄) := by
  unfold frobNormSq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have htri : ‖(M₁ + M₂ + M₃ + M₄) i j‖ ≤
      ‖M₁ i j‖ + ‖M₂ i j‖ + ‖M₃ i j‖ + ‖M₄ i j‖ := by
    simp only [Matrix.add_apply]
    calc ‖M₁ i j + M₂ i j + M₃ i j + M₄ i j‖
        ≤ ‖M₁ i j + M₂ i j + M₃ i j‖ + ‖M₄ i j‖ := norm_add_le _ _
      _ ≤ ‖M₁ i j + M₂ i j‖ + ‖M₃ i j‖ + ‖M₄ i j‖ := by linarith [norm_add_le (M₁ i j + M₂ i j) (M₃ i j)]
      _ ≤ ‖M₁ i j‖ + ‖M₂ i j‖ + ‖M₃ i j‖ + ‖M₄ i j‖ := by linarith [norm_add_le (M₁ i j) (M₂ i j)]
  have hsq1 : ‖(M₁ + M₂ + M₃ + M₄) i j‖ ^ 2 ≤
      (‖M₁ i j‖ + ‖M₂ i j‖ + ‖M₃ i j‖ + ‖M₄ i j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖M₁ i j‖ - ‖M₂ i j‖), sq_nonneg (‖M₁ i j‖ - ‖M₃ i j‖),
    sq_nonneg (‖M₁ i j‖ - ‖M₄ i j‖), sq_nonneg (‖M₂ i j‖ - ‖M₃ i j‖),
    sq_nonneg (‖M₂ i j‖ - ‖M₄ i j‖), sq_nonneg (‖M₃ i j‖ - ‖M₄ i j‖)]

/-- Quadratic plaquette-defect subadditivity in the boundary-link Frobenius distances:
`1 - Re Tr(U_p) / N ≤ (2 / N) * ∑_{k : Fin 4} ‖U(e_k) - I_N‖_F²`. -/
theorem plaquetteDefect_le_two_div_dim_mul_sum_frobNormSq {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} (U : GaugeConfig N L) (p : Plaquette4D L) :
    1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ) ≤
      (2 / (N : ℝ)) *
        ∑ k : Fin 4, frobNormSq ((U (plaquetteBoundaryLinks p k)).1 - 1) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [plaquetteDefect_eq_frobNormSq_div hN (plaquetteHolonomy U p)]
  let W₁ : SUN N := U (plaquetteBoundaryLinks p 0)
  let W₂ : SUN N := U (plaquetteBoundaryLinks p 1)
  let W₃ : SUN N := U (plaquetteBoundaryLinks p 2)
  let W₄ : SUN N := U (plaquetteBoundaryLinks p 3)
  have hhol : (plaquetteHolonomy U p).1 - 1 =
      (W₁.1 - 1) * (W₂ * W₃⁻¹ * W₄⁻¹).1 +
        (W₂.1 - 1) * (W₃⁻¹ * W₄⁻¹).1 +
        ((W₃⁻¹).1 - 1) * (W₄⁻¹).1 +
        ((W₄⁻¹).1 - 1) := by
    change W₁.1 * W₂.1 * (W₃⁻¹).1 * (W₄⁻¹).1 - 1 =
      (W₁.1 - 1) * (W₂.1 * (W₃⁻¹).1 * (W₄⁻¹).1) +
        (W₂.1 - 1) * ((W₃⁻¹).1 * (W₄⁻¹).1) +
        ((W₃⁻¹).1 - 1) * (W₄⁻¹).1 +
        ((W₄⁻¹).1 - 1)
    noncomm_ring
  have hU234 : (W₂ * W₃⁻¹ * W₄⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (W₂ * W₃⁻¹ * W₄⁻¹).2).1
  have hU34 : (W₃⁻¹ * W₄⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (W₃⁻¹ * W₄⁻¹).2).1
  have hU4 : (W₄⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (W₄⁻¹).2).1
  have hfrob : frobNormSq ((plaquetteHolonomy U p).1 - 1) ≤
      4 * ∑ k : Fin 4, frobNormSq ((U (plaquetteBoundaryLinks p k)).1 - 1) := by
    rw [hhol]
    refine le_trans (frobNormSq_sum4_le _ _ _ _) ?_
    rw [frobNormSq_mul_unitary_right _ hU234,
      frobNormSq_mul_unitary_right _ hU34,
      frobNormSq_mul_unitary_right _ hU4,
      frobNormSq_inv_sub_one W₃,
      frobNormSq_inv_sub_one W₄,
      Fin.sum_univ_four]
  calc frobNormSq ((plaquetteHolonomy U p).1 - 1) / (2 * (N : ℝ))
      ≤ (4 * ∑ k : Fin 4, frobNormSq ((U (plaquetteBoundaryLinks p k)).1 - 1)) /
          (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hfrob (by positivity)
    _ = (2 / (N : ℝ)) *
          ∑ k : Fin 4, frobNormSq ((U (plaquetteBoundaryLinks p k)).1 - 1) := by
        field_simp [ne_of_gt hNr_pos]
        ring
/-- Closed Frobenius ball `{ W : SUN N | frobNormSq (W.1 - 1) ≤ rSq }` around the identity in `SU(N)`. -/
def sunFrobBall (N : ℕ) (rSq : ℝ) : Set (SUN N) :=
  { W : SUN N | frobNormSq (W.1 - 1) ≤ rSq }

private theorem isClosed_sunFrobBall (N : ℕ) (rSq : ℝ) : IsClosed (sunFrobBall N rSq) := by
  have hcont : Continuous (fun W : SUN N => frobNormSq (W.1 - 1)) := by
    unfold frobNormSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hentry : Continuous (fun W : SUN N => (W.1 - 1) i j) := by
      have hm : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M i j)
        exact (continuous_apply j).comp (continuous_apply i)
      exact (hm.comp continuous_subtype_val).sub continuous_const
    exact (hentry.norm).pow 2
  exact isClosed_le hcont continuous_const

private noncomputable def quant1D (K : ℕ) (hK : 1 ≤ K) (x : ℝ) : Fin K :=
  ⟨min (K - 1) (Nat.floor ((x + 1) * (K : ℝ) / 2)), by omega⟩

private theorem quant1D_interval {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    ((quant1D K hK x : ℕ) : ℝ) ≤ (x + 1) * (K : ℝ) / 2 ∧
      (x + 1) * (K : ℝ) / 2 ≤ ((quant1D K hK x : ℕ) : ℝ) + 1 := by
  set t : ℝ := (x + 1) * (K : ℝ) / 2
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 ≤ x + 1 := by linarith
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have htK : t ≤ (K : ℝ) := by
    dsimp only [t]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  dsimp only [quant1D]
  rcases le_total (Nat.floor t) (K - 1) with hle | hge
  · rw [min_eq_right hle]
    exact ⟨Nat.floor_le ht0, le_of_lt (Nat.lt_floor_add_one t)⟩
  · rw [min_eq_left hge]
    have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub hK]; simp
    rw [hK1]
    have hfl_ge : ((K - 1 : ℕ) : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast hge
    rw [hK1] at hfl_ge
    have hfl_le : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
    constructor <;> linarith

private theorem quant1D_sq_sub_le {K : ℕ} (hK : 1 ≤ K) {x y : ℝ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy1 : -1 ≤ y) (hy2 : y ≤ 1)
    (heq : quant1D K hK x = quant1D K hK y) :
    (x - y) ^ 2 ≤ 4 / (K : ℝ) ^ 2 := by
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKr_ne : (K : ℝ) ≠ 0 := ne_of_gt hKr_pos
  have hx := quant1D_interval hK hx1 hx2
  have hy := quant1D_interval hK hy1 hy2
  rw [heq] at hx
  have hdiff1 : -1 ≤ (x + 1) * (K : ℝ) / 2 - (y + 1) * (K : ℝ) / 2 := by linarith
  have hdiff2 : (x + 1) * (K : ℝ) / 2 - (y + 1) * (K : ℝ) / 2 ≤ 1 := by linarith
  have hsimp : (x + 1) * (K : ℝ) / 2 - (y + 1) * (K : ℝ) / 2 = (x - y) * (K : ℝ) / 2 := by ring
  rw [hsimp] at hdiff1 hdiff2
  have hb1 : -2 ≤ (x - y) * (K : ℝ) := by linarith
  have hb2 : (x - y) * (K : ℝ) ≤ 2 := by linarith
  have hsq : ((x - y) * (K : ℝ)) ^ 2 ≤ 4 := by nlinarith
  rw [le_div_iff₀ (pow_pos hKr_pos 2)]
  nlinarith

/-- **Constructive Compact `SU(N)` Haar Frobenius-Ball Volume Lower Bound**:
For every `N : ℕ` and every grid resolution `K ≥ 1`,
`((K : ℝ) ^ (2 * N ^ 2))⁻¹ ≤ (sunHaar N).real (sunFrobBall N (8 * (N : ℝ) ^ 2 / (K : ℝ) ^ 2))`. -/
theorem sunFrobBall_measureReal_ge (N : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ((K : ℝ) ^ (2 * N ^ 2))⁻¹ ≤
      (sunHaar N).real (sunFrobBall N (8 * (N : ℝ) ^ 2 / (K : ℝ) ^ 2)) := by
  let Cell := (Fin N × Fin N) → (Fin K × Fin K)
  let Φ : SUN N → Cell := fun W ij =>
    (quant1D K hK (W.1 ij.1 ij.2).re, quant1D K hK (W.1 ij.1 ij.2).im)
  set rSq : ℝ := 8 * (N : ℝ) ^ 2 / (K : ℝ) ^ 2
  have hB_meas : MeasurableSet (sunFrobBall N rSq) :=
    (isClosed_sunFrobBall N rSq).measurableSet
  have hcell_le : ∀ c : Cell,
      (sunHaar N) (Φ ⁻¹' {c}) ≤ (sunHaar N) (sunFrobBall N rSq) := by
    intro c
    by_cases hne : (Φ ⁻¹' {c}).Nonempty
    · rcases hne with ⟨g, hg⟩
      have hsub : Φ ⁻¹' {c} ⊆ (fun W : SUN N => g⁻¹ * W) ⁻¹' sunFrobBall N rSq := by
        intro W hW
        have hΦ : Φ W = Φ g := by
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hW hg
          exact hW.trans hg.symm
        change frobNormSq ((g⁻¹ * W).1 - 1) ≤ rSq
        have hUginv : (g⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
          (Matrix.mem_specialUnitaryGroup_iff.mp (g⁻¹).2).1
        have hfact : (g⁻¹ * W).1 - 1 = (g⁻¹).1 * (W.1 - g.1) := by
          have hmul : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
          change (g⁻¹).1 * W.1 - 1 = (g⁻¹).1 * (W.1 - g.1)
          rw [Matrix.mul_sub, hmul]
        rw [hfact, frobNormSq_unitary_mul_left hUginv]
        unfold frobNormSq
        have hentry : ∀ i j : Fin N, ‖(W.1 - g.1) i j‖ ^ 2 ≤ 8 / (K : ℝ) ^ 2 := by
          intro i j
          have hWij : ‖W.1 i j‖ ≤ 1 := entry_norm_le_one_of_mem_unitaryGroup
            ((Matrix.mem_specialUnitaryGroup_iff.mp W.2).1) i j
          have hgij : ‖g.1 i j‖ ≤ 1 := entry_norm_le_one_of_mem_unitaryGroup
            ((Matrix.mem_specialUnitaryGroup_iff.mp g.2).1) i j
          have hWre : |(W.1 i j).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hWij
          have hWim : |(W.1 i j).im| ≤ 1 := (Complex.abs_im_le_norm _).trans hWij
          have hgre : |(g.1 i j).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hgij
          have hgim : |(g.1 i j).im| ≤ 1 := (Complex.abs_im_le_norm _).trans hgij
          have hij_eq := congrFun hΦ (i, j)
          have hre_q : quant1D K hK (W.1 i j).re = quant1D K hK (g.1 i j).re :=
            congrArg Prod.fst hij_eq
          have him_q : quant1D K hK (W.1 i j).im = quant1D K hK (g.1 i j).im :=
            congrArg Prod.snd hij_eq
          have hsq_re := quant1D_sq_sub_le hK (abs_le.mp hWre).1 (abs_le.mp hWre).2
            (abs_le.mp hgre).1 (abs_le.mp hgre).2 hre_q
          have hsq_im := quant1D_sq_sub_le hK (abs_le.mp hWim).1 (abs_le.mp hWim).2
            (abs_le.mp hgim).1 (abs_le.mp hgim).2 him_q
          have hnorm : ‖(W.1 - g.1) i j‖ ^ 2 =
              ((W.1 i j).re - (g.1 i j).re) ^ 2 + ((W.1 i j).im - (g.1 i j).im) ^ 2 := by
            simp only [Matrix.sub_apply]
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im]
            ring
          have h44 : 4 / (K : ℝ) ^ 2 + 4 / (K : ℝ) ^ 2 = 8 / (K : ℝ) ^ 2 := by ring
          rw [hnorm]
          linarith
        calc (∑ i : Fin N, ∑ j : Fin N, ‖(W.1 - g.1) i j‖ ^ 2)
            ≤ ∑ _i : Fin N, ∑ _j : Fin N, (8 / (K : ℝ) ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
          _ = rSq := by
              dsimp only [rSq]
              simp
              ring
      have hleft : (sunHaar N) ((fun W : SUN N => g⁻¹ * W) ⁻¹' sunFrobBall N rSq) =
          (sunHaar N) (sunFrobBall N rSq) := by
        have hmeas_mul : Measurable (fun W : SUN N => g⁻¹ * W) :=
          (continuous_const.mul continuous_id).measurable
        rw [← Measure.map_apply hmeas_mul hB_meas,
          (instIsMulLeftInvariantSUNHaar N).map_mul_left_eq_self g⁻¹]
      exact (measure_mono hsub).trans (le_of_eq hleft)
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  have hcover : (Set.univ : Set (SUN N)) = ⋃ c : Cell, Φ ⁻¹' {c} := by
    ext W; simp
  have huniv : (1 : ENNReal) ≤ (Fintype.card Cell : ENNReal) * (sunHaar N) (sunFrobBall N rSq) := by
    calc (1 : ENNReal)
        = (sunHaar N) Set.univ := (sunHaar_univ N).symm
      _ = (sunHaar N) (⋃ c : Cell, Φ ⁻¹' {c}) := by rw [hcover]
      _ ≤ ∑ c : Cell, (sunHaar N) (Φ ⁻¹' {c}) := measure_iUnion_fintype_le (sunHaar N) _
      _ ≤ ∑ _c : Cell, (sunHaar N) (sunFrobBall N rSq) :=
          Finset.sum_le_sum fun c _ => hcell_le c
      _ = (Fintype.card Cell : ENNReal) * (sunHaar N) (sunFrobBall N rSq) := by
          simp
  have hcard : Fintype.card Cell = K ^ (2 * N ^ 2) := by
    change Fintype.card ((Fin N × Fin N) → (Fin K × Fin K)) = K ^ (2 * N ^ 2)
    simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    have h1 : (K * K) ^ (N * N) = (K ^ 2) ^ (N ^ 2) := by ring_nf
    rw [h1, ← pow_mul]
  have hfin : (Fintype.card Cell : ENNReal) * (sunHaar N) (sunFrobBall N rSq) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top (sunHaar N) _)
  have hreal := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin).mpr huniv
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  rw [hcard, Nat.cast_pow] at hreal
  have hKpow_pos : (0 : ℝ) < (K : ℝ) ^ (2 * N ^ 2) :=
    pow_pos (Nat.cast_pos.mpr (by omega)) _
  rw [inv_le_iff_one_le_mul₀ hKpow_pos, mul_comm]
  simpa [Measure.real] using hreal

/-! ### Section 2: Two-Sided Volume-Uniform `-Θ_N(ln β)` 4D Free-Energy Asymptotics & Infinite-Volume Limit -/

/-- Exact link-to-plaquette count ratio on every 4D periodic torus `L`:
`3 * |Link4D L| = 2 * |Plaquette4D L|` (since `|Link4D L| = 4 |Site4D L|` and
`|Plaquette4D L| = 6 |Site4D L|`). -/
theorem three_mul_card_link4D_eq_two_mul_card_plaquette4D
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    3 * Fintype.card (Link4D L) = 2 * Fintype.card (Plaquette4D L) := by
  have hL : Fintype.card (Link4D L) = 4 * Fintype.card (Site4D L) := by
    unfold Link4D
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  let eP : Plaquette4D L ≃ Site4D L × { q : Fin 4 × Fin 4 // q.1 < q.2 } :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun xq => ⟨(xq.1, xq.2.1), xq.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : Fintype.card (Plaquette4D L) = 6 * Fintype.card (Site4D L) := by
    rw [Fintype.card_congr eP, Fintype.card_prod]
    have h6 : Fintype.card { q : Fin 4 × Fin 4 // q.1 < q.2 } = 6 := by decide
    rw [h6, mul_comm]
  omega

/-- Constructive grid-parameterized lower bound on the 4D `SU(N)` free-energy density:
for every `N ≥ 1`, every 4D periodic torus `L`, every `β ≥ 0`, and every integer `K ≥ 1`,
`-(64 N β / K²) - (4 N² / 3) ln K ≤ freeEnergyDensity4D N L β`. -/
theorem freeEnergyDensity4D_ge_grid_bound {N : ℕ} (hN : 1 ≤ N)
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 ≤ β) {K : ℕ} (hK : 1 ≤ K) :
    -((64 * (N : ℝ) * β) / (K : ℝ) ^ 2) - ((4 * (N : ℝ) ^ 2) / 3) * Real.log (K : ℝ) ≤
      freeEnergyDensity4D N L β := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) :=
    Nat.cast_pos.mpr (card_plaquette4D_pos L)
  set rSq : ℝ := 8 * (N : ℝ) ^ 2 / (K : ℝ) ^ 2
  set v : ℝ := (sunHaar N).real (sunFrobBall N rSq)
  have hv_ge : ((K : ℝ) ^ (2 * N ^ 2))⁻¹ ≤ v := sunFrobBall_measureReal_ge N hK
  have hKpow_pos : (0 : ℝ) < (K : ℝ) ^ (2 * N ^ 2) := pow_pos hKr_pos _
  have hv_pos : 0 < v := lt_of_lt_of_le (inv_pos.mpr hKpow_pos) hv_ge
  let Bcfg : Set (GaugeConfig N L) := Set.univ.pi (fun _ : Link4D L => sunFrobBall N rSq)
  have hB_meas : MeasurableSet Bcfg :=
    MeasurableSet.univ_pi fun _ => (isClosed_sunFrobBall N rSq).measurableSet
  have hact_le : ∀ U ∈ Bcfg,
      wilsonAction β U ≤ ((64 * (N : ℝ) * β) / (K : ℝ) ^ 2) * (Fintype.card (Plaquette4D L) : ℝ) := by
    intro U hU
    unfold wilsonAction
    have hp_le : ∀ p : Plaquette4D L,
        1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ) ≤ (64 * (N : ℝ)) / (K : ℝ) ^ 2 := by
      intro p
      refine le_trans (plaquetteDefect_le_two_div_dim_mul_sum_frobNormSq hN U p) ?_
      have hsum : (∑ k : Fin 4, frobNormSq ((U (plaquetteBoundaryLinks p k)).1 - 1)) ≤
          4 * rSq := by
        calc (∑ k : Fin 4, frobNormSq ((U (plaquetteBoundaryLinks p k)).1 - 1))
            ≤ ∑ _k : Fin 4, rSq :=
              Finset.sum_le_sum fun k _ => hU (plaquetteBoundaryLinks p k) trivial
          _ = 4 * rSq := by simp
      calc (2 / (N : ℝ)) * ∑ k : Fin 4, frobNormSq ((U (plaquetteBoundaryLinks p k)).1 - 1)
          ≤ (2 / (N : ℝ)) * (4 * rSq) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (64 * (N : ℝ)) / (K : ℝ) ^ 2 := by
            dsimp only [rSq]
            field_simp [ne_of_gt hNr_pos, ne_of_gt hKr_pos]
            ring
    calc β * ∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))
        ≤ β * ∑ _p : Plaquette4D L, ((64 * (N : ℝ)) / (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hp_le p) hβ
      _ = ((64 * (N : ℝ) * β) / (K : ℝ) ^ 2) * (Fintype.card (Plaquette4D L) : ℝ) := by
          simp
          ring
  set c₀ : ℝ := Real.exp (-(((64 * (N : ℝ) * β) / (K : ℝ) ^ 2) * (Fintype.card (Plaquette4D L) : ℝ)))
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hZ_ge : c₀ * (((K : ℝ) ^ (2 * N ^ 2))⁻¹) ^ Fintype.card (Link4D L) ≤
      partitionFunction N L β := by
    have hvol_eq : (configHaar N L).real Bcfg = v ^ Fintype.card (Link4D L) := by
      unfold configHaar
      dsimp only [Bcfg, v]
      simp only [Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        ENNReal.toReal_pow]
    have hv_pow : (((K : ℝ) ^ (2 * N ^ 2))⁻¹) ^ Fintype.card (Link4D L) ≤
        v ^ Fintype.card (Link4D L) :=
      pow_le_pow_left₀ (by positivity) hv_ge _
    calc c₀ * (((K : ℝ) ^ (2 * N ^ 2))⁻¹) ^ Fintype.card (Link4D L)
        ≤ c₀ * v ^ Fintype.card (Link4D L) :=
          mul_le_mul_of_nonneg_left hv_pow (le_of_lt hc₀_pos)
      _ = ∫ _U in Bcfg, c₀ ∂(configHaar N L) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, hvol_eq]
      _ ≤ ∫ U in Bcfg, boltzmannWeight β U ∂(configHaar N L) := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn hB_meas ?_
          intro U hU
          dsimp only [c₀, boltzmannWeight]
          exact Real.exp_le_exp.mpr (neg_le_neg (hact_le U hU))
      _ ≤ partitionFunction N L β := by
          unfold partitionFunction
          exact setIntegral_le_integral
            ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (Filter.Eventually.of_forall fun U => le_of_lt (boltzmannWeight_pos β U))
  have hlow_pos : 0 < c₀ * (((K : ℝ) ^ (2 * N ^ 2))⁻¹) ^ Fintype.card (Link4D L) :=
    mul_pos hc₀_pos (pow_pos (inv_pos.mpr hKpow_pos) _)
  have hlog := Real.log_le_log hlow_pos hZ_ge
  rw [Real.log_mul (ne_of_gt hc₀_pos) (ne_of_gt (pow_pos (inv_pos.mpr hKpow_pos) _)),
    Real.log_exp, Real.log_pow, Real.log_inv, Real.log_pow] at hlog
  have hcard_rel : (Fintype.card (Link4D L) : ℝ) =
      (2 / 3 : ℝ) * (Fintype.card (Plaquette4D L) : ℝ) := by
    have hnat : (3 : ℝ) * (Fintype.card (Link4D L) : ℝ) =
        (2 : ℝ) * (Fintype.card (Plaquette4D L) : ℝ) := by
      exact_mod_cast three_mul_card_link4D_eq_two_mul_card_plaquette4D L
    linarith
  show _ ≤ Real.log (partitionFunction N L β) / (Fintype.card (Plaquette4D L) : ℝ)
  rw [le_div_iff₀ hP_pos]
  refine le_trans ?_ hlog
  rw [hcard_rel]
  push_cast
  ring_nf
  exact le_rfl

/-- **Constructive Volume-Uniform Weak-Coupling Lower Bound on the 4D `SU(N)` Free-Energy Density**:
For every `N ≥ 1`, every 4D periodic torus `L`, and every `β ≥ 0`,
`-1 - (4 N² / 3) ln 2 - (2 N² / 3) ln(1 + 64 N β) ≤ freeEnergyDensity4D N L β`. -/
theorem freeEnergyDensity4D_ge_neg_constructive_log {N : ℕ} (hN : 1 ≤ N)
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 ≤ β) :
    -1 - ((4 * (N : ℝ) ^ 2) / 3) * Real.log 2 -
        ((2 * (N : ℝ) ^ 2) / 3) * Real.log (1 + 64 * (N : ℝ) * β) ≤
      freeEnergyDensity4D N L β := by
  have h1_le : (1 : ℝ) ≤ 1 + 64 * (N : ℝ) * β := by
    have : (0 : ℝ) ≤ 64 * (N : ℝ) * β := by positivity
    linarith
  set s : ℝ := Real.sqrt (1 + 64 * (N : ℝ) * β)
  have hs_ge1 : 1 ≤ s := by
    dsimp only [s]
    exact (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
  set K : ℕ := Nat.ceil s
  have hK_ge_s : s ≤ (K : ℝ) := Nat.le_ceil s
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := le_trans hs_ge1 hK_ge_s
    exact_mod_cast this
  have hK_le_2s : (K : ℝ) ≤ 2 * s := by
    have hlt : (K : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hK_sq : 1 + 64 * (N : ℝ) * β ≤ (K : ℝ) ^ 2 := by
    calc 1 + 64 * (N : ℝ) * β
        = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hK_ge_s 2
  have hterm1 : (64 * (N : ℝ) * β) / (K : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hlogK : Real.log (K : ℝ) ≤ Real.log 2 + (1 / 2 : ℝ) * Real.log (1 + 64 * (N : ℝ) * β) := by
    have h1 : Real.log (K : ℝ) ≤ Real.log (2 * s) :=
      Real.log_le_log (by linarith) hK_le_2s
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : Real.log s = Real.log (1 + 64 * (N : ℝ) * β) / 2 :=
      Real.log_sqrt (by positivity)
    linarith
  have hgrid := freeEnergyDensity4D_ge_grid_bound hN L hβ hK1
  have hN2_nn : 0 ≤ (4 * (N : ℝ) ^ 2) / 3 := by positivity
  have hmul_log := mul_le_mul_of_nonneg_left hlogK hN2_nn
  linarith

/-- **Volume-Uniform Two-Sided `-Θ_N(ln β)` Weak-Coupling Free-Energy Enclosure**:
For every `N ≥ 2`, every 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`), and every `β ≥ 0`,
`-1 - (4 N² / 3) ln 2 - (2 N² / 3) ln(1 + 64 N β) ≤ freeEnergyDensity4D N L β ≤ -((N² - 1) / 12) ln(1 + 12 β / (N² - 1))`. -/
theorem freeEnergyDensity4D_twoSided_log_bounds {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 ≤ β) :
    -1 - ((4 * (N : ℝ) ^ 2) / 3) * Real.log 2 -
        ((2 * (N : ℝ) ^ 2) / 3) * Real.log (1 + 64 * (N : ℝ) * β) ≤
      freeEnergyDensity4D N L β ∧
      freeEnergyDensity4D N L β ≤
        -(((N : ℝ) ^ 2 - 1) / 12) * Real.log (1 + 12 * β / ((N : ℝ) ^ 2 - 1)) :=
  ⟨freeEnergyDensity4D_ge_neg_constructive_log (by omega) L hβ,
    freeEnergyDensity4D_le_neg_casimir_log hN hL hβ⟩
/-- Antitonicity and 1-Lipschitz continuity of `freeEnergyDensity4D N L` on `[0, ∞)` for
every `N ≥ 2` and `∀ μ, 2 ≤ L μ`:
for `0 ≤ β₁ ≤ β₂`, `0 ≤ freeEnergyDensity4D N L β₁ - freeEnergyDensity4D N L β₂ ≤ β₂ - β₁`,
and hence `|freeEnergyDensity4D N L β₁ - freeEnergyDensity4D N L β₂| ≤ |β₁ - β₂|` for all
`β₁, β₂ ≥ 0`. -/
theorem abs_freeEnergyDensity4D_sub_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) :
    AntitoneOn (freeEnergyDensity4D N L) (Set.Ici 0) ∧
      ∀ {β₁ β₂ : ℝ}, 0 ≤ β₁ → 0 ≤ β₂ →
        |freeEnergyDensity4D N L β₁ - freeEnergyDensity4D N L β₂| ≤ |β₁ - β₂| := by
  have hcont_f : Continuous (fun t : ℝ => avgPlaquette N L t - 1) :=
    (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_avgPlaquette (N := N) (L := L) t).continuousAt).sub continuous_const
  have havg_bounds : ∀ {t : ℝ}, 0 ≤ t → -1 ≤ avgPlaquette N L t - 1 ∧ avgPlaquette N L t - 1 ≤ 0 := by
    intro t ht
    refine ⟨by linarith [avgPlaquette_nonneg hN hL ht], ?_⟩
    rcases eq_or_lt_of_le ht with rfl | htpos
    · rw [avgPlaquette_zero hN hL]; norm_num
    · linarith [avgPlaquette_lt_one hN hL htpos]
  have hord : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      0 ≤ freeEnergyDensity4D N L a - freeEnergyDensity4D N L b ∧
        freeEnergyDensity4D N L a - freeEnergyDensity4D N L b ≤ b - a := by
    intro a b ha hab
    have hdiff : freeEnergyDensity4D N L b - freeEnergyDensity4D N L a =
        ∫ t in a..b, (avgPlaquette N L t - 1) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_freeEnergyDensity4D (N := N) (L := L) x)
        (hcont_f.intervalIntegrable a b)).symm
    have hhi : ∫ t in a..b, (avgPlaquette N L t - 1) ≤ 0 := by
      have h0 : ∫ _t in a..b, (0 : ℝ) = 0 := by
        rw [intervalIntegral.integral_const]; simp
      refine le_trans ?_ h0.le
      refine intervalIntegral.integral_mono_on hab (hcont_f.intervalIntegrable a b)
        ((continuous_const (X := ℝ) (y := (0 : ℝ))).intervalIntegrable (μ := volume) a b) ?_
      intro t ht
      exact (havg_bounds (le_trans ha ht.1)).2
    have hlo : -(b - a) ≤ ∫ t in a..b, (avgPlaquette N L t - 1) := by
      have h1 : ∫ _t in a..b, (-1 : ℝ) = -(b - a) := by
        rw [intervalIntegral.integral_const]; simp
      rw [← h1]
      refine intervalIntegral.integral_mono_on hab
        ((continuous_const (X := ℝ) (y := (-1 : ℝ))).intervalIntegrable (μ := volume) a b)
        (hcont_f.intervalIntegrable a b) ?_
      intro t ht
      exact (havg_bounds (le_trans ha ht.1)).1
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun a ha b _ hab => by linarith [(hord ha hab).1], ?_⟩
  intro β₁ β₂ h1 h2
  rcases le_total β₁ β₂ with hle | hge
  · rcases hord h1 hle with ⟨hd0, hd1⟩
    rw [abs_of_nonneg hd0, abs_of_nonpos (by linarith)]
    linarith
  · rcases hord h2 hge with ⟨hd0, hd1⟩
    rw [abs_sub_comm (freeEnergyDensity4D N L β₁), abs_of_nonneg hd0, abs_of_nonneg (by linarith)]
    exact hd1

/-- **Subsequential Infinite-Volume Thermodynamic Limit of the 4D `SU(N)` Free-Energy Density**:
For every `N ≥ 2` and any sequence of 4D periodic tori `Lseq : ℕ → Fin 4 → ℕ` with
`∀ k μ, 2 ≤ Lseq k μ`, there exists a strictly increasing subsequence `φ : ℕ → ℕ` and a
thermodynamic free-energy density `f_inf : ℝ → ℝ` such that:
1. `f_inf 0 = 0`,
2. `f_inf` is globally 1-Lipschitz (`|f_inf β₁ - f_inf β₂| ≤ |β₁ - β₂|`), antitone on `[0, ∞)`,
   and convex on `[0, ∞)`,
3. `freeEnergyDensity4D N (Lseq (φ j))` converges to `f_inf` uniformly on every compact `[0, B]`
   (`B ≥ 0`) and pointwise for all `β ≥ 0`, and
4. `f_inf` obeys the two-sided `-Θ_N(ln β)` weak-coupling asymptotics for all `β ≥ 0`:
   `-1 - (4 N² / 3) ln 2 - (2 N² / 3) ln(1 + 64 N β) ≤ f_inf β ≤ -((N² - 1) / 12) ln(1 + 12 β / (N² - 1))`. -/
theorem exists_subseq_thermodynamic_freeEnergyDensity4D {N : ℕ} (hN : 2 ≤ N)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (hLseq : ∀ k μ, 2 ≤ Lseq k μ) :
    ∃ (φ : ℕ → ℕ) (f_inf : ℝ → ℝ),
      StrictMono φ ∧
      f_inf 0 = 0 ∧
      (∀ β₁ β₂ : ℝ, |f_inf β₁ - f_inf β₂| ≤ |β₁ - β₂|) ∧
      AntitoneOn f_inf (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) f_inf ∧
      (∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ β ∈ Set.Icc (0 : ℝ) B,
          |freeEnergyDensity4D N (Lseq (φ j)) β - f_inf β| < ε) ∧
      (∀ β : ℝ, 0 ≤ β →
        Tendsto (fun j => freeEnergyDensity4D N (Lseq (φ j)) β) atTop (nhds (f_inf β))) ∧
      (∀ β : ℝ, 0 ≤ β →
        -1 - ((4 * (N : ℝ) ^ 2) / 3) * Real.log 2 -
            ((2 * (N : ℝ) ^ 2) / 3) * Real.log (1 + 64 * (N : ℝ) * β) ≤ f_inf β ∧
          f_inf β ≤ -(((N : ℝ) ^ 2 - 1) / 12) * Real.log (1 + 12 * β / ((N : ℝ) ^ 2 - 1))) := by
  let fk : ℕ → ℝ → ℝ := fun k β => freeEnergyDensity4D N (Lseq k) β
  let qRat : ℕ × ℕ → ℝ := fun idx => (idx.1 : ℝ) / ((idx.2 : ℝ) + 1)
  have hqRat_nn : ∀ idx : ℕ × ℕ, 0 ≤ qRat idx := fun idx => by dsimp only [qRat]; positivity
  let Kset : Set (ℕ × ℕ → ℝ) := Set.univ.pi fun idx : ℕ × ℕ => Set.Icc (-qRat idx) 0
  have hK_compact : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hfk_mem : ∀ k : ℕ, (fun idx => fk k (qRat idx)) ∈ Kset := fun k idx _ =>
    neg_beta_le_freeEnergyDensity4D_and_nonpos hN (hLseq k) (hqRat_nn idx)
  obtain ⟨Fq, hFq_mem, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hfk_mem
  have hFq_tend : ∀ idx : ℕ × ℕ, Tendsto (fun j => fk (φ j) (qRat idx)) atTop (nhds (Fq idx)) :=
    tendsto_pi_nhds.mp hφ_lim
  have hFq_zero : Fq (0, 0) = 0 := by
    have hq0 : qRat (0, 0) = 0 := by simp [qRat]
    have hconst : (fun j : ℕ => fk (φ j) (qRat (0, 0))) = fun _ => (0 : ℝ) := by
      funext j; dsimp only [fk]; rw [hq0]; exact freeEnergyDensity4D_zero N (Lseq (φ j))
    have ht := hFq_tend (0, 0)
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hFq_lip : ∀ i₁ i₂ : ℕ × ℕ, |Fq i₁ - Fq i₂| ≤ |qRat i₁ - qRat i₂| := by
    intro i₁ i₂
    have hlim : Tendsto (fun j => |fk (φ j) (qRat i₁) - fk (φ j) (qRat i₂)|)
        atTop (nhds |Fq i₁ - Fq i₂|) :=
      ((hFq_tend i₁).sub (hFq_tend i₂)).abs
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun j => ?_)
    exact (abs_freeEnergyDensity4D_sub_le hN (hLseq (φ j))).2 (hqRat_nn i₁) (hqRat_nn i₂)
  let f_inf : ℝ → ℝ := fun β => sInf (Set.range fun idx : ℕ × ℕ => Fq idx + |β - qRat idx|)
  have hbdd : ∀ β : ℝ, BddBelow (Set.range fun idx : ℕ × ℕ => Fq idx + |β - qRat idx|) := by
    intro β
    refine ⟨-|β|, ?_⟩
    rintro _ ⟨idx, rfl⟩
    have h1 := hFq_lip (0, 0) idx
    have hq0 : qRat (0, 0) = 0 := by simp [qRat]
    rw [hFq_zero, hq0, zero_sub, zero_sub, abs_neg, abs_neg] at h1
    have h2 : |qRat idx| ≤ |β| + |β - qRat idx| := by
      have htri := abs_add_le β (qRat idx - β)
      rw [add_sub_cancel, abs_sub_comm] at htri
      exact htri
    have h3 : -Fq idx ≤ |Fq idx| := neg_le_abs _
    linarith
  have hf_on_q : ∀ i₀ : ℕ × ℕ, f_inf (qRat i₀) = Fq i₀ := by
    intro i₀
    apply le_antisymm
    · have hle := csInf_le (hbdd (qRat i₀)) ⟨i₀, rfl⟩
      simpa using hle
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨idx, rfl⟩
      have h1 := hFq_lip i₀ idx
      have h2 : Fq i₀ - Fq idx ≤ |Fq i₀ - Fq idx| := le_abs_self _
      linarith
  have hf_zero : f_inf 0 = 0 := by
    have hq0 : qRat (0, 0) = 0 := by simp [qRat]
    simpa [hq0] using (hf_on_q (0, 0)).trans hFq_zero
  have hf_lip : ∀ β₁ β₂ : ℝ, |f_inf β₁ - f_inf β₂| ≤ |β₁ - β₂| := by
    have hhalf : ∀ a b : ℝ, f_inf a - f_inf b ≤ |a - b| := by
      intro a b
      rw [sub_le_iff_le_add']
      have hle : f_inf a - |a - b| ≤ f_inf b := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨idx, rfl⟩
        have h1 : f_inf a ≤ Fq idx + |a - qRat idx| := csInf_le (hbdd a) ⟨idx, rfl⟩
        have htri : |a - qRat idx| ≤ |a - b| + |b - qRat idx| := by
          have h := abs_add_le (a - b) (b - qRat idx)
          simpa using h
        linarith
      linarith
    intro β₁ β₂
    rw [abs_le]
    refine ⟨?_, hhalf β₁ β₂⟩
    have h := hhalf β₂ β₁
    rw [abs_sub_comm] at h
    linarith
  have hunif : ∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ β ∈ Set.Icc (0 : ℝ) B, |fk (φ j) β - f_inf β| < ε := by
    intro B hB ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hstep_lt : 1 / ((M : ℝ) + 1) < ε / 3 := by
      rw [div_lt_iff₀ hM1_pos]
      have h3 : (3 : ℝ) < ε * (M : ℝ) := by
        have hm := (div_lt_iff₀ hε).mp hM
        linarith
      linarith
    let Nmax : ℕ := Nat.ceil (B * ((M : ℝ) + 1)) + 1
    let S : Finset (ℕ × ℕ) := Finset.range Nmax ×ˢ {M}
    have hev : ∀ᶠ j in atTop, ∀ idx ∈ S, |fk (φ j) (qRat idx) - Fq idx| < ε / 3 := by
      rw [Finset.eventually_all]
      intro idx _
      have h0 : Tendsto (fun j => |fk (φ j) (qRat idx) - Fq idx|) atTop (nhds 0) := by
        simpa using ((hFq_tend idx).sub_const (Fq idx)).abs
      exact h0.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))
    filter_upwards [hev] with j hj β hβ
    let n : ℕ := Nat.floor (β * ((M : ℝ) + 1))
    have hn_mem : (n, M) ∈ S := by
      dsimp only [S]
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
      refine ⟨?_, rfl⟩
      have hle1 : n ≤ Nat.ceil (B * ((M : ℝ) + 1)) := by
        have hnr : (n : ℝ) ≤ (Nat.ceil (B * ((M : ℝ) + 1)) : ℝ) :=
          le_trans (le_trans (Nat.floor_le (mul_nonneg hβ.1 (le_of_lt hM1_pos)))
            (mul_le_mul_of_nonneg_right hβ.2 (le_of_lt hM1_pos))) (Nat.le_ceil _)
        exact_mod_cast hnr
      dsimp only [Nmax]; omega
    have hdist : |β - qRat (n, M)| < ε / 3 := by
      dsimp only [qRat]
      have hlo : (n : ℝ) ≤ β * ((M : ℝ) + 1) := Nat.floor_le (mul_nonneg hβ.1 (le_of_lt hM1_pos))
      have hhi : β * ((M : ℝ) + 1) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hd0 : 0 ≤ β - (n : ℝ) / ((M : ℝ) + 1) := by
        rw [sub_nonneg, div_le_iff₀ hM1_pos]; exact hlo
      have hd1 : β - (n : ℝ) / ((M : ℝ) + 1) < 1 / ((M : ℝ) + 1) := by
        rw [sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ hM1_pos]; linarith
      rw [abs_of_nonneg hd0]
      exact lt_trans hd1 hstep_lt
    have h1 : |fk (φ j) β - fk (φ j) (qRat (n, M))| ≤ |β - qRat (n, M)| :=
      (abs_freeEnergyDensity4D_sub_le hN (hLseq (φ j))).2 hβ.1 (hqRat_nn (n, M))
    have h2 : |fk (φ j) (qRat (n, M)) - f_inf (qRat (n, M))| < ε / 3 := by
      rw [hf_on_q]; exact hj (n, M) hn_mem
    have h3 : |f_inf (qRat (n, M)) - f_inf β| ≤ |β - qRat (n, M)| := by
      calc |f_inf (qRat (n, M)) - f_inf β|
          ≤ |qRat (n, M) - β| := hf_lip _ _
        _ = |β - qRat (n, M)| := abs_sub_comm _ _
    have htri : |fk (φ j) β - f_inf β| ≤
        |fk (φ j) β - fk (φ j) (qRat (n, M))| +
          |fk (φ j) (qRat (n, M)) - f_inf (qRat (n, M))| +
          |f_inf (qRat (n, M)) - f_inf β| := by
      calc |fk (φ j) β - f_inf β|
          ≤ |fk (φ j) β - f_inf (qRat (n, M))| + |f_inf (qRat (n, M)) - f_inf β| :=
            abs_sub_le _ _ _
        _ ≤ (|fk (φ j) β - fk (φ j) (qRat (n, M))| +
              |fk (φ j) (qRat (n, M)) - f_inf (qRat (n, M))|) +
              |f_inf (qRat (n, M)) - f_inf β| :=
            add_le_add (abs_sub_le _ _ _) le_rfl
    linarith
  have hpt : ∀ β : ℝ, 0 ≤ β → Tendsto (fun j => fk (φ j) β) atTop (nhds (f_inf β)) := by
    intro β hβ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hunif β hβ ε hε)
    refine ⟨J, fun j hj => ?_⟩
    simpa [Real.dist_eq] using hJ j hj β ⟨hβ, le_rfl⟩
  have hanti : AntitoneOn f_inf (Set.Ici 0) := by
    intro a ha b hb hab
    exact le_of_tendsto_of_tendsto (hpt b hb) (hpt a ha)
      (Filter.Eventually.of_forall fun j =>
        (abs_freeEnergyDensity4D_sub_le hN (hLseq (φ j))).1 ha hb hab)
  have hconv : ConvexOn ℝ (Set.Ici 0) f_inf := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have hlimL := hpt (a * x + b * y) hxy
    have hlimR : Tendsto (fun j => a * fk (φ j) x + b * fk (φ j) y) atTop
        (nhds (a * f_inf x + b * f_inf y)) :=
      ((hpt x hx).const_mul a).add ((hpt y hy).const_mul b)
    refine le_of_tendsto_of_tendsto hlimL hlimR (Filter.Eventually.of_forall fun j => ?_)
    have hc := (convexOn_freeEnergyDensity4D_univ N (Lseq (φ j))).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simpa [fk, smul_eq_mul] using hc
  have hbounds : ∀ β : ℝ, 0 ≤ β →
      -1 - ((4 * (N : ℝ) ^ 2) / 3) * Real.log 2 -
          ((2 * (N : ℝ) ^ 2) / 3) * Real.log (1 + 64 * (N : ℝ) * β) ≤ f_inf β ∧
        f_inf β ≤ -(((N : ℝ) ^ 2 - 1) / 12) * Real.log (1 + 12 * β / ((N : ℝ) ^ 2 - 1)) := by
    intro β hβ
    refine ⟨?_, ?_⟩
    · exact le_of_tendsto_of_tendsto tendsto_const_nhds (hpt β hβ)
        (Filter.Eventually.of_forall fun j =>
          (freeEnergyDensity4D_twoSided_log_bounds hN (hLseq (φ j)) hβ).1)
    · exact le_of_tendsto_of_tendsto (hpt β hβ) tendsto_const_nhds
        (Filter.Eventually.of_forall fun j =>
          (freeEnergyDensity4D_twoSided_log_bounds hN (hLseq (φ j)) hβ).2)
  exact ⟨φ, f_inf, hφ_mono, hf_zero, hf_lip, hanti, hconv, hunif, hpt, hbounds⟩

/-! ### Section 3: Convexity Slope Duality, Constructive `O(ln β / β)` Plaquette-Defect & String-Tension Rate, and Explicit `β ≥ 1024 N⁵` Thresholds -/

/-- **Free-Energy Convexity Slope Duality**:
For every `N`, every 4D periodic torus `L`, and every `β > 0`, monotonicity of
`t ↦ avgPlaquette N L t - 1` yields
`1 - avgPlaquette N L β ≤ -freeEnergyDensity4D N L β / β`. -/
theorem plaquetteDefect_le_neg_freeEnergyDensity4D_div_beta
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 < β) :
    1 - avgPlaquette N L β ≤ -freeEnergyDensity4D N L β / β := by
  have hmono_avg : Monotone (avgPlaquette N L) := by
    refine monotone_of_deriv_nonneg (fun t => (hasDerivAt_avgPlaquette t).differentiableAt) ?_
    intro t
    rw [(hasDerivAt_avgPlaquette t).deriv]
    unfold plaquetteSusceptibility4D wilsonVariance wilsonExpectation
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos t U)))
      (le_of_lt (partitionFunction_pos N L t))
  have hcont_f : Continuous (fun t : ℝ => avgPlaquette N L t - 1) :=
    (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_avgPlaquette (N := N) (L := L) t).continuousAt).sub continuous_const
  have hint_le : freeEnergyDensity4D N L β ≤ β * (avgPlaquette N L β - 1) := by
    rw [freeEnergyDensity4D_eq_integral]
    have hconst : ∫ _t in (0 : ℝ)..β, (avgPlaquette N L β - 1) =
        β * (avgPlaquette N L β - 1) := by
      rw [intervalIntegral.integral_const]; simp
    refine le_trans ?_ hconst.le
    refine intervalIntegral.integral_mono_on (le_of_lt hβ) (hcont_f.intervalIntegrable 0 β)
      ((continuous_const (X := ℝ) (y := avgPlaquette N L β - 1)).intervalIntegrable (μ := volume) 0 β)
      ?_
    intro t ht
    linarith [hmono_avg ht.2]
  rw [le_div_iff₀ hβ]
  linarith

/-- **Constructive Two-Sided Weak-Coupling Plaquette-Defect Rate (`Ω(β⁻¹)` to `O(ln β / β)`)**:
For every `N ≥ 2`, every 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`), and every `β > 0`,
`(N² - 1) / ((N² - 1) + 12 β) ≤ 1 - avgPlaquette N L β ≤ (1 + (4 N² / 3) ln 2 + (2 N² / 3) ln(1 + 64 N β)) / β`. -/
theorem plaquetteDefect_twoSided_weakCoupling_rate {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) :
    ((N : ℝ) ^ 2 - 1) / (((N : ℝ) ^ 2 - 1) + 12 * β) ≤ 1 - avgPlaquette N L β ∧
      1 - avgPlaquette N L β ≤
        (1 + ((4 * (N : ℝ) ^ 2) / 3) * Real.log 2 +
          ((2 * (N : ℝ) ^ 2) / 3) * Real.log (1 + 64 * (N : ℝ) * β)) / β := by
  refine ⟨plaquetteDefect_ge_casimir_ratio hN hL hβ, ?_⟩
  refine le_trans (plaquetteDefect_le_neg_freeEnergyDensity4D_div_beta N L hβ) ?_
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hβ)
  have hge := freeEnergyDensity4D_ge_neg_constructive_log (N := N) (by omega) L (le_of_lt hβ)
  linarith

/-- **Explicit Closed-Form Weak-Coupling Threshold `β ≥ 1024 N⁵` for `avgPlaquette ≥ 1 / 2`**:
For every `N ≥ 2`, every 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`), and every `β ≥ 1024 * (N : ℝ) ^ 5`,
`1 - avgPlaquette N L β ≤ 1 / 2` and `(1 / 2 : ℝ) ≤ avgPlaquette N L β`. -/
theorem avgPlaquette_ge_half_of_ge_explicit {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 1024 * (N : ℝ) ^ 5 ≤ β) :
    1 - avgPlaquette N L β ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ avgPlaquette N L β := by
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN5_ge : (32 : ℝ) ≤ (N : ℝ) ^ 5 := by
    have : (2 : ℝ) ^ 5 ≤ (N : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hNr2 5
    norm_num at this; exact this
  have hβ_pos : 0 < β := by linarith
  have hrate := (plaquetteDefect_twoSided_weakCoupling_rate hN hL hβ_pos).2
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  set u : ℝ := 64 * (N : ℝ) * β
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hlog_u : (1 / 2 : ℝ) * Real.log (1 + u) ≤ 8 * Real.sqrt ((N : ℝ) * β) := by
    have h1 : (1 / 2 : ℝ) * Real.log (1 + u) = Real.log (Real.sqrt (1 + u)) := by
      rw [Real.log_sqrt (by linarith)]; ring
    have h2 : Real.log (Real.sqrt (1 + u)) ≤ Real.sqrt (1 + u) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
    have h3 : Real.sqrt (1 + u) ≤ 1 + Real.sqrt u := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt hu_nn, Real.sqrt_nonneg u]
    have h4 : Real.sqrt u = 8 * Real.sqrt ((N : ℝ) * β) := by
      have h64 : Real.sqrt 64 = 8 := by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      dsimp only [u]
      rw [show (64 * (N : ℝ) * β : ℝ) = 64 * ((N : ℝ) * β) by ring,
        Real.sqrt_mul (by norm_num), h64]
    linarith
  have hsqrt_le : 32 * (N : ℝ) ^ 2 * Real.sqrt ((N : ℝ) * β) ≤ β := by
    have hsq : (32 * (N : ℝ) ^ 2 * Real.sqrt ((N : ℝ) * β)) ^ 2 ≤ β ^ 2 := by
      have hlhs : (32 * (N : ℝ) ^ 2 * Real.sqrt ((N : ℝ) * β)) ^ 2 =
          (1024 * (N : ℝ) ^ 5) * β := by
        have hs2 : (Real.sqrt ((N : ℝ) * β)) ^ 2 = (N : ℝ) * β :=
          Real.sq_sqrt (by positivity)
        calc (32 * (N : ℝ) ^ 2 * Real.sqrt ((N : ℝ) * β)) ^ 2
            = 1024 * (N : ℝ) ^ 4 * (Real.sqrt ((N : ℝ) * β)) ^ 2 := by ring
          _ = 1024 * (N : ℝ) ^ 4 * ((N : ℝ) * β) := by rw [hs2]
          _ = (1024 * (N : ℝ) ^ 5) * β := by ring
      rw [hlhs]
      nlinarith
    nlinarith [show 0 ≤ 32 * (N : ℝ) ^ 2 * Real.sqrt ((N : ℝ) * β) by positivity]
  have hpoly_le : 1 + (4 * (N : ℝ) ^ 2) / 3 ≤ (1 / 6 : ℝ) * β := by
    have hN25 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 :=
      pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ 5)
    linarith
  have hnum_le : 1 + ((4 * (N : ℝ) ^ 2) / 3) * Real.log 2 +
      ((2 * (N : ℝ) ^ 2) / 3) * Real.log (1 + u) ≤ (1 / 2 : ℝ) * β := by
    have ht1 : ((4 * (N : ℝ) ^ 2) / 3) * Real.log 2 ≤ (4 * (N : ℝ) ^ 2) / 3 :=
      mul_le_of_le_one_right (by positivity) hlog2
    have ht2 : ((2 * (N : ℝ) ^ 2) / 3) * Real.log (1 + u) ≤ (1 / 3 : ℝ) * β := by
      have heq : ((2 * (N : ℝ) ^ 2) / 3) * Real.log (1 + u) =
          ((4 * (N : ℝ) ^ 2) / 3) * ((1 / 2 : ℝ) * Real.log (1 + u)) := by ring
      rw [heq]
      calc ((4 * (N : ℝ) ^ 2) / 3) * ((1 / 2 : ℝ) * Real.log (1 + u))
          ≤ ((4 * (N : ℝ) ^ 2) / 3) * (8 * Real.sqrt ((N : ℝ) * β)) :=
            mul_le_mul_of_nonneg_left hlog_u (by positivity)
        _ = (1 / 3 : ℝ) * (32 * (N : ℝ) ^ 2 * Real.sqrt ((N : ℝ) * β)) := by ring
        _ ≤ (1 / 3 : ℝ) * β := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
    linarith
  have hdef_half : 1 - avgPlaquette N L β ≤ 1 / 2 := by
    refine le_trans hrate ?_
    rw [div_le_iff₀ hβ_pos]
    dsimp only [u] at hnum_le
    linarith
  exact ⟨hdef_half, by linarith⟩

/-- **Explicit Closed-Form Weak-Coupling (`β ≥ 1024 N⁵`) Specific-Heat and Spatial-Hyperplane
2-Point Susceptibility Lower Bounds**:
1. For every `N ≥ 2`, every 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`), and every `β ≥ 1024 N⁵`,
   `(N² - 1) / (5184 N²) ≤ specificHeat4D N L β`.
2. For every `N ≥ 2`, every symmetric even 4D torus `L_μ = 2 * M` (`2 ≤ M`), and every `β ≥ 1024 N⁵`,
   `(N² - 1) / (3456 N² β²) ≤ (1 / (2M)³) ∑_{r < 2M} C_{O₀}(r)`
   where `O₀ = axisHyperplanePlaquetteSum 0 0`. -/
theorem specificHeat4D_and_spatialSusceptibility_ge_explicit {N : ℕ} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 1024 * (N : ℝ) ^ 5 ≤ β) :
    (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)], (∀ μ, 2 ≤ L μ) →
      ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2) ≤ specificHeat4D N L β) ∧
    (∀ {M : ℕ} (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      (∀ μ, L μ = 2 * M) → 2 ≤ M →
      ((N : ℝ) ^ 2 - 1) / (3456 * (N : ℝ) ^ 2 * β ^ 2) ≤
        (∑ r ∈ Finset.range (2 * M),
          sliceConnectedCorrelator N L β (axisHyperplanePlaquetteSum (L := L) 0 0) r) /
            ((2 * M : ℝ) ^ 3)) := by
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hβ_pos : 0 < β := by
    have : (32 : ℝ) ≤ (N : ℝ) ^ 5 := by
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hNr2 5
      norm_num at h5; exact h5
    linarith
  refine ⟨?_, ?_⟩
  · intro L _ hL
    have hhalf := (avgPlaquette_ge_half_of_ge_explicit hN hL hβ).2
    have hsq : (1 / 4 : ℝ) ≤ (avgPlaquette N L β) ^ 2 := by nlinarith
    have hsusc := plaquetteSusceptibility4D_ge_inv_beta_sq hN hL hβ_pos
    unfold specificHeat4D
    have hmul := mul_le_mul_of_nonneg_left hsusc (sq_nonneg β)
    have hcoef_pos : 0 ≤ ((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2) := by positivity
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    have hNr_ne : (N : ℝ) ≠ 0 := by positivity
    calc ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2)
        = (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) * (1 / 4 : ℝ) := by ring
      _ ≤ (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) * (avgPlaquette N L β) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hcoef_pos
      _ = β ^ 2 * ((((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) * (avgPlaquette N L β) ^ 2) := by
          field_simp [hβ_ne, hNr_ne]
      _ ≤ β ^ 2 * plaquetteSusceptibility4D N L β := hmul
  · intro M L _ hL_sym hM2
    have hL : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by rw [hL_sym μ]; omega
    have hhalf := (avgPlaquette_ge_half_of_ge_explicit hN hL hβ).2
    have hsq : (1 / 4 : ℝ) ≤ (avgPlaquette N L β) ^ 2 := by nlinarith
    have hsp := spatial_4dSusceptibility_div_vol3_ge_inv_beta_sq hN hL_sym hM2 hβ_pos
    have hcoef_nn : 0 ≤ ((N : ℝ) ^ 2 - 1) / (864 * (N : ℝ) ^ 2 * β ^ 2) := by positivity
    calc ((N : ℝ) ^ 2 - 1) / (3456 * (N : ℝ) ^ 2 * β ^ 2)
        = (((N : ℝ) ^ 2 - 1) / (864 * (N : ℝ) ^ 2 * β ^ 2)) * (1 / 4 : ℝ) := by ring
      _ ≤ (((N : ℝ) ^ 2 - 1) / (864 * (N : ℝ) ^ 2 * β ^ 2)) * (avgPlaquette N L β) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hcoef_nn
      _ ≤ _ := hsp

/-- **Quantitative Weak-Coupling `O(ln β / β)` Decay of the 4D `SU(N)` Finite-Loop Log-Per-Area
String Tension**:
For every `N ≥ 2`, `M ≥ 2`, `1 ≤ r < M`, `1 ≤ t < M`, `x₀ : Site4D (isoTorus (2 * M))`, and
`β ≥ 1024 * (N : ℝ) ^ 5`,
`0 < -ln(1 - e^{-12β}) / min(2r, 2t) ≤ -ln(Re ⟨W_{(2r)×(2t)}(x₀)⟩_β) / ((2r)(2t)) ≤ (2 + (8 N² / 3) ln 2 + (4 N² / 3) ln(1 + 64 N β)) / β`,
uniformly across all torus extents `2M`, loop sizes `(2r) × (2t)`, and base sites `x₀`. -/
theorem rectWilsonLoop_logPerArea_le_weakCoupling_rate {N : ℕ} (hN : 2 ≤ N)
    {M : ℕ} {r t : ℕ} (hr1 : 1 ≤ r) (hrM : r < M) (ht1 : 1 ≤ t) (htM : t < M)
    (x₀ : Site4D (isoTorus (2 * M))) {β : ℝ} (hβ : 1024 * (N : ℝ) ^ 5 ≤ β) :
    haveI : NeZero (2 * M) := ⟨by omega⟩
    0 < (-Real.log (1 - Real.exp (-12 * β))) / min (2 * r : ℝ) (2 * t : ℝ) ∧
      (-Real.log (1 - Real.exp (-12 * β))) / min (2 * r : ℝ) (2 * t : ℝ) ≤
        (-Real.log ((wilsonExpectationC N (isoTorus (2 * M)) β
          (rectWilsonLoop x₀ (2 * r) (2 * t))).re)) / ((2 * r : ℝ) * (2 * t : ℝ)) ∧
      (-Real.log ((wilsonExpectationC N (isoTorus (2 * M)) β
          (rectWilsonLoop x₀ (2 * r) (2 * t))).re)) / ((2 * r : ℝ) * (2 * t : ℝ)) ≤
        (2 + ((8 * (N : ℝ) ^ 2) / 3) * Real.log 2 +
          ((4 * (N : ℝ) ^ 2) / 3) * Real.log (1 + 64 * (N : ℝ) * β)) / β := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hβ_pos : 0 < β := by
    have : (32 : ℝ) ≤ (N : ℝ) ^ 5 := by
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hNr2 5
      norm_num at h5; exact h5
    linarith
  have hL : ∀ μ : Fin 4, 2 ≤ isoTorus (2 * M) μ := fun _ => by change 2 ≤ 2 * M; omega
  rcases rectWilsonLoop_logPerArea_twoSided_bounds hN hβ_pos x₀ hr1 hrM ht1 htM with
    ⟨hpos, hlo, hhi⟩
  refine ⟨hpos, hlo, le_trans hhi ?_⟩
  set u : ℝ := avgPlaquette N (isoTorus (2 * M)) β
  have hu_half : (1 / 2 : ℝ) ≤ u := (avgPlaquette_ge_half_of_ge_explicit hN hL hβ).2
  have hu_pos : 0 < u := by linarith
  have hneg_log : -Real.log u ≤ 2 * (1 - u) := by
    have hinv_log : -Real.log u = Real.log (u⁻¹) := (Real.log_inv u).symm
    rw [hinv_log]
    have h1 : Real.log (u⁻¹) ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    have h2 : u⁻¹ - 1 ≤ 2 * (1 - u) := by
      have h3 : u⁻¹ - 1 = (1 - u) / u := by field_simp [ne_of_gt hu_pos]
      rw [h3, div_le_iff₀ hu_pos]
      have hu_le1 : u ≤ 1 := le_of_lt (avgPlaquette_lt_one hN hL hβ_pos)
      nlinarith
    exact le_trans h1 h2
  have hrate := (plaquetteDefect_twoSided_weakCoupling_rate hN hL hβ_pos).2
  have h2rate := mul_le_mul_of_nonneg_left hrate (by norm_num : (0 : ℝ) ≤ 2)
  refine le_trans hneg_log (le_trans h2rate (le_of_eq ?_))
  ring

end TruthMines.YangMills4DMassGap

end
