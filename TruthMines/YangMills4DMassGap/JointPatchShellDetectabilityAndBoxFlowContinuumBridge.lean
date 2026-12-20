module

public import TruthMines.YangMills4DMassGap.MultiTimeOSHilbert

/-!
# Joint Patch-and-Shell Overlapping-Block Detectability, Radius-6 Mod-5 `A₄` Rational Certificate, and Renormalization-Free Box-Flow Two-Scale Continuum Mass-Gap Bridge

Constructs and machine-checks the two-scale overlapping-block detectability and bounded
positive-window (`Z ≡ 1`) continuum bridge for four-dimensional `SU(N)` Wilson lattice gauge theory
on `GaugeConfig N L`:

1. **Exact Rational Geometry & Four-Square `LDLᵀ` Positive-Definiteness of the Radius-6 Mod-5
   `A₄`-Patch Certificate** (`mod5Sigma_eq_four_rational_squares`,
   `wilsonExpectation_mod5Sigma_quadratic_nonneg`, `radius6_certificate_exact_checks`,
   `radius6_gamma_eq_and_pos`):
   - Proves over `ℚ` and `ℝ` that the mod-5 cyclic character kernel
     `mod5Sigma : ZMod 5 → ℚ` (`![1, -4/5, 3/10, 3/10, -4/5]`) admits the exact rational `LDLᵀ`
     four-square decomposition with strictly positive pivots `(1, 9/25, 7/180, 1/28)`, making
     `∑_{x, y} mod5Sigma (φ y - φ x) * 𝔼_β[u_x · u_y] ≥ 0` unconditionally nonnegative for every
     finite family of observables in `L²(μ_β)`;
   - Kernel-verifies across all `996` sorted five-coordinate representatives `(0, i, j, k, r)`
     (`2 ≤ r ≤ 10`, `0 ≤ i ≤ j ≤ k ≤ r`) of the radius-6 patch (`4,651` active + `4,380` shell
     centers) that `d_*(d) ≥ 20368213 / 599190460 > 0`, `E(d) ≤ (8682000 / 5922871) · W · d_*(d)`,
     `d_*(0,0,0,0,1) = d_*(0,0,0,1,1) = 0`, `d₀ = 44455583 / 788232500`, and at target
     `θ = 57 / 1000 > d₀` the auxiliary spectral-gap constant equals
     `γ₆ = (θ - d₀) · B / s = 947339 / 534125884 > 0`.

2. **Joint Patch-and-Shell Positive-Square Spectral-Gap Reduction**
   (`jointPatchShell_positiveSquare_auxGap_of_globalSum`):
   - Proves that whenever an auxiliary sum of self-adjoint projections `H = ∑_i Q_i` on `L²(μ_β)`
     satisfies the positive-square remainder bound from the local joint patch-and-shell inequality
     `‖X_z f‖_β² + η ⟨f, X_z f⟩_β + L⁻¹ ⟨f, Y_z H_{J_z} f⟩_β ≥ θ ⟨f, Y_z f⟩_β` (`θ > d₀`),
     summing over centers yields `𝔼_β[(H f)²] ≥ γ 𝔼_β[f · H f]` with `γ = (θ - d₀) · B / s > 0`.

3. **Arbitrary-Order Overlapping-Projector Detectability Lemma & Two-Collar Slab Contraction**
   (`orderedProjectorSweep_telescoping_normSq`, `orderedProjectorSweep_detectability_le`,
   `hasSpatialBoundarySliceCovarianceDecay_of_overlappingProjectorDetectability`,
   `hasCenteredGaugeInvariantSlabCovarianceDecay_of_overlappingProjectorDetectability`):
   - Establishes exact `L²(μ_β)` orthogonal telescoping
     `𝔼_β[f²] - 𝔼_β[(T f)²] = ∑_t 𝔼_β[(r_t)²]` for any ordered product `T = P_{m-1} ⋯ P_0` of
     symmetric idempotent conditional-expectation contractions on `GaugeConfig N L → ℝ`, together
     with the Anshu–Arad–Vidick arbitrary-order detectability bound
     `∑_i 𝔼_β[(Q_i (T f))²] ≤ Δ² (𝔼_β[f²] - 𝔼_β[(T f)²])` whenever forward non-commuting conflicts
     have out-degree and in-degree at most `Δ` (`Δ = 30` on the 4D range-1 grid);
   - Splits `T = T₂ ∘ T₁` into projections fixing collar `k₁` followed by projections fixing
     collar `k₂` (`𝔼_β[g₀ · T h₀] = 𝔼_β[g₀ · h₀]`), upgrading any auxiliary gap `γ > 0` directly to
     `HasSpatialBoundarySliceCovarianceDecay N L M k₁ k₂ β (1 / √(1 + γ / Δ²))` and, via
     `hasCenteredGaugeInvariantSlabCovarianceDecay_of_spatialBoundarySlices`, to full 4D bulk
     `HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β (1 / √(1 + γ / Δ²))`.

4. **Renormalization-Free (`Z ≡ 1`) Bounded Positive-Window Log-Convexity & End-to-End Two-Scale
   Continuum OS Mass-Gap Theorem**
   (`osCorrelator_zero_ge_sq_of_variance_le_one`,
   `exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_unitVarWitness`):
   - Proves for any positive-window observable `IsMultiTimePosWindowObservable (2 * m) F` with
     `wilsonVariance N L β F ≤ 1`, `3 * m ≤ M`, and `osCorrelator N L β F m ≥ c₀ > 0` (such as the
     open-box Wilson-flow marginal-rank witness `F = √12 (H_Y(Y) - 1/2)`) that `2 × 2` OS Hankel
     positivity forces `osCorrelator N L β F 0 ≥ c₀² > 0` while `osCorrelator N L β F 0 ≤ 1`,
     discharging `hos_bd` and `huv_os` in `MultiTimeOSHilbert` unconditionally at `Z ≡ 1`;
   - Connects the two-scale hypotheses `(U)_δ` (at short physical UV mesh `δ > 0`) and `(J)_{d_blk}`
     (at macroscopic physical block width `d_blk > 0`) to construct a non-trivial continuum OS
     Hilbert space (`osChannelClass hΓ α₀ ≠ 0`, `c₀² ≤ Γ α₀ α₀ 0 ≤ 1`, `c₀ ≤ Γ α₀ α₀ 1`) with
     simultaneous positive physical mass-gap lower bound `(-ln q₀) / d_blk > 0` and finite UV mass
     ceiling `(-ln c₀) / δ` (`Γ α₀ α₀ 0 * exp(-((-ln c₀)/δ) * δ) ≤ Γ α₀ α₀ 1`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Complex Matrix Filter Topology
open scoped BigOperators

/-! ## Section 1: Exact Rational Geometry & Four-Square `LDLᵀ` Positive-Definiteness of the
Radius-6 Mod-5 `A₄`-Patch Certificate -/

/-- Mod-5 cyclic character kernel `σ₅ : ZMod 5 → ℚ` taking values `(1, -4/5, 3/10, 3/10, -4/5)` on
residues `0, 1, 2, 3, 4`. -/
def mod5Sigma (x : ZMod 5) : ℚ :=
  match x.val with
  | 0 => 1
  | 1 => -4 / 5
  | 2 => 3 / 10
  | 3 => 3 / 10
  | _ => -4 / 5

/-- Four rational `LDLᵀ` linear-form rows `L_k : Fin 4 → ZMod 5 → ℚ` factoring `mod5Sigma (y - x)`. -/
def mod5LDLRow (k : Fin 4) (x : ZMod 5) : ℚ :=
  match k.val, x.val with
  | 0, 0 => 1
  | 0, 1 => -4 / 5
  | 0, 2 => 3 / 10
  | 0, 3 => 3 / 10
  | 0, _ => -4 / 5
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => -14 / 9
  | 1, 3 => 3 / 2
  | 1, _ => -17 / 18
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 1
  | 2, 3 => -9 / 7
  | 2, _ => 2 / 7
  | _, 0 => 0
  | _, 1 => 0
  | _, 2 => 0
  | _, 3 => 1
  | _, _ => -1

/-- Strictly positive rational `LDLᵀ` pivots `(1, 9/25, 7/180, 1/28)` for `mod5Sigma`. -/
def mod5LDLPivot (k : Fin 4) : ℚ :=
  match k.val with
  | 0 => 1
  | 1 => 9 / 25
  | 2 => 7 / 180
  | _ => 1 / 28

theorem mod5LDLPivot_pos (k : Fin 4) : 0 < mod5LDLPivot k := by
  fin_cases k <;> norm_num [mod5LDLPivot]

private def mod5Sigma10Z (z : ZMod 5) : ℤ :=
  match z.val with
  | 0 => 10
  | 1 => -8
  | 2 => 3
  | 3 => 3
  | _ => -8

private def mod5R0Z (x : ZMod 5) : ℤ :=
  match x.val with
  | 0 => 10 | 1 => -8 | 2 => 3 | 3 => 3 | _ => -8

private def mod5R1Z (x : ZMod 5) : ℤ :=
  match x.val with
  | 0 => 0 | 1 => 18 | 2 => -28 | 3 => 27 | _ => -17

private def mod5R2Z (x : ZMod 5) : ℤ :=
  match x.val with
  | 0 => 0 | 1 => 0 | 2 => 7 | 3 => -9 | _ => 2

private def mod5R3Z (x : ZMod 5) : ℤ :=
  match x.val with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | _ => -1

private theorem mod5Sigma6300_int_eq (x y : ZMod 5) :
    630 * mod5Sigma10Z (y - x) =
      63 * mod5R0Z x * mod5R0Z y +
        7 * mod5R1Z x * mod5R1Z y +
        5 * mod5R2Z x * mod5R2Z y +
        225 * mod5R3Z x * mod5R3Z y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem mod5Sigma_eq_rat (z : ZMod 5) :
    mod5Sigma z = (mod5Sigma10Z z : ℚ) / 10 := by
  unfold mod5Sigma mod5Sigma10Z
  rcases z.val with (_ | _ | _ | _ | _) <;> norm_num

private theorem mod5LDLRow_eq_rat (x : ZMod 5) :
    mod5LDLRow 0 x = (mod5R0Z x : ℚ) / 10 ∧
      mod5LDLRow 1 x = (mod5R1Z x : ℚ) / 18 ∧
      mod5LDLRow 2 x = (mod5R2Z x : ℚ) / 7 ∧
      mod5LDLRow 3 x = (mod5R3Z x : ℚ) := by
  have hk0 : (0 : Fin 4).val = 0 := rfl
  have hk1 : (1 : Fin 4).val = 1 := rfl
  have hk2 : (2 : Fin 4).val = 2 := rfl
  have hk3 : (3 : Fin 4).val = 3 := rfl
  unfold mod5LDLRow mod5R0Z mod5R1Z mod5R2Z mod5R3Z
  rw [hk0, hk1, hk2, hk3]
  rcases x.val with (_ | _ | _ | _ | _) <;> norm_num

/-- **Exact Rational Four-Square `LDLᵀ` Decomposition of `mod5Sigma (y - x)`**:
Proves `mod5Sigma (y - x) = ∑_{k : Fin 4} d_k L_k(x) L_k(y)` across all `25` pairs in
`ZMod 5 × ZMod 5` without irrational square roots or trigonometric functions. -/
theorem mod5Sigma_eq_four_rational_squares (x y : ZMod 5) :
    mod5Sigma (y - x) = ∑ k : Fin 4, mod5LDLPivot k * mod5LDLRow k x * mod5LDLRow k y := by
  have hz : (630 : ℚ) * (mod5Sigma10Z (y - x) : ℚ) =
      63 * (mod5R0Z x : ℚ) * (mod5R0Z y : ℚ) +
        7 * (mod5R1Z x : ℚ) * (mod5R1Z y : ℚ) +
        5 * (mod5R2Z x : ℚ) * (mod5R2Z y : ℚ) +
        225 * (mod5R3Z x : ℚ) * (mod5R3Z y : ℚ) := by
    exact_mod_cast mod5Sigma6300_int_eq x y
  rcases mod5LDLRow_eq_rat x with ⟨hx0, hx1, hx2, hx3⟩
  rcases mod5LDLRow_eq_rat y with ⟨hy0, hy1, hy2, hy3⟩
  rw [Fin.sum_univ_four, mod5Sigma_eq_rat (y - x), hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3]
  have hp0 : mod5LDLPivot 0 = 1 := rfl
  have hp1 : mod5LDLPivot 1 = 9 / 25 := rfl
  have hp2 : mod5LDLPivot 2 = 7 / 180 := rfl
  have hp3 : mod5LDLPivot 3 = 1 / 28 := rfl
  rw [hp0, hp1, hp2, hp3]
  linarith

private theorem wilsonExpectation_add_m54
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    (f g : GaugeConfig N L → ℝ) (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectation N L β (fun U => f U + g U) =
      wilsonExpectation N L β f + wilsonExpectation N L β g :=
  wilsonExpectation_add β (f := f) (g := g) hf hg

private theorem wilsonExpectation_zero_m54
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) :
    wilsonExpectation N L β (fun _ => (0 : ℝ)) = 0 := by
  have hfn : (fun _ : GaugeConfig N L => (0 : ℝ)) = fun _ => (0 : ℝ) * (1 : ℝ) := by
    funext _; ring
  rw [hfn, wilsonExpectation_const_mul, zero_mul]

private theorem wilsonExpectation_nonneg_m54
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hnn : ∀ U : GaugeConfig N L, 0 ≤ f U) :
    0 ≤ wilsonExpectation N L β f := by
  unfold wilsonExpectation
  exact div_nonneg
    (integral_nonneg fun U => mul_nonneg (hnn U) (le_of_lt (boltzmannWeight_pos β U)))
    (le_of_lt (partitionFunction_pos N L β))

private theorem wilsonExpectation_mul_sq_le_m54
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (wilsonExpectation N L β (fun U => f U * g U)) ^ 2 ≤
      wilsonExpectation N L β (fun U => (f U) ^ 2) *
        wilsonExpectation N L β (fun U => (g U) ^ 2) := by
  set A : ℝ := wilsonExpectation N L β (fun U => (g U) ^ 2)
  set B : ℝ := wilsonExpectation N L β (fun U => f U * g U)
  set C : ℝ := wilsonExpectation N L β (fun U => (f U) ^ 2)
  have hquad : ∀ t : ℝ, 0 ≤ C + 2 * B * t + A * t ^ 2 := by
    intro t
    have hnn := wilsonExpectation_nonneg_m54 β
      (f := fun U => (f U + t * g U) ^ 2) (fun _ => sq_nonneg _)
    have hpt : (fun U => (f U + t * g U) ^ 2) =
        fun U => ((f U) ^ 2 + (2 * t) * (f U * g U)) + t ^ 2 * (g U) ^ 2 := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add_m54 β
        (fun U => (f U) ^ 2 + (2 * t) * (f U * g U))
        (fun U => t ^ 2 * (g U) ^ 2)
        ((hf.pow 2).add (continuous_const.mul (hf.mul hg)))
        (continuous_const.mul (hg.pow 2)),
      wilsonExpectation_add_m54 β
        (fun U => (f U) ^ 2)
        (fun U => (2 * t) * (f U * g U))
        (hf.pow 2) (continuous_const.mul (hf.mul hg)),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul] at hnn
    change 0 ≤ (C + 2 * t * B) + t ^ 2 * A at hnn
    linarith
  have hA_nn : 0 ≤ A := wilsonExpectation_nonneg_m54 β (fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, mul_zero]
    by_contra hB_pos
    have hB_ne : B ≠ 0 := fun h0 => hB_pos (by simp [h0])
    have hq := hquad (-(C + 1) / (2 * B))
    rw [← hA0, zero_mul, add_zero] at hq
    have hsimp : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hB_ne]
    linarith
  · have hq := hquad (-B / A)
    have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hA_pos)
    have hsimp : A * (C + 2 * B * (-B / A) + A * (-B / A) ^ 2) = A * C - B ^ 2 := by
      field_simp [ne_of_gt hA_pos]; ring
    linarith

private theorem wilsonExpectation_sum_finset_m54
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → GaugeConfig N L → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    wilsonExpectation N L β (fun U => ∑ i ∈ s, f i U) =
      ∑ i ∈ s, wilsonExpectation N L β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact wilsonExpectation_zero_m54 β
  | @insert a s ha ih =>
      have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have hfs_each : ∀ i ∈ s, Continuous (f i) :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfs_cont : Continuous (fun U => ∑ i ∈ s, f i U) :=
        continuous_finsetSum s fun i hi => hfs_each i hi
      have hstep :
          (fun U : GaugeConfig N L => ∑ i ∈ insert a s, f i U) =
            fun U => f a U + ∑ i ∈ s, f i U := by
        funext U; exact Finset.sum_insert ha
      rw [hstep, wilsonExpectation_add_m54 β (f a) (fun U => ∑ i ∈ s, f i U) hfa hfs_cont,
        ih hfs_each, Finset.sum_insert ha]

private theorem sq_sum_finset_le_card_mul_sum_sq_m54
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s a (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  linarith only [h]

/-- **Unconditional `L²(μ_β)` Positive-Semidefiniteness of the Mod-5 Character Quadratic Form**:
For any finite family of continuous observables `u : ι → GaugeConfig N L → ℝ` and phase labels
`φ : ι → ZMod 5`, `∑_{i, j ∈ s} σ₅(φ j - φ i) 𝔼_β[u_i u_j] ≥ 0`. -/
theorem wilsonExpectation_mod5Sigma_quadratic_nonneg
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {ι : Type*} (s : Finset ι) (φ : ι → ZMod 5)
    (u : ι → GaugeConfig N L → ℝ) (hu : ∀ i ∈ s, Continuous (u i)) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (mod5Sigma (φ j - φ i) : ℝ) * wilsonExpectation N L β (fun U => u i U * u j U) := by
  have h4 : ∀ x y : ZMod 5,
      (mod5Sigma (y - x) : ℝ) =
        ∑ k : Fin 4, (mod5LDLPivot k : ℝ) * (mod5LDLRow k x : ℝ) * (mod5LDLRow k y : ℝ) := by
    intro x y
    rw [mod5Sigma_eq_four_rational_squares x y, Fin.sum_univ_four, Fin.sum_univ_four]
    push_cast
    ring
  have hpoint :
      ∀ U : GaugeConfig N L,
        (∑ i ∈ s, ∑ j ∈ s, (mod5Sigma (φ j - φ i) : ℝ) * (u i U * u j U)) =
          ∑ k : Fin 4, (mod5LDLPivot k : ℝ) *
            (∑ i ∈ s, (mod5LDLRow k (φ i) : ℝ) * u i U) ^ 2 := by
    intro U
    have hlhs :
        (∑ i ∈ s, ∑ j ∈ s, (mod5Sigma (φ j - φ i) : ℝ) * (u i U * u j U)) =
          ∑ k : Fin 4, (mod5LDLPivot k : ℝ) *
            (∑ i ∈ s, ∑ j ∈ s,
              ((mod5LDLRow k (φ i) : ℝ) * u i U) * ((mod5LDLRow k (φ j) : ℝ) * u j U)) := by
      have hstep1 :
          (∑ i ∈ s, ∑ j ∈ s, (mod5Sigma (φ j - φ i) : ℝ) * (u i U * u j U)) =
            ∑ i ∈ s, ∑ k : Fin 4, ∑ j ∈ s,
              ((mod5LDLPivot k : ℝ) * (mod5LDLRow k (φ i) : ℝ) * (mod5LDLRow k (φ j) : ℝ)) *
                (u i U * u j U) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner :
            (∑ j ∈ s, (mod5Sigma (φ j - φ i) : ℝ) * (u i U * u j U)) =
              ∑ j ∈ s, ∑ k : Fin 4,
                ((mod5LDLPivot k : ℝ) * (mod5LDLRow k (φ i) : ℝ) * (mod5LDLRow k (φ j) : ℝ)) *
                  (u i U * u j U) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h4 (φ i) (φ j), Finset.sum_mul]
        rw [hinner, Finset.sum_comm]
      rw [hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlhs]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hcont_prod : ∀ i ∈ s, ∀ j ∈ s,
      Continuous (fun U : GaugeConfig N L => (mod5Sigma (φ j - φ i) : ℝ) * (u i U * u j U)) :=
    fun i hi j hj =>
      Continuous.mul continuous_const (Continuous.mul (hu i hi) (hu j hj))
  have hcont_inner : ∀ i ∈ s, Continuous (fun U : GaugeConfig N L => ∑ j ∈ s,
      (mod5Sigma (φ j - φ i) : ℝ) * (u i U * u j U)) :=
    fun i hi => continuous_finsetSum s fun j hj => hcont_prod i hi j hj
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s,
        (mod5Sigma (φ j - φ i) : ℝ) * wilsonExpectation N L β (fun U => u i U * u j U)) =
      wilsonExpectation N L β
        (fun U => ∑ i ∈ s, ∑ j ∈ s, (mod5Sigma (φ j - φ i) : ℝ) * (u i U * u j U)) := by
    rw [wilsonExpectation_sum_finset_m54 β s
      (fun i U => ∑ j ∈ s, (mod5Sigma (φ j - φ i) : ℝ) * (u i U * u j U)) hcont_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [wilsonExpectation_sum_finset_m54 β s
      (fun j U => (mod5Sigma (φ j - φ i) : ℝ) * (u i U * u j U))
      (fun j hj => hcont_prod i hi j hj)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wilsonExpectation_const_mul]
  rw [hexp]
  refine wilsonExpectation_nonneg_m54 β fun U => ?_
  rw [hpoint U]
  refine Finset.sum_nonneg fun k _ => ?_
  have hpiv : (0 : ℝ) < (mod5LDLPivot k : ℝ) := by exact_mod_cast mod5LDLPivot_pos k
  exact mul_nonneg (le_of_lt hpiv) (sq_nonneg _)

/-- Primitive `Nat` sum `∑_{s = 0}^{n - 1} g s` avoiding `ℤ` `Decidable` proof objects in `whnf`. -/
def sumNatLt : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, g => g k + sumNatLt k g

/-- Exact proof-free `ℕ` 5-tuple interval-overlap count `J(a, b; d)` for `d = (0, d₁, d₂, d₃, r)`
with `0 ≤ d_i ≤ r`: shifts `t = r - b + s` (`0 ≤ s ≤ a + b - r`) so every truncated bound reduces
directly to primitive `Nat.sub` and `Nat.ble`. -/
def sortedIntervalOverlapJ (a b d1 d2 d3 r : ℕ) : ℕ :=
  if Nat.ble r (a + b) then
    sumNatLt (a + b - r + 1) fun s =>
      let rs : ℕ := r + s
      let f (di : ℕ) : ℕ :=
        let u : ℕ := rs - di
        let m : ℕ := if Nat.ble a u then a else u
        (1 + m) - (rs - (b + di))
      f 0 * f d1 * f d2 * f d3 * f r
  else 0

/-- Second forward differences `c_a = (1000 w)_a - 2 (1000 w)_{a+1} + (1000 w)_{a+2} =
[325, 1, 30, 37, 9, 65]` of the radius-6 weight profile `1000 w = [1000, 533, 391, 250, 139, 65]`. -/
def radius6WTentDiff : List (ℕ × ℤ) :=
  [(0, 325), (1, 1), (2, 30), (3, 37), (4, 9), (5, 65)]

/-- Second forward differences `c_a = (1000 y)_a - 2 (1000 y)_{a+1} + (1000 y)_{a+2} =
[325, 1, -66, 164, 43]` of the radius-6 core profile `1000 y = [1000, 533, 391, 250, 43, 0]`. -/
def radius6YTentDiff : List (ℕ × ℤ) :=
  [(0, 325), (1, 1), (2, -66), (3, 164), (4, 43)]

/-- Scaled integer weight autocorrelation `10⁶ · W · G(d)`. -/
def radius6WGInt (d1 d2 d3 r : ℕ) : ℤ :=
  let j (a b : ℕ) : ℤ := (sortedIntervalOverlapJ a b d1 d2 d3 r : ℤ)
  let js (a b : ℕ) : ℤ := j a b + j b a
  105625 * j 0 0 + 1 * j 1 1 + 900 * j 2 2 + 1369 * j 3 3 + 81 * j 4 4 + 4225 * j 5 5 +
    325 * js 0 1 + 9750 * js 0 2 + 12025 * js 0 3 + 2925 * js 0 4 + 21125 * js 0 5 +
    30 * js 1 2 + 37 * js 1 3 + 9 * js 1 4 + 65 * js 1 5 +
    1110 * js 2 3 + 270 * js 2 4 + 1950 * js 2 5 +
    333 * js 3 4 + 2405 * js 3 5 +
    585 * js 4 5

/-- Scaled integer mixed core-shell count `10³ · E(d)` for radius `n = 6`. -/
def radius6EInt (d1 d2 d3 r : ℕ) : ℤ :=
  let sh (a : ℕ) : ℤ :=
    (sortedIntervalOverlapJ a 6 d1 d2 d3 r : ℤ) -
      2 * (sortedIntervalOverlapJ a 5 d1 d2 d3 r : ℤ) +
      (sortedIntervalOverlapJ a 4 d1 d2 d3 r : ℤ)
  325 * sh 0 + 1 * sh 1 - 66 * sh 2 + 164 * sh 3 + 43 * sh 4

/-- Integer `10 · σ₅((d₁ + d₂ + d₃ + r) mod 5) ∈ {10, -8, 3}`. -/
def mod5Sigma10Int (d1 d2 d3 r : ℕ) : ℤ :=
  match (d1 + d2 + d3 + r) % 5 with
  | 0 => 10
  | 1 => -8
  | 4 => -8
  | _ => 3

/-- Exact integer numerator `1198380920 · d_*(d)` (`1198380920 = 2 · 599190460 = 11 · 108943720`). -/
def radius6ScaledCostInt (d1 d2 d3 r : ℕ) : ℤ :=
  1068251768 - 4132308 * mod5Sigma10Int d1 d2 d3 r - 11 * radius6WGInt d1 d2 d3 r

/-- Canonical rational constants of the radius-6 mod-5 `A₄`-patch joint test `(J)`. -/
def radius6NormW : ℚ := 108943720 / 1000000
def radius6A : ℚ := 14477500 / 2723593
def radius6B : ℚ := 7165750 / 2723593
def radius6S : ℚ := 133531471 / 149797615
def radius6Lambda : ℚ := 5165385 / 149797615
def radius6D : ℚ := 21431529 / 149797615
def radius6D0 : ℚ := 44455583 / 788232500
def radius6L : ℚ := 8682000 / 5922871
def radius6Theta : ℚ := 57 / 1000
def radius6Gamma : ℚ := 947339 / 534125884

/-- Proof-free primitive `Bool` nonnegativity test on `ℤ` (`O(1)` stack depth in kernel `decide`). -/
def intNonnegBool (x : ℤ) : Bool :=
  match x with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

theorem intNonnegBool_sub_eq_true_iff (a b : ℤ) :
    intNonnegBool (b - a) = true ↔ a ≤ b := by
  unfold intNonnegBool
  cases h : b - a with
  | ofNat n =>
      simp only [true_iff]
      have h1 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      change (0 : ℤ) ≤ Int.ofNat n at h1
      linarith
  | negSucc n =>
      simp only [Bool.false_eq_true, false_iff, not_le]
      have h1 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      linarith

/-- Call-by-name `whnf`-tail-recursive universal `Bool` quantifier over `0, …, n - 1`:
because `Bool.and` evaluates its left argument `p k` to `true` before recursing into `allNatLt k p`,
kernel reduction runs in `O(1)` stack depth across all `996` tuples. -/
def allNatLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allNatLt k p

theorem allNatLt_eq_true_iff (n : ℕ) (p : ℕ → Bool) :
    allNatLt n p = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allNatLt]
  | succ k ih =>
      simp only [allNatLt, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hpk, hlt⟩ m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmlt | rfl
        · exact hlt m hmlt
        · exact hpk
      · intro h
        exact ⟨h k (Nat.lt_succ_self k), fun m hm => h m (Nat.lt_succ_of_lt hm)⟩

/-- Universal `Bool` quantifier over all `996` sorted representatives `(d₁, d₂, d₃, r)` with
`2 ≤ r ≤ 10` and `0 ≤ d₁ ≤ d₂ ≤ d₃ ≤ r`. -/
def radius6AllTuplesBool (pred : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  allNatLt 9 fun rIdx =>
    allNatLt (rIdx + 3) fun iIdx =>
      allNatLt (rIdx + 3 - iIdx) fun jOff =>
        allNatLt (rIdx + 3 - iIdx - jOff) fun kOff =>
          let r : ℕ := rIdx + 2
          let i : ℕ := iIdx
          let j : ℕ := i + jOff
          let k : ℕ := j + kOff
          pred i j k r

/-- Exact shell tuple count for `0 ≤ rIdx < 9` (`r = rIdx + 2`). -/
def radius6ShellCount (rIdx : ℕ) : ℕ :=
  ((List.range (rIdx + 3)).map fun iIdx =>
    ((List.range (rIdx + 3 - iIdx)).map fun jOff =>
      rIdx + 3 - iIdx - jOff).sum).sum

private theorem radius6_cost_floor_all_check :
    radius6AllTuplesBool
      (fun d1 d2 d3 r =>
        intNonnegBool (radius6ScaledCostInt d1 d2 d3 r - 2 * 20368213)) = true := by
  decide

private theorem radius6_mixed_energy_all_check :
    radius6AllTuplesBool
      (fun d1 d2 d3 r =>
        intNonnegBool
          (8682000 * radius6ScaledCostInt d1 d2 d3 r -
            11 * 1000 * 5922871 * radius6EInt d1 d2 d3 r)) = true := by
  decide

/-- **Kernel-Verified `996`-Tuple Enumeration Count (`[10, 20, 35, 56, 84, 120, 165, 220, 286]`),
Origin Normalization, Nearest-Neighbor Exact Cancellation (`r = 1`), Strict Distant Cost Floor
(`r ≥ 2`), and Sharp Mixed-Energy Ratio Bound `L = 8682000 / 5922871` (attained at `(0, 0, 0, 3)`)**
for the Radius-6 Mod-5 `A₄`-Patch Certificate. -/
theorem radius6_certificate_exact_checks :
    (List.range 9).map radius6ShellCount = [10, 20, 35, 56, 84, 120, 165, 220, 286] ∧
      ([10, 20, 35, 56, 84, 120, 165, 220, 286] : List ℕ).sum = 996 ∧
      radius6WGInt 0 0 0 0 = 108943720 ∧
      radius6ScaledCostInt 0 0 0 1 = 0 ∧
      radius6ScaledCostInt 0 0 1 1 = 0 ∧
      radius6ScaledCostInt 0 1 1 1 = 0 ∧
      radius6ScaledCostInt 1 1 1 1 = 0 ∧
      radius6ScaledCostInt 1 1 1 2 = 2 * 20368213 ∧
      11 * 1000 * 5922871 * radius6EInt 0 0 0 3 = 8682000 * radius6ScaledCostInt 0 0 0 3 ∧
      radius6AllTuplesBool
        (fun d1 d2 d3 r =>
          intNonnegBool (radius6ScaledCostInt d1 d2 d3 r - 2 * 20368213)) = true ∧
      radius6AllTuplesBool
        (fun d1 d2 d3 r =>
          intNonnegBool
            (8682000 * radius6ScaledCostInt d1 d2 d3 r -
              11 * 1000 * 5922871 * radius6EInt d1 d2 d3 r)) = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, radius6_cost_floor_all_check, radius6_mixed_energy_all_check⟩

/-- **Exact Rational Algebraic Identities & Positivity of the Radius-6 Auxiliary Gap `γ₆`**. -/
theorem radius6_gamma_eq_and_pos :
    1 - radius6S + radius6Lambda = radius6D ∧
      (radius6D + (1 / 1000 : ℚ) * radius6A) / radius6B = radius6D0 ∧
      radius6D0 < radius6Theta ∧
      (radius6Theta - radius6D0) * radius6B / radius6S = radius6Gamma ∧
      0 < radius6Gamma := by
  norm_num [radius6S, radius6Lambda, radius6D, radius6A, radius6B,
    radius6D0, radius6Theta, radius6Gamma]

/-! ## Section 2: Joint Patch-and-Shell Positive-Square Spectral-Gap Reduction on `L²(μ_β)` -/

/-- **Global Positive-Square to Auxiliary Spectral-Gap Reduction for `(J)`**:
Whenever an auxiliary sum of self-adjoint projections `H` on `L²(μ_β)` obeys
`s 𝔼_β[(H f)²] + (D + η A) 𝔼_β[f · H f] ≥ θ B 𝔼_β[f · H f]` (`(D + η A) / B < θ`),
every observable `f` satisfies `𝔼_β[(H f)²] ≥ γ 𝔼_β[f · H f]` with `γ = ((θ - d₀) B) / s > 0`. -/
theorem jointPatchShell_positiveSquare_auxGap_of_globalSum
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {s A B D η θ : ℝ} (hs : 0 < s) (hB : 0 < B)
    (hθ : (D + η * A) / B < θ)
    (H : (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ))
    (hquad : ∀ f : GaugeConfig N L → ℝ, Continuous f →
      θ * B * wilsonExpectation N L β (fun U => f U * H f U) ≤
        s * wilsonExpectation N L β (fun U => (H f U) ^ 2) +
          (D + η * A) * wilsonExpectation N L β (fun U => f U * H f U)) :
    0 < ((θ - (D + η * A) / B) * B) / s ∧
      ∀ f : GaugeConfig N L → ℝ, Continuous f →
        (((θ - (D + η * A) / B) * B) / s) *
            wilsonExpectation N L β (fun U => f U * H f U) ≤
          wilsonExpectation N L β (fun U => (H f U) ^ 2) := by
  have hnum_pos : 0 < (θ - (D + η * A) / B) * B :=
    mul_pos (sub_pos.mpr hθ) hB
  refine ⟨div_pos hnum_pos hs, fun f hf => ?_⟩
  have hBne : B ≠ 0 := ne_of_gt hB
  have hsimpl : (θ - (D + η * A) / B) * B = θ * B - (D + η * A) := by
    field_simp [hBne]
  have hq := hquad f hf
  rw [hsimpl, div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith only [hq]

/-! ## Section 3: Arbitrary-Order Overlapping-Projector Detectability Lemma & Two-Collar
Contraction (`⟹ HasCenteredGaugeInvariantSlabCovarianceDecay`) -/

/-- A finite family of continuous, linear, constant-preserving, `L²(μ_β)`-self-adjoint idempotent
contractions `P_0, …, P_{m-1}` on `GaugeConfig N L → ℝ` (abstracting exact overlapping 4D block
conditional Gibbs expectations `𝔼_β[· | U_{B_i^c}]`). -/
structure WilsonOverlappingProjectorFamily
    (N : ℕ) (L : Fin 4 → ℕ) [∀ α, NeZero (L α)] (β : ℝ) (m : ℕ) where
  P : Fin m → (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ)
  cont : ∀ (i : Fin m) {f : GaugeConfig N L → ℝ}, Continuous f → Continuous (P i f)
  map_sub : ∀ (i : Fin m) {f g : GaugeConfig N L → ℝ}, Continuous f → Continuous g →
    P i (fun U => f U - g U) = fun U => P i f U - P i g U
  map_const : ∀ (i : Fin m) (c : ℝ), P i (fun _ => c) = fun _ => c
  idem : ∀ (i : Fin m) {f : GaugeConfig N L → ℝ}, Continuous f → P i (P i f) = P i f
  symm : ∀ (i : Fin m) {f g : GaugeConfig N L → ℝ}, Continuous f → Continuous g →
    wilsonExpectation N L β (fun U => P i f U * g U) =
      wilsonExpectation N L β (fun U => f U * P i g U)

/-- Residual orthogonal projection `Q_i f = f - P_i f`. -/
def WilsonOverlappingProjectorFamily.Q
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m) (i : Fin m)
    (f : GaugeConfig N L → ℝ) : GaugeConfig N L → ℝ :=
  fun U => f U - fam.P i f U

/-- Auxiliary sum of positive orthogonal projections `H f = ∑_{i : Fin m} Q_i f`. -/
def WilsonOverlappingProjectorFamily.H
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m)
    (f : GaugeConfig N L → ℝ) : GaugeConfig N L → ℝ :=
  fun U => ∑ i : Fin m, fam.Q i f U

/-- Prefix product `f_k = P_{k-1} ⋯ P_0 f` (`0 ≤ k ≤ m`) along the ordered sweep `0, 1, …, m - 1`. -/
def WilsonOverlappingProjectorFamily.prefixSweep
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m) :
    (k : ℕ) → (hk : k ≤ m) → (GaugeConfig N L → ℝ) → (GaugeConfig N L → ℝ)
  | 0, _, f => f
  | k + 1, hk, f =>
      fam.P ⟨k, Nat.lt_of_succ_le hk⟩ (fam.prefixSweep k (Nat.le_of_succ_le hk) f)

theorem WilsonOverlappingProjectorFamily.continuous_Q
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m) (i : Fin m)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (fam.Q i f) :=
  hf.sub (fam.cont i hf)

theorem WilsonOverlappingProjectorFamily.Q_sub
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m) (i : Fin m)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    fam.Q i (fun U => f U - g U) = fun U => fam.Q i f U - fam.Q i g U := by
  unfold Q
  rw [fam.map_sub i hf hg]
  funext U; ring

theorem WilsonOverlappingProjectorFamily.expectation_P
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m) (i : Fin m)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β (fam.P i f) = wilsonExpectation N L β f := by
  have h1 : wilsonExpectation N L β (fam.P i f) =
      wilsonExpectation N L β (fun U => fam.P i f U * (1 : ℝ)) := by
    congr 1; funext _; ring
  rw [h1, fam.symm i hf continuous_const, fam.map_const i 1]
  congr 1; funext _; ring

theorem WilsonOverlappingProjectorFamily.continuous_prefixSweep
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m) :
    ∀ (k : ℕ) (hk : k ≤ m) {f : GaugeConfig N L → ℝ},
      Continuous f → Continuous (fam.prefixSweep k hk f)
  | 0, _, _, hf => hf
  | k + 1, hk, _, hf =>
      fam.cont ⟨k, Nat.lt_of_succ_le hk⟩
        (fam.continuous_prefixSweep k (Nat.le_of_succ_le hk) hf)

theorem WilsonOverlappingProjectorFamily.expectation_prefixSweep
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m) :
    ∀ (k : ℕ) (hk : k ≤ m) {f : GaugeConfig N L → ℝ},
      Continuous f →
      wilsonExpectation N L β (fam.prefixSweep k hk f) = wilsonExpectation N L β f
  | 0, _, _, _ => rfl
  | k + 1, hk, _, hf => by
      dsimp only [prefixSweep]
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      rw [fam.expectation_P ⟨k, Nat.lt_of_succ_le hk⟩ (fam.continuous_prefixSweep k hk_le hf),
        fam.expectation_prefixSweep k hk_le hf]

/-- Single-step `L²(μ_β)` Pythagorean identity `𝔼_β[f²] = 𝔼_β[(P_i f)²] + 𝔼_β[(Q_i f)²]`. -/
theorem WilsonOverlappingProjectorFamily.pythagoras_step
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m) (i : Fin m)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β (fun U => (f U) ^ 2) =
      wilsonExpectation N L β (fun U => (fam.P i f U) ^ 2) +
        wilsonExpectation N L β (fun U => (fam.Q i f U) ^ 2) := by
  have hPf : Continuous (fam.P i f) := fam.cont i hf
  have hQf : Continuous (fam.Q i f) := fam.continuous_Q i hf
  have horth : wilsonExpectation N L β (fun U => fam.P i f U * fam.Q i f U) = 0 := by
    unfold Q
    have hPP :
        wilsonExpectation N L β (fun U => fam.P i f U * fam.P i f U) =
          wilsonExpectation N L β (fun U => fam.P i f U * f U) := by
      have h1 := fam.symm i hf hPf
      rw [fam.idem i hf] at h1
      rw [h1]
      congr 1; funext U; ring
    have hrew : (fun U => fam.P i f U * (f U - fam.P i f U)) =
        fun U => fam.P i f U * f U + (-1 : ℝ) * (fam.P i f U * fam.P i f U) := by
      funext U; ring
    rw [hrew,
      wilsonExpectation_add_m54 β
        (fun U => fam.P i f U * f U) (fun U => (-1 : ℝ) * (fam.P i f U * fam.P i f U))
        (hPf.mul hf) (continuous_const.mul (hPf.mul hPf)),
      wilsonExpectation_const_mul, hPP]
    ring
  have hexp :
      (fun U : GaugeConfig N L => (f U) ^ 2) =
        fun U => ((fam.P i f U) ^ 2 + (fam.Q i f U) ^ 2) + 2 * (fam.P i f U * fam.Q i f U) := by
    funext U; unfold Q; ring
  rw [hexp,
    wilsonExpectation_add_m54 β
      (fun U => (fam.P i f U) ^ 2 + (fam.Q i f U) ^ 2)
      (fun U => 2 * (fam.P i f U * fam.Q i f U))
      ((hPf.pow 2).add (hQf.pow 2)) (continuous_const.mul (hPf.mul hQf)),
    wilsonExpectation_add_m54 β
      (fun U => (fam.P i f U) ^ 2) (fun U => (fam.Q i f U) ^ 2)
      (hPf.pow 2) (hQf.pow 2),
    wilsonExpectation_const_mul, horth]
  ring

theorem WilsonOverlappingProjectorFamily.normSq_P_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m) (i : Fin m)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β (fun U => (fam.P i f U) ^ 2) ≤
      wilsonExpectation N L β (fun U => (f U) ^ 2) := by
  have hpy := fam.pythagoras_step i hf
  have hQnn : 0 ≤ wilsonExpectation N L β (fun U => (fam.Q i f U) ^ 2) :=
    wilsonExpectation_nonneg_m54 β fun _ => sq_nonneg _
  linarith only [hpy, hQnn]

theorem WilsonOverlappingProjectorFamily.normSq_Q_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m) (i : Fin m)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β (fun U => (fam.Q i f U) ^ 2) ≤
      wilsonExpectation N L β (fun U => (f U) ^ 2) := by
  have hpy := fam.pythagoras_step i hf
  have hPnn : 0 ≤ wilsonExpectation N L β (fun U => (fam.P i f U) ^ 2) :=
    wilsonExpectation_nonneg_m54 β fun _ => sq_nonneg _
  linarith only [hpy, hPnn]

theorem WilsonOverlappingProjectorFamily.inner_H_eq_sum_normSq_Q
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β (fun U => f U * fam.H f U) =
      ∑ i : Fin m, wilsonExpectation N L β (fun U => (fam.Q i f U) ^ 2) := by
  have hfn : (fun U => f U * fam.H f U) = fun U => ∑ i : Fin m, f U * fam.Q i f U := by
    funext U; unfold H; rw [Finset.mul_sum]
  rw [hfn, wilsonExpectation_sum_finset_m54 β Finset.univ
    (fun i U => f U * fam.Q i f U)
    (fun i _ => hf.mul (fam.continuous_Q i hf))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hPf : Continuous (fam.P i f) := fam.cont i hf
  have hQf : Continuous (fam.Q i f) := fam.continuous_Q i hf
  have horth : wilsonExpectation N L β (fun U => fam.P i f U * fam.Q i f U) = 0 := by
    have hpy := fam.pythagoras_step i hf
    have hexp :
        wilsonExpectation N L β (fun U => (f U) ^ 2) =
          (wilsonExpectation N L β (fun U => (fam.P i f U) ^ 2) +
            wilsonExpectation N L β (fun U => (fam.Q i f U) ^ 2)) +
            2 * wilsonExpectation N L β (fun U => fam.P i f U * fam.Q i f U) := by
      have h1 : (fun U => (f U) ^ 2) =
          fun U => ((fam.P i f U) ^ 2 + (fam.Q i f U) ^ 2) + 2 * (fam.P i f U * fam.Q i f U) := by
        funext U; unfold Q; ring
      rw [h1,
        wilsonExpectation_add_m54 β
          (fun U => (fam.P i f U) ^ 2 + (fam.Q i f U) ^ 2)
          (fun U => 2 * (fam.P i f U * fam.Q i f U))
          ((hPf.pow 2).add (hQf.pow 2)) (continuous_const.mul (hPf.mul hQf)),
        wilsonExpectation_add_m54 β
          (fun U => (fam.P i f U) ^ 2) (fun U => (fam.Q i f U) ^ 2)
          (hPf.pow 2) (hQf.pow 2),
        wilsonExpectation_const_mul]
    linarith only [hpy, hexp]
  have h2 : (fun U => f U * fam.Q i f U) =
      fun U => (fam.Q i f U) ^ 2 + fam.P i f U * fam.Q i f U := by
    funext U; unfold Q; ring
  rw [h2,
    wilsonExpectation_add_m54 β
      (fun U => (fam.Q i f U) ^ 2) (fun U => fam.P i f U * fam.Q i f U)
      (hQf.pow 2) (hPf.mul hQf),
    horth, add_zero]

/-- **Exact Orthogonal Telescoping Identity Along an Ordered Projector Sweep**:
`𝔼_β[f²] - 𝔼_β[(f_k)²] = ∑_{t < k} 𝔼_β[(Q_t f_t)²]`. -/
theorem orderedProjectorSweep_telescoping_normSq
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m)
    (k : ℕ) (hk : k ≤ m) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β (fun U => (f U) ^ 2) -
        wilsonExpectation N L β (fun U => (fam.prefixSweep k hk f U) ^ 2) =
      ∑ t : Fin k,
        wilsonExpectation N L β
          (fun U =>
            (fam.Q ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩
              (fam.prefixSweep t.val (le_trans (le_of_lt t.isLt) hk) f) U) ^ 2) := by
  induction k with
  | zero =>
      simp [WilsonOverlappingProjectorFamily.prefixSweep]
  | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have hfk : Continuous (fam.prefixSweep k hk_le f) :=
        fam.continuous_prefixSweep k hk_le hf
      have hpy := fam.pythagoras_step ⟨k, Nat.lt_of_succ_le hk⟩ hfk
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      dsimp only [WilsonOverlappingProjectorFamily.prefixSweep]
      have hih := ih hk_le
      linarith only [hih, hpy]

private theorem l2Norm_sub_le_m54
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {u v : GaugeConfig N L → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Real.sqrt (wilsonExpectation N L β (fun U => (u U - v U) ^ 2)) ≤
      Real.sqrt (wilsonExpectation N L β (fun U => (u U) ^ 2)) +
        Real.sqrt (wilsonExpectation N L β (fun U => (v U) ^ 2)) := by
  have hunn : 0 ≤ wilsonExpectation N L β (fun U => (u U) ^ 2) :=
    wilsonExpectation_nonneg_m54 β fun _ => sq_nonneg _
  have hvnn : 0 ≤ wilsonExpectation N L β (fun U => (v U) ^ 2) :=
    wilsonExpectation_nonneg_m54 β fun _ => sq_nonneg _
  have hsum_nn : 0 ≤ Real.sqrt (wilsonExpectation N L β (fun U => (u U) ^ 2)) +
      Real.sqrt (wilsonExpectation N L β (fun U => (v U) ^ 2)) := by positivity
  rw [← Real.sqrt_sq hsum_nn]
  refine Real.sqrt_le_sqrt ?_
  have hcs := wilsonExpectation_mul_sq_le_m54 β hu hv
  have habs_le :
      |wilsonExpectation N L β (fun U => u U * v U)| ≤
        Real.sqrt (wilsonExpectation N L β (fun U => (u U) ^ 2)) *
          Real.sqrt (wilsonExpectation N L β (fun U => (v U) ^ 2)) := by
    have h1 := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_mul hunn] at h1
    simpa [Real.sqrt_sq_eq_abs] using h1
  have hneg_le :
      -(wilsonExpectation N L β (fun U => u U * v U)) ≤
        Real.sqrt (wilsonExpectation N L β (fun U => (u U) ^ 2)) *
          Real.sqrt (wilsonExpectation N L β (fun U => (v U) ^ 2)) :=
    le_trans (neg_le_abs _) habs_le
  have hexp :
      wilsonExpectation N L β (fun U => (u U - v U) ^ 2) =
        wilsonExpectation N L β (fun U => (u U) ^ 2) +
          wilsonExpectation N L β (fun U => (v U) ^ 2) +
          (-2 : ℝ) * wilsonExpectation N L β (fun U => u U * v U) := by
    have hfn : (fun U => (u U - v U) ^ 2) =
        fun U => ((u U) ^ 2 + (v U) ^ 2) + (-2 : ℝ) * (u U * v U) := by funext U; ring
    rw [hfn,
      wilsonExpectation_add_m54 β
        (fun U => (u U) ^ 2 + (v U) ^ 2) (fun U => (-2 : ℝ) * (u U * v U))
        ((hu.pow 2).add (hv.pow 2)) (continuous_const.mul (hu.mul hv)),
      wilsonExpectation_add_m54 β
        (fun U => (u U) ^ 2) (fun U => (v U) ^ 2) (hu.pow 2) (hv.pow 2),
      wilsonExpectation_const_mul]
  nlinarith [Real.sq_sqrt hunn, Real.sq_sqrt hvnn, hexp, hneg_le]

/-- **Anshu–Arad–Vidick Arbitrary-Order Overlapping-Projector Detectability Bound**:
Suppose `conflict i t : Bool` marks pairs `(i, t)` with `i < t` where `P_t` fails to commute with
`Q_i`, and both forward conflict out-degree `|{t | conflict i t}| ≤ Δ` and backward conflict
in-degree `|{i | conflict i t}| ≤ Δ` hold. Then for every continuous observable `f`,
`𝔼_β[T f · H (T f)] = ∑_i 𝔼_β[(Q_i (T f))²] ≤ Δ² · (𝔼_β[f²] - 𝔼_β[(T f)²])`. -/
theorem orderedProjectorSweep_detectability_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m)
    (conflict : Fin m → Fin m → Bool) (Δ : ℕ)
    (hcomm : ∀ (i t : Fin m), i.val < t.val → conflict i t = false →
      ∀ {g : GaugeConfig N L → ℝ}, Continuous g →
        fam.Q i (fam.P t g) = fam.P t (fam.Q i g))
    (hout : ∀ i : Fin m, (Finset.univ.filter (fun t : Fin m => conflict i t)).card ≤ Δ)
    (hin : ∀ t : Fin m, (Finset.univ.filter (fun i : Fin m => conflict i t)).card ≤ Δ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    wilsonExpectation N L β
        (fun U => fam.prefixSweep m (le_refl m) f U * fam.H (fam.prefixSweep m (le_refl m) f) U) ≤
      (Δ : ℝ) ^ 2 *
        (wilsonExpectation N L β (fun U => (f U) ^ 2) -
          wilsonExpectation N L β (fun U => (fam.prefixSweep m (le_refl m) f U) ^ 2)) := by
  rw [fam.inner_H_eq_sum_normSq_Q (fam.continuous_prefixSweep m (le_refl m) hf)]
  let rSq (t : Fin m) : ℝ :=
    wilsonExpectation N L β
      (fun U => (fam.Q t (fam.prefixSweep t.val (le_of_lt t.isLt) f) U) ^ 2)
  let rNorm (t : Fin m) : ℝ := Real.sqrt (rSq t)
  have hprop :
      ∀ (i : Fin m) (k : ℕ) (hk : k ≤ m), i.val < k →
        Real.sqrt (wilsonExpectation N L β (fun U => (fam.Q i (fam.prefixSweep k hk f) U) ^ 2)) ≤
          ∑ t ∈ Finset.univ.filter (fun t : Fin m => decide (t.val < k) && conflict i t),
            rNorm t := by
    intro i k
    induction k with
    | zero =>
        intro _ hlt; omega
    | succ k ih =>
        intro hk hlt
        have hk_le : k ≤ m := Nat.le_of_succ_le hk
        by_cases hik : i.val = k
        · have hfi : Continuous (fam.prefixSweep k hk_le f) :=
            fam.continuous_prefixSweep k hk_le hf
          have hi_eq : (⟨k, Nat.lt_of_succ_le hk⟩ : Fin m) = i := Fin.ext hik.symm
          have hzero : fam.Q i (fam.prefixSweep (k + 1) hk f) = fun _ => 0 := by
            funext U
            dsimp only [WilsonOverlappingProjectorFamily.prefixSweep,
              WilsonOverlappingProjectorFamily.Q]
            rw [hi_eq, fam.idem i hfi]
            ring
          have hzero_sq : (fun U => (fam.Q i (fam.prefixSweep (k + 1) hk f) U) ^ 2) =
              fun _ => (0 : ℝ) := by
            funext U; rw [hzero]; norm_num
          rw [hzero_sq, wilsonExpectation_zero_m54, Real.sqrt_zero]
          exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
        · have hik_lt : i.val < k := by omega
          let tk : Fin m := ⟨k, Nat.lt_of_succ_le hk⟩
          have hfk : Continuous (fam.prefixSweep k hk_le f) :=
            fam.continuous_prefixSweep k hk_le hf
          have hih := ih hk_le hik_lt
          cases hcf : conflict i tk with
          | false =>
              have hceq : fam.Q i (fam.prefixSweep (k + 1) hk f) =
                  fam.P tk (fam.Q i (fam.prefixSweep k hk_le f)) := by
                dsimp only [WilsonOverlappingProjectorFamily.prefixSweep]
                exact hcomm i tk hik_lt hcf hfk
              have hle1 :
                  Real.sqrt
                    (wilsonExpectation N L β
                      (fun U => (fam.Q i (fam.prefixSweep (k + 1) hk f) U) ^ 2)) ≤
                  Real.sqrt
                    (wilsonExpectation N L β
                      (fun U => (fam.Q i (fam.prefixSweep k hk_le f) U) ^ 2)) := by
                rw [hceq]
                exact Real.sqrt_le_sqrt (fam.normSq_P_le tk (fam.continuous_Q i hfk))
              have hsub_set :
                  Finset.univ.filter (fun t : Fin m => decide (t.val < k) && conflict i t) ⊆
                    Finset.univ.filter
                      (fun t : Fin m => decide (t.val < k + 1) && conflict i t) := by
                intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
                exact ⟨by omega, ht.2⟩
              exact le_trans (le_trans hle1 hih)
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun _ _ _ => Real.sqrt_nonneg _)
          | true =>
              have hrk_cont : Continuous (fam.Q tk (fam.prefixSweep k hk_le f)) :=
                fam.continuous_Q tk hfk
              have hfk1_eq :
                  fam.prefixSweep (k + 1) hk f =
                    fun U => fam.prefixSweep k hk_le f U -
                      fam.Q tk (fam.prefixSweep k hk_le f) U := by
                funext U
                dsimp only [WilsonOverlappingProjectorFamily.prefixSweep,
                  WilsonOverlappingProjectorFamily.Q]
                ring
              have hQsplit :
                  fam.Q i (fam.prefixSweep (k + 1) hk f) =
                    fun U => fam.Q i (fam.prefixSweep k hk_le f) U -
                      fam.Q i (fam.Q tk (fam.prefixSweep k hk_le f)) U := by
                rw [hfk1_eq]
                exact fam.Q_sub i hfk hrk_cont
              have htri :
                  Real.sqrt
                    (wilsonExpectation N L β
                      (fun U => (fam.Q i (fam.prefixSweep (k + 1) hk f) U) ^ 2)) ≤
                  Real.sqrt
                    (wilsonExpectation N L β
                      (fun U => (fam.Q i (fam.prefixSweep k hk_le f) U) ^ 2)) +
                  Real.sqrt
                    (wilsonExpectation N L β
                      (fun U => (fam.Q i (fam.Q tk (fam.prefixSweep k hk_le f)) U) ^ 2)) := by
                rw [hQsplit]
                exact l2Norm_sub_le_m54 β (fam.continuous_Q i hfk) (fam.continuous_Q i hrk_cont)
              have hQcontr :
                  Real.sqrt
                    (wilsonExpectation N L β
                      (fun U => (fam.Q i (fam.Q tk (fam.prefixSweep k hk_le f)) U) ^ 2)) ≤
                  rNorm tk :=
                Real.sqrt_le_sqrt (fam.normSq_Q_le i hrk_cont)
              have hset_eq :
                  Finset.univ.filter (fun t : Fin m => decide (t.val < k + 1) && conflict i t) =
                    insert tk
                      (Finset.univ.filter (fun t : Fin m => decide (t.val < k) && conflict i t)) := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Bool.and_eq_true, decide_eq_true_eq]
                constructor
                · intro ⟨hlt1, hct⟩
                  by_cases htk : t.val = k
                  · left; exact Fin.ext htk
                  · right; exact ⟨by omega, hct⟩
                · rintro (rfl | ⟨hltk, hct⟩)
                  · exact ⟨Nat.lt_succ_self k, hcf⟩
                  · exact ⟨Nat.lt_succ_of_lt hltk, hct⟩
              have hnot_mem :
                  tk ∉ Finset.univ.filter (fun t : Fin m => decide (t.val < k) && conflict i t) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Bool.and_eq_true, decide_eq_true_eq, tk]
                omega
              rw [hset_eq, Finset.sum_insert hnot_mem]
              linarith only [htri, hih, hQcontr]
  -- Step 2: Square and sum over `i : Fin m`, applying Cauchy–Schwarz and out/in-degree bounds `≤ Δ`
  have hterm :
      ∀ i : Fin m,
        wilsonExpectation N L β (fun U => (fam.Q i (fam.prefixSweep m (le_refl m) f) U) ^ 2) ≤
          (Δ : ℝ) * ∑ t ∈ Finset.univ.filter (fun t : Fin m => conflict i t), rSq t := by
    intro i
    have hnn_lhs : 0 ≤ wilsonExpectation N L β
        (fun U => (fam.Q i (fam.prefixSweep m (le_refl m) f) U) ^ 2) :=
      wilsonExpectation_nonneg_m54 β fun _ => sq_nonneg _
    have hpi := hprop i m (le_refl m) i.isLt
    have hfilt_eq :
        Finset.univ.filter (fun t : Fin m => decide (t.val < m) && conflict i t) =
          Finset.univ.filter (fun t : Fin m => conflict i t) := by
      ext t
      simp
    rw [hfilt_eq] at hpi
    have hsq1 :
        wilsonExpectation N L β (fun U => (fam.Q i (fam.prefixSweep m (le_refl m) f) U) ^ 2) ≤
          (∑ t ∈ Finset.univ.filter (fun t : Fin m => conflict i t), rNorm t) ^ 2 := by
      rw [← Real.sq_sqrt hnn_lhs]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hpi 2
    have hcs_sum := sq_sum_finset_le_card_mul_sum_sq_m54
      (Finset.univ.filter (fun t : Fin m => conflict i t)) rNorm
    have hrNorm_sq : ∀ t : Fin m, (rNorm t) ^ 2 = rSq t := fun t =>
      Real.sq_sqrt (wilsonExpectation_nonneg_m54 β fun _ => sq_nonneg _)
    simp_rw [hrNorm_sq] at hcs_sum
    have hcard_le :
        ((Finset.univ.filter (fun t : Fin m => conflict i t)).card : ℝ) ≤ (Δ : ℝ) := by
      exact_mod_cast hout i
    have hsum_rSq_nn : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin m => conflict i t), rSq t :=
      Finset.sum_nonneg fun t _ => wilsonExpectation_nonneg_m54 β fun _ => sq_nonneg _
    exact le_trans hsq1 (le_trans hcs_sum (mul_le_mul_of_nonneg_right hcard_le hsum_rSq_nn))
  calc
    (∑ i : Fin m,
      wilsonExpectation N L β (fun U => (fam.Q i (fam.prefixSweep m (le_refl m) f) U) ^ 2))
        ≤ ∑ i : Fin m,
            ((Δ : ℝ) * ∑ t ∈ Finset.univ.filter (fun t : Fin m => conflict i t), rSq t) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = (Δ : ℝ) * ∑ i : Fin m, ∑ t ∈ Finset.univ.filter (fun t : Fin m => conflict i t), rSq t := by
      rw [← Finset.mul_sum]
    _ = (Δ : ℝ) * ∑ t : Fin m,
          ((Finset.univ.filter (fun i : Fin m => conflict i t)).card : ℝ) * rSq t := by
      congr 1
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [Finset.sum_ite, nsmul_eq_mul]
    _ ≤ (Δ : ℝ) * ∑ t : Fin m, (Δ : ℝ) * rSq t := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (Nat.cast_nonneg Δ)
      have hcin : ((Finset.univ.filter (fun i : Fin m => conflict i t)).card : ℝ) ≤ (Δ : ℝ) := by
        exact_mod_cast hin t
      exact mul_le_mul_of_nonneg_right hcin (wilsonExpectation_nonneg_m54 β fun _ => sq_nonneg _)
    _ = (Δ : ℝ) ^ 2 * ∑ t : Fin m, rSq t := by
      rw [← Finset.mul_sum]; ring
    _ = (Δ : ℝ) ^ 2 *
          (wilsonExpectation N L β (fun U => (f U) ^ 2) -
            wilsonExpectation N L β (fun U => (fam.prefixSweep m (le_refl m) f U) ^ 2)) := by
      rw [orderedProjectorSweep_telescoping_normSq fam m (le_refl m) hf]

/-- Prefix fixpoint lemma: if `P_t h = h` for all `t < m₁`, then `prefixSweep m₁ h = h`. -/
private theorem prefixSweep_eq_of_fix_lt
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m)
    {h : GaugeConfig N L → ℝ}
    (k : ℕ) (hk : k ≤ m)
    (hfix : ∀ t : Fin m, t.val < k → fam.P t h = h) :
    fam.prefixSweep k hk h = h := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      dsimp only [WilsonOverlappingProjectorFamily.prefixSweep]
      rw [ih hk_le (fun t ht => hfix t (Nat.lt_succ_of_lt ht)),
        hfix ⟨k, Nat.lt_of_succ_le hk⟩ (Nat.lt_succ_self k)]

/-- Suffix adjoint preservation lemma: if `P_t g = g` for all `m₁ ≤ t < k`, then
`𝔼_β[g · prefixSweep k f] = 𝔼_β[g · prefixSweep m₁ f]`. -/
private theorem expectation_mul_prefixSweep_eq_of_fix_ge
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} {m : ℕ}
    (fam : WilsonOverlappingProjectorFamily N L β m)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g)
    (m₁ k : ℕ) (hm₁k : m₁ ≤ k) (hk : k ≤ m)
    (hfix : ∀ t : Fin m, m₁ ≤ t.val → t.val < k → fam.P t g = g) :
    wilsonExpectation N L β (fun U => g U * fam.prefixSweep k hk f U) =
      wilsonExpectation N L β (fun U => g U * fam.prefixSweep m₁ (le_trans hm₁k hk) f U) := by
  induction k with
  | zero =>
      have hm0 : m₁ = 0 := by omega
      subst hm0; rfl
  | succ k ih =>
      by_cases hmk : m₁ = k + 1
      · subst hmk; rfl
      · have hm_le_k : m₁ ≤ k := by omega
        have hk_le : k ≤ m := Nat.le_of_succ_le hk
        let tk : Fin m := ⟨k, Nat.lt_of_succ_le hk⟩
        have hfk : Continuous (fam.prefixSweep k hk_le f) :=
          fam.continuous_prefixSweep k hk_le hf
        have hstep :
            wilsonExpectation N L β (fun U => g U * fam.prefixSweep (k + 1) hk f U) =
              wilsonExpectation N L β (fun U => g U * fam.prefixSweep k hk_le f U) := by
          dsimp only [WilsonOverlappingProjectorFamily.prefixSweep]
          have hcomm_mul :
              (fun U => g U * fam.P tk (fam.prefixSweep k hk_le f) U) =
                fun U => fam.P tk (fam.prefixSweep k hk_le f) U * g U := by
            funext U; ring
          rw [hcomm_mul, fam.symm tk hfk hg, hfix tk hm_le_k (Nat.lt_succ_self k)]
          congr 1; funext U; ring
        rw [hstep]
        exact ih hm_le_k hk_le fun t hge hlt => hfix t hge (Nat.lt_succ_of_lt hlt)

/-- **Two-Collar Spatial-Boundary Covariance Contraction from Arbitrary-Order Overlapping-Projector
Detectability**:
If `fam` splits at `m₁ ≤ m` into projections fixing collar-`k₁` observables (`t < m₁`, blocks
disjoint from collar `k₁`) followed by projections fixing collar-`k₂` observables (`m₁ ≤ t`, blocks
disjoint from collar `k₂`), has conflict out/in-degree `≤ Δ`, and satisfies the mean-zero spectral
gap `γ 𝔼_β[u²] ≤ 𝔼_β[u · H u]` (`γ > 0`), then
`HasSpatialBoundarySliceCovarianceDecay N L M k₁ k₂ β (1 / √(1 + γ / Δ²))`. -/
theorem hasSpatialBoundarySliceCovarianceDecay_of_overlappingProjectorDetectability
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (M k₁ k₂ : ℕ) (β : ℝ) {m m₁ Δ : ℕ} (hm₁ : m₁ ≤ m) (hΔ : 1 ≤ Δ)
    {γ : ℝ} (hγ : 0 < γ)
    (fam : WilsonOverlappingProjectorFamily N L β m)
    (conflict : Fin m → Fin m → Bool)
    (hcomm : ∀ (i t : Fin m), i.val < t.val → conflict i t = false →
      ∀ {g : GaugeConfig N L → ℝ}, Continuous g →
        fam.Q i (fam.P t g) = fam.P t (fam.Q i g))
    (hout : ∀ i : Fin m, (Finset.univ.filter (fun t : Fin m => conflict i t)).card ≤ Δ)
    (hin : ∀ t : Fin m, (Finset.univ.filter (fun i : Fin m => conflict i t)).card ≤ Δ)
    (hgap : ∀ u : GaugeConfig N L → ℝ, Continuous u → wilsonExpectation N L β u = 0 →
      γ * wilsonExpectation N L β (fun U => (u U) ^ 2) ≤
        wilsonExpectation N L β (fun U => u U * fam.H u U))
    (hfix₁ : ∀ (t : Fin m), t.val < m₁ →
      ∀ {h : GaugeConfig N L → ℝ}, Continuous h →
        (∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k₁ e → U₁ e = U₂ e) → h U₁ = h U₂) →
        fam.P t h = h)
    (hfix₂ : ∀ (t : Fin m), m₁ ≤ t.val →
      ∀ {g : GaugeConfig N L → ℝ}, Continuous g →
        (∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k₂ e → U₁ e = U₂ e) → g U₁ = g U₂) →
        fam.P t g = g) :
    HasSpatialBoundarySliceCovarianceDecay N L M k₁ k₂ β
      (1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))) := by
  intro h g hh hg _ _ hh_bd hg_bd
  let μh : ℝ := wilsonExpectation N L β h
  let μg : ℝ := wilsonExpectation N L β g
  let h₀ : GaugeConfig N L → ℝ := fun U => h U - μh
  let g₀ : GaugeConfig N L → ℝ := fun U => g U - μg
  have hh₀_cont : Continuous h₀ := hh.sub continuous_const
  have hg₀_cont : Continuous g₀ := hg.sub continuous_const
  have hh₀_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k₁ e → U₁ e = U₂ e) → h₀ U₁ = h₀ U₂ :=
    fun U₁ U₂ heq => by dsimp only [h₀]; rw [hh_bd U₁ U₂ heq]
  have hg₀_bd : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsFoldedBoundarySpatialLink M k₂ e → U₁ e = U₂ e) → g₀ U₁ = g₀ U₂ :=
    fun U₁ U₂ heq => by dsimp only [g₀]; rw [hg_bd U₁ U₂ heq]
  have hh₀_mean : wilsonExpectation N L β h₀ = 0 := by
    have h1 : h₀ = fun U => h U + (-μh) := by funext _; dsimp [h₀]; ring
    rw [h1, wilsonExpectation_add_m54 β h (fun _ => -μh) hh continuous_const,
      wilsonExpectation_const]
    dsimp [μh]; ring
  let Th₀ : GaugeConfig N L → ℝ := fam.prefixSweep m (le_refl m) h₀
  have hTh₀_cont : Continuous Th₀ := fam.continuous_prefixSweep m (le_refl m) hh₀_cont
  have hTh₀_mean : wilsonExpectation N L β Th₀ = 0 := by
    rw [fam.expectation_prefixSweep m (le_refl m) hh₀_cont, hh₀_mean]
  -- Exact covariance preservation `Cov_β(h, g) = 𝔼_β[g₀ · Th₀]`
  have hcov_eq : wilsonCovariance N L β h g = wilsonExpectation N L β (fun U => g₀ U * Th₀ U) := by
    have hpre : fam.prefixSweep m₁ hm₁ h₀ = h₀ :=
      prefixSweep_eq_of_fix_lt fam m₁ hm₁ fun t ht => hfix₁ t ht hh₀_cont hh₀_bd
    have hsuf : wilsonExpectation N L β (fun U => g₀ U * Th₀ U) =
        wilsonExpectation N L β (fun U => g₀ U * fam.prefixSweep m₁ hm₁ h₀ U) :=
      expectation_mul_prefixSweep_eq_of_fix_ge fam hh₀_cont hg₀_cont m₁ m hm₁ (le_refl m)
        fun t hge _ => hfix₂ t hge hg₀_cont hg₀_bd
    rw [hsuf, hpre]
    unfold wilsonCovariance
    congr 1; funext U; dsimp [h₀, g₀, μh, μg]; ring
  -- Combine spectral gap on `Th₀` with Anshu–Arad–Vidick detectability bound
  have hgap_T := hgap Th₀ hTh₀_cont hTh₀_mean
  have hdet_T := orderedProjectorSweep_detectability_le fam conflict Δ hcomm hout hin hh₀_cont
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) ^ 2 := by
    have : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    positivity
  have hdenom_pos : 0 < 1 + γ / ((Δ : ℝ) ^ 2) := by positivity
  have hTh_le :
      wilsonExpectation N L β (fun U => (Th₀ U) ^ 2) ≤
        (1 / (1 + γ / ((Δ : ℝ) ^ 2))) * wilsonExpectation N L β (fun U => (h₀ U) ^ 2) := by
    have hcomb : (1 + γ / ((Δ : ℝ) ^ 2)) * wilsonExpectation N L β (fun U => (Th₀ U) ^ 2) ≤
        wilsonExpectation N L β (fun U => (h₀ U) ^ 2) := by
      have hmul : ((Δ : ℝ) ^ 2 + γ) * wilsonExpectation N L β (fun U => (Th₀ U) ^ 2) ≤
          (Δ : ℝ) ^ 2 * wilsonExpectation N L β (fun U => (h₀ U) ^ 2) := by
        dsimp only [Th₀] at hgap_T ⊢
        linarith only [hgap_T, hdet_T]
      have hdiv : 1 + γ / ((Δ : ℝ) ^ 2) = ((Δ : ℝ) ^ 2 + γ) / ((Δ : ℝ) ^ 2) := by
        field_simp [ne_of_gt hΔ_pos]
      rw [hdiv, div_mul_eq_mul_div, div_le_iff₀ hΔ_pos]
      linarith only [hmul]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hdenom_pos]
    linarith only [hcomb]
  -- Apply Cauchy–Schwarz `𝔼_β[g₀ · Th₀]² ≤ 𝔼_β[g₀²] · 𝔼_β[Th₀²]`
  have hcs := wilsonExpectation_mul_sq_le_m54 β hg₀_cont hTh₀_cont
  have hVg_nn : 0 ≤ wilsonExpectation N L β (fun U => (g₀ U) ^ 2) :=
    wilsonExpectation_nonneg_m54 β fun _ => sq_nonneg _
  have hq_sq :
      (1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))) ^ 2 = 1 / (1 + γ / ((Δ : ℝ) ^ 2)) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hdenom_pos)]
  rw [hcov_eq, hq_sq]
  have hvar_h : wilsonVariance N L β h = wilsonExpectation N L β (fun U => (h₀ U) ^ 2) := rfl
  have hvar_g : wilsonVariance N L β g = wilsonExpectation N L β (fun U => (g₀ U) ^ 2) := rfl
  rw [hvar_h, hvar_g]
  calc
    (wilsonExpectation N L β (fun U => g₀ U * Th₀ U)) ^ 2
        ≤ wilsonExpectation N L β (fun U => (g₀ U) ^ 2) *
            wilsonExpectation N L β (fun U => (Th₀ U) ^ 2) := hcs
    _ ≤ wilsonExpectation N L β (fun U => (g₀ U) ^ 2) *
          ((1 / (1 + γ / ((Δ : ℝ) ^ 2))) * wilsonExpectation N L β (fun U => (h₀ U) ^ 2)) :=
      mul_le_mul_of_nonneg_left hTh_le hVg_nn
    _ = 1 / (1 + γ / ((Δ : ℝ) ^ 2)) *
          wilsonExpectation N L β (fun U => (h₀ U) ^ 2) *
          wilsonExpectation N L β (fun U => (g₀ U) ^ 2) := by ring

/-- **Upgrade of Overlapping-Projector Detectability Across All Collar Steps `s` to Full 4D Bulk
`HasCenteredGaugeInvariantSlabCovarianceDecay`** (`2 ≤ ℓ`, `L 0 = 2 * M`). -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_of_overlappingProjectorDetectability
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M ℓ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ) (β : ℝ)
    {Δ : ℕ} (_hΔ : 1 ≤ Δ) {γ : ℝ} (_hγ : 0 < γ)
    (hstep : ∀ s : ℕ, (s + 1) * ℓ ≤ M →
      HasSpatialBoundarySliceCovarianceDecay N L M (s * ℓ) ((s + 1) * ℓ) β
        (1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2)))) :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β
      (1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))) :=
  hasCenteredGaugeInvariantSlabCovarianceDecay_of_spatialBoundarySlices heven hℓ β _ hstep

/-! ## Section 4: Renormalization-Free (`Z ≡ 1`) Bounded Positive-Window Log-Convexity & End-to-End
Two-Scale Continuum OS Mass-Gap Theorem -/

/-- Upper bound `osCorrelator N L β F τ ≤ wilsonVariance N L β F` for every continuous observable
`F` and Euclidean time shift `τ`. -/
theorem osCorrelator_le_wilsonVariance
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) (τ : ℕ) :
    osCorrelator N L β F τ ≤ wilsonVariance N L β F := by
  let μF : ℝ := wilsonExpectation N L β F
  let Ft : GaugeConfig N L → ℝ := fun U => F (siteReflectConfig U) - μF
  let Gt : GaugeConfig N L → ℝ := fun U => F (timeShiftConfig (τ : ZMod (L 0)) U) - μF
  have hFt_c : Continuous Ft := (hF.comp continuous_siteReflectConfig).sub continuous_const
  have hGt_c : Continuous Gt := (hF.comp (continuous_timeShiftConfig _)).sub continuous_const
  have hcs := wilsonExpectation_mul_sq_le_m54 β hFt_c hGt_c
  have hcorr : osCorrelator N L β F τ = wilsonExpectation N L β (fun U => Ft U * Gt U) := by
    unfold osCorrelator osCrossCorrelator wilsonCovariance
    rw [wilsonExpectation_siteReflectConfig β F, wilsonExpectation_timeShiftConfig β _ F]
  have hv1 : wilsonExpectation N L β (fun U => (Ft U) ^ 2) = wilsonVariance N L β F := by
    have h := wilsonVariance_siteReflectConfig β F
    unfold wilsonVariance at h
    rwa [wilsonExpectation_siteReflectConfig β F] at h
  have hv2 : wilsonExpectation N L β (fun U => (Gt U) ^ 2) = wilsonVariance N L β F := by
    have h := wilsonVariance_timeShiftConfig β (τ : ZMod (L 0)) F
    unfold wilsonVariance at h
    rwa [wilsonExpectation_timeShiftConfig β _ F] at h
  rw [← hcorr, hv1, hv2, ← sq] at hcs
  have hvar_nn : 0 ≤ wilsonVariance N L β F :=
    wilsonExpectation_nonneg_m54 β fun _ => sq_nonneg _
  have h1 := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hvar_nn] at h1
  exact le_trans (le_abs_self _) (by simpa [Real.sqrt_sq_eq_abs] using h1)

/-- **Renormalization-Free (`Z ≡ 1`) `2 × 2` OS Hankel Lower & Upper Sandwich for Unit-Variance
Box-Flow Rank Witnesses `(U)`**:
If `F` is a `2 m`-window positive observable (`IsMultiTimePosWindowObservable (2 * m) F`) with
`wilsonVariance N L β F ≤ 1`, `3 * m ≤ M` (`1 ≤ m`), and `c₀ ≤ osCorrelator N L β F m` (`0 < c₀`),
then `c₀² ≤ osCorrelator N L β F 0 ≤ 1`. -/
theorem osCorrelator_zero_ge_sq_of_variance_le_one
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M m : ℕ}
    (heven : L 0 = 2 * M) (hm1 : 1 ≤ m) (hmM : 3 * m ≤ M)
    {β c₀ : ℝ} (hβ : 0 ≤ β) (hc₀ : 0 < c₀)
    {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable (2 * m) F)
    (hvar : wilsonVariance N L β F ≤ 1)
    (hU : c₀ ≤ osCorrelator N L β F m) :
    c₀ ^ 2 ≤ osCorrelator N L β F 0 ∧ osCorrelator N L β F 0 ≤ 1 := by
  have hM2 : 2 ≤ M := by omega
  have h0_le : osCorrelator N L β F 0 ≤ 1 :=
    le_trans (osCorrelator_le_wilsonVariance β hF.continuous 0) hvar
  have h2m_le : osCorrelator N L β F (2 * m) ≤ 1 :=
    le_trans (osCorrelator_le_wilsonVariance β hF.continuous (2 * m)) hvar
  have h0_nn : 0 ≤ osCorrelator N L β F 0 :=
    osCorrelator_nonneg heven hM2 hβ hF (by omega) (by omega)
  -- `2 × 2` sampled OS Hankel matrix at `τs = ![0, m]` gives `(C m)² ≤ C 0 * C (2 m)`!
  have hquad : ∀ x y : ℝ,
      0 ≤ x ^ 2 * osCorrelator N L β F 0 +
        2 * x * y * osCorrelator N L β F m +
        y ^ 2 * osCorrelator N L β F (2 * m) := by
    intro x y
    let τs : Fin 2 → ℕ := ![0, m]
    let cs : Fin 2 → ℂ := ![(x : ℂ), (y : ℂ)]
    have hre := (osCorrelator_hankel_sampled_complex_nonneg heven β hF τs
      (fun j => by fin_cases j <;> (dsimp [τs]; omega)) cs).2
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hre
    simp only [τs, cs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal, zero_add] at hre
    have hmm : m + m = 2 * m := by omega
    rw [hmm] at hre
    exact (by convert hre using 1; simp [Complex.add_re, Complex.mul_re]; ring)
  have hdet : (osCorrelator N L β F m) ^ 2 ≤
      osCorrelator N L β F 0 * osCorrelator N L β F (2 * m) := by
    by_cases h0_eq : osCorrelator N L β F 0 = 0
    · have hCm_pos : 0 < osCorrelator N L β F m := lt_of_lt_of_le hc₀ hU
      have hq := hquad (-((osCorrelator N L β F (2 * m) + 1) / (2 * osCorrelator N L β F m))) 1
      rw [h0_eq] at hq
      have hne : osCorrelator N L β F m ≠ 0 := ne_of_gt hCm_pos
      have hlin :
          2 * (-((osCorrelator N L β F (2 * m) + 1) / (2 * osCorrelator N L β F m))) *
            1 * osCorrelator N L β F m = -(osCorrelator N L β F (2 * m) + 1) := by
        field_simp [hne]
      linarith
    · have h0_pos : 0 < osCorrelator N L β F 0 := lt_of_le_of_ne h0_nn (Ne.symm h0_eq)
      have hq := hquad (-(osCorrelator N L β F m)) (osCorrelator N L β F 0)
      have hfac :
          (-(osCorrelator N L β F m)) ^ 2 * osCorrelator N L β F 0 +
            2 * (-(osCorrelator N L β F m)) * osCorrelator N L β F 0 * osCorrelator N L β F m +
            (osCorrelator N L β F 0) ^ 2 * osCorrelator N L β F (2 * m) =
          osCorrelator N L β F 0 *
            (osCorrelator N L β F 0 * osCorrelator N L β F (2 * m) -
              (osCorrelator N L β F m) ^ 2) := by
        ring
      rw [hfac] at hq
      linarith [nonneg_of_mul_nonneg_right hq h0_pos]
  have hc_sq : c₀ ^ 2 ≤ (osCorrelator N L β F m) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hc₀) hU 2
  have hprod_le : osCorrelator N L β F 0 * osCorrelator N L β F (2 * m) ≤
      osCorrelator N L β F 0 := by
    nlinarith [h0_nn, h2m_le]
  exact ⟨le_trans hc_sq (le_trans hdet hprod_le), h0_le⟩

/-- **End-to-End Two-Scale Continuum OS Mass-Gap & Finite-Mass-Ceiling Bridge (`(U)_δ + (J)_{d_blk}`)**:
Suppose along `(Lseq k, βseq k → +∞, mseq k)` with `mseq k · a(βseq k) → δ > 0`:
1. **(Macroscopic Overlapping-Block Detectability `(J)_{d_blk}`)** On all sufficiently large tori at
   physical block width `d_blk > 0`, overlapping-projector detectability with gap `γ > 0` and
   conflict degree `Δ ≥ 1` holds (`q₀ = 1 / √(1 + γ / Δ²) ∈ (0, 1)`), and
2. **(Renormalization-Free Box-Flow Witness `(U)_δ`)** `Fseq k α` is a `2 · mseq k`-window positive
   observable family of variance `≤ 1`, and for some channel `α₀ : ι`,
   `osCorrelator N (Lseq k) (βseq k) (Fseq k α₀) (mseq k) ≥ c₀ > 0` eventually (`0 < c₀ ≤ 1`).

Then with **no counterterm renormalization (`Zseq ≡ 1`)**, there exist a convergent subsequence `φ`,
a continuum multi-channel OS Gram family `Γ`, a non-trivial continuum Hilbert space
`OSQuotientSpace hΓ` (`osChannelClass hΓ α₀ ≠ 0`, `c₀² ≤ Γ α₀ α₀ 0 ≤ 1`, `c₀ ≤ Γ α₀ α₀ 1`), and a
self-adjoint contraction semigroup `osQuotientShift hΓ hbd` obeying **both**:
- uniform exponential mass-gap contraction at physical rate `m_lower = (-ln q₀) / d_blk > 0`, and
- a finite physical mass ceiling `m_upper = (-ln c₀) / δ ≥ 0`
  (`Γ α₀ α₀ 0 * exp(-m_upper * δ) ≤ Γ α₀ α₀ 1`). -/
theorem exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_unitVarWitness
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk γ c₀ : ℝ} {Δ : ℕ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hΔ : 1 ≤ Δ) (hγ : 0 < γ) (hc₀_pos : 0 < c₀) (_hc₀_le1 : c₀ ≤ 1)
    {ι : Type*} [Fintype ι] (α₀ : ι)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hmacro_detect : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k)
          (1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))))
    (Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ)
    (hF : ∀ (k : ℕ) (α : ι), IsMultiTimePosWindowObservable (2 * mseq k) (Fseq k α))
    (hvar_le1 : ∀ᶠ k in atTop, ∀ α : ι,
      wilsonVariance N (Lseq k) (βseq k) (Fseq k α) ≤ 1)
    (hU_witness : ∀ᶠ k in atTop,
      c₀ ≤ osCorrelator N (Lseq k) (βseq k) (Fseq k α₀) (mseq k)) :
    let q₀ : ℝ := 1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))
    ∃ (φ : ℕ → ℕ) (Γ : ι → ι → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ α' γ' : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α' γ' n| ≤ B),
      StrictMono φ ∧
      0 < (-Real.log q₀) / d_blk ∧
      (∀ (α' γ' : ι) (n : ℕ),
        Tendsto
          (fun j =>
            osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
              (Fseq (φ j) α') (Fseq (φ j) γ') (n * mseq (φ j)))
          atTop (nhds (Γ α' γ' n))) ∧
      c₀ ^ 2 ≤ Γ α₀ α₀ 0 ∧
      Γ α₀ α₀ 0 ≤ 1 ∧
      c₀ ≤ Γ α₀ α₀ 1 ∧
      osChannelClass hΓ α₀ ≠ 0 ∧
      Γ α₀ α₀ 0 * Real.exp (-((-Real.log c₀) / δ) * δ) ≤ Γ α₀ α₀ 1 ∧
      (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          osQuotientNormSq hΓ Ψ *
            Real.exp (-2 * ((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) := by
  let q₀ : ℝ := 1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) ^ 2 := by
    have : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    positivity
  have h1_lt : 1 < 1 + γ / ((Δ : ℝ) ^ 2) := by
    linarith [div_pos hγ hΔ_pos]
  have hsqrt_gt1 : 1 < Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2)) := by
    have h1 := Real.sqrt_lt_sqrt zero_le_one h1_lt
    rwa [Real.sqrt_one] at h1
  have hq_pos : 0 < q₀ := div_pos zero_lt_one (lt_trans zero_lt_one hsqrt_gt1)
  have hq_lt1 : q₀ < 1 := (div_lt_one (lt_trans zero_lt_one hsqrt_gt1)).mpr hsqrt_gt1
  -- Automatically verify `rseq k α = 2 * mseq k` physical radius bound `≤ 2 * δ + 1`
  have hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop,
      ∀ _ : ι, ((2 * mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys := by
    refine ⟨2 * δ + 1, by positivity, ?_⟩
    have hev : ∀ᶠ k in atTop,
        (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) < δ + 1 / 2 :=
      hmesh.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with k hk _
    push_cast
    linarith
  -- Automatically verify `Zseq ≡ 1` OS-norm bound `≤ 1` and UV growth `= 0`
  have hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop,
      ∀ α : ι, (1 : ℝ) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hvar_le1] with k hk α
    rw [one_pow, one_mul]
    exact le_trans (osCorrelator_le_wilsonVariance (βseq k) (hF k α).continuous 0) (hk α)
  have huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((1 : ℝ) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
            (Mseq k : ℝ))
        atTop (nhds 0) := by
    intro α
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hvar_le1] with k hk
    have hmax : max 1 ((1 : ℝ) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)) = 1 := by
      rw [one_pow, one_mul]
      exact max_eq_left (hk α)
    rw [hmax, Real.log_one, mul_zero, zero_div]
  -- Invoke `exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound` at `Z ≡ 1`
  rcases exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound
    hN hΛ hδ hd hq_pos hq_lt1 Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    hmacro_detect (fun k _ => 2 * mseq k) hR_phys Fseq hF (fun _ _ => (1 : ℝ)) hos_bd huv_os with
    ⟨φ, Γ, hΓ, hbd, hφ_mono, hgap_pos, hlim, _, hq_pd, hshift0, _, _, hchan, _, hcontr_sq, _⟩
  have hlim_clean : ∀ (α' γ' : ι) (n : ℕ),
      Tendsto
        (fun j =>
          osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
            (Fseq (φ j) α') (Fseq (φ j) γ') (n * mseq (φ j)))
        atTop (nhds (Γ α' γ' n)) := by
    intro α' γ' n
    simpa only [mul_one, one_mul] using hlim α' γ' n
  -- Verify `1 ≤ mseq k`, `3 * mseq k ≤ Mseq k`, and `0 ≤ βseq k` eventually!
  have hβ_nn : ∀ᶠ k in atTop, 0 ≤ βseq k :=
    hβ_top.eventually (Filter.eventually_ge_atTop 0)
  have hm_ge1 : ∀ᶠ k in atTop, 1 ≤ mseq k := by
    have h1 : ∀ᶠ k in atTop, 0 < (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
      hmesh.eventually (lt_mem_nhds hδ)
    have hβ_pos : ∀ᶠ k in atTop, 0 < βseq k :=
      hβ_top.eventually (Filter.eventually_gt_atTop 0)
    filter_upwards [h1, hβ_pos] with k hk hβp
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβp
    by_contra hlt
    have hm0 : mseq k = 0 := by omega
    rw [hm0, Nat.cast_zero, zero_mul] at hk
    exact lt_irrefl 0 hk
  have h3m_le_M : ∀ᶠ k in atTop, 3 * mseq k ≤ Mseq k := by
    have hL0_big : ∀ᶠ k in atTop,
        2 * (3 * δ + 1) < (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
      (hphys_vol 0).eventually (Filter.eventually_gt_atTop (2 * (3 * δ + 1)))
    have hM_big : ∀ᶠ k in atTop,
        3 * δ + 1 < (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      filter_upwards [hL0_big] with k hk
      rw [heven k] at hk
      push_cast at hk
      linarith
    have hm_small : ∀ᶠ k in atTop,
        (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) < δ + 1 / 3 :=
      hmesh.eventually (gt_mem_nhds (by linarith))
    have hβ_pos : ∀ᶠ k in atTop, 0 < βseq k :=
      hβ_top.eventually (Filter.eventually_gt_atTop 0)
    filter_upwards [hM_big, hm_small, hβ_pos] with k hMb hms hβp
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβp
    have hlt_r : (3 * (mseq k : ℝ)) * twoLoopLatticeSpacing N Λ_L (βseq k) <
        (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      linarith
    have hlt_cast : ((3 * mseq k : ℕ) : ℝ) < (Mseq k : ℝ) := by
      push_cast
      exact lt_of_mul_lt_mul_right hlt_r (le_of_lt ha_pos)
    exact le_of_lt (Nat.cast_lt.mp hlt_cast)
  -- Pass `c₀² ≤ C(0) ≤ 1` and `c₀ ≤ C(m)` along `φ` to the continuum limit!
  have hall_0 : ∀ᶠ k in atTop,
      c₀ ^ 2 ≤ osCrossCorrelator N (Lseq k) (βseq k)
          (Fseq k α₀) (Fseq k α₀) (0 * mseq k) ∧
        osCrossCorrelator N (Lseq k) (βseq k)
          (Fseq k α₀) (Fseq k α₀) (0 * mseq k) ≤ 1 := by
    filter_upwards [hβ_nn, hm_ge1, h3m_le_M, hvar_le1, hU_witness] with k hβk hm1k h3mk hvark hUk
    rw [zero_mul]
    exact osCorrelator_zero_ge_sq_of_variance_le_one (heven k) hm1k h3mk hβk hc₀_pos
      (hF k α₀) (hvark α₀) hUk
  have hev_0 : ∀ᶠ j in atTop,
      c₀ ^ 2 ≤ osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
          (Fseq (φ j) α₀) (Fseq (φ j) α₀) (0 * mseq (φ j)) ∧
        osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
          (Fseq (φ j) α₀) (Fseq (φ j) α₀) (0 * mseq (φ j)) ≤ 1 :=
    hφ_mono.tendsto_atTop.eventually hall_0
  have hall_1 : ∀ᶠ k in atTop,
      c₀ ≤ osCrossCorrelator N (Lseq k) (βseq k)
        (Fseq k α₀) (Fseq k α₀) (1 * mseq k) := by
    filter_upwards [hU_witness] with k hUk
    simpa only [one_mul, osCorrelator] using hUk
  have hev_1 : ∀ᶠ j in atTop,
      c₀ ≤ osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
        (Fseq (φ j) α₀) (Fseq (φ j) α₀) (1 * mseq (φ j)) :=
    hφ_mono.tendsto_atTop.eventually hall_1
  have hΓ0_ge : c₀ ^ 2 ≤ Γ α₀ α₀ 0 :=
    ge_of_tendsto (hlim_clean α₀ α₀ 0) (hev_0.mono fun _ h => h.1)
  have hΓ0_le1 : Γ α₀ α₀ 0 ≤ 1 :=
    le_of_tendsto (hlim_clean α₀ α₀ 0) (hev_0.mono fun _ h => h.2)
  have hΓ1_ge : c₀ ≤ Γ α₀ α₀ 1 :=
    ge_of_tendsto (hlim_clean α₀ α₀ 1) hev_1
  have hchan_ne : osChannelClass hΓ α₀ ≠ 0 := by
    intro hzero
    have hnorm0 : osQuotientNormSq hΓ (osChannelClass hΓ α₀) = 0 :=
      (hq_pd (osChannelClass hΓ α₀)).2.mpr hzero
    have hinner0 := hchan α₀ α₀ 0
    rw [hshift0] at hinner0
    have hnorm_eq : osQuotientNormSq hΓ (osChannelClass hΓ α₀) = Γ α₀ α₀ 0 := by
      unfold osQuotientNormSq
      rw [hinner0]
      exact Complex.ofReal_re (Γ α₀ α₀ 0)
    have hpos : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀_pos
    linarith
  have hceil : Γ α₀ α₀ 0 * Real.exp (-((-Real.log c₀) / δ) * δ) ≤ Γ α₀ α₀ 1 := by
    have hexp_eq : Real.exp (-((-Real.log c₀) / δ) * δ) = c₀ := by
      have hδne : δ ≠ 0 := ne_of_gt hδ
      have h1 : -((-Real.log c₀) / δ) * δ = Real.log c₀ := by field_simp [hδne]
      rw [h1, Real.exp_log hc₀_pos]
    rw [hexp_eq]
    calc
      Γ α₀ α₀ 0 * c₀ ≤ 1 * c₀ := mul_le_mul_of_nonneg_right hΓ0_le1 (le_of_lt hc₀_pos)
      _ = c₀ := one_mul c₀
      _ ≤ Γ α₀ α₀ 1 := hΓ1_ge
  exact ⟨φ, Γ, hΓ, hbd, hφ_mono, hgap_pos, hlim_clean, hΓ0_ge, hΓ0_le1, hΓ1_ge,
    hchan_ne, hceil, hcontr_sq⟩

end TruthMines.YangMills4DMassGap
