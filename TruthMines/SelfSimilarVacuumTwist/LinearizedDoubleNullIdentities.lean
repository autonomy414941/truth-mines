import TruthMines.SelfSimilarVacuumTwist.SphereSO3Calculus

/-!
# Global 4D Cartesian `SO(3)` Linearized Ricci Identities on `UnitRadiusDoubleConeSlice`

This module establishes the full 3+1-dimensional (non-axisymmetric) global Cartesian `SO(3)`
decomposition of `linearizedRicciWithin SelfSimilarDoubleCone` for any `v`-shift self-similar
double-null perturbation `H` (`H(L_-, L_-) = 0`, `H(L_-, P_i) = 0`, `L_K H = 2 H`) across the
compact unit-radius cross-section `UnitRadiusDoubleConeSlice` (`W₁ = {r = 1, -1 ≤ t ≤ 1}`),
completely free of spherical-chart pole singularities:

1. **Frame Scalar Extraction and `0`-Homogeneous Euler Spatial Reduction**:
   Extracts `dnAlpha`, `dnQvv`, `dnShift`, `dnSphereMat`, `dnTrG`, `dnGamma`, `dnPsiCurl`,
   `dnPsiDiv`, and `dnCombinedShiftRic`, proving `ContDiffOn` regularity, `0`-homogeneity,
   sphere-tangency, trace-freeness of `dnGamma`, and Cartesian spatial partial derivative
   decompositions on `UnitRadiusDoubleConeSlice`.
2. **Symmetric `2`-Jet Calculus (`Jet2Val` / `HasJet2At`) on `SelfSimilarDoubleConeInterior`**:
   Evaluates second-order Cartesian derivatives of rational/radial null-frame tensors at `r² = 1`
   and extends continuous identities up to both boundary null cones `s = ±1` via
   `eqOn_unitRadiusDoubleConeSlice_of_interior`.
3. **Sector-by-Sector and Assembled Global `linearizedRicciWithin` Identities**:
   Proves the exact identities for `DRic(H)(L_-, L_-)`, `DRic(H)(L_+, L_+)`, `DRic(H)(L_+, P_i)`,
   `DRic(H)(L_-, P_i)`, `DRic(H)(L_-, L_+)`, `∑_k DRic(H)(P_k, P_k)`, the axial curl damped wave
   identity (`Id 3`), and the polar divergence damped wave / transport identity (`Id 4`).
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 1: Frame Scalars, Interior Density on `W₁`, and `SO(3)` Commutators -/

/-- Intrinsic time derivative `∂^W_0 F(x)` on `SelfSimilarDoubleCone`. -/
noncomputable def dtWithin (F : Spacetime4 → ℝ) (x : Spacetime4) : ℝ :=
  partialDerivWithin SelfSimilarDoubleCone F 0 x

/-- Intrinsic second time derivative `(∂^W_0)² F(x)` on `SelfSimilarDoubleCone`. -/
noncomputable def dt2Within (F : Spacetime4 → ℝ) (x : Spacetime4) : ℝ :=
  partialDerivWithin SelfSimilarDoubleCone (dtWithin F) 0 x

theorem contDiffOn_dtWithin {n : ℕ} {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) F SelfSimilarDoubleCone) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (dtWithin F) SelfSimilarDoubleCone :=
  contDiffOn_partialDerivWithin_succ hF 0

theorem contDiffOn_dt2Within {n : ℕ} {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) F SelfSimilarDoubleCone) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (dt2Within F) SelfSimilarDoubleCone :=
  contDiffOn_partialDerivWithin_succ (n := n) (contDiffOn_dtWithin (n := n + 1) hF) 0

/-- Double-null lapse perturbation scalar `α_H(x) = -(1/4) H(x)(L_-, L_+)`. -/
noncomputable def dnAlpha (H : Spacetime4 → MetricTensor4) (x : Spacetime4) : ℝ :=
  -(1 / 4 : ℝ) * bilinearEval (H x) (incomingNullGen x) (outgoingNullGen x)

/-- Outgoing null quadratic component `q_{vv,H}(x) = H(x)(L_+, L_+)`. -/
noncomputable def dnQvv (H : Spacetime4 → MetricTensor4) (x : Spacetime4) : ℝ :=
  bilinearEval (H x) (outgoingNullGen x) (outgoingNullGen x)

/-- Sphere-tangent shift components `b_{H,i}(x) = -H(x)(L_+, P_i)` (`i : Fin 3`). -/
noncomputable def dnShift (H : Spacetime4 → MetricTensor4) (i : Fin 3) (x : Spacetime4) : ℝ :=
  -bilinearEval (H x) (outgoingNullGen x) (sphereProjVec i x)

/-- Induced sphere-projected bilinear form `G_{H,ij}(x) = H(x)(P_i, P_j)`. -/
noncomputable def dnSphereMat (H : Spacetime4 → MetricTensor4) (i j : Fin 3) (x : Spacetime4) : ℝ :=
  bilinearEval (H x) (sphereProjVec i x) (sphereProjVec j x)

/-- Sphere trace `trG_H(x) = ∑_{k : Fin 3} H(x)(P_k, P_k)`. -/
noncomputable def dnTrG (H : Spacetime4 → MetricTensor4) (x : Spacetime4) : ℝ :=
  ∑ k : Fin 3, dnSphereMat H k k x

/-- Symmetric sphere-tangent trace-free metric perturbation
`γ_{H,ij}(x) = H(x)(P_i, P_j) - (1/2) trG_H(x) P_i(x)_{j+1}`. -/
noncomputable def dnGamma (H : Spacetime4 → MetricTensor4) (i j : Fin 3) (x : Spacetime4) : ℝ :=
  dnSphereMat H i j x - (1 / 2 : ℝ) * dnTrG H x * sphereProjVec i x j.succ

/-- `SO(3)` curl scalar `Ψ_{curl,H}(x) = ∑_{k : Fin 3} Ω_k^W (b_{H,k})(x)`. -/
noncomputable def dnPsiCurl (H : Spacetime4 → MetricTensor4) (x : Spacetime4) : ℝ :=
  ∑ k : Fin 3, so3DerivWithin k (dnShift H k) x

/-- Tangential divergence scalar `Ψ_{div,H}(x) = ∑_{i : Fin 3} P_i^W (b_{H,i})(x)`. -/
noncomputable def dnPsiDiv (H : Spacetime4 → MetricTensor4) (x : Spacetime4) : ℝ :=
  ∑ i : Fin 3, sphereProjDerivWithin i (dnShift H i) x

/-- Combined shift linearized Ricci vector
`C_{H,i}(x) = 2 ((1 - x₀) DRic(H)(L_-, P_i) - (1 + x₀) DRic(H)(L_+, P_i))`, in which all
`∂_t α_H`, `∂_t trG_H`, and `∂_t γ_H` terms cancel algebraically on `W₁`. -/
noncomputable def dnCombinedShiftRic (H : Spacetime4 → MetricTensor4) (i : Fin 3)
    (x : Spacetime4) : ℝ :=
  2 * ((1 - x 0) *
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x)
        (incomingNullGen x) (sphereProjVec i x) -
    (1 + x 0) *
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x)
        (outgoingNullGen x) (sphereProjVec i x))

/-- Linear `v`-shift self-similar double-null perturbation bundle of regularity `C^n` on
`SelfSimilarDoubleCone`, satisfied simultaneously by `g - η`, `fgVDNLinearWave`, and
`R = g - (η + ε • fgVDNLinearWave)`. -/
structure IsVShiftDoubleNullLinearPerturbation (n : ℕ)
    (H : Spacetime4 → MetricTensor4) : Prop where
  cn : ∀ μ ν : Fin 4, ContDiffOn ℝ (n : WithTop ℕ∞) (fun y => H y μ ν) SelfSimilarDoubleCone
  symm : ∀ x ∈ SelfSimilarDoubleCone, (H x).IsSymm
  homog : ∀ x ∈ SelfSimilarDoubleCone,
    lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec H x = (2 : ℝ) • H x
  null_in : ∀ x ∈ SelfSimilarDoubleCone,
    bilinearEval (H x) (incomingNullGen x) (incomingNullGen x) = 0
  orth_in : ∀ x ∈ SelfSimilarDoubleCone, ∀ i : Fin 3,
    bilinearEval (H x) (incomingNullGen x) (sphereProjVec i x) = 0

/-- Continuous functions on `SelfSimilarDoubleCone` that agree on interior unit-radius points
`{x ∈ SelfSimilarDoubleConeInterior | spatialRadiusSq x = 1}` agree everywhere on
`UnitRadiusDoubleConeSlice` (including both boundary spheres `x 0 = ±1`). -/
theorem eqOn_unitRadiusDoubleConeSlice_of_interior {A B : Spacetime4 → ℝ}
    (hA : ContinuousOn A SelfSimilarDoubleCone)
    (hB : ContinuousOn B SelfSimilarDoubleCone)
    (hInt : ∀ x ∈ SelfSimilarDoubleConeInterior, spatialRadiusSq x = 1 → A x = B x) :
    ∀ x ∈ UnitRadiusDoubleConeSlice, A x = B x := by
  intro x hx
  have hx_cone : x ∈ SelfSimilarDoubleCone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  let γ : ℕ → Spacetime4 := fun n =>
    fin4Select (((n : ℝ) / ((n : ℝ) + 1)) * x 0) (x 1) (x 2) (x 3)
  have hγ_r2 : ∀ n : ℕ, spatialRadiusSq (γ n) = 1 := by
    intro n
    simpa [spatialRadiusSq, γ] using hx.1
  have hγ_int : ∀ n : ℕ, γ n ∈ SelfSimilarDoubleConeInterior := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlt1 : |γ n 0| < 1 := by
      dsimp [γ]
      rw [abs_mul, abs_of_nonneg (div_nonneg hn_nn (le_of_lt hn_pos))]
      calc ((n : ℝ) / ((n : ℝ) + 1)) * |x 0|
          ≤ ((n : ℝ) / ((n : ℝ) + 1)) * 1 :=
            mul_le_mul_of_nonneg_left hx.2 (div_nonneg hn_nn (le_of_lt hn_pos))
        _ < 1 := by
            rw [mul_one, div_lt_one hn_pos]
            linarith
    refine ⟨show 0 < spatialRadiusSq (γ n) by rw [hγ_r2 n]; norm_num, ?_⟩
    show (γ n 0) ^ 2 < spatialRadiusSq (γ n)
    rw [hγ_r2 n, ← sq_abs]
    nlinarith [hlt1, abs_nonneg (γ n 0)]
  have hγ_cone : ∀ n : ℕ, γ n ∈ SelfSimilarDoubleCone :=
    fun n => selfSimilarDoubleConeInterior_subset (hγ_int n)
  have hγ_tend : Tendsto γ atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro μ
    fin_cases μ
    · dsimp [γ]
      have hrew : (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) * x 0) =
          fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) * x 0 := by
        funext n
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
        ring
      rw [hrew]
      have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        tendsto_one_div_add_atTop_nhds_zero_nat).mul (tendsto_const_nhds (x := x 0))
      simpa using ht
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hγ_nhdsW : Tendsto γ atTop (𝓝[SelfSimilarDoubleCone] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ_tend, Eventually.of_forall hγ_cone⟩
  have hA_lim : Tendsto (A ∘ γ) atTop (𝓝 (A x)) :=
    (hA x hx_cone).tendsto.comp hγ_nhdsW
  have hB_lim : Tendsto (B ∘ γ) atTop (𝓝 (B x)) :=
    (hB x hx_cone).tendsto.comp hγ_nhdsW
  have hEq : (A ∘ γ) = (B ∘ γ) := by
    funext n
    exact hInt (γ n) (hγ_int n) (hγ_r2 n)
  rw [hEq] at hA_lim
  exact tendsto_nhds_unique hA_lim hB_lim

theorem contDiffOn_spatialRadius (n : WithTop ℕ∞) :
    ContDiffOn ℝ n spatialRadius SelfSimilarDoubleCone :=
  fun _ hx => (contDiffAt_spatialRadius n hx.1).contDiffWithinAt

theorem contDiffOn_incomingNullGen (n : WithTop ℕ∞) (α : Fin 4) :
    ContDiffOn ℝ n (fun x => incomingNullGen x α) SelfSimilarDoubleCone := by
  fin_cases α
  · simp only [fin4_mk_zero, incomingNullGen_zero]; exact contDiffOn_const
  · simp only [fin4_mk_one, incomingNullGen_one]
    exact (contDiffOn_coord n 1).neg.div (contDiffOn_spatialRadius n)
      fun x hx => ne_of_gt (Real.sqrt_pos.mpr hx.1)
  · simp only [fin4_mk_two, incomingNullGen_two]
    exact (contDiffOn_coord n 2).neg.div (contDiffOn_spatialRadius n)
      fun x hx => ne_of_gt (Real.sqrt_pos.mpr hx.1)
  · simp only [fin4_mk_three, incomingNullGen_three]
    exact (contDiffOn_coord n 3).neg.div (contDiffOn_spatialRadius n)
      fun x hx => ne_of_gt (Real.sqrt_pos.mpr hx.1)

theorem contDiffOn_outgoingNullGen (n : WithTop ℕ∞) (α : Fin 4) :
    ContDiffOn ℝ n (fun x => outgoingNullGen x α) SelfSimilarDoubleCone := by
  fin_cases α
  · simp only [fin4_mk_zero, outgoingNullGen_zero]; exact contDiffOn_const
  · simp only [fin4_mk_one, outgoingNullGen_one]
    exact (contDiffOn_coord n 1).div (contDiffOn_spatialRadius n)
      fun x hx => ne_of_gt (Real.sqrt_pos.mpr hx.1)
  · simp only [fin4_mk_two, outgoingNullGen_two]
    exact (contDiffOn_coord n 2).div (contDiffOn_spatialRadius n)
      fun x hx => ne_of_gt (Real.sqrt_pos.mpr hx.1)
  · simp only [fin4_mk_three, outgoingNullGen_three]
    exact (contDiffOn_coord n 3).div (contDiffOn_spatialRadius n)
      fun x hx => ne_of_gt (Real.sqrt_pos.mpr hx.1)

theorem contDiffOn_bilinearEval {n : WithTop ℕ∞}
    {M : Spacetime4 → MetricTensor4} {V W : Spacetime4 → Spacetime4}
    (hM : ∀ μ ν : Fin 4, ContDiffOn ℝ n (fun x => M x μ ν) SelfSimilarDoubleCone)
    (hV : ∀ μ : Fin 4, ContDiffOn ℝ n (fun x => V x μ) SelfSimilarDoubleCone)
    (hW : ∀ ν : Fin 4, ContDiffOn ℝ n (fun x => W x ν) SelfSimilarDoubleCone) :
    ContDiffOn ℝ n (fun x => bilinearEval (M x) (V x) (W x)) SelfSimilarDoubleCone := by
  unfold bilinearEval
  exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
    ((hV μ).mul (hM μ ν)).mul (hW ν)

theorem contDiffOn_dnAlpha {n : WithTop ℕ∞} {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4, ContDiffOn ℝ n (fun x => H x μ ν) SelfSimilarDoubleCone) :
    ContDiffOn ℝ n (dnAlpha H) SelfSimilarDoubleCone :=
  contDiffOn_const.mul
    (contDiffOn_bilinearEval hH (contDiffOn_incomingNullGen _) (contDiffOn_outgoingNullGen _))

theorem contDiffOn_dnQvv {n : WithTop ℕ∞} {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4, ContDiffOn ℝ n (fun x => H x μ ν) SelfSimilarDoubleCone) :
    ContDiffOn ℝ n (dnQvv H) SelfSimilarDoubleCone :=
  contDiffOn_bilinearEval hH (contDiffOn_outgoingNullGen _) (contDiffOn_outgoingNullGen _)

theorem contDiffOn_dnShift {n : WithTop ℕ∞} {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4, ContDiffOn ℝ n (fun x => H x μ ν) SelfSimilarDoubleCone)
    (i : Fin 3) :
    ContDiffOn ℝ n (dnShift H i) SelfSimilarDoubleCone :=
  (contDiffOn_bilinearEval hH (contDiffOn_outgoingNullGen _) (contDiffOn_sphereProjVec _ i)).neg

theorem contDiffOn_dnSphereMat {n : WithTop ℕ∞} {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4, ContDiffOn ℝ n (fun x => H x μ ν) SelfSimilarDoubleCone)
    (i j : Fin 3) :
    ContDiffOn ℝ n (dnSphereMat H i j) SelfSimilarDoubleCone :=
  contDiffOn_bilinearEval hH (contDiffOn_sphereProjVec _ i) (contDiffOn_sphereProjVec _ j)

theorem contDiffOn_dnTrG {n : WithTop ℕ∞} {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4, ContDiffOn ℝ n (fun x => H x μ ν) SelfSimilarDoubleCone) :
    ContDiffOn ℝ n (dnTrG H) SelfSimilarDoubleCone :=
  ContDiffOn.sum fun k _ => contDiffOn_dnSphereMat hH k k

theorem contDiffOn_dnGamma {n : WithTop ℕ∞} {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4, ContDiffOn ℝ n (fun x => H x μ ν) SelfSimilarDoubleCone)
    (i j : Fin 3) :
    ContDiffOn ℝ n (dnGamma H i j) SelfSimilarDoubleCone :=
  (contDiffOn_dnSphereMat hH i j).sub
    ((contDiffOn_const.mul (contDiffOn_dnTrG hH)).mul (contDiffOn_sphereProjVec _ i j.succ))

theorem contDiffOn_dnPsiCurl {n : ℕ} {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4,
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun x => H x μ ν) SelfSimilarDoubleCone) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (dnPsiCurl H) SelfSimilarDoubleCone :=
  ContDiffOn.sum fun k _ => contDiffOn_so3DerivWithin k (contDiffOn_dnShift hH k)

theorem contDiffOn_dnPsiDiv {n : ℕ} {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4,
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun x => H x μ ν) SelfSimilarDoubleCone) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (dnPsiDiv H) SelfSimilarDoubleCone :=
  ContDiffOn.sum fun i _ => contDiffOn_sphereProjDerivWithin i (contDiffOn_dnShift hH i)

theorem contDiffOn_linearizedChristoffelWithin {n : ℕ} {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4,
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun x => H x μ ν) SelfSimilarDoubleCone)
    (γ α β : Fin 4) :
    ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun x => linearizedChristoffelWithin SelfSimilarDoubleCone H x γ α β)
      SelfSimilarDoubleCone := by
  unfold linearizedChristoffelWithin
  refine contDiffOn_const.mul (ContDiffOn.sum fun δ _ => contDiffOn_const.mul ?_)
  exact ((contDiffOn_partialDerivWithin_succ (hH δ β) α).add
    (contDiffOn_partialDerivWithin_succ (hH δ α) β)).sub
    (contDiffOn_partialDerivWithin_succ (hH α β) δ)

theorem contDiffOn_linearizedRicciWithin_entry {n : ℕ} {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4,
      ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (fun x => H x μ ν) SelfSimilarDoubleCone)
    (α β : Fin 4) :
    ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun x => linearizedRicciWithin SelfSimilarDoubleCone H x α β)
      SelfSimilarDoubleCone := by
  have h1 : ∀ γ a b : Fin 4,
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
        (fun x => linearizedChristoffelWithin SelfSimilarDoubleCone H x γ a b)
        SelfSimilarDoubleCone :=
    fun γ a b => contDiffOn_linearizedChristoffelWithin (n := n + 1) hH γ a b
  have hrew : (fun x => linearizedRicciWithin SelfSimilarDoubleCone H x α β) =
      fun x => ∑ γ : Fin 4,
        (partialDerivWithin SelfSimilarDoubleCone
            (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone H y γ α β) γ x -
          partialDerivWithin SelfSimilarDoubleCone
            (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone H y γ α γ) β x) := by
    funext x; rfl
  rw [hrew]
  exact ContDiffOn.sum fun γ _ =>
    (contDiffOn_partialDerivWithin_succ (h1 γ α β) γ).sub
      (contDiffOn_partialDerivWithin_succ (h1 γ α γ) β)

theorem contDiffOn_dnCombinedShiftRic {n : ℕ} {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4,
      ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (fun x => H x μ ν) SelfSimilarDoubleCone)
    (i : Fin 3) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (dnCombinedShiftRic H i) SelfSimilarDoubleCone := by
  unfold dnCombinedShiftRic
  have hric := fun μ ν => contDiffOn_linearizedRicciWithin_entry hH μ ν
  refine contDiffOn_const.mul ?_
  exact ((contDiffOn_const.sub (contDiffOn_coord _ 0)).mul
      (contDiffOn_bilinearEval hric (contDiffOn_incomingNullGen _)
        (contDiffOn_sphereProjVec _ i))).sub
    ((contDiffOn_const.add (contDiffOn_coord _ 0)).mul
      (contDiffOn_bilinearEval hric (contDiffOn_outgoingNullGen _)
        (contDiffOn_sphereProjVec _ i)))

theorem dnShift_tangent (H : Spacetime4 → MetricTensor4) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    x 1 * dnShift H 0 x + x 2 * dnShift H 1 x + x 3 * dnShift H 2 x = 0 := by
  have hr2_ne : spatialRadiusSq x ≠ 0 := ne_of_gt (show 0 < spatialRadiusSq x from hx)
  have hsum : x 1 • sphereProjVec 0 x + x 2 • sphereProjVec 1 x + x 3 • sphereProjVec 2 x = 0 := by
    ext μ
    fin_cases μ <;>
      simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        sphereProjVec_zero, Fin.isValue]
    · ring
    · simp only [← fin3_succ_zero, sphereProjVec_succ]
      simp only [fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      unfold spatialRadiusSq at hr2_ne ⊢; field_simp [hr2_ne]; ring
    · simp only [← fin3_succ_one, sphereProjVec_succ]
      simp only [fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      unfold spatialRadiusSq at hr2_ne ⊢; field_simp [hr2_ne]; ring
    · simp only [← fin3_succ_two, sphereProjVec_succ]
      simp only [fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      unfold spatialRadiusSq at hr2_ne ⊢; field_simp [hr2_ne]; ring
  have hbil := congrArg (fun V => -bilinearEval (H x) (outgoingNullGen x) V) hsum
  simp only [bilinearEval_zero_right, neg_zero, bilinearEval_add_right,
    bilinearEval_smul_right] at hbil
  unfold dnShift
  linarith

theorem dnGamma_symm {H : Spacetime4 → MetricTensor4} {x : Spacetime4}
    (hSymm : (H x).IsSymm) (i j : Fin 3) :
    dnGamma H i j x = dnGamma H j i x := by
  unfold dnGamma dnSphereMat
  rw [bilinearEval_symm hSymm (sphereProjVec i x) (sphereProjVec j x)]
  simp only [sphereProjVec_succ, eq_comm]
  ring

theorem dnGamma_tangent (H : Spacetime4 → MetricTensor4) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (j : Fin 3) :
    x 1 * dnGamma H 0 j x + x 2 * dnGamma H 1 j x + x 3 * dnGamma H 2 j x = 0 := by
  have hr2_ne : spatialRadiusSq x ≠ 0 := ne_of_gt (show 0 < spatialRadiusSq x from hx)
  have hsum : x 1 • sphereProjVec 0 x + x 2 • sphereProjVec 1 x + x 3 • sphereProjVec 2 x = 0 := by
    ext μ
    fin_cases μ <;>
      simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        sphereProjVec_zero, Fin.isValue]
    · ring
    · simp only [← fin3_succ_zero, sphereProjVec_succ]
      simp only [fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      unfold spatialRadiusSq at hr2_ne ⊢; field_simp [hr2_ne]; ring
    · simp only [← fin3_succ_one, sphereProjVec_succ]
      simp only [fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      unfold spatialRadiusSq at hr2_ne ⊢; field_simp [hr2_ne]; ring
    · simp only [← fin3_succ_two, sphereProjVec_succ]
      simp only [fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      unfold spatialRadiusSq at hr2_ne ⊢; field_simp [hr2_ne]; ring
  have h1 := congrArg (fun V => bilinearEval (H x) V (sphereProjVec j x)) hsum
  simp only [bilinearEval_zero_left, bilinearEval_add_left, bilinearEval_smul_left] at h1
  have h2 := congrFun hsum j.succ
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h2
  unfold dnGamma dnSphereMat
  linear_combination h1 - (1 / 2 : ℝ) * dnTrG H x * h2

theorem dnGamma_trace_eq_zero (H : Spacetime4 → MetricTensor4) {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) :
    dnGamma H 0 0 x + dnGamma H 1 1 x + dnGamma H 2 2 x = 0 := by
  have hr2_ne : spatialRadiusSq x ≠ 0 := ne_of_gt (show 0 < spatialRadiusSq x from hx)
  have htrP : sphereProjVec 0 x (0 : Fin 3).succ + sphereProjVec 1 x (1 : Fin 3).succ +
      sphereProjVec 2 x (2 : Fin 3).succ = 2 := by
    rw [sphereProjVec_succ, sphereProjVec_succ, sphereProjVec_succ]
    simp only [↓reduceIte, fin3_succ_zero, fin3_succ_one, fin3_succ_two]
    unfold spatialRadiusSq at hr2_ne ⊢
    field_simp [hr2_ne]
    ring
  unfold dnGamma dnTrG
  rw [Fin.sum_univ_three]
  linear_combination
    -(1 / 2 : ℝ) * (dnSphereMat H 0 0 x + dnSphereMat H 1 1 x + dnSphereMat H 2 2 x) * htrP

/-- Commutation of `∂^W_0` and `sphereProjDerivWithin i` on `SelfSimilarDoubleCone`. -/
theorem sphereProjDerivWithin_comm_dt (i : Fin 3) {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 2 F SelfSimilarDoubleCone) :
    ∀ x ∈ SelfSimilarDoubleCone,
      sphereProjDerivWithin i (dtWithin F) x = dtWithin (sphereProjDerivWithin i F) x := by
  refine eqOn_selfSimilarDoubleCone_of_interior
    (contDiffOn_sphereProjDerivWithin (n := 0) i (contDiffOn_dtWithin (n := 1) hF)).continuousOn
    (contDiffOn_dtWithin (n := 0) (contDiffOn_sphereProjDerivWithin (n := 1) i hF)).continuousOn
    ?_
  intro x hx
  have hx_cone := selfSimilarDoubleConeInterior_subset hx
  have hsp : x ∈ SpatialNonzero := hx.1
  have hr2_ne : spatialRadiusSq x ≠ 0 := ne_of_gt (show 0 < spatialRadiusSq x from hx.1)
  have hdr2 : DifferentiableAt ℝ spatialRadiusSq x :=
    (contDiffAt_spatialRadiusSq 1 x).differentiableAt one_ne_zero
  have hO_diff : ∀ k : Fin 3, DifferentiableAt ℝ (so3DerivWithin k F) x := fun k =>
    ((contDiffOn_so3DerivWithin (n := 1) k hF).contDiffAt
      (selfSimilarDoubleCone_mem_nhds_of_interior hx)).differentiableAt one_ne_zero
  have hO_dt : ∀ k : Fin 3, partialDeriv (so3DerivWithin k F) 0 x =
      so3DerivWithin k (dtWithin F) x := by
    intro k
    rw [← partialDerivWithin_eq_partialDeriv_on_interior _ 0 hx]
    exact (so3DerivWithin_comm_dt k hF x hx_cone).symm
  have hinv_r2 : DifferentiableAt ℝ (fun y => (spatialRadiusSq y)⁻¹) x :=
    ((contDiffAt_spatialRadiusSq 1 x).inv hr2_ne).differentiableAt one_ne_zero
  have hc_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => y μ / spatialRadiusSq y) x := by
    intro μ
    have hr : (fun y => y μ / spatialRadiusSq y) = fun y => y μ * (spatialRadiusSq y)⁻¹ := by
      funext y; rw [div_eq_mul_inv]
    rw [hr]; exact (differentiableAt_coord μ x).fun_mul hinv_r2
  have hc_dt0 : ∀ μ : Fin 4, μ ≠ 0 → partialDeriv (fun y => y μ / spatialRadiusSq y) 0 x = 0 := by
    intro μ hμ
    rw [partialDeriv_div_fn (differentiableAt_coord μ x) hdr2 hr2_ne 0]
    fin_cases μ <;> simp_all [partialDeriv_coord, partialDeriv_spatialRadiusSq_eq]
  have hnc_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => -y μ / spatialRadiusSq y) x := by
    intro μ
    have hr : (fun y => -y μ / spatialRadiusSq y) = fun y => (-y μ) * (spatialRadiusSq y)⁻¹ := by
      funext y; rw [div_eq_mul_inv]
    rw [hr]; exact (differentiableAt_coord μ x).fun_neg.fun_mul hinv_r2
  have hnc_dt0 : ∀ μ : Fin 4, μ ≠ 0 → partialDeriv (fun y => -y μ / spatialRadiusSq y) 0 x = 0 := by
    intro μ hμ
    have hrew : (fun y : Spacetime4 => -y μ / spatialRadiusSq y) =
        fun y => -(y μ / spatialRadiusSq y) := by funext y; ring
    rw [hrew, partialDeriv_neg, hc_dt0 μ hμ, neg_zero]
  fin_cases i <;> dsimp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two]
  · change sphereProjDerivWithin 0 (dtWithin F) x =
        partialDerivWithin SelfSimilarDoubleCone (sphereProjDerivWithin 0 F) 0 x
    rw [partialDerivWithin_eq_partialDeriv_on_interior (sphereProjDerivWithin 0 F) 0 hx]
    rw [sphereProjDerivWithin_eq_cross_so3DerivWithin 0 (dtWithin F) hsp]
    have hev : sphereProjDerivWithin 0 F =ᶠ[𝓝 x]
        fun y => (-y 2 / spatialRadiusSq y) * so3DerivWithin 2 F y +
          (y 3 / spatialRadiusSq y) * so3DerivWithin 1 F y := by
      filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
      exact sphereProjDerivWithin_eq_cross_so3DerivWithin 0 F hy.1
    rw [partialDeriv, hev.fderiv_eq, ← partialDeriv,
      partialDeriv_add ((hnc_diff 2).fun_mul (hO_diff 2)) ((hc_diff 3).fun_mul (hO_diff 1)) 0,
      partialDeriv_mul (hnc_diff 2) (hO_diff 2) 0, partialDeriv_mul (hc_diff 3) (hO_diff 1) 0,
      hnc_dt0 2 (by decide), hc_dt0 3 (by decide), hO_dt 2, hO_dt 1]
    change -x 2 / spatialRadiusSq x * so3DerivWithin 2 (dtWithin F) x +
      x 3 / spatialRadiusSq x * so3DerivWithin 1 (dtWithin F) x = _
    ring
  · change sphereProjDerivWithin 1 (dtWithin F) x =
        partialDerivWithin SelfSimilarDoubleCone (sphereProjDerivWithin 1 F) 0 x
    rw [partialDerivWithin_eq_partialDeriv_on_interior (sphereProjDerivWithin 1 F) 0 hx]
    rw [sphereProjDerivWithin_eq_cross_so3DerivWithin 1 (dtWithin F) hsp]
    have hev : sphereProjDerivWithin 1 F =ᶠ[𝓝 x]
        fun y => (-y 3 / spatialRadiusSq y) * so3DerivWithin 0 F y +
          (y 1 / spatialRadiusSq y) * so3DerivWithin 2 F y := by
      filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
      exact sphereProjDerivWithin_eq_cross_so3DerivWithin 1 F hy.1
    rw [partialDeriv, hev.fderiv_eq, ← partialDeriv,
      partialDeriv_add ((hnc_diff 3).fun_mul (hO_diff 0)) ((hc_diff 1).fun_mul (hO_diff 2)) 0,
      partialDeriv_mul (hnc_diff 3) (hO_diff 0) 0, partialDeriv_mul (hc_diff 1) (hO_diff 2) 0,
      hnc_dt0 3 (by decide), hc_dt0 1 (by decide), hO_dt 0, hO_dt 2]
    change -x 3 / spatialRadiusSq x * so3DerivWithin 0 (dtWithin F) x +
      x 1 / spatialRadiusSq x * so3DerivWithin 2 (dtWithin F) x = _
    ring
  · change sphereProjDerivWithin 2 (dtWithin F) x =
        partialDerivWithin SelfSimilarDoubleCone (sphereProjDerivWithin 2 F) 0 x
    rw [partialDerivWithin_eq_partialDeriv_on_interior (sphereProjDerivWithin 2 F) 0 hx]
    rw [sphereProjDerivWithin_eq_cross_so3DerivWithin 2 (dtWithin F) hsp]
    have hev : sphereProjDerivWithin 2 F =ᶠ[𝓝 x]
        fun y => (-y 1 / spatialRadiusSq y) * so3DerivWithin 1 F y +
          (y 2 / spatialRadiusSq y) * so3DerivWithin 0 F y := by
      filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
      exact sphereProjDerivWithin_eq_cross_so3DerivWithin 2 F hy.1
    rw [partialDeriv, hev.fderiv_eq, ← partialDeriv,
      partialDeriv_add ((hnc_diff 1).fun_mul (hO_diff 1)) ((hc_diff 2).fun_mul (hO_diff 0)) 0,
      partialDeriv_mul (hnc_diff 1) (hO_diff 1) 0, partialDeriv_mul (hc_diff 2) (hO_diff 0) 0,
      hnc_dt0 1 (by decide), hc_dt0 2 (by decide), hO_dt 1, hO_dt 0]
    change -x 1 / spatialRadiusSq x * so3DerivWithin 1 (dtWithin F) x +
      x 2 / spatialRadiusSq x * so3DerivWithin 0 (dtWithin F) x = _
    ring

theorem partialDerivWithin_cone_congr {A B : Spacetime4 → ℝ}
    (hAB : ∀ y ∈ SelfSimilarDoubleCone, A y = B y) {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) (α : Fin 4) :
    partialDerivWithin SelfSimilarDoubleCone A α x =
      partialDerivWithin SelfSimilarDoubleCone B α x := by
  unfold partialDerivWithin
  rw [fderivWithin_congr hAB (hAB x hx)]

theorem so3DerivWithin_cone_congr (k : Fin 3) {A B : Spacetime4 → ℝ}
    (hAB : ∀ y ∈ SelfSimilarDoubleCone, A y = B y) {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    so3DerivWithin k A x = so3DerivWithin k B x :=
  Finset.sum_congr rfl fun α _ => by rw [partialDerivWithin_cone_congr hAB hx α]

theorem partialDerivWithin_cone_sub_fn {f g : Spacetime4 → ℝ}
    (hf : ContDiffOn ℝ 1 f SelfSimilarDoubleCone)
    (hg : ContDiffOn ℝ 1 g SelfSimilarDoubleCone)
    (α : Fin 4) (x : Spacetime4) (hx : x ∈ SelfSimilarDoubleCone) :
    partialDerivWithin SelfSimilarDoubleCone (fun y => f y - g y) α x =
      partialDerivWithin SelfSimilarDoubleCone f α x -
        partialDerivWithin SelfSimilarDoubleCone g α x := by
  have hr : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := by funext y; ring
  rw [hr, partialDerivWithin_cone_add_fn hf (contDiffOn_const.mul hg) α x hx,
    partialDerivWithin_cone_mul_fn contDiffOn_const hg α x hx,
    partialDerivWithin_const]
  ring

theorem dtWithin_cone_congr {A B : Spacetime4 → ℝ}
    (hAB : ∀ y ∈ SelfSimilarDoubleCone, A y = B y)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    dtWithin A x = dtWithin B x :=
  partialDerivWithin_cone_congr hAB hx 0

theorem dtWithin_const (c : ℝ) (x : Spacetime4) :
    dtWithin (fun _ => c) x = 0 :=
  partialDerivWithin_const SelfSimilarDoubleCone c 0 x

theorem so3DerivWithin_comm_dtWithin (k : Fin 3) {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 2 F SelfSimilarDoubleCone) :
    ∀ x ∈ SelfSimilarDoubleCone,
      so3DerivWithin k (dtWithin F) x = dtWithin (so3DerivWithin k F) x :=
  so3DerivWithin_comm_dt k hF

theorem dtWithin_add {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    dtWithin (fun y => A y + B y) x = dtWithin A x + dtWithin B x :=
  partialDerivWithin_cone_add_fn hA hB 0 x hx

theorem dtWithin_sub {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    dtWithin (fun y => A y - B y) x = dtWithin A x - dtWithin B x :=
  partialDerivWithin_cone_sub_fn hA hB 0 x hx

theorem dtWithin_mul {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    dtWithin (fun y => A y * B y) x = dtWithin A x * B x + A x * dtWithin B x :=
  partialDerivWithin_cone_mul_fn hA hB 0 x hx

theorem sphereProjDerivWithin_add (i : Fin 3) {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    sphereProjDerivWithin i (fun y => A y + B y) x =
      sphereProjDerivWithin i A x + sphereProjDerivWithin i B x := by
  rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i _ hx.1,
    sphereProjDerivWithin_eq_cross_so3DerivWithin i A hx.1,
    sphereProjDerivWithin_eq_cross_so3DerivWithin i B hx.1]
  fin_cases i <;>
    (simp only [so3DerivWithin_add _ hA hB hx]
     ring)

theorem sphereProjDerivWithin_sub (i : Fin 3) {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    sphereProjDerivWithin i (fun y => A y - B y) x =
      sphereProjDerivWithin i A x - sphereProjDerivWithin i B x := by
  rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i _ hx.1,
    sphereProjDerivWithin_eq_cross_so3DerivWithin i A hx.1,
    sphereProjDerivWithin_eq_cross_so3DerivWithin i B hx.1]
  fin_cases i <;>
    (simp only [so3DerivWithin_sub _ hA hB hx]
     ring)

/-- Commutation of `∂^W_0` and `sphereLapWithin` on `SelfSimilarDoubleCone` for `C³` scalar fields. -/
theorem sphereLapWithin_comm_dt {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 3 F SelfSimilarDoubleCone) :
    ∀ x ∈ SelfSimilarDoubleCone,
      sphereLapWithin (dtWithin F) x = dtWithin (sphereLapWithin F) x := by
  intro x hx
  have hF2 : ContDiffOn ℝ 2 F SelfSimilarDoubleCone := hF.of_le (by norm_num)
  have hO2 : ∀ k : Fin 3, ContDiffOn ℝ 2 (so3DerivWithin k F) SelfSimilarDoubleCone :=
    fun k => contDiffOn_so3DerivWithin (n := 2) k hF
  have hOO1 : ∀ k : Fin 3,
      ContDiffOn ℝ 1 (so3DerivWithin k (so3DerivWithin k F)) SelfSimilarDoubleCone :=
    fun k => contDiffOn_so3DerivWithin (n := 1) k (hO2 k)
  unfold sphereLapWithin
  have h1 : ∀ k : Fin 3,
      so3DerivWithin k (so3DerivWithin k (dtWithin F)) x =
        dtWithin (so3DerivWithin k (so3DerivWithin k F)) x := by
    intro k
    rw [so3DerivWithin_cone_congr k (fun y hy => so3DerivWithin_comm_dtWithin k hF2 y hy) hx]
    exact so3DerivWithin_comm_dtWithin k (hO2 k) x hx
  simp only [h1]
  change ∑ k : Fin 3,
      partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k (so3DerivWithin k F)) 0 x =
    partialDerivWithin SelfSimilarDoubleCone
      (fun y => ∑ k : Fin 3, so3DerivWithin k (so3DerivWithin k F) y) 0 x
  have hsum' : (fun y => ∑ k : Fin 3, so3DerivWithin k (so3DerivWithin k F) y) = fun y =>
      (so3DerivWithin 0 (so3DerivWithin 0 F) y +
        so3DerivWithin 1 (so3DerivWithin 1 F) y) +
        so3DerivWithin 2 (so3DerivWithin 2 F) y := by
    funext y; rw [Fin.sum_univ_three]
  rw [hsum',
    partialDerivWithin_cone_add_fn ((hOO1 0).add (hOO1 1)) (hOO1 2) 0 x hx,
    partialDerivWithin_cone_add_fn (hOO1 0) (hOO1 1) 0 x hx,
    Fin.sum_univ_three]


def IsZeroHomogOnCone (F : Spacetime4 → ℝ) : Prop :=
  ∀ x ∈ SelfSimilarDoubleCone,
    ∑ α : Fin 4, x α * partialDerivWithin SelfSimilarDoubleCone F α x = 0

theorem isZeroHomogOnCone_const (c : ℝ) : IsZeroHomogOnCone (fun _ => c) := by
  intro x _
  simp [partialDerivWithin_const]

theorem isZeroHomogOnCone_add {A B : Spacetime4 → ℝ}
    (hAC1 : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hBC1 : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    (hA : IsZeroHomogOnCone A) (hB : IsZeroHomogOnCone B) :
    IsZeroHomogOnCone (fun x => A x + B x) := by
  intro x hx
  have h1 := hA x hx
  have h2 := hB x hx
  have hpd : ∀ α : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun y => A y + B y) α x =
        partialDerivWithin SelfSimilarDoubleCone A α x +
          partialDerivWithin SelfSimilarDoubleCone B α x :=
    fun α => partialDerivWithin_cone_add_fn hAC1 hBC1 α x hx
  simp only [hpd, Fin.sum_univ_four] at h1 h2 ⊢
  linarith

theorem isZeroHomogOnCone_mul {A B : Spacetime4 → ℝ}
    (hAC1 : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hBC1 : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    (hA : IsZeroHomogOnCone A) (hB : IsZeroHomogOnCone B) :
    IsZeroHomogOnCone (fun x => A x * B x) := by
  intro x hx
  have h1 := hA x hx
  have h2 := hB x hx
  have hpd : ∀ α : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun y => A y * B y) α x =
        partialDerivWithin SelfSimilarDoubleCone A α x * B x +
          A x * partialDerivWithin SelfSimilarDoubleCone B α x :=
    fun α => partialDerivWithin_cone_mul_fn hAC1 hBC1 α x hx
  simp only [hpd, Fin.sum_univ_four] at h1 h2 ⊢
  linear_combination B x * h1 + A x * h2

theorem isZeroHomogOnCone_neg {A : Spacetime4 → ℝ}
    (hAC1 : ContDiffOn ℝ 1 A SelfSimilarDoubleCone) (hA : IsZeroHomogOnCone A) :
    IsZeroHomogOnCone (fun x => -A x) := by
  have hrew : (fun x => -A x) = fun x => (-1 : ℝ) * A x := by funext x; ring
  rw [hrew]
  exact isZeroHomogOnCone_mul contDiffOn_const hAC1 (isZeroHomogOnCone_const _) hA

theorem isZeroHomogOnCone_sub {A B : Spacetime4 → ℝ}
    (hAC1 : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hBC1 : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    (hA : IsZeroHomogOnCone A) (hB : IsZeroHomogOnCone B) :
    IsZeroHomogOnCone (fun x => A x - B x) := by
  have hrew : (fun x => A x - B x) = fun x => A x + -B x := by funext x; ring
  rw [hrew]
  exact isZeroHomogOnCone_add hAC1 hBC1.neg hA (isZeroHomogOnCone_neg hBC1 hB)

theorem isZeroHomogOnCone_incomingNullGen (α : Fin 4) :
    IsZeroHomogOnCone (fun x => incomingNullGen x α) := by
  refine fun x hx => ?_
  have hcont : ContinuousOn
      (fun y => ∑ κ : Fin 4, y κ *
        partialDerivWithin SelfSimilarDoubleCone (fun z => incomingNullGen z α) κ y)
      SelfSimilarDoubleCone :=
    continuousOn_finsetSum Finset.univ fun κ _ => (contDiffOn_coord 0 κ).continuousOn.mul
      (contDiffOn_partialDerivWithin_succ (n := 0) (contDiffOn_incomingNullGen 1 α) κ).continuousOn
  refine eqOn_selfSimilarDoubleCone_of_interior hcont continuousOn_const ?_ x hx
  intro y hy
  simp only [partialDerivWithin_eq_partialDeriv_on_interior _ _ hy, Fin.sum_univ_four]
  have hr_pos : 0 < spatialRadius y := Real.sqrt_pos.mpr hy.1
  have hr_ne : spatialRadius y ≠ 0 := ne_of_gt hr_pos
  have hr_sq : spatialRadius y ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 :=
    Real.sq_sqrt (le_of_lt hy.1)
  have hdr : DifferentiableAt ℝ spatialRadius y :=
    (contDiffAt_spatialRadius 1 hy.1).differentiableAt one_ne_zero
  fin_cases α
  · simp [incomingNullGen_zero, partialDeriv_const]
  · simp only [fin4_mk_one, incomingNullGen_one,
      partialDeriv_div_fn (differentiableAt_coord 1 y).fun_neg hdr hr_ne,
      partialDeriv_neg, partialDeriv_coord, partialDeriv_spatialRadius_eq _ hy.1,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hr_ne]; linear_combination -y 1 * hr_sq
  · simp only [fin4_mk_two, incomingNullGen_two,
      partialDeriv_div_fn (differentiableAt_coord 2 y).fun_neg hdr hr_ne,
      partialDeriv_neg, partialDeriv_coord, partialDeriv_spatialRadius_eq _ hy.1,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hr_ne]; linear_combination -y 2 * hr_sq
  · simp only [fin4_mk_three, incomingNullGen_three,
      partialDeriv_div_fn (differentiableAt_coord 3 y).fun_neg hdr hr_ne,
      partialDeriv_neg, partialDeriv_coord, partialDeriv_spatialRadius_eq _ hy.1,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hr_ne]; linear_combination -y 3 * hr_sq

theorem isZeroHomogOnCone_outgoingNullGen (α : Fin 4) :
    IsZeroHomogOnCone (fun x => outgoingNullGen x α) := by
  refine fun x hx => ?_
  have hcont : ContinuousOn
      (fun y => ∑ κ : Fin 4, y κ *
        partialDerivWithin SelfSimilarDoubleCone (fun z => outgoingNullGen z α) κ y)
      SelfSimilarDoubleCone :=
    continuousOn_finsetSum Finset.univ fun κ _ => (contDiffOn_coord 0 κ).continuousOn.mul
      (contDiffOn_partialDerivWithin_succ (n := 0) (contDiffOn_outgoingNullGen 1 α) κ).continuousOn
  refine eqOn_selfSimilarDoubleCone_of_interior hcont continuousOn_const ?_ x hx
  intro y hy
  simp only [partialDerivWithin_eq_partialDeriv_on_interior _ _ hy, Fin.sum_univ_four]
  have hr_pos : 0 < spatialRadius y := Real.sqrt_pos.mpr hy.1
  have hr_ne : spatialRadius y ≠ 0 := ne_of_gt hr_pos
  have hr_sq : spatialRadius y ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 :=
    Real.sq_sqrt (le_of_lt hy.1)
  have hdr : DifferentiableAt ℝ spatialRadius y :=
    (contDiffAt_spatialRadius 1 hy.1).differentiableAt one_ne_zero
  fin_cases α
  · simp [outgoingNullGen_zero, partialDeriv_const]
  · simp only [fin4_mk_one, outgoingNullGen_one,
      partialDeriv_div_fn (differentiableAt_coord 1 y) hdr hr_ne,
      partialDeriv_coord, partialDeriv_spatialRadius_eq _ hy.1,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hr_ne]; linear_combination y 1 * hr_sq
  · simp only [fin4_mk_two, outgoingNullGen_two,
      partialDeriv_div_fn (differentiableAt_coord 2 y) hdr hr_ne,
      partialDeriv_coord, partialDeriv_spatialRadius_eq _ hy.1,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hr_ne]; linear_combination y 2 * hr_sq
  · simp only [fin4_mk_three, outgoingNullGen_three,
      partialDeriv_div_fn (differentiableAt_coord 3 y) hdr hr_ne,
      partialDeriv_coord, partialDeriv_spatialRadius_eq _ hy.1,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hr_ne]; linear_combination y 3 * hr_sq

theorem isZeroHomogOnCone_sphereProjVec (i : Fin 3) (α : Fin 4) :
    IsZeroHomogOnCone (fun x => sphereProjVec i x α) := by
  refine fun x hx => ?_
  have hcont : ContinuousOn
      (fun y => ∑ κ : Fin 4, y κ *
        partialDerivWithin SelfSimilarDoubleCone (fun z => sphereProjVec i z α) κ y)
      SelfSimilarDoubleCone :=
    continuousOn_finsetSum Finset.univ fun κ _ => (contDiffOn_coord 0 κ).continuousOn.mul
      (contDiffOn_partialDerivWithin_succ (n := 0) (contDiffOn_sphereProjVec 1 i α) κ).continuousOn
  refine eqOn_selfSimilarDoubleCone_of_interior hcont continuousOn_const ?_ x hx
  intro y hy
  simp only [partialDerivWithin_eq_partialDeriv_on_interior _ _ hy, Fin.sum_univ_four]
  have hr2_ne : spatialRadiusSq y ≠ 0 := ne_of_gt (show 0 < spatialRadiusSq y from hy.1)
  have hdr2 : DifferentiableAt ℝ spatialRadiusSq y :=
    (contDiffAt_spatialRadiusSq 1 y).differentiableAt one_ne_zero
  have hinv_r2 : DifferentiableAt ℝ (fun z => (spatialRadiusSq z)⁻¹) y :=
    ((contDiffAt_spatialRadiusSq 1 y).inv hr2_ne).differentiableAt one_ne_zero
  have hq : ∀ m n : Fin 4, DifferentiableAt ℝ (fun z => z m * z n / spatialRadiusSq z) y := by
    intro m n
    have hr : (fun z : Spacetime4 => z m * z n / spatialRadiusSq z) =
        fun z => (z m * z n) * (spatialRadiusSq z)⁻¹ := by funext z; rw [div_eq_mul_inv]
    rw [hr]
    exact ((differentiableAt_coord m y).fun_mul (differentiableAt_coord n y)).fun_mul hinv_r2
  by_cases h0 : α = 0
  · subst h0
    have hc : (fun z => sphereProjVec i z 0) = fun _ => 0 := funext fun z => sphereProjVec_zero i z
    rw [hc]; simp [partialDeriv_const]
  · rcases Fin.exists_succ_eq.mpr h0 with ⟨j, rfl⟩
    have hrew : (fun z => sphereProjVec i z j.succ) =
        fun z => (if j = i then (1 : ℝ) else 0) - z i.succ * z j.succ / spatialRadiusSq z :=
      funext fun z => sphereProjVec_succ i j z
    have hpd_κ : ∀ κ : Fin 4,
        partialDeriv (fun z => (if j = i then (1 : ℝ) else 0) -
          z i.succ * z j.succ / spatialRadiusSq z) κ y =
        -((partialDeriv (fun z => z i.succ) κ y * y j.succ +
            y i.succ * partialDeriv (fun z => z j.succ) κ y) * spatialRadiusSq y -
          (y i.succ * y j.succ) * partialDeriv spatialRadiusSq κ y) /
          (spatialRadiusSq y ^ 2) := by
      intro κ
      rw [partialDeriv_sub (differentiableAt_const _) (hq i.succ j.succ) κ,
        partialDeriv_const, zero_sub,
        partialDeriv_div_fn ((differentiableAt_coord i.succ y).fun_mul (differentiableAt_coord j.succ y)) hdr2 hr2_ne κ,
        partialDeriv_mul (differentiableAt_coord i.succ y) (differentiableAt_coord j.succ y) κ,
        neg_div]
    rw [hrew, hpd_κ 0, hpd_κ 1, hpd_κ 2, hpd_κ 3]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
         fin3_succ_zero, fin3_succ_one, fin3_succ_two]
       simp only [partialDeriv_coord, partialDeriv_spatialRadiusSq_eq,
         Fin.isValue, Fin.reduceEq, ↓reduceIte]
       unfold spatialRadiusSq at hr2_ne ⊢
       field_simp [hr2_ne]
       ring)

theorem isZeroHomogOnCone_entry_of_perturbation {n : ℕ} {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation n H) (μ ν : Fin 4) :
    IsZeroHomogOnCone (fun x => H x μ ν) := by
  intro x hx
  have hlie := congrFun (congrFun (hH.homog x hx) μ) ν
  rw [lieDerivMetricWithin_homotheticVec_apply H (uniqueDiffOn_selfSimilarDoubleCone x hx) μ ν]
    at hlie
  simp only [Matrix.smul_apply, smul_eq_mul] at hlie
  linarith

theorem isZeroHomogOnCone_bilinearEval {M : Spacetime4 → MetricTensor4}
    {V W : Spacetime4 → Spacetime4}
    (hMC1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun x => M x μ ν) SelfSimilarDoubleCone)
    (hVC1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun x => V x μ) SelfSimilarDoubleCone)
    (hWC1 : ∀ ν : Fin 4, ContDiffOn ℝ 1 (fun x => W x ν) SelfSimilarDoubleCone)
    (hM : ∀ μ ν : Fin 4, IsZeroHomogOnCone (fun x => M x μ ν))
    (hV : ∀ μ : Fin 4, IsZeroHomogOnCone (fun x => V x μ))
    (hW : ∀ ν : Fin 4, IsZeroHomogOnCone (fun x => W x ν)) :
    IsZeroHomogOnCone (fun x => bilinearEval (M x) (V x) (W x)) := by
  have hterm : ∀ μ ν : Fin 4,
      IsZeroHomogOnCone (fun x => (V x μ * M x μ ν) * W x ν) := fun μ ν =>
    isZeroHomogOnCone_mul ((hVC1 μ).mul (hMC1 μ ν)) (hWC1 ν)
      (isZeroHomogOnCone_mul (hVC1 μ) (hMC1 μ ν) (hV μ) (hM μ ν)) (hW ν)
  have htc1 : ∀ μ ν : Fin 4,
      ContDiffOn ℝ 1 (fun x => (V x μ * M x μ ν) * W x ν) SelfSimilarDoubleCone :=
    fun μ ν => ((hVC1 μ).mul (hMC1 μ ν)).mul (hWC1 ν)
  have hrow : ∀ μ : Fin 4,
      IsZeroHomogOnCone (fun x => ∑ ν : Fin 4, (V x μ * M x μ ν) * W x ν) := by
    intro μ
    have hr : (fun x => ∑ ν : Fin 4, (V x μ * M x μ ν) * W x ν) =
        fun x => (((V x μ * M x μ 0) * W x 0 + (V x μ * M x μ 1) * W x 1) +
          (V x μ * M x μ 2) * W x 2) + (V x μ * M x μ 3) * W x 3 := by
      funext x; rw [Fin.sum_univ_four]
    rw [hr]
    exact isZeroHomogOnCone_add (((htc1 μ 0).add (htc1 μ 1)).add (htc1 μ 2)) (htc1 μ 3)
      (isZeroHomogOnCone_add ((htc1 μ 0).add (htc1 μ 1)) (htc1 μ 2)
        (isZeroHomogOnCone_add (htc1 μ 0) (htc1 μ 1) (hterm μ 0) (hterm μ 1)) (hterm μ 2))
      (hterm μ 3)
  have hrc1 : ∀ μ : Fin 4,
      ContDiffOn ℝ 1 (fun x => ∑ ν : Fin 4, (V x μ * M x μ ν) * W x ν) SelfSimilarDoubleCone :=
    fun μ => ContDiffOn.sum fun ν _ => htc1 μ ν
  have htot : (fun x => bilinearEval (M x) (V x) (W x)) =
      fun x => (((∑ ν, (V x 0 * M x 0 ν) * W x ν) + (∑ ν, (V x 1 * M x 1 ν) * W x ν)) +
        (∑ ν, (V x 2 * M x 2 ν) * W x ν)) + (∑ ν, (V x 3 * M x 3 ν) * W x ν) := by
    funext x; unfold bilinearEval; rw [Fin.sum_univ_four]
  rw [htot]
  exact isZeroHomogOnCone_add (((hrc1 0).add (hrc1 1)).add (hrc1 2)) (hrc1 3)
    (isZeroHomogOnCone_add ((hrc1 0).add (hrc1 1)) (hrc1 2)
      (isZeroHomogOnCone_add (hrc1 0) (hrc1 1) (hrow 0) (hrow 1)) (hrow 2))
    (hrow 3)

theorem isZeroHomogOnCone_dnAlpha {n : ℕ} (hn : 1 ≤ n) {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation n H) :
    IsZeroHomogOnCone (dnAlpha H) := by
  have hc1 : ∀ μ ν, ContDiffOn ℝ 1 (fun x => H x μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (hH.cn μ ν).of_le (by exact_mod_cast hn)
  exact isZeroHomogOnCone_mul contDiffOn_const
    (contDiffOn_bilinearEval hc1 (contDiffOn_incomingNullGen 1) (contDiffOn_outgoingNullGen 1))
    (isZeroHomogOnCone_const _)
    (isZeroHomogOnCone_bilinearEval hc1 (contDiffOn_incomingNullGen 1) (contDiffOn_outgoingNullGen 1)
      (isZeroHomogOnCone_entry_of_perturbation hH)
      isZeroHomogOnCone_incomingNullGen isZeroHomogOnCone_outgoingNullGen)

theorem isZeroHomogOnCone_dnQvv {n : ℕ} (hn : 1 ≤ n) {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation n H) :
    IsZeroHomogOnCone (dnQvv H) := by
  have hc1 : ∀ μ ν, ContDiffOn ℝ 1 (fun x => H x μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (hH.cn μ ν).of_le (by exact_mod_cast hn)
  exact isZeroHomogOnCone_bilinearEval hc1 (contDiffOn_outgoingNullGen 1)
    (contDiffOn_outgoingNullGen 1) (isZeroHomogOnCone_entry_of_perturbation hH)
    isZeroHomogOnCone_outgoingNullGen isZeroHomogOnCone_outgoingNullGen

theorem isZeroHomogOnCone_dnShift {n : ℕ} (hn : 1 ≤ n) {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation n H) (i : Fin 3) :
    IsZeroHomogOnCone (dnShift H i) := by
  have hc1 : ∀ μ ν, ContDiffOn ℝ 1 (fun x => H x μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (hH.cn μ ν).of_le (by exact_mod_cast hn)
  exact isZeroHomogOnCone_neg
    (contDiffOn_bilinearEval hc1 (contDiffOn_outgoingNullGen 1) (contDiffOn_sphereProjVec 1 i))
    (isZeroHomogOnCone_bilinearEval hc1 (contDiffOn_outgoingNullGen 1) (contDiffOn_sphereProjVec 1 i)
      (isZeroHomogOnCone_entry_of_perturbation hH)
      isZeroHomogOnCone_outgoingNullGen (isZeroHomogOnCone_sphereProjVec i))

theorem isZeroHomogOnCone_dnSphereMat {n : ℕ} (hn : 1 ≤ n) {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation n H) (i j : Fin 3) :
    IsZeroHomogOnCone (dnSphereMat H i j) := by
  have hc1 : ∀ μ ν, ContDiffOn ℝ 1 (fun x => H x μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (hH.cn μ ν).of_le (by exact_mod_cast hn)
  exact isZeroHomogOnCone_bilinearEval hc1 (contDiffOn_sphereProjVec 1 i)
    (contDiffOn_sphereProjVec 1 j) (isZeroHomogOnCone_entry_of_perturbation hH)
    (isZeroHomogOnCone_sphereProjVec i) (isZeroHomogOnCone_sphereProjVec j)

theorem isZeroHomogOnCone_dnTrG {n : ℕ} (hn : 1 ≤ n) {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation n H) :
    IsZeroHomogOnCone (dnTrG H) := by
  have hc1 : ∀ μ ν, ContDiffOn ℝ 1 (fun x => H x μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (hH.cn μ ν).of_le (by exact_mod_cast hn)
  have hrew : dnTrG H = fun x =>
      (dnSphereMat H 0 0 x + dnSphereMat H 1 1 x) + dnSphereMat H 2 2 x := by
    funext x; unfold dnTrG; rw [Fin.sum_univ_three]
  rw [hrew]
  exact isZeroHomogOnCone_add
    ((contDiffOn_dnSphereMat hc1 0 0).add (contDiffOn_dnSphereMat hc1 1 1))
    (contDiffOn_dnSphereMat hc1 2 2)
    (isZeroHomogOnCone_add (contDiffOn_dnSphereMat hc1 0 0) (contDiffOn_dnSphereMat hc1 1 1)
      (isZeroHomogOnCone_dnSphereMat hn hH 0 0) (isZeroHomogOnCone_dnSphereMat hn hH 1 1))
    (isZeroHomogOnCone_dnSphereMat hn hH 2 2)

theorem isZeroHomogOnCone_dnGamma {n : ℕ} (hn : 1 ≤ n) {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation n H) (i j : Fin 3) :
    IsZeroHomogOnCone (dnGamma H i j) := by
  have hc1 : ∀ μ ν, ContDiffOn ℝ 1 (fun x => H x μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (hH.cn μ ν).of_le (by exact_mod_cast hn)
  exact isZeroHomogOnCone_sub (contDiffOn_dnSphereMat hc1 i j)
    ((contDiffOn_const.mul (contDiffOn_dnTrG hc1)).mul (contDiffOn_sphereProjVec 1 i j.succ))
    (isZeroHomogOnCone_dnSphereMat hn hH i j)
    (isZeroHomogOnCone_mul (contDiffOn_const.mul (contDiffOn_dnTrG hc1))
      (contDiffOn_sphereProjVec 1 i j.succ)
      (isZeroHomogOnCone_mul contDiffOn_const (contDiffOn_dnTrG hc1)
        (isZeroHomogOnCone_const _) (isZeroHomogOnCone_dnTrG hn hH))
      (isZeroHomogOnCone_sphereProjVec i j.succ))

/-- Spatial partial derivative decomposition on `UnitRadiusDoubleConeSlice` for any `0`-homogeneous
scalar field `F`: `∂^W_{i+1} F(x) = -x₀ x_{i+1} ∂^W_0 F(x) + P_i^W F(x)`. -/
theorem partialDerivWithin_succ_eq_on_unitSlice {F : Spacetime4 → ℝ}
    (hHom : IsZeroHomogOnCone F) {x : Spacetime4}
    (hx : x ∈ UnitRadiusDoubleConeSlice) (i : Fin 3) :
    partialDerivWithin SelfSimilarDoubleCone F i.succ x =
      -x 0 * x i.succ * dtWithin F x + sphereProjDerivWithin i F x := by
  have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  have heul := hHom x hx_cone
  rw [Fin.sum_univ_four] at heul
  unfold sphereProjDerivWithin dtWithin
  rw [Fin.sum_univ_four]
  simp only [sphereProjVec_zero, zero_mul, zero_add]
  change _ = -x 0 * x i.succ * partialDerivWithin SelfSimilarDoubleCone F 0 x +
    (sphereProjVec i x (0 : Fin 3).succ * partialDerivWithin SelfSimilarDoubleCone F 1 x +
      sphereProjVec i x (1 : Fin 3).succ * partialDerivWithin SelfSimilarDoubleCone F 2 x +
      sphereProjVec i x (2 : Fin 3).succ * partialDerivWithin SelfSimilarDoubleCone F 3 x)
  simp only [sphereProjVec_succ, hx.1, div_one]
  fin_cases i
  · simp only [fin3_mk_zero, fin3_succ_zero, fin3_succ_one, fin3_succ_two,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    linear_combination x 1 * heul
  · simp only [fin3_mk_one, fin3_succ_zero, fin3_succ_one, fin3_succ_two,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    linear_combination x 2 * heul
  · simp only [fin3_mk_two, fin3_succ_zero, fin3_succ_one, fin3_succ_two,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    linear_combination x 3 * heul

/-- Value + gradient + Hessian `2`-jet bundle at a point `x : Spacetime4`. -/
structure Jet2Val where
  v : ℝ
  g : Fin 4 → ℝ
  h : Fin 4 → Fin 4 → ℝ

def symmHessTable (fh00 fh01 fh02 fh03 fh11 fh12 fh13 fh22 fh23 fh33 : ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  fin4Select
    (fin4Select fh00 fh01 fh02 fh03)
    (fin4Select fh01 fh11 fh12 fh13)
    (fin4Select fh02 fh12 fh22 fh23)
    (fin4Select fh03 fh13 fh23 fh33)

def Jet2Val.const (c : ℝ) : Jet2Val :=
  ⟨c, fun _ => 0, fun _ _ => 0⟩

def Jet2Val.coord (x : Spacetime4) (μ : Fin 4) : Jet2Val :=
  ⟨x μ,
   fin4Select (if μ = 0 then 1 else 0) (if μ = 1 then 1 else 0)
     (if μ = 2 then 1 else 0) (if μ = 3 then 1 else 0),
   fun _ _ => 0⟩

def Jet2Val.add (A B : Jet2Val) : Jet2Val :=
  ⟨A.v + B.v, fun α => A.g α + B.g α, fun α β => A.h α β + B.h α β⟩

def Jet2Val.smul (c : ℝ) (A : Jet2Val) : Jet2Val :=
  ⟨c * A.v, fun α => c * A.g α, fun α β => c * A.h α β⟩

def Jet2Val.mul (A B : Jet2Val) : Jet2Val :=
  ⟨A.v * B.v,
   fun α => A.g α * B.v + A.v * B.g α,
   fun α β => A.h α β * B.v + A.g α * B.g β + A.g β * B.g α + A.v * B.h α β⟩

def Jet2Val.invR (x : Spacetime4) : Jet2Val :=
  ⟨1,
   fin4Select 0 (-x 1) (-x 2) (-x 3),
   symmHessTable 0 0 0 0
     (3 * x 1 ^ 2 - 1) (3 * x 1 * x 2) (3 * x 1 * x 3)
     (3 * x 2 ^ 2 - 1) (3 * x 2 * x 3)
     (3 * x 3 ^ 2 - 1)⟩

def Jet2Val.unitDir (x : Spacetime4) (i : Fin 3) : Jet2Val :=
  (Jet2Val.coord x i.succ).mul (Jet2Val.invR x)

def Jet2Val.du (x : Spacetime4) (μ : Fin 4) : Jet2Val :=
  fin4Select (Jet2Val.const (1 / 2 : ℝ))
    (Jet2Val.smul (-(1 / 2 : ℝ)) (Jet2Val.unitDir x 0))
    (Jet2Val.smul (-(1 / 2 : ℝ)) (Jet2Val.unitDir x 1))
    (Jet2Val.smul (-(1 / 2 : ℝ)) (Jet2Val.unitDir x 2)) μ

def Jet2Val.dv (x : Spacetime4) (μ : Fin 4) : Jet2Val :=
  fin4Select (Jet2Val.const (1 / 2 : ℝ))
    (Jet2Val.smul (1 / 2 : ℝ) (Jet2Val.unitDir x 0))
    (Jet2Val.smul (1 / 2 : ℝ) (Jet2Val.unitDir x 1))
    (Jet2Val.smul (1 / 2 : ℝ) (Jet2Val.unitDir x 2)) μ

def Jet2Val.projMat (x : Spacetime4) (i j : Fin 3) : Jet2Val :=
  (Jet2Val.const (if i = j then 1 else 0)).add
    (Jet2Val.smul (-1 : ℝ) ((Jet2Val.unitDir x i).mul (Jet2Val.unitDir x j)))

/-- Ambient `2`-jet certificate for `f` at `x`. -/
structure HasJet2At (x : Spacetime4) (f : Spacetime4 → ℝ) (J : Jet2Val) : Prop where
  c2 : ContDiffAt ℝ 2 f x
  val : f x = J.v
  d1 : ∀ α : Fin 4, partialDeriv f α x = J.g α
  d2 : ∀ α β : Fin 4, partialDeriv (fun y => partialDeriv f α y) β x = J.h α β

theorem HasJet2At.diff1 {x : Spacetime4} {f : Spacetime4 → ℝ} {J : Jet2Val}
    (hf : HasJet2At x f J) : DifferentiableAt ℝ f x :=
  hf.c2.differentiableAt (by norm_num)

theorem HasJet2At.diff_pd {x : Spacetime4} {f : Spacetime4 → ℝ} {J : Jet2Val}
    (hf : HasJet2At x f J) (α : Fin 4) :
    DifferentiableAt ℝ (fun y => partialDeriv f α y) x := by
  let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single α (1 : ℝ))
  exact L.differentiableAt.comp x
    ((hf.c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

theorem HasJet2At.const (x : Spacetime4) (c : ℝ) :
    HasJet2At x (fun _ => c) (Jet2Val.const c) where
  c2 := contDiffAt_const
  val := rfl
  d1 := fun α => partialDeriv_const c α x
  d2 := fun α β => by
    have h0 : (fun y => partialDeriv (fun _ : Spacetime4 => c) α y) = fun _ => 0 :=
      funext fun y => partialDeriv_const c α y
    rw [h0, partialDeriv_const]; rfl

theorem HasJet2At.coord (x : Spacetime4) (μ : Fin 4) :
    HasJet2At x (fun y => y μ) (Jet2Val.coord x μ) where
  c2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.contDiffAt
  val := rfl
  d1 := fun α => by
    rw [partialDeriv_coord]
    fin_cases α <;> fin_cases μ <;> rfl
  d2 := fun α β => by
    have h0 : (fun y : Spacetime4 => partialDeriv (fun z : Spacetime4 => z μ) α y) =
        fun _ => if α = μ then 1 else 0 :=
      funext fun y => partialDeriv_coord μ α y
    rw [h0, partialDeriv_const]; rfl

theorem HasJet2At.add {x : Spacetime4} {f₁ f₂ : Spacetime4 → ℝ} {J₁ J₂ : Jet2Val}
    (h₁ : HasJet2At x f₁ J₁) (h₂ : HasJet2At x f₂ J₂) :
    HasJet2At x (fun y => f₁ y + f₂ y) (J₁.add J₂) where
  c2 := h₁.c2.add h₂.c2
  val := by dsimp [Jet2Val.add]; rw [h₁.val, h₂.val]
  d1 := fun α => by dsimp [Jet2Val.add]; rw [partialDeriv_add h₁.diff1 h₂.diff1 α, h₁.d1 α, h₂.d1 α]
  d2 := fun α β => by
    dsimp [Jet2Val.add]
    have hev : (fun y => partialDeriv (fun z => f₁ z + f₂ z) α y) =ᶠ[𝓝 x]
        fun y => partialDeriv f₁ α y + partialDeriv f₂ α y := by
      filter_upwards [h₁.c2.eventually (by simp), h₂.c2.eventually (by simp)] with y hy1 hy2
      exact partialDeriv_add (hy1.differentiableAt (by norm_num))
        (hy2.differentiableAt (by norm_num)) α
    rw [partialDeriv, hev.fderiv_eq, ← partialDeriv,
      partialDeriv_add (h₁.diff_pd α) (h₂.diff_pd α) β, h₁.d2 α β, h₂.d2 α β]

theorem HasJet2At.smul_const {x : Spacetime4} (c : ℝ) {f : Spacetime4 → ℝ} {J : Jet2Val}
    (h : HasJet2At x f J) :
    HasJet2At x (fun y => c * f y) (J.smul c) where
  c2 := contDiffAt_const.mul h.c2
  val := by dsimp [Jet2Val.smul]; rw [h.val]
  d1 := fun α => by dsimp [Jet2Val.smul]; rw [partialDeriv_const_mul c h.diff1 α, h.d1 α]
  d2 := fun α β => by
    dsimp [Jet2Val.smul]
    have hev : (fun y => partialDeriv (fun z => c * f z) α y) =ᶠ[𝓝 x]
        fun y => c * partialDeriv f α y := by
      filter_upwards [h.c2.eventually (by simp)] with y hy
      exact partialDeriv_const_mul c (hy.differentiableAt (by norm_num)) α
    rw [partialDeriv, hev.fderiv_eq, ← partialDeriv,
      partialDeriv_const_mul c (h.diff_pd α) β, h.d2 α β]

theorem HasJet2At.mul {x : Spacetime4} {f₁ f₂ : Spacetime4 → ℝ} {J₁ J₂ : Jet2Val}
    (h₁ : HasJet2At x f₁ J₁) (h₂ : HasJet2At x f₂ J₂) :
    HasJet2At x (fun y => f₁ y * f₂ y) (J₁.mul J₂) where
  c2 := h₁.c2.mul h₂.c2
  val := by dsimp [Jet2Val.mul]; rw [h₁.val, h₂.val]
  d1 := fun α => by
    dsimp [Jet2Val.mul]
    rw [partialDeriv_mul h₁.diff1 h₂.diff1 α, h₁.d1 α, h₂.d1 α, h₁.val, h₂.val]
  d2 := fun α β => by
    dsimp [Jet2Val.mul]
    have hev : (fun y => partialDeriv (fun z => f₁ z * f₂ z) α y) =ᶠ[𝓝 x]
        fun y => partialDeriv f₁ α y * f₂ y + f₁ y * partialDeriv f₂ α y := by
      filter_upwards [h₁.c2.eventually (by simp), h₂.c2.eventually (by simp)] with y hy1 hy2
      exact partialDeriv_mul (hy1.differentiableAt (by norm_num))
        (hy2.differentiableAt (by norm_num)) α
    rw [partialDeriv, hev.fderiv_eq, ← partialDeriv,
      partialDeriv_add ((h₁.diff_pd α).fun_mul h₂.diff1) (h₁.diff1.fun_mul (h₂.diff_pd α)) β,
      partialDeriv_mul (h₁.diff_pd α) h₂.diff1 β,
      partialDeriv_mul h₁.diff1 (h₂.diff_pd α) β,
      h₁.val, h₂.val, h₁.d1 α, h₂.d1 α, h₁.d1 β, h₂.d1 β, h₁.d2 α β, h₂.d2 α β]
    ring

theorem HasJet2At.congr_nhds {x : Spacetime4} {f₁ f₂ : Spacetime4 → ℝ} {J : Jet2Val}
    (h : HasJet2At x f₁ J) (hev : f₂ =ᶠ[𝓝 x] f₁) :
    HasJet2At x f₂ J where
  c2 := h.c2.congr_of_eventuallyEq hev
  val := (hev.self_of_nhds).trans h.val
  d1 := fun α => by rw [partialDeriv, hev.fderiv_eq, ← partialDeriv, h.d1 α]
  d2 := fun α β => by
    have hev1 : (fun y => partialDeriv f₂ α y) =ᶠ[𝓝 x] fun y => partialDeriv f₁ α y := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      rw [partialDeriv, hy.fderiv_eq, ← partialDeriv]
    rw [partialDeriv, hev1.fderiv_eq, ← partialDeriv, h.d2 α β]

theorem HasJet2At.eq_zero_of_eventually_zero {x : Spacetime4} {f : Spacetime4 → ℝ} {J : Jet2Val}
    (h : HasJet2At x f J) (hev : f =ᶠ[𝓝 x] fun _ => (0 : ℝ)) :
    J.v = 0 ∧ (∀ α : Fin 4, J.g α = 0) ∧ (∀ α β : Fin 4, J.h α β = 0) := by
  have h0 : HasJet2At x f (Jet2Val.const 0) := (HasJet2At.const x 0).congr_nhds hev
  exact ⟨h.val.symm.trans h0.val,
    fun α => (h.d1 α).symm.trans (h0.d1 α),
    fun α β => (h.d2 α β).symm.trans (h0.d2 α β)⟩

def Jet2Val.ofScalarSymm (F : Spacetime4 → ℝ) (x : Spacetime4) : Jet2Val :=
  ⟨F x,
   fin4Select (partialDeriv F 0 x) (partialDeriv F 1 x)
     (partialDeriv F 2 x) (partialDeriv F 3 x),
   symmHessTable
     (partialDeriv (fun y => partialDeriv F 0 y) 0 x)
     (partialDeriv (fun y => partialDeriv F 0 y) 1 x)
     (partialDeriv (fun y => partialDeriv F 0 y) 2 x)
     (partialDeriv (fun y => partialDeriv F 0 y) 3 x)
     (partialDeriv (fun y => partialDeriv F 1 y) 1 x)
     (partialDeriv (fun y => partialDeriv F 1 y) 2 x)
     (partialDeriv (fun y => partialDeriv F 1 y) 3 x)
     (partialDeriv (fun y => partialDeriv F 2 y) 2 x)
     (partialDeriv (fun y => partialDeriv F 2 y) 3 x)
     (partialDeriv (fun y => partialDeriv F 3 y) 3 x)⟩

theorem HasJet2At.of_c2_symm {x : Spacetime4} {F : Spacetime4 → ℝ}
    (hF : ContDiffAt ℝ 2 F x) :
    HasJet2At x F (Jet2Val.ofScalarSymm F x) where
  c2 := hF
  val := rfl
  d1 := fun α => by fin_cases α <;> rfl
  d2 := fun α β => by
    fin_cases α <;> fin_cases β <;>
      simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
        Jet2Val.ofScalarSymm, symmHessTable,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    · exact partialDeriv_comm_of_contDiffAt hF 1 0
    · exact partialDeriv_comm_of_contDiffAt hF 2 0
    · exact partialDeriv_comm_of_contDiffAt hF 2 1
    · exact partialDeriv_comm_of_contDiffAt hF 3 0
    · exact partialDeriv_comm_of_contDiffAt hF 3 1
    · exact partialDeriv_comm_of_contDiffAt hF 3 2

theorem HasJet2At.inv_spatialRadius_unit {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (hr2 : spatialRadiusSq x = 1) :
    HasJet2At x (fun y => (spatialRadius y)⁻¹) (Jet2Val.invR x) := by
  have hr_x : spatialRadius x = 1 := by simp [spatialRadius, hr2]
  have hc2 : ContDiffAt ℝ 2 (fun y => (spatialRadius y)⁻¹) x :=
    (contDiffAt_spatialRadius 2 hx).inv (by rw [hr_x]; norm_num)
  have hrew_fn : (fun y : Spacetime4 => (spatialRadius y)⁻¹) =
      fun y => (1 : ℝ) / spatialRadius y := by funext y; ring
  have hd1_all : ∀ y ∈ SpatialNonzero, ∀ α : Fin 4,
      partialDeriv (fun z => (spatialRadius z)⁻¹) α y =
        if α = 0 then 0 else -y α / (spatialRadiusSq y * spatialRadius y) := by
    intro y hy α
    have hry_ne : spatialRadius y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
    have hry_sq : spatialRadius y ^ 2 = spatialRadiusSq y := Real.sq_sqrt (le_of_lt hy)
    rw [hrew_fn, partialDeriv_div_fn (differentiableAt_const 1)
      ((contDiffAt_spatialRadius 1 hy).differentiableAt one_ne_zero) hry_ne α,
      partialDeriv_const, zero_mul, zero_sub, partialDeriv_spatialRadius_eq α hy]
    split_ifs with h0
    · simp
    · have hy_ne : spatialRadiusSq y ≠ 0 := ne_of_gt (show 0 < spatialRadiusSq y from hy)
      field_simp [hry_ne, hy_ne]
      rw [hry_sq]
  refine ⟨hc2, by dsimp [Jet2Val.invR]; rw [hr_x, inv_one], ?_, ?_⟩
  · intro α
    dsimp [Jet2Val.invR]
    rw [hd1_all x hx α, hr2, hr_x, one_mul, div_one]
    fin_cases α <;> rfl
  · intro α β
    dsimp [Jet2Val.invR]
    have hev : (fun y => partialDeriv (fun z => (spatialRadius z)⁻¹) α y) =ᶠ[𝓝 x]
        fun y => if α = 0 then (0 : ℝ) else -y α / (spatialRadiusSq y * spatialRadius y) := by
      filter_upwards [isOpen_spatialNonzero.mem_nhds hx] with y hy
      exact hd1_all y hy α
    rw [partialDeriv, hev.fderiv_eq, ← partialDeriv]
    fin_cases α
    · simp only [fin4_mk_zero, ↓reduceIte, partialDeriv_const]
      fin_cases β <;> rfl
    all_goals
      simp only [fin4_mk_one, fin4_mk_two, fin4_mk_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have hd_r2 : DifferentiableAt ℝ spatialRadiusSq x :=
        (contDiffAt_spatialRadiusSq 1 x).differentiableAt one_ne_zero
      have hd_r : DifferentiableAt ℝ spatialRadius x :=
        (contDiffAt_spatialRadius 1 hx).differentiableAt one_ne_zero
      have hden_ne : spatialRadiusSq x * spatialRadius x ≠ 0 := by
        rw [hr2, hr_x]; norm_num
      rw [partialDeriv_div_fn (differentiableAt_coord _ x).fun_neg (hd_r2.fun_mul hd_r) hden_ne β,
        partialDeriv_neg, partialDeriv_mul hd_r2 hd_r β,
        partialDeriv_coord, partialDeriv_spatialRadiusSq_eq, partialDeriv_spatialRadius_eq β hx,
        hr2, hr_x]
      fin_cases β <;>
        (simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
          symmHessTable, fin4Select_zero, fin4Select_one,
          fin4Select_two, fin4Select_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
         ring)

theorem HasJet2At.du_unit {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (hr2 : spatialRadiusSq x = 1) (μ : Fin 4) :
    HasJet2At x (fun y => duCovec y μ) (Jet2Val.du x μ) := by
  fin_cases μ
  · exact HasJet2At.const x (1 / 2 : ℝ)
  · simp only [fin4_mk_one]
    have hr : (fun y => duCovec y 1) =
        fun y => -(1 / 2 : ℝ) * (y 1 * (spatialRadius y)⁻¹) := by
      funext y; simp [duCovec]; ring
    rw [hr]
    exact HasJet2At.smul_const (-(1 / 2 : ℝ))
      ((HasJet2At.coord x 1).mul (HasJet2At.inv_spatialRadius_unit hx hr2))
  · simp only [fin4_mk_two]
    have hr : (fun y => duCovec y 2) =
        fun y => -(1 / 2 : ℝ) * (y 2 * (spatialRadius y)⁻¹) := by
      funext y; simp [duCovec]; ring
    rw [hr]
    exact HasJet2At.smul_const (-(1 / 2 : ℝ))
      ((HasJet2At.coord x 2).mul (HasJet2At.inv_spatialRadius_unit hx hr2))
  · simp only [fin4_mk_three]
    have hr : (fun y => duCovec y 3) =
        fun y => -(1 / 2 : ℝ) * (y 3 * (spatialRadius y)⁻¹) := by
      funext y; simp [duCovec]; ring
    rw [hr]
    exact HasJet2At.smul_const (-(1 / 2 : ℝ))
      ((HasJet2At.coord x 3).mul (HasJet2At.inv_spatialRadius_unit hx hr2))

theorem HasJet2At.dv_unit {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (hr2 : spatialRadiusSq x = 1) (μ : Fin 4) :
    HasJet2At x (fun y => dvCovec y μ) (Jet2Val.dv x μ) := by
  fin_cases μ
  · exact HasJet2At.const x (1 / 2 : ℝ)
  · simp only [fin4_mk_one]
    have hr : (fun y => dvCovec y 1) =
        fun y => (1 / 2 : ℝ) * (y 1 * (spatialRadius y)⁻¹) := by
      funext y; simp [dvCovec]; ring
    rw [hr]
    exact HasJet2At.smul_const (1 / 2 : ℝ)
      ((HasJet2At.coord x 1).mul (HasJet2At.inv_spatialRadius_unit hx hr2))
  · simp only [fin4_mk_two]
    have hr : (fun y => dvCovec y 2) =
        fun y => (1 / 2 : ℝ) * (y 2 * (spatialRadius y)⁻¹) := by
      funext y; simp [dvCovec]; ring
    rw [hr]
    exact HasJet2At.smul_const (1 / 2 : ℝ)
      ((HasJet2At.coord x 2).mul (HasJet2At.inv_spatialRadius_unit hx hr2))
  · simp only [fin4_mk_three]
    have hr : (fun y => dvCovec y 3) =
        fun y => (1 / 2 : ℝ) * (y 3 * (spatialRadius y)⁻¹) := by
      funext y; simp [dvCovec]; ring
    rw [hr]
    exact HasJet2At.smul_const (1 / 2 : ℝ)
      ((HasJet2At.coord x 3).mul (HasJet2At.inv_spatialRadius_unit hx hr2))

theorem HasJet2At.projMat_unit {x : Spacetime4}
    (hx : x ∈ SpatialNonzero) (hr2 : spatialRadiusSq x = 1) (i j : Fin 3) :
    HasJet2At x (fun y => sphereProjVec i y j.succ) (Jet2Val.projMat x i j) := by
  have hev : (fun y => sphereProjVec i y j.succ) =ᶠ[𝓝 x]
      fun y => (if i = j then (1 : ℝ) else 0) +
        (-1 : ℝ) * ((y i.succ * (spatialRadius y)⁻¹) * (y j.succ * (spatialRadius y)⁻¹)) := by
    filter_upwards [isOpen_spatialNonzero.mem_nhds hx] with y hy
    have hry_ne : spatialRadius y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
    have hry_sq : spatialRadius y ^ 2 = spatialRadiusSq y := Real.sq_sqrt (le_of_lt hy)
    simp only [sphereProjVec_succ, eq_comm]
    rw [← hry_sq]
    field_simp [hry_ne]
    ring
  refine HasJet2At.congr_nhds ?_ hev
  exact (HasJet2At.const x (if i = j then 1 else 0)).add
    (HasJet2At.smul_const (-1 : ℝ)
      (((HasJet2At.coord x i.succ).mul (HasJet2At.inv_spatialRadius_unit hx hr2)).mul
        ((HasJet2At.coord x j.succ).mul (HasJet2At.inv_spatialRadius_unit hx hr2))))

def dricFromJet2 (MJ : Fin 4 → Fin 4 → Jet2Val) (α β : Fin 4) : ℝ :=
  ∑ γ : Fin 4,
    (1 / 2 : ℝ) * minkowskiMetric γ γ *
      (((MJ γ β).h α γ + (MJ γ α).h β γ - (MJ α β).h γ γ) -
       ((MJ γ γ).h α β + (MJ γ α).h γ β - (MJ α γ).h γ β))

theorem linearizedRicciWithin_eq_dricFromJet2 {H : Spacetime4 → MetricTensor4}
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior)
    {MJ : Fin 4 → Fin 4 → Jet2Val}
    (hMJ : ∀ μ ν : Fin 4, HasJet2At x (fun y => H y μ ν) (MJ μ ν))
    (α β : Fin 4) :
    linearizedRicciWithin SelfSimilarDoubleCone H x α β = dricFromJet2 MJ α β := by
  unfold linearizedRicciWithin dricFromJet2
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hlc_ev : ∀ a b : Fin 4,
      (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone H y γ a b) =ᶠ[𝓝 x]
        fun y => (1 / 2 : ℝ) * minkowskiMetric γ γ *
          (partialDeriv (fun z => H z γ b) a y +
            partialDeriv (fun z => H z γ a) b y -
            partialDeriv (fun z => H z a b) γ y) := by
    intro a b
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
    unfold linearizedChristoffelWithin
    rw [Finset.sum_eq_single γ]
    · simp only [partialDerivWithin_eq_partialDeriv_on_interior _ _ hy]
      ring
    · intro δ _ hne
      have hm0 : minkowskiMetric γ δ = 0 := Matrix.diagonal_apply_ne _ (Ne.symm hne)
      rw [hm0, zero_mul]
    · intro habs; exact False.elim (habs (Finset.mem_univ γ))
  have hpd_lc : ∀ a b σ : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone H y γ a b) σ x =
        (1 / 2 : ℝ) * minkowskiMetric γ γ *
          ((MJ γ b).h a σ + (MJ γ a).h b σ - (MJ a b).h γ σ) := by
    intro a b σ
    rw [partialDerivWithin_eq_partialDeriv_on_interior _ σ hx,
      partialDeriv, (hlc_ev a b).fderiv_eq, ← partialDeriv]
    have d1 := (hMJ γ b).diff_pd a
    have d2 := (hMJ γ a).diff_pd b
    have d3 := (hMJ a b).diff_pd γ
    rw [partialDeriv_const_mul _ ((d1.fun_add d2).fun_sub d3) σ,
      partialDeriv_sub (d1.fun_add d2) d3 σ,
      partialDeriv_add d1 d2 σ,
      (hMJ γ b).d2 a σ, (hMJ γ a).d2 b σ, (hMJ a b).d2 γ σ]
  rw [hpd_lc α β γ, hpd_lc α γ β]
  ring

theorem euler_jet2_eqs_of_isZeroHomog {F : Spacetime4 → ℝ}
    (hFC2 : ContDiffOn ℝ 2 F SelfSimilarDoubleCone)
    (hHom : IsZeroHomogOnCone F)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) :
    let J := Jet2Val.ofScalarSymm F x
    (x 0 * J.g 0 + x 1 * J.g 1 + x 2 * J.g 2 + x 3 * J.g 3 = 0) ∧
    (J.g 0 + x 0 * J.h 0 0 + x 1 * J.h 1 0 + x 2 * J.h 2 0 + x 3 * J.h 3 0 = 0) ∧
    (J.g 1 + x 0 * J.h 0 1 + x 1 * J.h 1 1 + x 2 * J.h 2 1 + x 3 * J.h 3 1 = 0) ∧
    (J.g 2 + x 0 * J.h 0 2 + x 1 * J.h 1 2 + x 2 * J.h 2 2 + x 3 * J.h 3 2 = 0) ∧
    (J.g 3 + x 0 * J.h 0 3 + x 1 * J.h 1 3 + x 2 * J.h 2 3 + x 3 * J.h 3 3 = 0) := by
  intro J
  have hFc2 : ContDiffAt ℝ 2 F x :=
    hFC2.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
  have JF : HasJet2At x F J := HasJet2At.of_c2_symm hFc2
  have hev : (fun y => y 0 * partialDeriv F 0 y + y 1 * partialDeriv F 1 y +
      y 2 * partialDeriv F 2 y + y 3 * partialDeriv F 3 y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
    have h0 := hHom y (selfSimilarDoubleConeInterior_subset hy)
    simp only [Fin.sum_univ_four, partialDerivWithin_eq_partialDeriv_on_interior _ _ hy] at h0
    linarith
  have he0 : x 0 * J.g 0 + x 1 * J.g 1 + x 2 * J.g 2 + x 3 * J.g 3 = 0 := by
    have hs := hev.self_of_nhds
    dsimp at hs
    rw [JF.d1 0, JF.d1 1, JF.d1 2, JF.d1 3] at hs
    exact hs
  have he1 : ∀ β : Fin 4,
      J.g β + x 0 * J.h 0 β + x 1 * J.h 1 β + x 2 * J.h 2 β + x 3 * J.h 3 β = 0 := by
    intro β
    have hpd : partialDeriv
        (fun y => ((y 0 * partialDeriv F 0 y + y 1 * partialDeriv F 1 y) +
          y 2 * partialDeriv F 2 y) + y 3 * partialDeriv F 3 y) β x = 0 := by
      have hev' : (fun y => ((y 0 * partialDeriv F 0 y + y 1 * partialDeriv F 1 y) +
          y 2 * partialDeriv F 2 y) + y 3 * partialDeriv F 3 y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hev] with y hy; linarith
      rw [partialDeriv, hev'.fderiv_eq, ← partialDeriv, partialDeriv_const]
    have m0 := (differentiableAt_coord 0 x).fun_mul (JF.diff_pd 0)
    have m1 := (differentiableAt_coord 1 x).fun_mul (JF.diff_pd 1)
    have m2 := (differentiableAt_coord 2 x).fun_mul (JF.diff_pd 2)
    have m3 := (differentiableAt_coord 3 x).fun_mul (JF.diff_pd 3)
    rw [partialDeriv_add ((m0.fun_add m1).fun_add m2) m3 β,
      partialDeriv_add (m0.fun_add m1) m2 β,
      partialDeriv_add m0 m1 β,
      partialDeriv_mul (differentiableAt_coord 0 x) (JF.diff_pd 0) β,
      partialDeriv_mul (differentiableAt_coord 1 x) (JF.diff_pd 1) β,
      partialDeriv_mul (differentiableAt_coord 2 x) (JF.diff_pd 2) β,
      partialDeriv_mul (differentiableAt_coord 3 x) (JF.diff_pd 3) β,
      JF.d1 0, JF.d1 1, JF.d1 2, JF.d1 3,
      JF.d2 0 β, JF.d2 1 β, JF.d2 2 β, JF.d2 3 β] at hpd
    fin_cases β <;>
      (simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
        partialDeriv_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hpd ⊢
       linarith)
  exact ⟨he0, he1 0, he1 1, he1 2, he1 3⟩

/-! ## Part 3: Five-Sector `linearizedRicciWithin` Evaluation on `r² = 1` -/

noncomputable def sectorAlpha (A : Spacetime4 → ℝ) (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun μ ν =>
    (-4 : ℝ) * ((duCovec x μ * dvCovec x ν + dvCovec x μ * duCovec x ν) * A x)

noncomputable def sectorQvv (Q : Spacetime4 → ℝ) (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun μ ν => (dvCovec x μ * dvCovec x ν) * Q x

noncomputable def sectorTrG (T : Spacetime4 → ℝ) (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun μ ν =>
    ∑ i : Fin 3, ∑ j : Fin 3,
      (if i.succ = μ then (1 : ℝ) else 0) * (if j.succ = ν then (1 : ℝ) else 0) *
        ((1 / 2 : ℝ) * (T x * sphereProjVec i x j.succ))

noncomputable def sectorShift (b : Fin 3 → Spacetime4 → ℝ) (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun μ ν =>
    ∑ i : Fin 3,
      ((if i.succ = ν then (1 : ℝ) else 0) * (dvCovec x μ * (-b i x)) +
       (if i.succ = μ then (1 : ℝ) else 0) * (dvCovec x ν * (-b i x)))

noncomputable def sectorGamma (G : Fin 3 → Fin 3 → Spacetime4 → ℝ) (x : Spacetime4) :
    MetricTensor4 :=
  Matrix.of fun μ ν =>
    ∑ i : Fin 3, ∑ j : Fin 3,
      (if i.succ = μ then (1 : ℝ) else 0) * (if j.succ = ν then (1 : ℝ) else 0) * G i j x

theorem perturbation_eq_five_sectors {n : ℕ} {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation n H) {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    H x = sectorAlpha (dnAlpha H) x + sectorQvv (dnQvv H) x +
      sectorShift (dnShift H) x + sectorTrG (dnTrG H) x + sectorGamma (dnGamma H) x := by
  ext μ ν
  rw [matrix_entry_eq_null_sphereProj_frame hx.1 (hH.symm x hx)
    (hH.null_in x hx) (hH.orth_in x hx)]
  simp only [sectorAlpha, sectorQvv, sectorShift, sectorTrG, sectorGamma,
    dnAlpha, dnQvv, dnShift, dnGamma, dnSphereMat, Matrix.add_apply, Matrix.of_apply,
    Fin.sum_univ_three]
  ring

private theorem sphereLapWithin_eq_jet2_on_interior {F : Spacetime4 → ℝ}
    (hFC2 : ContDiffOn ℝ 2 F SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) :
    let J := Jet2Val.ofScalarSymm F x
    sphereLapWithin F x =
      (-x 3 * ((1 : ℝ) * J.g 3 - x 3 * J.h 2 2 + x 2 * J.h 2 3) +
        x 2 * (-x 3 * J.h 2 3 - (1 : ℝ) * J.g 2 + x 2 * J.h 3 3)) +
      (x 3 * (x 3 * J.h 1 1 - (1 : ℝ) * J.g 3 - x 1 * J.h 1 3) -
        x 1 * ((1 : ℝ) * J.g 1 + x 3 * J.h 1 3 - x 1 * J.h 3 3)) +
      (-x 2 * (-x 2 * J.h 1 1 + (1 : ℝ) * J.g 2 + x 1 * J.h 1 2) +
        x 1 * (-(1 : ℝ) * J.g 1 - x 2 * J.h 1 2 + x 1 * J.h 2 2)) := by
  intro J
  have hFc2 : ContDiffAt ℝ 2 F x :=
    hFC2.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
  have JF : HasJet2At x F J := HasJet2At.of_c2_symm hFc2
  have hO_ev : ∀ k : Fin 3, so3DerivWithin k F =ᶠ[𝓝 x] so3Deriv k F := by
    intro k
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
    exact so3DerivWithin_eq_so3Deriv_on_interior k F hy
  have hOO : ∀ k : Fin 3,
      so3DerivWithin k (so3DerivWithin k F) x = so3Deriv k (so3Deriv k F) x := by
    intro k
    rw [so3DerivWithin_eq_so3Deriv_on_interior k _ hx]
    unfold so3Deriv
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1; rw [partialDeriv, (hO_ev k).fderiv_eq]; rfl
  unfold sphereLapWithin
  rw [Fin.sum_univ_three, hOO 0, hOO 1, hOO 2]
  have ho0 : so3Deriv 0 F = fun z => -z 3 * partialDeriv F 2 z + z 2 * partialDeriv F 3 z := by
    funext z; simp [so3Deriv, Fin.sum_univ_four, so3Gen_zero_apply]
  have ho1 : so3Deriv 1 F = fun z => z 3 * partialDeriv F 1 z - z 1 * partialDeriv F 3 z := by
    funext z; simp [so3Deriv, Fin.sum_univ_four, so3Gen_one_apply]; ring
  have ho2 : so3Deriv 2 F = fun z => -z 2 * partialDeriv F 1 z + z 1 * partialDeriv F 2 z := by
    funext z; simp [so3Deriv, Fin.sum_univ_four, so3Gen_two_apply]
  rw [ho0, ho1, ho2]
  unfold so3Deriv
  simp only [Fin.sum_univ_four, so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, zero_mul, zero_add]
  have d1 := differentiableAt_coord 1 x
  have d2 := differentiableAt_coord 2 x
  have d3 := differentiableAt_coord 3 x
  simp only [partialDeriv_add (d3.fun_neg.fun_mul (JF.diff_pd 2)) (d2.fun_mul (JF.diff_pd 3)),
    partialDeriv_sub (d3.fun_mul (JF.diff_pd 1)) (d1.fun_mul (JF.diff_pd 3)),
    partialDeriv_add (d2.fun_neg.fun_mul (JF.diff_pd 1)) (d1.fun_mul (JF.diff_pd 2)),
    partialDeriv_mul d3.fun_neg (JF.diff_pd 2), partialDeriv_mul d2 (JF.diff_pd 3),
    partialDeriv_mul d3 (JF.diff_pd 1), partialDeriv_mul d1 (JF.diff_pd 3),
    partialDeriv_mul d2.fun_neg (JF.diff_pd 1), partialDeriv_mul d1 (JF.diff_pd 2),
    partialDeriv_neg, partialDeriv_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    JF.d1, JF.d2]
  dsimp [J, Jet2Val.ofScalarSymm, symmHessTable]
  ring

private theorem sphereProjDerivWithin_eq_jet2_unit {F : Spacetime4 → ℝ}
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (hr2 : spatialRadiusSq x = 1)
    (i : Fin 3) :
    let J := Jet2Val.ofScalarSymm F x
    sphereProjDerivWithin i F x =
      ((if (0 : Fin 3) = i then (1 : ℝ) else 0) - x i.succ * x 1) * J.g 1 +
      ((if (1 : Fin 3) = i then (1 : ℝ) else 0) - x i.succ * x 2) * J.g 2 +
      ((if (2 : Fin 3) = i then (1 : ℝ) else 0) - x i.succ * x 3) * J.g 3 := by
  intro J
  rw [sphereProjDerivWithin_eq_sphereProjDeriv_on_interior i F hx]
  unfold sphereProjDeriv
  rw [Fin.sum_univ_four]
  simp only [sphereProjVec_zero, zero_mul, zero_add]
  change sphereProjVec i x (0 : Fin 3).succ * partialDeriv F 1 x +
    sphereProjVec i x (1 : Fin 3).succ * partialDeriv F 2 x +
    sphereProjVec i x (2 : Fin 3).succ * partialDeriv F 3 x = _
  rw [sphereProjVec_succ, sphereProjVec_succ, sphereProjVec_succ]
  simp only [hr2, div_one, fin3_succ_zero, fin3_succ_one, fin3_succ_two]
  dsimp [J, Jet2Val.ofScalarSymm]

private theorem sphereProjDerivWithin_dt_eq_jet2_unit {F : Spacetime4 → ℝ}
    (hFC2 : ContDiffOn ℝ 2 F SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (hr2 : spatialRadiusSq x = 1)
    (i : Fin 3) :
    let J := Jet2Val.ofScalarSymm F x
    sphereProjDerivWithin i (dtWithin F) x =
      ((if (0 : Fin 3) = i then (1 : ℝ) else 0) - x i.succ * x 1) * J.h 0 1 +
      ((if (1 : Fin 3) = i then (1 : ℝ) else 0) - x i.succ * x 2) * J.h 0 2 +
      ((if (2 : Fin 3) = i then (1 : ℝ) else 0) - x i.succ * x 3) * J.h 0 3 := by
  intro J
  have hFc2 : ContDiffAt ℝ 2 F x :=
    hFC2.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
  have JF : HasJet2At x F J := HasJet2At.of_c2_symm hFc2
  unfold sphereProjDerivWithin dtWithin
  rw [Fin.sum_univ_four]
  simp only [sphereProjVec_zero, zero_mul, zero_add,
    partialDerivWithin_second_eq_on_interior F 0 _ hx, JF.d2]
  change sphereProjVec i x (0 : Fin 3).succ * J.h 0 1 +
    sphereProjVec i x (1 : Fin 3).succ * J.h 0 2 +
    sphereProjVec i x (2 : Fin 3).succ * J.h 0 3 = _
  rw [sphereProjVec_succ, sphereProjVec_succ, sphereProjVec_succ]
  simp only [hr2, div_one, fin3_succ_zero, fin3_succ_one, fin3_succ_two]

def Jet2Val.sum3 (f : Fin 3 → Jet2Val) : Jet2Val :=
  ((f 0).add (f 1)).add (f 2)

theorem HasJet2At.sum3 {x : Spacetime4} {g : Fin 3 → Spacetime4 → ℝ} {J : Fin 3 → Jet2Val}
    (h : ∀ i : Fin 3, HasJet2At x (g i) (J i)) :
    HasJet2At x (fun y => ∑ i : Fin 3, g i y) (Jet2Val.sum3 J) := by
  have hr : (fun y => ∑ i : Fin 3, g i y) = fun y => (g 0 y + g 1 y) + g 2 y := by
    funext y; rw [Fin.sum_univ_three]
  rw [hr]
  exact ((h 0).add (h 1)).add (h 2)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
private theorem sectorAlpha_ricci_interior_unit {F : Spacetime4 → ℝ}
    (hFC2 : ContDiffOn ℝ 2 F SelfSimilarDoubleCone)
    (hHom : IsZeroHomogOnCone F)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (hr2_one : spatialRadiusSq x = 1) :
    let R := linearizedRicciWithin SelfSimilarDoubleCone (sectorAlpha F) x
    (bilinearEval R (incomingNullGen x) (incomingNullGen x) = -4 * (1 + x 0) * dtWithin F x) ∧
    (bilinearEval R (outgoingNullGen x) (outgoingNullGen x) = 4 * (1 - x 0) * dtWithin F x) ∧
    (∀ i : Fin 3, bilinearEval R (outgoingNullGen x) (sphereProjVec i x) = -(1 - x 0) * sphereProjDerivWithin i (dtWithin F) x + 2 * sphereProjDerivWithin i F x) ∧
    (∀ i : Fin 3, bilinearEval R (incomingNullGen x) (sphereProjVec i x) = -(1 + x 0) * sphereProjDerivWithin i (dtWithin F) x - 2 * sphereProjDerivWithin i F x) ∧
    (bilinearEval R (incomingNullGen x) (outgoingNullGen x) = -2 * (1 - x 0 ^ 2) * dt2Within F x + 4 * x 0 * dtWithin F x + 2 * sphereLapWithin F x) ∧
    ((∑ k : Fin 3, bilinearEval R (sphereProjVec k x) (sphereProjVec k x)) = 4 * F x - 2 * sphereLapWithin F x) := by
  intro R
  have hr_x : spatialRadius x = 1 := by simp [spatialRadius, hr2_one]
  have hr2 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 1 = 0 := by
    unfold spatialRadiusSq at hr2_one; linarith
  have hFc2 : ContDiffAt ℝ 2 F x :=
    hFC2.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
  let J := Jet2Val.ofScalarSymm F x
  have JF : HasJet2At x F J := HasJet2At.of_c2_symm hFc2
  rcases euler_jet2_eqs_of_isZeroHomog hFC2 hHom hx with ⟨he0, he1_0, he1_1, he1_2, he1_3⟩
  let fv : ℝ := F x
  let fg0 : ℝ := partialDeriv F 0 x
  let fg1 : ℝ := partialDeriv F 1 x
  let fg2 : ℝ := partialDeriv F 2 x
  let fg3 : ℝ := partialDeriv F 3 x
  let fh00 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 0 x
  let fh01 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 1 x
  let fh02 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 2 x
  let fh03 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 3 x
  let fh11 : ℝ := partialDeriv (fun y => partialDeriv F 1 y) 1 x
  let fh12 : ℝ := partialDeriv (fun y => partialDeriv F 1 y) 2 x
  let fh13 : ℝ := partialDeriv (fun y => partialDeriv F 1 y) 3 x
  let fh22 : ℝ := partialDeriv (fun y => partialDeriv F 2 y) 2 x
  let fh23 : ℝ := partialDeriv (fun y => partialDeriv F 2 y) 3 x
  let fh33 : ℝ := partialDeriv (fun y => partialDeriv F 3 y) 3 x
  have hfv : F x = fv := rfl
  change x 0 * fg0 + x 1 * fg1 + x 2 * fg2 + x 3 * fg3 = 0 at he0
  change fg0 + x 0 * fh00 + x 1 * fh01 + x 2 * fh02 + x 3 * fh03 = 0 at he1_0
  change fg1 + x 0 * fh01 + x 1 * fh11 + x 2 * fh12 + x 3 * fh13 = 0 at he1_1
  change fg2 + x 0 * fh02 + x 1 * fh12 + x 2 * fh22 + x 3 * fh23 = 0 at he1_2
  change fg3 + x 0 * fh03 + x 1 * fh13 + x 2 * fh23 + x 3 * fh33 = 0 at he1_3
  let MJ : Fin 4 → Fin 4 → Jet2Val := fun μ ν => Jet2Val.smul (-4 : ℝ) ((((Jet2Val.du x μ).mul (Jet2Val.dv x ν)).add ((Jet2Val.dv x μ).mul (Jet2Val.du x ν))).mul J)
  have hMJ : ∀ μ ν : Fin 4, HasJet2At x (fun y => sectorAlpha F y μ ν) (MJ μ ν) := by
    intro μ ν
    dsimp only [sectorAlpha, MJ, Matrix.of_apply]
    exact HasJet2At.smul_const (-4 : ℝ) ((((HasJet2At.du_unit hx.1 hr2_one μ).mul (HasJet2At.dv_unit hx.1 hr2_one ν)).add ((HasJet2At.dv_unit hx.1 hr2_one μ).mul (HasJet2At.du_unit hx.1 hr2_one ν))).mul JF)
  have hR_eq : ∀ α β : Fin 4, R α β = dricFromJet2 MJ α β :=
    fun α β => linearizedRicciWithin_eq_dricFromJet2 hx hMJ α β
  have hdt1 : dtWithin F x = fg0 := partialDerivWithin_eq_partialDeriv_on_interior F 0 hx
  have hdt2 : dt2Within F x = fh00 := partialDerivWithin_second_eq_on_interior F 0 0 hx
  have hlap : sphereLapWithin F x =
      (-x 3 * ((1 : ℝ) * fg3 - x 3 * fh22 + x 2 * fh23) +
        x 2 * (-x 3 * fh23 - (1 : ℝ) * fg2 + x 2 * fh33)) +
      (x 3 * (x 3 * fh11 - (1 : ℝ) * fg3 - x 1 * fh13) -
        x 1 * ((1 : ℝ) * fg1 + x 3 * fh13 - x 1 * fh33)) +
      (-x 2 * (-x 2 * fh11 + (1 : ℝ) * fg2 + x 1 * fh12) +
        x 1 * (-(1 : ℝ) * fg1 - x 2 * fh12 + x 1 * fh22)) :=
    sphereLapWithin_eq_jet2_on_interior hFC2 hx
  have hP0 : sphereProjDerivWithin 0 F x =
      (1 - x 1 * x 1) * fg1 + (0 - x 1 * x 2) * fg2 + (0 - x 1 * x 3) * fg3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := F) hx hr2_one 0
  have hP1 : sphereProjDerivWithin 1 F x =
      (0 - x 2 * x 1) * fg1 + (1 - x 2 * x 2) * fg2 + (0 - x 2 * x 3) * fg3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := F) hx hr2_one 1
  have hP2 : sphereProjDerivWithin 2 F x =
      (0 - x 3 * x 1) * fg1 + (0 - x 3 * x 2) * fg2 + (1 - x 3 * x 3) * fg3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := F) hx hr2_one 2
  have hPdt0 : sphereProjDerivWithin 0 (dtWithin F) x =
      (1 - x 1 * x 1) * fh01 + (0 - x 1 * x 2) * fh02 + (0 - x 1 * x 3) * fh03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit hFC2 hx hr2_one 0
  have hPdt1 : sphereProjDerivWithin 1 (dtWithin F) x =
      (0 - x 2 * x 1) * fh01 + (1 - x 2 * x 2) * fh02 + (0 - x 2 * x 3) * fh03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit hFC2 hx hr2_one 1
  have hPdt2 : sphereProjDerivWithin 2 (dtWithin F) x =
      (0 - x 3 * x 1) * fh01 + (0 - x 3 * x 2) * fh02 + (1 - x 3 * x 3) * fh03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit hFC2 hx hr2_one 2
  have hm0 : minkowskiMetric 0 0 = -1 := rfl
  have hm1 : minkowskiMetric 1 1 = 1 := rfl
  have hm2 : minkowskiMetric 2 2 = 1 := rfl
  have hm3 : minkowskiMetric 3 3 = 1 := rfl
  have hIn_vec : ∀ μ : Fin 4, incomingNullGen x μ = fin4Select 1 (-x 1) (-x 2) (-x 3) μ := by
    intro μ; fin_cases μ <;> simp [hr_x]
  have hOut_vec : ∀ μ : Fin 4, outgoingNullGen x μ = fin4Select 1 (x 1) (x 2) (x 3) μ := by
    intro μ; fin_cases μ <;> simp [hr_x]
  have hPv_vec : ∀ k : Fin 3, ∀ μ : Fin 4, sphereProjVec k x μ =
      fin4Select 0 ((if (0 : Fin 3) = k then 1 else 0) - x k.succ * x 1)
        ((if (1 : Fin 3) = k then 1 else 0) - x k.succ * x 2)
        ((if (2 : Fin 3) = k then 1 else 0) - x k.succ * x 3) μ := by
    intro k μ
    fin_cases μ
    · exact sphereProjVec_zero k x
    · simpa [hr2_one] using sphereProjVec_succ k 0 x
    · simpa [hr2_one] using sphereProjVec_succ k 1 x
    · simpa [hr2_one] using sphereProjVec_succ k 2 x
  have hR00 : R 0 0 = (-1 : ℝ) * (x 1) ^ 2 * fh00 + (-1 : ℝ) * (x 2) ^ 2 * fh00 + (-1 : ℝ) * (x 3) ^ 2 * fh00 + fh11 + fh22 + fh33 := by
    rw [hR_eq 0 0]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR01 : R 0 1 = (x 1) * (x 2) * fh02 + (x 1) * (x 3) * fh03 + 2 * (x 1) * fg0 + (-1 : ℝ) * (x 2) ^ 2 * fh01 + (-1 : ℝ) * (x 3) ^ 2 * fh01 := by
    rw [hR_eq 0 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR02 : R 0 2 = (-1 : ℝ) * (x 1) ^ 2 * fh02 + (x 1) * (x 2) * fh01 + (x 2) * (x 3) * fh03 + 2 * (x 2) * fg0 + (-1 : ℝ) * (x 3) ^ 2 * fh02 := by
    rw [hR_eq 0 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR03 : R 0 3 = (-1 : ℝ) * (x 1) ^ 2 * fh03 + (x 1) * (x 3) * fh01 + (-1 : ℝ) * (x 2) ^ 2 * fh03 + (x 2) * (x 3) * fh02 + 2 * (x 3) * fg0 := by
    rw [hR_eq 0 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR10 : R 1 0 = (x 1) * (x 2) * fh02 + (x 1) * (x 3) * fh03 + 2 * (x 1) * fg0 + (-1 : ℝ) * (x 2) ^ 2 * fh01 + (-1 : ℝ) * (x 3) ^ 2 * fh01 := by
    rw [← hR01, hR_eq 1 0, hR_eq 0 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR11 : R 1 1 = (x 1) ^ 2 * fh00 + (-1 : ℝ) * (x 1) ^ 2 * fh22 + (-1 : ℝ) * (x 1) ^ 2 * fh33 + (-4 : ℝ) * (x 1) ^ 2 * fv + 2 * (x 1) * (x 2) * fh12 + 2 * (x 1) * (x 3) * fh13 + 4 * (x 1) * fg1 + (-1 : ℝ) * (x 2) ^ 2 * fh11 + (-2 : ℝ) * (x 2) ^ 2 * fv + 2 * (x 2) * fg2 + (-1 : ℝ) * (x 3) ^ 2 * fh11 + (-2 : ℝ) * (x 3) ^ 2 * fv + 2 * (x 3) * fg3 + (-1 : ℝ) * fh11 + 4 * fv := by
    rw [hR_eq 1 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR12 : R 1 2 = (x 1) * (x 2) * fh00 + (-1 : ℝ) * (x 1) * (x 2) * fh33 + (-2 : ℝ) * (x 1) * (x 2) * fv + (x 1) * (x 3) * fh23 + (x 1) * fg2 + (x 2) * (x 3) * fh13 + (x 2) * fg1 + (-1 : ℝ) * (x 3) ^ 2 * fh12 + (-1 : ℝ) * fh12 := by
    rw [hR_eq 1 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR13 : R 1 3 = (x 1) * (x 2) * fh23 + (x 1) * (x 3) * fh00 + (-1 : ℝ) * (x 1) * (x 3) * fh22 + (-2 : ℝ) * (x 1) * (x 3) * fv + (x 1) * fg3 + (-1 : ℝ) * (x 2) ^ 2 * fh13 + (x 2) * (x 3) * fh12 + (x 3) * fg1 + (-1 : ℝ) * fh13 := by
    rw [hR_eq 1 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR20 : R 2 0 = (-1 : ℝ) * (x 1) ^ 2 * fh02 + (x 1) * (x 2) * fh01 + (x 2) * (x 3) * fh03 + 2 * (x 2) * fg0 + (-1 : ℝ) * (x 3) ^ 2 * fh02 := by
    rw [← hR02, hR_eq 2 0, hR_eq 0 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR21 : R 2 1 = (x 1) * (x 2) * fh00 + (-1 : ℝ) * (x 1) * (x 2) * fh33 + (-2 : ℝ) * (x 1) * (x 2) * fv + (x 1) * (x 3) * fh23 + (x 1) * fg2 + (x 2) * (x 3) * fh13 + (x 2) * fg1 + (-1 : ℝ) * (x 3) ^ 2 * fh12 + (-1 : ℝ) * fh12 := by
    rw [← hR12, hR_eq 2 1, hR_eq 1 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR22 : R 2 2 = (-1 : ℝ) * (x 1) ^ 2 * fh22 + (-2 : ℝ) * (x 1) ^ 2 * fv + 2 * (x 1) * (x 2) * fh12 + 2 * (x 1) * fg1 + (x 2) ^ 2 * fh00 + (-1 : ℝ) * (x 2) ^ 2 * fh11 + (-1 : ℝ) * (x 2) ^ 2 * fh33 + (-4 : ℝ) * (x 2) ^ 2 * fv + 2 * (x 2) * (x 3) * fh23 + 4 * (x 2) * fg2 + (-1 : ℝ) * (x 3) ^ 2 * fh22 + (-2 : ℝ) * (x 3) ^ 2 * fv + 2 * (x 3) * fg3 + (-1 : ℝ) * fh22 + 4 * fv := by
    rw [hR_eq 2 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR23 : R 2 3 = (-1 : ℝ) * (x 1) ^ 2 * fh23 + (x 1) * (x 2) * fh13 + (x 1) * (x 3) * fh12 + (x 2) * (x 3) * fh00 + (-1 : ℝ) * (x 2) * (x 3) * fh11 + (-2 : ℝ) * (x 2) * (x 3) * fv + (x 2) * fg3 + (x 3) * fg2 + (-1 : ℝ) * fh23 := by
    rw [hR_eq 2 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR30 : R 3 0 = (-1 : ℝ) * (x 1) ^ 2 * fh03 + (x 1) * (x 3) * fh01 + (-1 : ℝ) * (x 2) ^ 2 * fh03 + (x 2) * (x 3) * fh02 + 2 * (x 3) * fg0 := by
    rw [← hR03, hR_eq 3 0, hR_eq 0 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR31 : R 3 1 = (x 1) * (x 2) * fh23 + (x 1) * (x 3) * fh00 + (-1 : ℝ) * (x 1) * (x 3) * fh22 + (-2 : ℝ) * (x 1) * (x 3) * fv + (x 1) * fg3 + (-1 : ℝ) * (x 2) ^ 2 * fh13 + (x 2) * (x 3) * fh12 + (x 3) * fg1 + (-1 : ℝ) * fh13 := by
    rw [← hR13, hR_eq 3 1, hR_eq 1 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR32 : R 3 2 = (-1 : ℝ) * (x 1) ^ 2 * fh23 + (x 1) * (x 2) * fh13 + (x 1) * (x 3) * fh12 + (x 2) * (x 3) * fh00 + (-1 : ℝ) * (x 2) * (x 3) * fh11 + (-2 : ℝ) * (x 2) * (x 3) * fv + (x 2) * fg3 + (x 3) * fg2 + (-1 : ℝ) * fh23 := by
    rw [← hR23, hR_eq 3 2, hR_eq 2 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR33 : R 3 3 = (-1 : ℝ) * (x 1) ^ 2 * fh33 + (-2 : ℝ) * (x 1) ^ 2 * fv + 2 * (x 1) * (x 3) * fh13 + 2 * (x 1) * fg1 + (-1 : ℝ) * (x 2) ^ 2 * fh33 + (-2 : ℝ) * (x 2) ^ 2 * fv + 2 * (x 2) * (x 3) * fh23 + 2 * (x 2) * fg2 + (x 3) ^ 2 * fh00 + (-1 : ℝ) * (x 3) ^ 2 * fh11 + (-1 : ℝ) * (x 3) ^ 2 * fh22 + (-4 : ℝ) * (x 3) ^ 2 * fv + 4 * (x 3) * fg3 + (-1 : ℝ) * fh33 + 4 * fv := by
    rw [hR_eq 3 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bilinearEval, Fin.sum_univ_four, hIn_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    rw [hdt1]
    linear_combination
      ((4 : ℝ)) * he0 +
      (-((4 : ℝ) * fg0) + (4 : ℝ) * fg1 * x 1 + (4 : ℝ) * fg2 * x 2 + (4 : ℝ) * fg3 * x 3 +
        fh00 * x 1 ^ 2 + fh00 * x 2 ^ 2 + fh00 * x 3 ^ 2 - fh11 * x 2 ^ 2 -
        fh11 * x 3 ^ 2 - fh11 + (2 : ℝ) * fh12 * x 1 * x 2 +
        (2 : ℝ) * fh13 * x 1 * x 3 - fh22 * x 1 ^ 2 - fh22 * x 3 ^ 2 - fh22 +
        (2 : ℝ) * fh23 * x 2 * x 3 - fh33 * x 1 ^ 2 - fh33 * x 2 ^ 2 - fh33 -
        (4 : ℝ) * fv * x 1 ^ 2 - (4 : ℝ) * fv * x 2 ^ 2 - (4 : ℝ) * fv * x 3 ^ 2) * hr2
  · simp only [bilinearEval, Fin.sum_univ_four, hOut_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    rw [hdt1]
    linear_combination
      ((4 : ℝ)) * he0 +
      ((4 : ℝ) * fg0 + (4 : ℝ) * fg1 * x 1 + (4 : ℝ) * fg2 * x 2 + (4 : ℝ) * fg3 * x 3 +
        fh00 * x 1 ^ 2 + fh00 * x 2 ^ 2 + fh00 * x 3 ^ 2 - fh11 * x 2 ^ 2 -
        fh11 * x 3 ^ 2 - fh11 + (2 : ℝ) * fh12 * x 1 * x 2 +
        (2 : ℝ) * fh13 * x 1 * x 3 - fh22 * x 1 ^ 2 - fh22 * x 3 ^ 2 - fh22 +
        (2 : ℝ) * fh23 * x 2 * x 3 - fh33 * x 1 ^ 2 - fh33 * x 2 ^ 2 - fh33 -
        (4 : ℝ) * fv * x 1 ^ 2 - (4 : ℝ) * fv * x 2 ^ 2 - (4 : ℝ) * fv * x 3 ^ 2) * hr2
  · intro i
    fin_cases i
    · simp only [fin3_mk_zero, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hP0]
      rw [hPdt0]
      simp only [fin3_succ_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (x 1 ^ 2 - (1 : ℝ)) * he1_1 +
        (x 1 * x 2) * he1_2 +
        (x 1 * x 3) * he1_3 +
        (-((2 : ℝ) * fg0 * x 1) - (4 : ℝ) * fg1 * x 1 ^ 2 + fg1 - (4 : ℝ) * fg2 * x 1 * x 2 -
          (4 : ℝ) * fg3 * x 1 * x 3 - fh00 * x 1 ^ 3 - fh00 * x 1 * x 2 ^ 2 -
          fh00 * x 1 * x 3 ^ 2 - fh01 + fh11 * x 1 * x 2 ^ 2 + fh11 * x 1 * x 3 ^ 2 -
          (2 : ℝ) * fh12 * x 1 ^ 2 * x 2 - (2 : ℝ) * fh13 * x 1 ^ 2 * x 3 +
          fh22 * x 1 ^ 3 + fh22 * x 1 * x 3 ^ 2 - (2 : ℝ) * fh23 * x 1 * x 2 * x 3 +
          fh33 * x 1 ^ 3 + fh33 * x 1 * x 2 ^ 2 + (4 : ℝ) * fv * x 1 ^ 3 +
          (4 : ℝ) * fv * x 1 * x 2 ^ 2 + (4 : ℝ) * fv * x 1 * x 3 ^ 2 -
          (4 : ℝ) * fv * x 1) * hr2
    · simp only [fin3_mk_one, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hP1]
      rw [hPdt1]
      simp only [fin3_succ_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (x 1 * x 2) * he1_1 +
        (x 2 ^ 2 - (1 : ℝ)) * he1_2 +
        (x 2 * x 3) * he1_3 +
        (-((2 : ℝ) * fg0 * x 2) - (4 : ℝ) * fg1 * x 1 * x 2 - (4 : ℝ) * fg2 * x 2 ^ 2 + fg2 -
          (4 : ℝ) * fg3 * x 2 * x 3 - fh00 * x 1 ^ 2 * x 2 - fh00 * x 2 ^ 3 -
          fh00 * x 2 * x 3 ^ 2 - fh02 + fh11 * x 2 ^ 3 + fh11 * x 2 * x 3 ^ 2 -
          (2 : ℝ) * fh12 * x 1 * x 2 ^ 2 - (2 : ℝ) * fh13 * x 1 * x 2 * x 3 +
          fh22 * x 1 ^ 2 * x 2 + fh22 * x 2 * x 3 ^ 2 - (2 : ℝ) * fh23 * x 2 ^ 2 * x 3 +
          fh33 * x 1 ^ 2 * x 2 + fh33 * x 2 ^ 3 + (4 : ℝ) * fv * x 1 ^ 2 * x 2 +
          (4 : ℝ) * fv * x 2 ^ 3 + (4 : ℝ) * fv * x 2 * x 3 ^ 2 - (4 : ℝ) * fv * x 2) * hr2
    · simp only [fin3_mk_two, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hP2]
      rw [hPdt2]
      simp only [fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (x 1 * x 3) * he1_1 +
        (x 2 * x 3) * he1_2 +
        (-(x 1 ^ 2) - x 2 ^ 2) * he1_3 +
        (-((2 : ℝ) * fg0 * x 3) - (4 : ℝ) * fg1 * x 1 * x 3 - (4 : ℝ) * fg2 * x 2 * x 3 -
          (4 : ℝ) * fg3 * x 3 ^ 2 + (2 : ℝ) * fg3 - fh00 * x 1 ^ 2 * x 3 -
          fh00 * x 2 ^ 2 * x 3 - fh00 * x 3 ^ 3 + fh03 * x 0 - fh03 +
          fh11 * x 2 ^ 2 * x 3 + fh11 * x 3 ^ 3 - (2 : ℝ) * fh12 * x 1 * x 2 * x 3 -
          (2 : ℝ) * fh13 * x 1 * x 3 ^ 2 + fh13 * x 1 + fh22 * x 1 ^ 2 * x 3 +
          fh22 * x 3 ^ 3 - (2 : ℝ) * fh23 * x 2 * x 3 ^ 2 + fh23 * x 2 +
          fh33 * x 1 ^ 2 * x 3 + fh33 * x 2 ^ 2 * x 3 + fh33 * x 3 +
          (4 : ℝ) * fv * x 1 ^ 2 * x 3 + (4 : ℝ) * fv * x 2 ^ 2 * x 3 +
          (4 : ℝ) * fv * x 3 ^ 3 - (4 : ℝ) * fv * x 3) * hr2
  · intro i
    fin_cases i
    · simp only [fin3_mk_zero, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hP0]
      rw [hPdt0]
      simp only [fin3_succ_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (-(x 1 ^ 2) + (1 : ℝ)) * he1_1 +
        (-(x 1 * x 2)) * he1_2 +
        (-(x 1 * x 3)) * he1_3 +
        (-((2 : ℝ) * fg0 * x 1) + (4 : ℝ) * fg1 * x 1 ^ 2 - fg1 + (4 : ℝ) * fg2 * x 1 * x 2 +
          (4 : ℝ) * fg3 * x 1 * x 3 + fh00 * x 1 ^ 3 + fh00 * x 1 * x 2 ^ 2 +
          fh00 * x 1 * x 3 ^ 2 - fh01 - fh11 * x 1 * x 2 ^ 2 - fh11 * x 1 * x 3 ^ 2 +
          (2 : ℝ) * fh12 * x 1 ^ 2 * x 2 + (2 : ℝ) * fh13 * x 1 ^ 2 * x 3 -
          fh22 * x 1 ^ 3 - fh22 * x 1 * x 3 ^ 2 + (2 : ℝ) * fh23 * x 1 * x 2 * x 3 -
          fh33 * x 1 ^ 3 - fh33 * x 1 * x 2 ^ 2 - (4 : ℝ) * fv * x 1 ^ 3 -
          (4 : ℝ) * fv * x 1 * x 2 ^ 2 - (4 : ℝ) * fv * x 1 * x 3 ^ 2 +
          (4 : ℝ) * fv * x 1) * hr2
    · simp only [fin3_mk_one, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hP1]
      rw [hPdt1]
      simp only [fin3_succ_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (-(x 1 * x 2)) * he1_1 +
        (-(x 2 ^ 2) + (1 : ℝ)) * he1_2 +
        (-(x 2 * x 3)) * he1_3 +
        (-((2 : ℝ) * fg0 * x 2) + (4 : ℝ) * fg1 * x 1 * x 2 + (4 : ℝ) * fg2 * x 2 ^ 2 - fg2 +
          (4 : ℝ) * fg3 * x 2 * x 3 + fh00 * x 1 ^ 2 * x 2 + fh00 * x 2 ^ 3 +
          fh00 * x 2 * x 3 ^ 2 - fh02 - fh11 * x 2 ^ 3 - fh11 * x 2 * x 3 ^ 2 +
          (2 : ℝ) * fh12 * x 1 * x 2 ^ 2 + (2 : ℝ) * fh13 * x 1 * x 2 * x 3 -
          fh22 * x 1 ^ 2 * x 2 - fh22 * x 2 * x 3 ^ 2 + (2 : ℝ) * fh23 * x 2 ^ 2 * x 3 -
          fh33 * x 1 ^ 2 * x 2 - fh33 * x 2 ^ 3 - (4 : ℝ) * fv * x 1 ^ 2 * x 2 -
          (4 : ℝ) * fv * x 2 ^ 3 - (4 : ℝ) * fv * x 2 * x 3 ^ 2 + (4 : ℝ) * fv * x 2) * hr2
    · simp only [fin3_mk_two, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hP2]
      rw [hPdt2]
      simp only [fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (-(x 1 * x 3)) * he1_1 +
        (-(x 2 * x 3)) * he1_2 +
        (x 1 ^ 2 + x 2 ^ 2) * he1_3 +
        (-((2 : ℝ) * fg0 * x 3) + (4 : ℝ) * fg1 * x 1 * x 3 + (4 : ℝ) * fg2 * x 2 * x 3 +
          (4 : ℝ) * fg3 * x 3 ^ 2 - (2 : ℝ) * fg3 + fh00 * x 1 ^ 2 * x 3 +
          fh00 * x 2 ^ 2 * x 3 + fh00 * x 3 ^ 3 - fh03 * x 0 - fh03 -
          fh11 * x 2 ^ 2 * x 3 - fh11 * x 3 ^ 3 + (2 : ℝ) * fh12 * x 1 * x 2 * x 3 +
          (2 : ℝ) * fh13 * x 1 * x 3 ^ 2 - fh13 * x 1 - fh22 * x 1 ^ 2 * x 3 -
          fh22 * x 3 ^ 3 + (2 : ℝ) * fh23 * x 2 * x 3 ^ 2 - fh23 * x 2 -
          fh33 * x 1 ^ 2 * x 3 - fh33 * x 2 ^ 2 * x 3 - fh33 * x 3 -
          (4 : ℝ) * fv * x 1 ^ 2 * x 3 - (4 : ℝ) * fv * x 2 ^ 2 * x 3 -
          (4 : ℝ) * fv * x 3 ^ 3 + (4 : ℝ) * fv * x 3) * hr2
  · simp only [bilinearEval, Fin.sum_univ_four, hIn_vec, hOut_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    rw [hdt1]
    rw [hdt2]
    rw [hlap]
    linear_combination
      ((-2 : ℝ)) * he0 +
      (-((2 : ℝ) * x 0)) * he1_0 +
      ((2 : ℝ) * x 1) * he1_1 +
      ((2 : ℝ) * x 2) * he1_2 +
      ((2 : ℝ) * x 3) * he1_3 +
      (-((4 : ℝ) * fg1 * x 1) - (4 : ℝ) * fg2 * x 2 - (4 : ℝ) * fg3 * x 3 - fh00 * x 1 ^ 2 -
        fh00 * x 2 ^ 2 - fh00 * x 3 ^ 2 - (2 : ℝ) * fh00 + fh11 * x 2 ^ 2 +
        fh11 * x 3 ^ 2 - fh11 - (2 : ℝ) * fh12 * x 1 * x 2 -
        (2 : ℝ) * fh13 * x 1 * x 3 + fh22 * x 1 ^ 2 + fh22 * x 3 ^ 2 - fh22 -
        (2 : ℝ) * fh23 * x 2 * x 3 + fh33 * x 1 ^ 2 + fh33 * x 2 ^ 2 - fh33 +
        (4 : ℝ) * fv * x 1 ^ 2 + (4 : ℝ) * fv * x 2 ^ 2 + (4 : ℝ) * fv * x 3 ^ 2) * hr2
  · simp only [Fin.sum_univ_three, bilinearEval, Fin.sum_univ_four, hPv_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    rw [hlap]
    rw [hfv]
    linear_combination
      ((4 : ℝ) * fg1 * x 1 ^ 3 + (4 : ℝ) * fg1 * x 1 * x 2 ^ 2 + (4 : ℝ) * fg1 * x 1 * x 3 ^ 2 -
        (4 : ℝ) * fg1 * x 1 + (4 : ℝ) * fg2 * x 1 ^ 2 * x 2 + (4 : ℝ) * fg2 * x 2 ^ 3 +
        (4 : ℝ) * fg2 * x 2 * x 3 ^ 2 - (4 : ℝ) * fg2 * x 2 +
        (4 : ℝ) * fg3 * x 1 ^ 2 * x 3 + (4 : ℝ) * fg3 * x 2 ^ 2 * x 3 +
        (4 : ℝ) * fg3 * x 3 ^ 3 - (4 : ℝ) * fg3 * x 3 + fh00 * x 1 ^ 4 +
        (2 : ℝ) * fh00 * x 1 ^ 2 * x 2 ^ 2 + (2 : ℝ) * fh00 * x 1 ^ 2 * x 3 ^ 2 -
        fh00 * x 1 ^ 2 + fh00 * x 2 ^ 4 + (2 : ℝ) * fh00 * x 2 ^ 2 * x 3 ^ 2 -
        fh00 * x 2 ^ 2 + fh00 * x 3 ^ 4 - fh00 * x 3 ^ 2 - fh11 * x 1 ^ 2 * x 2 ^ 2 -
        fh11 * x 1 ^ 2 * x 3 ^ 2 - fh11 * x 1 ^ 2 - fh11 * x 2 ^ 4 -
        (2 : ℝ) * fh11 * x 2 ^ 2 * x 3 ^ 2 + fh11 * x 2 ^ 2 - fh11 * x 3 ^ 4 +
        fh11 * x 3 ^ 2 + fh11 + (2 : ℝ) * fh12 * x 1 ^ 3 * x 2 +
        (2 : ℝ) * fh12 * x 1 * x 2 ^ 3 + (2 : ℝ) * fh12 * x 1 * x 2 * x 3 ^ 2 -
        (4 : ℝ) * fh12 * x 1 * x 2 + (2 : ℝ) * fh13 * x 1 ^ 3 * x 3 +
        (2 : ℝ) * fh13 * x 1 * x 2 ^ 2 * x 3 + (2 : ℝ) * fh13 * x 1 * x 3 ^ 3 -
        (4 : ℝ) * fh13 * x 1 * x 3 - fh22 * x 1 ^ 4 - fh22 * x 1 ^ 2 * x 2 ^ 2 -
        (2 : ℝ) * fh22 * x 1 ^ 2 * x 3 ^ 2 + fh22 * x 1 ^ 2 - fh22 * x 2 ^ 2 * x 3 ^ 2 -
        fh22 * x 2 ^ 2 - fh22 * x 3 ^ 4 + fh22 * x 3 ^ 2 + fh22 +
        (2 : ℝ) * fh23 * x 1 ^ 2 * x 2 * x 3 + (2 : ℝ) * fh23 * x 2 ^ 3 * x 3 +
        (2 : ℝ) * fh23 * x 2 * x 3 ^ 3 - (4 : ℝ) * fh23 * x 2 * x 3 - fh33 * x 1 ^ 4 -
        (2 : ℝ) * fh33 * x 1 ^ 2 * x 2 ^ 2 - fh33 * x 1 ^ 2 * x 3 ^ 2 + fh33 * x 1 ^ 2 -
        fh33 * x 2 ^ 4 - fh33 * x 2 ^ 2 * x 3 ^ 2 + fh33 * x 2 ^ 2 - fh33 * x 3 ^ 2 +
        fh33 - (4 : ℝ) * fv * x 1 ^ 4 - (8 : ℝ) * fv * x 1 ^ 2 * x 2 ^ 2 -
        (8 : ℝ) * fv * x 1 ^ 2 * x 3 ^ 2 + (8 : ℝ) * fv * x 1 ^ 2 -
        (4 : ℝ) * fv * x 2 ^ 4 - (8 : ℝ) * fv * x 2 ^ 2 * x 3 ^ 2 +
        (8 : ℝ) * fv * x 2 ^ 2 - (4 : ℝ) * fv * x 3 ^ 4 + (8 : ℝ) * fv * x 3 ^ 2 -
        (8 : ℝ) * fv) * hr2

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
private theorem sectorQvv_ricci_interior_unit {F : Spacetime4 → ℝ}
    (hFC2 : ContDiffOn ℝ 2 F SelfSimilarDoubleCone)
    (hHom : IsZeroHomogOnCone F)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (hr2_one : spatialRadiusSq x = 1) :
    let R := linearizedRicciWithin SelfSimilarDoubleCone (sectorQvv F) x
    (bilinearEval R (incomingNullGen x) (incomingNullGen x) = 0) ∧
    (bilinearEval R (outgoingNullGen x) (outgoingNullGen x) = dtWithin F x - (1 / 2 : ℝ) * sphereLapWithin F x) ∧
    (∀ i : Fin 3, bilinearEval R (outgoingNullGen x) (sphereProjVec i x) = -(1 / 4 : ℝ) * (1 + x 0) * sphereProjDerivWithin i (dtWithin F) x) ∧
    (∀ i : Fin 3, bilinearEval R (incomingNullGen x) (sphereProjVec i x) = 0) ∧
    (bilinearEval R (incomingNullGen x) (outgoingNullGen x) = -(1 / 4 : ℝ) * (1 + x 0) ^ 2 * dt2Within F x) ∧
    ((∑ k : Fin 3, bilinearEval R (sphereProjVec k x) (sphereProjVec k x)) = (1 / 2 : ℝ) * F x - (1 / 2 : ℝ) * (1 + x 0) * dtWithin F x) := by
  intro R
  have hr_x : spatialRadius x = 1 := by simp [spatialRadius, hr2_one]
  have hr2 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 1 = 0 := by
    unfold spatialRadiusSq at hr2_one; linarith
  have hFc2 : ContDiffAt ℝ 2 F x :=
    hFC2.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
  let J := Jet2Val.ofScalarSymm F x
  have JF : HasJet2At x F J := HasJet2At.of_c2_symm hFc2
  rcases euler_jet2_eqs_of_isZeroHomog hFC2 hHom hx with ⟨he0, he1_0, he1_1, he1_2, he1_3⟩
  let fv : ℝ := F x
  let fg0 : ℝ := partialDeriv F 0 x
  let fg1 : ℝ := partialDeriv F 1 x
  let fg2 : ℝ := partialDeriv F 2 x
  let fg3 : ℝ := partialDeriv F 3 x
  let fh00 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 0 x
  let fh01 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 1 x
  let fh02 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 2 x
  let fh03 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 3 x
  let fh11 : ℝ := partialDeriv (fun y => partialDeriv F 1 y) 1 x
  let fh12 : ℝ := partialDeriv (fun y => partialDeriv F 1 y) 2 x
  let fh13 : ℝ := partialDeriv (fun y => partialDeriv F 1 y) 3 x
  let fh22 : ℝ := partialDeriv (fun y => partialDeriv F 2 y) 2 x
  let fh23 : ℝ := partialDeriv (fun y => partialDeriv F 2 y) 3 x
  let fh33 : ℝ := partialDeriv (fun y => partialDeriv F 3 y) 3 x
  have hfv : F x = fv := rfl
  change x 0 * fg0 + x 1 * fg1 + x 2 * fg2 + x 3 * fg3 = 0 at he0
  change fg0 + x 0 * fh00 + x 1 * fh01 + x 2 * fh02 + x 3 * fh03 = 0 at he1_0
  change fg1 + x 0 * fh01 + x 1 * fh11 + x 2 * fh12 + x 3 * fh13 = 0 at he1_1
  change fg2 + x 0 * fh02 + x 1 * fh12 + x 2 * fh22 + x 3 * fh23 = 0 at he1_2
  change fg3 + x 0 * fh03 + x 1 * fh13 + x 2 * fh23 + x 3 * fh33 = 0 at he1_3
  let MJ : Fin 4 → Fin 4 → Jet2Val := fun μ ν => ((Jet2Val.dv x μ).mul (Jet2Val.dv x ν)).mul J
  have hMJ : ∀ μ ν : Fin 4, HasJet2At x (fun y => sectorQvv F y μ ν) (MJ μ ν) := by
    intro μ ν
    dsimp only [sectorQvv, MJ, Matrix.of_apply]
    exact ((HasJet2At.dv_unit hx.1 hr2_one μ).mul (HasJet2At.dv_unit hx.1 hr2_one ν)).mul JF
  have hR_eq : ∀ α β : Fin 4, R α β = dricFromJet2 MJ α β :=
    fun α β => linearizedRicciWithin_eq_dricFromJet2 hx hMJ α β
  have hdt1 : dtWithin F x = fg0 := partialDerivWithin_eq_partialDeriv_on_interior F 0 hx
  have hdt2 : dt2Within F x = fh00 := partialDerivWithin_second_eq_on_interior F 0 0 hx
  have hlap : sphereLapWithin F x =
      (-x 3 * ((1 : ℝ) * fg3 - x 3 * fh22 + x 2 * fh23) +
        x 2 * (-x 3 * fh23 - (1 : ℝ) * fg2 + x 2 * fh33)) +
      (x 3 * (x 3 * fh11 - (1 : ℝ) * fg3 - x 1 * fh13) -
        x 1 * ((1 : ℝ) * fg1 + x 3 * fh13 - x 1 * fh33)) +
      (-x 2 * (-x 2 * fh11 + (1 : ℝ) * fg2 + x 1 * fh12) +
        x 1 * (-(1 : ℝ) * fg1 - x 2 * fh12 + x 1 * fh22)) :=
    sphereLapWithin_eq_jet2_on_interior hFC2 hx
  have hP0 : sphereProjDerivWithin 0 F x =
      (1 - x 1 * x 1) * fg1 + (0 - x 1 * x 2) * fg2 + (0 - x 1 * x 3) * fg3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := F) hx hr2_one 0
  have hP1 : sphereProjDerivWithin 1 F x =
      (0 - x 2 * x 1) * fg1 + (1 - x 2 * x 2) * fg2 + (0 - x 2 * x 3) * fg3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := F) hx hr2_one 1
  have hP2 : sphereProjDerivWithin 2 F x =
      (0 - x 3 * x 1) * fg1 + (0 - x 3 * x 2) * fg2 + (1 - x 3 * x 3) * fg3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := F) hx hr2_one 2
  have hPdt0 : sphereProjDerivWithin 0 (dtWithin F) x =
      (1 - x 1 * x 1) * fh01 + (0 - x 1 * x 2) * fh02 + (0 - x 1 * x 3) * fh03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit hFC2 hx hr2_one 0
  have hPdt1 : sphereProjDerivWithin 1 (dtWithin F) x =
      (0 - x 2 * x 1) * fh01 + (1 - x 2 * x 2) * fh02 + (0 - x 2 * x 3) * fh03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit hFC2 hx hr2_one 1
  have hPdt2 : sphereProjDerivWithin 2 (dtWithin F) x =
      (0 - x 3 * x 1) * fh01 + (0 - x 3 * x 2) * fh02 + (1 - x 3 * x 3) * fh03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit hFC2 hx hr2_one 2
  have hm0 : minkowskiMetric 0 0 = -1 := rfl
  have hm1 : minkowskiMetric 1 1 = 1 := rfl
  have hm2 : minkowskiMetric 2 2 = 1 := rfl
  have hm3 : minkowskiMetric 3 3 = 1 := rfl
  have hIn_vec : ∀ μ : Fin 4, incomingNullGen x μ = fin4Select 1 (-x 1) (-x 2) (-x 3) μ := by
    intro μ; fin_cases μ <;> simp [hr_x]
  have hOut_vec : ∀ μ : Fin 4, outgoingNullGen x μ = fin4Select 1 (x 1) (x 2) (x 3) μ := by
    intro μ; fin_cases μ <;> simp [hr_x]
  have hPv_vec : ∀ k : Fin 3, ∀ μ : Fin 4, sphereProjVec k x μ =
      fin4Select 0 ((if (0 : Fin 3) = k then 1 else 0) - x k.succ * x 1)
        ((if (1 : Fin 3) = k then 1 else 0) - x k.succ * x 2)
        ((if (2 : Fin 3) = k then 1 else 0) - x k.succ * x 3) μ := by
    intro k μ
    fin_cases μ
    · exact sphereProjVec_zero k x
    · simpa [hr2_one] using sphereProjVec_succ k 0 x
    · simpa [hr2_one] using sphereProjVec_succ k 1 x
    · simpa [hr2_one] using sphereProjVec_succ k 2 x
  have hR00 : R 0 0 = (-1 / 4 : ℝ) * (x 1) ^ 2 * fg0 + (-1 / 8 : ℝ) * (x 1) ^ 2 * fh00 + (1 / 4 : ℝ) * (x 1) * fh01 + (-1 / 4 : ℝ) * (x 2) ^ 2 * fg0 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fh00 + (1 / 4 : ℝ) * (x 2) * fh02 + (-1 / 4 : ℝ) * (x 3) ^ 2 * fg0 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fh00 + (1 / 4 : ℝ) * (x 3) * fh03 + (3 / 4 : ℝ) * fg0 + (-1 / 8 : ℝ) * fh11 + (-1 / 8 : ℝ) * fh22 + (-1 / 8 : ℝ) * fh33 := by
    rw [hR_eq 0 0]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR01 : R 0 1 = (1 / 8 : ℝ) * (x 1) * (x 2) * fg2 + (1 / 8 : ℝ) * (x 1) * (x 2) * fh02 + (1 / 8 : ℝ) * (x 1) * (x 3) * fg3 + (1 / 8 : ℝ) * (x 1) * (x 3) * fh03 + (1 / 4 : ℝ) * (x 1) * fg0 + (-1 / 8 : ℝ) * (x 1) * fh22 + (-1 / 8 : ℝ) * (x 1) * fh33 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fg1 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fh01 + (1 / 8 : ℝ) * (x 2) * fh12 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fg1 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fh01 + (1 / 8 : ℝ) * (x 3) * fh13 + (1 / 4 : ℝ) * fg1 := by
    rw [hR_eq 0 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR02 : R 0 2 = (-1 / 8 : ℝ) * (x 1) ^ 2 * fg2 + (-1 / 8 : ℝ) * (x 1) ^ 2 * fh02 + (1 / 8 : ℝ) * (x 1) * (x 2) * fg1 + (1 / 8 : ℝ) * (x 1) * (x 2) * fh01 + (1 / 8 : ℝ) * (x 1) * fh12 + (1 / 8 : ℝ) * (x 2) * (x 3) * fg3 + (1 / 8 : ℝ) * (x 2) * (x 3) * fh03 + (1 / 4 : ℝ) * (x 2) * fg0 + (-1 / 8 : ℝ) * (x 2) * fh11 + (-1 / 8 : ℝ) * (x 2) * fh33 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fg2 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fh02 + (1 / 8 : ℝ) * (x 3) * fh23 + (1 / 4 : ℝ) * fg2 := by
    rw [hR_eq 0 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR03 : R 0 3 = (-1 / 8 : ℝ) * (x 1) ^ 2 * fg3 + (-1 / 8 : ℝ) * (x 1) ^ 2 * fh03 + (1 / 8 : ℝ) * (x 1) * (x 3) * fg1 + (1 / 8 : ℝ) * (x 1) * (x 3) * fh01 + (1 / 8 : ℝ) * (x 1) * fh13 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fg3 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fh03 + (1 / 8 : ℝ) * (x 2) * (x 3) * fg2 + (1 / 8 : ℝ) * (x 2) * (x 3) * fh02 + (1 / 8 : ℝ) * (x 2) * fh23 + (1 / 4 : ℝ) * (x 3) * fg0 + (-1 / 8 : ℝ) * (x 3) * fh11 + (-1 / 8 : ℝ) * (x 3) * fh22 + (1 / 4 : ℝ) * fg3 := by
    rw [hR_eq 0 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR10 : R 1 0 = (1 / 8 : ℝ) * (x 1) * (x 2) * fg2 + (1 / 8 : ℝ) * (x 1) * (x 2) * fh02 + (1 / 8 : ℝ) * (x 1) * (x 3) * fg3 + (1 / 8 : ℝ) * (x 1) * (x 3) * fh03 + (1 / 4 : ℝ) * (x 1) * fg0 + (-1 / 8 : ℝ) * (x 1) * fh22 + (-1 / 8 : ℝ) * (x 1) * fh33 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fg1 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fh01 + (1 / 8 : ℝ) * (x 2) * fh12 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fg1 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fh01 + (1 / 8 : ℝ) * (x 3) * fh13 + (1 / 4 : ℝ) * fg1 := by
    rw [← hR01, hR_eq 1 0, hR_eq 0 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR11 : R 1 1 = (1 / 4 : ℝ) * (x 1) ^ 2 * fg0 + (1 / 8 : ℝ) * (x 1) ^ 2 * fh00 + (-1 / 8 : ℝ) * (x 1) ^ 2 * fh22 + (-1 / 8 : ℝ) * (x 1) ^ 2 * fh33 + (-1 / 2 : ℝ) * (x 1) ^ 2 * fv + (1 / 4 : ℝ) * (x 1) * (x 2) * fh12 + (1 / 4 : ℝ) * (x 1) * (x 3) * fh13 + (1 / 2 : ℝ) * (x 1) * fg1 + (-1 / 4 : ℝ) * (x 1) * fh01 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fh11 + (-1 / 4 : ℝ) * (x 2) ^ 2 * fv + (1 / 4 : ℝ) * (x 2) * fg2 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fh11 + (-1 / 4 : ℝ) * (x 3) ^ 2 * fv + (1 / 4 : ℝ) * (x 3) * fg3 + (-1 / 4 : ℝ) * fg0 + (1 / 8 : ℝ) * fh11 + (1 / 2 : ℝ) * fv := by
    rw [hR_eq 1 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR12 : R 1 2 = (1 / 4 : ℝ) * (x 1) * (x 2) * fg0 + (1 / 8 : ℝ) * (x 1) * (x 2) * fh00 + (-1 / 8 : ℝ) * (x 1) * (x 2) * fh33 + (-1 / 4 : ℝ) * (x 1) * (x 2) * fv + (1 / 8 : ℝ) * (x 1) * (x 3) * fh23 + (1 / 8 : ℝ) * (x 1) * fg2 + (-1 / 8 : ℝ) * (x 1) * fh02 + (1 / 8 : ℝ) * (x 2) * (x 3) * fh13 + (1 / 8 : ℝ) * (x 2) * fg1 + (-1 / 8 : ℝ) * (x 2) * fh01 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fh12 + (1 / 8 : ℝ) * fh12 := by
    rw [hR_eq 1 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR13 : R 1 3 = (1 / 8 : ℝ) * (x 1) * (x 2) * fh23 + (1 / 4 : ℝ) * (x 1) * (x 3) * fg0 + (1 / 8 : ℝ) * (x 1) * (x 3) * fh00 + (-1 / 8 : ℝ) * (x 1) * (x 3) * fh22 + (-1 / 4 : ℝ) * (x 1) * (x 3) * fv + (1 / 8 : ℝ) * (x 1) * fg3 + (-1 / 8 : ℝ) * (x 1) * fh03 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fh13 + (1 / 8 : ℝ) * (x 2) * (x 3) * fh12 + (1 / 8 : ℝ) * (x 3) * fg1 + (-1 / 8 : ℝ) * (x 3) * fh01 + (1 / 8 : ℝ) * fh13 := by
    rw [hR_eq 1 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR20 : R 2 0 = (-1 / 8 : ℝ) * (x 1) ^ 2 * fg2 + (-1 / 8 : ℝ) * (x 1) ^ 2 * fh02 + (1 / 8 : ℝ) * (x 1) * (x 2) * fg1 + (1 / 8 : ℝ) * (x 1) * (x 2) * fh01 + (1 / 8 : ℝ) * (x 1) * fh12 + (1 / 8 : ℝ) * (x 2) * (x 3) * fg3 + (1 / 8 : ℝ) * (x 2) * (x 3) * fh03 + (1 / 4 : ℝ) * (x 2) * fg0 + (-1 / 8 : ℝ) * (x 2) * fh11 + (-1 / 8 : ℝ) * (x 2) * fh33 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fg2 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fh02 + (1 / 8 : ℝ) * (x 3) * fh23 + (1 / 4 : ℝ) * fg2 := by
    rw [← hR02, hR_eq 2 0, hR_eq 0 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR21 : R 2 1 = (1 / 4 : ℝ) * (x 1) * (x 2) * fg0 + (1 / 8 : ℝ) * (x 1) * (x 2) * fh00 + (-1 / 8 : ℝ) * (x 1) * (x 2) * fh33 + (-1 / 4 : ℝ) * (x 1) * (x 2) * fv + (1 / 8 : ℝ) * (x 1) * (x 3) * fh23 + (1 / 8 : ℝ) * (x 1) * fg2 + (-1 / 8 : ℝ) * (x 1) * fh02 + (1 / 8 : ℝ) * (x 2) * (x 3) * fh13 + (1 / 8 : ℝ) * (x 2) * fg1 + (-1 / 8 : ℝ) * (x 2) * fh01 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fh12 + (1 / 8 : ℝ) * fh12 := by
    rw [← hR12, hR_eq 2 1, hR_eq 1 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR22 : R 2 2 = (-1 / 8 : ℝ) * (x 1) ^ 2 * fh22 + (-1 / 4 : ℝ) * (x 1) ^ 2 * fv + (1 / 4 : ℝ) * (x 1) * (x 2) * fh12 + (1 / 4 : ℝ) * (x 1) * fg1 + (1 / 4 : ℝ) * (x 2) ^ 2 * fg0 + (1 / 8 : ℝ) * (x 2) ^ 2 * fh00 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fh11 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fh33 + (-1 / 2 : ℝ) * (x 2) ^ 2 * fv + (1 / 4 : ℝ) * (x 2) * (x 3) * fh23 + (1 / 2 : ℝ) * (x 2) * fg2 + (-1 / 4 : ℝ) * (x 2) * fh02 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fh22 + (-1 / 4 : ℝ) * (x 3) ^ 2 * fv + (1 / 4 : ℝ) * (x 3) * fg3 + (-1 / 4 : ℝ) * fg0 + (1 / 8 : ℝ) * fh22 + (1 / 2 : ℝ) * fv := by
    rw [hR_eq 2 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR23 : R 2 3 = (-1 / 8 : ℝ) * (x 1) ^ 2 * fh23 + (1 / 8 : ℝ) * (x 1) * (x 2) * fh13 + (1 / 8 : ℝ) * (x 1) * (x 3) * fh12 + (1 / 4 : ℝ) * (x 2) * (x 3) * fg0 + (1 / 8 : ℝ) * (x 2) * (x 3) * fh00 + (-1 / 8 : ℝ) * (x 2) * (x 3) * fh11 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fv + (1 / 8 : ℝ) * (x 2) * fg3 + (-1 / 8 : ℝ) * (x 2) * fh03 + (1 / 8 : ℝ) * (x 3) * fg2 + (-1 / 8 : ℝ) * (x 3) * fh02 + (1 / 8 : ℝ) * fh23 := by
    rw [hR_eq 2 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR30 : R 3 0 = (-1 / 8 : ℝ) * (x 1) ^ 2 * fg3 + (-1 / 8 : ℝ) * (x 1) ^ 2 * fh03 + (1 / 8 : ℝ) * (x 1) * (x 3) * fg1 + (1 / 8 : ℝ) * (x 1) * (x 3) * fh01 + (1 / 8 : ℝ) * (x 1) * fh13 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fg3 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fh03 + (1 / 8 : ℝ) * (x 2) * (x 3) * fg2 + (1 / 8 : ℝ) * (x 2) * (x 3) * fh02 + (1 / 8 : ℝ) * (x 2) * fh23 + (1 / 4 : ℝ) * (x 3) * fg0 + (-1 / 8 : ℝ) * (x 3) * fh11 + (-1 / 8 : ℝ) * (x 3) * fh22 + (1 / 4 : ℝ) * fg3 := by
    rw [← hR03, hR_eq 3 0, hR_eq 0 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR31 : R 3 1 = (1 / 8 : ℝ) * (x 1) * (x 2) * fh23 + (1 / 4 : ℝ) * (x 1) * (x 3) * fg0 + (1 / 8 : ℝ) * (x 1) * (x 3) * fh00 + (-1 / 8 : ℝ) * (x 1) * (x 3) * fh22 + (-1 / 4 : ℝ) * (x 1) * (x 3) * fv + (1 / 8 : ℝ) * (x 1) * fg3 + (-1 / 8 : ℝ) * (x 1) * fh03 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fh13 + (1 / 8 : ℝ) * (x 2) * (x 3) * fh12 + (1 / 8 : ℝ) * (x 3) * fg1 + (-1 / 8 : ℝ) * (x 3) * fh01 + (1 / 8 : ℝ) * fh13 := by
    rw [← hR13, hR_eq 3 1, hR_eq 1 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR32 : R 3 2 = (-1 / 8 : ℝ) * (x 1) ^ 2 * fh23 + (1 / 8 : ℝ) * (x 1) * (x 2) * fh13 + (1 / 8 : ℝ) * (x 1) * (x 3) * fh12 + (1 / 4 : ℝ) * (x 2) * (x 3) * fg0 + (1 / 8 : ℝ) * (x 2) * (x 3) * fh00 + (-1 / 8 : ℝ) * (x 2) * (x 3) * fh11 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fv + (1 / 8 : ℝ) * (x 2) * fg3 + (-1 / 8 : ℝ) * (x 2) * fh03 + (1 / 8 : ℝ) * (x 3) * fg2 + (-1 / 8 : ℝ) * (x 3) * fh02 + (1 / 8 : ℝ) * fh23 := by
    rw [← hR23, hR_eq 3 2, hR_eq 2 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR33 : R 3 3 = (-1 / 8 : ℝ) * (x 1) ^ 2 * fh33 + (-1 / 4 : ℝ) * (x 1) ^ 2 * fv + (1 / 4 : ℝ) * (x 1) * (x 3) * fh13 + (1 / 4 : ℝ) * (x 1) * fg1 + (-1 / 8 : ℝ) * (x 2) ^ 2 * fh33 + (-1 / 4 : ℝ) * (x 2) ^ 2 * fv + (1 / 4 : ℝ) * (x 2) * (x 3) * fh23 + (1 / 4 : ℝ) * (x 2) * fg2 + (1 / 4 : ℝ) * (x 3) ^ 2 * fg0 + (1 / 8 : ℝ) * (x 3) ^ 2 * fh00 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fh11 + (-1 / 8 : ℝ) * (x 3) ^ 2 * fh22 + (-1 / 2 : ℝ) * (x 3) ^ 2 * fv + (1 / 2 : ℝ) * (x 3) * fg3 + (-1 / 4 : ℝ) * (x 3) * fh03 + (-1 / 4 : ℝ) * fg0 + (1 / 8 : ℝ) * fh33 + (1 / 2 : ℝ) * fv := by
    rw [hR_eq 3 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bilinearEval, Fin.sum_univ_four, hIn_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    linear_combination
      ((1 / 4 : ℝ) * fg0 * x 1 ^ 2 + (1 / 4 : ℝ) * fg0 * x 2 ^ 2 + (1 / 4 : ℝ) * fg0 * x 3 ^ 2 -
        (3 / 4 : ℝ) * fg0 + (1 / 2 : ℝ) * fg1 * x 1 + (1 / 2 : ℝ) * fg2 * x 2 +
        (1 / 2 : ℝ) * fg3 * x 3 + (1 / 8 : ℝ) * fh00 * x 1 ^ 2 +
        (1 / 8 : ℝ) * fh00 * x 2 ^ 2 + (1 / 8 : ℝ) * fh00 * x 3 ^ 2 -
        (1 / 4 : ℝ) * fh01 * x 1 - (1 / 4 : ℝ) * fh02 * x 2 - (1 / 4 : ℝ) * fh03 * x 3 -
        (1 / 8 : ℝ) * fh11 * x 2 ^ 2 - (1 / 8 : ℝ) * fh11 * x 3 ^ 2 +
        (1 / 8 : ℝ) * fh11 + (1 / 4 : ℝ) * fh12 * x 1 * x 2 +
        (1 / 4 : ℝ) * fh13 * x 1 * x 3 - (1 / 8 : ℝ) * fh22 * x 1 ^ 2 -
        (1 / 8 : ℝ) * fh22 * x 3 ^ 2 + (1 / 8 : ℝ) * fh22 +
        (1 / 4 : ℝ) * fh23 * x 2 * x 3 - (1 / 8 : ℝ) * fh33 * x 1 ^ 2 -
        (1 / 8 : ℝ) * fh33 * x 2 ^ 2 + (1 / 8 : ℝ) * fh33 - (1 / 2 : ℝ) * fv * x 1 ^ 2 -
        (1 / 2 : ℝ) * fv * x 2 ^ 2 - (1 / 2 : ℝ) * fv * x 3 ^ 2) * hr2
  · simp only [bilinearEval, Fin.sum_univ_four, hOut_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    rw [hdt1]
    rw [hlap]
    linear_combination
      ((1 / 4 : ℝ) * fg0 * x 1 ^ 2 + (1 / 4 : ℝ) * fg0 * x 2 ^ 2 + (1 / 4 : ℝ) * fg0 * x 3 ^ 2 +
        (1 / 4 : ℝ) * fg0 + (1 / 2 : ℝ) * fg1 * x 1 + (1 / 2 : ℝ) * fg2 * x 2 +
        (1 / 2 : ℝ) * fg3 * x 3 + (1 / 8 : ℝ) * fh00 * x 1 ^ 2 +
        (1 / 8 : ℝ) * fh00 * x 2 ^ 2 + (1 / 8 : ℝ) * fh00 * x 3 ^ 2 -
        (1 / 4 : ℝ) * fh01 * x 1 - (1 / 4 : ℝ) * fh02 * x 2 - (1 / 4 : ℝ) * fh03 * x 3 -
        (1 / 8 : ℝ) * fh11 * x 2 ^ 2 - (1 / 8 : ℝ) * fh11 * x 3 ^ 2 +
        (1 / 8 : ℝ) * fh11 + (1 / 4 : ℝ) * fh12 * x 1 * x 2 +
        (1 / 4 : ℝ) * fh13 * x 1 * x 3 - (1 / 8 : ℝ) * fh22 * x 1 ^ 2 -
        (1 / 8 : ℝ) * fh22 * x 3 ^ 2 + (1 / 8 : ℝ) * fh22 +
        (1 / 4 : ℝ) * fh23 * x 2 * x 3 - (1 / 8 : ℝ) * fh33 * x 1 ^ 2 -
        (1 / 8 : ℝ) * fh33 * x 2 ^ 2 + (1 / 8 : ℝ) * fh33 - (1 / 2 : ℝ) * fv * x 1 ^ 2 -
        (1 / 2 : ℝ) * fv * x 2 ^ 2 - (1 / 2 : ℝ) * fv * x 3 ^ 2) * hr2
  · intro i
    fin_cases i
    · simp only [fin3_mk_zero, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hPdt0]
      simp only [fin3_succ_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (-((1 / 4 : ℝ) * x 1 ^ 2) + (1 / 4 : ℝ)) * he1_1 +
        (-((1 / 4 : ℝ) * x 1 * x 2)) * he1_2 +
        (-((1 / 4 : ℝ) * x 1 * x 3)) * he1_3 +
        (-((1 / 4 : ℝ) * fg0 * x 1 ^ 3) - (1 / 4 : ℝ) * fg0 * x 1 * x 2 ^ 2 -
          (1 / 4 : ℝ) * fg0 * x 1 * x 3 ^ 2 - (1 / 2 : ℝ) * fg1 * x 1 ^ 2 -
          (1 / 2 : ℝ) * fg2 * x 1 * x 2 - (1 / 2 : ℝ) * fg3 * x 1 * x 3 -
          (1 / 8 : ℝ) * fh00 * x 1 ^ 3 - (1 / 8 : ℝ) * fh00 * x 1 * x 2 ^ 2 -
          (1 / 8 : ℝ) * fh00 * x 1 * x 3 ^ 2 + (1 / 4 : ℝ) * fh01 * x 1 ^ 2 -
          (1 / 4 : ℝ) * fh01 + (1 / 4 : ℝ) * fh02 * x 1 * x 2 +
          (1 / 4 : ℝ) * fh03 * x 1 * x 3 + (1 / 8 : ℝ) * fh11 * x 1 * x 2 ^ 2 +
          (1 / 8 : ℝ) * fh11 * x 1 * x 3 ^ 2 + (1 / 8 : ℝ) * fh11 * x 1 -
          (1 / 4 : ℝ) * fh12 * x 1 ^ 2 * x 2 - (1 / 4 : ℝ) * fh13 * x 1 ^ 2 * x 3 +
          (1 / 8 : ℝ) * fh22 * x 1 ^ 3 + (1 / 8 : ℝ) * fh22 * x 1 * x 3 ^ 2 +
          (1 / 8 : ℝ) * fh22 * x 1 - (1 / 4 : ℝ) * fh23 * x 1 * x 2 * x 3 +
          (1 / 8 : ℝ) * fh33 * x 1 ^ 3 + (1 / 8 : ℝ) * fh33 * x 1 * x 2 ^ 2 +
          (1 / 8 : ℝ) * fh33 * x 1 + (1 / 2 : ℝ) * fv * x 1 ^ 3 +
          (1 / 2 : ℝ) * fv * x 1 * x 2 ^ 2 + (1 / 2 : ℝ) * fv * x 1 * x 3 ^ 2 -
          (1 / 2 : ℝ) * fv * x 1) * hr2
    · simp only [fin3_mk_one, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hPdt1]
      simp only [fin3_succ_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (-((1 / 4 : ℝ) * x 1 * x 2)) * he1_1 +
        (-((1 / 4 : ℝ) * x 2 ^ 2) + (1 / 4 : ℝ)) * he1_2 +
        (-((1 / 4 : ℝ) * x 2 * x 3)) * he1_3 +
        (-((1 / 4 : ℝ) * fg0 * x 1 ^ 2 * x 2) - (1 / 4 : ℝ) * fg0 * x 2 ^ 3 -
          (1 / 4 : ℝ) * fg0 * x 2 * x 3 ^ 2 - (1 / 2 : ℝ) * fg1 * x 1 * x 2 -
          (1 / 2 : ℝ) * fg2 * x 2 ^ 2 - (1 / 2 : ℝ) * fg3 * x 2 * x 3 -
          (1 / 8 : ℝ) * fh00 * x 1 ^ 2 * x 2 - (1 / 8 : ℝ) * fh00 * x 2 ^ 3 -
          (1 / 8 : ℝ) * fh00 * x 2 * x 3 ^ 2 + (1 / 4 : ℝ) * fh01 * x 1 * x 2 +
          (1 / 4 : ℝ) * fh02 * x 2 ^ 2 - (1 / 4 : ℝ) * fh02 +
          (1 / 4 : ℝ) * fh03 * x 2 * x 3 + (1 / 8 : ℝ) * fh11 * x 2 ^ 3 +
          (1 / 8 : ℝ) * fh11 * x 2 * x 3 ^ 2 + (1 / 8 : ℝ) * fh11 * x 2 -
          (1 / 4 : ℝ) * fh12 * x 1 * x 2 ^ 2 - (1 / 4 : ℝ) * fh13 * x 1 * x 2 * x 3 +
          (1 / 8 : ℝ) * fh22 * x 1 ^ 2 * x 2 + (1 / 8 : ℝ) * fh22 * x 2 * x 3 ^ 2 +
          (1 / 8 : ℝ) * fh22 * x 2 - (1 / 4 : ℝ) * fh23 * x 2 ^ 2 * x 3 +
          (1 / 8 : ℝ) * fh33 * x 1 ^ 2 * x 2 + (1 / 8 : ℝ) * fh33 * x 2 ^ 3 +
          (1 / 8 : ℝ) * fh33 * x 2 + (1 / 2 : ℝ) * fv * x 1 ^ 2 * x 2 +
          (1 / 2 : ℝ) * fv * x 2 ^ 3 + (1 / 2 : ℝ) * fv * x 2 * x 3 ^ 2 -
          (1 / 2 : ℝ) * fv * x 2) * hr2
    · simp only [fin3_mk_two, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hPdt2]
      simp only [fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (-((1 / 4 : ℝ) * x 1 * x 3)) * he1_1 +
        (-((1 / 4 : ℝ) * x 2 * x 3)) * he1_2 +
        ((1 / 4 : ℝ) * x 1 ^ 2 + (1 / 4 : ℝ) * x 2 ^ 2) * he1_3 +
        (-((1 / 4 : ℝ) * fg0 * x 1 ^ 2 * x 3) - (1 / 4 : ℝ) * fg0 * x 2 ^ 2 * x 3 -
          (1 / 4 : ℝ) * fg0 * x 3 ^ 3 - (1 / 2 : ℝ) * fg1 * x 1 * x 3 -
          (1 / 2 : ℝ) * fg2 * x 2 * x 3 - (1 / 2 : ℝ) * fg3 * x 3 ^ 2 -
          (1 / 4 : ℝ) * fg3 - (1 / 8 : ℝ) * fh00 * x 1 ^ 2 * x 3 -
          (1 / 8 : ℝ) * fh00 * x 2 ^ 2 * x 3 - (1 / 8 : ℝ) * fh00 * x 3 ^ 3 +
          (1 / 4 : ℝ) * fh01 * x 1 * x 3 + (1 / 4 : ℝ) * fh02 * x 2 * x 3 -
          (1 / 4 : ℝ) * fh03 * x 0 + (1 / 4 : ℝ) * fh03 * x 3 ^ 2 - (1 / 4 : ℝ) * fh03 +
          (1 / 8 : ℝ) * fh11 * x 2 ^ 2 * x 3 + (1 / 8 : ℝ) * fh11 * x 3 ^ 3 +
          (1 / 8 : ℝ) * fh11 * x 3 - (1 / 4 : ℝ) * fh12 * x 1 * x 2 * x 3 -
          (1 / 4 : ℝ) * fh13 * x 1 * x 3 ^ 2 - (1 / 4 : ℝ) * fh13 * x 1 +
          (1 / 8 : ℝ) * fh22 * x 1 ^ 2 * x 3 + (1 / 8 : ℝ) * fh22 * x 3 ^ 3 +
          (1 / 8 : ℝ) * fh22 * x 3 - (1 / 4 : ℝ) * fh23 * x 2 * x 3 ^ 2 -
          (1 / 4 : ℝ) * fh23 * x 2 + (1 / 8 : ℝ) * fh33 * x 1 ^ 2 * x 3 +
          (1 / 8 : ℝ) * fh33 * x 2 ^ 2 * x 3 - (1 / 8 : ℝ) * fh33 * x 3 +
          (1 / 2 : ℝ) * fv * x 1 ^ 2 * x 3 + (1 / 2 : ℝ) * fv * x 2 ^ 2 * x 3 +
          (1 / 2 : ℝ) * fv * x 3 ^ 3 - (1 / 2 : ℝ) * fv * x 3) * hr2
  · intro i
    fin_cases i
    · simp only [fin3_mk_zero, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      simp only [fin3_succ_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        ((1 / 4 : ℝ) * fg0 * x 1 ^ 3 + (1 / 4 : ℝ) * fg0 * x 1 * x 2 ^ 2 +
          (1 / 4 : ℝ) * fg0 * x 1 * x 3 ^ 2 - (1 / 2 : ℝ) * fg0 * x 1 +
          (1 / 2 : ℝ) * fg1 * x 1 ^ 2 - (1 / 4 : ℝ) * fg1 +
          (1 / 2 : ℝ) * fg2 * x 1 * x 2 + (1 / 2 : ℝ) * fg3 * x 1 * x 3 +
          (1 / 8 : ℝ) * fh00 * x 1 ^ 3 + (1 / 8 : ℝ) * fh00 * x 1 * x 2 ^ 2 +
          (1 / 8 : ℝ) * fh00 * x 1 * x 3 ^ 2 - (1 / 4 : ℝ) * fh01 * x 1 ^ 2 -
          (1 / 4 : ℝ) * fh02 * x 1 * x 2 - (1 / 4 : ℝ) * fh03 * x 1 * x 3 -
          (1 / 8 : ℝ) * fh11 * x 1 * x 2 ^ 2 - (1 / 8 : ℝ) * fh11 * x 1 * x 3 ^ 2 +
          (1 / 8 : ℝ) * fh11 * x 1 + (1 / 4 : ℝ) * fh12 * x 1 ^ 2 * x 2 +
          (1 / 4 : ℝ) * fh13 * x 1 ^ 2 * x 3 - (1 / 8 : ℝ) * fh22 * x 1 ^ 3 -
          (1 / 8 : ℝ) * fh22 * x 1 * x 3 ^ 2 + (1 / 8 : ℝ) * fh22 * x 1 +
          (1 / 4 : ℝ) * fh23 * x 1 * x 2 * x 3 - (1 / 8 : ℝ) * fh33 * x 1 ^ 3 -
          (1 / 8 : ℝ) * fh33 * x 1 * x 2 ^ 2 + (1 / 8 : ℝ) * fh33 * x 1 -
          (1 / 2 : ℝ) * fv * x 1 ^ 3 - (1 / 2 : ℝ) * fv * x 1 * x 2 ^ 2 -
          (1 / 2 : ℝ) * fv * x 1 * x 3 ^ 2 + (1 / 2 : ℝ) * fv * x 1) * hr2
    · simp only [fin3_mk_one, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      simp only [fin3_succ_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        ((1 / 4 : ℝ) * fg0 * x 1 ^ 2 * x 2 + (1 / 4 : ℝ) * fg0 * x 2 ^ 3 +
          (1 / 4 : ℝ) * fg0 * x 2 * x 3 ^ 2 - (1 / 2 : ℝ) * fg0 * x 2 +
          (1 / 2 : ℝ) * fg1 * x 1 * x 2 + (1 / 2 : ℝ) * fg2 * x 2 ^ 2 -
          (1 / 4 : ℝ) * fg2 + (1 / 2 : ℝ) * fg3 * x 2 * x 3 +
          (1 / 8 : ℝ) * fh00 * x 1 ^ 2 * x 2 + (1 / 8 : ℝ) * fh00 * x 2 ^ 3 +
          (1 / 8 : ℝ) * fh00 * x 2 * x 3 ^ 2 - (1 / 4 : ℝ) * fh01 * x 1 * x 2 -
          (1 / 4 : ℝ) * fh02 * x 2 ^ 2 - (1 / 4 : ℝ) * fh03 * x 2 * x 3 -
          (1 / 8 : ℝ) * fh11 * x 2 ^ 3 - (1 / 8 : ℝ) * fh11 * x 2 * x 3 ^ 2 +
          (1 / 8 : ℝ) * fh11 * x 2 + (1 / 4 : ℝ) * fh12 * x 1 * x 2 ^ 2 +
          (1 / 4 : ℝ) * fh13 * x 1 * x 2 * x 3 - (1 / 8 : ℝ) * fh22 * x 1 ^ 2 * x 2 -
          (1 / 8 : ℝ) * fh22 * x 2 * x 3 ^ 2 + (1 / 8 : ℝ) * fh22 * x 2 +
          (1 / 4 : ℝ) * fh23 * x 2 ^ 2 * x 3 - (1 / 8 : ℝ) * fh33 * x 1 ^ 2 * x 2 -
          (1 / 8 : ℝ) * fh33 * x 2 ^ 3 + (1 / 8 : ℝ) * fh33 * x 2 -
          (1 / 2 : ℝ) * fv * x 1 ^ 2 * x 2 - (1 / 2 : ℝ) * fv * x 2 ^ 3 -
          (1 / 2 : ℝ) * fv * x 2 * x 3 ^ 2 + (1 / 2 : ℝ) * fv * x 2) * hr2
    · simp only [fin3_mk_two, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      simp only [fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        ((1 / 4 : ℝ) * fg0 * x 1 ^ 2 * x 3 + (1 / 4 : ℝ) * fg0 * x 2 ^ 2 * x 3 +
          (1 / 4 : ℝ) * fg0 * x 3 ^ 3 - (1 / 2 : ℝ) * fg0 * x 3 +
          (1 / 2 : ℝ) * fg1 * x 1 * x 3 + (1 / 2 : ℝ) * fg2 * x 2 * x 3 +
          (1 / 2 : ℝ) * fg3 * x 3 ^ 2 - (1 / 4 : ℝ) * fg3 +
          (1 / 8 : ℝ) * fh00 * x 1 ^ 2 * x 3 + (1 / 8 : ℝ) * fh00 * x 2 ^ 2 * x 3 +
          (1 / 8 : ℝ) * fh00 * x 3 ^ 3 - (1 / 4 : ℝ) * fh01 * x 1 * x 3 -
          (1 / 4 : ℝ) * fh02 * x 2 * x 3 - (1 / 4 : ℝ) * fh03 * x 3 ^ 2 -
          (1 / 8 : ℝ) * fh11 * x 2 ^ 2 * x 3 - (1 / 8 : ℝ) * fh11 * x 3 ^ 3 +
          (1 / 8 : ℝ) * fh11 * x 3 + (1 / 4 : ℝ) * fh12 * x 1 * x 2 * x 3 +
          (1 / 4 : ℝ) * fh13 * x 1 * x 3 ^ 2 - (1 / 8 : ℝ) * fh22 * x 1 ^ 2 * x 3 -
          (1 / 8 : ℝ) * fh22 * x 3 ^ 3 + (1 / 8 : ℝ) * fh22 * x 3 +
          (1 / 4 : ℝ) * fh23 * x 2 * x 3 ^ 2 - (1 / 8 : ℝ) * fh33 * x 1 ^ 2 * x 3 -
          (1 / 8 : ℝ) * fh33 * x 2 ^ 2 * x 3 + (1 / 8 : ℝ) * fh33 * x 3 -
          (1 / 2 : ℝ) * fv * x 1 ^ 2 * x 3 - (1 / 2 : ℝ) * fv * x 2 ^ 2 * x 3 -
          (1 / 2 : ℝ) * fv * x 3 ^ 3 + (1 / 2 : ℝ) * fv * x 3) * hr2
  · simp only [bilinearEval, Fin.sum_univ_four, hIn_vec, hOut_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    rw [hdt2]
    linear_combination
      ((-1 / 4 : ℝ)) * he0 +
      ((1 / 4 : ℝ) * x 0 + (1 / 2 : ℝ)) * he1_0 +
      (-((1 / 4 : ℝ) * x 1)) * he1_1 +
      (-((1 / 4 : ℝ) * x 2)) * he1_2 +
      (-((1 / 4 : ℝ) * x 3)) * he1_3 +
      (-((1 / 4 : ℝ) * fg0 * x 1 ^ 2) - (1 / 4 : ℝ) * fg0 * x 2 ^ 2 -
        (1 / 4 : ℝ) * fg0 * x 3 ^ 2 - (1 / 4 : ℝ) * fg0 - (1 / 2 : ℝ) * fg1 * x 1 -
        (1 / 2 : ℝ) * fg2 * x 2 - (1 / 2 : ℝ) * fg3 * x 3 -
        (1 / 8 : ℝ) * fh00 * x 1 ^ 2 - (1 / 8 : ℝ) * fh00 * x 2 ^ 2 -
        (1 / 8 : ℝ) * fh00 * x 3 ^ 2 - (1 / 4 : ℝ) * fh00 + (1 / 4 : ℝ) * fh01 * x 1 +
        (1 / 4 : ℝ) * fh02 * x 2 + (1 / 4 : ℝ) * fh03 * x 3 +
        (1 / 8 : ℝ) * fh11 * x 2 ^ 2 + (1 / 8 : ℝ) * fh11 * x 3 ^ 2 +
        (1 / 8 : ℝ) * fh11 - (1 / 4 : ℝ) * fh12 * x 1 * x 2 -
        (1 / 4 : ℝ) * fh13 * x 1 * x 3 + (1 / 8 : ℝ) * fh22 * x 1 ^ 2 +
        (1 / 8 : ℝ) * fh22 * x 3 ^ 2 + (1 / 8 : ℝ) * fh22 -
        (1 / 4 : ℝ) * fh23 * x 2 * x 3 + (1 / 8 : ℝ) * fh33 * x 1 ^ 2 +
        (1 / 8 : ℝ) * fh33 * x 2 ^ 2 + (1 / 8 : ℝ) * fh33 + (1 / 2 : ℝ) * fv * x 1 ^ 2 +
        (1 / 2 : ℝ) * fv * x 2 ^ 2 + (1 / 2 : ℝ) * fv * x 3 ^ 2) * hr2
  · simp only [Fin.sum_univ_three, bilinearEval, Fin.sum_univ_four, hPv_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    rw [hdt1]
    rw [hfv]
    linear_combination
      ((1 / 2 : ℝ)) * he0 +
      ((1 / 4 : ℝ) * fg0 * x 1 ^ 4 + (1 / 2 : ℝ) * fg0 * x 1 ^ 2 * x 2 ^ 2 +
        (1 / 2 : ℝ) * fg0 * x 1 ^ 2 * x 3 ^ 2 - (1 / 2 : ℝ) * fg0 * x 1 ^ 2 +
        (1 / 4 : ℝ) * fg0 * x 2 ^ 4 + (1 / 2 : ℝ) * fg0 * x 2 ^ 2 * x 3 ^ 2 -
        (1 / 2 : ℝ) * fg0 * x 2 ^ 2 + (1 / 4 : ℝ) * fg0 * x 3 ^ 4 -
        (1 / 2 : ℝ) * fg0 * x 3 ^ 2 + (1 / 4 : ℝ) * fg0 + (1 / 2 : ℝ) * fg1 * x 1 ^ 3 +
        (1 / 2 : ℝ) * fg1 * x 1 * x 2 ^ 2 + (1 / 2 : ℝ) * fg1 * x 1 * x 3 ^ 2 -
        (1 / 2 : ℝ) * fg1 * x 1 + (1 / 2 : ℝ) * fg2 * x 1 ^ 2 * x 2 +
        (1 / 2 : ℝ) * fg2 * x 2 ^ 3 + (1 / 2 : ℝ) * fg2 * x 2 * x 3 ^ 2 -
        (1 / 2 : ℝ) * fg2 * x 2 + (1 / 2 : ℝ) * fg3 * x 1 ^ 2 * x 3 +
        (1 / 2 : ℝ) * fg3 * x 2 ^ 2 * x 3 + (1 / 2 : ℝ) * fg3 * x 3 ^ 3 -
        (1 / 2 : ℝ) * fg3 * x 3 + (1 / 8 : ℝ) * fh00 * x 1 ^ 4 +
        (1 / 4 : ℝ) * fh00 * x 1 ^ 2 * x 2 ^ 2 +
        (1 / 4 : ℝ) * fh00 * x 1 ^ 2 * x 3 ^ 2 - (1 / 8 : ℝ) * fh00 * x 1 ^ 2 +
        (1 / 8 : ℝ) * fh00 * x 2 ^ 4 + (1 / 4 : ℝ) * fh00 * x 2 ^ 2 * x 3 ^ 2 -
        (1 / 8 : ℝ) * fh00 * x 2 ^ 2 + (1 / 8 : ℝ) * fh00 * x 3 ^ 4 -
        (1 / 8 : ℝ) * fh00 * x 3 ^ 2 - (1 / 4 : ℝ) * fh01 * x 1 ^ 3 -
        (1 / 4 : ℝ) * fh01 * x 1 * x 2 ^ 2 - (1 / 4 : ℝ) * fh01 * x 1 * x 3 ^ 2 +
        (1 / 4 : ℝ) * fh01 * x 1 - (1 / 4 : ℝ) * fh02 * x 1 ^ 2 * x 2 -
        (1 / 4 : ℝ) * fh02 * x 2 ^ 3 - (1 / 4 : ℝ) * fh02 * x 2 * x 3 ^ 2 +
        (1 / 4 : ℝ) * fh02 * x 2 - (1 / 4 : ℝ) * fh03 * x 1 ^ 2 * x 3 -
        (1 / 4 : ℝ) * fh03 * x 2 ^ 2 * x 3 - (1 / 4 : ℝ) * fh03 * x 3 ^ 3 +
        (1 / 4 : ℝ) * fh03 * x 3 - (1 / 8 : ℝ) * fh11 * x 1 ^ 2 * x 2 ^ 2 -
        (1 / 8 : ℝ) * fh11 * x 1 ^ 2 * x 3 ^ 2 + (1 / 8 : ℝ) * fh11 * x 1 ^ 2 -
        (1 / 8 : ℝ) * fh11 * x 2 ^ 4 - (1 / 4 : ℝ) * fh11 * x 2 ^ 2 * x 3 ^ 2 +
        (1 / 8 : ℝ) * fh11 * x 2 ^ 2 - (1 / 8 : ℝ) * fh11 * x 3 ^ 4 +
        (1 / 8 : ℝ) * fh11 * x 3 ^ 2 - (1 / 8 : ℝ) * fh11 +
        (1 / 4 : ℝ) * fh12 * x 1 ^ 3 * x 2 + (1 / 4 : ℝ) * fh12 * x 1 * x 2 ^ 3 +
        (1 / 4 : ℝ) * fh12 * x 1 * x 2 * x 3 ^ 2 + (1 / 4 : ℝ) * fh13 * x 1 ^ 3 * x 3 +
        (1 / 4 : ℝ) * fh13 * x 1 * x 2 ^ 2 * x 3 + (1 / 4 : ℝ) * fh13 * x 1 * x 3 ^ 3 -
        (1 / 8 : ℝ) * fh22 * x 1 ^ 4 - (1 / 8 : ℝ) * fh22 * x 1 ^ 2 * x 2 ^ 2 -
        (1 / 4 : ℝ) * fh22 * x 1 ^ 2 * x 3 ^ 2 + (1 / 8 : ℝ) * fh22 * x 1 ^ 2 -
        (1 / 8 : ℝ) * fh22 * x 2 ^ 2 * x 3 ^ 2 + (1 / 8 : ℝ) * fh22 * x 2 ^ 2 -
        (1 / 8 : ℝ) * fh22 * x 3 ^ 4 + (1 / 8 : ℝ) * fh22 * x 3 ^ 2 -
        (1 / 8 : ℝ) * fh22 + (1 / 4 : ℝ) * fh23 * x 1 ^ 2 * x 2 * x 3 +
        (1 / 4 : ℝ) * fh23 * x 2 ^ 3 * x 3 + (1 / 4 : ℝ) * fh23 * x 2 * x 3 ^ 3 -
        (1 / 8 : ℝ) * fh33 * x 1 ^ 4 - (1 / 4 : ℝ) * fh33 * x 1 ^ 2 * x 2 ^ 2 -
        (1 / 8 : ℝ) * fh33 * x 1 ^ 2 * x 3 ^ 2 + (1 / 8 : ℝ) * fh33 * x 1 ^ 2 -
        (1 / 8 : ℝ) * fh33 * x 2 ^ 4 - (1 / 8 : ℝ) * fh33 * x 2 ^ 2 * x 3 ^ 2 +
        (1 / 8 : ℝ) * fh33 * x 2 ^ 2 + (1 / 8 : ℝ) * fh33 * x 3 ^ 2 -
        (1 / 8 : ℝ) * fh33 - (1 / 2 : ℝ) * fv * x 1 ^ 4 - fv * x 1 ^ 2 * x 2 ^ 2 -
        fv * x 1 ^ 2 * x 3 ^ 2 + fv * x 1 ^ 2 - (1 / 2 : ℝ) * fv * x 2 ^ 4 -
        fv * x 2 ^ 2 * x 3 ^ 2 + fv * x 2 ^ 2 - (1 / 2 : ℝ) * fv * x 3 ^ 4 +
        fv * x 3 ^ 2 - fv) * hr2

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
private theorem sectorTrG_ricci_interior_unit {F : Spacetime4 → ℝ}
    (hFC2 : ContDiffOn ℝ 2 F SelfSimilarDoubleCone)
    (hHom : IsZeroHomogOnCone F)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (hr2_one : spatialRadiusSq x = 1) :
    let R := linearizedRicciWithin SelfSimilarDoubleCone (sectorTrG F) x
    (bilinearEval R (incomingNullGen x) (incomingNullGen x) = -(1 / 2 : ℝ) * (1 + x 0) ^ 2 * dt2Within F x) ∧
    (bilinearEval R (outgoingNullGen x) (outgoingNullGen x) = -(1 / 2 : ℝ) * (1 - x 0) ^ 2 * dt2Within F x) ∧
    (∀ i : Fin 3, bilinearEval R (outgoingNullGen x) (sphereProjVec i x) = -(1 / 4 : ℝ) * (1 - x 0) * sphereProjDerivWithin i (dtWithin F) x) ∧
    (∀ i : Fin 3, bilinearEval R (incomingNullGen x) (sphereProjVec i x) = -(1 / 4 : ℝ) * (1 + x 0) * sphereProjDerivWithin i (dtWithin F) x) ∧
    (bilinearEval R (incomingNullGen x) (outgoingNullGen x) = -(1 / 2 : ℝ) * (1 - x 0 ^ 2) * dt2Within F x) ∧
    ((∑ k : Fin 3, bilinearEval R (sphereProjVec k x) (sphereProjVec k x)) = (1 / 2 : ℝ) * (1 - x 0 ^ 2) * dt2Within F x + x 0 * dtWithin F x - F x - (1 / 2 : ℝ) * sphereLapWithin F x) := by
  intro R
  have hr_x : spatialRadius x = 1 := by simp [spatialRadius, hr2_one]
  have hr2 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 1 = 0 := by
    unfold spatialRadiusSq at hr2_one; linarith
  have hFc2 : ContDiffAt ℝ 2 F x :=
    hFC2.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
  let J := Jet2Val.ofScalarSymm F x
  have JF : HasJet2At x F J := HasJet2At.of_c2_symm hFc2
  rcases euler_jet2_eqs_of_isZeroHomog hFC2 hHom hx with ⟨he0, he1_0, he1_1, he1_2, he1_3⟩
  let fv : ℝ := F x
  let fg0 : ℝ := partialDeriv F 0 x
  let fg1 : ℝ := partialDeriv F 1 x
  let fg2 : ℝ := partialDeriv F 2 x
  let fg3 : ℝ := partialDeriv F 3 x
  let fh00 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 0 x
  let fh01 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 1 x
  let fh02 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 2 x
  let fh03 : ℝ := partialDeriv (fun y => partialDeriv F 0 y) 3 x
  let fh11 : ℝ := partialDeriv (fun y => partialDeriv F 1 y) 1 x
  let fh12 : ℝ := partialDeriv (fun y => partialDeriv F 1 y) 2 x
  let fh13 : ℝ := partialDeriv (fun y => partialDeriv F 1 y) 3 x
  let fh22 : ℝ := partialDeriv (fun y => partialDeriv F 2 y) 2 x
  let fh23 : ℝ := partialDeriv (fun y => partialDeriv F 2 y) 3 x
  let fh33 : ℝ := partialDeriv (fun y => partialDeriv F 3 y) 3 x
  have hfv : F x = fv := rfl
  change x 0 * fg0 + x 1 * fg1 + x 2 * fg2 + x 3 * fg3 = 0 at he0
  change fg0 + x 0 * fh00 + x 1 * fh01 + x 2 * fh02 + x 3 * fh03 = 0 at he1_0
  change fg1 + x 0 * fh01 + x 1 * fh11 + x 2 * fh12 + x 3 * fh13 = 0 at he1_1
  change fg2 + x 0 * fh02 + x 1 * fh12 + x 2 * fh22 + x 3 * fh23 = 0 at he1_2
  change fg3 + x 0 * fh03 + x 1 * fh13 + x 2 * fh23 + x 3 * fh33 = 0 at he1_3
  let MJ : Fin 4 → Fin 4 → Jet2Val := fun μ ν => fin4Select (Jet2Val.const 0) (fin4Select (Jet2Val.const 0) (Jet2Val.smul (1 / 2 : ℝ) (J.mul (Jet2Val.projMat x 0 0))) (Jet2Val.smul (1 / 2 : ℝ) (J.mul (Jet2Val.projMat x 0 1))) (Jet2Val.smul (1 / 2 : ℝ) (J.mul (Jet2Val.projMat x 0 2))) ν) (fin4Select (Jet2Val.const 0) (Jet2Val.smul (1 / 2 : ℝ) (J.mul (Jet2Val.projMat x 1 0))) (Jet2Val.smul (1 / 2 : ℝ) (J.mul (Jet2Val.projMat x 1 1))) (Jet2Val.smul (1 / 2 : ℝ) (J.mul (Jet2Val.projMat x 1 2))) ν) (fin4Select (Jet2Val.const 0) (Jet2Val.smul (1 / 2 : ℝ) (J.mul (Jet2Val.projMat x 2 0))) (Jet2Val.smul (1 / 2 : ℝ) (J.mul (Jet2Val.projMat x 2 1))) (Jet2Val.smul (1 / 2 : ℝ) (J.mul (Jet2Val.projMat x 2 2))) ν) μ
  have hMJ : ∀ μ ν : Fin 4, HasJet2At x (fun y => sectorTrG F y μ ν) (MJ μ ν) := by
    intro μ ν
    dsimp only [sectorTrG, MJ, Matrix.of_apply]
    exact by
      fin_cases μ <;> fin_cases ν <;>
        dsimp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
          fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
      any_goals exact (HasJet2At.const x 0).congr_nhds (Filter.Eventually.of_forall fun y => by simp)
      all_goals exact (HasJet2At.smul_const (1 / 2 : ℝ) (JF.mul (HasJet2At.projMat_unit hx.1 hr2_one _ _))).congr_nhds (Filter.Eventually.of_forall fun y => by simp [Fin.sum_univ_three])
  have hR_eq : ∀ α β : Fin 4, R α β = dricFromJet2 MJ α β :=
    fun α β => linearizedRicciWithin_eq_dricFromJet2 hx hMJ α β
  have hdt1 : dtWithin F x = fg0 := partialDerivWithin_eq_partialDeriv_on_interior F 0 hx
  have hdt2 : dt2Within F x = fh00 := partialDerivWithin_second_eq_on_interior F 0 0 hx
  have hlap : sphereLapWithin F x =
      (-x 3 * ((1 : ℝ) * fg3 - x 3 * fh22 + x 2 * fh23) +
        x 2 * (-x 3 * fh23 - (1 : ℝ) * fg2 + x 2 * fh33)) +
      (x 3 * (x 3 * fh11 - (1 : ℝ) * fg3 - x 1 * fh13) -
        x 1 * ((1 : ℝ) * fg1 + x 3 * fh13 - x 1 * fh33)) +
      (-x 2 * (-x 2 * fh11 + (1 : ℝ) * fg2 + x 1 * fh12) +
        x 1 * (-(1 : ℝ) * fg1 - x 2 * fh12 + x 1 * fh22)) :=
    sphereLapWithin_eq_jet2_on_interior hFC2 hx
  have hP0 : sphereProjDerivWithin 0 F x =
      (1 - x 1 * x 1) * fg1 + (0 - x 1 * x 2) * fg2 + (0 - x 1 * x 3) * fg3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := F) hx hr2_one 0
  have hP1 : sphereProjDerivWithin 1 F x =
      (0 - x 2 * x 1) * fg1 + (1 - x 2 * x 2) * fg2 + (0 - x 2 * x 3) * fg3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := F) hx hr2_one 1
  have hP2 : sphereProjDerivWithin 2 F x =
      (0 - x 3 * x 1) * fg1 + (0 - x 3 * x 2) * fg2 + (1 - x 3 * x 3) * fg3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := F) hx hr2_one 2
  have hPdt0 : sphereProjDerivWithin 0 (dtWithin F) x =
      (1 - x 1 * x 1) * fh01 + (0 - x 1 * x 2) * fh02 + (0 - x 1 * x 3) * fh03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit hFC2 hx hr2_one 0
  have hPdt1 : sphereProjDerivWithin 1 (dtWithin F) x =
      (0 - x 2 * x 1) * fh01 + (1 - x 2 * x 2) * fh02 + (0 - x 2 * x 3) * fh03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit hFC2 hx hr2_one 1
  have hPdt2 : sphereProjDerivWithin 2 (dtWithin F) x =
      (0 - x 3 * x 1) * fh01 + (0 - x 3 * x 2) * fh02 + (1 - x 3 * x 3) * fh03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit hFC2 hx hr2_one 2
  have hm0 : minkowskiMetric 0 0 = -1 := rfl
  have hm1 : minkowskiMetric 1 1 = 1 := rfl
  have hm2 : minkowskiMetric 2 2 = 1 := rfl
  have hm3 : minkowskiMetric 3 3 = 1 := rfl
  have hIn_vec : ∀ μ : Fin 4, incomingNullGen x μ = fin4Select 1 (-x 1) (-x 2) (-x 3) μ := by
    intro μ; fin_cases μ <;> simp [hr_x]
  have hOut_vec : ∀ μ : Fin 4, outgoingNullGen x μ = fin4Select 1 (x 1) (x 2) (x 3) μ := by
    intro μ; fin_cases μ <;> simp [hr_x]
  have hPv_vec : ∀ k : Fin 3, ∀ μ : Fin 4, sphereProjVec k x μ =
      fin4Select 0 ((if (0 : Fin 3) = k then 1 else 0) - x k.succ * x 1)
        ((if (1 : Fin 3) = k then 1 else 0) - x k.succ * x 2)
        ((if (2 : Fin 3) = k then 1 else 0) - x k.succ * x 3) μ := by
    intro k μ
    fin_cases μ
    · exact sphereProjVec_zero k x
    · simpa [hr2_one] using sphereProjVec_succ k 0 x
    · simpa [hr2_one] using sphereProjVec_succ k 1 x
    · simpa [hr2_one] using sphereProjVec_succ k 2 x
  have hR00 : R 0 0 = (1 / 4 : ℝ) * (x 1) ^ 2 * fh00 + (1 / 4 : ℝ) * (x 2) ^ 2 * fh00 + (1 / 4 : ℝ) * (x 3) ^ 2 * fh00 + (-3 / 4 : ℝ) * fh00 := by
    rw [hR_eq 0 0]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable,
      fv, fg0, fg1, fg2, fg3, fh00, fh01, fh02, fh03, fh11, fh12, fh13, fh22, fh23, fh33]
    ring
  have hR01 : R 0 1 = (-1 / 4 : ℝ) * (x 1) * (x 2) * fh02 + (-1 / 4 : ℝ) * (x 1) * (x 3) * fh03 + (-1 / 2 : ℝ) * (x 1) * fg0 + (1 / 4 : ℝ) * (x 2) ^ 2 * fh01 + (1 / 4 : ℝ) * (x 3) ^ 2 * fh01 + (-1 / 2 : ℝ) * fh01 := by
    rw [hR_eq 0 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable,
      fv, fg0, fg1, fg2, fg3, fh00, fh01, fh02, fh03, fh11, fh12, fh13, fh22, fh23, fh33]
    ring
  have hR02 : R 0 2 = (1 / 4 : ℝ) * (x 1) ^ 2 * fh02 + (-1 / 4 : ℝ) * (x 1) * (x 2) * fh01 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fh03 + (-1 / 2 : ℝ) * (x 2) * fg0 + (1 / 4 : ℝ) * (x 3) ^ 2 * fh02 + (-1 / 2 : ℝ) * fh02 := by
    rw [hR_eq 0 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable,
      fv, fg0, fg1, fg2, fg3, fh00, fh01, fh02, fh03, fh11, fh12, fh13, fh22, fh23, fh33]
    ring
  have hR03 : R 0 3 = (1 / 4 : ℝ) * (x 1) ^ 2 * fh03 + (-1 / 4 : ℝ) * (x 1) * (x 3) * fh01 + (1 / 4 : ℝ) * (x 2) ^ 2 * fh03 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fh02 + (-1 / 2 : ℝ) * (x 3) * fg0 + (-1 / 2 : ℝ) * fh03 := by
    rw [hR_eq 0 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable,
      fv, fg0, fg1, fg2, fg3, fh00, fh01, fh02, fh03, fh11, fh12, fh13, fh22, fh23, fh33]
    ring
  have hR10 : R 1 0 = (-1 / 4 : ℝ) * (x 1) * (x 2) * fh02 + (-1 / 4 : ℝ) * (x 1) * (x 3) * fh03 + (-1 / 2 : ℝ) * (x 1) * fg0 + (1 / 4 : ℝ) * (x 2) ^ 2 * fh01 + (1 / 4 : ℝ) * (x 3) ^ 2 * fh01 + (-1 / 2 : ℝ) * fh01 := by
    rw [← hR01, hR_eq 1 0, hR_eq 0 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR11 : R 1 1 = (-1 / 4 : ℝ) * (x 1) ^ 2 * fh00 + (1 / 4 : ℝ) * (x 1) ^ 2 * fh22 + (1 / 4 : ℝ) * (x 1) ^ 2 * fh33 + (x 1) ^ 2 * fv + (-1 / 2 : ℝ) * (x 1) * (x 2) * fh12 + (-1 / 2 : ℝ) * (x 1) * (x 3) * fh13 + (-1 : ℝ) * (x 1) * fg1 + (1 / 4 : ℝ) * (x 2) ^ 2 * fh11 + (1 / 2 : ℝ) * (x 2) ^ 2 * fv + (-1 / 2 : ℝ) * (x 2) * fg2 + (1 / 4 : ℝ) * (x 3) ^ 2 * fh11 + (1 / 2 : ℝ) * (x 3) ^ 2 * fv + (-1 / 2 : ℝ) * (x 3) * fg3 + (1 / 4 : ℝ) * fh00 + (-1 / 2 : ℝ) * fh11 + (-1 / 4 : ℝ) * fh22 + (-1 / 4 : ℝ) * fh33 + (-1 : ℝ) * fv := by
    rw [hR_eq 1 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable,
      fv, fg0, fg1, fg2, fg3, fh00, fh01, fh02, fh03, fh11, fh12, fh13, fh22, fh23, fh33]
    ring
  have hR12 : R 1 2 = (-1 / 4 : ℝ) * (x 1) * (x 2) * fh00 + (1 / 4 : ℝ) * (x 1) * (x 2) * fh33 + (1 / 2 : ℝ) * (x 1) * (x 2) * fv + (-1 / 4 : ℝ) * (x 1) * (x 3) * fh23 + (-1 / 4 : ℝ) * (x 1) * fg2 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fh13 + (-1 / 4 : ℝ) * (x 2) * fg1 + (1 / 4 : ℝ) * (x 3) ^ 2 * fh12 + (-1 / 4 : ℝ) * fh12 := by
    rw [hR_eq 1 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable,
      fv, fg0, fg1, fg2, fg3, fh00, fh01, fh02, fh03, fh11, fh12, fh13, fh22, fh23, fh33]
    ring
  have hR13 : R 1 3 = (-1 / 4 : ℝ) * (x 1) * (x 2) * fh23 + (-1 / 4 : ℝ) * (x 1) * (x 3) * fh00 + (1 / 4 : ℝ) * (x 1) * (x 3) * fh22 + (1 / 2 : ℝ) * (x 1) * (x 3) * fv + (-1 / 4 : ℝ) * (x 1) * fg3 + (1 / 4 : ℝ) * (x 2) ^ 2 * fh13 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fh12 + (-1 / 4 : ℝ) * (x 3) * fg1 + (-1 / 4 : ℝ) * fh13 := by
    rw [hR_eq 1 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable,
      fv, fg0, fg1, fg2, fg3, fh00, fh01, fh02, fh03, fh11, fh12, fh13, fh22, fh23, fh33]
    ring
  have hR20 : R 2 0 = (1 / 4 : ℝ) * (x 1) ^ 2 * fh02 + (-1 / 4 : ℝ) * (x 1) * (x 2) * fh01 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fh03 + (-1 / 2 : ℝ) * (x 2) * fg0 + (1 / 4 : ℝ) * (x 3) ^ 2 * fh02 + (-1 / 2 : ℝ) * fh02 := by
    rw [← hR02, hR_eq 2 0, hR_eq 0 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR21 : R 2 1 = (-1 / 4 : ℝ) * (x 1) * (x 2) * fh00 + (1 / 4 : ℝ) * (x 1) * (x 2) * fh33 + (1 / 2 : ℝ) * (x 1) * (x 2) * fv + (-1 / 4 : ℝ) * (x 1) * (x 3) * fh23 + (-1 / 4 : ℝ) * (x 1) * fg2 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fh13 + (-1 / 4 : ℝ) * (x 2) * fg1 + (1 / 4 : ℝ) * (x 3) ^ 2 * fh12 + (-1 / 4 : ℝ) * fh12 := by
    rw [← hR12, hR_eq 2 1, hR_eq 1 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR22 : R 2 2 = (1 / 4 : ℝ) * (x 1) ^ 2 * fh22 + (1 / 2 : ℝ) * (x 1) ^ 2 * fv + (-1 / 2 : ℝ) * (x 1) * (x 2) * fh12 + (-1 / 2 : ℝ) * (x 1) * fg1 + (-1 / 4 : ℝ) * (x 2) ^ 2 * fh00 + (1 / 4 : ℝ) * (x 2) ^ 2 * fh11 + (1 / 4 : ℝ) * (x 2) ^ 2 * fh33 + (x 2) ^ 2 * fv + (-1 / 2 : ℝ) * (x 2) * (x 3) * fh23 + (-1 : ℝ) * (x 2) * fg2 + (1 / 4 : ℝ) * (x 3) ^ 2 * fh22 + (1 / 2 : ℝ) * (x 3) ^ 2 * fv + (-1 / 2 : ℝ) * (x 3) * fg3 + (1 / 4 : ℝ) * fh00 + (-1 / 4 : ℝ) * fh11 + (-1 / 2 : ℝ) * fh22 + (-1 / 4 : ℝ) * fh33 + (-1 : ℝ) * fv := by
    rw [hR_eq 2 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable,
      fv, fg0, fg1, fg2, fg3, fh00, fh01, fh02, fh03, fh11, fh12, fh13, fh22, fh23, fh33]
    ring
  have hR23 : R 2 3 = (1 / 4 : ℝ) * (x 1) ^ 2 * fh23 + (-1 / 4 : ℝ) * (x 1) * (x 2) * fh13 + (-1 / 4 : ℝ) * (x 1) * (x 3) * fh12 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fh00 + (1 / 4 : ℝ) * (x 2) * (x 3) * fh11 + (1 / 2 : ℝ) * (x 2) * (x 3) * fv + (-1 / 4 : ℝ) * (x 2) * fg3 + (-1 / 4 : ℝ) * (x 3) * fg2 + (-1 / 4 : ℝ) * fh23 := by
    rw [hR_eq 2 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable,
      fv, fg0, fg1, fg2, fg3, fh00, fh01, fh02, fh03, fh11, fh12, fh13, fh22, fh23, fh33]
    ring
  have hR30 : R 3 0 = (1 / 4 : ℝ) * (x 1) ^ 2 * fh03 + (-1 / 4 : ℝ) * (x 1) * (x 3) * fh01 + (1 / 4 : ℝ) * (x 2) ^ 2 * fh03 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fh02 + (-1 / 2 : ℝ) * (x 3) * fg0 + (-1 / 2 : ℝ) * fh03 := by
    rw [← hR03, hR_eq 3 0, hR_eq 0 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR31 : R 3 1 = (-1 / 4 : ℝ) * (x 1) * (x 2) * fh23 + (-1 / 4 : ℝ) * (x 1) * (x 3) * fh00 + (1 / 4 : ℝ) * (x 1) * (x 3) * fh22 + (1 / 2 : ℝ) * (x 1) * (x 3) * fv + (-1 / 4 : ℝ) * (x 1) * fg3 + (1 / 4 : ℝ) * (x 2) ^ 2 * fh13 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fh12 + (-1 / 4 : ℝ) * (x 3) * fg1 + (-1 / 4 : ℝ) * fh13 := by
    rw [← hR13, hR_eq 3 1, hR_eq 1 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR32 : R 3 2 = (1 / 4 : ℝ) * (x 1) ^ 2 * fh23 + (-1 / 4 : ℝ) * (x 1) * (x 2) * fh13 + (-1 / 4 : ℝ) * (x 1) * (x 3) * fh12 + (-1 / 4 : ℝ) * (x 2) * (x 3) * fh00 + (1 / 4 : ℝ) * (x 2) * (x 3) * fh11 + (1 / 2 : ℝ) * (x 2) * (x 3) * fv + (-1 / 4 : ℝ) * (x 2) * fg3 + (-1 / 4 : ℝ) * (x 3) * fg2 + (-1 / 4 : ℝ) * fh23 := by
    rw [← hR23, hR_eq 3 2, hR_eq 2 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable]
    ring
  have hR33 : R 3 3 = (1 / 4 : ℝ) * (x 1) ^ 2 * fh33 + (1 / 2 : ℝ) * (x 1) ^ 2 * fv + (-1 / 2 : ℝ) * (x 1) * (x 3) * fh13 + (-1 / 2 : ℝ) * (x 1) * fg1 + (1 / 4 : ℝ) * (x 2) ^ 2 * fh33 + (1 / 2 : ℝ) * (x 2) ^ 2 * fv + (-1 / 2 : ℝ) * (x 2) * (x 3) * fh23 + (-1 / 2 : ℝ) * (x 2) * fg2 + (-1 / 4 : ℝ) * (x 3) ^ 2 * fh00 + (1 / 4 : ℝ) * (x 3) ^ 2 * fh11 + (1 / 4 : ℝ) * (x 3) ^ 2 * fh22 + (x 3) ^ 2 * fv + (-1 : ℝ) * (x 3) * fg3 + (1 / 4 : ℝ) * fh00 + (-1 / 4 : ℝ) * fh11 + (-1 / 4 : ℝ) * fh22 + (-1 / 2 : ℝ) * fh33 + (-1 : ℝ) * fv := by
    rw [hR_eq 3 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp [MJ, Jet2Val.sum3, J, Jet2Val.ofScalarSymm, Jet2Val.du, Jet2Val.dv, Jet2Val.projMat,
      Jet2Val.unitDir, Jet2Val.invR, Jet2Val.coord, Jet2Val.const,
      Jet2Val.add, Jet2Val.smul, Jet2Val.mul, symmHessTable,
      fv, fg0, fg1, fg2, fg3, fh00, fh01, fh02, fh03, fh11, fh12, fh13, fh22, fh23, fh33]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bilinearEval, Fin.sum_univ_four, hIn_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    rw [hdt2]
    linear_combination
      ((-1 / 2 : ℝ)) * he0 +
      ((1 / 2 : ℝ) * x 0 + (1 : ℝ)) * he1_0 +
      (-((1 / 2 : ℝ) * x 1)) * he1_1 +
      (-((1 / 2 : ℝ) * x 2)) * he1_2 +
      (-((1 / 2 : ℝ) * x 3)) * he1_3 +
      (fg0 - fg1 * x 1 - fg2 * x 2 - fg3 * x 3 - (1 / 4 : ℝ) * fh00 * x 1 ^ 2 -
        (1 / 4 : ℝ) * fh00 * x 2 ^ 2 - (1 / 4 : ℝ) * fh00 * x 3 ^ 2 +
        (1 / 4 : ℝ) * fh00 + (1 / 4 : ℝ) * fh11 * x 2 ^ 2 +
        (1 / 4 : ℝ) * fh11 * x 3 ^ 2 - (1 / 2 : ℝ) * fh12 * x 1 * x 2 -
        (1 / 2 : ℝ) * fh13 * x 1 * x 3 + (1 / 4 : ℝ) * fh22 * x 1 ^ 2 +
        (1 / 4 : ℝ) * fh22 * x 3 ^ 2 - (1 / 2 : ℝ) * fh23 * x 2 * x 3 +
        (1 / 4 : ℝ) * fh33 * x 1 ^ 2 + (1 / 4 : ℝ) * fh33 * x 2 ^ 2 + fv * x 1 ^ 2 +
        fv * x 2 ^ 2 + fv * x 3 ^ 2) * hr2
  · simp only [bilinearEval, Fin.sum_univ_four, hOut_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    rw [hdt2]
    linear_combination
      ((-1 / 2 : ℝ)) * he0 +
      ((1 / 2 : ℝ) * x 0 - (1 : ℝ)) * he1_0 +
      (-((1 / 2 : ℝ) * x 1)) * he1_1 +
      (-((1 / 2 : ℝ) * x 2)) * he1_2 +
      (-((1 / 2 : ℝ) * x 3)) * he1_3 +
      (-(fg0) - fg1 * x 1 - fg2 * x 2 - fg3 * x 3 - (1 / 4 : ℝ) * fh00 * x 1 ^ 2 -
        (1 / 4 : ℝ) * fh00 * x 2 ^ 2 - (1 / 4 : ℝ) * fh00 * x 3 ^ 2 +
        (1 / 4 : ℝ) * fh00 + (1 / 4 : ℝ) * fh11 * x 2 ^ 2 +
        (1 / 4 : ℝ) * fh11 * x 3 ^ 2 - (1 / 2 : ℝ) * fh12 * x 1 * x 2 -
        (1 / 2 : ℝ) * fh13 * x 1 * x 3 + (1 / 4 : ℝ) * fh22 * x 1 ^ 2 +
        (1 / 4 : ℝ) * fh22 * x 3 ^ 2 - (1 / 2 : ℝ) * fh23 * x 2 * x 3 +
        (1 / 4 : ℝ) * fh33 * x 1 ^ 2 + (1 / 4 : ℝ) * fh33 * x 2 ^ 2 + fv * x 1 ^ 2 +
        fv * x 2 ^ 2 + fv * x 3 ^ 2) * hr2
  · intro i
    fin_cases i
    · simp only [fin3_mk_zero, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hPdt0]
      simp only [fin3_succ_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        ((1 / 4 : ℝ) * x 1 ^ 2 - (1 / 4 : ℝ)) * he1_1 +
        ((1 / 4 : ℝ) * x 1 * x 2) * he1_2 +
        ((1 / 4 : ℝ) * x 1 * x 3) * he1_3 +
        ((1 / 2 : ℝ) * fg0 * x 1 + fg1 * x 1 ^ 2 - (1 / 4 : ℝ) * fg1 + fg2 * x 1 * x 2 +
          fg3 * x 1 * x 3 + (1 / 4 : ℝ) * fh00 * x 1 ^ 3 +
          (1 / 4 : ℝ) * fh00 * x 1 * x 2 ^ 2 + (1 / 4 : ℝ) * fh00 * x 1 * x 3 ^ 2 -
          (1 / 4 : ℝ) * fh00 * x 1 + (1 / 4 : ℝ) * fh01 -
          (1 / 4 : ℝ) * fh11 * x 1 * x 2 ^ 2 - (1 / 4 : ℝ) * fh11 * x 1 * x 3 ^ 2 +
          (1 / 4 : ℝ) * fh11 * x 1 + (1 / 2 : ℝ) * fh12 * x 1 ^ 2 * x 2 +
          (1 / 2 : ℝ) * fh13 * x 1 ^ 2 * x 3 - (1 / 4 : ℝ) * fh22 * x 1 ^ 3 -
          (1 / 4 : ℝ) * fh22 * x 1 * x 3 ^ 2 + (1 / 4 : ℝ) * fh22 * x 1 +
          (1 / 2 : ℝ) * fh23 * x 1 * x 2 * x 3 - (1 / 4 : ℝ) * fh33 * x 1 ^ 3 -
          (1 / 4 : ℝ) * fh33 * x 1 * x 2 ^ 2 + (1 / 4 : ℝ) * fh33 * x 1 - fv * x 1 ^ 3 -
          fv * x 1 * x 2 ^ 2 - fv * x 1 * x 3 ^ 2 + fv * x 1) * hr2
    · simp only [fin3_mk_one, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hPdt1]
      simp only [fin3_succ_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        ((1 / 4 : ℝ) * x 1 * x 2) * he1_1 +
        ((1 / 4 : ℝ) * x 2 ^ 2 - (1 / 4 : ℝ)) * he1_2 +
        ((1 / 4 : ℝ) * x 2 * x 3) * he1_3 +
        ((1 / 2 : ℝ) * fg0 * x 2 + fg1 * x 1 * x 2 + fg2 * x 2 ^ 2 - (1 / 4 : ℝ) * fg2 +
          fg3 * x 2 * x 3 + (1 / 4 : ℝ) * fh00 * x 1 ^ 2 * x 2 +
          (1 / 4 : ℝ) * fh00 * x 2 ^ 3 + (1 / 4 : ℝ) * fh00 * x 2 * x 3 ^ 2 -
          (1 / 4 : ℝ) * fh00 * x 2 + (1 / 4 : ℝ) * fh02 - (1 / 4 : ℝ) * fh11 * x 2 ^ 3 -
          (1 / 4 : ℝ) * fh11 * x 2 * x 3 ^ 2 + (1 / 4 : ℝ) * fh11 * x 2 +
          (1 / 2 : ℝ) * fh12 * x 1 * x 2 ^ 2 + (1 / 2 : ℝ) * fh13 * x 1 * x 2 * x 3 -
          (1 / 4 : ℝ) * fh22 * x 1 ^ 2 * x 2 - (1 / 4 : ℝ) * fh22 * x 2 * x 3 ^ 2 +
          (1 / 4 : ℝ) * fh22 * x 2 + (1 / 2 : ℝ) * fh23 * x 2 ^ 2 * x 3 -
          (1 / 4 : ℝ) * fh33 * x 1 ^ 2 * x 2 - (1 / 4 : ℝ) * fh33 * x 2 ^ 3 +
          (1 / 4 : ℝ) * fh33 * x 2 - fv * x 1 ^ 2 * x 2 - fv * x 2 ^ 3 -
          fv * x 2 * x 3 ^ 2 + fv * x 2) * hr2
    · simp only [fin3_mk_two, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hPdt2]
      simp only [fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        ((1 / 4 : ℝ) * x 1 * x 3) * he1_1 +
        ((1 / 4 : ℝ) * x 2 * x 3) * he1_2 +
        (-((1 / 4 : ℝ) * x 1 ^ 2) - (1 / 4 : ℝ) * x 2 ^ 2) * he1_3 +
        ((1 / 2 : ℝ) * fg0 * x 3 + fg1 * x 1 * x 3 + fg2 * x 2 * x 3 + fg3 * x 3 ^ 2 +
          (1 / 4 : ℝ) * fh00 * x 1 ^ 2 * x 3 + (1 / 4 : ℝ) * fh00 * x 2 ^ 2 * x 3 +
          (1 / 4 : ℝ) * fh00 * x 3 ^ 3 - (1 / 4 : ℝ) * fh00 * x 3 +
          (1 / 4 : ℝ) * fh03 * x 0 + (1 / 4 : ℝ) * fh03 -
          (1 / 4 : ℝ) * fh11 * x 2 ^ 2 * x 3 - (1 / 4 : ℝ) * fh11 * x 3 ^ 3 +
          (1 / 4 : ℝ) * fh11 * x 3 + (1 / 2 : ℝ) * fh12 * x 1 * x 2 * x 3 +
          (1 / 2 : ℝ) * fh13 * x 1 * x 3 ^ 2 + (1 / 4 : ℝ) * fh13 * x 1 -
          (1 / 4 : ℝ) * fh22 * x 1 ^ 2 * x 3 - (1 / 4 : ℝ) * fh22 * x 3 ^ 3 +
          (1 / 4 : ℝ) * fh22 * x 3 + (1 / 2 : ℝ) * fh23 * x 2 * x 3 ^ 2 +
          (1 / 4 : ℝ) * fh23 * x 2 - (1 / 4 : ℝ) * fh33 * x 1 ^ 2 * x 3 -
          (1 / 4 : ℝ) * fh33 * x 2 ^ 2 * x 3 + (1 / 2 : ℝ) * fh33 * x 3 -
          fv * x 1 ^ 2 * x 3 - fv * x 2 ^ 2 * x 3 - fv * x 3 ^ 3 + fv * x 3) * hr2
  · intro i
    fin_cases i
    · simp only [fin3_mk_zero, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hPdt0]
      simp only [fin3_succ_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (-((1 / 4 : ℝ) * x 1 ^ 2) + (1 / 4 : ℝ)) * he1_1 +
        (-((1 / 4 : ℝ) * x 1 * x 2)) * he1_2 +
        (-((1 / 4 : ℝ) * x 1 * x 3)) * he1_3 +
        ((1 / 2 : ℝ) * fg0 * x 1 - fg1 * x 1 ^ 2 + (1 / 4 : ℝ) * fg1 - fg2 * x 1 * x 2 -
          fg3 * x 1 * x 3 - (1 / 4 : ℝ) * fh00 * x 1 ^ 3 -
          (1 / 4 : ℝ) * fh00 * x 1 * x 2 ^ 2 - (1 / 4 : ℝ) * fh00 * x 1 * x 3 ^ 2 +
          (1 / 4 : ℝ) * fh00 * x 1 + (1 / 4 : ℝ) * fh01 +
          (1 / 4 : ℝ) * fh11 * x 1 * x 2 ^ 2 + (1 / 4 : ℝ) * fh11 * x 1 * x 3 ^ 2 -
          (1 / 4 : ℝ) * fh11 * x 1 - (1 / 2 : ℝ) * fh12 * x 1 ^ 2 * x 2 -
          (1 / 2 : ℝ) * fh13 * x 1 ^ 2 * x 3 + (1 / 4 : ℝ) * fh22 * x 1 ^ 3 +
          (1 / 4 : ℝ) * fh22 * x 1 * x 3 ^ 2 - (1 / 4 : ℝ) * fh22 * x 1 -
          (1 / 2 : ℝ) * fh23 * x 1 * x 2 * x 3 + (1 / 4 : ℝ) * fh33 * x 1 ^ 3 +
          (1 / 4 : ℝ) * fh33 * x 1 * x 2 ^ 2 - (1 / 4 : ℝ) * fh33 * x 1 + fv * x 1 ^ 3 +
          fv * x 1 * x 2 ^ 2 + fv * x 1 * x 3 ^ 2 - fv * x 1) * hr2
    · simp only [fin3_mk_one, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hPdt1]
      simp only [fin3_succ_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (-((1 / 4 : ℝ) * x 1 * x 2)) * he1_1 +
        (-((1 / 4 : ℝ) * x 2 ^ 2) + (1 / 4 : ℝ)) * he1_2 +
        (-((1 / 4 : ℝ) * x 2 * x 3)) * he1_3 +
        ((1 / 2 : ℝ) * fg0 * x 2 - fg1 * x 1 * x 2 - fg2 * x 2 ^ 2 + (1 / 4 : ℝ) * fg2 -
          fg3 * x 2 * x 3 - (1 / 4 : ℝ) * fh00 * x 1 ^ 2 * x 2 -
          (1 / 4 : ℝ) * fh00 * x 2 ^ 3 - (1 / 4 : ℝ) * fh00 * x 2 * x 3 ^ 2 +
          (1 / 4 : ℝ) * fh00 * x 2 + (1 / 4 : ℝ) * fh02 + (1 / 4 : ℝ) * fh11 * x 2 ^ 3 +
          (1 / 4 : ℝ) * fh11 * x 2 * x 3 ^ 2 - (1 / 4 : ℝ) * fh11 * x 2 -
          (1 / 2 : ℝ) * fh12 * x 1 * x 2 ^ 2 - (1 / 2 : ℝ) * fh13 * x 1 * x 2 * x 3 +
          (1 / 4 : ℝ) * fh22 * x 1 ^ 2 * x 2 + (1 / 4 : ℝ) * fh22 * x 2 * x 3 ^ 2 -
          (1 / 4 : ℝ) * fh22 * x 2 - (1 / 2 : ℝ) * fh23 * x 2 ^ 2 * x 3 +
          (1 / 4 : ℝ) * fh33 * x 1 ^ 2 * x 2 + (1 / 4 : ℝ) * fh33 * x 2 ^ 3 -
          (1 / 4 : ℝ) * fh33 * x 2 + fv * x 1 ^ 2 * x 2 + fv * x 2 ^ 3 +
          fv * x 2 * x 3 ^ 2 - fv * x 2) * hr2
    · simp only [fin3_mk_two, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      rw [hPdt2]
      simp only [fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      linear_combination
        (-((1 / 4 : ℝ) * x 1 * x 3)) * he1_1 +
        (-((1 / 4 : ℝ) * x 2 * x 3)) * he1_2 +
        ((1 / 4 : ℝ) * x 1 ^ 2 + (1 / 4 : ℝ) * x 2 ^ 2) * he1_3 +
        ((1 / 2 : ℝ) * fg0 * x 3 - fg1 * x 1 * x 3 - fg2 * x 2 * x 3 - fg3 * x 3 ^ 2 -
          (1 / 4 : ℝ) * fh00 * x 1 ^ 2 * x 3 - (1 / 4 : ℝ) * fh00 * x 2 ^ 2 * x 3 -
          (1 / 4 : ℝ) * fh00 * x 3 ^ 3 + (1 / 4 : ℝ) * fh00 * x 3 -
          (1 / 4 : ℝ) * fh03 * x 0 + (1 / 4 : ℝ) * fh03 +
          (1 / 4 : ℝ) * fh11 * x 2 ^ 2 * x 3 + (1 / 4 : ℝ) * fh11 * x 3 ^ 3 -
          (1 / 4 : ℝ) * fh11 * x 3 - (1 / 2 : ℝ) * fh12 * x 1 * x 2 * x 3 -
          (1 / 2 : ℝ) * fh13 * x 1 * x 3 ^ 2 - (1 / 4 : ℝ) * fh13 * x 1 +
          (1 / 4 : ℝ) * fh22 * x 1 ^ 2 * x 3 + (1 / 4 : ℝ) * fh22 * x 3 ^ 3 -
          (1 / 4 : ℝ) * fh22 * x 3 - (1 / 2 : ℝ) * fh23 * x 2 * x 3 ^ 2 -
          (1 / 4 : ℝ) * fh23 * x 2 + (1 / 4 : ℝ) * fh33 * x 1 ^ 2 * x 3 +
          (1 / 4 : ℝ) * fh33 * x 2 ^ 2 * x 3 - (1 / 2 : ℝ) * fh33 * x 3 +
          fv * x 1 ^ 2 * x 3 + fv * x 2 ^ 2 * x 3 + fv * x 3 ^ 3 - fv * x 3) * hr2
  · simp only [bilinearEval, Fin.sum_univ_four, hIn_vec, hOut_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    rw [hdt2]
    linear_combination
      ((1 / 2 : ℝ)) * he0 +
      (-((1 / 2 : ℝ) * x 0)) * he1_0 +
      ((1 / 2 : ℝ) * x 1) * he1_1 +
      ((1 / 2 : ℝ) * x 2) * he1_2 +
      ((1 / 2 : ℝ) * x 3) * he1_3 +
      (fg1 * x 1 + fg2 * x 2 + fg3 * x 3 + (1 / 4 : ℝ) * fh00 * x 1 ^ 2 +
        (1 / 4 : ℝ) * fh00 * x 2 ^ 2 + (1 / 4 : ℝ) * fh00 * x 3 ^ 2 +
        (1 / 4 : ℝ) * fh00 - (1 / 4 : ℝ) * fh11 * x 2 ^ 2 -
        (1 / 4 : ℝ) * fh11 * x 3 ^ 2 + (1 / 2 : ℝ) * fh12 * x 1 * x 2 +
        (1 / 2 : ℝ) * fh13 * x 1 * x 3 - (1 / 4 : ℝ) * fh22 * x 1 ^ 2 -
        (1 / 4 : ℝ) * fh22 * x 3 ^ 2 + (1 / 2 : ℝ) * fh23 * x 2 * x 3 -
        (1 / 4 : ℝ) * fh33 * x 1 ^ 2 - (1 / 4 : ℝ) * fh33 * x 2 ^ 2 - fv * x 1 ^ 2 -
        fv * x 2 ^ 2 - fv * x 3 ^ 2) * hr2
  · simp only [Fin.sum_univ_three, bilinearEval, Fin.sum_univ_four, hPv_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      fin3_succ_zero, fin3_succ_one, fin3_succ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    rw [hdt1]
    rw [hdt2]
    rw [hlap]
    rw [hfv]
    linear_combination
      ((-3 / 2 : ℝ)) * he0 +
      ((1 / 2 : ℝ) * x 0) * he1_0 +
      (-((1 / 2 : ℝ) * x 1)) * he1_1 +
      (-((1 / 2 : ℝ) * x 2)) * he1_2 +
      (-((1 / 2 : ℝ) * x 3)) * he1_3 +
      (-(fg1 * x 1 ^ 3) - fg1 * x 1 * x 2 ^ 2 - fg1 * x 1 * x 3 ^ 2 + fg1 * x 1 -
        fg2 * x 1 ^ 2 * x 2 - fg2 * x 2 ^ 3 - fg2 * x 2 * x 3 ^ 2 + fg2 * x 2 -
        fg3 * x 1 ^ 2 * x 3 - fg3 * x 2 ^ 2 * x 3 - fg3 * x 3 ^ 3 + fg3 * x 3 -
        (1 / 4 : ℝ) * fh00 * x 1 ^ 4 - (1 / 2 : ℝ) * fh00 * x 1 ^ 2 * x 2 ^ 2 -
        (1 / 2 : ℝ) * fh00 * x 1 ^ 2 * x 3 ^ 2 + (1 / 2 : ℝ) * fh00 * x 1 ^ 2 -
        (1 / 4 : ℝ) * fh00 * x 2 ^ 4 - (1 / 2 : ℝ) * fh00 * x 2 ^ 2 * x 3 ^ 2 +
        (1 / 2 : ℝ) * fh00 * x 2 ^ 2 - (1 / 4 : ℝ) * fh00 * x 3 ^ 4 +
        (1 / 2 : ℝ) * fh00 * x 3 ^ 2 - (1 / 4 : ℝ) * fh00 +
        (1 / 4 : ℝ) * fh11 * x 1 ^ 2 * x 2 ^ 2 +
        (1 / 4 : ℝ) * fh11 * x 1 ^ 2 * x 3 ^ 2 - (1 / 2 : ℝ) * fh11 * x 1 ^ 2 +
        (1 / 4 : ℝ) * fh11 * x 2 ^ 4 + (1 / 2 : ℝ) * fh11 * x 2 ^ 2 * x 3 ^ 2 -
        (1 / 2 : ℝ) * fh11 * x 2 ^ 2 + (1 / 4 : ℝ) * fh11 * x 3 ^ 4 -
        (1 / 2 : ℝ) * fh11 * x 3 ^ 2 + fh11 - (1 / 2 : ℝ) * fh12 * x 1 ^ 3 * x 2 -
        (1 / 2 : ℝ) * fh12 * x 1 * x 2 ^ 3 - (1 / 2 : ℝ) * fh12 * x 1 * x 2 * x 3 ^ 2 -
        (1 / 2 : ℝ) * fh13 * x 1 ^ 3 * x 3 - (1 / 2 : ℝ) * fh13 * x 1 * x 2 ^ 2 * x 3 -
        (1 / 2 : ℝ) * fh13 * x 1 * x 3 ^ 3 + (1 / 4 : ℝ) * fh22 * x 1 ^ 4 +
        (1 / 4 : ℝ) * fh22 * x 1 ^ 2 * x 2 ^ 2 +
        (1 / 2 : ℝ) * fh22 * x 1 ^ 2 * x 3 ^ 2 - (1 / 2 : ℝ) * fh22 * x 1 ^ 2 +
        (1 / 4 : ℝ) * fh22 * x 2 ^ 2 * x 3 ^ 2 - (1 / 2 : ℝ) * fh22 * x 2 ^ 2 +
        (1 / 4 : ℝ) * fh22 * x 3 ^ 4 - (1 / 2 : ℝ) * fh22 * x 3 ^ 2 + fh22 -
        (1 / 2 : ℝ) * fh23 * x 1 ^ 2 * x 2 * x 3 - (1 / 2 : ℝ) * fh23 * x 2 ^ 3 * x 3 -
        (1 / 2 : ℝ) * fh23 * x 2 * x 3 ^ 3 + (1 / 4 : ℝ) * fh33 * x 1 ^ 4 +
        (1 / 2 : ℝ) * fh33 * x 1 ^ 2 * x 2 ^ 2 +
        (1 / 4 : ℝ) * fh33 * x 1 ^ 2 * x 3 ^ 2 - (1 / 2 : ℝ) * fh33 * x 1 ^ 2 +
        (1 / 4 : ℝ) * fh33 * x 2 ^ 4 + (1 / 4 : ℝ) * fh33 * x 2 ^ 2 * x 3 ^ 2 -
        (1 / 2 : ℝ) * fh33 * x 2 ^ 2 - (1 / 2 : ℝ) * fh33 * x 3 ^ 2 + fh33 +
        fv * x 1 ^ 4 + (2 : ℝ) * fv * x 1 ^ 2 * x 2 ^ 2 +
        (2 : ℝ) * fv * x 1 ^ 2 * x 3 ^ 2 - (2 : ℝ) * fv * x 1 ^ 2 + fv * x 2 ^ 4 +
        (2 : ℝ) * fv * x 2 ^ 2 * x 3 ^ 2 - (2 : ℝ) * fv * x 2 ^ 2 + fv * x 3 ^ 4 -
        (2 : ℝ) * fv * x 3 ^ 2 + (2 : ℝ) * fv) * hr2

def fin3Select {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

private theorem so3DerivWithin_psiCurl_eq_jet2_on_interior {b : Fin 3 → Spacetime4 → ℝ}
    (hbC2 : ∀ k : Fin 3, ContDiffOn ℝ 2 (b k) SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (i : Fin 3) :
    let J0 := Jet2Val.ofScalarSymm (b 0) x
    let J1 := Jet2Val.ofScalarSymm (b 1) x
    let J2 := Jet2Val.ofScalarSymm (b 2) x
    let pc_g1 := (x 3 * J1.h 1 1 - J1.g 3 - x 1 * J1.h 3 1) +
      (-x 2 * J2.h 1 1 + J2.g 2 + x 1 * J2.h 2 1) +
      (-x 3 * J0.h 2 1 + x 2 * J0.h 3 1)
    let pc_g2 := (-x 3 * J0.h 2 2 + J0.g 3 + x 2 * J0.h 3 2) +
      (x 3 * J1.h 1 2 - x 1 * J1.h 3 2) +
      (-J2.g 1 - x 2 * J2.h 1 2 + x 1 * J2.h 2 2)
    let pc_g3 := (-J0.g 2 - x 3 * J0.h 2 3 + x 2 * J0.h 3 3) +
      (J1.g 1 + x 3 * J1.h 1 3 - x 1 * J1.h 3 3) +
      (-x 2 * J2.h 1 3 + x 1 * J2.h 2 3)
    so3DerivWithin i (fun y => ∑ k : Fin 3, so3DerivWithin k (b k) y) x =
      fin3Select (-x 3 * pc_g2 + x 2 * pc_g3)
        (x 3 * pc_g1 - x 1 * pc_g3)
        (-x 2 * pc_g1 + x 1 * pc_g2) i := by
  intro J0 J1 J2 pc_g1 pc_g2 pc_g3
  have JB : ∀ k : Fin 3, HasJet2At x (b k) (Jet2Val.ofScalarSymm (b k) x) := fun k =>
    HasJet2At.of_c2_symm ((hbC2 k).contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx))
  have hev : (fun y => ∑ k : Fin 3, so3DerivWithin k (b k) y) =ᶠ[𝓝 x]
      fun y => ((-y 3 * partialDeriv (b 0) 2 y + y 2 * partialDeriv (b 0) 3 y) +
        (y 3 * partialDeriv (b 1) 1 y - y 1 * partialDeriv (b 1) 3 y)) +
        (-y 2 * partialDeriv (b 2) 1 y + y 1 * partialDeriv (b 2) 2 y) := by
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
    simp only [Fin.sum_univ_three, so3DerivWithin_eq_so3Deriv_on_interior _ _ hy,
      so3Deriv, Fin.sum_univ_four, so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    ring
  rw [so3DerivWithin_eq_so3Deriv_on_interior i _ hx]
  have hpd_eq : ∀ α : Fin 4,
      partialDeriv (fun y => ∑ k : Fin 3, so3DerivWithin k (b k) y) α x =
        partialDeriv (fun y => ((-y 3 * partialDeriv (b 0) 2 y + y 2 * partialDeriv (b 0) 3 y) +
          (y 3 * partialDeriv (b 1) 1 y - y 1 * partialDeriv (b 1) 3 y)) +
          (-y 2 * partialDeriv (b 2) 1 y + y 1 * partialDeriv (b 2) 2 y)) α x := by
    intro α; rw [partialDeriv, hev.fderiv_eq, ← partialDeriv]
  unfold so3Deriv
  simp only [Fin.sum_univ_four, hpd_eq]
  have d1 := differentiableAt_coord 1 x
  have d2 := differentiableAt_coord 2 x
  have d3 := differentiableAt_coord 3 x
  have t0 := (d3.fun_neg.fun_mul ((JB 0).diff_pd 2)).fun_add (d2.fun_mul ((JB 0).diff_pd 3))
  have t1 := (d3.fun_mul ((JB 1).diff_pd 1)).fun_sub (d1.fun_mul ((JB 1).diff_pd 3))
  have t2 := (d2.fun_neg.fun_mul ((JB 2).diff_pd 1)).fun_add (d1.fun_mul ((JB 2).diff_pd 2))
  fin_cases i <;>
    (simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
      so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      fin3Select, zero_mul, zero_add,
      partialDeriv_add (t0.fun_add t1) t2, partialDeriv_add t0 t1,
      partialDeriv_add (d3.fun_neg.fun_mul ((JB 0).diff_pd 2)) (d2.fun_mul ((JB 0).diff_pd 3)),
      partialDeriv_sub (d3.fun_mul ((JB 1).diff_pd 1)) (d1.fun_mul ((JB 1).diff_pd 3)),
      partialDeriv_add (d2.fun_neg.fun_mul ((JB 2).diff_pd 1)) (d1.fun_mul ((JB 2).diff_pd 2)),
      partialDeriv_mul d3.fun_neg ((JB 0).diff_pd 2), partialDeriv_mul d2 ((JB 0).diff_pd 3),
      partialDeriv_mul d3 ((JB 1).diff_pd 1), partialDeriv_mul d1 ((JB 1).diff_pd 3),
      partialDeriv_mul d2.fun_neg ((JB 2).diff_pd 1), partialDeriv_mul d1 ((JB 2).diff_pd 2),
      partialDeriv_neg, partialDeriv_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      (JB 0).d1, (JB 0).d2, (JB 1).d1, (JB 1).d2, (JB 2).d1, (JB 2).d2]
     dsimp [pc_g1, pc_g2, pc_g3, J0, J1, J2, Jet2Val.ofScalarSymm, symmHessTable]
     ring)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1600000 in
private theorem sectorShift_ricci_interior_unit {b : Fin 3 → Spacetime4 → ℝ}
    (hbC2 : ∀ k : Fin 3, ContDiffOn ℝ 2 (b k) SelfSimilarDoubleCone)
    (hbHom : ∀ k : Fin 3, IsZeroHomogOnCone (b k))
    (hbTan : ∀ y ∈ SpatialNonzero, y 1 * b 0 y + y 2 * b 1 y + y 3 * b 2 y = 0)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (hr2_one : spatialRadiusSq x = 1) :
    let R := linearizedRicciWithin SelfSimilarDoubleCone (sectorShift b) x
    let pCurl : Spacetime4 → ℝ := fun y => ∑ k : Fin 3, so3DerivWithin k (b k) y
    let pDiv : Spacetime4 → ℝ := fun y => ∑ k : Fin 3, sphereProjDerivWithin k (b k) y
    (bilinearEval R (incomingNullGen x) (incomingNullGen x) = 0) ∧
    (bilinearEval R (outgoingNullGen x) (outgoingNullGen x) =
      -(1 - x 0) * (∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (b k)) x) - pDiv x) ∧
    (∀ i : Fin 3, bilinearEval R (outgoingNullGen x) (sphereProjVec i x) =
      -(1 / 4 : ℝ) * (1 - x 0 ^ 2) * dt2Within (b i) x - dtWithin (b i) x +
        (1 / 2 : ℝ) * b i x + (1 / 2 : ℝ) * so3DerivWithin i pCurl x) ∧
    (∀ i : Fin 3, bilinearEval R (incomingNullGen x) (sphereProjVec i x) =
      (1 / 4 : ℝ) * (1 + x 0) ^ 2 * dt2Within (b i) x - (1 / 2 : ℝ) * b i x) ∧
    (bilinearEval R (incomingNullGen x) (outgoingNullGen x) =
      -(1 / 2 : ℝ) * (1 + x 0) * (∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (b k)) x) +
        (1 / 2 : ℝ) * pDiv x) ∧
    ((∑ k : Fin 3, bilinearEval R (sphereProjVec k x) (sphereProjVec k x)) =
      (1 / 2 : ℝ) * (1 + x 0) * (∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (b k)) x) -
        (3 / 2 : ℝ) * pDiv x) := by
  intro R pCurl pDiv
  have hr_x : spatialRadius x = 1 := by simp [spatialRadius, hr2_one]
  have hr2 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 1 = 0 := by
    unfold spatialRadiusSq at hr2_one; linarith
  let JB : Fin 3 → Jet2Val := fun k => Jet2Val.ofScalarSymm (b k) x
  have hJB : ∀ k : Fin 3, HasJet2At x (b k) (JB k) := fun k =>
    HasJet2At.of_c2_symm ((hbC2 k).contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx))
  rcases euler_jet2_eqs_of_isZeroHomog (hbC2 0) (hbHom 0) hx with
    ⟨hb0_e0, hb0_e1_0, hb0_e1_1, hb0_e1_2, hb0_e1_3⟩
  rcases euler_jet2_eqs_of_isZeroHomog (hbC2 1) (hbHom 1) hx with
    ⟨hb1_e0, hb1_e1_0, hb1_e1_1, hb1_e1_2, hb1_e1_3⟩
  rcases euler_jet2_eqs_of_isZeroHomog (hbC2 2) (hbHom 2) hx with
    ⟨hb2_e0, hb2_e1_0, hb2_e1_1, hb2_e1_2, hb2_e1_3⟩
  let JT : Jet2Val :=
    (((Jet2Val.coord x 1).mul (JB 0)).add ((Jet2Val.coord x 2).mul (JB 1))).add
      ((Jet2Val.coord x 3).mul (JB 2))
  have hJT : HasJet2At x (fun y => (y 1 * b 0 y + y 2 * b 1 y) + y 3 * b 2 y) JT :=
    (((HasJet2At.coord x 1).mul (hJB 0)).add ((HasJet2At.coord x 2).mul (hJB 1))).add
      ((HasJet2At.coord x 3).mul (hJB 2))
  have hTan_ev : (fun y => (y 1 * b 0 y + y 2 * b 1 y) + y 3 * b 2 y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_spatialNonzero.mem_nhds hx.1] with y hy
    simpa [add_assoc] using hbTan y hy
  rcases hJT.eq_zero_of_eventually_zero hTan_ev with ⟨_, ht_g, ht_h⟩
  let b0_v : ℝ := b 0 x
  let b0_g0 : ℝ := partialDeriv (b 0) 0 x
  let b0_g1 : ℝ := partialDeriv (b 0) 1 x
  let b0_g2 : ℝ := partialDeriv (b 0) 2 x
  let b0_g3 : ℝ := partialDeriv (b 0) 3 x
  let b0_h00 : ℝ := partialDeriv (fun y => partialDeriv (b 0) 0 y) 0 x
  let b0_h01 : ℝ := partialDeriv (fun y => partialDeriv (b 0) 0 y) 1 x
  let b0_h02 : ℝ := partialDeriv (fun y => partialDeriv (b 0) 0 y) 2 x
  let b0_h03 : ℝ := partialDeriv (fun y => partialDeriv (b 0) 0 y) 3 x
  let b0_h11 : ℝ := partialDeriv (fun y => partialDeriv (b 0) 1 y) 1 x
  let b0_h12 : ℝ := partialDeriv (fun y => partialDeriv (b 0) 1 y) 2 x
  let b0_h13 : ℝ := partialDeriv (fun y => partialDeriv (b 0) 1 y) 3 x
  let b0_h22 : ℝ := partialDeriv (fun y => partialDeriv (b 0) 2 y) 2 x
  let b0_h23 : ℝ := partialDeriv (fun y => partialDeriv (b 0) 2 y) 3 x
  let b0_h33 : ℝ := partialDeriv (fun y => partialDeriv (b 0) 3 y) 3 x
  let b1_v : ℝ := b 1 x
  let b1_g0 : ℝ := partialDeriv (b 1) 0 x
  let b1_g1 : ℝ := partialDeriv (b 1) 1 x
  let b1_g2 : ℝ := partialDeriv (b 1) 2 x
  let b1_g3 : ℝ := partialDeriv (b 1) 3 x
  let b1_h00 : ℝ := partialDeriv (fun y => partialDeriv (b 1) 0 y) 0 x
  let b1_h01 : ℝ := partialDeriv (fun y => partialDeriv (b 1) 0 y) 1 x
  let b1_h02 : ℝ := partialDeriv (fun y => partialDeriv (b 1) 0 y) 2 x
  let b1_h03 : ℝ := partialDeriv (fun y => partialDeriv (b 1) 0 y) 3 x
  let b1_h11 : ℝ := partialDeriv (fun y => partialDeriv (b 1) 1 y) 1 x
  let b1_h12 : ℝ := partialDeriv (fun y => partialDeriv (b 1) 1 y) 2 x
  let b1_h13 : ℝ := partialDeriv (fun y => partialDeriv (b 1) 1 y) 3 x
  let b1_h22 : ℝ := partialDeriv (fun y => partialDeriv (b 1) 2 y) 2 x
  let b1_h23 : ℝ := partialDeriv (fun y => partialDeriv (b 1) 2 y) 3 x
  let b1_h33 : ℝ := partialDeriv (fun y => partialDeriv (b 1) 3 y) 3 x
  let b2_v : ℝ := b 2 x
  let b2_g0 : ℝ := partialDeriv (b 2) 0 x
  let b2_g1 : ℝ := partialDeriv (b 2) 1 x
  let b2_g2 : ℝ := partialDeriv (b 2) 2 x
  let b2_g3 : ℝ := partialDeriv (b 2) 3 x
  let b2_h00 : ℝ := partialDeriv (fun y => partialDeriv (b 2) 0 y) 0 x
  let b2_h01 : ℝ := partialDeriv (fun y => partialDeriv (b 2) 0 y) 1 x
  let b2_h02 : ℝ := partialDeriv (fun y => partialDeriv (b 2) 0 y) 2 x
  let b2_h03 : ℝ := partialDeriv (fun y => partialDeriv (b 2) 0 y) 3 x
  let b2_h11 : ℝ := partialDeriv (fun y => partialDeriv (b 2) 1 y) 1 x
  let b2_h12 : ℝ := partialDeriv (fun y => partialDeriv (b 2) 1 y) 2 x
  let b2_h13 : ℝ := partialDeriv (fun y => partialDeriv (b 2) 1 y) 3 x
  let b2_h22 : ℝ := partialDeriv (fun y => partialDeriv (b 2) 2 y) 2 x
  let b2_h23 : ℝ := partialDeriv (fun y => partialDeriv (b 2) 2 y) 3 x
  let b2_h33 : ℝ := partialDeriv (fun y => partialDeriv (b 2) 3 y) 3 x
  have hb0v : b 0 x = b0_v := rfl; have hb1v : b 1 x = b1_v := rfl; have hb2v : b 2 x = b2_v := rfl
  change x 0 * b0_g0 + x 1 * b0_g1 + x 2 * b0_g2 + x 3 * b0_g3 = 0 at hb0_e0
  change b0_g0 + x 0 * b0_h00 + x 1 * b0_h01 + x 2 * b0_h02 + x 3 * b0_h03 = 0 at hb0_e1_0
  change b0_g1 + x 0 * b0_h01 + x 1 * b0_h11 + x 2 * b0_h12 + x 3 * b0_h13 = 0 at hb0_e1_1
  change b0_g2 + x 0 * b0_h02 + x 1 * b0_h12 + x 2 * b0_h22 + x 3 * b0_h23 = 0 at hb0_e1_2
  change b0_g3 + x 0 * b0_h03 + x 1 * b0_h13 + x 2 * b0_h23 + x 3 * b0_h33 = 0 at hb0_e1_3
  change x 0 * b1_g0 + x 1 * b1_g1 + x 2 * b1_g2 + x 3 * b1_g3 = 0 at hb1_e0
  change b1_g0 + x 0 * b1_h00 + x 1 * b1_h01 + x 2 * b1_h02 + x 3 * b1_h03 = 0 at hb1_e1_0
  change b1_g1 + x 0 * b1_h01 + x 1 * b1_h11 + x 2 * b1_h12 + x 3 * b1_h13 = 0 at hb1_e1_1
  change b1_g2 + x 0 * b1_h02 + x 1 * b1_h12 + x 2 * b1_h22 + x 3 * b1_h23 = 0 at hb1_e1_2
  change b1_g3 + x 0 * b1_h03 + x 1 * b1_h13 + x 2 * b1_h23 + x 3 * b1_h33 = 0 at hb1_e1_3
  change x 0 * b2_g0 + x 1 * b2_g1 + x 2 * b2_g2 + x 3 * b2_g3 = 0 at hb2_e0
  change b2_g0 + x 0 * b2_h00 + x 1 * b2_h01 + x 2 * b2_h02 + x 3 * b2_h03 = 0 at hb2_e1_0
  change b2_g1 + x 0 * b2_h01 + x 1 * b2_h11 + x 2 * b2_h12 + x 3 * b2_h13 = 0 at hb2_e1_1
  change b2_g2 + x 0 * b2_h02 + x 1 * b2_h12 + x 2 * b2_h22 + x 3 * b2_h23 = 0 at hb2_e1_2
  change b2_g3 + x 0 * b2_h03 + x 1 * b2_h13 + x 2 * b2_h23 + x 3 * b2_h33 = 0 at hb2_e1_3
  have ht_g0 : x 1 * b0_g0 + x 2 * b1_g0 + x 3 * b2_g0 = 0 := by
    have h := ht_g 0
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.coord, Jet2Val.add, Jet2Val.mul, symmHessTable] at h ⊢
    linarith
  have ht_g1 : b0_v + x 1 * b0_g1 + x 2 * b1_g1 + x 3 * b2_g1 = 0 := by
    have h := ht_g 1
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.coord, Jet2Val.add, Jet2Val.mul, symmHessTable] at h ⊢
    linarith
  have ht_g2 : x 1 * b0_g2 + b1_v + x 2 * b1_g2 + x 3 * b2_g2 = 0 := by
    have h := ht_g 2
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.coord, Jet2Val.add, Jet2Val.mul, symmHessTable] at h ⊢
    linarith
  have ht_g3 : x 1 * b0_g3 + x 2 * b1_g3 + b2_v + x 3 * b2_g3 = 0 := by
    have h := ht_g 3
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.coord, Jet2Val.add, Jet2Val.mul, symmHessTable] at h ⊢
    linarith
  have ht_h00 : x 1 * b0_h00 + x 2 * b1_h00 + x 3 * b2_h00 = 0 := by
    have h := ht_h 0 0
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.coord, Jet2Val.add, Jet2Val.mul, symmHessTable] at h ⊢
    linarith
  have ht_h01 : b0_g0 + x 1 * b0_h01 + x 2 * b1_h01 + x 3 * b2_h01 = 0 := by
    have h := ht_h 0 1
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.coord, Jet2Val.add, Jet2Val.mul, symmHessTable] at h ⊢
    linarith
  have ht_h02 : x 1 * b0_h02 + b1_g0 + x 2 * b1_h02 + x 3 * b2_h02 = 0 := by
    have h := ht_h 0 2
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.coord, Jet2Val.add, Jet2Val.mul, symmHessTable] at h ⊢
    linarith
  have ht_h03 : x 1 * b0_h03 + x 2 * b1_h03 + b2_g0 + x 3 * b2_h03 = 0 := by
    have h := ht_h 0 3
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.coord, Jet2Val.add, Jet2Val.mul, symmHessTable] at h ⊢
    linarith
  have ht_h11 : 2 * b0_g1 + x 1 * b0_h11 + x 2 * b1_h11 + x 3 * b2_h11 = 0 := by
    have h := ht_h 1 1
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.coord, Jet2Val.add, Jet2Val.mul, symmHessTable] at h ⊢
    linarith
  have ht_h22 : x 1 * b0_h22 + 2 * b1_g2 + x 2 * b1_h22 + x 3 * b2_h22 = 0 := by
    have h := ht_h 2 2
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.coord, Jet2Val.add, Jet2Val.mul, symmHessTable] at h ⊢
    linarith
  have ht_h33 : x 1 * b0_h33 + x 2 * b1_h33 + 2 * b2_g3 + x 3 * b2_h33 = 0 := by
    have h := ht_h 3 3
    dsimp +zetaDelta [Jet2Val.ofScalarSymm, Jet2Val.coord, Jet2Val.add, Jet2Val.mul, symmHessTable] at h ⊢
    linarith
  let MJ : Fin 4 → Fin 4 → Jet2Val := fun μ ν =>
    Jet2Val.sum3 fun i =>
      ((Jet2Val.const (if i.succ = ν then (1 : ℝ) else 0)).mul
        ((Jet2Val.dv x μ).mul (Jet2Val.smul (-1 : ℝ) (JB i)))).add
      ((Jet2Val.const (if i.succ = μ then (1 : ℝ) else 0)).mul
        ((Jet2Val.dv x ν).mul (Jet2Val.smul (-1 : ℝ) (JB i))))
  have hMJ : ∀ μ ν : Fin 4, HasJet2At x (fun y => sectorShift b y μ ν) (MJ μ ν) := by
    intro μ ν
    have hr : (fun y => sectorShift b y μ ν) = fun y => ∑ i : Fin 3,
        ((if i.succ = ν then (1 : ℝ) else 0) * (dvCovec y μ * ((-1 : ℝ) * b i y)) +
         (if i.succ = μ then (1 : ℝ) else 0) * (dvCovec y ν * ((-1 : ℝ) * b i y))) := by
      funext y; simp [sectorShift]
    rw [hr]
    exact HasJet2At.sum3 fun i =>
      ((HasJet2At.const x _).mul
        ((HasJet2At.dv_unit hx.1 hr2_one μ).mul (HasJet2At.smul_const (-1 : ℝ) (hJB i)))).add
      ((HasJet2At.const x _).mul
        ((HasJet2At.dv_unit hx.1 hr2_one ν).mul (HasJet2At.smul_const (-1 : ℝ) (hJB i))))
  have hR_eq : ∀ α β : Fin 4, R α β = dricFromJet2 MJ α β :=
    fun α β => linearizedRicciWithin_eq_dricFromJet2 hx hMJ α β
  have hdt1_0 : dtWithin (b 0) x = b0_g0 := partialDerivWithin_eq_partialDeriv_on_interior (b 0) 0 hx
  have hdt1_1 : dtWithin (b 1) x = b1_g0 := partialDerivWithin_eq_partialDeriv_on_interior (b 1) 0 hx
  have hdt1_2 : dtWithin (b 2) x = b2_g0 := partialDerivWithin_eq_partialDeriv_on_interior (b 2) 0 hx
  have hdt2_0 : dt2Within (b 0) x = b0_h00 := partialDerivWithin_second_eq_on_interior (b 0) 0 0 hx
  have hdt2_1 : dt2Within (b 1) x = b1_h00 := partialDerivWithin_second_eq_on_interior (b 1) 0 0 hx
  have hdt2_2 : dt2Within (b 2) x = b2_h00 := partialDerivWithin_second_eq_on_interior (b 2) 0 0 hx
  have hPb0 : sphereProjDerivWithin 0 (b 0) x =
      (1 - x 1 * x 1) * b0_g1 + (0 - x 1 * x 2) * b0_g2 + (0 - x 1 * x 3) * b0_g3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := b 0) hx hr2_one 0
  have hPb1 : sphereProjDerivWithin 1 (b 1) x =
      (0 - x 2 * x 1) * b1_g1 + (1 - x 2 * x 2) * b1_g2 + (0 - x 2 * x 3) * b1_g3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := b 1) hx hr2_one 1
  have hPb2 : sphereProjDerivWithin 2 (b 2) x =
      (0 - x 3 * x 1) * b2_g1 + (0 - x 3 * x 2) * b2_g2 + (1 - x 3 * x 3) * b2_g3 :=
    sphereProjDerivWithin_eq_jet2_unit (F := b 2) hx hr2_one 2
  have hPdtb0 : sphereProjDerivWithin 0 (dtWithin (b 0)) x =
      (1 - x 1 * x 1) * b0_h01 + (0 - x 1 * x 2) * b0_h02 + (0 - x 1 * x 3) * b0_h03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit (hbC2 0) hx hr2_one 0
  have hPdtb1 : sphereProjDerivWithin 1 (dtWithin (b 1)) x =
      (0 - x 2 * x 1) * b1_h01 + (1 - x 2 * x 2) * b1_h02 + (0 - x 2 * x 3) * b1_h03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit (hbC2 1) hx hr2_one 1
  have hPdtb2 : sphereProjDerivWithin 2 (dtWithin (b 2)) x =
      (0 - x 3 * x 1) * b2_h01 + (0 - x 3 * x 2) * b2_h02 + (1 - x 3 * x 3) * b2_h03 :=
    sphereProjDerivWithin_dt_eq_jet2_unit (hbC2 2) hx hr2_one 2
  let pc_g1 : ℝ := (x 3 * b1_h11 - b1_g3 - x 1 * b1_h13) +
    (-x 2 * b2_h11 + b2_g2 + x 1 * b2_h12) +
    (-x 3 * b0_h12 + x 2 * b0_h13)
  let pc_g2 : ℝ := (-x 3 * b0_h22 + b0_g3 + x 2 * b0_h23) +
    (x 3 * b1_h12 - x 1 * b1_h23) +
    (-b2_g1 - x 2 * b2_h12 + x 1 * b2_h22)
  let pc_g3 : ℝ := (-b0_g2 - x 3 * b0_h23 + x 2 * b0_h33) +
    (b1_g1 + x 3 * b1_h13 - x 1 * b1_h33) +
    (-x 2 * b2_h13 + x 1 * b2_h23)
  have hCurl0 : so3DerivWithin 0 pCurl x = -x 3 * pc_g2 + x 2 * pc_g3 :=
    so3DerivWithin_psiCurl_eq_jet2_on_interior hbC2 hx 0
  have hCurl1 : so3DerivWithin 1 pCurl x = x 3 * pc_g1 - x 1 * pc_g3 :=
    so3DerivWithin_psiCurl_eq_jet2_on_interior hbC2 hx 1
  have hCurl2 : so3DerivWithin 2 pCurl x = -x 2 * pc_g1 + x 1 * pc_g2 :=
    so3DerivWithin_psiCurl_eq_jet2_on_interior hbC2 hx 2
  dsimp only [pc_g1, pc_g2, pc_g3] at hCurl0 hCurl1 hCurl2
  have hm0 : minkowskiMetric 0 0 = -1 := rfl
  have hm1 : minkowskiMetric 1 1 = 1 := rfl
  have hm2 : minkowskiMetric 2 2 = 1 := rfl
  have hm3 : minkowskiMetric 3 3 = 1 := rfl
  have hIn_vec : ∀ μ : Fin 4, incomingNullGen x μ = fin4Select 1 (-x 1) (-x 2) (-x 3) μ := by
    intro μ; fin_cases μ <;> simp [hr_x]
  have hOut_vec : ∀ μ : Fin 4, outgoingNullGen x μ = fin4Select 1 (x 1) (x 2) (x 3) μ := by
    intro μ; fin_cases μ <;> simp [hr_x]
  have hPv_vec : ∀ k : Fin 3, ∀ μ : Fin 4, sphereProjVec k x μ =
      fin4Select 0 ((if (0 : Fin 3) = k then 1 else 0) - x k.succ * x 1)
        ((if (1 : Fin 3) = k then 1 else 0) - x k.succ * x 2)
        ((if (2 : Fin 3) = k then 1 else 0) - x k.succ * x 3) μ := by
    intro k μ
    fin_cases μ
    · exact sphereProjVec_zero k x
    · simpa [hr2_one] using sphereProjVec_succ k 0 x
    · simpa [hr2_one] using sphereProjVec_succ k 1 x
    · simpa [hr2_one] using sphereProjVec_succ k 2 x
  have hR00 : R 0 0 = (1 / 2 : ℝ) * (x 1) * b0_h00 + (1 / 2 : ℝ) * (x 2) * b1_h00 + (1 / 2 : ℝ) * (x 3) * b2_h00 + (-1 / 2 : ℝ) * b0_h01 + (-1 / 2 : ℝ) * b1_h02 + (-1 / 2 : ℝ) * b2_h03 := by
    rw [hR_eq 0 0]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR01 : R 0 1 = (-1 / 4 : ℝ) * (x 1) * (x 2) * b1_g0 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b2_g0 + (-1 / 4 : ℝ) * (x 1) * b1_h02 + (-1 / 4 : ℝ) * (x 1) * b2_h03 + (1 / 4 : ℝ) * (x 2) ^ 2 * b0_g0 + (-1 / 4 : ℝ) * (x 2) * b0_h02 + (1 / 2 : ℝ) * (x 2) * b1_h01 + (1 / 4 : ℝ) * (x 3) ^ 2 * b0_g0 + (-1 / 4 : ℝ) * (x 3) * b0_h03 + (1 / 2 : ℝ) * (x 3) * b2_h01 + (-1 / 2 : ℝ) * b0_g0 + (1 / 4 : ℝ) * b0_h22 + (1 / 4 : ℝ) * b0_h33 + (-1 / 4 : ℝ) * b1_h12 + (-1 / 4 : ℝ) * b2_h13 := by
    rw [hR_eq 0 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR02 : R 0 2 = (1 / 4 : ℝ) * (x 1) ^ 2 * b1_g0 + (-1 / 4 : ℝ) * (x 1) * (x 2) * b0_g0 + (1 / 2 : ℝ) * (x 1) * b0_h02 + (-1 / 4 : ℝ) * (x 1) * b1_h01 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b2_g0 + (-1 / 4 : ℝ) * (x 2) * b0_h01 + (-1 / 4 : ℝ) * (x 2) * b2_h03 + (1 / 4 : ℝ) * (x 3) ^ 2 * b1_g0 + (-1 / 4 : ℝ) * (x 3) * b1_h03 + (1 / 2 : ℝ) * (x 3) * b2_h02 + (-1 / 4 : ℝ) * b0_h12 + (-1 / 2 : ℝ) * b1_g0 + (1 / 4 : ℝ) * b1_h11 + (1 / 4 : ℝ) * b1_h33 + (-1 / 4 : ℝ) * b2_h23 := by
    rw [hR_eq 0 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR03 : R 0 3 = (1 / 4 : ℝ) * (x 1) ^ 2 * b2_g0 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b0_g0 + (1 / 2 : ℝ) * (x 1) * b0_h03 + (-1 / 4 : ℝ) * (x 1) * b2_h01 + (1 / 4 : ℝ) * (x 2) ^ 2 * b2_g0 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b1_g0 + (1 / 2 : ℝ) * (x 2) * b1_h03 + (-1 / 4 : ℝ) * (x 2) * b2_h02 + (-1 / 4 : ℝ) * (x 3) * b0_h01 + (-1 / 4 : ℝ) * (x 3) * b1_h02 + (-1 / 4 : ℝ) * b0_h13 + (-1 / 4 : ℝ) * b1_h23 + (-1 / 2 : ℝ) * b2_g0 + (1 / 4 : ℝ) * b2_h11 + (1 / 4 : ℝ) * b2_h22 := by
    rw [hR_eq 0 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR10 : R 1 0 = (-1 / 4 : ℝ) * (x 1) * (x 2) * b1_g0 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b2_g0 + (-1 / 4 : ℝ) * (x 1) * b1_h02 + (-1 / 4 : ℝ) * (x 1) * b2_h03 + (1 / 4 : ℝ) * (x 2) ^ 2 * b0_g0 + (-1 / 4 : ℝ) * (x 2) * b0_h02 + (1 / 2 : ℝ) * (x 2) * b1_h01 + (1 / 4 : ℝ) * (x 3) ^ 2 * b0_g0 + (-1 / 4 : ℝ) * (x 3) * b0_h03 + (1 / 2 : ℝ) * (x 3) * b2_h01 + (-1 / 2 : ℝ) * b0_g0 + (1 / 4 : ℝ) * b0_h22 + (1 / 4 : ℝ) * b0_h33 + (-1 / 4 : ℝ) * b1_h12 + (-1 / 4 : ℝ) * b2_h13 := by
    rw [← hR01, hR_eq 1 0, hR_eq 0 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR11 : R 1 1 = (1 / 2 : ℝ) * (x 1) ^ 2 * b1_g2 + (1 / 2 : ℝ) * (x 1) ^ 2 * b2_g3 + (-1 / 2 : ℝ) * (x 1) * (x 2) * b0_g2 + (-1 / 2 : ℝ) * (x 1) * (x 2) * b1_g1 + (-1 / 2 : ℝ) * (x 1) * (x 3) * b0_g3 + (-1 / 2 : ℝ) * (x 1) * (x 3) * b2_g1 + (-1 / 2 : ℝ) * (x 1) * b0_h00 + (1 / 2 : ℝ) * (x 1) * b0_h22 + (1 / 2 : ℝ) * (x 1) * b0_h33 + (-1 / 2 : ℝ) * (x 1) * b1_h12 + (-1 / 2 : ℝ) * (x 1) * b2_h13 + (1 / 2 : ℝ) * (x 2) ^ 2 * b0_g1 + (-1 / 2 : ℝ) * (x 2) * b0_h12 + (1 / 2 : ℝ) * (x 2) * b1_h11 + (1 / 2 : ℝ) * (x 3) ^ 2 * b0_g1 + (-1 / 2 : ℝ) * (x 3) * b0_h13 + (1 / 2 : ℝ) * (x 3) * b2_h11 + (-1 : ℝ) * b0_g1 + (1 / 2 : ℝ) * b0_h01 + (-1 / 2 : ℝ) * b1_g2 + (-1 / 2 : ℝ) * b2_g3 := by
    rw [hR_eq 1 1]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR12 : R 1 2 = (1 / 2 : ℝ) * (x 1) * (x 2) * b2_g3 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b1_g3 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b2_g2 + (-1 / 4 : ℝ) * (x 1) * b1_h00 + (1 / 4 : ℝ) * (x 1) * b1_h33 + (-1 / 4 : ℝ) * (x 1) * b2_h23 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b0_g3 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b2_g1 + (-1 / 4 : ℝ) * (x 2) * b0_h00 + (1 / 4 : ℝ) * (x 2) * b0_h33 + (-1 / 4 : ℝ) * (x 2) * b2_h13 + (1 / 4 : ℝ) * (x 3) ^ 2 * b0_g2 + (1 / 4 : ℝ) * (x 3) ^ 2 * b1_g1 + (-1 / 4 : ℝ) * (x 3) * b0_h23 + (-1 / 4 : ℝ) * (x 3) * b1_h13 + (1 / 2 : ℝ) * (x 3) * b2_h12 + (-1 / 4 : ℝ) * b0_g2 + (1 / 4 : ℝ) * b0_h02 + (-1 / 4 : ℝ) * b1_g1 + (1 / 4 : ℝ) * b1_h01 := by
    rw [hR_eq 1 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR13 : R 1 3 = (-1 / 4 : ℝ) * (x 1) * (x 2) * b1_g3 + (-1 / 4 : ℝ) * (x 1) * (x 2) * b2_g2 + (1 / 2 : ℝ) * (x 1) * (x 3) * b1_g2 + (-1 / 4 : ℝ) * (x 1) * b1_h23 + (-1 / 4 : ℝ) * (x 1) * b2_h00 + (1 / 4 : ℝ) * (x 1) * b2_h22 + (1 / 4 : ℝ) * (x 2) ^ 2 * b0_g3 + (1 / 4 : ℝ) * (x 2) ^ 2 * b2_g1 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b0_g2 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b1_g1 + (-1 / 4 : ℝ) * (x 2) * b0_h23 + (1 / 2 : ℝ) * (x 2) * b1_h13 + (-1 / 4 : ℝ) * (x 2) * b2_h12 + (-1 / 4 : ℝ) * (x 3) * b0_h00 + (1 / 4 : ℝ) * (x 3) * b0_h22 + (-1 / 4 : ℝ) * (x 3) * b1_h12 + (-1 / 4 : ℝ) * b0_g3 + (1 / 4 : ℝ) * b0_h03 + (-1 / 4 : ℝ) * b2_g1 + (1 / 4 : ℝ) * b2_h01 := by
    rw [hR_eq 1 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR20 : R 2 0 = (1 / 4 : ℝ) * (x 1) ^ 2 * b1_g0 + (-1 / 4 : ℝ) * (x 1) * (x 2) * b0_g0 + (1 / 2 : ℝ) * (x 1) * b0_h02 + (-1 / 4 : ℝ) * (x 1) * b1_h01 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b2_g0 + (-1 / 4 : ℝ) * (x 2) * b0_h01 + (-1 / 4 : ℝ) * (x 2) * b2_h03 + (1 / 4 : ℝ) * (x 3) ^ 2 * b1_g0 + (-1 / 4 : ℝ) * (x 3) * b1_h03 + (1 / 2 : ℝ) * (x 3) * b2_h02 + (-1 / 4 : ℝ) * b0_h12 + (-1 / 2 : ℝ) * b1_g0 + (1 / 4 : ℝ) * b1_h11 + (1 / 4 : ℝ) * b1_h33 + (-1 / 4 : ℝ) * b2_h23 := by
    rw [← hR02, hR_eq 2 0, hR_eq 0 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR21 : R 2 1 = (1 / 2 : ℝ) * (x 1) * (x 2) * b2_g3 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b1_g3 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b2_g2 + (-1 / 4 : ℝ) * (x 1) * b1_h00 + (1 / 4 : ℝ) * (x 1) * b1_h33 + (-1 / 4 : ℝ) * (x 1) * b2_h23 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b0_g3 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b2_g1 + (-1 / 4 : ℝ) * (x 2) * b0_h00 + (1 / 4 : ℝ) * (x 2) * b0_h33 + (-1 / 4 : ℝ) * (x 2) * b2_h13 + (1 / 4 : ℝ) * (x 3) ^ 2 * b0_g2 + (1 / 4 : ℝ) * (x 3) ^ 2 * b1_g1 + (-1 / 4 : ℝ) * (x 3) * b0_h23 + (-1 / 4 : ℝ) * (x 3) * b1_h13 + (1 / 2 : ℝ) * (x 3) * b2_h12 + (-1 / 4 : ℝ) * b0_g2 + (1 / 4 : ℝ) * b0_h02 + (-1 / 4 : ℝ) * b1_g1 + (1 / 4 : ℝ) * b1_h01 := by
    rw [← hR12, hR_eq 2 1, hR_eq 1 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR22 : R 2 2 = (1 / 2 : ℝ) * (x 1) ^ 2 * b1_g2 + (-1 / 2 : ℝ) * (x 1) * (x 2) * b0_g2 + (-1 / 2 : ℝ) * (x 1) * (x 2) * b1_g1 + (1 / 2 : ℝ) * (x 1) * b0_h22 + (-1 / 2 : ℝ) * (x 1) * b1_h12 + (1 / 2 : ℝ) * (x 2) ^ 2 * b0_g1 + (1 / 2 : ℝ) * (x 2) ^ 2 * b2_g3 + (-1 / 2 : ℝ) * (x 2) * (x 3) * b1_g3 + (-1 / 2 : ℝ) * (x 2) * (x 3) * b2_g2 + (-1 / 2 : ℝ) * (x 2) * b0_h12 + (-1 / 2 : ℝ) * (x 2) * b1_h00 + (1 / 2 : ℝ) * (x 2) * b1_h11 + (1 / 2 : ℝ) * (x 2) * b1_h33 + (-1 / 2 : ℝ) * (x 2) * b2_h23 + (1 / 2 : ℝ) * (x 3) ^ 2 * b1_g2 + (-1 / 2 : ℝ) * (x 3) * b1_h23 + (1 / 2 : ℝ) * (x 3) * b2_h22 + (-1 / 2 : ℝ) * b0_g1 + (-1 : ℝ) * b1_g2 + (1 / 2 : ℝ) * b1_h02 + (-1 / 2 : ℝ) * b2_g3 := by
    rw [hR_eq 2 2]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR23 : R 2 3 = (1 / 4 : ℝ) * (x 1) ^ 2 * b1_g3 + (1 / 4 : ℝ) * (x 1) ^ 2 * b2_g2 + (-1 / 4 : ℝ) * (x 1) * (x 2) * b0_g3 + (-1 / 4 : ℝ) * (x 1) * (x 2) * b2_g1 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b0_g2 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b1_g1 + (1 / 2 : ℝ) * (x 1) * b0_h23 + (-1 / 4 : ℝ) * (x 1) * b1_h13 + (-1 / 4 : ℝ) * (x 1) * b2_h12 + (1 / 2 : ℝ) * (x 2) * (x 3) * b0_g1 + (-1 / 4 : ℝ) * (x 2) * b0_h13 + (-1 / 4 : ℝ) * (x 2) * b2_h00 + (1 / 4 : ℝ) * (x 2) * b2_h11 + (-1 / 4 : ℝ) * (x 3) * b0_h12 + (-1 / 4 : ℝ) * (x 3) * b1_h00 + (1 / 4 : ℝ) * (x 3) * b1_h11 + (-1 / 4 : ℝ) * b1_g3 + (1 / 4 : ℝ) * b1_h03 + (-1 / 4 : ℝ) * b2_g2 + (1 / 4 : ℝ) * b2_h02 := by
    rw [hR_eq 2 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR30 : R 3 0 = (1 / 4 : ℝ) * (x 1) ^ 2 * b2_g0 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b0_g0 + (1 / 2 : ℝ) * (x 1) * b0_h03 + (-1 / 4 : ℝ) * (x 1) * b2_h01 + (1 / 4 : ℝ) * (x 2) ^ 2 * b2_g0 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b1_g0 + (1 / 2 : ℝ) * (x 2) * b1_h03 + (-1 / 4 : ℝ) * (x 2) * b2_h02 + (-1 / 4 : ℝ) * (x 3) * b0_h01 + (-1 / 4 : ℝ) * (x 3) * b1_h02 + (-1 / 4 : ℝ) * b0_h13 + (-1 / 4 : ℝ) * b1_h23 + (-1 / 2 : ℝ) * b2_g0 + (1 / 4 : ℝ) * b2_h11 + (1 / 4 : ℝ) * b2_h22 := by
    rw [← hR03, hR_eq 3 0, hR_eq 0 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR31 : R 3 1 = (-1 / 4 : ℝ) * (x 1) * (x 2) * b1_g3 + (-1 / 4 : ℝ) * (x 1) * (x 2) * b2_g2 + (1 / 2 : ℝ) * (x 1) * (x 3) * b1_g2 + (-1 / 4 : ℝ) * (x 1) * b1_h23 + (-1 / 4 : ℝ) * (x 1) * b2_h00 + (1 / 4 : ℝ) * (x 1) * b2_h22 + (1 / 4 : ℝ) * (x 2) ^ 2 * b0_g3 + (1 / 4 : ℝ) * (x 2) ^ 2 * b2_g1 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b0_g2 + (-1 / 4 : ℝ) * (x 2) * (x 3) * b1_g1 + (-1 / 4 : ℝ) * (x 2) * b0_h23 + (1 / 2 : ℝ) * (x 2) * b1_h13 + (-1 / 4 : ℝ) * (x 2) * b2_h12 + (-1 / 4 : ℝ) * (x 3) * b0_h00 + (1 / 4 : ℝ) * (x 3) * b0_h22 + (-1 / 4 : ℝ) * (x 3) * b1_h12 + (-1 / 4 : ℝ) * b0_g3 + (1 / 4 : ℝ) * b0_h03 + (-1 / 4 : ℝ) * b2_g1 + (1 / 4 : ℝ) * b2_h01 := by
    rw [← hR13, hR_eq 3 1, hR_eq 1 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR32 : R 3 2 = (1 / 4 : ℝ) * (x 1) ^ 2 * b1_g3 + (1 / 4 : ℝ) * (x 1) ^ 2 * b2_g2 + (-1 / 4 : ℝ) * (x 1) * (x 2) * b0_g3 + (-1 / 4 : ℝ) * (x 1) * (x 2) * b2_g1 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b0_g2 + (-1 / 4 : ℝ) * (x 1) * (x 3) * b1_g1 + (1 / 2 : ℝ) * (x 1) * b0_h23 + (-1 / 4 : ℝ) * (x 1) * b1_h13 + (-1 / 4 : ℝ) * (x 1) * b2_h12 + (1 / 2 : ℝ) * (x 2) * (x 3) * b0_g1 + (-1 / 4 : ℝ) * (x 2) * b0_h13 + (-1 / 4 : ℝ) * (x 2) * b2_h00 + (1 / 4 : ℝ) * (x 2) * b2_h11 + (-1 / 4 : ℝ) * (x 3) * b0_h12 + (-1 / 4 : ℝ) * (x 3) * b1_h00 + (1 / 4 : ℝ) * (x 3) * b1_h11 + (-1 / 4 : ℝ) * b1_g3 + (1 / 4 : ℝ) * b1_h03 + (-1 / 4 : ℝ) * b2_g2 + (1 / 4 : ℝ) * b2_h02 := by
    rw [← hR23, hR_eq 3 2, hR_eq 2 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hR33 : R 3 3 = (1 / 2 : ℝ) * (x 1) ^ 2 * b2_g3 + (-1 / 2 : ℝ) * (x 1) * (x 3) * b0_g3 + (-1 / 2 : ℝ) * (x 1) * (x 3) * b2_g1 + (1 / 2 : ℝ) * (x 1) * b0_h33 + (-1 / 2 : ℝ) * (x 1) * b2_h13 + (1 / 2 : ℝ) * (x 2) ^ 2 * b2_g3 + (-1 / 2 : ℝ) * (x 2) * (x 3) * b1_g3 + (-1 / 2 : ℝ) * (x 2) * (x 3) * b2_g2 + (1 / 2 : ℝ) * (x 2) * b1_h33 + (-1 / 2 : ℝ) * (x 2) * b2_h23 + (1 / 2 : ℝ) * (x 3) ^ 2 * b0_g1 + (1 / 2 : ℝ) * (x 3) ^ 2 * b1_g2 + (-1 / 2 : ℝ) * (x 3) * b0_h13 + (-1 / 2 : ℝ) * (x 3) * b1_h23 + (-1 / 2 : ℝ) * (x 3) * b2_h00 + (1 / 2 : ℝ) * (x 3) * b2_h11 + (1 / 2 : ℝ) * (x 3) * b2_h22 + (-1 / 2 : ℝ) * b0_g1 + (-1 / 2 : ℝ) * b1_g2 + (-1 : ℝ) * b2_g3 + (1 / 2 : ℝ) * b2_h03 := by
    rw [hR_eq 3 3]
    simp only [dricFromJet2, Fin.sum_univ_four, hm0, hm1, hm2, hm3]
    dsimp +zetaDelta [Jet2Val.sum3, Jet2Val.ofScalarSymm, Jet2Val.dv, Jet2Val.unitDir,
      Jet2Val.invR, Jet2Val.coord, Jet2Val.const, Jet2Val.add, Jet2Val.smul, Jet2Val.mul,
      symmHessTable]
    ring
  have hpDiv_eq : pDiv x = sphereProjDerivWithin 0 (b 0) x + sphereProjDerivWithin 1 (b 1) x +
      sphereProjDerivWithin 2 (b 2) x := by
    dsimp [pDiv]; rw [Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bilinearEval, Fin.sum_univ_four, hIn_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    linear_combination
      (-(x 1)) * hb0_e0 +
      (-(x 2)) * hb1_e0 +
      (-(x 3)) * hb2_e0 +
      (x 0 + (1 : ℝ)) * ht_g0 +
      ((1 / 2 : ℝ) * b0_g1 * x 2 ^ 2 + (1 / 2 : ℝ) * b0_g1 * x 3 ^ 2 -
        (1 / 2 : ℝ) * b0_g2 * x 1 * x 2 - (1 / 2 : ℝ) * b0_g3 * x 1 * x 3 -
        (1 / 2 : ℝ) * b0_h00 * x 1 + (1 / 2 : ℝ) * b0_h01 - (1 / 2 : ℝ) * b0_h12 * x 2 -
        (1 / 2 : ℝ) * b0_h13 * x 3 + (1 / 2 : ℝ) * b0_h22 * x 1 +
        (1 / 2 : ℝ) * b0_h33 * x 1 - (1 / 2 : ℝ) * b1_g1 * x 1 * x 2 +
        (1 / 2 : ℝ) * b1_g2 * x 1 ^ 2 + (1 / 2 : ℝ) * b1_g2 * x 3 ^ 2 -
        (1 / 2 : ℝ) * b1_g3 * x 2 * x 3 - (1 / 2 : ℝ) * b1_h00 * x 2 +
        (1 / 2 : ℝ) * b1_h02 + (1 / 2 : ℝ) * b1_h11 * x 2 - (1 / 2 : ℝ) * b1_h12 * x 1 -
        (1 / 2 : ℝ) * b1_h23 * x 3 + (1 / 2 : ℝ) * b1_h33 * x 2 -
        (1 / 2 : ℝ) * b2_g1 * x 1 * x 3 - (1 / 2 : ℝ) * b2_g2 * x 2 * x 3 +
        (1 / 2 : ℝ) * b2_g3 * x 1 ^ 2 + (1 / 2 : ℝ) * b2_g3 * x 2 ^ 2 -
        (1 / 2 : ℝ) * b2_h00 * x 3 + (1 / 2 : ℝ) * b2_h03 + (1 / 2 : ℝ) * b2_h11 * x 3 -
        (1 / 2 : ℝ) * b2_h13 * x 1 + (1 / 2 : ℝ) * b2_h22 * x 3 -
        (1 / 2 : ℝ) * b2_h23 * x 2) * hr2
  · rw [hpDiv_eq]
    simp only [Fin.sum_univ_three, bilinearEval, Fin.sum_univ_four, hOut_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hPb0, hPb1, hPb2, hPdtb0, hPdtb1, hPdtb2,
      Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    linear_combination
      (-((2 : ℝ) * x 1)) * hb0_e0 +
      (x 0 * x 1) * hb0_e1_0 +
      ((-1 : ℝ)) * hb0_e1_1 +
      (-((2 : ℝ) * x 2)) * hb1_e0 +
      (x 0 * x 2) * hb1_e1_0 +
      ((-1 : ℝ)) * hb1_e1_2 +
      (-((2 : ℝ) * x 3)) * hb2_e0 +
      (x 0 * x 3) * hb2_e1_0 +
      ((-1 : ℝ)) * hb2_e1_3 +
      (x 0 - (1 : ℝ)) * ht_g0 +
      (-(x 0 ^ 2)) * ht_h00 +
      ((1 : ℝ)) * ht_h11 +
      ((1 : ℝ)) * ht_h22 +
      ((1 : ℝ)) * ht_h33 +
      ((1 / 2 : ℝ) * b0_g1 * x 2 ^ 2 + (1 / 2 : ℝ) * b0_g1 * x 3 ^ 2 -
        (1 / 2 : ℝ) * b0_g2 * x 1 * x 2 - (1 / 2 : ℝ) * b0_g3 * x 1 * x 3 -
        (1 / 2 : ℝ) * b0_h00 * x 1 - (1 / 2 : ℝ) * b0_h01 - (1 / 2 : ℝ) * b0_h12 * x 2 -
        (1 / 2 : ℝ) * b0_h13 * x 3 + (1 / 2 : ℝ) * b0_h22 * x 1 +
        (1 / 2 : ℝ) * b0_h33 * x 1 - (1 / 2 : ℝ) * b1_g1 * x 1 * x 2 +
        (1 / 2 : ℝ) * b1_g2 * x 1 ^ 2 + (1 / 2 : ℝ) * b1_g2 * x 3 ^ 2 -
        (1 / 2 : ℝ) * b1_g3 * x 2 * x 3 - (1 / 2 : ℝ) * b1_h00 * x 2 -
        (1 / 2 : ℝ) * b1_h02 + (1 / 2 : ℝ) * b1_h11 * x 2 - (1 / 2 : ℝ) * b1_h12 * x 1 -
        (1 / 2 : ℝ) * b1_h23 * x 3 + (1 / 2 : ℝ) * b1_h33 * x 2 -
        (1 / 2 : ℝ) * b2_g1 * x 1 * x 3 - (1 / 2 : ℝ) * b2_g2 * x 2 * x 3 +
        (1 / 2 : ℝ) * b2_g3 * x 1 ^ 2 + (1 / 2 : ℝ) * b2_g3 * x 2 ^ 2 -
        (1 / 2 : ℝ) * b2_h00 * x 3 - (1 / 2 : ℝ) * b2_h03 + (1 / 2 : ℝ) * b2_h11 * x 3 -
        (1 / 2 : ℝ) * b2_h13 * x 1 + (1 / 2 : ℝ) * b2_h22 * x 3 -
        (1 / 2 : ℝ) * b2_h23 * x 2) * hr2
  · intro i
    fin_cases i
    · simp only [fin3_mk_zero, fin3_succ_zero, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hdt1_0, hdt2_0, hCurl0, hb0v, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      linear_combination
        ((1 / 2 : ℝ) * x 1 ^ 2) * hb0_e0 +
        (-((1 / 4 : ℝ) * x 0) - (3 / 4 : ℝ) * x 1 ^ 2) * hb0_e1_0 +
        ((1 / 4 : ℝ) * x 2) * hb0_e1_2 +
        ((1 / 4 : ℝ) * x 3) * hb0_e1_3 +
        ((1 / 2 : ℝ) * x 1 * x 2) * hb1_e0 +
        (-((3 / 4 : ℝ) * x 1 * x 2)) * hb1_e1_0 +
        (-((1 / 4 : ℝ) * x 2)) * hb1_e1_1 +
        ((1 / 2 : ℝ) * x 1 * x 3) * hb2_e0 +
        (-((3 / 4 : ℝ) * x 1 * x 3)) * hb2_e1_0 +
        (-((1 / 4 : ℝ) * x 3)) * hb2_e1_1 +
        (-((1 / 2 : ℝ) * x 0 * x 1) + x 1) * ht_g0 +
        ((-1 / 2 : ℝ)) * ht_g1 +
        ((3 / 4 : ℝ) * x 0 * x 1 + (1 / 4 : ℝ) * x 1) * ht_h00 +
        ((1 / 4 : ℝ) * x 0 + (3 / 4 : ℝ)) * ht_h01 +
        ((1 / 4 : ℝ) * b0_g0 - (1 / 2 : ℝ) * b0_g1 * x 1 * x 2 ^ 2 -
          (1 / 2 : ℝ) * b0_g1 * x 1 * x 3 ^ 2 + (1 / 2 : ℝ) * b0_g1 * x 1 +
          (1 / 2 : ℝ) * b0_g2 * x 1 ^ 2 * x 2 + (1 / 2 : ℝ) * b0_g3 * x 1 ^ 2 * x 3 +
          (1 / 2 : ℝ) * b0_h00 * x 1 ^ 2 - (1 / 4 : ℝ) * b0_h00 +
          (1 / 4 : ℝ) * b0_h01 * x 1 + (1 / 2 : ℝ) * b0_h12 * x 1 * x 2 +
          (1 / 2 : ℝ) * b0_h13 * x 1 * x 3 - (1 / 2 : ℝ) * b0_h22 * x 1 ^ 2 -
          (1 / 4 : ℝ) * b0_h22 - (1 / 2 : ℝ) * b0_h33 * x 1 ^ 2 - (1 / 4 : ℝ) * b0_h33 +
          (1 / 2 : ℝ) * b1_g1 * x 1 ^ 2 * x 2 - (1 / 2 : ℝ) * b1_g2 * x 1 ^ 3 -
          (1 / 2 : ℝ) * b1_g2 * x 1 * x 3 ^ 2 + (1 / 2 : ℝ) * b1_g2 * x 1 +
          (1 / 2 : ℝ) * b1_g3 * x 1 * x 2 * x 3 + (1 / 2 : ℝ) * b1_h00 * x 1 * x 2 +
          (1 / 4 : ℝ) * b1_h02 * x 1 - (1 / 2 : ℝ) * b1_h11 * x 1 * x 2 +
          (1 / 2 : ℝ) * b1_h12 * x 1 ^ 2 + (1 / 4 : ℝ) * b1_h12 +
          (1 / 2 : ℝ) * b1_h23 * x 1 * x 3 - (1 / 2 : ℝ) * b1_h33 * x 1 * x 2 +
          (1 / 2 : ℝ) * b2_g1 * x 1 ^ 2 * x 3 + (1 / 2 : ℝ) * b2_g2 * x 1 * x 2 * x 3 -
          (1 / 2 : ℝ) * b2_g3 * x 1 ^ 3 - (1 / 2 : ℝ) * b2_g3 * x 1 * x 2 ^ 2 +
          (1 / 2 : ℝ) * b2_g3 * x 1 + (1 / 2 : ℝ) * b2_h00 * x 1 * x 3 +
          (1 / 4 : ℝ) * b2_h03 * x 1 - (1 / 2 : ℝ) * b2_h11 * x 1 * x 3 +
          (1 / 2 : ℝ) * b2_h13 * x 1 ^ 2 + (1 / 4 : ℝ) * b2_h13 -
          (1 / 2 : ℝ) * b2_h22 * x 1 * x 3 + (1 / 2 : ℝ) * b2_h23 * x 1 * x 2) * hr2
    · simp only [fin3_mk_one, fin3_succ_one, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hdt1_1, hdt2_1, hCurl1, hb1v, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      linear_combination
        ((1 / 2 : ℝ) * x 1 * x 2) * hb0_e0 +
        (-((3 / 4 : ℝ) * x 1 * x 2)) * hb0_e1_0 +
        (-((1 / 4 : ℝ) * x 1)) * hb0_e1_2 +
        ((1 / 2 : ℝ) * x 2 ^ 2) * hb1_e0 +
        (-((1 / 4 : ℝ) * x 0) - (3 / 4 : ℝ) * x 2 ^ 2) * hb1_e1_0 +
        ((1 / 4 : ℝ) * x 1) * hb1_e1_1 +
        ((1 / 4 : ℝ) * x 3) * hb1_e1_3 +
        ((1 / 2 : ℝ) * x 2 * x 3) * hb2_e0 +
        (-((3 / 4 : ℝ) * x 2 * x 3)) * hb2_e1_0 +
        (-((1 / 4 : ℝ) * x 3)) * hb2_e1_2 +
        (-((1 / 2 : ℝ) * x 0 * x 2) + x 2) * ht_g0 +
        ((-1 / 2 : ℝ)) * ht_g2 +
        ((3 / 4 : ℝ) * x 0 * x 2 + (1 / 4 : ℝ) * x 2) * ht_h00 +
        ((1 / 4 : ℝ) * x 0 + (3 / 4 : ℝ)) * ht_h02 +
        (-((1 / 2 : ℝ) * b0_g1 * x 2 ^ 3) - (1 / 2 : ℝ) * b0_g1 * x 2 * x 3 ^ 2 +
          (1 / 2 : ℝ) * b0_g1 * x 2 + (1 / 2 : ℝ) * b0_g2 * x 1 * x 2 ^ 2 +
          (1 / 2 : ℝ) * b0_g3 * x 1 * x 2 * x 3 + (1 / 2 : ℝ) * b0_h00 * x 1 * x 2 +
          (1 / 4 : ℝ) * b0_h01 * x 2 + (1 / 2 : ℝ) * b0_h12 * x 2 ^ 2 +
          (1 / 4 : ℝ) * b0_h12 + (1 / 2 : ℝ) * b0_h13 * x 2 * x 3 -
          (1 / 2 : ℝ) * b0_h22 * x 1 * x 2 - (1 / 2 : ℝ) * b0_h33 * x 1 * x 2 +
          (1 / 4 : ℝ) * b1_g0 + (1 / 2 : ℝ) * b1_g1 * x 1 * x 2 ^ 2 -
          (1 / 2 : ℝ) * b1_g2 * x 1 ^ 2 * x 2 - (1 / 2 : ℝ) * b1_g2 * x 2 * x 3 ^ 2 +
          (1 / 2 : ℝ) * b1_g2 * x 2 + (1 / 2 : ℝ) * b1_g3 * x 2 ^ 2 * x 3 +
          (1 / 2 : ℝ) * b1_h00 * x 2 ^ 2 - (1 / 4 : ℝ) * b1_h00 +
          (1 / 4 : ℝ) * b1_h02 * x 2 - (1 / 2 : ℝ) * b1_h11 * x 2 ^ 2 -
          (1 / 4 : ℝ) * b1_h11 + (1 / 2 : ℝ) * b1_h12 * x 1 * x 2 +
          (1 / 2 : ℝ) * b1_h23 * x 2 * x 3 - (1 / 2 : ℝ) * b1_h33 * x 2 ^ 2 -
          (1 / 4 : ℝ) * b1_h33 + (1 / 2 : ℝ) * b2_g1 * x 1 * x 2 * x 3 +
          (1 / 2 : ℝ) * b2_g2 * x 2 ^ 2 * x 3 - (1 / 2 : ℝ) * b2_g3 * x 1 ^ 2 * x 2 -
          (1 / 2 : ℝ) * b2_g3 * x 2 ^ 3 + (1 / 2 : ℝ) * b2_g3 * x 2 +
          (1 / 2 : ℝ) * b2_h00 * x 2 * x 3 + (1 / 4 : ℝ) * b2_h03 * x 2 -
          (1 / 2 : ℝ) * b2_h11 * x 2 * x 3 + (1 / 2 : ℝ) * b2_h13 * x 1 * x 2 -
          (1 / 2 : ℝ) * b2_h22 * x 2 * x 3 + (1 / 2 : ℝ) * b2_h23 * x 2 ^ 2 +
          (1 / 4 : ℝ) * b2_h23) * hr2
    · simp only [fin3_mk_two, fin3_succ_two, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hdt1_2, hdt2_2, hCurl2, hb2v, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      linear_combination
        ((1 / 2 : ℝ) * x 1 * x 3) * hb0_e0 +
        (-((3 / 4 : ℝ) * x 1 * x 3)) * hb0_e1_0 +
        (-((1 / 4 : ℝ) * x 1)) * hb0_e1_3 +
        ((1 / 2 : ℝ) * x 2 * x 3) * hb1_e0 +
        (-((3 / 4 : ℝ) * x 2 * x 3)) * hb1_e1_0 +
        (-((1 / 4 : ℝ) * x 2)) * hb1_e1_3 +
        (-((1 / 2 : ℝ) * x 1 ^ 2) - (1 / 2 : ℝ) * x 2 ^ 2 + (1 / 2 : ℝ)) * hb2_e0 +
        (-((1 / 4 : ℝ) * x 0) + (3 / 4 : ℝ) * x 1 ^ 2 + (3 / 4 : ℝ) * x 2 ^ 2 - (3 / 4 : ℝ)) * hb2_e1_0 +
        ((1 / 4 : ℝ) * x 1) * hb2_e1_1 +
        ((1 / 4 : ℝ) * x 2) * hb2_e1_2 +
        (-((1 / 2 : ℝ) * x 0 * x 3) + x 3) * ht_g0 +
        ((-1 / 2 : ℝ)) * ht_g3 +
        ((3 / 4 : ℝ) * x 0 * x 3 + (1 / 4 : ℝ) * x 3) * ht_h00 +
        ((1 / 4 : ℝ) * x 0 + (3 / 4 : ℝ)) * ht_h03 +
        (-((1 / 2 : ℝ) * b0_g1 * x 2 ^ 2 * x 3) - (1 / 2 : ℝ) * b0_g1 * x 3 ^ 3 +
          (1 / 2 : ℝ) * b0_g1 * x 3 + (1 / 2 : ℝ) * b0_g2 * x 1 * x 2 * x 3 +
          (1 / 2 : ℝ) * b0_g3 * x 1 * x 3 ^ 2 + (1 / 2 : ℝ) * b0_h00 * x 1 * x 3 +
          (1 / 4 : ℝ) * b0_h01 * x 3 + (1 / 2 : ℝ) * b0_h12 * x 2 * x 3 +
          (1 / 2 : ℝ) * b0_h13 * x 3 ^ 2 + (1 / 4 : ℝ) * b0_h13 -
          (1 / 2 : ℝ) * b0_h22 * x 1 * x 3 - (1 / 2 : ℝ) * b0_h33 * x 1 * x 3 +
          (1 / 2 : ℝ) * b1_g1 * x 1 * x 2 * x 3 - (1 / 2 : ℝ) * b1_g2 * x 1 ^ 2 * x 3 -
          (1 / 2 : ℝ) * b1_g2 * x 3 ^ 3 + (1 / 2 : ℝ) * b1_g2 * x 3 +
          (1 / 2 : ℝ) * b1_g3 * x 2 * x 3 ^ 2 + (1 / 2 : ℝ) * b1_h00 * x 2 * x 3 +
          (1 / 4 : ℝ) * b1_h02 * x 3 - (1 / 2 : ℝ) * b1_h11 * x 2 * x 3 +
          (1 / 2 : ℝ) * b1_h12 * x 1 * x 3 + (1 / 2 : ℝ) * b1_h23 * x 3 ^ 2 +
          (1 / 4 : ℝ) * b1_h23 - (1 / 2 : ℝ) * b1_h33 * x 2 * x 3 +
          (1 / 2 : ℝ) * b2_g0 * x 0 - (1 / 2 : ℝ) * b2_g0 +
          (1 / 2 : ℝ) * b2_g1 * x 1 * x 3 ^ 2 + (1 / 2 : ℝ) * b2_g1 * x 1 +
          (1 / 2 : ℝ) * b2_g2 * x 2 * x 3 ^ 2 + (1 / 2 : ℝ) * b2_g2 * x 2 -
          (1 / 2 : ℝ) * b2_g3 * x 1 ^ 2 * x 3 - (1 / 2 : ℝ) * b2_g3 * x 2 ^ 2 * x 3 +
          b2_g3 * x 3 - (3 / 4 : ℝ) * b2_h00 * x 0 + (1 / 2 : ℝ) * b2_h00 * x 3 ^ 2 -
          (1 / 4 : ℝ) * b2_h00 - (3 / 4 : ℝ) * b2_h01 * x 1 - (3 / 4 : ℝ) * b2_h02 * x 2 -
          (1 / 2 : ℝ) * b2_h03 * x 3 - (1 / 2 : ℝ) * b2_h11 * x 3 ^ 2 -
          (1 / 4 : ℝ) * b2_h11 + (1 / 2 : ℝ) * b2_h13 * x 1 * x 3 -
          (1 / 2 : ℝ) * b2_h22 * x 3 ^ 2 - (1 / 4 : ℝ) * b2_h22 +
          (1 / 2 : ℝ) * b2_h23 * x 2 * x 3) * hr2
  · intro i
    fin_cases i
    · simp only [fin3_mk_zero, fin3_succ_zero, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hdt2_0, hb0v, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      linear_combination
        (-((1 / 2 : ℝ) * x 1 ^ 2)) * hb0_e0 +
        (-((1 / 4 : ℝ) * x 0) + (1 / 4 : ℝ) * x 1 ^ 2 - (1 / 2 : ℝ)) * hb0_e1_0 +
        ((1 / 4 : ℝ) * x 2) * hb0_e1_2 +
        ((1 / 4 : ℝ) * x 3) * hb0_e1_3 +
        (-((1 / 2 : ℝ) * x 1 * x 2)) * hb1_e0 +
        ((1 / 4 : ℝ) * x 1 * x 2) * hb1_e1_0 +
        (-((1 / 4 : ℝ) * x 2)) * hb1_e1_1 +
        (-((1 / 2 : ℝ) * x 1 * x 3)) * hb2_e0 +
        ((1 / 4 : ℝ) * x 1 * x 3) * hb2_e1_0 +
        (-((1 / 4 : ℝ) * x 3)) * hb2_e1_1 +
        ((1 / 2 : ℝ) * x 0 * x 1) * ht_g0 +
        ((1 / 2 : ℝ)) * ht_g1 +
        (-((1 / 4 : ℝ) * x 0 * x 1) - (1 / 4 : ℝ) * x 1) * ht_h00 +
        ((1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ)) * ht_h01 +
        ((1 / 4 : ℝ) * b0_g0 + (1 / 2 : ℝ) * b0_g1 * x 1 * x 2 ^ 2 +
          (1 / 2 : ℝ) * b0_g1 * x 1 * x 3 ^ 2 - (1 / 2 : ℝ) * b0_g1 * x 1 -
          (1 / 2 : ℝ) * b0_g2 * x 1 ^ 2 * x 2 - (1 / 2 : ℝ) * b0_g3 * x 1 ^ 2 * x 3 -
          (1 / 2 : ℝ) * b0_h00 * x 1 ^ 2 + (1 / 4 : ℝ) * b0_h00 +
          (1 / 4 : ℝ) * b0_h01 * x 1 - (1 / 2 : ℝ) * b0_h12 * x 1 * x 2 -
          (1 / 2 : ℝ) * b0_h13 * x 1 * x 3 + (1 / 2 : ℝ) * b0_h22 * x 1 ^ 2 -
          (1 / 4 : ℝ) * b0_h22 + (1 / 2 : ℝ) * b0_h33 * x 1 ^ 2 - (1 / 4 : ℝ) * b0_h33 -
          (1 / 2 : ℝ) * b1_g1 * x 1 ^ 2 * x 2 + (1 / 2 : ℝ) * b1_g2 * x 1 ^ 3 +
          (1 / 2 : ℝ) * b1_g2 * x 1 * x 3 ^ 2 - (1 / 2 : ℝ) * b1_g2 * x 1 -
          (1 / 2 : ℝ) * b1_g3 * x 1 * x 2 * x 3 - (1 / 2 : ℝ) * b1_h00 * x 1 * x 2 +
          (1 / 4 : ℝ) * b1_h02 * x 1 + (1 / 2 : ℝ) * b1_h11 * x 1 * x 2 -
          (1 / 2 : ℝ) * b1_h12 * x 1 ^ 2 + (1 / 4 : ℝ) * b1_h12 -
          (1 / 2 : ℝ) * b1_h23 * x 1 * x 3 + (1 / 2 : ℝ) * b1_h33 * x 1 * x 2 -
          (1 / 2 : ℝ) * b2_g1 * x 1 ^ 2 * x 3 - (1 / 2 : ℝ) * b2_g2 * x 1 * x 2 * x 3 +
          (1 / 2 : ℝ) * b2_g3 * x 1 ^ 3 + (1 / 2 : ℝ) * b2_g3 * x 1 * x 2 ^ 2 -
          (1 / 2 : ℝ) * b2_g3 * x 1 - (1 / 2 : ℝ) * b2_h00 * x 1 * x 3 +
          (1 / 4 : ℝ) * b2_h03 * x 1 + (1 / 2 : ℝ) * b2_h11 * x 1 * x 3 -
          (1 / 2 : ℝ) * b2_h13 * x 1 ^ 2 + (1 / 4 : ℝ) * b2_h13 +
          (1 / 2 : ℝ) * b2_h22 * x 1 * x 3 - (1 / 2 : ℝ) * b2_h23 * x 1 * x 2) * hr2
    · simp only [fin3_mk_one, fin3_succ_one, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hdt2_1, hb1v, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      linear_combination
        (-((1 / 2 : ℝ) * x 1 * x 2)) * hb0_e0 +
        ((1 / 4 : ℝ) * x 1 * x 2) * hb0_e1_0 +
        (-((1 / 4 : ℝ) * x 1)) * hb0_e1_2 +
        (-((1 / 2 : ℝ) * x 2 ^ 2)) * hb1_e0 +
        (-((1 / 4 : ℝ) * x 0) + (1 / 4 : ℝ) * x 2 ^ 2 - (1 / 2 : ℝ)) * hb1_e1_0 +
        ((1 / 4 : ℝ) * x 1) * hb1_e1_1 +
        ((1 / 4 : ℝ) * x 3) * hb1_e1_3 +
        (-((1 / 2 : ℝ) * x 2 * x 3)) * hb2_e0 +
        ((1 / 4 : ℝ) * x 2 * x 3) * hb2_e1_0 +
        (-((1 / 4 : ℝ) * x 3)) * hb2_e1_2 +
        ((1 / 2 : ℝ) * x 0 * x 2) * ht_g0 +
        ((1 / 2 : ℝ)) * ht_g2 +
        (-((1 / 4 : ℝ) * x 0 * x 2) - (1 / 4 : ℝ) * x 2) * ht_h00 +
        ((1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ)) * ht_h02 +
        ((1 / 2 : ℝ) * b0_g1 * x 2 ^ 3 + (1 / 2 : ℝ) * b0_g1 * x 2 * x 3 ^ 2 -
          (1 / 2 : ℝ) * b0_g1 * x 2 - (1 / 2 : ℝ) * b0_g2 * x 1 * x 2 ^ 2 -
          (1 / 2 : ℝ) * b0_g3 * x 1 * x 2 * x 3 - (1 / 2 : ℝ) * b0_h00 * x 1 * x 2 +
          (1 / 4 : ℝ) * b0_h01 * x 2 - (1 / 2 : ℝ) * b0_h12 * x 2 ^ 2 +
          (1 / 4 : ℝ) * b0_h12 - (1 / 2 : ℝ) * b0_h13 * x 2 * x 3 +
          (1 / 2 : ℝ) * b0_h22 * x 1 * x 2 + (1 / 2 : ℝ) * b0_h33 * x 1 * x 2 +
          (1 / 4 : ℝ) * b1_g0 - (1 / 2 : ℝ) * b1_g1 * x 1 * x 2 ^ 2 +
          (1 / 2 : ℝ) * b1_g2 * x 1 ^ 2 * x 2 + (1 / 2 : ℝ) * b1_g2 * x 2 * x 3 ^ 2 -
          (1 / 2 : ℝ) * b1_g2 * x 2 - (1 / 2 : ℝ) * b1_g3 * x 2 ^ 2 * x 3 -
          (1 / 2 : ℝ) * b1_h00 * x 2 ^ 2 + (1 / 4 : ℝ) * b1_h00 +
          (1 / 4 : ℝ) * b1_h02 * x 2 + (1 / 2 : ℝ) * b1_h11 * x 2 ^ 2 -
          (1 / 4 : ℝ) * b1_h11 - (1 / 2 : ℝ) * b1_h12 * x 1 * x 2 -
          (1 / 2 : ℝ) * b1_h23 * x 2 * x 3 + (1 / 2 : ℝ) * b1_h33 * x 2 ^ 2 -
          (1 / 4 : ℝ) * b1_h33 - (1 / 2 : ℝ) * b2_g1 * x 1 * x 2 * x 3 -
          (1 / 2 : ℝ) * b2_g2 * x 2 ^ 2 * x 3 + (1 / 2 : ℝ) * b2_g3 * x 1 ^ 2 * x 2 +
          (1 / 2 : ℝ) * b2_g3 * x 2 ^ 3 - (1 / 2 : ℝ) * b2_g3 * x 2 -
          (1 / 2 : ℝ) * b2_h00 * x 2 * x 3 + (1 / 4 : ℝ) * b2_h03 * x 2 +
          (1 / 2 : ℝ) * b2_h11 * x 2 * x 3 - (1 / 2 : ℝ) * b2_h13 * x 1 * x 2 +
          (1 / 2 : ℝ) * b2_h22 * x 2 * x 3 - (1 / 2 : ℝ) * b2_h23 * x 2 ^ 2 +
          (1 / 4 : ℝ) * b2_h23) * hr2
    · simp only [fin3_mk_two, fin3_succ_two, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hdt2_2, hb2v, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
        hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
      linear_combination
        (-((1 / 2 : ℝ) * x 1 * x 3)) * hb0_e0 +
        ((1 / 4 : ℝ) * x 1 * x 3) * hb0_e1_0 +
        (-((1 / 4 : ℝ) * x 1)) * hb0_e1_3 +
        (-((1 / 2 : ℝ) * x 2 * x 3)) * hb1_e0 +
        ((1 / 4 : ℝ) * x 2 * x 3) * hb1_e1_0 +
        (-((1 / 4 : ℝ) * x 2)) * hb1_e1_3 +
        ((1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 - (1 / 2 : ℝ)) * hb2_e0 +
        (-((1 / 4 : ℝ) * x 0) - (1 / 4 : ℝ) * x 1 ^ 2 - (1 / 4 : ℝ) * x 2 ^ 2 - (1 / 4 : ℝ)) * hb2_e1_0 +
        ((1 / 4 : ℝ) * x 1) * hb2_e1_1 +
        ((1 / 4 : ℝ) * x 2) * hb2_e1_2 +
        ((1 / 2 : ℝ) * x 0 * x 3) * ht_g0 +
        ((1 / 2 : ℝ)) * ht_g3 +
        (-((1 / 4 : ℝ) * x 0 * x 3) - (1 / 4 : ℝ) * x 3) * ht_h00 +
        ((1 / 4 : ℝ) * x 0 + (1 / 4 : ℝ)) * ht_h03 +
        ((1 / 2 : ℝ) * b0_g1 * x 2 ^ 2 * x 3 + (1 / 2 : ℝ) * b0_g1 * x 3 ^ 3 -
          (1 / 2 : ℝ) * b0_g1 * x 3 - (1 / 2 : ℝ) * b0_g2 * x 1 * x 2 * x 3 -
          (1 / 2 : ℝ) * b0_g3 * x 1 * x 3 ^ 2 - (1 / 2 : ℝ) * b0_h00 * x 1 * x 3 +
          (1 / 4 : ℝ) * b0_h01 * x 3 - (1 / 2 : ℝ) * b0_h12 * x 2 * x 3 -
          (1 / 2 : ℝ) * b0_h13 * x 3 ^ 2 + (1 / 4 : ℝ) * b0_h13 +
          (1 / 2 : ℝ) * b0_h22 * x 1 * x 3 + (1 / 2 : ℝ) * b0_h33 * x 1 * x 3 -
          (1 / 2 : ℝ) * b1_g1 * x 1 * x 2 * x 3 + (1 / 2 : ℝ) * b1_g2 * x 1 ^ 2 * x 3 +
          (1 / 2 : ℝ) * b1_g2 * x 3 ^ 3 - (1 / 2 : ℝ) * b1_g2 * x 3 -
          (1 / 2 : ℝ) * b1_g3 * x 2 * x 3 ^ 2 - (1 / 2 : ℝ) * b1_h00 * x 2 * x 3 +
          (1 / 4 : ℝ) * b1_h02 * x 3 + (1 / 2 : ℝ) * b1_h11 * x 2 * x 3 -
          (1 / 2 : ℝ) * b1_h12 * x 1 * x 3 - (1 / 2 : ℝ) * b1_h23 * x 3 ^ 2 +
          (1 / 4 : ℝ) * b1_h23 + (1 / 2 : ℝ) * b1_h33 * x 2 * x 3 -
          (1 / 2 : ℝ) * b2_g0 * x 0 + (1 / 2 : ℝ) * b2_g0 -
          (1 / 2 : ℝ) * b2_g1 * x 1 * x 3 ^ 2 - (1 / 2 : ℝ) * b2_g1 * x 1 -
          (1 / 2 : ℝ) * b2_g2 * x 2 * x 3 ^ 2 - (1 / 2 : ℝ) * b2_g2 * x 2 +
          (1 / 2 : ℝ) * b2_g3 * x 1 ^ 2 * x 3 + (1 / 2 : ℝ) * b2_g3 * x 2 ^ 2 * x 3 -
          b2_g3 * x 3 + (1 / 4 : ℝ) * b2_h00 * x 0 - (1 / 2 : ℝ) * b2_h00 * x 3 ^ 2 +
          (1 / 4 : ℝ) * b2_h00 + (1 / 4 : ℝ) * b2_h01 * x 1 + (1 / 4 : ℝ) * b2_h02 * x 2 +
          (1 / 2 : ℝ) * b2_h03 * x 3 + (1 / 2 : ℝ) * b2_h11 * x 3 ^ 2 -
          (1 / 4 : ℝ) * b2_h11 - (1 / 2 : ℝ) * b2_h13 * x 1 * x 3 +
          (1 / 2 : ℝ) * b2_h22 * x 3 ^ 2 - (1 / 4 : ℝ) * b2_h22 -
          (1 / 2 : ℝ) * b2_h23 * x 2 * x 3) * hr2
  · rw [hpDiv_eq]
    simp only [Fin.sum_univ_three, bilinearEval, Fin.sum_univ_four, hIn_vec, hOut_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hPb0, hPb1, hPb2, hPdtb0, hPdtb1, hPdtb2,
      Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    linear_combination
      ((3 / 2 : ℝ) * x 1) * hb0_e0 +
      (-((1 / 2 : ℝ) * x 0 * x 1) - x 1) * hb0_e1_0 +
      ((1 / 2 : ℝ)) * hb0_e1_1 +
      ((3 / 2 : ℝ) * x 2) * hb1_e0 +
      (-((1 / 2 : ℝ) * x 0 * x 2) - x 2) * hb1_e1_0 +
      ((1 / 2 : ℝ)) * hb1_e1_2 +
      ((3 / 2 : ℝ) * x 3) * hb2_e0 +
      (-((1 / 2 : ℝ) * x 0 * x 3) - x 3) * hb2_e1_0 +
      ((1 / 2 : ℝ)) * hb2_e1_3 +
      (-(x 0) + (1 : ℝ)) * ht_g0 +
      ((1 / 2 : ℝ) * x 0 ^ 2 + x 0 + (1 : ℝ)) * ht_h00 +
      ((-1 / 2 : ℝ)) * ht_h11 +
      ((-1 / 2 : ℝ)) * ht_h22 +
      ((-1 / 2 : ℝ)) * ht_h33 +
      (-((1 / 2 : ℝ) * b0_g1 * x 2 ^ 2) - (1 / 2 : ℝ) * b0_g1 * x 3 ^ 2 +
        (1 / 2 : ℝ) * b0_g2 * x 1 * x 2 + (1 / 2 : ℝ) * b0_g3 * x 1 * x 3 +
        (1 / 2 : ℝ) * b0_h00 * x 1 + (1 / 2 : ℝ) * b0_h12 * x 2 +
        (1 / 2 : ℝ) * b0_h13 * x 3 - (1 / 2 : ℝ) * b0_h22 * x 1 -
        (1 / 2 : ℝ) * b0_h33 * x 1 + (1 / 2 : ℝ) * b1_g1 * x 1 * x 2 -
        (1 / 2 : ℝ) * b1_g2 * x 1 ^ 2 - (1 / 2 : ℝ) * b1_g2 * x 3 ^ 2 +
        (1 / 2 : ℝ) * b1_g3 * x 2 * x 3 + (1 / 2 : ℝ) * b1_h00 * x 2 -
        (1 / 2 : ℝ) * b1_h11 * x 2 + (1 / 2 : ℝ) * b1_h12 * x 1 +
        (1 / 2 : ℝ) * b1_h23 * x 3 - (1 / 2 : ℝ) * b1_h33 * x 2 +
        (1 / 2 : ℝ) * b2_g1 * x 1 * x 3 + (1 / 2 : ℝ) * b2_g2 * x 2 * x 3 -
        (1 / 2 : ℝ) * b2_g3 * x 1 ^ 2 - (1 / 2 : ℝ) * b2_g3 * x 2 ^ 2 +
        (1 / 2 : ℝ) * b2_h00 * x 3 - (1 / 2 : ℝ) * b2_h11 * x 3 +
        (1 / 2 : ℝ) * b2_h13 * x 1 - (1 / 2 : ℝ) * b2_h22 * x 3 +
        (1 / 2 : ℝ) * b2_h23 * x 2) * hr2
  · rw [hpDiv_eq]
    simp only [Fin.sum_univ_three, bilinearEval, Fin.sum_univ_four, hPv_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      fin3_succ_zero, fin3_succ_one, fin3_succ_two,
      hPb0, hPb1, hPb2, hPdtb0, hPdtb1, hPdtb2,
      Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hR00, hR01, hR02, hR03, hR10, hR11, hR12, hR13,
      hR20, hR21, hR22, hR23, hR30, hR31, hR32, hR33]
    linear_combination
      (-((3 / 2 : ℝ) * x 1)) * hb0_e0 +
      ((1 / 2 : ℝ) * x 0 * x 1) * hb0_e1_0 +
      ((-1 / 2 : ℝ)) * hb0_e1_1 +
      (-((3 / 2 : ℝ) * x 2)) * hb1_e0 +
      ((1 / 2 : ℝ) * x 0 * x 2) * hb1_e1_0 +
      ((-1 / 2 : ℝ)) * hb1_e1_2 +
      (-((3 / 2 : ℝ) * x 3)) * hb2_e0 +
      ((1 / 2 : ℝ) * x 0 * x 3) * hb2_e1_0 +
      ((-1 / 2 : ℝ)) * hb2_e1_3 +
      (x 0) * ht_g0 +
      (-((1 / 2 : ℝ) * x 0 ^ 2)) * ht_h00 +
      ((1 / 2 : ℝ)) * ht_h11 +
      ((1 / 2 : ℝ)) * ht_h22 +
      ((1 / 2 : ℝ)) * ht_h33 +
      ((1 / 2 : ℝ) * b0_g1 * x 1 ^ 2 * x 2 ^ 2 + (1 / 2 : ℝ) * b0_g1 * x 1 ^ 2 * x 3 ^ 2 -
        b0_g1 * x 1 ^ 2 + (1 / 2 : ℝ) * b0_g1 * x 2 ^ 4 + b0_g1 * x 2 ^ 2 * x 3 ^ 2 -
        b0_g1 * x 2 ^ 2 + (1 / 2 : ℝ) * b0_g1 * x 3 ^ 4 - b0_g1 * x 3 ^ 2 + b0_g1 -
        (1 / 2 : ℝ) * b0_g2 * x 1 ^ 3 * x 2 - (1 / 2 : ℝ) * b0_g2 * x 1 * x 2 ^ 3 -
        (1 / 2 : ℝ) * b0_g2 * x 1 * x 2 * x 3 ^ 2 -
        (1 / 2 : ℝ) * b0_g3 * x 1 ^ 3 * x 3 -
        (1 / 2 : ℝ) * b0_g3 * x 1 * x 2 ^ 2 * x 3 -
        (1 / 2 : ℝ) * b0_g3 * x 1 * x 3 ^ 3 - (1 / 2 : ℝ) * b0_h00 * x 1 ^ 3 -
        (1 / 2 : ℝ) * b0_h00 * x 1 * x 2 ^ 2 - (1 / 2 : ℝ) * b0_h00 * x 1 * x 3 ^ 2 +
        (1 / 2 : ℝ) * b0_h00 * x 1 + (1 / 2 : ℝ) * b0_h01 * x 1 ^ 2 +
        (1 / 2 : ℝ) * b0_h02 * x 1 * x 2 + (1 / 2 : ℝ) * b0_h03 * x 1 * x 3 -
        (1 / 2 : ℝ) * b0_h12 * x 1 ^ 2 * x 2 - (1 / 2 : ℝ) * b0_h12 * x 2 ^ 3 -
        (1 / 2 : ℝ) * b0_h12 * x 2 * x 3 ^ 2 + (1 / 2 : ℝ) * b0_h12 * x 2 -
        (1 / 2 : ℝ) * b0_h13 * x 1 ^ 2 * x 3 - (1 / 2 : ℝ) * b0_h13 * x 2 ^ 2 * x 3 -
        (1 / 2 : ℝ) * b0_h13 * x 3 ^ 3 + (1 / 2 : ℝ) * b0_h13 * x 3 +
        (1 / 2 : ℝ) * b0_h22 * x 1 ^ 3 + (1 / 2 : ℝ) * b0_h22 * x 1 * x 2 ^ 2 +
        (1 / 2 : ℝ) * b0_h22 * x 1 * x 3 ^ 2 - (1 / 2 : ℝ) * b0_h22 * x 1 +
        (1 / 2 : ℝ) * b0_h33 * x 1 ^ 3 + (1 / 2 : ℝ) * b0_h33 * x 1 * x 2 ^ 2 +
        (1 / 2 : ℝ) * b0_h33 * x 1 * x 3 ^ 2 - (1 / 2 : ℝ) * b0_h33 * x 1 -
        (1 / 2 : ℝ) * b1_g1 * x 1 ^ 3 * x 2 - (1 / 2 : ℝ) * b1_g1 * x 1 * x 2 ^ 3 -
        (1 / 2 : ℝ) * b1_g1 * x 1 * x 2 * x 3 ^ 2 + (1 / 2 : ℝ) * b1_g2 * x 1 ^ 4 +
        (1 / 2 : ℝ) * b1_g2 * x 1 ^ 2 * x 2 ^ 2 + b1_g2 * x 1 ^ 2 * x 3 ^ 2 -
        b1_g2 * x 1 ^ 2 + (1 / 2 : ℝ) * b1_g2 * x 2 ^ 2 * x 3 ^ 2 - b1_g2 * x 2 ^ 2 +
        (1 / 2 : ℝ) * b1_g2 * x 3 ^ 4 - b1_g2 * x 3 ^ 2 + b1_g2 -
        (1 / 2 : ℝ) * b1_g3 * x 1 ^ 2 * x 2 * x 3 -
        (1 / 2 : ℝ) * b1_g3 * x 2 ^ 3 * x 3 - (1 / 2 : ℝ) * b1_g3 * x 2 * x 3 ^ 3 -
        (1 / 2 : ℝ) * b1_h00 * x 1 ^ 2 * x 2 - (1 / 2 : ℝ) * b1_h00 * x 2 ^ 3 -
        (1 / 2 : ℝ) * b1_h00 * x 2 * x 3 ^ 2 + (1 / 2 : ℝ) * b1_h00 * x 2 +
        (1 / 2 : ℝ) * b1_h01 * x 1 * x 2 + (1 / 2 : ℝ) * b1_h02 * x 2 ^ 2 +
        (1 / 2 : ℝ) * b1_h03 * x 2 * x 3 + (1 / 2 : ℝ) * b1_h11 * x 1 ^ 2 * x 2 +
        (1 / 2 : ℝ) * b1_h11 * x 2 ^ 3 + (1 / 2 : ℝ) * b1_h11 * x 2 * x 3 ^ 2 -
        (1 / 2 : ℝ) * b1_h11 * x 2 - (1 / 2 : ℝ) * b1_h12 * x 1 ^ 3 -
        (1 / 2 : ℝ) * b1_h12 * x 1 * x 2 ^ 2 - (1 / 2 : ℝ) * b1_h12 * x 1 * x 3 ^ 2 +
        (1 / 2 : ℝ) * b1_h12 * x 1 - (1 / 2 : ℝ) * b1_h23 * x 1 ^ 2 * x 3 -
        (1 / 2 : ℝ) * b1_h23 * x 2 ^ 2 * x 3 - (1 / 2 : ℝ) * b1_h23 * x 3 ^ 3 +
        (1 / 2 : ℝ) * b1_h23 * x 3 + (1 / 2 : ℝ) * b1_h33 * x 1 ^ 2 * x 2 +
        (1 / 2 : ℝ) * b1_h33 * x 2 ^ 3 + (1 / 2 : ℝ) * b1_h33 * x 2 * x 3 ^ 2 -
        (1 / 2 : ℝ) * b1_h33 * x 2 - (1 / 2 : ℝ) * b2_g1 * x 1 ^ 3 * x 3 -
        (1 / 2 : ℝ) * b2_g1 * x 1 * x 2 ^ 2 * x 3 -
        (1 / 2 : ℝ) * b2_g1 * x 1 * x 3 ^ 3 -
        (1 / 2 : ℝ) * b2_g2 * x 1 ^ 2 * x 2 * x 3 -
        (1 / 2 : ℝ) * b2_g2 * x 2 ^ 3 * x 3 - (1 / 2 : ℝ) * b2_g2 * x 2 * x 3 ^ 3 +
        (1 / 2 : ℝ) * b2_g3 * x 1 ^ 4 + b2_g3 * x 1 ^ 2 * x 2 ^ 2 +
        (1 / 2 : ℝ) * b2_g3 * x 1 ^ 2 * x 3 ^ 2 - b2_g3 * x 1 ^ 2 +
        (1 / 2 : ℝ) * b2_g3 * x 2 ^ 4 + (1 / 2 : ℝ) * b2_g3 * x 2 ^ 2 * x 3 ^ 2 -
        b2_g3 * x 2 ^ 2 - b2_g3 * x 3 ^ 2 + b2_g3 -
        (1 / 2 : ℝ) * b2_h00 * x 1 ^ 2 * x 3 - (1 / 2 : ℝ) * b2_h00 * x 2 ^ 2 * x 3 -
        (1 / 2 : ℝ) * b2_h00 * x 3 ^ 3 + (1 / 2 : ℝ) * b2_h00 * x 3 +
        (1 / 2 : ℝ) * b2_h01 * x 1 * x 3 + (1 / 2 : ℝ) * b2_h02 * x 2 * x 3 +
        (1 / 2 : ℝ) * b2_h03 * x 3 ^ 2 + (1 / 2 : ℝ) * b2_h11 * x 1 ^ 2 * x 3 +
        (1 / 2 : ℝ) * b2_h11 * x 2 ^ 2 * x 3 + (1 / 2 : ℝ) * b2_h11 * x 3 ^ 3 -
        (1 / 2 : ℝ) * b2_h11 * x 3 - (1 / 2 : ℝ) * b2_h13 * x 1 ^ 3 -
        (1 / 2 : ℝ) * b2_h13 * x 1 * x 2 ^ 2 - (1 / 2 : ℝ) * b2_h13 * x 1 * x 3 ^ 2 +
        (1 / 2 : ℝ) * b2_h13 * x 1 + (1 / 2 : ℝ) * b2_h22 * x 1 ^ 2 * x 3 +
        (1 / 2 : ℝ) * b2_h22 * x 2 ^ 2 * x 3 + (1 / 2 : ℝ) * b2_h22 * x 3 ^ 3 -
        (1 / 2 : ℝ) * b2_h22 * x 3 - (1 / 2 : ℝ) * b2_h23 * x 1 ^ 2 * x 2 -
        (1 / 2 : ℝ) * b2_h23 * x 2 ^ 3 - (1 / 2 : ℝ) * b2_h23 * x 2 * x 3 ^ 2 +
        (1 / 2 : ℝ) * b2_h23 * x 2) * hr2

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem sectorGamma_ricci_interior_unit {G : Fin 3 → Fin 3 → Spacetime4 → ℝ}
    (hGC2 : ∀ i j : Fin 3, ContDiffOn ℝ 2 (G i j) SelfSimilarDoubleCone)
    (hGSymm : ∀ y ∈ SelfSimilarDoubleCone, ∀ i j : Fin 3, G i j y = G j i y)
    (hGHom : ∀ i j : Fin 3, IsZeroHomogOnCone (G i j))
    (hGTan : ∀ y ∈ SpatialNonzero, ∀ j : Fin 3, y 1 * G 0 j y + y 2 * G 1 j y + y 3 * G 2 j y = 0)
    (hGTr : ∀ y ∈ SpatialNonzero, G 0 0 y + G 1 1 y + G 2 2 y = 0)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) (hr2_one : spatialRadiusSq x = 1) :
    let R := linearizedRicciWithin SelfSimilarDoubleCone (sectorGamma G) x
    (bilinearEval R (incomingNullGen x) (incomingNullGen x) = 0) ∧
    (bilinearEval R (outgoingNullGen x) (outgoingNullGen x) = 0) ∧
    (∀ i : Fin 3, bilinearEval R (outgoingNullGen x) (sphereProjVec i x) =
      (1 / 2 : ℝ) * (1 - x 0) * ∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (G k i)) x) ∧
    (∀ i : Fin 3, bilinearEval R (incomingNullGen x) (sphereProjVec i x) =
      (1 / 2 : ℝ) * (1 + x 0) * ∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (G k i)) x) ∧
    (bilinearEval R (incomingNullGen x) (outgoingNullGen x) = 0) ∧
    ((∑ k : Fin 3, bilinearEval R (sphereProjVec k x) (sphereProjVec k x)) =
      ∑ j : Fin 3, ∑ k : Fin 3,
        partialDerivWithin SelfSimilarDoubleCone
          (partialDerivWithin SelfSimilarDoubleCone (G k j) k.succ) j.succ x) := by
  intro R
  have hr_x : spatialRadius x = 1 := by simp [spatialRadius, hr2_one]
  have hr2 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 1 = 0 := by
    unfold spatialRadiusSq at hr2_one; linarith
  let JG : Fin 3 → Fin 3 → Jet2Val := fun i j => Jet2Val.ofScalarSymm (G i j) x
  have hJG : ∀ i j : Fin 3, HasJet2At x (G i j) (JG i j) := fun i j =>
    HasJet2At.of_c2_symm ((hGC2 i j).contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx))
  have hJG_symm : ∀ i j : Fin 3,
      (JG i j).v = (JG j i).v ∧
      (∀ α : Fin 4, (JG i j).g α = (JG j i).g α) ∧
      (∀ α β : Fin 4, (JG i j).h α β = (JG j i).h α β) := by
    intro i j
    have hev : G j i =ᶠ[𝓝 x] G i j := by
      filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
      exact (hGSymm y (selfSimilarDoubleConeInterior_subset hy) i j).symm
    have h2 : HasJet2At x (G j i) (JG i j) := (hJG i j).congr_nhds hev
    exact ⟨h2.val.symm.trans (hJG j i).val,
      fun α => (h2.d1 α).symm.trans ((hJG j i).d1 α),
      fun α β => (h2.d2 α β).symm.trans ((hJG j i).d2 α β)⟩
  have sym_g : ∀ i j : Fin 3, ∀ α : Fin 4, (JG i j).g α = (JG j i).g α :=
    fun i j α => (hJG_symm i j).2.1 α
  have sym_h : ∀ i j : Fin 3, ∀ α β : Fin 4, (JG i j).h α β = (JG j i).h α β :=
    fun i j α β => (hJG_symm i j).2.2 α β
  have hJG_hcomm : ∀ i j : Fin 3, ∀ α β : Fin 4, (JG i j).h α β = (JG i j).h β α := by
    intro i j α β
    fin_cases α <;> fin_cases β <;> rfl
  let JTr : Jet2Val := ((JG 0 0).add (JG 1 1)).add (JG 2 2)
  have hJTr : HasJet2At x (fun y => (G 0 0 y + G 1 1 y) + G 2 2 y) JTr :=
    ((hJG 0 0).add (hJG 1 1)).add (hJG 2 2)
  have hTr_ev : (fun y => (G 0 0 y + G 1 1 y) + G 2 2 y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_spatialNonzero.mem_nhds hx.1] with y hy
    simpa [add_assoc] using hGTr y hy
  rcases hJTr.eq_zero_of_eventually_zero hTr_ev with ⟨_, hTr_g, hTr_h⟩
  let JT : Fin 3 → Jet2Val := fun j =>
    (((Jet2Val.coord x 1).mul (JG 0 j)).add ((Jet2Val.coord x 2).mul (JG 1 j))).add
      ((Jet2Val.coord x 3).mul (JG 2 j))
  have hJT_z : ∀ j : Fin 3,
      (∀ α : Fin 4, (JT j).g α = 0) ∧ (∀ α β : Fin 4, (JT j).h α β = 0) := by
    intro j
    have hJTj : HasJet2At x (fun y => (y 1 * G 0 j y + y 2 * G 1 j y) + y 3 * G 2 j y) (JT j) :=
      (((HasJet2At.coord x 1).mul (hJG 0 j)).add ((HasJet2At.coord x 2).mul (hJG 1 j))).add
        ((HasJet2At.coord x 3).mul (hJG 2 j))
    have hev : (fun y => (y 1 * G 0 j y + y 2 * G 1 j y) + y 3 * G 2 j y) =ᶠ[𝓝 x]
        fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_spatialNonzero.mem_nhds hx.1] with y hy
      simpa [add_assoc] using hGTan y hy j
    rcases hJTj.eq_zero_of_eventually_zero hev with ⟨_, hg, hh⟩
    exact ⟨hg, hh⟩
  let box : Fin 3 → Fin 3 → ℝ := fun i j =>
    -(JG i j).h 0 0 + (JG i j).h 1 1 + (JG i j).h 2 2 + (JG i j).h 3 3
  let D : Fin 3 → ℝ := fun i => (JG 0 i).g 1 + (JG 1 i).g 2 + (JG 2 i).g 3
  let dD : Fin 3 → Fin 4 → ℝ := fun i α =>
    (JG 0 i).h 1 α + (JG 1 i).h 2 α + (JG 2 i).h 3 α
  let box00 := box 0 0; let box01 := box 0 1; let box02 := box 0 2
  let box11 := box 1 1; let box12 := box 1 2; let box22 := box 2 2
  let D0 := D 0; let D1 := D 1; let D2 := D 2
  let dD0_0 := dD 0 0; let dD0_1 := dD 0 1; let dD0_2 := dD 0 2; let dD0_3 := dD 0 3
  let dD1_0 := dD 1 0; let dD1_1 := dD 1 1; let dD1_2 := dD 1 2; let dD1_3 := dD 1 3
  let dD2_0 := dD 2 0; let dD2_1 := dD 2 1; let dD2_2 := dD 2 2; let dD2_3 := dD 2 3
  have hBox_symm10 : box 1 0 = box01 := by
    dsimp [box01, box]; rw [(hJG_symm 1 0).2.2 0 0, (hJG_symm 1 0).2.2 1 1,
      (hJG_symm 1 0).2.2 2 2, (hJG_symm 1 0).2.2 3 3]
  have hBox_symm20 : box 2 0 = box02 := by
    dsimp [box02, box]; rw [(hJG_symm 2 0).2.2 0 0, (hJG_symm 2 0).2.2 1 1,
      (hJG_symm 2 0).2.2 2 2, (hJG_symm 2 0).2.2 3 3]
  have hBox_symm21 : box 2 1 = box12 := by
    dsimp [box12, box]; rw [(hJG_symm 2 1).2.2 0 0, (hJG_symm 2 1).2.2 1 1,
      (hJG_symm 2 1).2.2 2 2, (hJG_symm 2 1).2.2 3 3]
  have hBoxTr : box00 + box11 + box22 = 0 := by
    have h0 := hTr_h 0 0; have h1 := hTr_h 1 1; have h2 := hTr_h 2 2; have h3 := hTr_h 3 3
    dsimp [JTr, Jet2Val.add] at h0 h1 h2 h3
    dsimp [box00, box11, box22, box]
    linarith
  have hG3_0 : x 1 * dD0_0 + x 2 * dD1_0 + x 3 * dD2_0 = 0 := by
    have t0 := (hJT_z 0).2 1 0; have t1 := (hJT_z 1).2 2 0; have t2 := (hJT_z 2).2 3 0
    have tr0 := hTr_g 0
    dsimp [JT, JTr, Jet2Val.coord, Jet2Val.add, Jet2Val.mul] at t0 t1 t2 tr0
    dsimp [dD0_0, dD1_0, dD2_0, dD]
    simp only [sym_h 1 0, sym_h 2 0, sym_h 2 1] at t0 t1 t2 tr0 ⊢
    dsimp [JG, Jet2Val.ofScalarSymm, symmHessTable,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three] at t0 t1 t2 tr0 ⊢
    linarith
  have hG3_step : ∀ m : Fin 3,
      D m + x 1 * dD 0 m.succ + x 2 * dD 1 m.succ + x 3 * dD 2 m.succ = 0 := by
    intro m
    have t0 := (hJT_z 0).2 1 m.succ; have t1 := (hJT_z 1).2 2 m.succ; have t2 := (hJT_z 2).2 3 m.succ
    have trm := hTr_g m.succ
    dsimp [JT, JTr, Jet2Val.coord, Jet2Val.add, Jet2Val.mul] at t0 t1 t2 trm
    fin_cases m <;>
      (try simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
        fin3_succ_zero, fin3_succ_one, fin3_succ_two,
        fin4Select_one, fin4Select_two, fin4Select_three,
        Fin.isValue] at t0 t1 t2 trm ⊢
       dsimp [D, dD]
       simp only [sym_g 1 0, sym_g 2 0, sym_g 2 1, sym_h 1 0, sym_h 2 0, sym_h 2 1] at t0 t1 t2 trm ⊢
       dsimp [JG, Jet2Val.ofScalarSymm, symmHessTable,
         fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three] at t0 t1 t2 trm ⊢
       linarith)
  have hG3_1 : D0 + x 1 * dD0_1 + x 2 * dD1_1 + x 3 * dD2_1 = 0 := hG3_step 0
  have hG3_2 : D1 + x 1 * dD0_2 + x 2 * dD1_2 + x 3 * dD2_2 = 0 := hG3_step 1
  have hG3_3 : D2 + x 1 * dD0_3 + x 2 * dD1_3 + x 3 * dD2_3 = 0 := hG3_step 2
  have hG4_step : ∀ j : Fin 3,
      2 * D j + x 1 * box 0 j + x 2 * box 1 j + x 3 * box 2 j = 0 := by
    intro j
    have t0 := (hJT_z j).2 0 0; have t1 := (hJT_z j).2 1 1
    have t2 := (hJT_z j).2 2 2; have t3 := (hJT_z j).2 3 3
    dsimp [JT, Jet2Val.coord, Jet2Val.add, Jet2Val.mul,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three] at t0 t1 t2 t3
    dsimp [D, box]
    linarith
  have hG4_0 : 2 * D0 + x 1 * box00 + x 2 * box01 + x 3 * box02 = 0 := by
    have h := hG4_step 0; rw [hBox_symm10, hBox_symm20] at h; exact h
  have hG4_1 : 2 * D1 + x 1 * box01 + x 2 * box11 + x 3 * box12 = 0 := by
    have h := hG4_step 1; rw [hBox_symm21] at h; exact h
  have hG4_2 : 2 * D2 + x 1 * box02 + x 2 * box12 + x 3 * box22 = 0 := hG4_step 2
  have hG5_step : ∀ i : Fin 3,
      D i + x 0 * dD i 0 + x 1 * dD i 1 + x 2 * dD i 2 + x 3 * dD i 3 = 0 := by
    intro i
    have e0 := (euler_jet2_eqs_of_isZeroHomog (hGC2 0 i) (hGHom 0 i) hx).2.2.1
    have e1 := (euler_jet2_eqs_of_isZeroHomog (hGC2 1 i) (hGHom 1 i) hx).2.2.2.1
    have e2 := (euler_jet2_eqs_of_isZeroHomog (hGC2 2 i) (hGHom 2 i) hx).2.2.2.2
    change (JG 0 i).g 1 + x 0 * (JG 0 i).h 0 1 + x 1 * (JG 0 i).h 1 1 +
      x 2 * (JG 0 i).h 2 1 + x 3 * (JG 0 i).h 3 1 = 0 at e0
    change (JG 1 i).g 2 + x 0 * (JG 1 i).h 0 2 + x 1 * (JG 1 i).h 1 2 +
      x 2 * (JG 1 i).h 2 2 + x 3 * (JG 1 i).h 3 2 = 0 at e1
    change (JG 2 i).g 3 + x 0 * (JG 2 i).h 0 3 + x 1 * (JG 2 i).h 1 3 +
      x 2 * (JG 2 i).h 2 3 + x 3 * (JG 2 i).h 3 3 = 0 at e2
    rw [hJG_hcomm 0 i 0 1, hJG_hcomm 0 i 2 1, hJG_hcomm 0 i 3 1] at e0
    rw [hJG_hcomm 1 i 0 2, hJG_hcomm 1 i 1 2, hJG_hcomm 1 i 3 2] at e1
    rw [hJG_hcomm 2 i 0 3, hJG_hcomm 2 i 1 3, hJG_hcomm 2 i 2 3] at e2
    dsimp [D, dD]
    linarith
  have hG5_0 : D0 + x 0 * dD0_0 + x 1 * dD0_1 + x 2 * dD0_2 + x 3 * dD0_3 = 0 := hG5_step 0
  have hG5_1 : D1 + x 0 * dD1_0 + x 1 * dD1_1 + x 2 * dD1_2 + x 3 * dD1_3 = 0 := hG5_step 1
  have hG5_2 : D2 + x 0 * dD2_0 + x 1 * dD2_1 + x 2 * dD2_2 + x 3 * dD2_3 = 0 := hG5_step 2
  have hPdtG_eq : ∀ i : Fin 3,
      ∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (G k i)) x = dD i 0 := by
    intro i
    rw [Fin.sum_univ_three,
      sphereProjDerivWithin_dt_eq_jet2_unit (hGC2 0 i) hx hr2_one 0,
      sphereProjDerivWithin_dt_eq_jet2_unit (hGC2 1 i) hx hr2_one 1,
      sphereProjDerivWithin_dt_eq_jet2_unit (hGC2 2 i) hx hr2_one 2]
    change (((1 : ℝ) - x 1 * x 1) * (JG 0 i).h 0 1 + (0 - x 1 * x 2) * (JG 0 i).h 0 2 +
        (0 - x 1 * x 3) * (JG 0 i).h 0 3) +
      ((0 - x 2 * x 1) * (JG 1 i).h 0 1 + ((1 : ℝ) - x 2 * x 2) * (JG 1 i).h 0 2 +
        (0 - x 2 * x 3) * (JG 1 i).h 0 3) +
      ((0 - x 3 * x 1) * (JG 2 i).h 0 1 + (0 - x 3 * x 2) * (JG 2 i).h 0 2 +
        ((1 : ℝ) - x 3 * x 3) * (JG 2 i).h 0 3) = dD i 0
    have tg0 := (hJT_z i).1 0
    have th1 := (hJT_z i).2 0 1; have th2 := (hJT_z i).2 0 2; have th3 := (hJT_z i).2 0 3
    dsimp [JT, Jet2Val.coord, Jet2Val.add, Jet2Val.mul,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three] at tg0 th1 th2 th3
    dsimp [dD]
    rw [hJG_hcomm 0 i 1 0, hJG_hcomm 1 i 2 0, hJG_hcomm 2 i 3 0]
    linear_combination -x 1 * th1 - x 2 * th2 - x 3 * th3 + tg0
  have hDivDiv_eq :
      ∑ j : Fin 3, ∑ k : Fin 3,
        partialDerivWithin SelfSimilarDoubleCone
          (partialDerivWithin SelfSimilarDoubleCone (G k j) k.succ) j.succ x =
        dD0_1 + dD1_2 + dD2_3 := by
    simp only [Fin.sum_univ_three, fin3_succ_zero, fin3_succ_one, fin3_succ_two,
      partialDerivWithin_second_eq_on_interior _ _ _ hx, (hJG _ _).d2]
    dsimp [dD0_1, dD1_2, dD2_3, dD]
  let MJ : Fin 4 → Fin 4 → Jet2Val := fun μ ν =>
    fin4Select (Jet2Val.const 0)
      (fin4Select (Jet2Val.const 0) (JG 0 0) (JG 0 1) (JG 0 2) ν)
      (fin4Select (Jet2Val.const 0) (JG 1 0) (JG 1 1) (JG 1 2) ν)
      (fin4Select (Jet2Val.const 0) (JG 2 0) (JG 2 1) (JG 2 2) ν) μ
  have hMJ : ∀ μ ν : Fin 4, HasJet2At x (fun y => sectorGamma G y μ ν) (MJ μ ν) := by
    intro μ ν
    dsimp only [sectorGamma, MJ, Matrix.of_apply]
    fin_cases μ <;> fin_cases ν <;>
      dsimp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    any_goals exact (HasJet2At.const x 0).congr_nhds (Filter.Eventually.of_forall fun y => by simp)
    all_goals exact (hJG _ _).congr_nhds (Filter.Eventually.of_forall fun y => by simp [Fin.sum_univ_three])
  have hR_eq : ∀ α β : Fin 4, R α β = dricFromJet2 MJ α β :=
    fun α β => linearizedRicciWithin_eq_dricFromJet2 hx hMJ α β
  have hR_00 : R 0 0 = 0 := by
    rw [hR_eq 0 0]
    have htr0 : (JG 0 0).h 0 0 + (JG 1 1).h 0 0 + (JG 2 2).h 0 0 = 0 := by
      have h := hTr_h 0 0; dsimp [JTr, Jet2Val.add] at h; linarith
    simp only [dricFromJet2, Fin.sum_univ_four,
      show minkowskiMetric 0 0 = -1 from rfl, show minkowskiMetric 1 1 = 1 from rfl,
      show minkowskiMetric 2 2 = 1 from rfl, show minkowskiMetric 3 3 = 1 from rfl]
    dsimp [MJ, Jet2Val.sum3, Jet2Val.const, Jet2Val.add, Jet2Val.mul,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    linarith
  have hR_0i : ∀ i : Fin 3, R 0 i.succ = (1 / 2 : ℝ) * dD i 0 ∧ R i.succ 0 = (1 / 2 : ℝ) * dD i 0 := by
    intro i
    have htri : (JG 0 0).h 0 i.succ + (JG 1 1).h 0 i.succ + (JG 2 2).h 0 i.succ = 0 := by
      have h := hTr_h 0 i.succ; dsimp [JTr, Jet2Val.add] at h; linarith
    rw [hR_eq 0 i.succ, hR_eq i.succ 0]
    fin_cases i <;>
      (simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
        fin3_succ_zero, fin3_succ_one, fin3_succ_two] at htri ⊢
       simp only [dricFromJet2, Fin.sum_univ_four,
         show minkowskiMetric 0 0 = -1 from rfl, show minkowskiMetric 1 1 = 1 from rfl,
         show minkowskiMetric 2 2 = 1 from rfl, show minkowskiMetric 3 3 = 1 from rfl]
       dsimp [MJ, Jet2Val.sum3, Jet2Val.const, Jet2Val.add, Jet2Val.mul, dD]
       try simp only [Fin.isValue, mul_one, add_zero, zero_add]
       simp only [sym_h 1 0, sym_h 2 0, sym_h 2 1] at htri ⊢
       dsimp [JG, Jet2Val.ofScalarSymm, symmHessTable,
         fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three] at htri ⊢
       constructor <;> linarith)
  have hR_ij : ∀ i j : Fin 3,
      R i.succ j.succ = -(1 / 2 : ℝ) * box i j + (1 / 2 : ℝ) * (dD i j.succ + dD j i.succ) := by
    intro i j
    have htrij : (JG 0 0).h i.succ j.succ + (JG 1 1).h i.succ j.succ +
        (JG 2 2).h i.succ j.succ = 0 := by
      have h := hTr_h i.succ j.succ; dsimp [JTr, Jet2Val.add] at h; linarith
    rw [hR_eq i.succ j.succ]
    fin_cases i <;> fin_cases j <;>
      (simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
        fin3_succ_zero, fin3_succ_one, fin3_succ_two] at htrij ⊢
       simp only [dricFromJet2, Fin.sum_univ_four,
         show minkowskiMetric 0 0 = -1 from rfl, show minkowskiMetric 1 1 = 1 from rfl,
         show minkowskiMetric 2 2 = 1 from rfl, show minkowskiMetric 3 3 = 1 from rfl]
       dsimp [MJ, Jet2Val.sum3, Jet2Val.const, Jet2Val.add, Jet2Val.mul, box, dD]
       try simp only [Fin.isValue, mul_one, add_zero]
       simp only [sym_h 1 0, sym_h 2 0, sym_h 2 1] at htrij ⊢
       dsimp [JG, Jet2Val.ofScalarSymm, symmHessTable,
         fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three] at htrij ⊢
       linarith)
  have hIn_vec : ∀ μ : Fin 4, incomingNullGen x μ = fin4Select 1 (-x 1) (-x 2) (-x 3) μ := by
    intro μ; fin_cases μ <;> simp [hr_x]
  have hOut_vec : ∀ μ : Fin 4, outgoingNullGen x μ = fin4Select 1 (x 1) (x 2) (x 3) μ := by
    intro μ; fin_cases μ <;> simp [hr_x]
  have hPv_vec : ∀ k : Fin 3, ∀ μ : Fin 4, sphereProjVec k x μ =
      fin4Select 0 ((if (0 : Fin 3) = k then 1 else 0) - x k.succ * x 1)
        ((if (1 : Fin 3) = k then 1 else 0) - x k.succ * x 2)
        ((if (2 : Fin 3) = k then 1 else 0) - x k.succ * x 3) μ := by
    intro k μ
    fin_cases μ
    · exact sphereProjVec_zero k x
    · simpa [hr2_one] using sphereProjVec_succ k 0 x
    · simpa [hr2_one] using sphereProjVec_succ k 1 x
    · simpa [hr2_one] using sphereProjVec_succ k 2 x
  have hR10 := (hR_0i 0).2; have hR01 := (hR_0i 0).1
  have hR20 := (hR_0i 1).2; have hR02 := (hR_0i 1).1
  have hR30 := (hR_0i 2).2; have hR03 := (hR_0i 2).1
  have hR11 := hR_ij 0 0; have hR12 := hR_ij 0 1; have hR13 := hR_ij 0 2
  have hR21 := hR_ij 1 0; have hR22 := hR_ij 1 1; have hR23 := hR_ij 1 2
  have hR31 := hR_ij 2 0; have hR32 := hR_ij 2 1; have hR33 := hR_ij 2 2
  simp only [fin3_succ_zero, fin3_succ_one, fin3_succ_two,
    hBox_symm10, hBox_symm20, hBox_symm21] at hR10 hR01 hR20 hR02 hR30 hR03 hR11 hR12 hR13 hR21 hR22 hR23 hR31 hR32 hR33
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bilinearEval, Fin.sum_univ_four, hIn_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR_00, hR01, hR02, hR03, hR10, hR20, hR30,
      hR11, hR12, hR13, hR21, hR22, hR23, hR31, hR32, hR33]
    linear_combination
      ((-1 : ℝ)) * hG3_0 +
      (x 1) * hG3_1 +
      (x 2) * hG3_2 +
      (x 3) * hG3_3 +
      (-((1 / 2 : ℝ) * x 1)) * hG4_0 +
      (-((1 / 2 : ℝ) * x 2)) * hG4_1 +
      (-((1 / 2 : ℝ) * x 3)) * hG4_2
  · simp only [bilinearEval, Fin.sum_univ_four, hOut_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR_00, hR01, hR02, hR03, hR10, hR20, hR30,
      hR11, hR12, hR13, hR21, hR22, hR23, hR31, hR32, hR33]
    linear_combination
      ((1 : ℝ)) * hG3_0 +
      (x 1) * hG3_1 +
      (x 2) * hG3_2 +
      (x 3) * hG3_3 +
      (-((1 / 2 : ℝ) * x 1)) * hG4_0 +
      (-((1 / 2 : ℝ) * x 2)) * hG4_1 +
      (-((1 / 2 : ℝ) * x 3)) * hG4_2
  · intro i
    rw [hPdtG_eq i]
    fin_cases i
    · simp only [fin3_mk_zero, fin3_succ_zero, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR_00, hR01, hR02, hR03, hR10, hR20, hR30,
        hR11, hR12, hR13, hR21, hR22, hR23, hR31, hR32, hR33]
      linear_combination
        (-((1 / 2 : ℝ) * x 1)) * hG3_0 +
        (-(x 1 ^ 2) + (1 / 2 : ℝ)) * hG3_1 +
        (-(x 1 * x 2)) * hG3_2 +
        (-(x 1 * x 3)) * hG3_3 +
        ((1 / 2 : ℝ) * x 1 ^ 2 - (1 / 2 : ℝ)) * hG4_0 +
        ((1 / 2 : ℝ) * x 1 * x 2) * hG4_1 +
        ((1 / 2 : ℝ) * x 1 * x 3) * hG4_2 +
        ((1 / 2 : ℝ)) * hG5_0
    · simp only [fin3_mk_one, fin3_succ_one, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR_00, hR01, hR02, hR03, hR10, hR20, hR30,
        hR11, hR12, hR13, hR21, hR22, hR23, hR31, hR32, hR33]
      linear_combination
        (-((1 / 2 : ℝ) * x 2)) * hG3_0 +
        (-(x 1 * x 2)) * hG3_1 +
        (-(x 2 ^ 2) + (1 / 2 : ℝ)) * hG3_2 +
        (-(x 2 * x 3)) * hG3_3 +
        ((1 / 2 : ℝ) * x 1 * x 2) * hG4_0 +
        ((1 / 2 : ℝ) * x 2 ^ 2 - (1 / 2 : ℝ)) * hG4_1 +
        ((1 / 2 : ℝ) * x 2 * x 3) * hG4_2 +
        ((1 / 2 : ℝ)) * hG5_1
    · simp only [fin3_mk_two, fin3_succ_two, bilinearEval, Fin.sum_univ_four, hOut_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR_00, hR01, hR02, hR03, hR10, hR20, hR30,
        hR11, hR12, hR13, hR21, hR22, hR23, hR31, hR32, hR33]
      linear_combination
        (-((1 / 2 : ℝ) * x 3)) * hG3_0 +
        (-(x 1 * x 3)) * hG3_1 +
        (-(x 2 * x 3)) * hG3_2 +
        (x 1 ^ 2 + x 2 ^ 2 - (1 / 2 : ℝ)) * hG3_3 +
        ((1 / 2 : ℝ) * x 1 * x 3) * hG4_0 +
        ((1 / 2 : ℝ) * x 2 * x 3) * hG4_1 +
        (-((1 / 2 : ℝ) * x 1 ^ 2) - (1 / 2 : ℝ) * x 2 ^ 2) * hG4_2 +
        ((1 / 2 : ℝ)) * hG5_2 +
        ((1 / 2 : ℝ) * box02 * x 1 + (1 / 2 : ℝ) * box12 * x 2 + (1 / 2 : ℝ) * box22 * x 3 -
          dD0_3 * x 1 - dD1_3 * x 2 - dD2_3 * x 3) * hr2
  · intro i
    rw [hPdtG_eq i]
    fin_cases i
    · simp only [fin3_mk_zero, fin3_succ_zero, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR_00, hR01, hR02, hR03, hR10, hR20, hR30,
        hR11, hR12, hR13, hR21, hR22, hR23, hR31, hR32, hR33]
      linear_combination
        (-((1 / 2 : ℝ) * x 1)) * hG3_0 +
        (x 1 ^ 2 - (1 / 2 : ℝ)) * hG3_1 +
        (x 1 * x 2) * hG3_2 +
        (x 1 * x 3) * hG3_3 +
        (-((1 / 2 : ℝ) * x 1 ^ 2) + (1 / 2 : ℝ)) * hG4_0 +
        (-((1 / 2 : ℝ) * x 1 * x 2)) * hG4_1 +
        (-((1 / 2 : ℝ) * x 1 * x 3)) * hG4_2 +
        ((-1 / 2 : ℝ)) * hG5_0
    · simp only [fin3_mk_one, fin3_succ_one, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR_00, hR01, hR02, hR03, hR10, hR20, hR30,
        hR11, hR12, hR13, hR21, hR22, hR23, hR31, hR32, hR33]
      linear_combination
        (-((1 / 2 : ℝ) * x 2)) * hG3_0 +
        (x 1 * x 2) * hG3_1 +
        (x 2 ^ 2 - (1 / 2 : ℝ)) * hG3_2 +
        (x 2 * x 3) * hG3_3 +
        (-((1 / 2 : ℝ) * x 1 * x 2)) * hG4_0 +
        (-((1 / 2 : ℝ) * x 2 ^ 2) + (1 / 2 : ℝ)) * hG4_1 +
        (-((1 / 2 : ℝ) * x 2 * x 3)) * hG4_2 +
        ((-1 / 2 : ℝ)) * hG5_1
    · simp only [fin3_mk_two, fin3_succ_two, bilinearEval, Fin.sum_univ_four, hIn_vec, hPv_vec,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hR_00, hR01, hR02, hR03, hR10, hR20, hR30,
        hR11, hR12, hR13, hR21, hR22, hR23, hR31, hR32, hR33]
      linear_combination
        (-((1 / 2 : ℝ) * x 3)) * hG3_0 +
        (x 1 * x 3) * hG3_1 +
        (x 2 * x 3) * hG3_2 +
        (-(x 1 ^ 2) - x 2 ^ 2 + (1 / 2 : ℝ)) * hG3_3 +
        (-((1 / 2 : ℝ) * x 1 * x 3)) * hG4_0 +
        (-((1 / 2 : ℝ) * x 2 * x 3)) * hG4_1 +
        ((1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2) * hG4_2 +
        ((-1 / 2 : ℝ)) * hG5_2 +
        (-((1 / 2 : ℝ) * box02 * x 1) - (1 / 2 : ℝ) * box12 * x 2 - (1 / 2 : ℝ) * box22 * x 3 +
          dD0_3 * x 1 + dD1_3 * x 2 + dD2_3 * x 3) * hr2
  · simp only [bilinearEval, Fin.sum_univ_four, hIn_vec, hOut_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      hR_00, hR01, hR02, hR03, hR10, hR20, hR30,
      hR11, hR12, hR13, hR21, hR22, hR23, hR31, hR32, hR33]
    linear_combination
      (-(x 1)) * hG3_1 +
      (-(x 2)) * hG3_2 +
      (-(x 3)) * hG3_3 +
      ((1 / 2 : ℝ) * x 1) * hG4_0 +
      ((1 / 2 : ℝ) * x 2) * hG4_1 +
      ((1 / 2 : ℝ) * x 3) * hG4_2
  · rw [hDivDiv_eq]
    simp only [Fin.sum_univ_three, bilinearEval, Fin.sum_univ_four, hPv_vec,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
      fin3_succ_zero, fin3_succ_one, fin3_succ_two,
      Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hR_00, hR01, hR02, hR03, hR10, hR20, hR30,
      hR11, hR12, hR13, hR21, hR22, hR23, hR31, hR32, hR33]
    linear_combination
      (-(x 1)) * hG3_1 +
      (-(x 2)) * hG3_2 +
      (-(x 3)) * hG3_3 +
      ((1 / 2 : ℝ) * x 1) * hG4_0 +
      ((1 / 2 : ℝ) * x 2) * hG4_1 +
      ((1 / 2 : ℝ) * x 3) * hG4_2 +
      ((-1 / 2 : ℝ)) * hBoxTr +
      (-((1 / 2 : ℝ) * box00 * x 1 ^ 2) - box01 * x 1 * x 2 - box02 * x 1 * x 3 -
        (1 / 2 : ℝ) * box11 * x 2 ^ 2 - box12 * x 2 * x 3 -
        (1 / 2 : ℝ) * box22 * x 3 ^ 2 + dD0_1 * x 1 ^ 2 + dD0_2 * x 1 * x 2 +
        dD0_3 * x 1 * x 3 + dD1_1 * x 1 * x 2 + dD1_2 * x 2 ^ 2 + dD1_3 * x 2 * x 3 +
        dD2_1 * x 1 * x 3 + dD2_2 * x 2 * x 3 + dD2_3 * x 3 ^ 2) * hr2

/-! ## Part 4: Assembled Global `linearizedRicciWithin` Identities and Wave/Transport Decoupling -/

theorem linearizedRicciWithin_cone_add {H₁ H₂ : Spacetime4 → MetricTensor4}
    (h₁ : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => H₁ x μ ν) SelfSimilarDoubleCone)
    (h₂ : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => H₂ x μ ν) SelfSimilarDoubleCone) :
    ∀ x ∈ SelfSimilarDoubleCone, ∀ α β : Fin 4,
      linearizedRicciWithin SelfSimilarDoubleCone (fun y => H₁ y + H₂ y) x α β =
        linearizedRicciWithin SelfSimilarDoubleCone H₁ x α β +
          linearizedRicciWithin SelfSimilarDoubleCone H₂ x α β := by
  intro x hx α β
  refine eqOn_selfSimilarDoubleCone_of_interior
    (contDiffOn_linearizedRicciWithin_entry (n := 0)
      (fun μ ν => (h₁ μ ν).add (h₂ μ ν)) α β).continuousOn
    ((contDiffOn_linearizedRicciWithin_entry (n := 0) h₁ α β).continuousOn.add
      (contDiffOn_linearizedRicciWithin_entry (n := 0) h₂ α β).continuousOn)
    ?_ x hx
  intro y hy
  have hlc : ∀ γ a b : Fin 4,
      (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone (fun w => H₁ w + H₂ w) z γ a b)
        =ᶠ[𝓝 y]
      fun z => linearizedChristoffelWithin SelfSimilarDoubleCone H₁ z γ a b +
        linearizedChristoffelWithin SelfSimilarDoubleCone H₂ z γ a b := by
    intro γ a b
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hy] with z hz
    have hz_cone := selfSimilarDoubleConeInterior_subset hz
    unfold linearizedChristoffelWithin
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun δ _ => ?_
    have hc1 := fun μ ν => (h₁ μ ν).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hc2 := fun μ ν => (h₂ μ ν).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    simp only [Matrix.add_apply,
      partialDerivWithin_cone_add_fn (hc1 _ _) (hc2 _ _) _ z hz_cone]
    ring
  change linearizedRicciWithin SelfSimilarDoubleCone (fun w => H₁ w + H₂ w) y α β =
    linearizedRicciWithin SelfSimilarDoubleCone H₁ y α β +
      linearizedRicciWithin SelfSimilarDoubleCone H₂ y α β
  dsimp only [linearizedRicciWithin]
  simp only [Matrix.of_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hd1 : ∀ a b : Fin 4, DifferentiableAt ℝ
      (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone H₁ z γ a b) y := fun a b =>
    ((contDiffOn_linearizedChristoffelWithin (n := 1) h₁ γ a b).contDiffAt
      (selfSimilarDoubleCone_mem_nhds_of_interior hy)).differentiableAt one_ne_zero
  have hd2 : ∀ a b : Fin 4, DifferentiableAt ℝ
      (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone H₂ z γ a b) y := fun a b =>
    ((contDiffOn_linearizedChristoffelWithin (n := 1) h₂ γ a b).contDiffAt
      (selfSimilarDoubleCone_mem_nhds_of_interior hy)).differentiableAt one_ne_zero
  simp only [partialDerivWithin_eq_partialDeriv_on_interior _ _ hy]
  have hp1 : partialDeriv
      (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone (fun w => H₁ w + H₂ w) z γ α β) γ y =
    partialDeriv (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone H₁ z γ α β) γ y +
      partialDeriv (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone H₂ z γ α β) γ y := by
    rw [partialDeriv, (hlc γ α β).fderiv_eq, ← partialDeriv,
      partialDeriv_add (hd1 α β) (hd2 α β) γ]
  have hp2 : partialDeriv
      (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone (fun w => H₁ w + H₂ w) z γ α γ) β y =
    partialDeriv (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone H₁ z γ α γ) β y +
      partialDeriv (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone H₂ z γ α γ) β y := by
    rw [partialDeriv, (hlc γ α γ).fderiv_eq, ← partialDeriv,
      partialDeriv_add (hd1 α γ) (hd2 α γ) β]
  rw [hp1, hp2]
  ring

theorem linearizedRicciWithin_cone_smul (c : ℝ) {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => H x μ ν) SelfSimilarDoubleCone) :
    ∀ x ∈ SelfSimilarDoubleCone, ∀ α β : Fin 4,
      linearizedRicciWithin SelfSimilarDoubleCone (fun y => c • H y) x α β =
        c * linearizedRicciWithin SelfSimilarDoubleCone H x α β := by
  intro x hx α β
  refine eqOn_selfSimilarDoubleCone_of_interior
    (contDiffOn_linearizedRicciWithin_entry (n := 0)
      (fun μ ν => contDiffOn_const.mul (hH μ ν)) α β).continuousOn
    (continuousOn_const.mul
      (contDiffOn_linearizedRicciWithin_entry (n := 0) hH α β).continuousOn)
    ?_ x hx
  intro y hy
  have hlc : ∀ γ a b : Fin 4,
      (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone (fun w => c • H w) z γ a b)
        =ᶠ[𝓝 y]
      fun z => c * linearizedChristoffelWithin SelfSimilarDoubleCone H z γ a b := by
    intro γ a b
    filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hy] with z hz
    unfold linearizedChristoffelWithin
    simp only [Matrix.smul_apply, smul_eq_mul,
      partialDerivWithin_eq_partialDeriv_on_interior _ _ hz]
    have hd : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun w => H w μ ν) z := fun μ ν =>
      ((hH μ ν).contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hz)).differentiableAt
        (by norm_num)
    simp only [partialDeriv_const_mul c (hd _ _), Finset.mul_sum]
    congr 1; ext δ; ring
  change linearizedRicciWithin SelfSimilarDoubleCone (fun w => c • H w) y α β =
    c * linearizedRicciWithin SelfSimilarDoubleCone H y α β
  dsimp only [linearizedRicciWithin]
  simp only [Matrix.of_apply]
  rw [Finset.mul_sum]
  simp only [partialDerivWithin_eq_partialDeriv_on_interior _ _ hy]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hd : ∀ a b : Fin 4, DifferentiableAt ℝ
      (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone H z γ a b) y := fun a b =>
    ((contDiffOn_linearizedChristoffelWithin (n := 1) hH γ a b).contDiffAt
      (selfSimilarDoubleCone_mem_nhds_of_interior hy)).differentiableAt one_ne_zero
  have hp1 : partialDeriv
      (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone (fun w => c • H w) z γ α β) γ y =
    c * partialDeriv (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone H z γ α β) γ y := by
    rw [partialDeriv, (hlc γ α β).fderiv_eq, ← partialDeriv,
      partialDeriv_const_mul c (hd α β) γ]
  have hp2 : partialDeriv
      (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone (fun w => c • H w) z γ α γ) β y =
    c * partialDeriv (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone H z γ α γ) β y := by
    rw [partialDeriv, (hlc γ α γ).fderiv_eq, ← partialDeriv,
      partialDeriv_const_mul c (hd α γ) β]
  rw [hp1, hp2]
  ring

private theorem contDiffOn_duCovec (n : WithTop ℕ∞) (μ : Fin 4) :
    ContDiffOn ℝ n (fun x => duCovec x μ) SelfSimilarDoubleCone := by
  fin_cases μ
  · simp only [fin4_mk_zero]; exact contDiffOn_const
  · simp only [fin4_mk_one]
    have hr : (fun x => duCovec x 1) = fun x => -x 1 / (2 * spatialRadius x) := by
      funext x; simp [duCovec]
    rw [hr]
    exact (contDiffOn_coord n 1).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius n))
      fun x hx => mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hx.1))
  · simp only [fin4_mk_two]
    have hr : (fun x => duCovec x 2) = fun x => -x 2 / (2 * spatialRadius x) := by
      funext x; simp [duCovec]
    rw [hr]
    exact (contDiffOn_coord n 2).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius n))
      fun x hx => mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hx.1))
  · simp only [fin4_mk_three]
    have hr : (fun x => duCovec x 3) = fun x => -x 3 / (2 * spatialRadius x) := by
      funext x; simp [duCovec]
    rw [hr]
    exact (contDiffOn_coord n 3).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius n))
      fun x hx => mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hx.1))

private theorem contDiffOn_dvCovec (n : WithTop ℕ∞) (μ : Fin 4) :
    ContDiffOn ℝ n (fun x => dvCovec x μ) SelfSimilarDoubleCone := by
  fin_cases μ
  · simp only [fin4_mk_zero]; exact contDiffOn_const
  · simp only [fin4_mk_one]
    have hr : (fun x => dvCovec x 1) = fun x => x 1 / (2 * spatialRadius x) := by
      funext x; simp [dvCovec]
    rw [hr]
    exact (contDiffOn_coord n 1).div (contDiffOn_const.mul (contDiffOn_spatialRadius n))
      fun x hx => mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hx.1))
  · simp only [fin4_mk_two]
    have hr : (fun x => dvCovec x 2) = fun x => x 2 / (2 * spatialRadius x) := by
      funext x; simp [dvCovec]
    rw [hr]
    exact (contDiffOn_coord n 2).div (contDiffOn_const.mul (contDiffOn_spatialRadius n))
      fun x hx => mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hx.1))
  · simp only [fin4_mk_three]
    have hr : (fun x => dvCovec x 3) = fun x => x 3 / (2 * spatialRadius x) := by
      funext x; simp [dvCovec]
    rw [hr]
    exact (contDiffOn_coord n 3).div (contDiffOn_const.mul (contDiffOn_spatialRadius n))
      fun x hx => mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hx.1))

private theorem perturbation_five_sectors_ricci_add {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 2 H)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) (V W : Spacetime4) :
    bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x) V W =
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone (sectorAlpha (dnAlpha H)) x) V W +
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone (sectorQvv (dnQvv H)) x) V W +
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone (sectorShift (dnShift H)) x) V W +
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone (sectorTrG (dnTrG H)) x) V W +
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone (sectorGamma (dnGamma H)) x) V W := by
  have cA : ∀ μ ν, ContDiffOn ℝ 2 (fun y => sectorAlpha (dnAlpha H) y μ ν) SelfSimilarDoubleCone :=
    fun μ ν => contDiffOn_const.mul
      ((((contDiffOn_duCovec 2 μ).mul (contDiffOn_dvCovec 2 ν)).add
        ((contDiffOn_dvCovec 2 μ).mul (contDiffOn_duCovec 2 ν))).mul (contDiffOn_dnAlpha hH.cn))
  have cQ : ∀ μ ν, ContDiffOn ℝ 2 (fun y => sectorQvv (dnQvv H) y μ ν) SelfSimilarDoubleCone :=
    fun μ ν => ((contDiffOn_dvCovec 2 μ).mul (contDiffOn_dvCovec 2 ν)).mul (contDiffOn_dnQvv hH.cn)
  have cB : ∀ μ ν, ContDiffOn ℝ 2 (fun y => sectorShift (dnShift H) y μ ν) SelfSimilarDoubleCone := by
    intro μ ν
    unfold sectorShift; dsimp only [Matrix.of_apply]
    exact ContDiffOn.sum fun (i : Fin 3) _ =>
      (contDiffOn_const.mul ((contDiffOn_dvCovec 2 μ).mul (contDiffOn_dnShift hH.cn i).neg)).add
      (contDiffOn_const.mul ((contDiffOn_dvCovec 2 ν).mul (contDiffOn_dnShift hH.cn i).neg))
  have cT : ∀ μ ν, ContDiffOn ℝ 2 (fun y => sectorTrG (dnTrG H) y μ ν) SelfSimilarDoubleCone := by
    intro μ ν
    unfold sectorTrG; dsimp only [Matrix.of_apply]
    exact ContDiffOn.sum fun (i : Fin 3) _ => ContDiffOn.sum fun (j : Fin 3) _ =>
      (contDiffOn_const.mul contDiffOn_const).mul
        (contDiffOn_const.mul ((contDiffOn_dnTrG hH.cn).mul (contDiffOn_sphereProjVec 2 i j.succ)))
  have cG : ∀ μ ν, ContDiffOn ℝ 2 (fun y => sectorGamma (dnGamma H) y μ ν) SelfSimilarDoubleCone := by
    intro μ ν
    unfold sectorGamma; dsimp only [Matrix.of_apply]
    exact ContDiffOn.sum fun (i : Fin 3) _ => ContDiffOn.sum fun (j : Fin 3) _ =>
      (contDiffOn_const.mul contDiffOn_const).mul (contDiffOn_dnGamma hH.cn i j)
  let S12 : Spacetime4 → MetricTensor4 := fun y => sectorAlpha (dnAlpha H) y + sectorQvv (dnQvv H) y
  let S123 : Spacetime4 → MetricTensor4 := fun y => S12 y + sectorShift (dnShift H) y
  let S1234 : Spacetime4 → MetricTensor4 := fun y => S123 y + sectorTrG (dnTrG H) y
  let Ssum : Spacetime4 → MetricTensor4 := fun y => S1234 y + sectorGamma (dnGamma H) y
  have c12 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => S12 y μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (cA μ ν).add (cQ μ ν)
  have c123 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => S123 y μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (c12 μ ν).add (cB μ ν)
  have c1234 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => S1234 y μ ν) SelfSimilarDoubleCone :=
    fun μ ν => (c123 μ ν).add (cT μ ν)
  have hEq_cone : ∀ y ∈ SelfSimilarDoubleCone, H y = Ssum y := fun y hy =>
    perturbation_eq_five_sectors hH hy
  have hRic_congr : ∀ α β : Fin 4,
      linearizedRicciWithin SelfSimilarDoubleCone H x α β =
        linearizedRicciWithin SelfSimilarDoubleCone Ssum x α β := by
    intro α β
    have hlc_eq : ∀ y ∈ SelfSimilarDoubleCone, ∀ γ a b : Fin 4,
        linearizedChristoffelWithin SelfSimilarDoubleCone H y γ a b =
          linearizedChristoffelWithin SelfSimilarDoubleCone Ssum y γ a b := by
      intro y hy γ a b
      unfold linearizedChristoffelWithin
      congr 1; refine Finset.sum_congr rfl fun δ _ => ?_
      have hfd : ∀ p q σ : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (fun z => H z p q) σ y =
            partialDerivWithin SelfSimilarDoubleCone (fun z => Ssum z p q) σ y := by
        intro p q σ
        simp only [partialDerivWithin,
          fderivWithin_congr (fun z hz => congrFun (congrFun (hEq_cone z hz) p) q)
            (congrFun (congrFun (hEq_cone y hy) p) q)]
      rw [hfd δ b a, hfd δ a b, hfd a b δ]
    unfold linearizedRicciWithin
    simp only [Matrix.of_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hp1 : partialDerivWithin SelfSimilarDoubleCone
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone H y γ α β) γ x =
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone Ssum y γ α β) γ x := by
      simp only [partialDerivWithin,
        fderivWithin_congr (fun y hy => hlc_eq y hy γ α β) (hlc_eq x hx γ α β)]
    have hp2 : partialDerivWithin SelfSimilarDoubleCone
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone H y γ α γ) β x =
      partialDerivWithin SelfSimilarDoubleCone
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone Ssum y γ α γ) β x := by
      simp only [partialDerivWithin,
        fderivWithin_congr (fun y hy => hlc_eq y hy γ α γ) (hlc_eq x hx γ α γ)]
    rw [hp1, hp2]
  have hAdd : ∀ α β : Fin 4,
      linearizedRicciWithin SelfSimilarDoubleCone H x α β =
        linearizedRicciWithin SelfSimilarDoubleCone (sectorAlpha (dnAlpha H)) x α β +
        linearizedRicciWithin SelfSimilarDoubleCone (sectorQvv (dnQvv H)) x α β +
        linearizedRicciWithin SelfSimilarDoubleCone (sectorShift (dnShift H)) x α β +
        linearizedRicciWithin SelfSimilarDoubleCone (sectorTrG (dnTrG H)) x α β +
        linearizedRicciWithin SelfSimilarDoubleCone (sectorGamma (dnGamma H)) x α β := by
    intro α β
    rw [hRic_congr α β,
      linearizedRicciWithin_cone_add c1234 cG x hx α β,
      linearizedRicciWithin_cone_add c123 cT x hx α β,
      linearizedRicciWithin_cone_add c12 cB x hx α β,
      linearizedRicciWithin_cone_add cA cQ x hx α β]
  simp only [bilinearEval, hAdd]
  simp only [Fin.sum_univ_four]
  ring

/-- **Identity 1 (`(L_-, L_-)` Raychaudhuri equation)** on `UnitRadiusDoubleConeSlice`. -/
theorem linearizedRicciWithin_in_in_unit {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 2 H) :
    ∀ x ∈ UnitRadiusDoubleConeSlice,
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x)
        (incomingNullGen x) (incomingNullGen x) =
        -(1 / 2 : ℝ) * (1 + x 0) ^ 2 * dt2Within (dnTrG H) x -
          4 * (1 + x 0) * dtWithin (dnAlpha H) x := by
  refine eqOn_unitRadiusDoubleConeSlice_of_interior
    (contDiffOn_bilinearEval (contDiffOn_linearizedRicciWithin_entry (n := 0) hH.cn)
      (contDiffOn_incomingNullGen 0) (contDiffOn_incomingNullGen 0)).continuousOn
    (((contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_coord 0 0)).pow 2)).mul
        (contDiffOn_dt2Within (n := 0) (contDiffOn_dnTrG hH.cn))).sub
      ((contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_coord 0 0))).mul
        (contDiffOn_dtWithin (n := 0) ((contDiffOn_dnAlpha hH.cn).of_le (by norm_num))))).continuousOn
    ?_
  intro x hx hr2
  have hx_cone := selfSimilarDoubleConeInterior_subset hx
  rw [perturbation_five_sectors_ricci_add hH hx_cone,
    (sectorAlpha_ricci_interior_unit (contDiffOn_dnAlpha hH.cn)
      (isZeroHomogOnCone_dnAlpha (by norm_num) hH) hx hr2).1,
    (sectorQvv_ricci_interior_unit (contDiffOn_dnQvv hH.cn)
      (isZeroHomogOnCone_dnQvv (by norm_num) hH) hx hr2).1,
    (sectorShift_ricci_interior_unit (contDiffOn_dnShift hH.cn)
      (isZeroHomogOnCone_dnShift (by norm_num) hH) (fun y hy => dnShift_tangent H hy) hx hr2).1,
    (sectorTrG_ricci_interior_unit (contDiffOn_dnTrG hH.cn)
      (isZeroHomogOnCone_dnTrG (by norm_num) hH) hx hr2).1,
    (sectorGamma_ricci_interior_unit (contDiffOn_dnGamma hH.cn)
      (fun y hy i j => dnGamma_symm (hH.symm y hy) i j)
      (isZeroHomogOnCone_dnGamma (by norm_num) hH)
      (fun y hy j => dnGamma_tangent H hy j)
      (fun y hy => dnGamma_trace_eq_zero H hy) hx hr2).1]
  ring

theorem dtWithin_dnPsiDiv_eq {H : Spacetime4 → MetricTensor4}
    (hH : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun x => H x μ ν) SelfSimilarDoubleCone) :
    ∀ x ∈ SelfSimilarDoubleCone,
      dtWithin (dnPsiDiv H) x =
        ∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (dnShift H k)) x := by
  intro x hx
  have hc1 : ∀ k : Fin 3,
      ContDiffOn ℝ 1 (sphereProjDerivWithin k (dnShift H k)) SelfSimilarDoubleCone :=
    fun k => contDiffOn_sphereProjDerivWithin (n := 1) k (contDiffOn_dnShift hH k)
  have hr : dnPsiDiv H = fun y =>
      (sphereProjDerivWithin 0 (dnShift H 0) y + sphereProjDerivWithin 1 (dnShift H 1) y) +
        sphereProjDerivWithin 2 (dnShift H 2) y := by
    funext y; unfold dnPsiDiv; rw [Fin.sum_univ_three]
  unfold dtWithin
  rw [hr,
    partialDerivWithin_cone_add_fn ((hc1 0).add (hc1 1)) (hc1 2) 0 x hx,
    partialDerivWithin_cone_add_fn (hc1 0) (hc1 1) 0 x hx,
    Fin.sum_univ_three, ← dtWithin, ← dtWithin, ← dtWithin,
    ← sphereProjDerivWithin_comm_dt 0 (contDiffOn_dnShift hH 0) x hx,
    ← sphereProjDerivWithin_comm_dt 1 (contDiffOn_dnShift hH 1) x hx,
    ← sphereProjDerivWithin_comm_dt 2 (contDiffOn_dnShift hH 2) x hx]
  rfl

/-- **Identity 2 (`(L_+, L_+)` outgoing Raychaudhuri equation)** on `UnitRadiusDoubleConeSlice`. -/
theorem linearizedRicciWithin_out_out_unit {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 2 H) :
    ∀ x ∈ UnitRadiusDoubleConeSlice,
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x)
        (outgoingNullGen x) (outgoingNullGen x) =
        -(1 / 2 : ℝ) * (1 - x 0) ^ 2 * dt2Within (dnTrG H) x +
          4 * (1 - x 0) * dtWithin (dnAlpha H) x -
          (1 - x 0) * dtWithin (dnPsiDiv H) x - dnPsiDiv H x +
          dtWithin (dnQvv H) x - (1 / 2 : ℝ) * sphereLapWithin (dnQvv H) x := by
  have hcont_rhs : ContinuousOn
      (fun x => -(1 / 2 : ℝ) * (1 - x 0) ^ 2 * dt2Within (dnTrG H) x +
        4 * (1 - x 0) * dtWithin (dnAlpha H) x -
        (1 - x 0) * dtWithin (dnPsiDiv H) x - dnPsiDiv H x +
        dtWithin (dnQvv H) x - (1 / 2 : ℝ) * sphereLapWithin (dnQvv H) x)
      SelfSimilarDoubleCone := by
    refine ((((((continuousOn_const.mul ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).pow 2)).mul
        (contDiffOn_dt2Within (n := 0) (contDiffOn_dnTrG hH.cn)).continuousOn).add
      ((continuousOn_const.mul (continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn)).mul
        (contDiffOn_dtWithin (n := 0) ((contDiffOn_dnAlpha hH.cn).of_le (by norm_num))).continuousOn)).sub
      ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
        (contDiffOn_dtWithin (n := 0) (contDiffOn_dnPsiDiv (n := 1) hH.cn)).continuousOn)).sub
      (contDiffOn_dnPsiDiv (n := 1) hH.cn).continuousOn).add
      (contDiffOn_dtWithin (n := 0) ((contDiffOn_dnQvv hH.cn).of_le (by norm_num))).continuousOn).sub
      (continuousOn_const.mul (contDiffOn_sphereLapWithin (n := 0) (contDiffOn_dnQvv hH.cn)).continuousOn)
  refine eqOn_unitRadiusDoubleConeSlice_of_interior
    (contDiffOn_bilinearEval (contDiffOn_linearizedRicciWithin_entry (n := 0) hH.cn)
      (contDiffOn_outgoingNullGen 0) (contDiffOn_outgoingNullGen 0)).continuousOn
    hcont_rhs ?_
  intro x hx hr2
  have hx_cone := selfSimilarDoubleConeInterior_subset hx
  rw [perturbation_five_sectors_ricci_add hH hx_cone,
    (sectorAlpha_ricci_interior_unit (contDiffOn_dnAlpha hH.cn)
      (isZeroHomogOnCone_dnAlpha (by norm_num) hH) hx hr2).2.1,
    (sectorQvv_ricci_interior_unit (contDiffOn_dnQvv hH.cn)
      (isZeroHomogOnCone_dnQvv (by norm_num) hH) hx hr2).2.1,
    (sectorShift_ricci_interior_unit (contDiffOn_dnShift hH.cn)
      (isZeroHomogOnCone_dnShift (by norm_num) hH) (fun y hy => dnShift_tangent H hy) hx hr2).2.1,
    (sectorTrG_ricci_interior_unit (contDiffOn_dnTrG hH.cn)
      (isZeroHomogOnCone_dnTrG (by norm_num) hH) hx hr2).2.1,
    (sectorGamma_ricci_interior_unit (contDiffOn_dnGamma hH.cn)
      (fun y hy i j => dnGamma_symm (hH.symm y hy) i j)
      (isZeroHomogOnCone_dnGamma (by norm_num) hH)
      (fun y hy j => dnGamma_tangent H hy j)
      (fun y hy => dnGamma_trace_eq_zero H hy) hx hr2).2.1,
    dtWithin_dnPsiDiv_eq hH.cn x hx_cone]
  unfold dnPsiDiv
  ring

/-- **Identity 5 (`(L_+, P_i)` outgoing shift equation)** on `UnitRadiusDoubleConeSlice`. -/
theorem linearizedRicciWithin_out_proj_unit {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 2 H) (i : Fin 3) :
    ∀ x ∈ UnitRadiusDoubleConeSlice,
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x)
        (outgoingNullGen x) (sphereProjVec i x) =
        -(1 / 4 : ℝ) * (1 - x 0 ^ 2) * dt2Within (dnShift H i) x -
          dtWithin (dnShift H i) x + (1 / 2 : ℝ) * dnShift H i x +
          (1 / 2 : ℝ) * so3DerivWithin i (dnPsiCurl H) x -
          (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnAlpha H)) x +
          2 * sphereProjDerivWithin i (dnAlpha H) x -
          (1 / 4 : ℝ) * (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnTrG H)) x -
          (1 / 4 : ℝ) * (1 + x 0) * sphereProjDerivWithin i (dtWithin (dnQvv H)) x +
          (1 / 2 : ℝ) * (1 - x 0) *
            ∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (dnGamma H k i)) x := by
  have c0 : ContinuousOn (fun x : Spacetime4 => x 0) SelfSimilarDoubleCone :=
    (contDiffOn_coord 0 0).continuousOn
  have hcont_rhs : ContinuousOn
      (fun x => -(1 / 4 : ℝ) * (1 - x 0 ^ 2) * dt2Within (dnShift H i) x -
        dtWithin (dnShift H i) x + (1 / 2 : ℝ) * dnShift H i x +
        (1 / 2 : ℝ) * so3DerivWithin i (dnPsiCurl H) x -
        (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnAlpha H)) x +
        2 * sphereProjDerivWithin i (dnAlpha H) x -
        (1 / 4 : ℝ) * (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnTrG H)) x -
        (1 / 4 : ℝ) * (1 + x 0) * sphereProjDerivWithin i (dtWithin (dnQvv H)) x +
        (1 / 2 : ℝ) * (1 - x 0) *
          ∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (dnGamma H k i)) x)
      SelfSimilarDoubleCone := by
    refine (((((((((continuousOn_const.mul (continuousOn_const.sub (c0.pow 2))).mul
        (contDiffOn_dt2Within (n := 0) (contDiffOn_dnShift hH.cn i)).continuousOn).sub
      (contDiffOn_dtWithin (n := 0) ((contDiffOn_dnShift hH.cn i).of_le (by norm_num))).continuousOn).add
      (continuousOn_const.mul (contDiffOn_dnShift hH.cn i).continuousOn)).add
      (continuousOn_const.mul (contDiffOn_so3DerivWithin (n := 0) i (contDiffOn_dnPsiCurl (n := 1) hH.cn)).continuousOn)).sub
      ((continuousOn_const.sub c0).mul
        (contDiffOn_sphereProjDerivWithin (n := 0) i (contDiffOn_dtWithin (n := 1) (contDiffOn_dnAlpha hH.cn))).continuousOn)).add
      (continuousOn_const.mul
        (contDiffOn_sphereProjDerivWithin (n := 0) i ((contDiffOn_dnAlpha hH.cn).of_le (by norm_num))).continuousOn)).sub
      ((continuousOn_const.mul (continuousOn_const.sub c0)).mul
        (contDiffOn_sphereProjDerivWithin (n := 0) i (contDiffOn_dtWithin (n := 1) (contDiffOn_dnTrG hH.cn))).continuousOn)).sub
      ((continuousOn_const.mul (continuousOn_const.add c0)).mul
        (contDiffOn_sphereProjDerivWithin (n := 0) i (contDiffOn_dtWithin (n := 1) (contDiffOn_dnQvv hH.cn))).continuousOn)).add
      ((continuousOn_const.mul (continuousOn_const.sub c0)).mul
        (continuousOn_finsetSum Finset.univ fun k _ =>
          (contDiffOn_sphereProjDerivWithin (n := 0) k
            (contDiffOn_dtWithin (n := 1) (contDiffOn_dnGamma hH.cn k i))).continuousOn))
  refine eqOn_unitRadiusDoubleConeSlice_of_interior
    (contDiffOn_bilinearEval (contDiffOn_linearizedRicciWithin_entry (n := 0) hH.cn)
      (contDiffOn_outgoingNullGen 0) (contDiffOn_sphereProjVec 0 i)).continuousOn
    hcont_rhs ?_
  intro x hx hr2
  have hx_cone := selfSimilarDoubleConeInterior_subset hx
  rw [perturbation_five_sectors_ricci_add hH hx_cone,
    (sectorAlpha_ricci_interior_unit (contDiffOn_dnAlpha hH.cn)
      (isZeroHomogOnCone_dnAlpha (by norm_num) hH) hx hr2).2.2.1 i,
    (sectorQvv_ricci_interior_unit (contDiffOn_dnQvv hH.cn)
      (isZeroHomogOnCone_dnQvv (by norm_num) hH) hx hr2).2.2.1 i,
    (sectorShift_ricci_interior_unit (contDiffOn_dnShift hH.cn)
      (isZeroHomogOnCone_dnShift (by norm_num) hH) (fun y hy => dnShift_tangent H hy) hx hr2).2.2.1 i,
    (sectorTrG_ricci_interior_unit (contDiffOn_dnTrG hH.cn)
      (isZeroHomogOnCone_dnTrG (by norm_num) hH) hx hr2).2.2.1 i,
    (sectorGamma_ricci_interior_unit (contDiffOn_dnGamma hH.cn)
      (fun y hy a b => dnGamma_symm (hH.symm y hy) a b)
      (isZeroHomogOnCone_dnGamma (by norm_num) hH)
      (fun y hy j => dnGamma_tangent H hy j)
      (fun y hy => dnGamma_trace_eq_zero H hy) hx hr2).2.2.1 i]
  unfold dnPsiCurl
  ring

/-- **Identity 5' (`(L_-, P_i)` incoming shift equation)** on `UnitRadiusDoubleConeSlice`. -/
theorem linearizedRicciWithin_in_proj_unit {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 2 H) (i : Fin 3) :
    ∀ x ∈ UnitRadiusDoubleConeSlice,
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x)
        (incomingNullGen x) (sphereProjVec i x) =
        (1 / 4 : ℝ) * (1 + x 0) ^ 2 * dt2Within (dnShift H i) x -
          (1 / 2 : ℝ) * dnShift H i x -
          (1 + x 0) * sphereProjDerivWithin i (dtWithin (dnAlpha H)) x -
          2 * sphereProjDerivWithin i (dnAlpha H) x -
          (1 / 4 : ℝ) * (1 + x 0) * sphereProjDerivWithin i (dtWithin (dnTrG H)) x +
          (1 / 2 : ℝ) * (1 + x 0) *
            ∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (dnGamma H k i)) x := by
  have c0 : ContinuousOn (fun x : Spacetime4 => x 0) SelfSimilarDoubleCone :=
    (contDiffOn_coord 0 0).continuousOn
  have hcont_rhs : ContinuousOn
      (fun x => (1 / 4 : ℝ) * (1 + x 0) ^ 2 * dt2Within (dnShift H i) x -
        (1 / 2 : ℝ) * dnShift H i x -
        (1 + x 0) * sphereProjDerivWithin i (dtWithin (dnAlpha H)) x -
        2 * sphereProjDerivWithin i (dnAlpha H) x -
        (1 / 4 : ℝ) * (1 + x 0) * sphereProjDerivWithin i (dtWithin (dnTrG H)) x +
        (1 / 2 : ℝ) * (1 + x 0) *
          ∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (dnGamma H k i)) x)
      SelfSimilarDoubleCone := by
    refine ((((((continuousOn_const.mul ((continuousOn_const.add c0).pow 2)).mul
        (contDiffOn_dt2Within (n := 0) (contDiffOn_dnShift hH.cn i)).continuousOn).sub
      (continuousOn_const.mul (contDiffOn_dnShift hH.cn i).continuousOn)).sub
      ((continuousOn_const.add c0).mul
        (contDiffOn_sphereProjDerivWithin (n := 0) i (contDiffOn_dtWithin (n := 1) (contDiffOn_dnAlpha hH.cn))).continuousOn)).sub
      (continuousOn_const.mul
        (contDiffOn_sphereProjDerivWithin (n := 0) i ((contDiffOn_dnAlpha hH.cn).of_le (by norm_num))).continuousOn)).sub
      ((continuousOn_const.mul (continuousOn_const.add c0)).mul
        (contDiffOn_sphereProjDerivWithin (n := 0) i (contDiffOn_dtWithin (n := 1) (contDiffOn_dnTrG hH.cn))).continuousOn)).add
      ((continuousOn_const.mul (continuousOn_const.add c0)).mul
        (continuousOn_finsetSum Finset.univ fun k _ =>
          (contDiffOn_sphereProjDerivWithin (n := 0) k
            (contDiffOn_dtWithin (n := 1) (contDiffOn_dnGamma hH.cn k i))).continuousOn))
  refine eqOn_unitRadiusDoubleConeSlice_of_interior
    (contDiffOn_bilinearEval (contDiffOn_linearizedRicciWithin_entry (n := 0) hH.cn)
      (contDiffOn_incomingNullGen 0) (contDiffOn_sphereProjVec 0 i)).continuousOn
    hcont_rhs ?_
  intro x hx hr2
  have hx_cone := selfSimilarDoubleConeInterior_subset hx
  rw [perturbation_five_sectors_ricci_add hH hx_cone,
    (sectorAlpha_ricci_interior_unit (contDiffOn_dnAlpha hH.cn)
      (isZeroHomogOnCone_dnAlpha (by norm_num) hH) hx hr2).2.2.2.1 i,
    (sectorQvv_ricci_interior_unit (contDiffOn_dnQvv hH.cn)
      (isZeroHomogOnCone_dnQvv (by norm_num) hH) hx hr2).2.2.2.1 i,
    (sectorShift_ricci_interior_unit (contDiffOn_dnShift hH.cn)
      (isZeroHomogOnCone_dnShift (by norm_num) hH) (fun y hy => dnShift_tangent H hy) hx hr2).2.2.2.1 i,
    (sectorTrG_ricci_interior_unit (contDiffOn_dnTrG hH.cn)
      (isZeroHomogOnCone_dnTrG (by norm_num) hH) hx hr2).2.2.2.1 i,
    (sectorGamma_ricci_interior_unit (contDiffOn_dnGamma hH.cn)
      (fun y hy a b => dnGamma_symm (hH.symm y hy) a b)
      (isZeroHomogOnCone_dnGamma (by norm_num) hH)
      (fun y hy j => dnGamma_tangent H hy j)
      (fun y hy => dnGamma_trace_eq_zero H hy) hx hr2).2.2.2.1 i]
  ring

/-- **Cross-null `(L_-, L_+)` equation** on `UnitRadiusDoubleConeSlice`. -/
theorem linearizedRicciWithin_in_out_unit {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 2 H) :
    ∀ x ∈ UnitRadiusDoubleConeSlice,
      bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x)
        (incomingNullGen x) (outgoingNullGen x) =
        -2 * (1 - x 0 ^ 2) * dt2Within (dnAlpha H) x +
          4 * x 0 * dtWithin (dnAlpha H) x + 2 * sphereLapWithin (dnAlpha H) x -
          (1 / 2 : ℝ) * (1 - x 0 ^ 2) * dt2Within (dnTrG H) x -
          (1 / 2 : ℝ) * (1 + x 0) * dtWithin (dnPsiDiv H) x +
          (1 / 2 : ℝ) * dnPsiDiv H x -
          (1 / 4 : ℝ) * (1 + x 0) ^ 2 * dt2Within (dnQvv H) x := by
  have c0 : ContinuousOn (fun x : Spacetime4 => x 0) SelfSimilarDoubleCone :=
    (contDiffOn_coord 0 0).continuousOn
  have hcont_rhs : ContinuousOn
      (fun x => -2 * (1 - x 0 ^ 2) * dt2Within (dnAlpha H) x +
        4 * x 0 * dtWithin (dnAlpha H) x + 2 * sphereLapWithin (dnAlpha H) x -
        (1 / 2 : ℝ) * (1 - x 0 ^ 2) * dt2Within (dnTrG H) x -
        (1 / 2 : ℝ) * (1 + x 0) * dtWithin (dnPsiDiv H) x +
        (1 / 2 : ℝ) * dnPsiDiv H x -
        (1 / 4 : ℝ) * (1 + x 0) ^ 2 * dt2Within (dnQvv H) x)
      SelfSimilarDoubleCone := by
    refine (((((((continuousOn_const.mul (continuousOn_const.sub (c0.pow 2))).mul
        (contDiffOn_dt2Within (n := 0) (contDiffOn_dnAlpha hH.cn)).continuousOn).add
      ((continuousOn_const.mul c0).mul
        (contDiffOn_dtWithin (n := 0) ((contDiffOn_dnAlpha hH.cn).of_le (by norm_num))).continuousOn)).add
      (continuousOn_const.mul
        (contDiffOn_sphereLapWithin (n := 0) (contDiffOn_dnAlpha hH.cn)).continuousOn)).sub
      ((continuousOn_const.mul (continuousOn_const.sub (c0.pow 2))).mul
        (contDiffOn_dt2Within (n := 0) (contDiffOn_dnTrG hH.cn)).continuousOn)).sub
      ((continuousOn_const.mul (continuousOn_const.add c0)).mul
        (contDiffOn_dtWithin (n := 0) (contDiffOn_dnPsiDiv (n := 1) hH.cn)).continuousOn)).add
      (continuousOn_const.mul (contDiffOn_dnPsiDiv (n := 1) hH.cn).continuousOn)).sub
      ((continuousOn_const.mul ((continuousOn_const.add c0).pow 2)).mul
        (contDiffOn_dt2Within (n := 0) (contDiffOn_dnQvv hH.cn)).continuousOn)
  refine eqOn_unitRadiusDoubleConeSlice_of_interior
    (contDiffOn_bilinearEval (contDiffOn_linearizedRicciWithin_entry (n := 0) hH.cn)
      (contDiffOn_incomingNullGen 0) (contDiffOn_outgoingNullGen 0)).continuousOn
    hcont_rhs ?_
  intro x hx hr2
  have hx_cone := selfSimilarDoubleConeInterior_subset hx
  rw [perturbation_five_sectors_ricci_add hH hx_cone,
    (sectorAlpha_ricci_interior_unit (contDiffOn_dnAlpha hH.cn)
      (isZeroHomogOnCone_dnAlpha (by norm_num) hH) hx hr2).2.2.2.2.1,
    (sectorQvv_ricci_interior_unit (contDiffOn_dnQvv hH.cn)
      (isZeroHomogOnCone_dnQvv (by norm_num) hH) hx hr2).2.2.2.2.1,
    (sectorShift_ricci_interior_unit (contDiffOn_dnShift hH.cn)
      (isZeroHomogOnCone_dnShift (by norm_num) hH) (fun y hy => dnShift_tangent H hy) hx hr2).2.2.2.2.1,
    (sectorTrG_ricci_interior_unit (contDiffOn_dnTrG hH.cn)
      (isZeroHomogOnCone_dnTrG (by norm_num) hH) hx hr2).2.2.2.2.1,
    (sectorGamma_ricci_interior_unit (contDiffOn_dnGamma hH.cn)
      (fun y hy a b => dnGamma_symm (hH.symm y hy) a b)
      (isZeroHomogOnCone_dnGamma (by norm_num) hH)
      (fun y hy j => dnGamma_tangent H hy j)
      (fun y hy => dnGamma_trace_eq_zero H hy) hx hr2).2.2.2.2.1,
    dtWithin_dnPsiDiv_eq hH.cn x hx_cone]
  unfold dnPsiDiv
  ring

/-- **Sphere-trace `∑_k (P_k, P_k)` equation** on `UnitRadiusDoubleConeSlice`. -/
theorem linearizedRicciWithin_sphereTrace_unit {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 2 H) :
    ∀ x ∈ UnitRadiusDoubleConeSlice,
      (∑ k : Fin 3, bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x)
        (sphereProjVec k x) (sphereProjVec k x)) =
        (1 / 2 : ℝ) * (1 - x 0 ^ 2) * dt2Within (dnTrG H) x +
          x 0 * dtWithin (dnTrG H) x - dnTrG H x -
          (1 / 2 : ℝ) * sphereLapWithin (dnTrG H) x +
          4 * dnAlpha H x - 2 * sphereLapWithin (dnAlpha H) x +
          (1 / 2 : ℝ) * dnQvv H x - (1 / 2 : ℝ) * (1 + x 0) * dtWithin (dnQvv H) x +
          (1 / 2 : ℝ) * (1 + x 0) * dtWithin (dnPsiDiv H) x -
          (3 / 2 : ℝ) * dnPsiDiv H x +
          ∑ j : Fin 3, ∑ k : Fin 3,
            partialDerivWithin SelfSimilarDoubleCone
              (partialDerivWithin SelfSimilarDoubleCone (dnGamma H k j) k.succ) j.succ x := by
  have c0 : ContinuousOn (fun x : Spacetime4 => x 0) SelfSimilarDoubleCone :=
    (contDiffOn_coord 0 0).continuousOn
  have hcont_rhs : ContinuousOn
      (fun x => (1 / 2 : ℝ) * (1 - x 0 ^ 2) * dt2Within (dnTrG H) x +
        x 0 * dtWithin (dnTrG H) x - dnTrG H x -
        (1 / 2 : ℝ) * sphereLapWithin (dnTrG H) x +
        4 * dnAlpha H x - 2 * sphereLapWithin (dnAlpha H) x +
        (1 / 2 : ℝ) * dnQvv H x - (1 / 2 : ℝ) * (1 + x 0) * dtWithin (dnQvv H) x +
        (1 / 2 : ℝ) * (1 + x 0) * dtWithin (dnPsiDiv H) x -
        (3 / 2 : ℝ) * dnPsiDiv H x +
        ∑ j : Fin 3, ∑ k : Fin 3,
          partialDerivWithin SelfSimilarDoubleCone
            (partialDerivWithin SelfSimilarDoubleCone (dnGamma H k j) k.succ) j.succ x)
      SelfSimilarDoubleCone := by
    refine (((((((((((continuousOn_const.mul (continuousOn_const.sub (c0.pow 2))).mul
        (contDiffOn_dt2Within (n := 0) (contDiffOn_dnTrG hH.cn)).continuousOn).add
      (c0.mul (contDiffOn_dtWithin (n := 0) ((contDiffOn_dnTrG hH.cn).of_le (by norm_num))).continuousOn)).sub
      ((contDiffOn_dnTrG hH.cn).continuousOn)).sub
      (continuousOn_const.mul (contDiffOn_sphereLapWithin (n := 0) (contDiffOn_dnTrG hH.cn)).continuousOn)).add
      (continuousOn_const.mul (contDiffOn_dnAlpha hH.cn).continuousOn)).sub
      (continuousOn_const.mul (contDiffOn_sphereLapWithin (n := 0) (contDiffOn_dnAlpha hH.cn)).continuousOn)).add
      (continuousOn_const.mul (contDiffOn_dnQvv hH.cn).continuousOn)).sub
      ((continuousOn_const.mul (continuousOn_const.add c0)).mul
        (contDiffOn_dtWithin (n := 0) ((contDiffOn_dnQvv hH.cn).of_le (by norm_num))).continuousOn)).add
      ((continuousOn_const.mul (continuousOn_const.add c0)).mul
        (contDiffOn_dtWithin (n := 0) (contDiffOn_dnPsiDiv (n := 1) hH.cn)).continuousOn)).sub
      (continuousOn_const.mul (contDiffOn_dnPsiDiv (n := 1) hH.cn).continuousOn)).add
      (continuousOn_finsetSum Finset.univ fun j _ => continuousOn_finsetSum Finset.univ fun k _ =>
        (contDiffOn_partialDerivWithin_succ (n := 0)
          (contDiffOn_partialDerivWithin_succ (n := 1) (contDiffOn_dnGamma hH.cn k j) k.succ)
          j.succ).continuousOn)
  refine eqOn_unitRadiusDoubleConeSlice_of_interior
    (continuousOn_finsetSum Finset.univ fun k _ =>
      (contDiffOn_bilinearEval (contDiffOn_linearizedRicciWithin_entry (n := 0) hH.cn)
        (contDiffOn_sphereProjVec 0 k) (contDiffOn_sphereProjVec 0 k)).continuousOn)
    hcont_rhs ?_
  intro x hx hr2
  have hx_cone := selfSimilarDoubleConeInterior_subset hx
  have hsum : (∑ k : Fin 3, bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x)
      (sphereProjVec k x) (sphereProjVec k x)) =
      (∑ k : Fin 3, bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone (sectorAlpha (dnAlpha H)) x)
        (sphereProjVec k x) (sphereProjVec k x)) +
      (∑ k : Fin 3, bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone (sectorQvv (dnQvv H)) x)
        (sphereProjVec k x) (sphereProjVec k x)) +
      (∑ k : Fin 3, bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone (sectorShift (dnShift H)) x)
        (sphereProjVec k x) (sphereProjVec k x)) +
      (∑ k : Fin 3, bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone (sectorTrG (dnTrG H)) x)
        (sphereProjVec k x) (sphereProjVec k x)) +
      (∑ k : Fin 3, bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone (sectorGamma (dnGamma H)) x)
        (sphereProjVec k x) (sphereProjVec k x)) := by
    simp only [Fin.sum_univ_three, perturbation_five_sectors_ricci_add hH hx_cone]
    ring
  rw [hsum,
    (sectorAlpha_ricci_interior_unit (contDiffOn_dnAlpha hH.cn)
      (isZeroHomogOnCone_dnAlpha (by norm_num) hH) hx hr2).2.2.2.2.2,
    (sectorQvv_ricci_interior_unit (contDiffOn_dnQvv hH.cn)
      (isZeroHomogOnCone_dnQvv (by norm_num) hH) hx hr2).2.2.2.2.2,
    (sectorShift_ricci_interior_unit (contDiffOn_dnShift hH.cn)
      (isZeroHomogOnCone_dnShift (by norm_num) hH) (fun y hy => dnShift_tangent H hy) hx hr2).2.2.2.2.2,
    (sectorTrG_ricci_interior_unit (contDiffOn_dnTrG hH.cn)
      (isZeroHomogOnCone_dnTrG (by norm_num) hH) hx hr2).2.2.2.2.2,
    (sectorGamma_ricci_interior_unit (contDiffOn_dnGamma hH.cn)
      (fun y hy a b => dnGamma_symm (hH.symm y hy) a b)
      (isZeroHomogOnCone_dnGamma (by norm_num) hH)
      (fun y hy j => dnGamma_tangent H hy j)
      (fun y hy => dnGamma_trace_eq_zero H hy) hx hr2).2.2.2.2.2,
    dtWithin_dnPsiDiv_eq hH.cn x hx_cone]
  unfold dnPsiDiv
  ring

/-- Decoupled shift identity for `dnCombinedShiftRic H i` on `UnitRadiusDoubleConeSlice`. -/
theorem dnCombinedShiftRic_eq_unit {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 2 H) (i : Fin 3)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) :
    dnCombinedShiftRic H i x =
      (1 + x 0) * (1 - x 0 ^ 2) * dt2Within (dnShift H i) x +
        2 * (1 + x 0) * dtWithin (dnShift H i) x - 2 * dnShift H i x -
        (1 + x 0) * so3DerivWithin i (dnPsiCurl H) x -
        8 * sphereProjDerivWithin i (dnAlpha H) x +
        (1 / 2 : ℝ) * (1 + x 0) ^ 2 * sphereProjDerivWithin i (dtWithin (dnQvv H)) x := by
  unfold dnCombinedShiftRic
  rw [linearizedRicciWithin_in_proj_unit hH i x hx,
    linearizedRicciWithin_out_proj_unit hH i x hx]
  ring

/-- Polynomial Spin-2 divergence identity on `UnitRadiusDoubleConeSlice`: forming
`(1 + x₀) DRic(L_+, P_i) + (1 - x₀) DRic(L_-, P_i)` cancels `dt2Within (dnShift H i)` identically
and isolates `(1 - x₀²) ∑_k P_k(∂_t γ_{ki})`. -/
theorem linearizedRicciWithin_spin2_div_unit {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 2 H) (i : Fin 3)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) :
    (1 - x 0 ^ 2) * (∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (dnGamma H k i)) x) =
      (1 + x 0) * bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x)
          (outgoingNullGen x) (sphereProjVec i x) +
        (1 - x 0) * bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H x)
          (incomingNullGen x) (sphereProjVec i x) +
        (1 + x 0) * dtWithin (dnShift H i) x - x 0 * dnShift H i x -
        (1 / 2 : ℝ) * (1 + x 0) * so3DerivWithin i (dnPsiCurl H) x +
        2 * (1 - x 0 ^ 2) * sphereProjDerivWithin i (dtWithin (dnAlpha H)) x -
        4 * x 0 * sphereProjDerivWithin i (dnAlpha H) x +
        (1 / 2 : ℝ) * (1 - x 0 ^ 2) * sphereProjDerivWithin i (dtWithin (dnTrG H)) x +
        (1 / 4 : ℝ) * (1 + x 0) ^ 2 * sphereProjDerivWithin i (dtWithin (dnQvv H)) x := by
  rw [linearizedRicciWithin_out_proj_unit hH i x hx,
    linearizedRicciWithin_in_proj_unit hH i x hx]
  ring

/-- Tangential `dtWithin` congruence on `UnitRadiusDoubleConeSlice`: two `C¹` functions on
`SelfSimilarDoubleCone` agreeing on `UnitRadiusDoubleConeSlice` have identical `dtWithin` on
`UnitRadiusDoubleConeSlice`. -/
theorem dtWithin_congr_unitSlice {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    (hEq : ∀ y ∈ UnitRadiusDoubleConeSlice, A y = B y) :
    ∀ x ∈ UnitRadiusDoubleConeSlice, dtWithin A x = dtWithin B x := by
  refine eqOn_unitRadiusDoubleConeSlice_of_interior
    (contDiffOn_dtWithin (n := 0) hA).continuousOn
    (contDiffOn_dtWithin (n := 0) hB).continuousOn ?_
  intro x hx hr2
  have hlt1 : |x 0| < 1 := by
    have h : x 0 ^ 2 < spatialRadiusSq x := hx.2
    rw [hr2, ← sq_abs] at h
    nlinarith [abs_nonneg (x 0)]
  let γ : ℝ → Spacetime4 := fun t => fin4Select t (x 1) (x 2) (x 3)
  have hγ_x : γ (x 0) = x := by
    ext μ; fin_cases μ <;> rfl
  have hγ_deriv : HasDerivAt γ (Pi.single 0 (1 : ℝ)) (x 0) := by
    rw [hasDerivAt_pi]
    intro μ
    fin_cases μ
    · simpa [γ] using hasDerivAt_id' (x 0)
    · simpa [γ] using hasDerivAt_const (x 0) (x 1)
    · simpa [γ] using hasDerivAt_const (x 0) (x 2)
    · simpa [γ] using hasDerivAt_const (x 0) (x 3)
  have hA_diff : DifferentiableAt ℝ A (γ (x 0)) := by
    rw [hγ_x]
    exact (hA.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)).differentiableAt
      one_ne_zero
  have hB_diff : DifferentiableAt ℝ B (γ (x 0)) := by
    rw [hγ_x]
    exact (hB.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)).differentiableAt
      one_ne_zero
  have hdA : HasDerivAt (A ∘ γ) (dtWithin A x) (x 0) := by
    have h := hA_diff.hasFDerivAt.comp_hasDerivAt (x 0) hγ_deriv
    rw [hγ_x] at h
    simpa [dtWithin, partialDerivWithin_eq_partialDeriv_on_interior A 0 hx, partialDeriv] using h
  have hdB : HasDerivAt (B ∘ γ) (dtWithin B x) (x 0) := by
    have h := hB_diff.hasFDerivAt.comp_hasDerivAt (x 0) hγ_deriv
    rw [hγ_x] at h
    simpa [dtWithin, partialDerivWithin_eq_partialDeriv_on_interior B 0 hx, partialDeriv] using h
  have hev : (A ∘ γ) =ᶠ[𝓝 (x 0)] (B ∘ γ) := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hlt1).1 (abs_lt.mp hlt1).2] with t ht
    have hγ_mem : γ t ∈ UnitRadiusDoubleConeSlice := by
      refine ⟨by simpa [spatialRadiusSq, γ] using hr2, abs_le.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩⟩
    exact hEq (γ t) hγ_mem
  exact (hdA.congr_of_eventuallyEq hev.symm |> fun h => hdB.unique h).symm

/-- Tangential `so3DerivWithin` congruence on `UnitRadiusDoubleConeSlice`. -/
theorem so3DerivWithin_congr_unitSlice (k : Fin 3) {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    (hEq : ∀ y ∈ UnitRadiusDoubleConeSlice, A y = B y) :
    ∀ x ∈ UnitRadiusDoubleConeSlice, so3DerivWithin k A x = so3DerivWithin k B x := by
  refine eqOn_unitRadiusDoubleConeSlice_of_interior
    (contDiffOn_so3DerivWithin (n := 0) k hA).continuousOn
    (contDiffOn_so3DerivWithin (n := 0) k hB).continuousOn ?_
  intro x hx hr2
  have hx_slice : x ∈ UnitRadiusDoubleConeSlice := by
    refine ⟨hr2, ?_⟩
    have h : x 0 ^ 2 < spatialRadiusSq x := hx.2
    rw [hr2, ← sq_abs] at h
    nlinarith [abs_nonneg (x 0)]
  let γ : ℝ → Spacetime4 := fun θ =>
    fin3Select
      (fin4Select (x 0) (x 1) (Real.cos θ * x 2 - Real.sin θ * x 3)
        (Real.sin θ * x 2 + Real.cos θ * x 3))
      (fin4Select (x 0) (Real.cos θ * x 1 + Real.sin θ * x 3) (x 2)
        (-Real.sin θ * x 1 + Real.cos θ * x 3))
      (fin4Select (x 0) (Real.cos θ * x 1 - Real.sin θ * x 2)
        (Real.sin θ * x 1 + Real.cos θ * x 2) (x 3)) k
  have hγ_0 : γ 0 = x := by
    ext μ
    fin_cases k <;> fin_cases μ <;> simp [γ, fin3Select]
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ UnitRadiusDoubleConeSlice := by
    intro θ
    have hsc := Real.sin_sq_add_cos_sq θ
    have hr2_eq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := hr2
    fin_cases k
    · refine ⟨?_, hx_slice.2⟩
      dsimp [spatialRadiusSq, γ, fin3Select]
      linear_combination (x 2 ^ 2 + x 3 ^ 2) * hsc + hr2_eq
    · refine ⟨?_, hx_slice.2⟩
      dsimp [spatialRadiusSq, γ, fin3Select]
      linear_combination (x 1 ^ 2 + x 3 ^ 2) * hsc + hr2_eq
    · refine ⟨?_, hx_slice.2⟩
      dsimp [spatialRadiusSq, γ, fin3Select]
      linear_combination (x 1 ^ 2 + x 2 ^ 2) * hsc + hr2_eq
  have hγ_deriv : HasDerivAt γ (so3Gen k x) 0 := by
    rw [hasDerivAt_pi]
    intro μ
    fin_cases k <;> fin_cases μ <;>
      simp only [γ, fin3Select, fin3_mk_zero, fin3_mk_one, fin3_mk_two,
        fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
        so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    all_goals
      try exact hasDerivAt_const 0 _
    · convert ((Real.hasDerivAt_cos 0).mul_const (x 2)).sub
        ((Real.hasDerivAt_sin 0).mul_const (x 3)) using 1; simp
    · convert ((Real.hasDerivAt_sin 0).mul_const (x 2)).add
        ((Real.hasDerivAt_cos 0).mul_const (x 3)) using 1; simp
    · convert ((Real.hasDerivAt_cos 0).mul_const (x 1)).add
        ((Real.hasDerivAt_sin 0).mul_const (x 3)) using 1; simp
    · convert ((Real.hasDerivAt_sin 0).neg.mul_const (x 1)).add
        ((Real.hasDerivAt_cos 0).mul_const (x 3)) using 1; simp
    · convert ((Real.hasDerivAt_cos 0).mul_const (x 1)).sub
        ((Real.hasDerivAt_sin 0).mul_const (x 2)) using 1; simp
    · convert ((Real.hasDerivAt_sin 0).mul_const (x 1)).add
        ((Real.hasDerivAt_cos 0).mul_const (x 2)) using 1; simp
  have hA_diff : DifferentiableAt ℝ A (γ 0) := by
    rw [hγ_0]
    exact (hA.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)).differentiableAt
      one_ne_zero
  have hB_diff : DifferentiableAt ℝ B (γ 0) := by
    rw [hγ_0]
    exact (hB.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)).differentiableAt
      one_ne_zero
  have hval_eq : ∀ G : Spacetime4 → ℝ, DifferentiableAt ℝ G x →
      (fderiv ℝ G x) (so3Gen k x) = so3DerivWithin k G x := by
    intro G _
    rw [so3DerivWithin_eq_so3Deriv_on_interior k G hx]
    unfold so3Deriv partialDeriv
    have hdecomp : so3Gen k x = ∑ α : Fin 4, (so3Gen k x α) • Pi.single α (1 : ℝ) := by
      ext μ; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hdA : HasDerivAt (A ∘ γ) (so3DerivWithin k A x) 0 := by
    have h := hA_diff.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    rw [hγ_0, hval_eq A (by rwa [hγ_0] at hA_diff)] at h
    exact h
  have hdB : HasDerivAt (B ∘ γ) (so3DerivWithin k B x) 0 := by
    have h := hB_diff.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    rw [hγ_0, hval_eq B (by rwa [hγ_0] at hB_diff)] at h
    exact h
  have hfn_eq : A ∘ γ = B ∘ γ := funext fun θ => hEq (γ θ) (hγ_mem θ)
  rw [hfn_eq] at hdA
  exact hdA.unique hdB

/-- Tangential `sphereProjDerivWithin` congruence on `UnitRadiusDoubleConeSlice`. -/
theorem sphereProjDerivWithin_congr_unitSlice (i : Fin 3) {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    (hEq : ∀ y ∈ UnitRadiusDoubleConeSlice, A y = B y) :
    ∀ x ∈ UnitRadiusDoubleConeSlice,
      sphereProjDerivWithin i A x = sphereProjDerivWithin i B x := by
  intro x hx
  have hx_sp : x ∈ SpatialNonzero :=
    (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx).1
  rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i A hx_sp,
    sphereProjDerivWithin_eq_cross_so3DerivWithin i B hx_sp]
  fin_cases i <;>
    simp only [so3DerivWithin_congr_unitSlice _ hA hB hEq x hx]

/-- Tangential `sphereLapWithin` congruence on `UnitRadiusDoubleConeSlice`. -/
theorem sphereLapWithin_congr_unitSlice {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 2 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 2 B SelfSimilarDoubleCone)
    (hEq : ∀ y ∈ UnitRadiusDoubleConeSlice, A y = B y) :
    ∀ x ∈ UnitRadiusDoubleConeSlice, sphereLapWithin A x = sphereLapWithin B x := by
  intro x hx
  have h1 : ∀ k : Fin 3, ∀ y ∈ UnitRadiusDoubleConeSlice,
      so3DerivWithin k A y = so3DerivWithin k B y := fun k =>
    so3DerivWithin_congr_unitSlice k (hA.of_le (by norm_num)) (hB.of_le (by norm_num)) hEq
  unfold sphereLapWithin
  refine Finset.sum_congr rfl fun k _ => ?_
  exact so3DerivWithin_congr_unitSlice k
    (contDiffOn_so3DerivWithin (n := 1) k hA)
    (contDiffOn_so3DerivWithin (n := 1) k hB) (h1 k) x hx

/-- Commutation of `so3DerivWithin k` and `dt2Within` on `SelfSimilarDoubleCone` for `C³` scalars. -/
theorem so3DerivWithin_comm_dt2 (k : Fin 3) {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 3 F SelfSimilarDoubleCone) :
    ∀ x ∈ SelfSimilarDoubleCone,
      so3DerivWithin k (dt2Within F) x = dt2Within (so3DerivWithin k F) x := by
  intro x hx
  have hF2 : ContDiffOn ℝ 2 F SelfSimilarDoubleCone := hF.of_le (by norm_num)
  change so3DerivWithin k (dtWithin (dtWithin F)) x = dtWithin (dtWithin (so3DerivWithin k F)) x
  rw [so3DerivWithin_comm_dtWithin k (contDiffOn_dtWithin (n := 2) hF) x hx]
  exact dtWithin_cone_congr (fun y hy => so3DerivWithin_comm_dtWithin k hF2 y hy) hx

private theorem so3DerivWithin_lie_comm {G : Spacetime4 → ℝ}
    (hG : ContDiffOn ℝ 2 G SelfSimilarDoubleCone) :
    (∀ x ∈ SelfSimilarDoubleCone,
      so3DerivWithin 0 (so3DerivWithin 1 G) x - so3DerivWithin 1 (so3DerivWithin 0 G) x =
        -so3DerivWithin 2 G x) ∧
    (∀ x ∈ SelfSimilarDoubleCone,
      so3DerivWithin 1 (so3DerivWithin 2 G) x - so3DerivWithin 2 (so3DerivWithin 1 G) x =
        -so3DerivWithin 0 G x) ∧
    (∀ x ∈ SelfSimilarDoubleCone,
      so3DerivWithin 2 (so3DerivWithin 0 G) x - so3DerivWithin 0 (so3DerivWithin 2 G) x =
        -so3DerivWithin 1 G x) := by
  have hcheck : ∀ (a b c : Fin 3),
      ((a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1)) →
      ∀ x ∈ SelfSimilarDoubleCone,
        so3DerivWithin a (so3DerivWithin b G) x - so3DerivWithin b (so3DerivWithin a G) x =
          -so3DerivWithin c G x := by
    intro a b c habc
    refine eqOn_selfSimilarDoubleCone_of_interior
      ((contDiffOn_so3DerivWithin (n := 0) a (contDiffOn_so3DerivWithin (n := 1) b hG)).continuousOn.sub
        (contDiffOn_so3DerivWithin (n := 0) b (contDiffOn_so3DerivWithin (n := 1) a hG)).continuousOn)
      (contDiffOn_so3DerivWithin (n := 0) c (hG.of_le (by norm_num))).continuousOn.neg ?_
    intro x hx
    have hGc2 : ContDiffAt ℝ 2 G x :=
      hG.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
    have JG : HasJet2At x G (Jet2Val.ofScalarSymm G x) := HasJet2At.of_c2_symm hGc2
    have hO_ev : ∀ k : Fin 3, so3DerivWithin k G =ᶠ[𝓝 x] so3Deriv k G := fun k => by
      filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
      exact so3DerivWithin_eq_so3Deriv_on_interior k G hy
    have hOO : ∀ p q : Fin 3,
        so3DerivWithin p (so3DerivWithin q G) x = so3Deriv p (so3Deriv q G) x := by
      intro p q
      rw [so3DerivWithin_eq_so3Deriv_on_interior p _ hx]
      unfold so3Deriv
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1; rw [partialDeriv, (hO_ev q).fderiv_eq]; rfl
    rw [hOO a b, hOO b a, so3DerivWithin_eq_so3Deriv_on_interior c G hx]
    have ho0 : so3Deriv 0 G = fun z => -z 3 * partialDeriv G 2 z + z 2 * partialDeriv G 3 z := by
      funext z; simp [so3Deriv, Fin.sum_univ_four, so3Gen_zero_apply]
    have ho1 : so3Deriv 1 G = fun z => z 3 * partialDeriv G 1 z - z 1 * partialDeriv G 3 z := by
      funext z; simp [so3Deriv, Fin.sum_univ_four, so3Gen_one_apply]; ring
    have ho2 : so3Deriv 2 G = fun z => -z 2 * partialDeriv G 1 z + z 1 * partialDeriv G 2 z := by
      funext z; simp [so3Deriv, Fin.sum_univ_four, so3Gen_two_apply]
    have d1 := differentiableAt_coord 1 x
    have d2 := differentiableAt_coord 2 x
    have d3 := differentiableAt_coord 3 x
    rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (try rw [ho0]
       try rw [ho1]
       try rw [ho2]
       unfold so3Deriv
       simp only [Fin.sum_univ_four, so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
         fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, zero_mul, zero_add]
       simp only [partialDeriv_add (d3.fun_neg.fun_mul (JG.diff_pd 2)) (d2.fun_mul (JG.diff_pd 3)),
         partialDeriv_sub (d3.fun_mul (JG.diff_pd 1)) (d1.fun_mul (JG.diff_pd 3)),
         partialDeriv_add (d2.fun_neg.fun_mul (JG.diff_pd 1)) (d1.fun_mul (JG.diff_pd 2)),
         partialDeriv_mul d3.fun_neg (JG.diff_pd 2), partialDeriv_mul d2 (JG.diff_pd 3),
         partialDeriv_mul d3 (JG.diff_pd 1), partialDeriv_mul d1 (JG.diff_pd 3),
         partialDeriv_mul d2.fun_neg (JG.diff_pd 1), partialDeriv_mul d1 (JG.diff_pd 2),
         partialDeriv_neg, partialDeriv_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte,
         JG.d1, JG.d2]
       dsimp [Jet2Val.ofScalarSymm, symmHessTable]
       ring)
  exact ⟨hcheck 0 1 2 (Or.inl ⟨rfl, rfl, rfl⟩),
    hcheck 1 2 0 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
    hcheck 2 0 1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩

private theorem so3DerivWithin_coord_matrix :
    (∀ y ∈ SelfSimilarDoubleCone, so3DerivWithin 0 (fun z => z 1) y = 0) ∧
    (∀ y ∈ SelfSimilarDoubleCone, so3DerivWithin 0 (fun z => z 2) y = -y 3) ∧
    (∀ y ∈ SelfSimilarDoubleCone, so3DerivWithin 0 (fun z => z 3) y = y 2) ∧
    (∀ y ∈ SelfSimilarDoubleCone, so3DerivWithin 1 (fun z => z 1) y = y 3) ∧
    (∀ y ∈ SelfSimilarDoubleCone, so3DerivWithin 1 (fun z => z 2) y = 0) ∧
    (∀ y ∈ SelfSimilarDoubleCone, so3DerivWithin 1 (fun z => z 3) y = -y 1) ∧
    (∀ y ∈ SelfSimilarDoubleCone, so3DerivWithin 2 (fun z => z 1) y = -y 2) ∧
    (∀ y ∈ SelfSimilarDoubleCone, so3DerivWithin 2 (fun z => z 2) y = y 1) ∧
    (∀ y ∈ SelfSimilarDoubleCone, so3DerivWithin 2 (fun z => z 3) y = 0) := by
  have h : ∀ (k : Fin 3) (μ : Fin 4), ∀ y ∈ SelfSimilarDoubleCone,
      so3DerivWithin k (fun z => z μ) y = so3Gen k y μ := by
    intro k μ y hy
    unfold so3DerivWithin
    simp [partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone y hy)]
  refine ⟨fun y hy => by simpa [so3Gen_zero_apply] using h 0 1 y hy,
    fun y hy => by simpa [so3Gen_zero_apply] using h 0 2 y hy,
    fun y hy => by simpa [so3Gen_zero_apply] using h 0 3 y hy,
    fun y hy => by simpa [so3Gen_one_apply] using h 1 1 y hy,
    fun y hy => by simpa [so3Gen_one_apply] using h 1 2 y hy,
    fun y hy => by simpa [so3Gen_one_apply] using h 1 3 y hy,
    fun y hy => by simpa [so3Gen_two_apply] using h 2 1 y hy,
    fun y hy => by simpa [so3Gen_two_apply] using h 2 2 y hy,
    fun y hy => by simpa [so3Gen_two_apply] using h 2 3 y hy⟩

/-- Exact spherical vector-calculus identities on `UnitRadiusDoubleConeSlice` (`r² = 1`):
1. `∑_k Ω_k (P_k F) = 0`,
2. `∑_i P_i (Ω_i F) = 0`,
3. `∑_i P_i (P_i F) = Δ_{S²} F`. -/
theorem sphere_grad_curl_div_lap_unit {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 2 F SelfSimilarDoubleCone) {x : Spacetime4}
    (hx : x ∈ UnitRadiusDoubleConeSlice) :
    (∑ k : Fin 3, so3DerivWithin k (sphereProjDerivWithin k F) x = 0) ∧
    (∑ i : Fin 3, sphereProjDerivWithin i (so3DerivWithin i F) x = 0) ∧
    (∑ i : Fin 3, sphereProjDerivWithin i (sphereProjDerivWithin i F) x =
      sphereLapWithin F x) := by
  have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  have hr2 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 1 = 0 := by
    have h := hx.1; unfold spatialRadiusSq at h; linarith
  have hO1 : ∀ k : Fin 3, ContDiffOn ℝ 1 (so3DerivWithin k F) SelfSimilarDoubleCone :=
    fun k => contDiffOn_so3DerivWithin (n := 1) k hF
  have hP1 : ∀ i : Fin 3, ContDiffOn ℝ 1 (sphereProjDerivWithin i F) SelfSimilarDoubleCone :=
    fun i => contDiffOn_sphereProjDerivWithin (n := 1) i hF
  have hc1 := contDiffOn_coord 1 1
  have hc2 := contDiffOn_coord 1 2
  have hc3 := contDiffOn_coord 1 3
  rcases so3DerivWithin_coord_matrix with ⟨cm01, cm02, cm03, cm11, cm12, cm13, cm21, cm22, cm23⟩
  rcases so3DerivWithin_lie_comm hF with ⟨hlie01, hlie12, hlie20⟩
  have l01 := hlie01 x hx_cone; have l12 := hlie12 x hx_cone; have l20 := hlie20 x hx_cone
  have hrad : ∀ y : Spacetime4,
      (y 1 * so3DerivWithin 0 F y + y 2 * so3DerivWithin 1 F y) + y 3 * so3DerivWithin 2 F y = 0 := by
    intro y
    unfold so3DerivWithin
    simp only [Fin.sum_univ_four, so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    ring
  have hP_unit : ∀ (G : Spacetime4 → ℝ), ∀ y ∈ UnitRadiusDoubleConeSlice,
      sphereProjDerivWithin 0 G y = -y 2 * so3DerivWithin 2 G y + y 3 * so3DerivWithin 1 G y ∧
      sphereProjDerivWithin 1 G y = -y 3 * so3DerivWithin 0 G y + y 1 * so3DerivWithin 2 G y ∧
      sphereProjDerivWithin 2 G y = -y 1 * so3DerivWithin 1 G y + y 2 * so3DerivWithin 0 G y := by
    intro G y hy
    have hsp := (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy).1
    have hyr2 : spatialRadiusSq y = 1 := hy.1
    refine ⟨?_, ?_, ?_⟩
    · simpa [hyr2, fin3_succ_zero, fin3_succ_one, fin3_succ_two] using
        sphereProjDerivWithin_eq_cross_so3DerivWithin 0 G hsp
    · simpa [hyr2, fin3_succ_zero, fin3_succ_one, fin3_succ_two] using
        sphereProjDerivWithin_eq_cross_so3DerivWithin 1 G hsp
    · simpa [hyr2, fin3_succ_zero, fin3_succ_one, fin3_succ_two] using
        sphereProjDerivWithin_eq_cross_so3DerivWithin 2 G hsp
  have hOmP : ∀ (k : Fin 3),
      so3DerivWithin k (sphereProjDerivWithin 0 F) x =
        so3DerivWithin k (fun y => -y 2 * so3DerivWithin 2 F y + y 3 * so3DerivWithin 1 F y) x ∧
      so3DerivWithin k (sphereProjDerivWithin 1 F) x =
        so3DerivWithin k (fun y => -y 3 * so3DerivWithin 0 F y + y 1 * so3DerivWithin 2 F y) x ∧
      so3DerivWithin k (sphereProjDerivWithin 2 F) x =
        so3DerivWithin k (fun y => -y 1 * so3DerivWithin 1 F y + y 2 * so3DerivWithin 0 F y) x := by
    intro k
    refine ⟨so3DerivWithin_congr_unitSlice k (hP1 0) ((hc2.neg.mul (hO1 2)).add (hc3.mul (hO1 1)))
        (fun y hy => (hP_unit F y hy).1) x hx,
      so3DerivWithin_congr_unitSlice k (hP1 1) ((hc3.neg.mul (hO1 0)).add (hc1.mul (hO1 2)))
        (fun y hy => (hP_unit F y hy).2.1) x hx,
      so3DerivWithin_congr_unitSlice k (hP1 2) ((hc1.neg.mul (hO1 1)).add (hc2.mul (hO1 0)))
        (fun y hy => (hP_unit F y hy).2.2) x hx⟩
  have hneg_c : ∀ (k : Fin 3) (μ : Fin 4),
      so3DerivWithin k (fun y => -y μ) x = -so3DerivWithin k (fun y => y μ) x := by
    intro k μ
    have hr : (fun y : Spacetime4 => -y μ) = fun y => 0 - y μ := by funext y; ring
    rw [hr, so3DerivWithin_sub k contDiffOn_const (contDiffOn_coord 1 μ) hx_cone]
    have h0 : so3DerivWithin k (fun _ : Spacetime4 => (0 : ℝ)) x = 0 := by
      unfold so3DerivWithin; simp [partialDerivWithin_const]
    rw [h0, zero_sub]
  have e_om_p : ∀ (k : Fin 3),
      so3DerivWithin k (fun y => -y 2 * so3DerivWithin 2 F y + y 3 * so3DerivWithin 1 F y) x =
        (-so3DerivWithin k (fun y => y 2) x) * so3DerivWithin 2 F x -
          x 2 * so3DerivWithin k (so3DerivWithin 2 F) x +
          so3DerivWithin k (fun y => y 3) x * so3DerivWithin 1 F x +
          x 3 * so3DerivWithin k (so3DerivWithin 1 F) x ∧
      so3DerivWithin k (fun y => -y 3 * so3DerivWithin 0 F y + y 1 * so3DerivWithin 2 F y) x =
        (-so3DerivWithin k (fun y => y 3) x) * so3DerivWithin 0 F x -
          x 3 * so3DerivWithin k (so3DerivWithin 0 F) x +
          so3DerivWithin k (fun y => y 1) x * so3DerivWithin 2 F x +
          x 1 * so3DerivWithin k (so3DerivWithin 2 F) x ∧
      so3DerivWithin k (fun y => -y 1 * so3DerivWithin 1 F y + y 2 * so3DerivWithin 0 F y) x =
        (-so3DerivWithin k (fun y => y 1) x) * so3DerivWithin 1 F x -
          x 1 * so3DerivWithin k (so3DerivWithin 1 F) x +
          so3DerivWithin k (fun y => y 2) x * so3DerivWithin 0 F x +
          x 2 * so3DerivWithin k (so3DerivWithin 0 F) x := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · rw [so3DerivWithin_add k (hc2.neg.mul (hO1 2)) (hc3.mul (hO1 1)) hx_cone,
        so3DerivWithin_mul k hc2.neg (hO1 2) hx_cone,
        so3DerivWithin_mul k hc3 (hO1 1) hx_cone, hneg_c k 2]; ring
    · rw [so3DerivWithin_add k (hc3.neg.mul (hO1 0)) (hc1.mul (hO1 2)) hx_cone,
        so3DerivWithin_mul k hc3.neg (hO1 0) hx_cone,
        so3DerivWithin_mul k hc1 (hO1 2) hx_cone, hneg_c k 3]; ring
    · rw [so3DerivWithin_add k (hc1.neg.mul (hO1 1)) (hc2.mul (hO1 0)) hx_cone,
        so3DerivWithin_mul k hc1.neg (hO1 1) hx_cone,
        so3DerivWithin_mul k hc2 (hO1 0) hx_cone, hneg_c k 1]; ring
  have hd_rad : ∀ k : Fin 3,
      so3DerivWithin k (fun y => y 1) x * so3DerivWithin 0 F x +
        x 1 * so3DerivWithin k (so3DerivWithin 0 F) x +
        so3DerivWithin k (fun y => y 2) x * so3DerivWithin 1 F x +
        x 2 * so3DerivWithin k (so3DerivWithin 1 F) x +
        so3DerivWithin k (fun y => y 3) x * so3DerivWithin 2 F x +
        x 3 * so3DerivWithin k (so3DerivWithin 2 F) x = 0 := by
    intro k
    have h0 : so3DerivWithin k
        (fun y => (y 1 * so3DerivWithin 0 F y + y 2 * so3DerivWithin 1 F y) +
          y 3 * so3DerivWithin 2 F y) x = 0 := by
      rw [so3DerivWithin_cone_congr k (fun y _ => hrad y) hx_cone]
      unfold so3DerivWithin; simp [partialDerivWithin_const]
    rw [so3DerivWithin_add k ((hc1.mul (hO1 0)).add (hc2.mul (hO1 1))) (hc3.mul (hO1 2)) hx_cone,
      so3DerivWithin_add k (hc1.mul (hO1 0)) (hc2.mul (hO1 1)) hx_cone,
      so3DerivWithin_mul k hc1 (hO1 0) hx_cone,
      so3DerivWithin_mul k hc2 (hO1 1) hx_cone,
      so3DerivWithin_mul k hc3 (hO1 2) hx_cone] at h0
    linarith
  have dhrad0 := hd_rad 0; have dhrad1 := hd_rad 1; have dhrad2 := hd_rad 2
  simp only [cm01 x hx_cone, cm02 x hx_cone, cm03 x hx_cone,
    cm11 x hx_cone, cm12 x hx_cone, cm13 x hx_cone,
    cm21 x hx_cone, cm22 x hx_cone, cm23 x hx_cone] at dhrad0 dhrad1 dhrad2
  have hrad_x := hrad x
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three, (hOmP 0).1, (hOmP 1).2.1, (hOmP 2).2.2,
      (e_om_p 0).1, (e_om_p 1).2.1, (e_om_p 2).2.2,
      cm02 x hx_cone, cm03 x hx_cone, cm13 x hx_cone, cm11 x hx_cone, cm21 x hx_cone, cm22 x hx_cone]
    linear_combination hrad_x + x 3 * l01 + x 1 * l12 + x 2 * l20
  · rw [Fin.sum_univ_three, (hP_unit (so3DerivWithin 0 F) x hx).1,
      (hP_unit (so3DerivWithin 1 F) x hx).2.1, (hP_unit (so3DerivWithin 2 F) x hx).2.2]
    linear_combination hrad_x - x 3 * l01 - x 1 * l12 - x 2 * l20
  · unfold sphereLapWithin
    rw [Fin.sum_univ_three, Fin.sum_univ_three,
      (hP_unit (sphereProjDerivWithin 0 F) x hx).1,
      (hP_unit (sphereProjDerivWithin 1 F) x hx).2.1,
      (hP_unit (sphereProjDerivWithin 2 F) x hx).2.2,
      (hOmP 2).1, (hOmP 1).1, (hOmP 0).2.1, (hOmP 2).2.1, (hOmP 1).2.2, (hOmP 0).2.2,
      (e_om_p 2).1, (e_om_p 1).1, (e_om_p 0).2.1, (e_om_p 2).2.1, (e_om_p 1).2.2, (e_om_p 0).2.2,
      cm01 x hx_cone, cm02 x hx_cone, cm03 x hx_cone,
      cm11 x hx_cone, cm12 x hx_cone, cm13 x hx_cone,
      cm21 x hx_cone, cm22 x hx_cone, cm23 x hx_cone]
    linear_combination
      (so3DerivWithin 0 (so3DerivWithin 0 F) x +
        so3DerivWithin 1 (so3DerivWithin 1 F) x +
        so3DerivWithin 2 (so3DerivWithin 2 F) x) * hr2 -
      x 1 * dhrad0 - x 2 * dhrad1 - x 3 * dhrad2

/-- Casimir commutation `[Ω_m^W, Δ_{S²}^W] = 0` on `SelfSimilarDoubleCone` for `C³` scalar fields. -/
theorem so3DerivWithin_comm_sphereLapWithin (m : Fin 3) {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 3 F SelfSimilarDoubleCone) :
    ∀ x ∈ SelfSimilarDoubleCone,
      so3DerivWithin m (sphereLapWithin F) x = sphereLapWithin (so3DerivWithin m F) x := by
  intro x hx
  have hF2 : ContDiffOn ℝ 2 F SelfSimilarDoubleCone := hF.of_le (by norm_num)
  have hO2 : ∀ k : Fin 3, ContDiffOn ℝ 2 (so3DerivWithin k F) SelfSimilarDoubleCone :=
    fun k => contDiffOn_so3DerivWithin (n := 2) k hF
  have hOO1 : ∀ p q : Fin 3,
      ContDiffOn ℝ 1 (so3DerivWithin p (so3DerivWithin q F)) SelfSimilarDoubleCone :=
    fun p q => contDiffOn_so3DerivWithin (n := 1) p (hO2 q)
  have hLap_expand : ∀ G : Spacetime4 → ℝ,
      sphereLapWithin G = fun y =>
        (so3DerivWithin 0 (so3DerivWithin 0 G) y + so3DerivWithin 1 (so3DerivWithin 1 G) y) +
          so3DerivWithin 2 (so3DerivWithin 2 G) y := by
    intro G; funext y; unfold sphereLapWithin; rw [Fin.sum_univ_three]
  rw [hLap_expand F,
    so3DerivWithin_add m ((hOO1 0 0).add (hOO1 1 1)) (hOO1 2 2) hx,
    so3DerivWithin_add m (hOO1 0 0) (hOO1 1 1) hx]
  unfold sphereLapWithin
  rw [Fin.sum_univ_three]
  have hcongr_so3 : ∀ (k : Fin 3) (A B : Spacetime4 → ℝ),
      (∀ y ∈ SelfSimilarDoubleCone, A y = B y) →
      so3DerivWithin k A x = so3DerivWithin k B x := by
    intro k A B hAB
    unfold so3DerivWithin
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [partialDerivWithin, fderivWithin_congr hAB (hAB x hx)]
  have hcF := so3DerivWithin_lie_comm hF2
  fin_cases m
  · simp only [fin3_mk_zero]
    have c1 := (so3DerivWithin_lie_comm (hO2 1)).1 x hx
    have c1' : so3DerivWithin 1 (so3DerivWithin 0 (so3DerivWithin 1 F)) x =
        so3DerivWithin 1 (so3DerivWithin 1 (so3DerivWithin 0 F)) x -
          so3DerivWithin 1 (so3DerivWithin 2 F) x := by
      rw [hcongr_so3 1 _ (fun y => so3DerivWithin 1 (so3DerivWithin 0 F) y - so3DerivWithin 2 F y)
        (fun y hy => by linarith [hcF.1 y hy]),
        so3DerivWithin_sub 1 (hOO1 1 0) ((hO2 2).of_le (by norm_num)) hx]
    have c2 := (so3DerivWithin_lie_comm (hO2 2)).2.2 x hx
    have c2' : so3DerivWithin 2 (so3DerivWithin 0 (so3DerivWithin 2 F)) x =
        so3DerivWithin 2 (so3DerivWithin 2 (so3DerivWithin 0 F)) x +
          so3DerivWithin 2 (so3DerivWithin 1 F) x := by
      rw [hcongr_so3 2 _ (fun y => so3DerivWithin 2 (so3DerivWithin 0 F) y + so3DerivWithin 1 F y)
        (fun y hy => by linarith [hcF.2.2 y hy]),
        so3DerivWithin_add 2 (hOO1 2 0) ((hO2 1).of_le (by norm_num)) hx]
    linarith
  · simp only [fin3_mk_one]
    have c0 := (so3DerivWithin_lie_comm (hO2 0)).1 x hx
    have c0' : so3DerivWithin 0 (so3DerivWithin 1 (so3DerivWithin 0 F)) x =
        so3DerivWithin 0 (so3DerivWithin 0 (so3DerivWithin 1 F)) x +
          so3DerivWithin 0 (so3DerivWithin 2 F) x := by
      rw [hcongr_so3 0 _ (fun y => so3DerivWithin 0 (so3DerivWithin 1 F) y + so3DerivWithin 2 F y)
        (fun y hy => by linarith [hcF.1 y hy]),
        so3DerivWithin_add 0 (hOO1 0 1) ((hO2 2).of_le (by norm_num)) hx]
    have c2 := (so3DerivWithin_lie_comm (hO2 2)).2.1 x hx
    have c2' : so3DerivWithin 2 (so3DerivWithin 1 (so3DerivWithin 2 F)) x =
        so3DerivWithin 2 (so3DerivWithin 2 (so3DerivWithin 1 F)) x -
          so3DerivWithin 2 (so3DerivWithin 0 F) x := by
      rw [hcongr_so3 2 _ (fun y => so3DerivWithin 2 (so3DerivWithin 1 F) y - so3DerivWithin 0 F y)
        (fun y hy => by linarith [hcF.2.1 y hy]),
        so3DerivWithin_sub 2 (hOO1 2 1) ((hO2 0).of_le (by norm_num)) hx]
    linarith
  · simp only [fin3_mk_two]
    have c0 := (so3DerivWithin_lie_comm (hO2 0)).2.2 x hx
    have c0' : so3DerivWithin 0 (so3DerivWithin 2 (so3DerivWithin 0 F)) x =
        so3DerivWithin 0 (so3DerivWithin 0 (so3DerivWithin 2 F)) x -
          so3DerivWithin 0 (so3DerivWithin 1 F) x := by
      rw [hcongr_so3 0 _ (fun y => so3DerivWithin 0 (so3DerivWithin 2 F) y - so3DerivWithin 1 F y)
        (fun y hy => by linarith [hcF.2.2 y hy]),
        so3DerivWithin_sub 0 (hOO1 0 2) ((hO2 1).of_le (by norm_num)) hx]
    have c1 := (so3DerivWithin_lie_comm (hO2 1)).2.1 x hx
    have c1' : so3DerivWithin 1 (so3DerivWithin 2 (so3DerivWithin 1 F)) x =
        so3DerivWithin 1 (so3DerivWithin 1 (so3DerivWithin 2 F)) x +
          so3DerivWithin 1 (so3DerivWithin 0 F) x := by
      rw [hcongr_so3 1 _ (fun y => so3DerivWithin 1 (so3DerivWithin 2 F) y + so3DerivWithin 0 F y)
        (fun y hy => by linarith [hcF.2.1 y hy]),
        so3DerivWithin_add 1 (hOO1 1 2) ((hO2 0).of_le (by norm_num)) hx]
    linarith

private theorem so3DerivWithin_x0_zero (k : Fin 3) {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    so3DerivWithin k (fun y => y 0) x = 0 := by
  refine eqOn_selfSimilarDoubleCone_of_interior
    (contDiffOn_so3DerivWithin (n := 0) k (contDiffOn_coord 1 0)).continuousOn
    continuousOn_const ?_ x hx
  intro y hy
  rw [so3DerivWithin_eq_so3Deriv_on_interior k _ hy]
  unfold so3Deriv
  fin_cases k <;>
    simp [so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
      partialDeriv_coord]

private theorem sphereProjDerivWithin_x0_zero (i : Fin 3) {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    sphereProjDerivWithin i (fun y => y 0) x = 0 := by
  rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i _ hx.1]
  fin_cases i <;>
    simp [so3DerivWithin_x0_zero _ hx]

private theorem so3DerivWithin_x0_poly_mul (k : Fin 3) {P : ℝ → ℝ} {F : Spacetime4 → ℝ}
    (hP : ContDiff ℝ 1 P) (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    so3DerivWithin k (fun y => P (y 0) * F y) x = P (x 0) * so3DerivWithin k F x := by
  have hPx0 : ContDiffOn ℝ 1 (fun y : Spacetime4 => P (y 0)) SelfSimilarDoubleCone :=
    hP.comp_contDiffOn (contDiffOn_coord 1 0)
  have hP0 : so3DerivWithin k (fun y => P (y 0)) x = 0 := by
    refine eqOn_selfSimilarDoubleCone_of_interior
      (contDiffOn_so3DerivWithin (n := 0) k hPx0).continuousOn continuousOn_const ?_ x hx
    intro y hy
    rw [so3DerivWithin_eq_so3Deriv_on_interior k _ hy]
    unfold so3Deriv
    have hpd : ∀ j : Fin 3, partialDeriv (fun z : Spacetime4 => P (z 0)) j.succ y = 0 := by
      intro j
      have hd : HasFDerivAt (fun z : Spacetime4 => P (z 0))
          ((deriv P (y 0)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) y := by
        have h1 := (hP.differentiable one_ne_zero (y 0)).hasDerivAt
        exact h1.comp_hasFDerivAt y
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
      simp [partialDeriv, hd.fderiv, Fin.succ_ne_zero]
    have hpd1 : partialDeriv (fun z : Spacetime4 => P (z 0)) 1 y = 0 := by simpa using hpd 0
    have hpd2 : partialDeriv (fun z : Spacetime4 => P (z 0)) 2 y = 0 := by simpa using hpd 1
    have hpd3 : partialDeriv (fun z : Spacetime4 => P (z 0)) 3 y = 0 := by simpa using hpd 2
    fin_cases k <;>
      simp [Fin.sum_univ_four, so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        hpd1, hpd2, hpd3]
  rw [so3DerivWithin_mul k hPx0 hF hx, hP0, zero_mul, zero_add]

private theorem sphereProjDerivWithin_x0_poly_mul (i : Fin 3) {P : ℝ → ℝ} {F : Spacetime4 → ℝ}
    (hP : ContDiff ℝ 1 P) (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    sphereProjDerivWithin i (fun y => P (y 0) * F y) x =
      P (x 0) * sphereProjDerivWithin i F x := by
  rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i _ hx.1,
    sphereProjDerivWithin_eq_cross_so3DerivWithin i F hx.1]
  fin_cases i <;>
    (simp only [so3DerivWithin_x0_poly_mul _ hP hF hx]
     ring)

/-- **Identity 3 (raw curl form)**: applying `∑_i Ω_i^W` to `dnCombinedShiftRic H i` on
`UnitRadiusDoubleConeSlice` eliminates `dnAlpha`, `dnQvv`, `dnTrG`, and `dnGamma` completely! -/
theorem dnCombinedShiftRic_curl_eq_unit {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 3 H)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) :
    (∑ i : Fin 3, so3DerivWithin i (dnCombinedShiftRic H i) x) =
      (1 + x 0) * (1 - x 0 ^ 2) * dt2Within (dnPsiCurl H) x +
        2 * (1 + x 0) * dtWithin (dnPsiCurl H) x -
        2 * dnPsiCurl H x - (1 + x 0) * sphereLapWithin (dnPsiCurl H) x := by
  have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  have hH2 : IsVShiftDoubleNullLinearPerturbation 2 H :=
    ⟨fun μ ν => (hH.cn μ ν).of_le (by norm_num), hH.symm, hH.homog, hH.null_in, hH.orth_in⟩
  let RHS_i : Fin 3 → Spacetime4 → ℝ := fun i y =>
    (((((1 + y 0) * (1 - y 0 ^ 2)) * dt2Within (dnShift H i) y +
      (2 * (1 + y 0)) * dtWithin (dnShift H i) y) - 2 * dnShift H i y) -
      (1 + y 0) * so3DerivWithin i (dnPsiCurl H) y) -
      8 * sphereProjDerivWithin i (dnAlpha H) y +
      ((1 / 2 : ℝ) * (1 + y 0) ^ 2) * sphereProjDerivWithin i (dtWithin (dnQvv H)) y
  have hc_b3 : ∀ i, ContDiffOn ℝ 3 (dnShift H i) SelfSimilarDoubleCone :=
    fun i => contDiffOn_dnShift hH.cn i
  have hc_a3 : ContDiffOn ℝ 3 (dnAlpha H) SelfSimilarDoubleCone := contDiffOn_dnAlpha hH.cn
  have hc_q3 : ContDiffOn ℝ 3 (dnQvv H) SelfSimilarDoubleCone := contDiffOn_dnQvv hH.cn
  have hc_pc2 : ContDiffOn ℝ 2 (dnPsiCurl H) SelfSimilarDoubleCone :=
    contDiffOn_dnPsiCurl (n := 2) hH.cn
  have hP1 : ContDiff ℝ 1 (fun t : ℝ => (1 + t) * (1 - t ^ 2)) := by fun_prop
  have hP2 : ContDiff ℝ 1 (fun t : ℝ => 2 * (1 + t)) := by fun_prop
  have hP3 : ContDiff ℝ 1 (fun _ : ℝ => (2 : ℝ)) := by fun_prop
  have hP4 : ContDiff ℝ 1 (fun t : ℝ => 1 + t) := by fun_prop
  have hP5 : ContDiff ℝ 1 (fun _ : ℝ => (8 : ℝ)) := by fun_prop
  have hP6 : ContDiff ℝ 1 (fun t : ℝ => (1 / 2 : ℝ) * (1 + t) ^ 2) := by fun_prop
  have hstep : ∀ i : Fin 3,
      so3DerivWithin i (dnCombinedShiftRic H i) x =
        (1 + x 0) * (1 - x 0 ^ 2) * dt2Within (so3DerivWithin i (dnShift H i)) x +
          2 * (1 + x 0) * dtWithin (so3DerivWithin i (dnShift H i)) x -
          2 * so3DerivWithin i (dnShift H i) x -
          (1 + x 0) * so3DerivWithin i (so3DerivWithin i (dnPsiCurl H)) x -
          8 * so3DerivWithin i (sphereProjDerivWithin i (dnAlpha H)) x +
          (1 / 2 : ℝ) * (1 + x 0) ^ 2 *
            so3DerivWithin i (sphereProjDerivWithin i (dtWithin (dnQvv H))) x := by
    intro i
    have t1 : ContDiffOn ℝ 1 (fun y => ((1 + y 0) * (1 - y 0 ^ 2)) * dt2Within (dnShift H i) y)
        SelfSimilarDoubleCone :=
      (hP1.comp_contDiffOn (contDiffOn_coord 1 0)).mul (contDiffOn_dt2Within (n := 1) (hc_b3 i))
    have t2 : ContDiffOn ℝ 1 (fun y => (2 * (1 + y 0)) * dtWithin (dnShift H i) y)
        SelfSimilarDoubleCone :=
      (hP2.comp_contDiffOn (contDiffOn_coord 1 0)).mul
        ((contDiffOn_dtWithin (n := 2) (hc_b3 i)).of_le (by norm_num))
    have t3 : ContDiffOn ℝ 1 (fun y => (2 : ℝ) * dnShift H i y) SelfSimilarDoubleCone :=
      contDiffOn_const.mul ((hc_b3 i).of_le (by norm_num))
    have t4 : ContDiffOn ℝ 1 (fun y => (1 + y 0) * so3DerivWithin i (dnPsiCurl H) y)
        SelfSimilarDoubleCone :=
      (hP4.comp_contDiffOn (contDiffOn_coord 1 0)).mul (contDiffOn_so3DerivWithin (n := 1) i hc_pc2)
    have t5 : ContDiffOn ℝ 1 (fun y => (8 : ℝ) * sphereProjDerivWithin i (dnAlpha H) y)
        SelfSimilarDoubleCone :=
      contDiffOn_const.mul ((contDiffOn_sphereProjDerivWithin (n := 2) i hc_a3).of_le (by norm_num))
    have t6 : ContDiffOn ℝ 1
        (fun y => ((1 / 2 : ℝ) * (1 + y 0) ^ 2) * sphereProjDerivWithin i (dtWithin (dnQvv H)) y)
        SelfSimilarDoubleCone :=
      (hP6.comp_contDiffOn (contDiffOn_coord 1 0)).mul
        (contDiffOn_sphereProjDerivWithin (n := 1) i (contDiffOn_dtWithin (n := 2) hc_q3))
    have hRHS_c1 : ContDiffOn ℝ 1 (RHS_i i) SelfSimilarDoubleCone :=
      ((((t1.add t2).sub t3).sub t4).sub t5).add t6
    have hEq_i : ∀ y ∈ UnitRadiusDoubleConeSlice, dnCombinedShiftRic H i y = RHS_i i y := by
      intro y hy; dsimp [RHS_i]; rw [dnCombinedShiftRic_eq_unit hH2 i hy]
    rw [so3DerivWithin_congr_unitSlice i (contDiffOn_dnCombinedShiftRic (n := 1) hH.cn i)
      hRHS_c1 hEq_i x hx]
    dsimp [RHS_i]
    rw [so3DerivWithin_add i ((((t1.add t2).sub t3).sub t4).sub t5) t6 hx_cone,
      so3DerivWithin_sub i (((t1.add t2).sub t3).sub t4) t5 hx_cone,
      so3DerivWithin_sub i ((t1.add t2).sub t3) t4 hx_cone,
      so3DerivWithin_sub i (t1.add t2) t3 hx_cone,
      so3DerivWithin_add i t1 t2 hx_cone,
      so3DerivWithin_x0_poly_mul i hP1 (contDiffOn_dt2Within (n := 1) (hc_b3 i)) hx_cone,
      so3DerivWithin_x0_poly_mul i hP2 ((contDiffOn_dtWithin (n := 2) (hc_b3 i)).of_le (by norm_num)) hx_cone,
      so3DerivWithin_x0_poly_mul i hP3 ((hc_b3 i).of_le (by norm_num)) hx_cone,
      so3DerivWithin_x0_poly_mul i hP4 (contDiffOn_so3DerivWithin (n := 1) i hc_pc2) hx_cone,
      so3DerivWithin_x0_poly_mul i hP5 ((contDiffOn_sphereProjDerivWithin (n := 2) i hc_a3).of_le (by norm_num)) hx_cone,
      so3DerivWithin_x0_poly_mul i hP6
        (contDiffOn_sphereProjDerivWithin (n := 1) i (contDiffOn_dtWithin (n := 2) hc_q3)) hx_cone,
      so3DerivWithin_comm_dt2 i (hc_b3 i) x hx_cone,
      so3DerivWithin_comm_dtWithin i ((hc_b3 i).of_le (by norm_num)) x hx_cone]
  have hdt_pc : dtWithin (dnPsiCurl H) x =
      ∑ i : Fin 3, dtWithin (so3DerivWithin i (dnShift H i)) x := by
    have hc : ∀ i, ContDiffOn ℝ 1 (so3DerivWithin i (dnShift H i)) SelfSimilarDoubleCone :=
      fun i => (contDiffOn_so3DerivWithin (n := 2) i (hc_b3 i)).of_le (by norm_num)
    have hr : dnPsiCurl H = fun y =>
        (so3DerivWithin 0 (dnShift H 0) y + so3DerivWithin 1 (dnShift H 1) y) +
          so3DerivWithin 2 (dnShift H 2) y := by
      funext y; unfold dnPsiCurl; rw [Fin.sum_univ_three]
    unfold dtWithin
    rw [hr, partialDerivWithin_cone_add_fn ((hc 0).add (hc 1)) (hc 2) 0 x hx_cone,
      partialDerivWithin_cone_add_fn (hc 0) (hc 1) 0 x hx_cone, Fin.sum_univ_three]
  have hdt2_pc : dt2Within (dnPsiCurl H) x =
      ∑ i : Fin 3, dt2Within (so3DerivWithin i (dnShift H i)) x := by
    have hc2 : ∀ i, ContDiffOn ℝ 2 (so3DerivWithin i (dnShift H i)) SelfSimilarDoubleCone :=
      fun i => contDiffOn_so3DerivWithin (n := 2) i (hc_b3 i)
    have hc1 : ∀ i, ContDiffOn ℝ 1 (dtWithin (so3DerivWithin i (dnShift H i)))
        SelfSimilarDoubleCone :=
      fun i => contDiffOn_dtWithin (n := 1) (hc2 i)
    have hdt_all : ∀ y ∈ SelfSimilarDoubleCone,
        dtWithin (dnPsiCurl H) y =
          (dtWithin (so3DerivWithin 0 (dnShift H 0)) y +
            dtWithin (so3DerivWithin 1 (dnShift H 1)) y) +
            dtWithin (so3DerivWithin 2 (dnShift H 2)) y := by
      intro y hy
      have hc : ∀ i, ContDiffOn ℝ 1 (so3DerivWithin i (dnShift H i)) SelfSimilarDoubleCone :=
        fun i => (hc2 i).of_le (by norm_num)
      have hr : dnPsiCurl H = fun z =>
          (so3DerivWithin 0 (dnShift H 0) z + so3DerivWithin 1 (dnShift H 1) z) +
            so3DerivWithin 2 (dnShift H 2) z := by
        funext z; unfold dnPsiCurl; rw [Fin.sum_univ_three]
      unfold dtWithin
      rw [hr, partialDerivWithin_cone_add_fn ((hc 0).add (hc 1)) (hc 2) 0 y hy,
        partialDerivWithin_cone_add_fn (hc 0) (hc 1) 0 y hy]
    unfold dt2Within
    have hcongr : partialDerivWithin SelfSimilarDoubleCone (dtWithin (dnPsiCurl H)) 0 x =
        partialDerivWithin SelfSimilarDoubleCone
          (fun y => (dtWithin (so3DerivWithin 0 (dnShift H 0)) y +
            dtWithin (so3DerivWithin 1 (dnShift H 1)) y) +
            dtWithin (so3DerivWithin 2 (dnShift H 2)) y) 0 x := by
      simp only [partialDerivWithin, fderivWithin_congr hdt_all (hdt_all x hx_cone)]
    rw [hcongr,
      partialDerivWithin_cone_add_fn ((hc1 0).add (hc1 1)) (hc1 2) 0 x hx_cone,
      partialDerivWithin_cone_add_fn (hc1 0) (hc1 1) 0 x hx_cone,
      Fin.sum_univ_three]
  have hca0 := (sphere_grad_curl_div_lap_unit (hc_a3.of_le (by norm_num)) hx).1
  have hcq0 := (sphere_grad_curl_div_lap_unit (contDiffOn_dtWithin (n := 2) hc_q3) hx).1
  simp only [hstep, hdt_pc, hdt2_pc]
  unfold dnPsiCurl sphereLapWithin
  simp only [Fin.sum_univ_three] at hca0 hcq0 ⊢
  linear_combination -8 * hca0 + (1 / 2 : ℝ) * (1 + x 0) ^ 2 * hcq0

/-- **Identity 3 (factored `(1 + x₀) Phat` positive-damping wave equation)**: whenever
`dnPsiCurl H y = (1 + y 0) * Phat y` on `UnitRadiusDoubleConeSlice` for a `C²` field `Phat`,
`∑_i Ω_i^W (dnCombinedShiftRic H i)` equals `(1 + x₀)² ((1 - x₀²) ∂_t² Phat + 2(2 - x₀) ∂_t Phat - Δ_{S²} Phat)`! -/
theorem dnCombinedShiftRic_axial_wave_unit {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 3 H)
    {Phat : Spacetime4 → ℝ} (hPhat : ContDiffOn ℝ 2 Phat SelfSimilarDoubleCone)
    (hFact : ∀ y ∈ UnitRadiusDoubleConeSlice, dnPsiCurl H y = (1 + y 0) * Phat y)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) :
    (∑ i : Fin 3, so3DerivWithin i (dnCombinedShiftRic H i) x) =
      (1 + x 0) ^ 2 *
        ((1 - x 0 ^ 2) * dt2Within Phat x + 2 * (2 - x 0) * dtWithin Phat x -
          sphereLapWithin Phat x) := by
  have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  rw [dnCombinedShiftRic_curl_eq_unit hH hx]
  have hc_pc2 : ContDiffOn ℝ 2 (dnPsiCurl H) SelfSimilarDoubleCone :=
    contDiffOn_dnPsiCurl (n := 2) hH.cn
  have hc_1p : ∀ n : WithTop ℕ∞, ContDiffOn ℝ n (fun y : Spacetime4 => 1 + y 0)
      SelfSimilarDoubleCone := fun n => contDiffOn_const.add (contDiffOn_coord n 0)
  have hdt_1p : ∀ y ∈ SelfSimilarDoubleCone, dtWithin (fun z => 1 + z 0) y = 1 := by
    intro y hy
    unfold dtWithin
    rw [partialDerivWithin_cone_add_fn contDiffOn_const (contDiffOn_coord 1 0) 0 y hy,
      partialDerivWithin_const,
      partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone y hy)]
    simp
  have hdt_prod : ∀ y ∈ SelfSimilarDoubleCone,
      dtWithin (fun z => (1 + z 0) * Phat z) y = Phat y + (1 + y 0) * dtWithin Phat y := by
    intro y hy
    rw [dtWithin_mul (hc_1p 1) (hPhat.of_le (by norm_num)) hy, hdt_1p y hy, one_mul]
  have hdt1 : dtWithin (dnPsiCurl H) x = Phat x + (1 + x 0) * dtWithin Phat x := by
    rw [dtWithin_congr_unitSlice (hc_pc2.of_le (by norm_num))
      ((hc_1p 1).mul (hPhat.of_le (by norm_num))) hFact x hx, hdt_prod x hx_cone]
  have hdt2 : dt2Within (dnPsiCurl H) x =
      2 * dtWithin Phat x + (1 + x 0) * dt2Within Phat x := by
    have hdt_eq_slice : ∀ y ∈ UnitRadiusDoubleConeSlice,
        dtWithin (dnPsiCurl H) y = Phat y + (1 + y 0) * dtWithin Phat y := by
      intro y hy
      rw [dtWithin_congr_unitSlice (hc_pc2.of_le (by norm_num))
        ((hc_1p 1).mul (hPhat.of_le (by norm_num))) hFact y hy,
        hdt_prod y (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy)]
    change dtWithin (dtWithin (dnPsiCurl H)) x =
      2 * dtWithin Phat x + (1 + x 0) * dtWithin (dtWithin Phat) x
    rw [dtWithin_congr_unitSlice (contDiffOn_dtWithin (n := 1) hc_pc2)
      ((hPhat.of_le (by norm_num)).add ((hc_1p 1).mul (contDiffOn_dtWithin (n := 1) hPhat)))
      hdt_eq_slice x hx,
      dtWithin_add (hPhat.of_le (by norm_num))
        ((hc_1p 1).mul (contDiffOn_dtWithin (n := 1) hPhat)) hx_cone,
      dtWithin_mul (hc_1p 1) (contDiffOn_dtWithin (n := 1) hPhat) hx_cone,
      hdt_1p x hx_cone]
    ring
  have hLap : sphereLapWithin (dnPsiCurl H) x = (1 + x 0) * sphereLapWithin Phat x := by
    rw [sphereLapWithin_congr_unitSlice hc_pc2 ((hc_1p 2).mul hPhat) hFact x hx]
    have hP4 : ContDiff ℝ 1 (fun t : ℝ => 1 + t) := by fun_prop
    unfold sphereLapWithin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ y ∈ SelfSimilarDoubleCone,
        so3DerivWithin k (fun z => (1 + z 0) * Phat z) y = (1 + y 0) * so3DerivWithin k Phat y :=
      fun y hy => so3DerivWithin_x0_poly_mul k hP4 (hPhat.of_le (by norm_num)) hy
    have hcongr := so3DerivWithin_cone_congr k h1 hx_cone
    rw [hcongr, so3DerivWithin_x0_poly_mul k hP4 (contDiffOn_so3DerivWithin (n := 1) k hPhat) hx_cone]
  rw [hFact x hx, hdt1, hdt2, hLap]
  ring

/-- Polar divergence positive-damping wave operator
`Q_pol(H) = (1 - x₀²) ∂_t² Ψ_{div,H} + 2(1 - x₀) ∂_t Ψ_{div,H} - Δ_{S²} Ψ_{div,H}`. -/
noncomputable def dnPolarWaveOp (H : Spacetime4 → MetricTensor4) (x : Spacetime4) : ℝ :=
  (1 - x 0 ^ 2) * dt2Within (dnPsiDiv H) x +
    2 * (1 - x 0) * dtWithin (dnPsiDiv H) x -
    sphereLapWithin (dnPsiDiv H) x

/-- **Identity 4 (polar divergence polynomial transport + wave equation)** on
`UnitRadiusDoubleConeSlice` for any `C⁴` linear `v`-shift double-null perturbation `H`. -/
theorem dnCombinedShiftRic_div_poly_ode_unit {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 4 H)
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) :
    (1 + x 0) ^ 2 * ((1 - x 0) * dtWithin (dnPolarWaveOp H) x + dnPolarWaveOp H x) =
      (1 - x 0 ^ 2) * dtWithin (fun y => ∑ i : Fin 3, sphereProjDerivWithin i (dnCombinedShiftRic H i) y) x -
        (1 - x 0) ^ 2 * sphereLapWithin
          (fun y => bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H y)
            (incomingNullGen y) (incomingNullGen y)) x +
        (1 + x 0) ^ 2 * sphereLapWithin
          (fun y => bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H y)
            (outgoingNullGen y) (outgoingNullGen y)) x +
        (1 / 2 : ℝ) * (1 + x 0) ^ 2 *
          (sphereLapWithin (sphereLapWithin (dnQvv H)) x -
            2 * (2 - x 0) * dtWithin (sphereLapWithin (dnQvv H)) x -
            (1 - x 0 ^ 2) * dt2Within (sphereLapWithin (dnQvv H)) x) := by
  have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
  have hH2 : IsVShiftDoubleNullLinearPerturbation 2 H :=
    ⟨fun μ ν => (hH.cn μ ν).of_le (by norm_num), hH.symm, hH.homog, hH.null_in, hH.orth_in⟩
  have hc_pd3 : ContDiffOn ℝ 3 (dnPsiDiv H) SelfSimilarDoubleCone :=
    contDiffOn_dnPsiDiv (n := 3) hH.cn
  have hc_a4 : ContDiffOn ℝ 4 (dnAlpha H) SelfSimilarDoubleCone := contDiffOn_dnAlpha hH.cn
  have hc_q4 : ContDiffOn ℝ 4 (dnQvv H) SelfSimilarDoubleCone := contDiffOn_dnQvv hH.cn
  have hc_t4 : ContDiffOn ℝ 4 (dnTrG H) SelfSimilarDoubleCone := contDiffOn_dnTrG hH.cn
  have hc_b4 : ∀ i, ContDiffOn ℝ 4 (dnShift H i) SelfSimilarDoubleCone :=
    fun i => contDiffOn_dnShift hH.cn i
  have hc_pc3 : ContDiffOn ℝ 3 (dnPsiCurl H) SelfSimilarDoubleCone :=
    contDiffOn_dnPsiCurl (n := 3) hH.cn
  have hc_c0 : ∀ n : WithTop ℕ∞, ContDiffOn ℝ n (fun y : Spacetime4 => y 0) SelfSimilarDoubleCone :=
    fun n => contDiffOn_coord n 0
  have hdt_x0 : ∀ y ∈ SelfSimilarDoubleCone, dtWithin (fun z => z 0) y = 1 := by
    intro y hy
    simpa [dtWithin] using partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone y hy) 0 0
  -- 1. Evaluate `dtWithin (dnPolarWaveOp H) x`
  have hdt_Qpol : dtWithin (dnPolarWaveOp H) x =
      -2 * x 0 * dt2Within (dnPsiDiv H) x + (1 - x 0 ^ 2) * dtWithin (dt2Within (dnPsiDiv H)) x -
        2 * dtWithin (dnPsiDiv H) x + 2 * (1 - x 0) * dt2Within (dnPsiDiv H) x -
        dtWithin (sphereLapWithin (dnPsiDiv H)) x := by
    have p1 : ContDiffOn ℝ 1 (fun y => 1 - y 0 ^ 2) SelfSimilarDoubleCone :=
      contDiffOn_const.sub ((hc_c0 1).pow 2)
    have p2 : ContDiffOn ℝ 1 (fun y => 2 * (1 - y 0)) SelfSimilarDoubleCone :=
      contDiffOn_const.mul (contDiffOn_const.sub (hc_c0 1))
    have u1 := contDiffOn_dt2Within (n := 1) hc_pd3
    have u2 : ContDiffOn ℝ 1 (dtWithin (dnPsiDiv H)) SelfSimilarDoubleCone :=
      (contDiffOn_dtWithin (n := 2) hc_pd3).of_le (by norm_num)
    have u3 := contDiffOn_sphereLapWithin (n := 1) hc_pd3
    have hdp1 : dtWithin (fun y => 1 - y 0 ^ 2) x = -2 * x 0 := by
      have hr : (fun y : Spacetime4 => 1 - y 0 ^ 2) = fun y => 1 - y 0 * y 0 := by funext y; ring
      unfold dtWithin
      rw [hr, partialDerivWithin_cone_sub_fn contDiffOn_const ((hc_c0 1).mul (hc_c0 1)) 0 x hx_cone,
        partialDerivWithin_const,
        partialDerivWithin_cone_mul_fn (hc_c0 1) (hc_c0 1) 0 x hx_cone]
      change 0 - (dtWithin (fun z => z 0) x * x 0 + x 0 * dtWithin (fun z => z 0) x) = _
      rw [hdt_x0 x hx_cone]; ring
    have hdp2 : dtWithin (fun y => 2 * (1 - y 0)) x = -2 := by
      have hr : (fun y : Spacetime4 => 2 * (1 - y 0)) = fun y => 2 - 2 * y 0 := by funext y; ring
      unfold dtWithin
      rw [hr, partialDerivWithin_cone_sub_fn contDiffOn_const (contDiffOn_const.mul (hc_c0 1)) 0 x hx_cone,
        partialDerivWithin_const,
        partialDerivWithin_cone_mul_fn contDiffOn_const (hc_c0 1) 0 x hx_cone,
        partialDerivWithin_const]
      change 0 - (0 * x 0 + 2 * dtWithin (fun z => z 0) x) = _
      rw [hdt_x0 x hx_cone]; ring
    unfold dnPolarWaveOp
    rw [dtWithin_sub ((p1.mul u1).add (p2.mul u2)) u3 hx_cone,
      dtWithin_add (p1.mul u1) (p2.mul u2) hx_cone,
      dtWithin_mul p1 u1 hx_cone,
      dtWithin_mul p2 u2 hx_cone,
      hdp1, hdp2]
    change (-2 * x 0 * dt2Within (dnPsiDiv H) x +
      (1 - x 0 ^ 2) * dtWithin (dt2Within (dnPsiDiv H)) x +
      (-2 * dtWithin (dnPsiDiv H) x + 2 * (1 - x 0) * dt2Within (dnPsiDiv H) x)) -
      dtWithin (sphereLapWithin (dnPsiDiv H)) x = _
    ring
  -- 2. Evaluate `∑_i P_i (dnCombinedShiftRic H i)` on `UnitRadiusDoubleConeSlice`
  have hDivC_slice : ∀ y ∈ UnitRadiusDoubleConeSlice,
      (∑ i : Fin 3, sphereProjDerivWithin i (dnCombinedShiftRic H i) y) =
        (1 + y 0) * (1 - y 0 ^ 2) * dt2Within (dnPsiDiv H) y +
          2 * (1 + y 0) * dtWithin (dnPsiDiv H) y -
          2 * dnPsiDiv H y - 8 * sphereLapWithin (dnAlpha H) y +
          (1 / 2 : ℝ) * (1 + y 0) ^ 2 * sphereLapWithin (dtWithin (dnQvv H)) y := by
    intro y hy
    have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy
    let RHS_i : Fin 3 → Spacetime4 → ℝ := fun i z =>
      (((((1 + z 0) * (1 - z 0 ^ 2)) * dt2Within (dnShift H i) z +
        (2 * (1 + z 0)) * dtWithin (dnShift H i) z) - 2 * dnShift H i z) -
        (1 + z 0) * so3DerivWithin i (dnPsiCurl H) z) -
        8 * sphereProjDerivWithin i (dnAlpha H) z +
        ((1 / 2 : ℝ) * (1 + z 0) ^ 2) * sphereProjDerivWithin i (dtWithin (dnQvv H)) z
    have hP1 : ContDiff ℝ 1 (fun t : ℝ => (1 + t) * (1 - t ^ 2)) := by fun_prop
    have hP2 : ContDiff ℝ 1 (fun t : ℝ => 2 * (1 + t)) := by fun_prop
    have hP3 : ContDiff ℝ 1 (fun _ : ℝ => (2 : ℝ)) := by fun_prop
    have hP4 : ContDiff ℝ 1 (fun t : ℝ => 1 + t) := by fun_prop
    have hP5 : ContDiff ℝ 1 (fun _ : ℝ => (8 : ℝ)) := by fun_prop
    have hP6 : ContDiff ℝ 1 (fun t : ℝ => (1 / 2 : ℝ) * (1 + t) ^ 2) := by fun_prop
    have hPi : ∀ i : Fin 3,
        sphereProjDerivWithin i (dnCombinedShiftRic H i) y =
          (1 + y 0) * (1 - y 0 ^ 2) * sphereProjDerivWithin i (dt2Within (dnShift H i)) y +
            2 * (1 + y 0) * sphereProjDerivWithin i (dtWithin (dnShift H i)) y -
            2 * sphereProjDerivWithin i (dnShift H i) y -
            (1 + y 0) * sphereProjDerivWithin i (so3DerivWithin i (dnPsiCurl H)) y -
            8 * sphereProjDerivWithin i (sphereProjDerivWithin i (dnAlpha H)) y +
            (1 / 2 : ℝ) * (1 + y 0) ^ 2 *
              sphereProjDerivWithin i (sphereProjDerivWithin i (dtWithin (dnQvv H))) y := by
      intro i
      have t1 : ContDiffOn ℝ 1 (fun z => ((1 + z 0) * (1 - z 0 ^ 2)) * dt2Within (dnShift H i) z)
          SelfSimilarDoubleCone :=
        (hP1.comp_contDiffOn (hc_c0 1)).mul ((contDiffOn_dt2Within (n := 2) (hc_b4 i)).of_le (by norm_num))
      have t2 : ContDiffOn ℝ 1 (fun z => (2 * (1 + z 0)) * dtWithin (dnShift H i) z)
          SelfSimilarDoubleCone :=
        (hP2.comp_contDiffOn (hc_c0 1)).mul ((contDiffOn_dtWithin (n := 3) (hc_b4 i)).of_le (by norm_num))
      have t3 : ContDiffOn ℝ 1 (fun z => (2 : ℝ) * dnShift H i z) SelfSimilarDoubleCone :=
        contDiffOn_const.mul ((hc_b4 i).of_le (by norm_num))
      have t4 : ContDiffOn ℝ 1 (fun z => (1 + z 0) * so3DerivWithin i (dnPsiCurl H) z)
          SelfSimilarDoubleCone :=
        (hP4.comp_contDiffOn (hc_c0 1)).mul ((contDiffOn_so3DerivWithin (n := 2) i hc_pc3).of_le (by norm_num))
      have t5 : ContDiffOn ℝ 1 (fun z => (8 : ℝ) * sphereProjDerivWithin i (dnAlpha H) z)
          SelfSimilarDoubleCone :=
        contDiffOn_const.mul ((contDiffOn_sphereProjDerivWithin (n := 3) i hc_a4).of_le (by norm_num))
      have t6 : ContDiffOn ℝ 1
          (fun z => ((1 / 2 : ℝ) * (1 + z 0) ^ 2) * sphereProjDerivWithin i (dtWithin (dnQvv H)) z)
          SelfSimilarDoubleCone :=
        (hP6.comp_contDiffOn (hc_c0 1)).mul
          ((contDiffOn_sphereProjDerivWithin (n := 2) i (contDiffOn_dtWithin (n := 3) hc_q4)).of_le (by norm_num))
      have hRHS_c1 : ContDiffOn ℝ 1 (RHS_i i) SelfSimilarDoubleCone :=
        ((((t1.add t2).sub t3).sub t4).sub t5).add t6
      have hEq_i : ∀ z ∈ UnitRadiusDoubleConeSlice, dnCombinedShiftRic H i z = RHS_i i z := by
        intro z hz; dsimp [RHS_i]; rw [dnCombinedShiftRic_eq_unit hH2 i hz]
      rw [sphereProjDerivWithin_congr_unitSlice i
        ((contDiffOn_dnCombinedShiftRic (n := 2) hH.cn i).of_le (by norm_num)) hRHS_c1 hEq_i y hy]
      dsimp [RHS_i]
      rw [sphereProjDerivWithin_add i ((((t1.add t2).sub t3).sub t4).sub t5) t6 hy_cone,
        sphereProjDerivWithin_sub i (((t1.add t2).sub t3).sub t4) t5 hy_cone,
        sphereProjDerivWithin_sub i ((t1.add t2).sub t3) t4 hy_cone,
        sphereProjDerivWithin_sub i (t1.add t2) t3 hy_cone,
        sphereProjDerivWithin_add i t1 t2 hy_cone,
        sphereProjDerivWithin_x0_poly_mul i hP1 ((contDiffOn_dt2Within (n := 2) (hc_b4 i)).of_le (by norm_num)) hy_cone,
        sphereProjDerivWithin_x0_poly_mul i hP2 ((contDiffOn_dtWithin (n := 3) (hc_b4 i)).of_le (by norm_num)) hy_cone,
        sphereProjDerivWithin_x0_poly_mul i hP3 ((hc_b4 i).of_le (by norm_num)) hy_cone,
        sphereProjDerivWithin_x0_poly_mul i hP4 ((contDiffOn_so3DerivWithin (n := 2) i hc_pc3).of_le (by norm_num)) hy_cone,
        sphereProjDerivWithin_x0_poly_mul i hP5 ((contDiffOn_sphereProjDerivWithin (n := 3) i hc_a4).of_le (by norm_num)) hy_cone,
        sphereProjDerivWithin_x0_poly_mul i hP6
          ((contDiffOn_sphereProjDerivWithin (n := 2) i (contDiffOn_dtWithin (n := 3) hc_q4)).of_le (by norm_num)) hy_cone]
    have hdt_pd := dtWithin_dnPsiDiv_eq (fun μ ν => (hH.cn μ ν).of_le (by norm_num)) y hy_cone
    have hdt2_pd : dt2Within (dnPsiDiv H) y =
        ∑ i : Fin 3, sphereProjDerivWithin i (dt2Within (dnShift H i)) y := by
      have hdt_all := dtWithin_dnPsiDiv_eq (fun μ ν => (hH.cn μ ν).of_le (by norm_num))
      have hc1 : ∀ i, ContDiffOn ℝ 1 (sphereProjDerivWithin i (dtWithin (dnShift H i)))
          SelfSimilarDoubleCone :=
        fun i => (contDiffOn_sphereProjDerivWithin (n := 2) i
          (contDiffOn_dtWithin (n := 3) (hc_b4 i))).of_le (by norm_num)
      have hsum3 : ∀ z ∈ SelfSimilarDoubleCone,
          dtWithin (dnPsiDiv H) z =
            (sphereProjDerivWithin 0 (dtWithin (dnShift H 0)) z +
              sphereProjDerivWithin 1 (dtWithin (dnShift H 1)) z) +
              sphereProjDerivWithin 2 (dtWithin (dnShift H 2)) z := by
        intro z hz; rw [hdt_all z hz, Fin.sum_univ_three]
      change dtWithin (dtWithin (dnPsiDiv H)) y = _
      rw [dtWithin_cone_congr hsum3 hy_cone,
        dtWithin_add ((hc1 0).add (hc1 1)) (hc1 2) hy_cone,
        dtWithin_add (hc1 0) (hc1 1) hy_cone,
        Fin.sum_univ_three,
        ← sphereProjDerivWithin_comm_dt 0 ((contDiffOn_dtWithin (n := 3) (hc_b4 0)).of_le (by norm_num)) y hy_cone,
        ← sphereProjDerivWithin_comm_dt 1 ((contDiffOn_dtWithin (n := 3) (hc_b4 1)).of_le (by norm_num)) y hy_cone,
        ← sphereProjDerivWithin_comm_dt 2 ((contDiffOn_dtWithin (n := 3) (hc_b4 2)).of_le (by norm_num)) y hy_cone]
      rfl
    have hpc0 := (sphere_grad_curl_div_lap_unit (hc_pc3.of_le (by norm_num)) hy).2.1
    have hpa := (sphere_grad_curl_div_lap_unit (hc_a4.of_le (by norm_num)) hy).2.2
    have hpq := (sphere_grad_curl_div_lap_unit
      ((contDiffOn_dtWithin (n := 3) hc_q4).of_le (by norm_num)) hy).2.2
    simp only [hPi, hdt_pd, hdt2_pd]
    unfold dnPsiDiv
    simp only [Fin.sum_univ_three] at hpc0 hpa hpq ⊢
    linear_combination -(1 + y 0) * hpc0 - 8 * hpa + (1 / 2 : ℝ) * (1 + y 0) ^ 2 * hpq
  -- 3. Differentiate `hDivC_slice` in `t` at `x`
  have hdt_DivC :
      dtWithin (fun y => ∑ i : Fin 3, sphereProjDerivWithin i (dnCombinedShiftRic H i) y) x =
        (1 - 2 * x 0 - 3 * x 0 ^ 2) * dt2Within (dnPsiDiv H) x +
          (1 + x 0) * (1 - x 0 ^ 2) * dtWithin (dt2Within (dnPsiDiv H)) x +
          2 * dtWithin (dnPsiDiv H) x + 2 * (1 + x 0) * dt2Within (dnPsiDiv H) x -
          2 * dtWithin (dnPsiDiv H) x - 8 * dtWithin (sphereLapWithin (dnAlpha H)) x +
          (1 + x 0) * dtWithin (sphereLapWithin (dnQvv H)) x +
          (1 / 2 : ℝ) * (1 + x 0) ^ 2 * dt2Within (sphereLapWithin (dnQvv H)) x := by
    have hDivC_slice' : ∀ y ∈ UnitRadiusDoubleConeSlice,
        (∑ i : Fin 3, sphereProjDerivWithin i (dnCombinedShiftRic H i) y) =
          (((((1 + y 0) * (1 - y 0 ^ 2)) * dt2Within (dnPsiDiv H) y +
            (2 * (1 + y 0)) * dtWithin (dnPsiDiv H) y) - 2 * dnPsiDiv H y) -
            8 * sphereLapWithin (dnAlpha H) y) +
            ((1 / 2 : ℝ) * (1 + y 0) ^ 2) * dtWithin (sphereLapWithin (dnQvv H)) y := by
      intro y hy
      rw [hDivC_slice y hy,
        sphereLapWithin_comm_dt (hc_q4.of_le (by norm_num)) y
          (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy)]
    have q1 : ContDiffOn ℝ 1 (fun y => (1 + y 0) * (1 - y 0 ^ 2)) SelfSimilarDoubleCone :=
      (contDiffOn_const.add (hc_c0 1)).mul (contDiffOn_const.sub ((hc_c0 1).pow 2))
    have q2 : ContDiffOn ℝ 1 (fun y => 2 * (1 + y 0)) SelfSimilarDoubleCone :=
      contDiffOn_const.mul (contDiffOn_const.add (hc_c0 1))
    have q5 : ContDiffOn ℝ 1 (fun y => (1 / 2 : ℝ) * (1 + y 0) ^ 2) SelfSimilarDoubleCone :=
      contDiffOn_const.mul ((contDiffOn_const.add (hc_c0 1)).pow 2)
    have v1 := contDiffOn_dt2Within (n := 1) hc_pd3
    have v2 : ContDiffOn ℝ 1 (dtWithin (dnPsiDiv H)) SelfSimilarDoubleCone :=
      (contDiffOn_dtWithin (n := 2) hc_pd3).of_le (by norm_num)
    have v3 : ContDiffOn ℝ 1 (fun y => (2 : ℝ) * dnPsiDiv H y) SelfSimilarDoubleCone :=
      contDiffOn_const.mul (hc_pd3.of_le (by norm_num))
    have v4 : ContDiffOn ℝ 1 (fun y => (8 : ℝ) * sphereLapWithin (dnAlpha H) y)
        SelfSimilarDoubleCone :=
      contDiffOn_const.mul ((contDiffOn_sphereLapWithin (n := 2) hc_a4).of_le (by norm_num))
    have v5 := contDiffOn_dtWithin (n := 1) (contDiffOn_sphereLapWithin (n := 2) hc_q4)
    rw [dtWithin_congr_unitSlice
      (ContDiffOn.sum fun i _ =>
        contDiffOn_sphereProjDerivWithin (n := 1) i (contDiffOn_dnCombinedShiftRic (n := 2) hH.cn i))
      (((((q1.mul v1).add (q2.mul v2)).sub v3).sub v4).add (q5.mul v5))
      hDivC_slice' x hx]
    have hdq1 : dtWithin (fun y => (1 + y 0) * (1 - y 0 ^ 2)) x = 1 - 2 * x 0 - 3 * x 0 ^ 2 := by
      have hp1 : ContDiffOn ℝ 1 (fun y : Spacetime4 => 1 + y 0) SelfSimilarDoubleCone :=
        contDiffOn_const.add (hc_c0 1)
      have hp2 : ContDiffOn ℝ 1 (fun y : Spacetime4 => 1 - y 0 * y 0) SelfSimilarDoubleCone :=
        contDiffOn_const.sub ((hc_c0 1).mul (hc_c0 1))
      have hr : (fun y : Spacetime4 => (1 + y 0) * (1 - y 0 ^ 2)) =
          fun y => (1 + y 0) * (1 - y 0 * y 0) := by funext y; ring
      unfold dtWithin
      rw [hr, partialDerivWithin_cone_mul_fn hp1 hp2 0 x hx_cone,
        partialDerivWithin_cone_add_fn contDiffOn_const (hc_c0 1) 0 x hx_cone,
        partialDerivWithin_cone_sub_fn contDiffOn_const ((hc_c0 1).mul (hc_c0 1)) 0 x hx_cone,
        partialDerivWithin_cone_mul_fn (hc_c0 1) (hc_c0 1) 0 x hx_cone,
        partialDerivWithin_const]
      change (0 + dtWithin (fun z => z 0) x) * (1 - x 0 * x 0) +
        (1 + x 0) * (0 - (dtWithin (fun z => z 0) x * x 0 + x 0 * dtWithin (fun z => z 0) x)) = _
      rw [hdt_x0 x hx_cone]; ring
    have hdq2 : dtWithin (fun y => 2 * (1 + y 0)) x = 2 := by
      rw [dtWithin_mul contDiffOn_const (contDiffOn_const.add (hc_c0 1)) hx_cone,
        dtWithin_add contDiffOn_const (hc_c0 1) hx_cone,
        dtWithin_const, dtWithin_const, hdt_x0 x hx_cone]
      ring
    have hdq5 : dtWithin (fun y => (1 / 2 : ℝ) * (1 + y 0) ^ 2) x = 1 + x 0 := by
      have hp1 : ContDiffOn ℝ 1 (fun y : Spacetime4 => 1 + y 0) SelfSimilarDoubleCone :=
        contDiffOn_const.add (hc_c0 1)
      have hr : (fun y : Spacetime4 => (1 / 2 : ℝ) * (1 + y 0) ^ 2) =
          fun y => (1 / 2 : ℝ) * ((1 + y 0) * (1 + y 0)) := by funext y; ring
      rw [hr, dtWithin_mul contDiffOn_const (hp1.mul hp1) hx_cone,
        dtWithin_mul hp1 hp1 hx_cone,
        dtWithin_add contDiffOn_const (hc_c0 1) hx_cone,
        dtWithin_const, dtWithin_const, hdt_x0 x hx_cone]
      ring
    rw [dtWithin_add ((((q1.mul v1).add (q2.mul v2)).sub v3).sub v4) (q5.mul v5) hx_cone,
      dtWithin_sub (((q1.mul v1).add (q2.mul v2)).sub v3) v4 hx_cone,
      dtWithin_sub ((q1.mul v1).add (q2.mul v2)) v3 hx_cone,
      dtWithin_add (q1.mul v1) (q2.mul v2) hx_cone,
      dtWithin_mul q1 v1 hx_cone,
      dtWithin_mul q2 v2 hx_cone,
      dtWithin_mul contDiffOn_const (hc_pd3.of_le (by norm_num)) hx_cone,
      dtWithin_mul contDiffOn_const ((contDiffOn_sphereLapWithin (n := 2) hc_a4).of_le (by norm_num)) hx_cone,
      dtWithin_mul q5 v5 hx_cone,
      dtWithin_const, dtWithin_const, hdq1, hdq2, hdq5]
    change (((((1 - 2 * x 0 - 3 * x 0 ^ 2) * dt2Within (dnPsiDiv H) x +
      (1 + x 0) * (1 - x 0 ^ 2) * dtWithin (dt2Within (dnPsiDiv H)) x) +
      (2 * dtWithin (dnPsiDiv H) x + 2 * (1 + x 0) * dt2Within (dnPsiDiv H) x)) -
      (0 * dnPsiDiv H x + 2 * dtWithin (dnPsiDiv H) x)) -
      (0 * sphereLapWithin (dnAlpha H) x + 8 * dtWithin (sphereLapWithin (dnAlpha H)) x)) +
      ((1 + x 0) * dtWithin (sphereLapWithin (dnQvv H)) x +
        (1 / 2 : ℝ) * (1 + x 0) ^ 2 * dt2Within (sphereLapWithin (dnQvv H)) x) = _
    ring
  -- 4. Evaluate `sphereLapWithin` of `Id 1` and `Id 2` at `x`
  have hLap_poly : ∀ (P : ℝ → ℝ) (F : Spacetime4 → ℝ),
      ContDiff ℝ 1 P → ContDiffOn ℝ 2 F SelfSimilarDoubleCone →
      sphereLapWithin (fun y => P (y 0) * F y) x = P (x 0) * sphereLapWithin F x := by
    intro P F hP hF2
    unfold sphereLapWithin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ y ∈ SelfSimilarDoubleCone,
        so3DerivWithin k (fun z => P (z 0) * F z) y = P (y 0) * so3DerivWithin k F y :=
      fun y hy => so3DerivWithin_x0_poly_mul k hP (hF2.of_le (by norm_num)) hy
    have hcongr := so3DerivWithin_cone_congr k h1 hx_cone
    rw [hcongr, so3DerivWithin_x0_poly_mul k hP (contDiffOn_so3DerivWithin (n := 1) k hF2) hx_cone]
  have hLap_add : ∀ A B : Spacetime4 → ℝ,
      ContDiffOn ℝ 2 A SelfSimilarDoubleCone → ContDiffOn ℝ 2 B SelfSimilarDoubleCone →
      sphereLapWithin (fun y => A y + B y) x = sphereLapWithin A x + sphereLapWithin B x := by
    intro A B hA2 hB2
    unfold sphereLapWithin
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ y ∈ SelfSimilarDoubleCone,
        so3DerivWithin k (fun z => A z + B z) y = so3DerivWithin k A y + so3DerivWithin k B y :=
      fun y hy => so3DerivWithin_add k (hA2.of_le (by norm_num)) (hB2.of_le (by norm_num)) hy
    have hcongr := so3DerivWithin_cone_congr k h1 hx_cone
    rw [hcongr, so3DerivWithin_add k (contDiffOn_so3DerivWithin (n := 1) k hA2)
      (contDiffOn_so3DerivWithin (n := 1) k hB2) hx_cone]
  have hLap_sub : ∀ A B : Spacetime4 → ℝ,
      ContDiffOn ℝ 2 A SelfSimilarDoubleCone → ContDiffOn ℝ 2 B SelfSimilarDoubleCone →
      sphereLapWithin (fun y => A y - B y) x = sphereLapWithin A x - sphereLapWithin B x := by
    intro A B hA2 hB2
    have hr : (fun y => A y - B y) = fun y => A y + (-1 : ℝ) * B y := by funext y; ring
    rw [hr, hLap_add A (fun y => (-1 : ℝ) * B y) hA2 (contDiffOn_const.mul hB2),
      hLap_poly (fun _ => (-1 : ℝ)) B contDiff_const hB2]
    ring
  have hLap_Id1 :
      sphereLapWithin
        (fun y => bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H y)
          (incomingNullGen y) (incomingNullGen y)) x =
        -(1 / 2 : ℝ) * (1 + x 0) ^ 2 * sphereLapWithin (dt2Within (dnTrG H)) x -
          4 * (1 + x 0) * dtWithin (sphereLapWithin (dnAlpha H)) x := by
    have p1 : ContDiff ℝ 1 (fun t : ℝ => -(1 / 2 : ℝ) * (1 + t) ^ 2) := by fun_prop
    have p2 : ContDiff ℝ 1 (fun t : ℝ => 4 * (1 + t)) := by fun_prop
    have c1 : ContDiffOn ℝ 2 (fun y => (-(1 / 2 : ℝ) * (1 + y 0) ^ 2) * dt2Within (dnTrG H) y)
        SelfSimilarDoubleCone :=
      (contDiffOn_const.mul ((contDiffOn_const.add (hc_c0 2)).pow 2)).mul
        (contDiffOn_dt2Within (n := 2) hc_t4)
    have c2 : ContDiffOn ℝ 2 (fun y => (4 * (1 + y 0)) * dtWithin (dnAlpha H) y)
        SelfSimilarDoubleCone :=
      (contDiffOn_const.mul (contDiffOn_const.add (hc_c0 2))).mul
        ((contDiffOn_dtWithin (n := 3) hc_a4).of_le (by norm_num))
    rw [sphereLapWithin_congr_unitSlice
      (contDiffOn_bilinearEval (contDiffOn_linearizedRicciWithin_entry (n := 2) hH.cn)
        (contDiffOn_incomingNullGen 2) (contDiffOn_incomingNullGen 2))
      (c1.sub c2) (fun y hy => linearizedRicciWithin_in_in_unit hH2 y hy) x hx,
      hLap_sub _ _ c1 c2,
      hLap_poly _ _ p1 (contDiffOn_dt2Within (n := 2) hc_t4),
      hLap_poly _ _ p2 ((contDiffOn_dtWithin (n := 3) hc_a4).of_le (by norm_num)),
      sphereLapWithin_comm_dt (hc_a4.of_le (by norm_num)) x hx_cone]
  have hLap_Id2 :
      sphereLapWithin
        (fun y => bilinearEval (linearizedRicciWithin SelfSimilarDoubleCone H y)
          (outgoingNullGen y) (outgoingNullGen y)) x =
        -(1 / 2 : ℝ) * (1 - x 0) ^ 2 * sphereLapWithin (dt2Within (dnTrG H)) x +
          4 * (1 - x 0) * dtWithin (sphereLapWithin (dnAlpha H)) x -
          (1 - x 0) * dtWithin (sphereLapWithin (dnPsiDiv H)) x -
          sphereLapWithin (dnPsiDiv H) x +
          dtWithin (sphereLapWithin (dnQvv H)) x -
          (1 / 2 : ℝ) * sphereLapWithin (sphereLapWithin (dnQvv H)) x := by
    have p1 : ContDiff ℝ 1 (fun t : ℝ => -(1 / 2 : ℝ) * (1 - t) ^ 2) := by fun_prop
    have p2 : ContDiff ℝ 1 (fun t : ℝ => 4 * (1 - t)) := by fun_prop
    have p3 : ContDiff ℝ 1 (fun t : ℝ => 1 - t) := by fun_prop
    have p6 : ContDiff ℝ 1 (fun _ : ℝ => (1 / 2 : ℝ)) := by fun_prop
    have c1 : ContDiffOn ℝ 2 (fun y => (-(1 / 2 : ℝ) * (1 - y 0) ^ 2) * dt2Within (dnTrG H) y)
        SelfSimilarDoubleCone :=
      (contDiffOn_const.mul ((contDiffOn_const.sub (hc_c0 2)).pow 2)).mul
        (contDiffOn_dt2Within (n := 2) hc_t4)
    have c2 : ContDiffOn ℝ 2 (fun y => (4 * (1 - y 0)) * dtWithin (dnAlpha H) y)
        SelfSimilarDoubleCone :=
      (contDiffOn_const.mul (contDiffOn_const.sub (hc_c0 2))).mul
        ((contDiffOn_dtWithin (n := 3) hc_a4).of_le (by norm_num))
    have c3 : ContDiffOn ℝ 2 (fun y => (1 - y 0) * dtWithin (dnPsiDiv H) y)
        SelfSimilarDoubleCone :=
      (contDiffOn_const.sub (hc_c0 2)).mul (contDiffOn_dtWithin (n := 2) hc_pd3)
    have c4 : ContDiffOn ℝ 2 (dnPsiDiv H) SelfSimilarDoubleCone := hc_pd3.of_le (by norm_num)
    have c5 : ContDiffOn ℝ 2 (dtWithin (dnQvv H)) SelfSimilarDoubleCone :=
      (contDiffOn_dtWithin (n := 3) hc_q4).of_le (by norm_num)
    have c6 : ContDiffOn ℝ 2 (fun y => (1 / 2 : ℝ) * sphereLapWithin (dnQvv H) y)
        SelfSimilarDoubleCone :=
      contDiffOn_const.mul (contDiffOn_sphereLapWithin (n := 2) hc_q4)
    rw [sphereLapWithin_congr_unitSlice
      (contDiffOn_bilinearEval (contDiffOn_linearizedRicciWithin_entry (n := 2) hH.cn)
        (contDiffOn_outgoingNullGen 2) (contDiffOn_outgoingNullGen 2))
      (((((c1.add c2).sub c3).sub c4).add c5).sub c6)
      (fun y hy => linearizedRicciWithin_out_out_unit hH2 y hy) x hx,
      hLap_sub _ _ ((((c1.add c2).sub c3).sub c4).add c5) c6,
      hLap_add _ _ (((c1.add c2).sub c3).sub c4) c5,
      hLap_sub _ _ ((c1.add c2).sub c3) c4,
      hLap_sub _ _ (c1.add c2) c3,
      hLap_add _ _ c1 c2,
      hLap_poly _ _ p1 (contDiffOn_dt2Within (n := 2) hc_t4),
      hLap_poly _ _ p2 ((contDiffOn_dtWithin (n := 3) hc_a4).of_le (by norm_num)),
      hLap_poly _ _ p3 (contDiffOn_dtWithin (n := 2) hc_pd3),
      hLap_poly _ _ p6 (contDiffOn_sphereLapWithin (n := 2) hc_q4),
      sphereLapWithin_comm_dt (hc_a4.of_le (by norm_num)) x hx_cone,
      sphereLapWithin_comm_dt hc_pd3 x hx_cone,
      sphereLapWithin_comm_dt (hc_q4.of_le (by norm_num)) x hx_cone]
  rw [hdt_Qpol, hdt_DivC, hLap_Id1, hLap_Id2]
  unfold dnPolarWaveOp
  ring

end

end TruthMines.SelfSimilarVacuumTwist
