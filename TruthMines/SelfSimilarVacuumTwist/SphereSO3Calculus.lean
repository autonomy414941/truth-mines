import TruthMines.SelfSimilarVacuumTwist.DoubleNullGaugeAndData

/-!
# Pole-Free Global `SO(3)` Calculus on `S²`, Spin-1 & Spin-2 Bochner Inequalities, and Damped Wave / Hardy Energy Estimates on `W₁`

This module establishes the global Cartesian `SO(3)` differential and integral calculus on the
compact unit-radius double-cone cross-section `UnitRadiusDoubleConeSlice` (`W₁ ≅ [-1, 1] × S²`),
completely free of spherical-coordinate pole singularities:

1. **Intrinsic Higher-Order Regularity and `SO(3)` Differential Operators**:
   Defines `so3DerivWithin k`, `sphereProjDerivWithin i`, and `sphereLapWithin` on
   `SelfSimilarDoubleCone`, proves general `ContDiffOn ℝ (n + 1) → ContDiffOn ℝ n` regularity for
   `partialDerivWithin SelfSimilarDoubleCone`, and proves commutation of `∂_t`
   (`partialDerivWithin SelfSimilarDoubleCone · 0`) with `so3DerivWithin`, `sphereProjDerivWithin`,
   and `sphereLapWithin`.
2. **Global `SO(3)` Integration by Parts on `S²`**:
   Reuses `sphereAvg_eq_of_divergence` from `MultivariableIBP.lean` to prove
   `sphereAvg (so3DerivWithin k F) s = 0` for all `k : Fin 3` and every `C¹` scalar field `F` on
   `SelfSimilarDoubleCone`, together with `SO(3)` product integration by parts and spherical
   Laplacian integration by parts `sphereAvg (Δ_{S²} A * B) = -∑_k sphereAvg (Ω_k A * Ω_k B)`.
3. **Spin-1 and Spin-2 `SO(3)` Bochner Inequalities on `S²`**:
   Proves the exact polynomial Spin-1 Bochner divergence identity and Spin-2 algebraic curl–div
   duality on `r² = 1`, yielding
   - `sphereAvg (∑_i b_i²) s ≤ sphereAvg ((∑_k Ω_k b_k)² + (∑_i P_i b_i)²) s` for `C²`
     sphere-tangent vector fields `b`, and
   - `sphereAvg (∑_{k, i} G_{k, i}²) s ≤ 2 * sphereAvg (∑_i (∑_k P_k G_{k, i})²) s` for `C²`
     symmetric trace-free sphere-tangent `3 × 3` tensor fields `G`.
4. **Damped Wave Energy, Poincaré, and Hardy Estimates on `W₁ = [-1, 1] × S²`**:
   Proves the positive-damping (`2c - s ≥ 2c - 1 > 0`) wave-operator `L²(W₁)` energy inequality
   together with 1D/3D Poincaré and Hardy inequalities on `[-1, 1] × S²`.
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 1: Intrinsic `ContDiffOn` Regularity, `SO(3)` Operators, and `∂_t` Commutation -/

/-- General `ContDiffOn` decrement rule for `partialDerivWithin SelfSimilarDoubleCone`:
if `F` is `C^{n+1}` on `SelfSimilarDoubleCone`, then `partialDerivWithin SelfSimilarDoubleCone F α`
is `C^n` on `SelfSimilarDoubleCone`. -/
theorem contDiffOn_partialDerivWithin_succ {n : ℕ} {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) F SelfSimilarDoubleCone) (α : Fin 4) :
    ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun y => partialDerivWithin SelfSimilarDoubleCone F α y) SelfSimilarDoubleCone := by
  let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single α (1 : ℝ))
  have hf : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fderivWithin ℝ F SelfSimilarDoubleCone) SelfSimilarDoubleCone :=
    hF.fderivWithin uniqueDiffOn_selfSimilarDoubleCone (m := (n : ℕ∞)) (by norm_cast)
  exact L.contDiff.comp_contDiffOn hf

theorem contDiffOn_coord (n : WithTop ℕ∞) (μ : Fin 4) :
    ContDiffOn ℝ n (fun x : Spacetime4 => x μ) SelfSimilarDoubleCone :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.contDiffOn

theorem contDiffOn_spatialRadiusSq (n : WithTop ℕ∞) :
    ContDiffOn ℝ n spatialRadiusSq SelfSimilarDoubleCone := by
  unfold spatialRadiusSq
  exact (((contDiffOn_coord n 1).pow 2).add ((contDiffOn_coord n 2).pow 2)).add
    ((contDiffOn_coord n 3).pow 2)

theorem contDiffOn_so3Gen (n : WithTop ℕ∞) (k : Fin 3) (α : Fin 4) :
    ContDiffOn ℝ n (fun x => so3Gen k x α) SelfSimilarDoubleCone := by
  fin_cases k <;> fin_cases α <;>
    simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
      fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
      so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  all_goals
    first
    | exact contDiffOn_const
    | exact contDiffOn_coord n _
    | exact (contDiffOn_coord n _).neg

theorem contDiffOn_sphereProjVec (n : WithTop ℕ∞) (i : Fin 3) (α : Fin 4) :
    ContDiffOn ℝ n (fun x => sphereProjVec i x α) SelfSimilarDoubleCone := by
  by_cases h0 : α = 0
  · subst h0
    have heq : (fun x => sphereProjVec i x 0) = fun _ => 0 := by
      funext x; exact sphereProjVec_zero i x
    rw [heq]
    exact contDiffOn_const
  · have heq : (fun x => sphereProjVec i x α) =
        fun x => (if α = i.succ then (1 : ℝ) else 0) -
          (x i.succ * x α) / spatialRadiusSq x := by
      funext x; simp [sphereProjVec, h0]
    rw [heq]
    refine contDiffOn_const.sub ?_
    exact ((contDiffOn_coord n i.succ).mul (contDiffOn_coord n α)).div
      (contDiffOn_spatialRadiusSq n) fun x hx => ne_of_gt hx.1

/-- Intrinsic `SO(3)` rotation derivative `(Ω_k^W F)(x) = ∑_α (so3Gen k x α) ∂^W_α F(x)`. -/
noncomputable def so3DerivWithin (k : Fin 3) (F : Spacetime4 → ℝ) (x : Spacetime4) : ℝ :=
  ∑ α : Fin 4, so3Gen k x α * partialDerivWithin SelfSimilarDoubleCone F α x

/-- Ambient `SO(3)` rotation derivative `(Ω_k F)(x) = ∑_α (so3Gen k x α) ∂_α F(x)`. -/
noncomputable def so3Deriv (k : Fin 3) (F : Spacetime4 → ℝ) (x : Spacetime4) : ℝ :=
  ∑ α : Fin 4, so3Gen k x α * partialDeriv F α x

/-- Intrinsic tangential sphere-projection derivative `(P_i^W F)(x) = ∑_α (P_i(x)_α) ∂^W_α F(x)`. -/
noncomputable def sphereProjDerivWithin (i : Fin 3) (F : Spacetime4 → ℝ) (x : Spacetime4) : ℝ :=
  ∑ α : Fin 4, sphereProjVec i x α * partialDerivWithin SelfSimilarDoubleCone F α x

/-- Ambient tangential sphere-projection derivative `(P_i F)(x) = ∑_α (P_i(x)_α) ∂_α F(x)`. -/
noncomputable def sphereProjDeriv (i : Fin 3) (F : Spacetime4 → ℝ) (x : Spacetime4) : ℝ :=
  ∑ α : Fin 4, sphereProjVec i x α * partialDeriv F α x

/-- Intrinsic spherical Laplacian `(Δ_{S²}^W F)(x) = ∑_{k : Fin 3} Ω_k^W (Ω_k^W F)(x)`. -/
noncomputable def sphereLapWithin (F : Spacetime4 → ℝ) (x : Spacetime4) : ℝ :=
  ∑ k : Fin 3, so3DerivWithin k (so3DerivWithin k F) x

theorem contDiffOn_so3DerivWithin {n : ℕ} (k : Fin 3) {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) F SelfSimilarDoubleCone) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (so3DerivWithin k F) SelfSimilarDoubleCone := by
  unfold so3DerivWithin
  exact ContDiffOn.sum fun α _ =>
    (contDiffOn_so3Gen (n : WithTop ℕ∞) k α).mul (contDiffOn_partialDerivWithin_succ hF α)

theorem contDiffOn_sphereProjDerivWithin {n : ℕ} (i : Fin 3) {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) F SelfSimilarDoubleCone) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (sphereProjDerivWithin i F) SelfSimilarDoubleCone := by
  unfold sphereProjDerivWithin
  exact ContDiffOn.sum fun α _ =>
    (contDiffOn_sphereProjVec (n : WithTop ℕ∞) i α).mul (contDiffOn_partialDerivWithin_succ hF α)

theorem contDiffOn_sphereLapWithin {n : ℕ} {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) F SelfSimilarDoubleCone) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (sphereLapWithin F) SelfSimilarDoubleCone := by
  unfold sphereLapWithin
  refine ContDiffOn.sum fun k _ => ?_
  have h1 : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (so3DerivWithin k F) SelfSimilarDoubleCone :=
    contDiffOn_so3DerivWithin (n := n + 1) k hF
  exact contDiffOn_so3DerivWithin (n := n) k h1

theorem so3DerivWithin_eq_so3Deriv_on_interior (k : Fin 3) (F : Spacetime4 → ℝ)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) :
    so3DerivWithin k F x = so3Deriv k F x := by
  unfold so3DerivWithin so3Deriv
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [partialDerivWithin_eq_partialDeriv_on_interior F α hx]

theorem sphereProjDerivWithin_eq_sphereProjDeriv_on_interior (i : Fin 3) (F : Spacetime4 → ℝ)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleConeInterior) :
    sphereProjDerivWithin i F x = sphereProjDeriv i F x := by
  unfold sphereProjDerivWithin sphereProjDeriv
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [partialDerivWithin_eq_partialDeriv_on_interior F α hx]

theorem sphereProjDerivWithin_eq_cross_so3DerivWithin (i : Fin 3) (F : Spacetime4 → ℝ)
    {x : Spacetime4} (hx : x ∈ SpatialNonzero) :
    sphereProjDerivWithin i F x =
      match i.val with
      | 0 => (-x 2 / spatialRadiusSq x) * so3DerivWithin 2 F x +
          (x 3 / spatialRadiusSq x) * so3DerivWithin 1 F x
      | 1 => (-x 3 / spatialRadiusSq x) * so3DerivWithin 0 F x +
          (x 1 / spatialRadiusSq x) * so3DerivWithin 2 F x
      | _ => (-x 1 / spatialRadiusSq x) * so3DerivWithin 1 F x +
          (x 2 / spatialRadiusSq x) * so3DerivWithin 0 F x := by
  have hvec := sphereProjVec_eq_cross_so3Gen i hx
  fin_cases i <;>
    (simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two] at hvec ⊢
     unfold sphereProjDerivWithin so3DerivWithin
     rw [hvec]
     simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
     ring)

theorem so3DerivWithin_mul (k : Fin 3) {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    so3DerivWithin k (fun y => A y * B y) x =
      so3DerivWithin k A x * B x + A x * so3DerivWithin k B x := by
  unfold so3DerivWithin
  have h1 : ∀ α : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun y => A y * B y) α x =
        partialDerivWithin SelfSimilarDoubleCone A α x * B x +
          A x * partialDerivWithin SelfSimilarDoubleCone B α x :=
    fun α => partialDerivWithin_cone_mul_fn hA hB α x hx
  simp only [h1, Fin.sum_univ_four]
  ring

theorem so3DerivWithin_add (k : Fin 3) {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    so3DerivWithin k (fun y => A y + B y) x =
      so3DerivWithin k A x + so3DerivWithin k B x := by
  unfold so3DerivWithin
  have h1 : ∀ α : Fin 4,
      partialDerivWithin SelfSimilarDoubleCone (fun y => A y + B y) α x =
        partialDerivWithin SelfSimilarDoubleCone A α x +
          partialDerivWithin SelfSimilarDoubleCone B α x :=
    fun α => partialDerivWithin_cone_add_fn hA hB α x hx
  simp only [h1, Fin.sum_univ_four]
  ring

theorem so3DerivWithin_sub (k : Fin 3) {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    so3DerivWithin k (fun y => A y - B y) x =
      so3DerivWithin k A x - so3DerivWithin k B x := by
  have hnegB : ContDiffOn ℝ 1 (fun y => (-1 : ℝ) * B y) SelfSimilarDoubleCone :=
    contDiffOn_const.mul hB
  have hrew : (fun y => A y - B y) = fun y => A y + (-1 : ℝ) * B y := by
    funext y; ring
  rw [hrew, so3DerivWithin_add k hA hnegB hx,
    so3DerivWithin_mul k contDiffOn_const hB hx]
  have hc0 : so3DerivWithin k (fun _ : Spacetime4 => (-1 : ℝ)) x = 0 := by
    unfold so3DerivWithin
    simp [partialDerivWithin_const]
  rw [hc0]
  ring

theorem so3DerivWithin_fin3_sum (k : Fin 3) {G : Fin 3 → Spacetime4 → ℝ}
    (hG : ∀ n : Fin 3, ContDiffOn ℝ 1 (G n) SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    so3DerivWithin k (fun y => ∑ n : Fin 3, G n y) x =
      ∑ n : Fin 3, so3DerivWithin k (G n) x := by
  have hrew : (fun y => ∑ n : Fin 3, G n y) = fun y => (G 0 y + G 1 y) + G 2 y := by
    funext y; rw [Fin.sum_univ_three]
  rw [hrew, so3DerivWithin_add k ((hG 0).add (hG 1)) (hG 2) hx,
    so3DerivWithin_add k (hG 0) (hG 1) hx, Fin.sum_univ_three]

/-- Exact commutation of `∂_t` (`partialDerivWithin SelfSimilarDoubleCone · 0`) and `so3DerivWithin k`
everywhere on `SelfSimilarDoubleCone` for any `C²` scalar field `F` (by interior Schwarz symmetry
and continuity up to the boundary cones). -/
theorem so3DerivWithin_comm_dt (k : Fin 3) {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 2 F SelfSimilarDoubleCone) :
    ∀ x ∈ SelfSimilarDoubleCone,
      so3DerivWithin k (fun y => partialDerivWithin SelfSimilarDoubleCone F 0 y) x =
        partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k F) 0 x := by
  refine eqOn_selfSimilarDoubleCone_of_interior
    (contDiffOn_so3DerivWithin (n := 0) k (contDiffOn_partialDerivWithin_succ (n := 1) hF 0)).continuousOn
    (contDiffOn_partialDerivWithin_succ (n := 0) (contDiffOn_so3DerivWithin (n := 1) k hF) 0).continuousOn
    ?_
  intro x hx
  have hF_c2 : ContDiffAt ℝ 2 F x :=
    hF.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
  have h1 : so3DerivWithin k (fun y => partialDerivWithin SelfSimilarDoubleCone F 0 y) x =
      ∑ α : Fin 4, so3Gen k x α * partialDeriv (fun y => partialDeriv F 0 y) α x := by
    unfold so3DerivWithin
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [partialDerivWithin_second_eq_on_interior F 0 α hx]
  have h2 : partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k F) 0 x =
      partialDeriv (so3Deriv k F) 0 x := by
    rw [partialDerivWithin_eq_partialDeriv_on_interior _ 0 hx]
    have hev : so3DerivWithin k F =ᶠ[𝓝 x] so3Deriv k F := by
      filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
      exact so3DerivWithin_eq_so3Deriv_on_interior k F hy
    rw [partialDeriv, partialDeriv, hev.fderiv_eq]
  rw [h1, h2]
  have hd_pd : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => partialDeriv F α y) x := by
    intro α
    let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single α (1 : ℝ))
    exact L.differentiableAt.comp x
      ((hF_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hd_so3 : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => so3Gen k y α) x := by
    intro α
    fin_cases k <;> fin_cases α <;>
      simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
        fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
        so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    all_goals
      first
      | exact differentiableAt_const _
      | exact differentiableAt_coord _ x
      | exact (differentiableAt_coord _ x).neg
  have hpd0_so3 : ∀ α : Fin 4, partialDeriv (fun y => so3Gen k y α) 0 x = 0 := by
    intro α
    fin_cases k <;> fin_cases α <;>
      simp [partialDeriv_const, partialDeriv_neg, partialDeriv_coord]
  have hrew : so3Deriv k F = fun y =>
      ((so3Gen k y 0 * partialDeriv F 0 y + so3Gen k y 1 * partialDeriv F 1 y) +
        so3Gen k y 2 * partialDeriv F 2 y) + so3Gen k y 3 * partialDeriv F 3 y := by
    funext y; unfold so3Deriv; rw [Fin.sum_univ_four]
  have hm : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => so3Gen k y α * partialDeriv F α y) x :=
    fun α => (hd_so3 α).fun_mul (hd_pd α)
  rw [hrew,
    partialDeriv_add (((hm 0).fun_add (hm 1)).fun_add (hm 2)) (hm 3) 0,
    partialDeriv_add ((hm 0).fun_add (hm 1)) (hm 2) 0,
    partialDeriv_add (hm 0) (hm 1) 0]
  simp only [partialDeriv_mul (hd_so3 _) (hd_pd _) 0, hpd0_so3, zero_mul, zero_add,
    Fin.sum_univ_four]
  rw [partialDeriv_comm_of_contDiffAt hF_c2 0 1,
    partialDeriv_comm_of_contDiffAt hF_c2 0 2,
    partialDeriv_comm_of_contDiffAt hF_c2 0 3]

/-! ## Part 2: Global `SO(3)` Integration by Parts on `S²` -/

/-- Lift any `C¹` scalar field `F` on `SelfSimilarDoubleCone` to `ConeJet1 (fun _ => 0)`. -/
def ConeJet1.ofScalar {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone) :
    ConeJet1 (fun _ => (0 : MetricTensor4)) where
  pj := fun x => ⟨F x, fun α => partialDerivWithin SelfSimilarDoubleCone F α x⟩
  contOn := hF.continuousOn
  contOn_d := fun α => continuousOn_partialDerivWithin_of_contDiffOn hF le_rfl α
  diffAt := fun _ hx =>
    (hF.contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)).differentiableAt one_ne_zero
  pd_eq := fun _ hx α =>
    (partialDerivWithin_eq_partialDeriv_on_interior F α hx).symm

theorem sphereAvg_zero (s : ℝ) : sphereAvg (fun _ _ _ => (0 : ℝ)) s = 0 := by
  simp [sphereAvg, azimuthalAvg]

theorem ContOnCube.sphereAvg_nonneg {F : ℝ → ℝ → ℝ → ℝ}
    (_hF : ContOnCube F) {s : ℝ} (_hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hnn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ F s u φ) :
    0 ≤ sphereAvg F s := by
  have hle_u : (-1 : ℝ) ≤ 1 := by norm_num
  have hle_phi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  unfold sphereAvg
  refine intervalIntegral.integral_nonneg hle_u fun u hu => ?_
  unfold azimuthalAvg
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hle_phi fun φ hφ => hnn u hu φ hφ

theorem ContOnCube.sphereAvg_mono {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) (hG : ContOnCube G) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hle : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ ∈ Set.Icc 0 (2 * Real.pi), F s u φ ≤ G s u φ) :
    sphereAvg F s ≤ sphereAvg G s := by
  have hdiff_nn : 0 ≤ sphereAvg (fun t u φ => G t u φ - F t u φ) s :=
    (hG.sub hF).sphereAvg_nonneg hs fun u hu φ hφ => sub_nonneg.mpr (hle u hu φ hφ)
  rw [hG.sphereAvg_sub hF hs] at hdiff_nn
  linarith

theorem ContOnCube.sphereAvg_fin3_sum {F : Fin 3 → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ i : Fin 3, ContOnCube (F i)) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    sphereAvg (fun t u φ => ∑ i : Fin 3, F i t u φ) s =
      ∑ i : Fin 3, sphereAvg (F i) s := by
  have hrew : (fun t u φ => ∑ i : Fin 3, F i t u φ) =
      fun t u φ => (F 0 t u φ + F 1 t u φ) + F 2 t u φ := by
    funext t u φ; rw [Fin.sum_univ_three]
  rw [hrew, ((hF 0).add (hF 1)).sphereAvg_add (hF 2) hs,
    (hF 0).sphereAvg_add (hF 1) hs, Fin.sum_univ_three]

/-- **Fundamental `SO(3)` Divergence Annihilation on `S²`**:
for every `C¹` scalar field `F` on `SelfSimilarDoubleCone`, all three `SO(3)` generators `Ω_k`
have zero spherical average on every cross-section `s ∈ [-1, 1]`. -/
theorem sphereAvg_so3DerivWithin_eq_zero (k : Fin 3) {F : Spacetime4 → ℝ}
    (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone) :
    ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      sphereAvg (fun t u φ => so3DerivWithin k F (unitRadiusEmbed t u φ)) s = 0 := by
  let h0 : Spacetime4 → MetricTensor4 := fun _ => 0
  let CF : ConeJet1 h0 := ConeJet1.ofScalar hF
  let v1 : ConeJet1 h0 := ConeJet1.var1 h0
  let v2 : ConeJet1 h0 := ConeJet1.var2 h0
  let v3 : ConeJet1 h0 := ConeJet1.var3 h0
  have hL : ContOnCube (fun t u φ => so3DerivWithin k F (unitRadiusEmbed t u φ)) :=
    ContOnCube.embed (contDiffOn_so3DerivWithin (n := 0) k hF).continuousOn
  have hA : ContOnCube (fun _ _ _ => (0 : ℝ)) := ContOnCube.const 0
  fin_cases k
  · -- k = 0: Ω_0 = -x₃ ∂₂ + x₂ ∂₃; Phi = x₂ F, Psi = -(x₃ x₁) F
    let Phi : ConeJet1 h0 := v2.mul CF
    let Psi : ConeJet1 h0 := (v3.mul v1).neg.mul CF
    have heq := sphereAvg_eq_of_divergence hL hA Phi Psi
      (fun s _ φ => by
        have hy2 : unitRadiusEmbed s 1 φ 2 = 0 := by simp [unitRadiusEmbed]
        dsimp [Phi, v2, CF, ConeJet1.mul, ConeJet1.var2, ConeJet1.ofScalar,
          PolyJet1.mul, PolyJet1.var2]
        rw [hy2, zero_mul])
      (fun s _ φ => by
        have hy2 : unitRadiusEmbed s (-1) φ 2 = 0 := by simp [unitRadiusEmbed]
        dsimp [Phi, v2, CF, ConeJet1.mul, ConeJet1.var2, ConeJet1.ofScalar,
          PolyJet1.mul, PolyJet1.var2]
        rw [hy2, zero_mul])
      (fun s _ u hu φ => by
        have hsp := sphere_rel_unitRadiusEmbed s (Set.Ioo_subset_Icc_self hu) φ
        have hx3 : unitRadiusEmbed s u φ 3 = u := rfl
        dsimp [Phi, Psi, v1, v2, v3, CF, ConeJet1.mul, ConeJet1.neg,
          ConeJet1.var1, ConeJet1.var2, ConeJet1.var3, ConeJet1.ofScalar,
          PolyJet1.mul, PolyJet1.neg, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
          duScaledPJ, dphiPJ, so3DerivWithin]

        simp only [Fin.sum_univ_four,
          fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, hx3]
        linear_combination
          (u * partialDerivWithin SelfSimilarDoubleCone F 2 (unitRadiusEmbed s u φ)) * hsp)
    intro s hs
    simpa [sphereAvg_zero] using heq s hs
  · -- k = 1: Ω_1 = x₃ ∂₁ - x₁ ∂₃; Phi = -x₁ F, Psi = -(x₃ x₂) F
    let Phi : ConeJet1 h0 := v1.neg.mul CF
    let Psi : ConeJet1 h0 := (v3.mul v2).neg.mul CF
    have heq := sphereAvg_eq_of_divergence hL hA Phi Psi
      (fun s _ φ => by
        have hy1 : unitRadiusEmbed s 1 φ 1 = 0 := by simp [unitRadiusEmbed]
        dsimp [Phi, v1, CF, ConeJet1.mul, ConeJet1.neg, ConeJet1.var1, ConeJet1.ofScalar,
          PolyJet1.mul, PolyJet1.neg, PolyJet1.var1]
        rw [hy1, neg_zero, zero_mul])
      (fun s _ φ => by
        have hy1 : unitRadiusEmbed s (-1) φ 1 = 0 := by simp [unitRadiusEmbed]
        dsimp [Phi, v1, CF, ConeJet1.mul, ConeJet1.neg, ConeJet1.var1, ConeJet1.ofScalar,
          PolyJet1.mul, PolyJet1.neg, PolyJet1.var1]
        rw [hy1, neg_zero, zero_mul])
      (fun s _ u hu φ => by
        have hsp := sphere_rel_unitRadiusEmbed s (Set.Ioo_subset_Icc_self hu) φ
        have hx3 : unitRadiusEmbed s u φ 3 = u := rfl
        dsimp [Phi, Psi, v1, v2, v3, CF, ConeJet1.mul, ConeJet1.neg,
          ConeJet1.var1, ConeJet1.var2, ConeJet1.var3, ConeJet1.ofScalar,
          PolyJet1.mul, PolyJet1.neg, PolyJet1.var1, PolyJet1.var2, PolyJet1.var3,
          duScaledPJ, dphiPJ, so3DerivWithin]

        simp only [Fin.sum_univ_four,
          fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, hx3]
        linear_combination
          -(u * partialDerivWithin SelfSimilarDoubleCone F 1 (unitRadiusEmbed s u φ)) * hsp)
    intro s hs
    simpa [sphereAvg_zero] using heq s hs
  · -- k = 2: Ω_2 = -x₂ ∂₁ + x₁ ∂₂; Phi = 0, Psi = (1 - x₃²) F
    let Phi : ConeJet1 h0 := ConeJet1.const h0 0
    let Psi : ConeJet1 h0 := ((ConeJet1.const h0 1).sub (v3.mul v3)).mul CF
    have heq := sphereAvg_eq_of_divergence hL hA Phi Psi
      (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun s _ u _ φ => by
        have hx3 : unitRadiusEmbed s u φ 3 = u := rfl
        dsimp [Phi, Psi, v3, CF, ConeJet1.const, ConeJet1.sub, ConeJet1.mul,
          ConeJet1.var3, ConeJet1.ofScalar,
          PolyJet1.const, PolyJet1.sub, PolyJet1.mul, PolyJet1.var3,
          duScaledPJ, dphiPJ, so3DerivWithin]

        simp only [Fin.sum_univ_four,
          fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three, hx3]
        ring)
    intro s hs
    simpa [sphereAvg_zero] using heq s hs

/-- `SO(3)` product integration by parts on `S²`:
`sphereAvg (A * Ω_k B) s = -sphereAvg ((Ω_k A) * B) s`. -/
theorem sphereAvg_mul_so3DerivWithin (k : Fin 3) {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    sphereAvg (fun t u φ =>
      A (unitRadiusEmbed t u φ) * so3DerivWithin k B (unitRadiusEmbed t u φ)) s =
    -sphereAvg (fun t u φ =>
      so3DerivWithin k A (unitRadiusEmbed t u φ) * B (unitRadiusEmbed t u φ)) s := by
  have hzero := sphereAvg_so3DerivWithin_eq_zero k (hA.mul hB) s hs
  have hF1 : ContOnCube (fun t u φ =>
      so3DerivWithin k A (unitRadiusEmbed t u φ) * B (unitRadiusEmbed t u φ)) :=
    (ContOnCube.embed (contDiffOn_so3DerivWithin (n := 0) k hA).continuousOn).mul
      (ContOnCube.embed hB.continuousOn)
  have hF2 : ContOnCube (fun t u φ =>
      A (unitRadiusEmbed t u φ) * so3DerivWithin k B (unitRadiusEmbed t u φ)) :=
    (ContOnCube.embed hA.continuousOn).mul
      (ContOnCube.embed (contDiffOn_so3DerivWithin (n := 0) k hB).continuousOn)
  have hcongr : sphereAvg (fun t u φ =>
      so3DerivWithin k (fun y => A y * B y) (unitRadiusEmbed t u φ)) s =
    sphereAvg (fun t u φ =>
      so3DerivWithin k A (unitRadiusEmbed t u φ) * B (unitRadiusEmbed t u φ) +
      A (unitRadiusEmbed t u φ) * so3DerivWithin k B (unitRadiusEmbed t u φ)) s := by
    have hle_u : (-1 : ℝ) ≤ 1 := by norm_num
    unfold sphereAvg azimuthalAvg
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hle_u] at hu
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    exact so3DerivWithin_mul k hA hB (unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ)
  rw [hcongr, hF1.sphereAvg_add hF2 hs] at hzero
  linarith

/-- Spherical Laplacian integration by parts on `S²`:
`sphereAvg ((Δ_{S²} A) * B) s = -∑_k sphereAvg ((Ω_k A) * (Ω_k B)) s`. -/
theorem sphereAvg_sphereLapWithin_mul {A B : Spacetime4 → ℝ}
    (hA : ContDiffOn ℝ 2 A SelfSimilarDoubleCone)
    (hB : ContDiffOn ℝ 1 B SelfSimilarDoubleCone)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    sphereAvg (fun t u φ =>
      sphereLapWithin A (unitRadiusEmbed t u φ) * B (unitRadiusEmbed t u φ)) s =
    -∑ k : Fin 3, sphereAvg (fun t u φ =>
      so3DerivWithin k A (unitRadiusEmbed t u φ) *
        so3DerivWithin k B (unitRadiusEmbed t u φ)) s := by
  have hk_c1 : ∀ k : Fin 3, ContDiffOn ℝ 1 (so3DerivWithin k A) SelfSimilarDoubleCone :=
    fun k => contDiffOn_so3DerivWithin (n := 1) k hA
  have hterm_cont : ∀ k : Fin 3, ContOnCube (fun t u φ =>
      so3DerivWithin k (so3DerivWithin k A) (unitRadiusEmbed t u φ) *
        B (unitRadiusEmbed t u φ)) := fun k =>
    (ContOnCube.embed (contDiffOn_so3DerivWithin (n := 0) k (hk_c1 k)).continuousOn).mul
      (ContOnCube.embed hB.continuousOn)
  have hsum_eq : sphereAvg (fun t u φ =>
      sphereLapWithin A (unitRadiusEmbed t u φ) * B (unitRadiusEmbed t u φ)) s =
    sphereAvg (fun t u φ => ∑ k : Fin 3,
      so3DerivWithin k (so3DerivWithin k A) (unitRadiusEmbed t u φ) *
        B (unitRadiusEmbed t u φ)) s := by
    have hrew : (fun t u φ =>
        sphereLapWithin A (unitRadiusEmbed t u φ) * B (unitRadiusEmbed t u φ)) =
      fun t u φ => ∑ k : Fin 3,
        so3DerivWithin k (so3DerivWithin k A) (unitRadiusEmbed t u φ) *
          B (unitRadiusEmbed t u φ) := by
      funext t u φ; unfold sphereLapWithin; rw [Finset.sum_mul]
    rw [hrew]
  rw [hsum_eq, ContOnCube.sphereAvg_fin3_sum hterm_cont hs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hibp := sphereAvg_mul_so3DerivWithin k hB (hk_c1 k) hs
  have hcomm1 : (fun t u φ =>
      so3DerivWithin k (so3DerivWithin k A) (unitRadiusEmbed t u φ) *
        B (unitRadiusEmbed t u φ)) =
    fun t u φ =>
      B (unitRadiusEmbed t u φ) *
        so3DerivWithin k (so3DerivWithin k A) (unitRadiusEmbed t u φ) := by
    funext t u φ; ring
  have hcomm2 : (fun t u φ =>
      so3DerivWithin k A (unitRadiusEmbed t u φ) *
        so3DerivWithin k B (unitRadiusEmbed t u φ)) =
    fun t u φ =>
      so3DerivWithin k B (unitRadiusEmbed t u φ) *
        so3DerivWithin k A (unitRadiusEmbed t u φ) := by
    funext t u φ; ring
  rw [hcomm1, hibp, hcomm2]

/-! ## Part 3: Spin-1 and Spin-2 `SO(3)` Bochner Inequalities on `S²` -/

/-- **Spin-1 `SO(3)` Bochner Inequality on `S²`**:
for any `C²` sphere-tangent vector field `b : Fin 3 → Spacetime4 → ℝ` on `SelfSimilarDoubleCone`
(`x₁ b₀ + x₂ b₁ + x₃ b₂ = 0`), on every unit-radius cross-section `s ∈ [-1, 1]`,
`sphereAvg (∑_i b_i²) s ≤ sphereAvg ((∑_k Ω_k b_k)² + (∑_i P_i b_i)²) s`. -/
theorem sphereAvg_spin1_bochner_le {b : Fin 3 → Spacetime4 → ℝ}
    (hbC2 : ∀ i : Fin 3, ContDiffOn ℝ 2 (b i) SelfSimilarDoubleCone)
    (hbTan : ∀ x ∈ SelfSimilarDoubleCone,
      x 1 * b 0 x + x 2 * b 1 x + x 3 * b 2 x = 0)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    sphereAvg (fun t u φ => ∑ i : Fin 3, b i (unitRadiusEmbed t u φ) ^ 2) s ≤
      sphereAvg (fun t u φ =>
        (∑ k : Fin 3, so3DerivWithin k (b k) (unitRadiusEmbed t u φ)) ^ 2 +
        (∑ i : Fin 3, sphereProjDerivWithin i (b i) (unitRadiusEmbed t u φ)) ^ 2) s := by
  let W : Fin 3 → Spacetime4 → ℝ := fun m x =>
    ∑ n : Fin 3, (b m x * so3DerivWithin n (b n) x - b n x * so3DerivWithin n (b m) x)
  have hbC1 : ∀ i : Fin 3, ContDiffOn ℝ 1 (b i) SelfSimilarDoubleCone :=
    fun i => (hbC2 i).of_le (by norm_num)
  have hObC1 : ∀ n i : Fin 3, ContDiffOn ℝ 1 (so3DerivWithin n (b i)) SelfSimilarDoubleCone :=
    fun n i => contDiffOn_so3DerivWithin (n := 1) n (hbC2 i)
  have hWC1 : ∀ m : Fin 3, ContDiffOn ℝ 1 (W m) SelfSimilarDoubleCone := fun m =>
    ContDiffOn.sum fun n _ =>
      ((hbC1 m).mul (hObC1 n n)).sub ((hbC1 n).mul (hObC1 n m))
  have hdivW_avg0 :
      sphereAvg (fun t u φ => ∑ m : Fin 3, so3DerivWithin m (W m) (unitRadiusEmbed t u φ)) s = 0 := by
    have hcont : ∀ m : Fin 3, ContOnCube (fun t u φ =>
        so3DerivWithin m (W m) (unitRadiusEmbed t u φ)) := fun m =>
      ContOnCube.embed (contDiffOn_so3DerivWithin (n := 0) m (hWC1 m)).continuousOn
    rw [ContOnCube.sphereAvg_fin3_sum hcont hs]
    refine Finset.sum_eq_zero fun m _ => ?_
    exact sphereAvg_so3DerivWithin_eq_zero m (hWC1 m) s hs
  -- Pointwise identity on SelfSimilarDoubleCone with r² = 1:
  -- First prove the exact polynomial identity on SelfSimilarDoubleConeInterior, then extend to W₁ by continuity!
  let F_lhs : Spacetime4 → ℝ := fun x =>
    (∑ k : Fin 3, so3DerivWithin k (b k) x) ^ 2 +
      (∑ i : Fin 3, sphereProjDerivWithin i (b i) x) ^ 2
  let F_rhs : Spacetime4 → ℝ := fun x =>
    (∑ j : Fin 3, ∑ k : Fin 3, so3DerivWithin j (b k) x ^ 2) +
      (∑ m : Fin 3, so3DerivWithin m (W m) x)
  have hFlhs_cont : ContinuousOn F_lhs SelfSimilarDoubleCone := by
    dsimp [F_lhs]
    exact ((continuousOn_finsetSum Finset.univ fun k _ =>
        (contDiffOn_so3DerivWithin (n := 0) k (hbC1 k)).continuousOn).pow 2).add
      ((continuousOn_finsetSum Finset.univ fun i _ =>
        (contDiffOn_sphereProjDerivWithin (n := 0) i (hbC1 i)).continuousOn).pow 2)
  have hFrhs_cont : ContinuousOn F_rhs SelfSimilarDoubleCone := by
    dsimp [F_rhs]
    exact (continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_finsetSum Finset.univ fun k _ =>
        ((contDiffOn_so3DerivWithin (n := 0) j (hbC1 k)).continuousOn).pow 2).add
      (continuousOn_finsetSum Finset.univ fun m _ =>
        (contDiffOn_so3DerivWithin (n := 0) m (hWC1 m)).continuousOn)
  have hpt_cone : ∀ x ∈ SelfSimilarDoubleCone, spatialRadiusSq x = 1 → F_lhs x = F_rhs x := by
    -- Prove homogeneous degree-4 identity on SelfSimilarDoubleConeInterior, then extend to closed cone!
    let H_diff : Spacetime4 → ℝ := fun x =>
      spatialRadiusSq x *
        ((∑ k : Fin 3, so3DerivWithin k (b k) x) ^ 2 -
          (∑ j : Fin 3, ∑ k : Fin 3, so3DerivWithin j (b k) x ^ 2) -
          (∑ m : Fin 3, so3DerivWithin m (W m) x)) +
      (spatialRadiusSq x * ∑ i : Fin 3, sphereProjDerivWithin i (b i) x) ^ 2
    have hH_cont : ContinuousOn H_diff SelfSimilarDoubleCone := by
      dsimp [H_diff]
      have hr2_c : ContinuousOn spatialRadiusSq SelfSimilarDoubleCone :=
        (contDiffOn_spatialRadiusSq 0).continuousOn
      exact (hr2_c.mul
        ((((continuousOn_finsetSum Finset.univ fun k _ =>
          (contDiffOn_so3DerivWithin (n := 0) k (hbC1 k)).continuousOn).pow 2).sub
          (continuousOn_finsetSum Finset.univ fun j _ =>
            continuousOn_finsetSum Finset.univ fun k _ =>
              ((contDiffOn_so3DerivWithin (n := 0) j (hbC1 k)).continuousOn).pow 2)).sub
          (continuousOn_finsetSum Finset.univ fun m _ =>
            (contDiffOn_so3DerivWithin (n := 0) m (hWC1 m)).continuousOn))).add
        ((hr2_c.mul (continuousOn_finsetSum Finset.univ fun i _ =>
          (contDiffOn_sphereProjDerivWithin (n := 0) i (hbC1 i)).continuousOn)).pow 2)
    have hH_int : ∀ x ∈ SelfSimilarDoubleConeInterior, H_diff x = 0 := by
      intro x hx
      have hx_cone := selfSimilarDoubleConeInterior_subset hx
      have hr2_ne : spatialRadiusSq x ≠ 0 := ne_of_gt hx.1
      have hxb : x 1 * b 0 x + x 2 * b 1 x + x 3 * b 2 x = 0 := hbTan x hx_cone
      -- Differentiate x₁ b₀ + x₂ b₁ + x₃ b₂ = 0 along α = 1, 2, 3 on the open interior:
      have hb_diff : ∀ i : Fin 3, DifferentiableAt ℝ (b i) x := fun i =>
        ((hbC1 i).contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)).differentiableAt
          one_ne_zero
      have hb_c2_at : ∀ i : Fin 3, ContDiffAt ℝ 2 (b i) x := fun i =>
        (hbC2 i).contDiffAt (selfSimilarDoubleCone_mem_nhds_of_interior hx)
      have hg_zero : ∀ a : Fin 3,
          b a x + x 1 * partialDeriv (b 0) a.succ x +
            x 2 * partialDeriv (b 1) a.succ x +
            x 3 * partialDeriv (b 2) a.succ x = 0 := by
        intro a
        have hev : (fun y => y 1 * b 0 y + y 2 * b 1 y + y 3 * b 2 y) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
          exact hbTan y (selfSimilarDoubleConeInterior_subset hy)
        have hpd0 : partialDeriv (fun y => (y 1 * b 0 y + y 2 * b 1 y) + y 3 * b 2 y) a.succ x = 0 := by
          rw [partialDeriv, hev.fderiv_eq]; simp
        have m0 := (differentiableAt_coord 1 x).fun_mul (hb_diff 0)
        have m1 := (differentiableAt_coord 2 x).fun_mul (hb_diff 1)
        have m2 := (differentiableAt_coord 3 x).fun_mul (hb_diff 2)
        rw [partialDeriv_add (m0.fun_add m1) m2 a.succ,
          partialDeriv_add m0 m1 a.succ,
          partialDeriv_mul (differentiableAt_coord 1 x) (hb_diff 0) a.succ,
          partialDeriv_mul (differentiableAt_coord 2 x) (hb_diff 1) a.succ,
          partialDeriv_mul (differentiableAt_coord 3 x) (hb_diff 2) a.succ] at hpd0
        fin_cases a <;> (simp [partialDeriv_coord] at hpd0 ⊢; linarith)
      have hg0 := hg_zero 0
      have hg1 := hg_zero 1
      have hg2 := hg_zero 2
      simp only [fin3_succ_zero, fin3_succ_one, fin3_succ_two] at hg0 hg1 hg2
      -- Express F_lhs / F_rhs ingredients in terms of ambient partialDeriv on the interior:
      have hOm_b : ∀ k i : Fin 3, so3DerivWithin k (b i) x = so3Deriv k (b i) x :=
        fun k i => so3DerivWithin_eq_so3Deriv_on_interior k (b i) hx
      have hP_num : ∀ i : Fin 3,
          spatialRadiusSq x * sphereProjDerivWithin i (b i) x =
            match i.val with
            | 0 => -x 2 * so3Deriv 2 (b 0) x + x 3 * so3Deriv 1 (b 0) x
            | 1 => -x 3 * so3Deriv 0 (b 1) x + x 1 * so3Deriv 2 (b 1) x
            | _ => -x 1 * so3Deriv 1 (b 2) x + x 2 * so3Deriv 0 (b 2) x := by
        intro i
        rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i (b i) hx.1]
        fin_cases i <;>
          (simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two, hOm_b]
           field_simp [hr2_ne])
      have hP_sum :
          spatialRadiusSq x * (∑ i : Fin 3, sphereProjDerivWithin i (b i) x) =
            (-x 2 * so3Deriv 2 (b 0) x + x 3 * so3Deriv 1 (b 0) x) +
            (-x 3 * so3Deriv 0 (b 1) x + x 1 * so3Deriv 2 (b 1) x) +
            (-x 1 * so3Deriv 1 (b 2) x + x 2 * so3Deriv 0 (b 2) x) := by
        rw [Fin.sum_univ_three, mul_add, mul_add, hP_num 0, hP_num 1, hP_num 2]
        rfl
      -- Compute so3DerivWithin m (W m) x on the interior in terms of ambient partialDeriv:
      have hW_int : ∀ m : Fin 3,
          so3DerivWithin m (W m) x =
            ∑ n : Fin 3,
              (so3Deriv m (b m) x * so3Deriv n (b n) x +
                b m x * so3Deriv m (so3Deriv n (b n)) x -
                so3Deriv m (b n) x * so3Deriv n (b m) x -
                b n x * so3Deriv m (so3Deriv n (b m)) x) := by
        intro m
        dsimp [W]
        rw [so3DerivWithin_fin3_sum m
          (fun n => ((hbC1 m).mul (hObC1 n n)).sub ((hbC1 n).mul (hObC1 n m))) hx_cone]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [so3DerivWithin_sub m ((hbC1 m).mul (hObC1 n n)) ((hbC1 n).mul (hObC1 n m)) hx_cone,
          so3DerivWithin_mul m (hbC1 m) (hObC1 n n) hx_cone,
          so3DerivWithin_mul m (hbC1 n) (hObC1 n m) hx_cone]
        have ho1 : ∀ p q i : Fin 3,
            so3DerivWithin p (so3DerivWithin q (b i)) x = so3Deriv p (so3Deriv q (b i)) x := by
          intro p q i
          rw [so3DerivWithin_eq_so3Deriv_on_interior p _ hx]
          dsimp only [so3Deriv]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hev : so3DerivWithin q (b i) =ᶠ[𝓝 x] so3Deriv q (b i) := by
            filter_upwards [isOpen_selfSimilarDoubleConeInterior.mem_nhds hx] with y hy
            exact so3DerivWithin_eq_so3Deriv_on_interior q (b i) hy
          congr 1
          rw [partialDeriv, hev.fderiv_eq]
          rfl
        simp only [hOm_b, ho1]
        ring
      -- Expand ambient second SO(3) derivatives so3Deriv p (so3Deriv q (b i)) x:
      have hd_b_pd : ∀ i : Fin 3, ∀ α : Fin 4,
          DifferentiableAt ℝ (fun y => partialDeriv (b i) α y) x := by
        intro i α
        let L : (Spacetime4 →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ (Pi.single α (1 : ℝ))
        exact L.differentiableAt.comp x
          (((hb_c2_at i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      have hd_so3 : ∀ q : Fin 3, ∀ α : Fin 4,
          DifferentiableAt ℝ (fun y => so3Gen q y α) x := by
        intro q α
        fin_cases q <;> fin_cases α <;>
          simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
            fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
            so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
            fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
        all_goals
          first
          | exact differentiableAt_const _
          | exact differentiableAt_coord _ x
          | exact (differentiableAt_coord _ x).neg
      have hso3_second : ∀ p q i : Fin 3,
          so3Deriv p (so3Deriv q (b i)) x =
            ∑ β : Fin 4, so3Gen p x β *
              (∑ α : Fin 4,
                (partialDeriv (fun y => so3Gen q y α) β x * partialDeriv (b i) α x +
                  so3Gen q x α * partialDeriv (fun y => partialDeriv (b i) α y) β x)) := by
        intro p q i
        unfold so3Deriv
        refine Finset.sum_congr rfl fun β _ => ?_
        congr 1
        have hm : ∀ α : Fin 4,
            DifferentiableAt ℝ (fun y => so3Gen q y α * partialDeriv (b i) α y) x :=
          fun α => (hd_so3 q α).fun_mul (hd_b_pd i α)
        have hrew : (fun y => ∑ α : Fin 4, so3Gen q y α * partialDeriv (b i) α y) =
            fun y => ((so3Gen q y 0 * partialDeriv (b i) 0 y +
              so3Gen q y 1 * partialDeriv (b i) 1 y) +
              so3Gen q y 2 * partialDeriv (b i) 2 y) +
              so3Gen q y 3 * partialDeriv (b i) 3 y := by
          funext y; rw [Fin.sum_univ_four]
        rw [hrew,
          partialDeriv_add (((hm 0).fun_add (hm 1)).fun_add (hm 2)) (hm 3) β,
          partialDeriv_add ((hm 0).fun_add (hm 1)) (hm 2) β,
          partialDeriv_add (hm 0) (hm 1) β,
          Fin.sum_univ_four]
        simp only [partialDeriv_mul (hd_so3 q _) (hd_b_pd i _) β]
      -- Commute spatial second derivatives (1,2), (1,3), (2,3):
      have hc12 : ∀ i : Fin 3,
          partialDeriv (fun y => partialDeriv (b i) 2 y) 1 x =
            partialDeriv (fun y => partialDeriv (b i) 1 y) 2 x :=
        fun i => partialDeriv_comm_of_contDiffAt (hb_c2_at i) 2 1
      have hc13 : ∀ i : Fin 3,
          partialDeriv (fun y => partialDeriv (b i) 3 y) 1 x =
            partialDeriv (fun y => partialDeriv (b i) 1 y) 3 x :=
        fun i => partialDeriv_comm_of_contDiffAt (hb_c2_at i) 3 1
      have hc23 : ∀ i : Fin 3,
          partialDeriv (fun y => partialDeriv (b i) 3 y) 2 x =
            partialDeriv (fun y => partialDeriv (b i) 2 y) 3 x :=
        fun i => partialDeriv_comm_of_contDiffAt (hb_c2_at i) 3 2
      -- Evaluate partialDeriv (so3Gen q · α) β x explicitly:
      have hpd_neg : ∀ μ β : Fin 4,
          partialDeriv (fun y : Spacetime4 => -y μ) β x = -(if β = μ then (1 : ℝ) else 0) := by
        intro μ β
        rw [partialDeriv_neg, partialDeriv_coord]
      dsimp only [H_diff]
      rw [hP_sum]
      simp only [Fin.sum_univ_three, hOm_b, hW_int, hso3_second]
      unfold so3Deriv
      simp only [Fin.sum_univ_four,
        so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
        fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
        partialDeriv_const, partialDeriv_coord, hpd_neg,
        hc12, hc13, hc23, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        zero_mul, zero_add, add_zero]
      unfold spatialRadiusSq
      -- Recall the exact identity from SymPy (hom4):
      -- hom4 + ∑_k ((x · Ω_k b)² - (x × b)_k²) + r² (b₀ g₀ + b₁ g₁ + b₂ g₂)
      --   - r² (x · b) (∂₁ b₀ + ∂₂ b₁ + ∂₃ b₂) - (x · b)² = 0!
      have hOxb0 : (-x 3 * partialDeriv (b 0) 2 x + x 2 * partialDeriv (b 0) 3 x) * x 1 +
          (-x 3 * partialDeriv (b 1) 2 x + x 2 * partialDeriv (b 1) 3 x) * x 2 +
          (-x 3 * partialDeriv (b 2) 2 x + x 2 * partialDeriv (b 2) 3 x) * x 3 =
          -(x 2 * b 2 x - x 3 * b 1 x) := by
        linear_combination -x 3 * hg1 + x 2 * hg2
      have hOxb1 : (x 3 * partialDeriv (b 0) 1 x - x 1 * partialDeriv (b 0) 3 x) * x 1 +
          (x 3 * partialDeriv (b 1) 1 x - x 1 * partialDeriv (b 1) 3 x) * x 2 +
          (x 3 * partialDeriv (b 2) 1 x - x 1 * partialDeriv (b 2) 3 x) * x 3 =
          -(x 3 * b 0 x - x 1 * b 2 x) := by
        linear_combination x 3 * hg0 - x 1 * hg2
      have hOxb2 : (-x 2 * partialDeriv (b 0) 1 x + x 1 * partialDeriv (b 0) 2 x) * x 1 +
          (-x 2 * partialDeriv (b 1) 1 x + x 1 * partialDeriv (b 1) 2 x) * x 2 +
          (-x 2 * partialDeriv (b 2) 1 x + x 1 * partialDeriv (b 2) 2 x) * x 3 =
          -(x 1 * b 1 x - x 2 * b 0 x) := by
        linear_combination -x 2 * hg0 + x 1 * hg1
      let r2 : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
      let trdb : ℝ := partialDeriv (b 0) 1 x + partialDeriv (b 1) 2 x + partialDeriv (b 2) 3 x
      linear_combination
        -(((-x 3 * partialDeriv (b 0) 2 x + x 2 * partialDeriv (b 0) 3 x) * x 1 +
            (-x 3 * partialDeriv (b 1) 2 x + x 2 * partialDeriv (b 1) 3 x) * x 2 +
            (-x 3 * partialDeriv (b 2) 2 x + x 2 * partialDeriv (b 2) 3 x) * x 3 -
            (x 2 * b 2 x - x 3 * b 1 x)) * hOxb0)
        - (((x 3 * partialDeriv (b 0) 1 x - x 1 * partialDeriv (b 0) 3 x) * x 1 +
            (x 3 * partialDeriv (b 1) 1 x - x 1 * partialDeriv (b 1) 3 x) * x 2 +
            (x 3 * partialDeriv (b 2) 1 x - x 1 * partialDeriv (b 2) 3 x) * x 3 -
            (x 3 * b 0 x - x 1 * b 2 x)) * hOxb1)
        - (((-x 2 * partialDeriv (b 0) 1 x + x 1 * partialDeriv (b 0) 2 x) * x 1 +
            (-x 2 * partialDeriv (b 1) 1 x + x 1 * partialDeriv (b 1) 2 x) * x 2 +
            (-x 2 * partialDeriv (b 2) 1 x + x 1 * partialDeriv (b 2) 2 x) * x 3 -
            (x 1 * b 1 x - x 2 * b 0 x)) * hOxb2)
        - r2 * b 0 x * hg0 - r2 * b 1 x * hg1 - r2 * b 2 x * hg2
        + (r2 * trdb + (x 1 * b 0 x + x 2 * b 1 x + x 3 * b 2 x)) * hxb
    -- Extend H_diff = 0 from SelfSimilarDoubleConeInterior to SelfSimilarDoubleCone:
    have hH_cone : ∀ y ∈ SelfSimilarDoubleCone, H_diff y = 0 :=
      eqOn_selfSimilarDoubleCone_of_interior hH_cont continuousOn_const hH_int
    intro x hx hr2_one
    have hHx0 := hH_cone x hx
    dsimp [H_diff] at hHx0
    rw [hr2_one, one_mul, one_mul] at hHx0
    dsimp [F_lhs, F_rhs]
    linarith
  -- Pointwise lower bound ∑_i b_i² ≤ ∑_{j, k} (Ω_j b_k)² on r² = 1:
  have hpt_lb : ∀ x ∈ SelfSimilarDoubleCone, spatialRadiusSq x = 1 →
      (∑ i : Fin 3, b i x ^ 2) ≤ ∑ j : Fin 3, ∑ k : Fin 3, so3DerivWithin j (b k) x ^ 2 := by
    intro x hx hr2_one
    -- Note x · Ω_j b = Ω_j(x · b) - (x × b)_j = -(x × b)_j since Ω_j(x · b) = 0 on W!
    have hOxb : ∀ j : Fin 3,
        so3DerivWithin j (fun y => y 1 * b 0 y + y 2 * b 1 y + y 3 * b 2 y) x = 0 := by
      intro j
      unfold so3DerivWithin
      have hev : ∀ α : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone
            (fun y => y 1 * b 0 y + y 2 * b 1 y + y 3 * b 2 y) α x = 0 := by
        intro α
        have hcongr : fderivWithin ℝ (fun y => y 1 * b 0 y + y 2 * b 1 y + y 3 * b 2 y)
            SelfSimilarDoubleCone x =
            fderivWithin ℝ (fun _ : Spacetime4 => (0 : ℝ)) SelfSimilarDoubleCone x :=
          fderivWithin_congr hbTan (hbTan x hx)
        rw [partialDerivWithin, hcongr, ← partialDerivWithin,
          partialDerivWithin_const SelfSimilarDoubleCone (0 : ℝ) α x]
      simp [hev]
    have hcoord_c1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y : Spacetime4 => y μ) SelfSimilarDoubleCone :=
      fun μ => contDiffOn_coord 1 μ
    have hrel : ∀ j : Fin 3,
        x 1 * so3DerivWithin j (b 0) x +
          x 2 * so3DerivWithin j (b 1) x +
          x 3 * so3DerivWithin j (b 2) x =
        match j.val with
        | 0 => -(x 2 * b 2 x - x 3 * b 1 x)
        | 1 => -(x 3 * b 0 x - x 1 * b 2 x)
        | _ => -(x 1 * b 1 x - x 2 * b 0 x) := by
      intro j
      have hj := hOxb j
      have m1 := (hcoord_c1 1).mul (hbC1 0)
      have m2 := (hcoord_c1 2).mul (hbC1 1)
      have m3 := (hcoord_c1 3).mul (hbC1 2)
      rw [so3DerivWithin_add j (m1.add m2) m3 hx,
        so3DerivWithin_add j m1 m2 hx,
        so3DerivWithin_mul j (hcoord_c1 1) (hbC1 0) hx,
        so3DerivWithin_mul j (hcoord_c1 2) (hbC1 1) hx,
        so3DerivWithin_mul j (hcoord_c1 3) (hbC1 2) hx] at hj
      have hOm_coord : ∀ μ : Fin 4,
          so3DerivWithin j (fun y : Spacetime4 => y μ) x = so3Gen j x μ := by
        intro μ
        unfold so3DerivWithin
        simp [partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone x hx)]
      rw [hOm_coord 1, hOm_coord 2, hOm_coord 3] at hj
      fin_cases j <;>
        (simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
           so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
           fin4Select_one, fin4Select_two, fin4Select_three] at hj ⊢
         linarith)
    have hcs : ∀ j : Fin 3,
        (x 1 * so3DerivWithin j (b 0) x +
          x 2 * so3DerivWithin j (b 1) x +
          x 3 * so3DerivWithin j (b 2) x) ^ 2 ≤
        (so3DerivWithin j (b 0) x ^ 2 +
          so3DerivWithin j (b 1) x ^ 2 +
          so3DerivWithin j (b 2) x ^ 2) := by
      intro j
      have hr2_sum : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := hr2_one
      nlinarith [
        sq_nonneg (x 1 * so3DerivWithin j (b 1) x - x 2 * so3DerivWithin j (b 0) x),
        sq_nonneg (x 2 * so3DerivWithin j (b 2) x - x 3 * so3DerivWithin j (b 1) x),
        sq_nonneg (x 3 * so3DerivWithin j (b 0) x - x 1 * so3DerivWithin j (b 2) x)]
    have hc0 := hcs 0; rw [hrel 0] at hc0; simp only [Fin.val_zero] at hc0
    have hc1 := hcs 1; rw [hrel 1] at hc1; simp only [Fin.val_one] at hc1
    have hc2 := hcs 2; rw [hrel 2] at hc2; simp only [Fin.val_two] at hc2
    have hxb := hbTan x hx
    have hr2_sum : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := hr2_one
    have hcross_eq :
        (-(x 2 * b 2 x - x 3 * b 1 x)) ^ 2 +
          (-(x 3 * b 0 x - x 1 * b 2 x)) ^ 2 +
          (-(x 1 * b 1 x - x 2 * b 0 x)) ^ 2 =
        b 0 x ^ 2 + b 1 x ^ 2 + b 2 x ^ 2 := by
      calc (-(x 2 * b 2 x - x 3 * b 1 x)) ^ 2 +
            (-(x 3 * b 0 x - x 1 * b 2 x)) ^ 2 +
            (-(x 1 * b 1 x - x 2 * b 0 x)) ^ 2
          = (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (b 0 x ^ 2 + b 1 x ^ 2 + b 2 x ^ 2) -
              (x 1 * b 0 x + x 2 * b 1 x + x 3 * b 2 x) ^ 2 := by ring
        _ = b 0 x ^ 2 + b 1 x ^ 2 + b 2 x ^ 2 := by rw [hr2_sum, hxb]; ring
    simp only [Fin.sum_univ_three]
    linarith [hc0, hc1, hc2, hcross_eq]
  -- Combine via sphereAvg monotonicity and hdivW_avg0:
  have hBsq_cont : ContOnCube (fun t u φ => ∑ i : Fin 3, b i (unitRadiusEmbed t u φ) ^ 2) :=
    ContOnCube.embed (continuousOn_finsetSum Finset.univ fun i _ => ((hbC1 i).continuousOn).pow 2)
  have hGrad_cont : ContOnCube (fun t u φ =>
      ∑ j : Fin 3, ∑ k : Fin 3, so3DerivWithin j (b k) (unitRadiusEmbed t u φ) ^ 2) :=
    ContOnCube.embed (continuousOn_finsetSum Finset.univ fun j _ =>
      continuousOn_finsetSum Finset.univ fun k _ =>
        ((contDiffOn_so3DerivWithin (n := 0) j (hbC1 k)).continuousOn).pow 2)
  have hDivW_cont : ContOnCube (fun t u φ =>
      ∑ m : Fin 3, so3DerivWithin m (W m) (unitRadiusEmbed t u φ)) :=
    ContOnCube.embed (continuousOn_finsetSum Finset.univ fun m _ =>
      (contDiffOn_so3DerivWithin (n := 0) m (hWC1 m)).continuousOn)
  have hstep1 : sphereAvg (fun t u φ => ∑ i : Fin 3, b i (unitRadiusEmbed t u φ) ^ 2) s ≤
      sphereAvg (fun t u φ =>
        ∑ j : Fin 3, ∑ k : Fin 3, so3DerivWithin j (b k) (unitRadiusEmbed t u φ) ^ 2) s :=
    hBsq_cont.sphereAvg_mono hGrad_cont hs fun u hu φ _ =>
      hpt_lb _ (unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ)
        (spatialRadiusSq_unitRadiusEmbed s hu φ)
  have hstep2 : sphereAvg (fun t u φ =>
      (∑ k : Fin 3, so3DerivWithin k (b k) (unitRadiusEmbed t u φ)) ^ 2 +
      (∑ i : Fin 3, sphereProjDerivWithin i (b i) (unitRadiusEmbed t u φ)) ^ 2) s =
      sphereAvg (fun t u φ =>
        ∑ j : Fin 3, ∑ k : Fin 3, so3DerivWithin j (b k) (unitRadiusEmbed t u φ) ^ 2) s := by
    have hcongr : sphereAvg (fun t u φ => F_lhs (unitRadiusEmbed t u φ)) s =
        sphereAvg (fun t u φ => F_rhs (unitRadiusEmbed t u φ)) s := by
      have hle_u : (-1 : ℝ) ≤ 1 := by norm_num
      unfold sphereAvg azimuthalAvg
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hle_u] at hu
      congr 1
      refine intervalIntegral.integral_congr fun φ _ => ?_
      exact hpt_cone _ (unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ)
        (spatialRadiusSq_unitRadiusEmbed s hu φ)
    dsimp [F_lhs, F_rhs] at hcongr
    rw [hcongr, hGrad_cont.sphereAvg_add hDivW_cont hs, hdivW_avg0, add_zero]
  linarith

/-- **Spin-2 `SO(3)` Bochner Inequality on `S²`**:
for any `C²` symmetric trace-free sphere-tangent `3 × 3` tensor field `G` on
`SelfSimilarDoubleCone`, on every unit-radius cross-section `s ∈ [-1, 1]`,
`sphereAvg (∑_{k, i} G_{k, i}²) s ≤ 2 * sphereAvg (∑_i (∑_k P_k G_{k, i})²) s`. -/
theorem sphereAvg_spin2_bochner_le {G : Fin 3 → Fin 3 → Spacetime4 → ℝ}
    (hGC2 : ∀ i j : Fin 3, ContDiffOn ℝ 2 (G i j) SelfSimilarDoubleCone)
    (hGSymm : ∀ x ∈ SelfSimilarDoubleCone, ∀ i j : Fin 3, G i j x = G j i x)
    (hGTan : ∀ x ∈ SelfSimilarDoubleCone, ∀ j : Fin 3,
      x 1 * G 0 j x + x 2 * G 1 j x + x 3 * G 2 j x = 0)
    (hGTr : ∀ x ∈ SelfSimilarDoubleCone,
      G 0 0 x + G 1 1 x + G 2 2 x = 0)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    sphereAvg (fun t u φ => ∑ k : Fin 3, ∑ i : Fin 3, G k i (unitRadiusEmbed t u φ) ^ 2) s ≤
      2 * sphereAvg (fun t u φ =>
        ∑ i : Fin 3, (∑ k : Fin 3, sphereProjDerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) s := by
  have hGC1 : ∀ i j : Fin 3, ContDiffOn ℝ 1 (G i j) SelfSimilarDoubleCone :=
    fun i j => (hGC2 i j).of_le (by norm_num)
  -- 1. Apply Spin-1 Bochner column-by-column to k ↦ G k i for i = 0, 1, 2:
  have hcol : ∀ i : Fin 3,
      sphereAvg (fun t u φ => ∑ k : Fin 3, G k i (unitRadiusEmbed t u φ) ^ 2) s ≤
        sphereAvg (fun t u φ =>
          (∑ k : Fin 3, so3DerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2 +
          (∑ k : Fin 3, sphereProjDerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) s :=
    fun i => sphereAvg_spin1_bochner_le (fun k => hGC2 k i) (fun x hx => hGTan x hx i) hs
  -- 2. Prove Spin-2 algebraic curl–div duality on r² = 1:
  --    curlG_i = -(x × divG)_i, hence ∑_i curlG_i² ≤ ∑_i divG_i²!
  have hduality : ∀ x ∈ SelfSimilarDoubleCone, spatialRadiusSq x = 1 →
      (∑ i : Fin 3, (∑ k : Fin 3, so3DerivWithin k (G k i) x) ^ 2) ≤
        (∑ i : Fin 3, (∑ k : Fin 3, sphereProjDerivWithin k (G k i) x) ^ 2) := by
    intro x hx hr2_one
    have hsp : x ∈ SpatialNonzero := hx.1
    -- Differentiate T_j(y) = y₁ G_{0j} + y₂ G_{1j} + y₃ G_{2j} = 0 and trG(y) = 0 along Ω_m:
    have hcoord_c1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y : Spacetime4 => y μ) SelfSimilarDoubleCone :=
      fun μ => contDiffOn_coord 1 μ
    have hOT : ∀ m j : Fin 3,
        (so3Gen m x 1 * G 0 j x + so3Gen m x 2 * G 1 j x + so3Gen m x 3 * G 2 j x) +
        (x 1 * so3DerivWithin m (G 0 j) x + x 2 * so3DerivWithin m (G 1 j) x +
          x 3 * so3DerivWithin m (G 2 j) x) = 0 := by
      intro m j
      have h0 : so3DerivWithin m (fun y => y 1 * G 0 j y + y 2 * G 1 j y + y 3 * G 2 j y) x = 0 := by
        unfold so3DerivWithin
        have hev : ∀ α : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone
              (fun y => y 1 * G 0 j y + y 2 * G 1 j y + y 3 * G 2 j y) α x = 0 := by
          intro α
          have hcongr : fderivWithin ℝ (fun y => y 1 * G 0 j y + y 2 * G 1 j y + y 3 * G 2 j y)
              SelfSimilarDoubleCone x =
              fderivWithin ℝ (fun _ : Spacetime4 => (0 : ℝ)) SelfSimilarDoubleCone x :=
            fderivWithin_congr (fun y hy => hGTan y hy j) (hGTan x hx j)
          rw [partialDerivWithin, hcongr, ← partialDerivWithin,
            partialDerivWithin_const SelfSimilarDoubleCone (0 : ℝ) α x]
        simp [hev]
      have m1 := (hcoord_c1 1).mul (hGC1 0 j)
      have m2 := (hcoord_c1 2).mul (hGC1 1 j)
      have m3 := (hcoord_c1 3).mul (hGC1 2 j)
      rw [so3DerivWithin_add m (m1.add m2) m3 hx,
        so3DerivWithin_add m m1 m2 hx,
        so3DerivWithin_mul m (hcoord_c1 1) (hGC1 0 j) hx,
        so3DerivWithin_mul m (hcoord_c1 2) (hGC1 1 j) hx,
        so3DerivWithin_mul m (hcoord_c1 3) (hGC1 2 j) hx] at h0
      have hOm_coord : ∀ μ : Fin 4,
          so3DerivWithin m (fun y : Spacetime4 => y μ) x = so3Gen m x μ := by
        intro μ; unfold so3DerivWithin
        simp [partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone x hx)]
      rw [hOm_coord 1, hOm_coord 2, hOm_coord 3] at h0
      linarith
    have hOtr : ∀ m : Fin 3,
        so3DerivWithin m (G 0 0) x + so3DerivWithin m (G 1 1) x +
          so3DerivWithin m (G 2 2) x = 0 := by
      intro m
      have h0 : so3DerivWithin m (fun y => (G 0 0 y + G 1 1 y) + G 2 2 y) x = 0 := by
        unfold so3DerivWithin
        have hev : ∀ α : Fin 4,
            partialDerivWithin SelfSimilarDoubleCone
              (fun y => (G 0 0 y + G 1 1 y) + G 2 2 y) α x = 0 := by
          intro α
          have hcongr : fderivWithin ℝ (fun y => (G 0 0 y + G 1 1 y) + G 2 2 y)
              SelfSimilarDoubleCone x =
              fderivWithin ℝ (fun _ : Spacetime4 => (0 : ℝ)) SelfSimilarDoubleCone x :=
            fderivWithin_congr
              (fun y hy => by simpa [add_assoc] using hGTr y hy)
              (by simpa [add_assoc] using hGTr x hx)
          rw [partialDerivWithin, hcongr, ← partialDerivWithin,
            partialDerivWithin_const SelfSimilarDoubleCone (0 : ℝ) α x]
        simp [hev]
      rw [so3DerivWithin_add m ((hGC1 0 0).add (hGC1 1 1)) (hGC1 2 2) hx,
        so3DerivWithin_add m (hGC1 0 0) (hGC1 1 1) hx] at h0
      exact h0
    have hO_symm : ∀ m i j : Fin 3,
        so3DerivWithin m (G i j) x = so3DerivWithin m (G j i) x := by
      intro m i j
      unfold so3DerivWithin
      refine Finset.sum_congr rfl fun α _ => ?_
      have hcongr := fderivWithin_congr (𝕜 := ℝ) (fun y hy => hGSymm y hy i j) (hGSymm x hx i j)
      rw [partialDerivWithin, partialDerivWithin, hcongr]
    -- Express sphereProjDerivWithin on r² = 1 via sphereProjDerivWithin_eq_cross_so3DerivWithin:
    have hP0 : ∀ i : Fin 3, sphereProjDerivWithin 0 (G 0 i) x =
        -x 2 * so3DerivWithin 2 (G 0 i) x + x 3 * so3DerivWithin 1 (G 0 i) x := by
      intro i
      have h := sphereProjDerivWithin_eq_cross_so3DerivWithin 0 (G 0 i) hsp
      simp only [Fin.val_zero, hr2_one, div_one] at h
      linarith
    have hP1 : ∀ i : Fin 3, sphereProjDerivWithin 1 (G 1 i) x =
        -x 3 * so3DerivWithin 0 (G 1 i) x + x 1 * so3DerivWithin 2 (G 1 i) x := by
      intro i
      have h := sphereProjDerivWithin_eq_cross_so3DerivWithin 1 (G 1 i) hsp
      simp only [Fin.val_one, hr2_one, div_one] at h
      linarith
    have hP2 : ∀ i : Fin 3, sphereProjDerivWithin 2 (G 2 i) x =
        -x 1 * so3DerivWithin 1 (G 2 i) x + x 2 * so3DerivWithin 0 (G 2 i) x := by
      intro i
      have h := sphereProjDerivWithin_eq_cross_so3DerivWithin 2 (G 2 i) hsp
      simp only [Fin.val_two, hr2_one, div_one] at h
      linarith
    let curlG : Fin 3 → ℝ := fun i => ∑ k : Fin 3, so3DerivWithin k (G k i) x
    let divG : Fin 3 → ℝ := fun i => ∑ k : Fin 3, sphereProjDerivWithin k (G k i) x
    have hT0 := hGTan x hx 0; have hT1 := hGTan x hx 1; have hT2 := hGTan x hx 2
    have hOT00 := hOT 0 0; have hOT01 := hOT 0 1; have hOT02 := hOT 0 2
    have hOT10 := hOT 1 0; have hOT11 := hOT 1 1; have hOT12 := hOT 1 2
    have hOT20 := hOT 2 0; have hOT21 := hOT 2 1; have hOT22 := hOT 2 2
    simp only [so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
      fin4Select_one, fin4Select_two, fin4Select_three,
      hGSymm x hx 1 0, hGSymm x hx 2 0, hGSymm x hx 2 1,
      hO_symm _ 1 0, hO_symm _ 2 0, hO_symm _ 2 1] at hT0 hT1 hT2 hOT00 hOT01 hOT02 hOT10 hOT11 hOT12 hOT20 hOT21 hOT22
    have hOtr0 := hOtr 0; have hOtr1 := hOtr 1; have hOtr2 := hOtr 2
    have hr2_sum : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := hr2_one
    have hc0 : curlG 0 = -(x 2 * divG 2 - x 3 * divG 1) := by
      dsimp [curlG, divG]
      simp only [Fin.sum_univ_three, hP0, hP1, hP2,
        hO_symm _ 1 0, hO_symm _ 2 0, hO_symm _ 2 1]
      linear_combination
        -(so3DerivWithin 0 (G 0 0) x + so3DerivWithin 1 (G 0 1) x + so3DerivWithin 2 (G 0 2) x) *
          hr2_sum -
        x 2 * hOT01 - x 3 * hOT02 + x 1 * hOT11 + x 1 * hOT22 +
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * hOtr0 - x 3 * hT1 + x 2 * hT2 +
        x 1 * hOT00 + x 2 * hOT10 + x 3 * hOT20 -
        x 1 * (x 1 * hOtr0 + x 2 * hOtr1 + x 3 * hOtr2)
    have hc1 : curlG 1 = -(x 3 * divG 0 - x 1 * divG 2) := by
      dsimp [curlG, divG]
      simp only [Fin.sum_univ_three, hP0, hP1, hP2,
        hO_symm _ 1 0, hO_symm _ 2 0, hO_symm _ 2 1]
      linear_combination
        -(so3DerivWithin 0 (G 0 1) x + so3DerivWithin 1 (G 1 1) x + so3DerivWithin 2 (G 1 2) x) *
          hr2_sum -
        x 3 * hOT12 - x 1 * hOT10 + x 2 * hOT22 + x 2 * hOT00 +
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * hOtr1 - x 1 * hT2 + x 3 * hT0 +
        x 1 * hOT01 + x 2 * hOT11 + x 3 * hOT21 -
        x 2 * (x 1 * hOtr0 + x 2 * hOtr1 + x 3 * hOtr2)
    have hc2 : curlG 2 = -(x 1 * divG 1 - x 2 * divG 0) := by
      dsimp [curlG, divG]
      simp only [Fin.sum_univ_three, hP0, hP1, hP2,
        hO_symm _ 1 0, hO_symm _ 2 0, hO_symm _ 2 1]
      linear_combination
        -(so3DerivWithin 0 (G 0 2) x + so3DerivWithin 1 (G 1 2) x + so3DerivWithin 2 (G 2 2) x) *
          hr2_sum -
        x 1 * hOT20 - x 2 * hOT21 + x 3 * hOT00 + x 3 * hOT11 +
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * hOtr2 - x 2 * hT0 + x 1 * hT1 +
        x 1 * hOT02 + x 2 * hOT12 + x 3 * hOT22 -
        x 3 * (x 1 * hOtr0 + x 2 * hOtr1 + x 3 * hOtr2)
    change (∑ i : Fin 3, curlG i ^ 2) ≤ ∑ i : Fin 3, divG i ^ 2
    simp only [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    have hlag :
        (-(x 2 * divG 2 - x 3 * divG 1)) ^ 2 +
          (-(x 3 * divG 0 - x 1 * divG 2)) ^ 2 +
          (-(x 1 * divG 1 - x 2 * divG 0)) ^ 2 =
        (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (divG 0 ^ 2 + divG 1 ^ 2 + divG 2 ^ 2) -
          (x 1 * divG 0 + x 2 * divG 1 + x 3 * divG 2) ^ 2 := by ring
    rw [hr2_sum, one_mul] at hlag
    linarith only [hlag, sq_nonneg (x 1 * divG 0 + x 2 * divG 1 + x 3 * divG 2)]
  -- 3. Sum over i : Fin 3 and apply sphereAvg monotonicity:
  have hGsq_col : ∀ i : Fin 3, ContOnCube (fun t u φ =>
      ∑ k : Fin 3, G k i (unitRadiusEmbed t u φ) ^ 2) := fun i =>
    ContOnCube.embed (continuousOn_finsetSum Finset.univ fun k _ => ((hGC1 k i).continuousOn).pow 2)
  have hCurl_col : ∀ i : Fin 3, ContOnCube (fun t u φ =>
      (∑ k : Fin 3, so3DerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) := fun i =>
    ContOnCube.embed ((continuousOn_finsetSum Finset.univ fun k _ =>
      (contDiffOn_so3DerivWithin (n := 0) k (hGC1 k i)).continuousOn).pow 2)
  have hDiv_col : ∀ i : Fin 3, ContOnCube (fun t u φ =>
      (∑ k : Fin 3, sphereProjDerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) := fun i =>
    ContOnCube.embed ((continuousOn_finsetSum Finset.univ fun k _ =>
      (contDiffOn_sphereProjDerivWithin (n := 0) k (hGC1 k i)).continuousOn).pow 2)
  have hswap_sum : (fun t u φ => ∑ k : Fin 3, ∑ i : Fin 3, G k i (unitRadiusEmbed t u φ) ^ 2) =
      fun t u φ => ∑ i : Fin 3, ∑ k : Fin 3, G k i (unitRadiusEmbed t u φ) ^ 2 := by
    funext t u φ; exact Finset.sum_comm
  rw [hswap_sum, ContOnCube.sphereAvg_fin3_sum hGsq_col hs]
  have hsum_le :
      (∑ i : Fin 3, sphereAvg (fun t u φ => ∑ k : Fin 3, G k i (unitRadiusEmbed t u φ) ^ 2) s) ≤
      (∑ i : Fin 3, sphereAvg (fun t u φ =>
        (∑ k : Fin 3, so3DerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) s) +
      (∑ i : Fin 3, sphereAvg (fun t u φ =>
        (∑ k : Fin 3, sphereProjDerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← (hCurl_col i).sphereAvg_add (hDiv_col i) hs]
    exact hcol i
  have hcurl_le_div :
      (∑ i : Fin 3, sphereAvg (fun t u φ =>
        (∑ k : Fin 3, so3DerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) s) ≤
      (∑ i : Fin 3, sphereAvg (fun t u φ =>
        (∑ k : Fin 3, sphereProjDerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) s) := by
    rw [← ContOnCube.sphereAvg_fin3_sum hCurl_col hs,
      ← ContOnCube.sphereAvg_fin3_sum hDiv_col hs]
    exact (ContOnCube.embed (continuousOn_finsetSum Finset.univ fun i _ =>
      (continuousOn_finsetSum Finset.univ fun k _ =>
        (contDiffOn_so3DerivWithin (n := 0) k (hGC1 k i)).continuousOn).pow 2)).sphereAvg_mono
      (ContOnCube.embed (continuousOn_finsetSum Finset.univ fun i _ =>
        (continuousOn_finsetSum Finset.univ fun k _ =>
          (contDiffOn_sphereProjDerivWithin (n := 0) k (hGC1 k i)).continuousOn).pow 2)) hs
      fun u hu φ _ => hduality _ (unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ)
        (spatialRadiusSq_unitRadiusEmbed s hu φ)
  rw [← ContOnCube.sphereAvg_fin3_sum hDiv_col hs] at hsum_le hcurl_le_div
  linarith

/-! ## Part 4: Damped Wave Energy, Poincaré, and Hardy Inequalities on `W₁ = [-1, 1] × S²` -/

/-- Squared `L²(W₁)` norm `(1 / 2π) ∫_{-1}^1 ∫_{-1}^1 ∫_0^{2π} F(s, u, φ)² dφ du ds` on the
unit-radius double-cone cross-section `UnitRadiusDoubleConeSlice`. -/
noncomputable def w1L2Sq (F : Spacetime4 → ℝ) : ℝ :=
  ∫ s in (-1 : ℝ)..1, sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s

theorem w1L2Sq_nonneg {F : Spacetime4 → ℝ} (hF : ContinuousOn F SelfSimilarDoubleCone) :
    0 ≤ w1L2Sq F := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hcube : ContOnCube (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) :=
    (ContOnCube.embed hF).pow 2
  unfold w1L2Sq
  exact intervalIntegral.integral_nonneg hle fun s hs =>
    hcube.sphereAvg_nonneg hs fun _ _ _ _ => sq_nonneg _

theorem w1L2Sq_le_four_sup_sq {F : Spacetime4 → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hF : ContinuousOn F SelfSimilarDoubleCone)
    (hsup : ∀ x ∈ UnitRadiusDoubleConeSlice, |F x| ≤ B) :
    w1L2Sq F ≤ 4 * B ^ 2 := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hcube : ContOnCube (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) :=
    (ContOnCube.embed hF).pow 2
  have hconst : ContOnCube (fun _ _ _ => B ^ 2) := ContOnCube.const (B ^ 2)
  have hs_le2 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s ≤ 2 * B ^ 2 := by
    intro s hs
    have h1 := hcube.sphereAvg_mono hconst hs fun u hu φ _ => by
      have hmem : unitRadiusEmbed s u φ ∈ UnitRadiusDoubleConeSlice :=
        ⟨spatialRadiusSq_unitRadiusEmbed s hu φ, abs_le.mpr hs⟩
      have habs := hsup _ hmem
      calc F (unitRadiusEmbed s u φ) ^ 2 = |F (unitRadiusEmbed s u φ)| ^ 2 := (sq_abs _).symm
        _ ≤ B ^ 2 := sq_le_sq' (by linarith [abs_nonneg (F (unitRadiusEmbed s u φ))]) habs
    have h2 : sphereAvg (fun _ _ _ => B ^ 2) s = 2 * B ^ 2 := by
      unfold sphereAvg azimuthalAvg
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [Real.pi_ne_zero]
      ring
    rw [← h2]
    exact h1
  unfold w1L2Sq
  have hint1 : IntervalIntegrable
      (sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2)) volume (-1 : ℝ) 1 :=
    intervalIntegrable_of_continuousOn_Icc hle hcube.continuousOn_sphereAvg
  have hint2 : IntervalIntegrable (fun _ : ℝ => 2 * B ^ 2) volume (-1 : ℝ) 1 :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hle hint1 hint2 hs_le2
  have hval : (∫ _ in (-1 : ℝ)..1, (2 * B ^ 2)) = 4 * B ^ 2 := by
    simp; ring
  linarith

/-- Explicit `SO(3)` rotation curve around coordinate axis `k : Fin 3` preserving `x 0` and
`spatialRadiusSq`. -/
noncomputable def so3RotCurve (k : Fin 3) (x : Spacetime4) (θ : ℝ) : Spacetime4 :=
  match k.val with
  | 0 => fin4Select (x 0) (x 1)
      (x 2 * Real.cos θ - x 3 * Real.sin θ) (x 2 * Real.sin θ + x 3 * Real.cos θ)
  | 1 => fin4Select (x 0) (x 1 * Real.cos θ + x 3 * Real.sin θ)
      (x 2) (-x 1 * Real.sin θ + x 3 * Real.cos θ)
  | _ => fin4Select (x 0) (x 1 * Real.cos θ - x 2 * Real.sin θ)
      (x 1 * Real.sin θ + x 2 * Real.cos θ) (x 3)

theorem so3RotCurve_zero (k : Fin 3) (x : Spacetime4) :
    so3RotCurve k x 0 = x := by
  ext μ
  fin_cases k <;> fin_cases μ <;> simp [so3RotCurve]

theorem spatialRadiusSq_so3RotCurve (k : Fin 3) (x : Spacetime4) (θ : ℝ) :
    spatialRadiusSq (so3RotCurve k x θ) = spatialRadiusSq x := by
  have hcs := Real.cos_sq_add_sin_sq θ
  fin_cases k
  · simp [so3RotCurve, spatialRadiusSq]; linear_combination (x 2 ^ 2 + x 3 ^ 2) * hcs
  · simp [so3RotCurve, spatialRadiusSq]; linear_combination (x 1 ^ 2 + x 3 ^ 2) * hcs
  · simp [so3RotCurve, spatialRadiusSq]; linear_combination (x 1 ^ 2 + x 2 ^ 2) * hcs

theorem hasDerivAt_so3RotCurve_zero (k : Fin 3) (x : Spacetime4) :
    HasDerivAt (so3RotCurve k x) (so3Gen k x) 0 := by
  rw [hasDerivAt_pi]
  intro μ
  fin_cases k <;> fin_cases μ
  all_goals
    simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two,
      fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
      so3RotCurve, so3Gen_zero_apply, so3Gen_one_apply, so3Gen_two_apply,
      fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  · exact hasDerivAt_const 0 (x 0)
  · exact hasDerivAt_const 0 (x 1)
  · have h := ((Real.hasDerivAt_cos 0).const_mul (x 2)).fun_sub
      ((Real.hasDerivAt_sin 0).const_mul (x 3))
    simpa using h
  · have h := ((Real.hasDerivAt_sin 0).const_mul (x 2)).fun_add
      ((Real.hasDerivAt_cos 0).const_mul (x 3))
    simpa using h
  · exact hasDerivAt_const 0 (x 0)
  · have h := ((Real.hasDerivAt_cos 0).const_mul (x 1)).fun_add
      ((Real.hasDerivAt_sin 0).const_mul (x 3))
    simpa using h
  · exact hasDerivAt_const 0 (x 2)
  · have h := (((Real.hasDerivAt_sin 0).const_mul (-x 1)).fun_add
      ((Real.hasDerivAt_cos 0).const_mul (x 3)))
    simpa [neg_mul] using h
  · exact hasDerivAt_const 0 (x 0)
  · have h := ((Real.hasDerivAt_cos 0).const_mul (x 1)).fun_sub
      ((Real.hasDerivAt_sin 0).const_mul (x 2))
    simpa using h
  · have h := ((Real.hasDerivAt_sin 0).const_mul (x 1)).fun_add
      ((Real.hasDerivAt_cos 0).const_mul (x 2))
    simpa using h
  · exact hasDerivAt_const 0 (x 3)

/-- Any `C¹` scalar field `U` on `SelfSimilarDoubleCone` vanishing on `IncomingNullCone` has
vanishing `SO(3)` derivatives along `IncomingNullCone`. -/
theorem so3DerivWithin_eq_zero_on_incomingNullCone (k : Fin 3) {U : Spacetime4 → ℝ}
    (hU : ContDiffOn ℝ 1 U SelfSimilarDoubleCone)
    (hzero : ∀ x ∈ IncomingNullCone, U x = 0)
    {x : Spacetime4} (hx : x ∈ IncomingNullCone) :
    so3DerivWithin k U x = 0 := by
  have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx
  have hd : DifferentiableWithinAt ℝ U SelfSimilarDoubleCone x :=
    (hU x hx_cone).differentiableWithinAt one_ne_zero
  have hfd := hd.hasFDerivWithinAt
  have hmem_rot : ∀ θ : ℝ, so3RotCurve k x θ ∈ IncomingNullCone := by
    intro θ
    have hr2 := spatialRadiusSq_so3RotCurve k x θ
    have ht0 : so3RotCurve k x θ 0 = x 0 := by fin_cases k <;> rfl
    refine ⟨by rw [hr2]; exact hx.1, ?_⟩
    rw [ht0, hx.2, spatialRadius, spatialRadius, hr2]
  have hrot_cone : Set.MapsTo (so3RotCurve k x) Set.univ SelfSimilarDoubleCone :=
    fun θ _ => incomingNullCone_subset_selfSimilarDoubleCone (hmem_rot θ)
  have hγ0 : so3RotCurve k x 0 = x := so3RotCurve_zero k x
  rw [← hγ0] at hfd
  have hcomp := (hfd.comp_hasDerivWithinAt 0
    (hasDerivAt_so3RotCurve_zero k x).hasDerivWithinAt hrot_cone).hasDerivAt
    Filter.univ_mem
  have hconst_zero : (U ∘ so3RotCurve k x) = fun _ => (0 : ℝ) := by
    funext θ; exact hzero _ (hmem_rot θ)
  have h0_deriv : HasDerivAt (U ∘ so3RotCurve k x) 0 0 := by
    rw [hconst_zero]; exact hasDerivAt_const 0 0
  have heq := hcomp.unique h0_deriv
  rw [hγ0] at heq
  have hexp : (fderivWithin ℝ U SelfSimilarDoubleCone x) (so3Gen k x) = so3DerivWithin k U x := by
    have hv : so3Gen k x = ∑ α : Fin 4, so3Gen k x α • Pi.single α (1 : ℝ) := by
      ext β; simp [Pi.single_apply]
    conv_lhs => arg 2; rw [hv]
    rw [map_sum]
    unfold so3DerivWithin
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [← hexp]
  exact heq

/-- Any `C¹` scalar field `U` on `SelfSimilarDoubleCone` vanishing on `OutgoingNullCone` has
vanishing `SO(3)` derivatives along `OutgoingNullCone`. -/
theorem so3DerivWithin_eq_zero_on_outgoingNullCone (k : Fin 3) {U : Spacetime4 → ℝ}
    (hU : ContDiffOn ℝ 1 U SelfSimilarDoubleCone)
    (hzero : ∀ x ∈ OutgoingNullCone, U x = 0)
    {x : Spacetime4} (hx : x ∈ OutgoingNullCone) :
    so3DerivWithin k U x = 0 := by
  have hx_cone := outgoingNullCone_subset_selfSimilarDoubleCone hx
  have hd : DifferentiableWithinAt ℝ U SelfSimilarDoubleCone x :=
    (hU x hx_cone).differentiableWithinAt one_ne_zero
  have hfd := hd.hasFDerivWithinAt
  have hmem_rot : ∀ θ : ℝ, so3RotCurve k x θ ∈ OutgoingNullCone := by
    intro θ
    have hr2 := spatialRadiusSq_so3RotCurve k x θ
    have ht0 : so3RotCurve k x θ 0 = x 0 := by fin_cases k <;> rfl
    refine ⟨by rw [hr2]; exact hx.1, ?_⟩
    rw [ht0, hx.2, spatialRadius, spatialRadius, hr2]
  have hrot_cone : Set.MapsTo (so3RotCurve k x) Set.univ SelfSimilarDoubleCone :=
    fun θ _ => outgoingNullCone_subset_selfSimilarDoubleCone (hmem_rot θ)
  have hγ0 : so3RotCurve k x 0 = x := so3RotCurve_zero k x
  rw [← hγ0] at hfd
  have hcomp := (hfd.comp_hasDerivWithinAt 0
    (hasDerivAt_so3RotCurve_zero k x).hasDerivWithinAt hrot_cone).hasDerivAt
    Filter.univ_mem
  have hconst_zero : (U ∘ so3RotCurve k x) = fun _ => (0 : ℝ) := by
    funext θ; exact hzero _ (hmem_rot θ)
  have h0_deriv : HasDerivAt (U ∘ so3RotCurve k x) 0 0 := by
    rw [hconst_zero]; exact hasDerivAt_const 0 0
  have heq := hcomp.unique h0_deriv
  rw [hγ0] at heq
  have hexp : (fderivWithin ℝ U SelfSimilarDoubleCone x) (so3Gen k x) = so3DerivWithin k U x := by
    have hv : so3Gen k x = ∑ α : Fin 4, so3Gen k x α • Pi.single α (1 : ℝ) := by
      ext β; simp [Pi.single_apply]
    conv_lhs => arg 2; rw [hv]
    rw [map_sum]
    unfold so3DerivWithin
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [← hexp]
  exact heq

/-- 1D Cauchy-Schwarz inequality `(∫_a^b g)^2 ≤ (b - a) * ∫_a^b g^2` for continuous functions. -/
theorem intervalIntegral_sq_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ τ in a..b, g τ) ^ 2 ≤ (b - a) * ∫ τ in a..b, g τ ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let L : ℝ := b - a
    have hL_pos : 0 < L := sub_pos.mpr hlt
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    let A : ℝ := ∫ τ in a..b, g τ
    let B : ℝ := ∫ τ in a..b, g τ ^ 2
    let c : ℝ := A / L
    have hint_g : IntervalIntegrable g volume a b :=
      intervalIntegrable_of_continuousOn_Icc hab hg
    have hint_g2 : IntervalIntegrable (fun τ => g τ ^ 2) volume a b :=
      intervalIntegrable_of_continuousOn_Icc hab (hg.pow 2)
    have hnn : 0 ≤ ∫ τ in a..b, (g τ - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun τ _ => sq_nonneg _
    have hexp : (fun τ => (g τ - c) ^ 2) =
        fun τ => (g τ ^ 2 - (2 * c) * g τ) + c ^ 2 := by
      funext τ; ring
    rw [hexp,
      intervalIntegral.integral_add (hint_g2.sub (hint_g.const_mul (2 * c)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hint_g2 (hint_g.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul] at hnn
    change 0 ≤ B - 2 * c * A + L * c ^ 2 at hnn
    have hident : L * (B - 2 * c * A + L * c ^ 2) = L * B - A ^ 2 := by
      dsimp [c]
      field_simp [hL_ne]
      ring
    have hmul : 0 ≤ L * B - A ^ 2 := by
      rw [← hident]
      exact mul_nonneg (le_of_lt hL_pos) hnn
    linarith

theorem unitRadiusEmbed_neg_one_mem_incomingNullCone {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    unitRadiusEmbed (-1) u φ ∈ IncomingNullCone := by
  have hr2 := spatialRadiusSq_unitRadiusEmbed (-1) hu φ
  refine ⟨by rw [hr2]; norm_num, ?_⟩
  have hr : spatialRadius (unitRadiusEmbed (-1) u φ) = 1 := by
    rw [spatialRadius, hr2, Real.sqrt_one]
  rw [hr]
  rfl

theorem unitRadiusEmbed_one_mem_outgoingNullCone {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    unitRadiusEmbed 1 u φ ∈ OutgoingNullCone := by
  have hr2 := spatialRadiusSq_unitRadiusEmbed 1 hu φ
  refine ⟨by rw [hr2]; norm_num, ?_⟩
  have hr : spatialRadius (unitRadiusEmbed 1 u φ) = 1 := by
    rw [spatialRadius, hr2, Real.sqrt_one]
  rw [hr]
  rfl

/-- Zero-unification fiberwise comparison theorem on `[-1, 1] × S²`:
if `∫_{-1}^1 F(s, u, φ) ds ≤ ∫_{-1}^1 G(s, u, φ) ds` for every `(u, φ) ∈ [-1, 1] × [0, 2π]`,
then `∫_{-1}^1 sphereAvg F s ds ≤ ∫_{-1}^1 sphereAvg G s ds`. -/
theorem ContOnCube.integral_sphereAvg_le_of_fiber_le {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : ContOnCube F) (hG : ContOnCube G)
    (hfib : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ φ ∈ Set.Icc 0 (2 * Real.pi),
      (∫ s in (-1 : ℝ)..1, F s u φ) ≤ ∫ s in (-1 : ℝ)..1, G s u φ) :
    (∫ s in (-1 : ℝ)..1, sphereAvg F s) ≤ ∫ s in (-1 : ℝ)..1, sphereAvg G s := by
  have hle_u : (-1 : ℝ) ≤ 1 := by norm_num
  have hle_phi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let D : ℝ → ℝ → ℝ → ℝ := fun s u φ => G s u φ - F s u φ
  have hD : ContOnCube D := hG.sub hF
  have hD_nn : 0 ≤ ∫ s in (-1 : ℝ)..1, sphereAvg D s := by
    rw [hD.integral_sphereAvg_swap]
    refine intervalIntegral.integral_nonneg hle_u fun u hu => ?_
    unfold azimuthalAvg
    refine mul_nonneg (by positivity) ?_
    refine intervalIntegral.integral_nonneg hle_phi fun φ hφ => ?_
    have hiG : IntervalIntegrable (fun s => G s u φ) volume (-1 : ℝ) 1 :=
      intervalIntegrable_of_continuousOn_Icc hle_u (hG.continuousOn_s hu hφ)
    have hiF : IntervalIntegrable (fun s => F s u φ) volume (-1 : ℝ) 1 :=
      intervalIntegrable_of_continuousOn_Icc hle_u (hF.continuousOn_s hu hφ)
    dsimp [D]
    rw [intervalIntegral.integral_sub hiG hiF]
    linarith [hfib u hu φ hφ]
  have hcongr : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
      sphereAvg D s = sphereAvg G s - sphereAvg F s := by
    intro s hs
    rw [Set.uIcc_of_le hle_u] at hs
    exact hG.sphereAvg_sub hF hs
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub
      (intervalIntegrable_of_continuousOn_Icc hle_u hG.continuousOn_sphereAvg)
      (intervalIntegrable_of_continuousOn_Icc hle_u hF.continuousOn_sphereAvg)] at hD_nn
  linarith

/-- **3D Poincaré Inequality from `IncomingNullCone` on `W₁ = [-1, 1] × S²`**:
for every `C¹` scalar field `U` on `SelfSimilarDoubleCone` vanishing on `IncomingNullCone`,
`w1L2Sq U ≤ 4 * w1L2Sq (∂_t U)`. -/
theorem w1_poincare_incoming {U : Spacetime4 → ℝ}
    (hU : ContDiffOn ℝ 1 U SelfSimilarDoubleCone)
    (hIn : ∀ x ∈ IncomingNullCone, U x = 0) :
    w1L2Sq U ≤ 4 * w1L2Sq (fun x => partialDerivWithin SelfSimilarDoubleCone U 0 x) := by
  let dtU : Spacetime4 → ℝ := fun x => partialDerivWithin SelfSimilarDoubleCone U 0 x
  let CU : ConeJet1 (fun _ => 0) := ConeJet1.ofScalar hU
  have hU_cube : ContOnCube (fun s u φ => U (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.embed hU.continuousOn).pow 2
  have hdt_cube : ContOnCube (fun s u φ => dtU (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.embed (contDiffOn_partialDerivWithin_succ (n := 0) hU 0).continuousOn).pow 2
  have h4dt_cube : ContOnCube (fun s u φ => 4 * dtU (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.const 4).mul hdt_cube
  have hle_u : (-1 : ℝ) ≤ 1 := by norm_num
  have hmain := hU_cube.integral_sphereAvg_le_of_fiber_le h4dt_cube fun u hu φ hφ => by
    let f : ℝ → ℝ := fun s => U (unitRadiusEmbed s u φ)
    let g : ℝ → ℝ := fun s => dtU (unitRadiusEmbed s u φ)
    have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
      (ContOnCube.embed hU.continuousOn).continuousOn_s hu hφ
    have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
      (ContOnCube.embed
        (contDiffOn_partialDerivWithin_succ (n := 0) hU 0).continuousOn).continuousOn_s hu hφ
    have hf_neg1 : f (-1) = 0 := hIn _ (unitRadiusEmbed_neg_one_mem_incomingNullCone hu φ)
    have hpt_sq : ∀ s ∈ Set.Icc (-1 : ℝ) 1, f s ^ 2 ≤ 2 * ∫ τ in (-1 : ℝ)..1, g τ ^ 2 := by
      intro s hs
      have hftc : (∫ τ in (-1 : ℝ)..s, g τ) = f s - f (-1) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          (hf_cont.mono (Set.Icc_subset_Icc_right hs.2)) (fun τ hτ => ?_)
          (intervalIntegrable_of_continuousOn_Icc hs.1
            (hg_cont.mono (Set.Icc_subset_Icc_right hs.2)))
        have hτ_oo : τ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hτ.1, lt_of_lt_of_le hτ.2 hs.2⟩
        exact CU.hasDerivAt_s hτ_oo hu φ
      rw [hf_neg1, sub_zero] at hftc
      rw [← hftc]
      have hcs := intervalIntegral_sq_le hs.1 (hg_cont.mono (Set.Icc_subset_Icc_right hs.2))
      have hsplit : (∫ τ in (-1 : ℝ)..s, g τ ^ 2) ≤ ∫ τ in (-1 : ℝ)..1, g τ ^ 2 := by
        have hg2_cont : ContinuousOn (fun τ => g τ ^ 2) (Set.Icc (-1 : ℝ) 1) := hg_cont.pow 2
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_continuousOn_Icc hs.1
            (hg2_cont.mono (Set.Icc_subset_Icc_right hs.2)))
          (intervalIntegrable_of_continuousOn_Icc hs.2
            (hg2_cont.mono (Set.Icc_subset_Icc_left hs.1)))
        have hrem_nn : 0 ≤ ∫ τ in s..1, g τ ^ 2 :=
          intervalIntegral.integral_nonneg hs.2 fun _ _ => sq_nonneg _
        linarith
      have hlen : s - (-1) ≤ 2 := by linarith [hs.2]
      have hint_nn : 0 ≤ ∫ τ in (-1 : ℝ)..s, g τ ^ 2 :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ => sq_nonneg _
      nlinarith [hcs, hsplit, hlen, hint_nn]
    have hint_f2 : IntervalIntegrable (fun s => f s ^ 2) volume (-1 : ℝ) 1 :=
      intervalIntegrable_of_continuousOn_Icc hle_u (hf_cont.pow 2)
    have hmono := intervalIntegral.integral_mono_on hle_u hint_f2 intervalIntegrable_const hpt_sq
    have hconst_int : (∫ _ in (-1 : ℝ)..1, (2 * ∫ τ in (-1 : ℝ)..1, g τ ^ 2)) =
        ∫ τ in (-1 : ℝ)..1, 4 * g τ ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      ring
    dsimp [f, g] at hmono hconst_int
    linarith
  unfold w1L2Sq
  have hrhs : (∫ s in (-1 : ℝ)..1,
      sphereAvg (fun t u φ => 4 * dtU (unitRadiusEmbed t u φ) ^ 2) s) =
    4 * ∫ s in (-1 : ℝ)..1,
      sphereAvg (fun t u φ => dtU (unitRadiusEmbed t u φ) ^ 2) s := by
    simp_rw [sphereAvg_s_mul (fun _ => (4 : ℝ))]
    exact intervalIntegral.integral_const_mul 4 _
  rw [hrhs] at hmain
  exact hmain

/-- **3D Hardy Inequality at `OutgoingNullCone` (`s = +1`) on `W₁ = [-1, 1] × S²`**:
for every `C¹` scalar field `U` on `SelfSimilarDoubleCone` vanishing on both `IncomingNullCone`
and `OutgoingNullCone`, and every continuous `Q` on `SelfSimilarDoubleCone` satisfying
`(1 - x 0) * Q x = U x` on `SelfSimilarDoubleCone`,
`w1L2Sq Q ≤ 4 * w1L2Sq (∂_t U)`. -/
theorem w1_hardy_outgoing {U Q : Spacetime4 → ℝ}
    (hU : ContDiffOn ℝ 1 U SelfSimilarDoubleCone)
    (hQ : ContinuousOn Q SelfSimilarDoubleCone)
    (hIn : ∀ x ∈ IncomingNullCone, U x = 0)
    (hOut : ∀ x ∈ OutgoingNullCone, U x = 0)
    (hQU : ∀ x ∈ SelfSimilarDoubleCone, (1 - x 0) * Q x = U x) :
    w1L2Sq Q ≤ 4 * w1L2Sq (fun x => partialDerivWithin SelfSimilarDoubleCone U 0 x) := by
  let dtU : Spacetime4 → ℝ := fun x => partialDerivWithin SelfSimilarDoubleCone U 0 x
  let CU : ConeJet1 (fun _ => 0) := ConeJet1.ofScalar hU
  have hQ_cube : ContOnCube (fun s u φ => Q (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.embed hQ).pow 2
  have hdt_cube : ContOnCube (fun s u φ => dtU (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.embed (contDiffOn_partialDerivWithin_succ (n := 0) hU 0).continuousOn).pow 2
  have h4dt_cube : ContOnCube (fun s u φ => 4 * dtU (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.const 4).mul hdt_cube
  have hle_u : (-1 : ℝ) ≤ 1 := by norm_num
  have hmain := hQ_cube.integral_sphereAvg_le_of_fiber_le h4dt_cube fun u hu φ hφ => by
    let f : ℝ → ℝ := fun s => U (unitRadiusEmbed s u φ)
    let q : ℝ → ℝ := fun s => Q (unitRadiusEmbed s u φ)
    let g : ℝ → ℝ := fun s => dtU (unitRadiusEmbed s u φ)
    have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
      (ContOnCube.embed hU.continuousOn).continuousOn_s hu hφ
    have hq_cont : ContinuousOn q (Set.Icc (-1 : ℝ) 1) :=
      (ContOnCube.embed hQ).continuousOn_s hu hφ
    have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
      (ContOnCube.embed
        (contDiffOn_partialDerivWithin_succ (n := 0) hU 0).continuousOn).continuousOn_s hu hφ
    have hf_neg1 : f (-1) = 0 := hIn _ (unitRadiusEmbed_neg_one_mem_incomingNullCone hu φ)
    have hf_one : f 1 = 0 := hOut _ (unitRadiusEmbed_one_mem_outgoingNullCone hu φ)
    have hq_eq : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (1 - s) * q s = f s :=
      fun s hs => hQU _ (unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ)
    obtain ⟨s_max, _, hs_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hle_u) hg_cont.norm
    let M : ℝ := ‖g s_max‖
    have hM_nn : 0 ≤ M := norm_nonneg _
    have hg_le_M : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |g s| ≤ M := fun s hs => by
      simpa [Real.norm_eq_abs, M] using isMaxOn_iff.mp hs_max s hs
    have hdelta_bound : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        (∫ s in (-1 : ℝ)..(1 - δ), q s ^ 2) ≤
          2 * M ^ 2 * δ + ∫ s in (-1 : ℝ)..1, 4 * g s ^ 2 := by
      intro δ hδ
      have hle_d : (-1 : ℝ) ≤ 1 - δ := by linarith [hδ.1, hδ.2]
      have hsub_d : Set.Icc (-1 : ℝ) (1 - δ) ⊆ Set.Icc (-1 : ℝ) 1 :=
        fun s hs => ⟨hs.1, by linarith [hs.2, hδ.1]⟩
      have hprim_cont : ContinuousOn (fun s => f s ^ 2 / (1 - s)) (Set.Icc (-1 : ℝ) (1 - δ)) :=
        ((hf_cont.pow 2).mono hsub_d).div
          (continuous_const.sub continuous_id).continuousOn
          fun s hs => by linarith [hs.2, hδ.1]
      have hprim_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) (1 - δ),
          HasDerivAt (fun τ => f τ ^ 2 / (1 - τ)) (q s ^ 2 + 2 * q s * g s) s := by
        intro s hs
        have hs_oo : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hs.1, by linarith [hs.2, hδ.1]⟩
        have hs_cc : s ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hs_oo
        have hne : 1 - s ≠ 0 := by linarith [hs.2, hδ.1]
        have hdf : HasDerivAt f (g s) s := CU.hasDerivAt_s hs_oo hu φ
        have hd1ms : HasDerivAt (fun τ : ℝ => 1 - τ) (-1) s := by
          have h1 := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
          refine h1.congr_deriv ?_
          ring
        have hdiv := (hdf.pow 2).div hd1ms hne
        refine hdiv.congr_deriv ?_
        have hfs : f s = (1 - s) * q s := (hq_eq s hs_cc).symm
        dsimp [id]
        rw [hfs]
        field_simp [hne]
        ring
      have hint_rhs : IntervalIntegrable (fun s => q s ^ 2 + 2 * q s * g s) volume (-1 : ℝ) (1 - δ) :=
        intervalIntegrable_of_continuousOn_Icc hle_d
          (((hq_cont.pow 2).add ((continuousOn_const.mul hq_cont).mul hg_cont)).mono hsub_d)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        hle_d hprim_cont hprim_deriv hint_rhs
      rw [hf_neg1] at hftc
      have hlow : ∀ s ∈ Set.Icc (-1 : ℝ) (1 - δ),
          (1 / 2 : ℝ) * q s ^ 2 - 2 * g s ^ 2 ≤ q s ^ 2 + 2 * q s * g s := by
        intro s _
        nlinarith [sq_nonneg (q s + 2 * g s)]
      have hint_q2 : IntervalIntegrable (fun s => q s ^ 2) volume (-1 : ℝ) (1 - δ) :=
        intervalIntegrable_of_continuousOn_Icc hle_d ((hq_cont.pow 2).mono hsub_d)
      have hint_g2_d : IntervalIntegrable (fun s => g s ^ 2) volume (-1 : ℝ) (1 - δ) :=
        intervalIntegrable_of_continuousOn_Icc hle_d ((hg_cont.pow 2).mono hsub_d)
      have hmono := intervalIntegral.integral_mono_on hle_d
        ((hint_q2.const_mul (1 / 2 : ℝ)).sub (hint_g2_d.const_mul 2)) hint_rhs hlow
      rw [intervalIntegral.integral_sub (hint_q2.const_mul _) (hint_g2_d.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc] at hmono
      have hle_top : 1 - δ ≤ 1 := by linarith [hδ.1]
      have hsub_top : Set.Icc (1 - δ) 1 ⊆ Set.Icc (-1 : ℝ) 1 :=
        fun s hs => ⟨by linarith [hs.1, hδ.2], hs.2⟩
      have hftc_top : (∫ τ in (1 - δ)..1, g τ) = f 1 - f (1 - δ) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle_top
          (hf_cont.mono hsub_top) (fun τ hτ => ?_)
          (intervalIntegrable_of_continuousOn_Icc hle_top (hg_cont.mono hsub_top))
        have hτ_oo : τ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hτ.1, hδ.2], hτ.2⟩
        exact CU.hasDerivAt_s hτ_oo hu φ
      rw [hf_one, zero_sub] at hftc_top
      have hf_top_abs : |f (1 - δ)| ≤ M * δ := by
        have h1 : |∫ τ in (1 - δ)..1, g τ| ≤ ∫ _ in (1 - δ)..1, M := by
          refine le_trans (intervalIntegral.abs_integral_le_integral_abs hle_top) ?_
          exact intervalIntegral.integral_mono_on hle_top
            (intervalIntegrable_of_continuousOn_Icc hle_top (hg_cont.abs.mono hsub_top))
            intervalIntegrable_const fun τ hτ => hg_le_M τ (hsub_top hτ)
        have h2 : (∫ _ in (1 - δ)..1, M) = M * δ := by simp; ring
        have h3 : |∫ τ in (1 - δ)..1, g τ| = |f (1 - δ)| := by rw [hftc_top, abs_neg]
        linarith
      have hf_top_div : f (1 - δ) ^ 2 / (1 - (1 - δ)) ≤ M ^ 2 * δ := by
        have hsq : f (1 - δ) ^ 2 ≤ (M * δ) ^ 2 := by
          rw [← sq_abs (f (1 - δ))]
          exact sq_le_sq' (by linarith [abs_nonneg (f (1 - δ)), mul_nonneg hM_nn (le_of_lt hδ.1)])
            hf_top_abs
        have hden : 1 - (1 - δ) = δ := by ring
        rw [hden, div_le_iff₀ hδ.1]
        nlinarith [hsq]
      have hg_split : (∫ s in (-1 : ℝ)..(1 - δ), g s ^ 2) ≤ ∫ s in (-1 : ℝ)..1, g s ^ 2 := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint_g2_d
          (intervalIntegrable_of_continuousOn_Icc hle_top ((hg_cont.pow 2).mono hsub_top))
        have hnn : 0 ≤ ∫ s in (1 - δ)..1, g s ^ 2 :=
          intervalIntegral.integral_nonneg hle_top fun _ _ => sq_nonneg _
        linarith
      have h4g : (∫ s in (-1 : ℝ)..1, 4 * g s ^ 2) = 4 * ∫ s in (-1 : ℝ)..1, g s ^ 2 :=
        intervalIntegral.integral_const_mul 4 _
      have hzero_div : (0 : ℝ) ^ 2 / (1 - (-1 : ℝ)) = 0 := by norm_num
      rw [hzero_div, sub_zero] at hmono
      linarith
    have hQ_prim : ContinuousOn (fun b => ∫ s in (-1 : ℝ)..b, q s ^ 2) (Set.Icc (-1 : ℝ) 1) := by
      have hint_all : IntervalIntegrable (fun s => q s ^ 2) volume (-1 : ℝ) 1 :=
        intervalIntegrable_of_continuousOn_Icc hle_u (hq_cont.pow 2)
      exact (intervalIntegral.continuousOn_primitive_interval' hint_all
        Set.left_mem_uIcc).mono (by rw [Set.uIcc_of_le hle_u])
    have hlim_lhs : Tendsto (fun δ : ℝ => ∫ s in (-1 : ℝ)..(1 - δ), q s ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in (-1 : ℝ)..1, q s ^ 2)) := by
      have hmap : Continuous (fun δ : ℝ => 1 - δ) := continuous_const.sub continuous_id
      have h1 : (1 : ℝ) - 0 = 1 := sub_zero 1
      have ht_arg : Tendsto (fun δ : ℝ => 1 - δ) (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc (-1 : ℝ) 1] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc := hmap.continuousAt (x := 0)
          exact (h1 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with δ hpos hlt
          have hp : 0 < δ := hpos
          exact ⟨by linarith, by linarith⟩
      exact (hQ_prim 1 ⟨hle_u, le_rfl⟩).tendsto.comp ht_arg
    have hlim_rhs : Tendsto
        (fun δ : ℝ => 2 * M ^ 2 * δ + ∫ s in (-1 : ℝ)..1, 4 * g s ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in (-1 : ℝ)..1, 4 * g s ^ 2)) := by
      have hc0 : ContinuousAt
          (fun δ : ℝ => 2 * M ^ 2 * δ + ∫ s in (-1 : ℝ)..1, 4 * g s ^ 2) (0 : ℝ) :=
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt
      have h0 : Tendsto
          (fun δ : ℝ => 2 * M ^ 2 * δ + ∫ s in (-1 : ℝ)..1, 4 * g s ^ 2)
          (𝓝[>] (0 : ℝ))
          (𝓝 (2 * M ^ 2 * (0 : ℝ) + ∫ s in (-1 : ℝ)..1, 4 * g s ^ 2)) :=
        hc0.tendsto.mono_left nhdsWithin_le_nhds
      have hz : 2 * M ^ 2 * (0 : ℝ) + (∫ s in (-1 : ℝ)..1, 4 * g s ^ 2) =
          ∫ s in (-1 : ℝ)..1, 4 * g s ^ 2 := by ring
      rw [hz] at h0
      exact h0
    have hev_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (∫ s in (-1 : ℝ)..(1 - δ), q s ^ 2) ≤
          2 * M ^ 2 * δ + ∫ s in (-1 : ℝ)..1, 4 * g s ^ 2 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with δ h1 h2
      exact hdelta_bound δ ⟨h1, h2⟩
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev_le
  unfold w1L2Sq
  have hrhs : (∫ s in (-1 : ℝ)..1,
      sphereAvg (fun t u φ => 4 * dtU (unitRadiusEmbed t u φ) ^ 2) s) =
    4 * ∫ s in (-1 : ℝ)..1,
      sphereAvg (fun t u φ => dtU (unitRadiusEmbed t u φ) ^ 2) s := by
    simp_rw [sphereAvg_s_mul (fun _ => (4 : ℝ))]
    exact intervalIntegral.integral_const_mul 4 _
  rw [hrhs] at hmain
  exact hmain

/-- **3D Positive-Damping Wave-Operator Energy Estimate on `W₁ = [-1, 1] × S²`**:
for every `C²` scalar field `U` on `SelfSimilarDoubleCone` vanishing on both `IncomingNullCone`
and `OutgoingNullCone`, and every constant `c ≥ 1`, let
`dtU x = ∂^W_0 U(x)`, `d2tU x = ∂^W_0 (dtU)(x)`, and
`LW x = (1 - x 0 ^ 2) * d2tU x + 2 * (c - x 0) * dtU x - sphereLapWithin U x`.
Then `w1L2Sq dtU ≤ (1 / (2 * c - 1) ^ 2) * w1L2Sq LW`. -/
theorem w1_damped_wave_energy {U : Spacetime4 → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hU : ContDiffOn ℝ 2 U SelfSimilarDoubleCone)
    (hIn : ∀ x ∈ IncomingNullCone, U x = 0)
    (hOut : ∀ x ∈ OutgoingNullCone, U x = 0) :
    let dtU := fun x => partialDerivWithin SelfSimilarDoubleCone U 0 x
    let d2tU := fun x => partialDerivWithin SelfSimilarDoubleCone dtU 0 x
    let LW := fun x => (1 - x 0 ^ 2) * d2tU x + 2 * (c - x 0) * dtU x - sphereLapWithin U x
    w1L2Sq dtU ≤ (1 / (2 * c - 1) ^ 2) * w1L2Sq LW := by
  intro dtU d2tU LW
  have hU_c1 : ContDiffOn ℝ 1 U SelfSimilarDoubleCone := hU.of_le (by norm_num)
  have hdt_c1 : ContDiffOn ℝ 1 dtU SelfSimilarDoubleCone :=
    contDiffOn_partialDerivWithin_succ (n := 1) hU 0
  have hd2t_c0 : ContinuousOn d2tU SelfSimilarDoubleCone :=
    (contDiffOn_partialDerivWithin_succ (n := 0) hdt_c1 0).continuousOn
  have hlap_c0 : ContinuousOn (sphereLapWithin U) SelfSimilarDoubleCone :=
    (contDiffOn_sphereLapWithin (n := 0) hU).continuousOn
  have hLW_c0 : ContinuousOn LW SelfSimilarDoubleCone := by
    dsimp [LW]
    exact (((continuousOn_const.sub ((contDiffOn_coord 0 0).continuousOn.pow 2)).mul hd2t_c0).add
      ((continuousOn_const.mul (continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn)).mul
        hdt_c1.continuousOn)).sub hlap_c0
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  -- 1. Show ∫_{-1}^1 sphereAvg ((sphereLapWithin U) * dtU) s ds = 0:
  have hlap_int0 :
      (∫ s in (-1 : ℝ)..1,
        sphereAvg (fun t u φ =>
          sphereLapWithin U (unitRadiusEmbed t u φ) * dtU (unitRadiusEmbed t u φ)) s) = 0 := by
    have hs_eq : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        sphereAvg (fun t u φ =>
          sphereLapWithin U (unitRadiusEmbed t u φ) * dtU (unitRadiusEmbed t u φ)) s =
        -∑ k : Fin 3, sphereAvg (fun t u φ =>
          so3DerivWithin k U (unitRadiusEmbed t u φ) *
            partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k U) 0
              (unitRadiusEmbed t u φ)) s := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [sphereAvg_sphereLapWithin_mul hU hdt_c1 hs]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold sphereAvg azimuthalAvg
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hle] at hu
      congr 1
      refine intervalIntegral.integral_congr fun φ _ => ?_
      dsimp
      rw [so3DerivWithin_comm_dt k hU _ (unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ)]
    rw [intervalIntegral.integral_congr hs_eq]
    have hk_int0 : ∀ k : Fin 3,
        (∫ s in (-1 : ℝ)..1, sphereAvg (fun t u φ =>
          so3DerivWithin k U (unitRadiusEmbed t u φ) *
            partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k U) 0
              (unitRadiusEmbed t u φ)) s) = 0 := by
      intro k
      have hk_c1 : ContDiffOn ℝ 1 (so3DerivWithin k U) SelfSimilarDoubleCone :=
        contDiffOn_so3DerivWithin (n := 1) k hU
      let Ck : ConeJet1 (fun _ => 0) := ConeJet1.ofScalar hk_c1
      have hFk_cube : ContOnCube (fun t u φ =>
          so3DerivWithin k U (unitRadiusEmbed t u φ) *
            partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k U) 0
              (unitRadiusEmbed t u φ)) :=
        (ContOnCube.embed hk_c1.continuousOn).mul
          (ContOnCube.embed (contDiffOn_partialDerivWithin_succ (n := 0) hk_c1 0).continuousOn)
      rw [hFk_cube.integral_sphereAvg_swap]
      have h1d0 : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
          azimuthalAvg (fun φ => ∫ s in (-1 : ℝ)..1,
            so3DerivWithin k U (unitRadiusEmbed s u φ) *
              partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k U) 0
                (unitRadiusEmbed s u φ)) = 0 := by
        intro u hu
        rw [Set.uIcc_of_le hle] at hu
        unfold azimuthalAvg
        have hphi0 : ∀ φ : ℝ,
            (∫ s in (-1 : ℝ)..1,
              so3DerivWithin k U (unitRadiusEmbed s u φ) *
                partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k U) 0
                  (unitRadiusEmbed s u φ)) = 0 := by
          intro φ
          let hfn : ℝ → ℝ := fun s => so3DerivWithin k U (unitRadiusEmbed s u φ)
          have hh_cont : ContinuousOn (fun s => (1 / 2 : ℝ) * hfn s ^ 2) (Set.Icc (-1 : ℝ) 1) :=
            continuousOn_const.mul
              ((hk_c1.continuousOn.comp
                (continuous_unitRadiusEmbed.comp
                  (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
                fun s hs => unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ).pow 2)
          have hh_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
              HasDerivAt (fun τ => (1 / 2 : ℝ) * hfn τ ^ 2)
                (so3DerivWithin k U (unitRadiusEmbed s u φ) *
                  partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k U) 0
                    (unitRadiusEmbed s u φ)) s := by
            intro s hs
            have hd1 : HasDerivAt hfn
                (partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k U) 0
                  (unitRadiusEmbed s u φ)) s :=
              Ck.hasDerivAt_s hs hu φ
            have hd2 := (hd1.pow 2).const_mul (1 / 2 : ℝ)
            refine hd2.congr_deriv ?_
            dsimp [hfn]
            ring
          have hint_s : IntervalIntegrable
              (fun s => so3DerivWithin k U (unitRadiusEmbed s u φ) *
                partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k U) 0
                  (unitRadiusEmbed s u φ)) volume (-1 : ℝ) 1 := by
            have hd_c0 : ContinuousOn
                (fun s => partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k U) 0
                  (unitRadiusEmbed s u φ)) (Set.Icc (-1 : ℝ) 1) :=
              (contDiffOn_partialDerivWithin_succ (n := 0) hk_c1 0).continuousOn.comp
                (continuous_unitRadiusEmbed.comp
                  (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
                fun s hs => unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
            have hv_c0 : ContinuousOn hfn (Set.Icc (-1 : ℝ) 1) :=
              hk_c1.continuousOn.comp
                (continuous_unitRadiusEmbed.comp
                  (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
                fun s hs => unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
            exact intervalIntegrable_of_continuousOn_Icc hle (hv_c0.mul hd_c0)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hh_cont hh_deriv hint_s]
          have h1_0 : hfn 1 = 0 :=
            so3DerivWithin_eq_zero_on_outgoingNullCone k hU_c1 hOut
              (unitRadiusEmbed_one_mem_outgoingNullCone hu φ)
          have hm1_0 : hfn (-1) = 0 :=
            so3DerivWithin_eq_zero_on_incomingNullCone k hU_c1 hIn
              (unitRadiusEmbed_neg_one_mem_incomingNullCone hu φ)
          rw [h1_0, hm1_0]
          norm_num
        simp [hphi0]
      rw [intervalIntegral.integral_congr h1d0]
      simp
    have hk_cont : ∀ k : Fin 3, ContinuousOn
        (sphereAvg (fun t u φ =>
          so3DerivWithin k U (unitRadiusEmbed t u φ) *
            partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k U) 0
              (unitRadiusEmbed t u φ))) (Set.Icc (-1 : ℝ) 1) := fun k => by
      have hk_c1 : ContDiffOn ℝ 1 (so3DerivWithin k U) SelfSimilarDoubleCone :=
        contDiffOn_so3DerivWithin (n := 1) k hU
      exact ((ContOnCube.embed hk_c1.continuousOn).mul
        (ContOnCube.embed
          (contDiffOn_partialDerivWithin_succ (n := 0) hk_c1 0).continuousOn)).continuousOn_sphereAvg
    have hrew : (fun s => -∑ k : Fin 3,
        sphereAvg (fun t u φ =>
          so3DerivWithin k U (unitRadiusEmbed t u φ) *
            partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin k U) 0
              (unitRadiusEmbed t u φ)) s) =
      fun s => -((sphereAvg (fun t u φ =>
          so3DerivWithin 0 U (unitRadiusEmbed t u φ) *
            partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin 0 U) 0
              (unitRadiusEmbed t u φ)) s +
        sphereAvg (fun t u φ =>
          so3DerivWithin 1 U (unitRadiusEmbed t u φ) *
            partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin 1 U) 0
              (unitRadiusEmbed t u φ)) s) +
        sphereAvg (fun t u φ =>
          so3DerivWithin 2 U (unitRadiusEmbed t u φ) *
            partialDerivWithin SelfSimilarDoubleCone (so3DerivWithin 2 U) 0
              (unitRadiusEmbed t u φ)) s) := by
      funext s; rw [Fin.sum_univ_three]
    rw [hrew, intervalIntegral.integral_neg,
      intervalIntegral.integral_add
        ((intervalIntegrable_of_continuousOn_Icc hle (hk_cont 0)).add
          (intervalIntegrable_of_continuousOn_Icc hle (hk_cont 1)))
        (intervalIntegrable_of_continuousOn_Icc hle (hk_cont 2)),
      intervalIntegral.integral_add
        (intervalIntegrable_of_continuousOn_Icc hle (hk_cont 0))
        (intervalIntegrable_of_continuousOn_Icc hle (hk_cont 1)),
      hk_int0 0, hk_int0 1, hk_int0 2]
    norm_num
  -- 2. Show ∫_{-1}^1 sphereAvg (((1 - s^2) d2tU + 2(c - s) dtU) * dtU) s ds
  --    = ∫_{-1}^1 sphereAvg ((2c - s) * dtU^2) s ds:
  let Cdt : ConeJet1 (fun _ => 0) := ConeJet1.ofScalar hdt_c1
  have h1d_cube : ContOnCube (fun t u φ =>
      ((1 - t ^ 2) * d2tU (unitRadiusEmbed t u φ) +
        2 * (c - t) * dtU (unitRadiusEmbed t u φ)) *
        dtU (unitRadiusEmbed t u φ)) :=
    ((((ContOnCube.const 1).sub (ContOnCube.s.pow 2)).mul (ContOnCube.embed hd2t_c0)).add
      (((ContOnCube.const 2).mul ((ContOnCube.const c).sub ContOnCube.s)).mul
        (ContOnCube.embed hdt_c1.continuousOn))).mul
      (ContOnCube.embed hdt_c1.continuousOn)
  have hdamp_cube : ContOnCube (fun t u φ =>
      (2 * c - t) * dtU (unitRadiusEmbed t u φ) ^ 2) :=
    ((ContOnCube.const (2 * c)).sub ContOnCube.s).mul
      ((ContOnCube.embed hdt_c1.continuousOn).pow 2)
  have h1d_eq :
      (∫ s in (-1 : ℝ)..1, sphereAvg (fun t u φ =>
        ((1 - t ^ 2) * d2tU (unitRadiusEmbed t u φ) +
          2 * (c - t) * dtU (unitRadiusEmbed t u φ)) *
          dtU (unitRadiusEmbed t u φ)) s) =
      (∫ s in (-1 : ℝ)..1, sphereAvg (fun t u φ =>
        (2 * c - t) * dtU (unitRadiusEmbed t u φ) ^ 2) s) := by
    rw [h1d_cube.integral_sphereAvg_swap, hdamp_cube.integral_sphereAvg_swap]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hle] at hu
    unfold azimuthalAvg
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    -- 1D IBP: ((1 - s^2) g' + 2(c - s) g) * g - (2c - s) g^2 = d/ds ((1/2)(1 - s^2) g^2)!
    let g : ℝ → ℝ := fun s => dtU (unitRadiusEmbed s u φ)
    let gp : ℝ → ℝ := fun s => d2tU (unitRadiusEmbed s u φ)
    have hg_c0 : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
      hdt_c1.continuousOn.comp
        (continuous_unitRadiusEmbed.comp
          (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
        fun s hs => unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
    have hgp_c0 : ContinuousOn gp (Set.Icc (-1 : ℝ) 1) :=
      hd2t_c0.comp
        (continuous_unitRadiusEmbed.comp
          (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
        fun s hs => unitRadiusEmbed_mem_selfSimilarDoubleCone hs hu φ
    let P : ℝ → ℝ := fun s => (1 / 2 : ℝ) * (1 - s ^ 2) * g s ^ 2
    have hP_c0 : ContinuousOn P (Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_const.mul (continuousOn_const.sub (continuous_id.pow 2).continuousOn)).mul
        (hg_c0.pow 2)
    have hP_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        HasDerivAt P (((1 - s ^ 2) * gp s + 2 * (c - s) * g s) * g s - (2 * c - s) * g s ^ 2) s := by
      intro s hs
      have hdg : HasDerivAt g (gp s) s := Cdt.hasDerivAt_s hs hu φ
      have hd1ms2 : HasDerivAt (fun τ : ℝ => (1 / 2 : ℝ) * (1 - τ ^ 2)) (-s) s := by
        have h1 := ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).pow 2)).const_mul
          (1 / 2 : ℝ)
        refine h1.congr_deriv ?_
        dsimp [id]; ring
      have hmul := hd1ms2.fun_mul (hdg.pow 2)
      refine hmul.congr_deriv ?_
      dsimp [id]; ring
    have hi1 : IntervalIntegrable
        (fun s => ((1 - s ^ 2) * gp s + 2 * (c - s) * g s) * g s) volume (-1 : ℝ) 1 :=
      intervalIntegrable_of_continuousOn_Icc hle
        ((((continuousOn_const.sub (continuous_id.pow 2).continuousOn).mul hgp_c0).add
          ((continuousOn_const.mul (continuousOn_const.sub continuous_id.continuousOn)).mul
            hg_c0)).mul hg_c0)
    have hi2 : IntervalIntegrable (fun s => (2 * c - s) * g s ^ 2) volume (-1 : ℝ) 1 :=
      intervalIntegrable_of_continuousOn_Icc hle
        ((continuousOn_const.sub continuous_id.continuousOn).mul (hg_c0.pow 2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hP_c0 hP_deriv
      (hi1.sub hi2)
    have hP1 : P 1 = 0 := by dsimp [P]; norm_num
    have hPm1 : P (-1) = 0 := by dsimp [P]; norm_num
    rw [hP1, hPm1, sub_self, intervalIntegral.integral_sub hi1 hi2] at hftc
    dsimp [g, gp] at hftc
    linarith
  -- 3. Combine Step 1 and Step 2 to get ∫_{-1}^1 sphereAvg ((2c - s) dtU^2) = ∫_{-1}^1 sphereAvg (LW * dtU):
  have hLW_dt_cube : ContOnCube (fun t u φ =>
      LW (unitRadiusEmbed t u φ) * dtU (unitRadiusEmbed t u φ)) :=
    (ContOnCube.embed hLW_c0).mul (ContOnCube.embed hdt_c1.continuousOn)
  have hlap_dt_cube : ContOnCube (fun t u φ =>
      sphereLapWithin U (unitRadiusEmbed t u φ) * dtU (unitRadiusEmbed t u φ)) :=
    (ContOnCube.embed hlap_c0).mul (ContOnCube.embed hdt_c1.continuousOn)
  have henergy_eq :
      (∫ s in (-1 : ℝ)..1, sphereAvg (fun t u φ =>
        (2 * c - t) * dtU (unitRadiusEmbed t u φ) ^ 2) s) =
      (∫ s in (-1 : ℝ)..1, sphereAvg (fun t u φ =>
        LW (unitRadiusEmbed t u φ) * dtU (unitRadiusEmbed t u φ)) s) := by
    have hcongr : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        sphereAvg (fun t u φ => LW (unitRadiusEmbed t u φ) * dtU (unitRadiusEmbed t u φ)) s =
          sphereAvg (fun t u φ =>
            ((1 - t ^ 2) * d2tU (unitRadiusEmbed t u φ) +
              2 * (c - t) * dtU (unitRadiusEmbed t u φ)) *
              dtU (unitRadiusEmbed t u φ)) s -
          sphereAvg (fun t u φ =>
            sphereLapWithin U (unitRadiusEmbed t u φ) * dtU (unitRadiusEmbed t u φ)) s := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [← h1d_cube.sphereAvg_sub hlap_dt_cube hs]
      unfold sphereAvg azimuthalAvg
      refine intervalIntegral.integral_congr fun u _ => ?_
      congr 1
      refine intervalIntegral.integral_congr fun φ _ => ?_
      dsimp [LW]
      have hx0 : unitRadiusEmbed s u φ 0 = s := rfl
      rw [hx0]
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub
        (intervalIntegrable_of_continuousOn_Icc hle h1d_cube.continuousOn_sphereAvg)
        (intervalIntegrable_of_continuousOn_Icc hle hlap_dt_cube.continuousOn_sphereAvg),
      hlap_int0, sub_zero, h1d_eq]
  -- 4. Apply 2c - s ≥ 2c - 1 > 0 and Young's inequality LW * dtU ≤ ((2c - 1)/2) dtU^2 + (1/(2(2c - 1))) LW^2:
  let κ : ℝ := 2 * c - 1
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ_pos
  have hdt2_cube : ContOnCube (fun t u φ => dtU (unitRadiusEmbed t u φ) ^ 2) :=
    (ContOnCube.embed hdt_c1.continuousOn).pow 2
  have hLW2_cube : ContOnCube (fun t u φ => LW (unitRadiusEmbed t u φ) ^ 2) :=
    (ContOnCube.embed hLW_c0).pow 2
  have hlb_int :
      κ * w1L2Sq dtU ≤
        ∫ s in (-1 : ℝ)..1, sphereAvg (fun t u φ =>
          (2 * c - t) * dtU (unitRadiusEmbed t u φ) ^ 2) s := by
    unfold w1L2Sq
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle
      ((intervalIntegrable_of_continuousOn_Icc hle hdt2_cube.continuousOn_sphereAvg).const_mul κ)
      (intervalIntegrable_of_continuousOn_Icc hle hdamp_cube.continuousOn_sphereAvg) ?_
    intro s hs
    rw [← sphereAvg_s_mul (fun _ => κ)]
    exact ((ContOnCube.const κ).mul hdt2_cube).sphereAvg_mono hdamp_cube hs fun _ _ _ _ =>
      mul_le_mul_of_nonneg_right (by dsimp [κ]; linarith [hs.2]) (sq_nonneg _)
  have hub_int :
      (∫ s in (-1 : ℝ)..1, sphereAvg (fun t u φ =>
        LW (unitRadiusEmbed t u φ) * dtU (unitRadiusEmbed t u φ)) s) ≤
      (κ / 2) * w1L2Sq dtU + (1 / (2 * κ)) * w1L2Sq LW := by
    unfold w1L2Sq
    have hi_dt := (intervalIntegrable_of_continuousOn_Icc hle
      hdt2_cube.continuousOn_sphereAvg).const_mul (κ / 2)
    have hi_lw := (intervalIntegrable_of_continuousOn_Icc hle
      hLW2_cube.continuousOn_sphereAvg).const_mul (1 / (2 * κ))
    rw [← intervalIntegral.integral_const_mul (κ / 2),
      ← intervalIntegral.integral_const_mul (1 / (2 * κ)),
      ← intervalIntegral.integral_add hi_dt hi_lw]
    refine intervalIntegral.integral_mono_on hle
      (intervalIntegrable_of_continuousOn_Icc hle hLW_dt_cube.continuousOn_sphereAvg)
      (hi_dt.add hi_lw) ?_
    intro s hs
    rw [← sphereAvg_s_mul (fun _ => κ / 2), ← sphereAvg_s_mul (fun _ => 1 / (2 * κ)),
      ← ((ContOnCube.const (κ / 2)).mul hdt2_cube).sphereAvg_add
        ((ContOnCube.const (1 / (2 * κ))).mul hLW2_cube) hs]
    refine hLW_dt_cube.sphereAvg_mono
      (((ContOnCube.const (κ / 2)).mul hdt2_cube).add
        ((ContOnCube.const (1 / (2 * κ))).mul hLW2_cube)) hs ?_
    intro u _ φ _
    have hsq : 0 ≤ (κ * dtU (unitRadiusEmbed s u φ) - LW (unitRadiusEmbed s u φ)) ^ 2 :=
      sq_nonneg _
    have hdiv : ((κ * dtU (unitRadiusEmbed s u φ) - LW (unitRadiusEmbed s u φ)) ^ 2) / (2 * κ) =
        (κ / 2) * dtU (unitRadiusEmbed s u φ) ^ 2 +
          (1 / (2 * κ)) * LW (unitRadiusEmbed s u φ) ^ 2 -
          LW (unitRadiusEmbed s u φ) * dtU (unitRadiusEmbed s u φ) := by
      field_simp [hκ_ne]
      ring
    have hnn : 0 ≤ ((κ * dtU (unitRadiusEmbed s u φ) - LW (unitRadiusEmbed s u φ)) ^ 2) / (2 * κ) :=
      div_nonneg hsq (by positivity)
    linarith
  rw [henergy_eq] at hlb_int
  have hhalf : (κ / 2) * w1L2Sq dtU ≤ (1 / (2 * κ)) * w1L2Sq LW := by linarith
  have hmul : (2 / κ) * ((κ / 2) * w1L2Sq dtU) ≤ (2 / κ) * ((1 / (2 * κ)) * w1L2Sq LW) :=
    mul_le_mul_of_nonneg_left hhalf (by positivity)
  have hl : (2 / κ) * ((κ / 2) * w1L2Sq dtU) = w1L2Sq dtU := by
    field_simp [hκ_ne]
  have hr : (2 / κ) * ((1 / (2 * κ)) * w1L2Sq LW) = (1 / κ ^ 2) * w1L2Sq LW := by
    field_simp [hκ_ne]
  rw [hl, hr] at hmul
  exact hmul

end

end TruthMines.SelfSimilarVacuumTwist
