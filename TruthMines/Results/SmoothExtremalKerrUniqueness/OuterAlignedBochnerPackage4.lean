module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.OuterAlignedAsymptotics4

/-!
# Complete Outer `SO(3)`-Aligned Bochner Chart Package (`OuterAlignedBochnerData4`)

Combines `OuterAlignedBochnerChart4` and `OuterAlignedAsymptotics4` into the self-contained outer
asymptotic interface `OuterAlignedBochnerData4` (`exists_outer_aligned_bochner_data4`), providing:
- Smooth `S¹`-equivariant diffeomorphism `Φ_align : exteriorBall3 R_out ≃ Q_out ⊆ S.Q_end`
  covering the entire outer region of `S.toExterior.Q`,
- Exact two-ray outer symmetry axis `{w ∈ exteriorBall3 R_out | w 0 = 0 ∧ w 1 = 0}`,
- Uniform `ρ_w`-factored (`ρ_w = cylRadius3 w`, `r_w = euclidNorm3 w`) asymptotic expansions for
  `g(T, T)`, `g(T, Z)`, `X = g(Z, Z)`, `W² = orbitAreaInvariant4 T Z g`, `d(W²)`,
  `weylConjugateOneForm4`, and `twistOneForm4`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Set
open scoped ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

/-- Complete outer `SO(3)`-aligned Bochner chart and `ρ_w`-factored asymptotic data on `Q_out`. -/
structure OuterAlignedBochnerData4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) where
  R_out : ℝ
  R_out_ge_one : (1 : ℝ) ≤ R_out
  C_out : ℝ
  C_out_pos : 0 < C_out
  ε_z : ℝ
  ε_z_cases : ε_z = 1 ∨ ε_z = -1
  Q_out : Set Vec3
  Q_out_open : IsOpen Q_out
  Q_out_sub_Q_end : Q_out ⊆ S.Q_end
  Φ_align : Vec3 → Vec3
  Φ_align_inv : Vec3 → Vec3
  Φ_align_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_align (exteriorBall3 R_out)
  Φ_align_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_align_inv Q_out
  Φ_align_maps : MapsTo Φ_align (exteriorBall3 R_out) Q_out
  Φ_align_inv_maps : MapsTo Φ_align_inv Q_out (exteriorBall3 R_out)
  Φ_align_left_inv : ∀ w ∈ exteriorBall3 R_out, Φ_align_inv (Φ_align w) = w
  Φ_align_right_inv : ∀ q ∈ Q_out, Φ_align (Φ_align_inv q) = q
  covers_outer :
    ∀ B > R_out, ∃ R_B > (1 : ℝ),
      ∀ q ∈ S.toExterior.Q, R_B < euclidNorm3 (S.toExterior.Ψ₃_inv q) →
        q ∈ Q_out ∧ B < euclidNorm3 (Φ_align_inv q)
  equivariant :
    ∀ (α : ℝ), ∀ w ∈ exteriorBall3 R_out,
      exteriorSpatialFlow3 S A α (Φ_align w) = Φ_align ((rotMat3 α).mulVec w)
  equivariant_inv :
    ∀ (α : ℝ), ∀ q ∈ Q_out,
      Φ_align_inv (exteriorSpatialFlow3 S A α q) = (rotMat3 α).mulVec (Φ_align_inv q)
  axis_iff :
    ∀ w ∈ exteriorBall3 R_out,
      A.Z (spacetimePoint4 0 (Φ_align w)) = 0 ↔ w 0 = 0 ∧ w 1 = 0
  stationary_norm_bound :
    ∀ w ∈ exteriorBall3 R_out,
      |killingNorm4 stationaryVec4 S.toExterior.g (spacetimePoint4 0 (Φ_align w)) - (-1)| ≤
        C_out / euclidNorm3 w
  mixed_gram_bound :
    ∀ w ∈ exteriorBall3 R_out,
      |bilinForm4 (S.toExterior.g (spacetimePoint4 0 (Φ_align w)))
        (stationaryVec4 (spacetimePoint4 0 (Φ_align w)))
        (A.Z (spacetimePoint4 0 (Φ_align w)))| ≤
        (C_out / (euclidNorm3 w) ^ 2) * cylRadius3 w
  axial_norm_bound :
    ∀ w ∈ exteriorBall3 R_out,
      |killingNorm4 A.Z S.toExterior.g (spacetimePoint4 0 (Φ_align w)) - (cylRadius3 w) ^ 2| ≤
        (C_out / euclidNorm3 w) * (cylRadius3 w) ^ 2
  orbit_area_bound :
    ∀ w ∈ exteriorBall3 R_out,
      |orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 (Φ_align w)) -
        (cylRadius3 w) ^ 2| ≤
        (C_out / euclidNorm3 w) * (cylRadius3 w) ^ 2
  orbit_area_fderiv_bound :
    ∀ w ∈ exteriorBall3 R_out, ∀ a : Fin 3,
      |fderiv ℝ (fun u => orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g
        (spacetimePoint4 0 (Φ_align u))) w (basisVec3 a) -
        2 * (![w 0, w 1, 0] a)| ≤
        (C_out / euclidNorm3 w) * cylRadius3 w
  weyl_conjugate_pullback_bound :
    ∀ w ∈ exteriorBall3 R_out, 0 < cylRadius3 w → ∀ a : Fin 3,
      |ε_z * (∑ i : Fin 3,
        (fderiv ℝ Φ_align w (basisVec3 a)) i *
          weylConjugateOneForm4 S.toExterior.g stationaryVec4 A.Z
            (spacetimePoint4 0 (Φ_align w)) i.succ) -
        (if a = 2 then 1 else 0)| ≤
        C_out / euclidNorm3 w
  twist_pullback_bound :
    ∀ w ∈ exteriorBall3 R_out, ∀ a : Fin 3,
      |∑ i : Fin 3,
        (fderiv ℝ Φ_align w (basisVec3 a)) i *
          twistOneForm4 S.toExterior.g A.Z (spacetimePoint4 0 (Φ_align w)) i.succ| ≤
        (C_out / (euclidNorm3 w) ^ 2) * cylRadius3 w

private lemma abs_sub_le_of_deriv_le_on_Icc_pkg
    {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hbnd : ∀ t ∈ Icc a b, |f' t| ≤ g' t) :
    |f b - f a| ≤ g b - g a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (fun t => f t - g t)
      (fun t => f' t - g' t) hlt
      (fun t ht => ((hf t ht).sub (hg t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).sub
        (hg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (fun t => f t + g t)
      (fun t => f' t + g' t) hlt
      (fun t ht => ((hf t ht).add (hg t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).add
        (hg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
    have hb₁ := (abs_le.mp (hbnd c₁ ⟨le_of_lt hc₁_mem.1, le_of_lt hc₁_mem.2⟩)).2
    have hb₂ := (abs_le.mp (hbnd c₂ ⟨le_of_lt hc₂_mem.1, le_of_lt hc₂_mem.2⟩)).1
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hle₁ : (f b - g b) - (f a - g a) ≤ 0 := by
      have hdiv : ((f b - g b) - (f a - g a)) / (b - a) ≤ 0 := by linarith
      exact ((div_nonpos_iff.mp hdiv).resolve_left fun h => absurd h.2 (not_le_of_gt hba)).1
    have hge₂ : 0 ≤ (f b + g b) - (f a + g a) := by
      have hdiv : 0 ≤ ((f b + g b) - (f a + g a)) / (b - a) := by linarith
      exact ((div_nonneg_iff.mp hdiv).resolve_right fun h => absurd h.2 (not_le_of_gt hba)).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Extend `[0, 2π]` spatial-orbit lower bound `(1/2) ‖y‖ ≤ ‖endSpatialFlow3 S A θ y‖` to all
`α : ℝ` by `2π`-periodicity. -/
private lemma endSpatialFlow3_norm_lower_all_real
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {y : Vec3} (hy_end : y ∈ exteriorBall3 S.R_end)
    (hstay : ∀ θ : ℝ, exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end)
    (hlo_Icc : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (1 / 2 : ℝ) * euclidNorm3 y ≤ euclidNorm3 (endSpatialFlow3 S A θ y))
    (α : ℝ) :
    (1 / 2 : ℝ) * euclidNorm3 y ≤ euclidNorm3 (endSpatialFlow3 S A α y) := by
  have htwo_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hadd_per : ∀ (θ : ℝ) (n : ℕ),
      endSpatialFlow3 S A (θ + (n : ℝ) * (2 * Real.pi)) y = endSpatialFlow3 S A θ y := by
    intro θ n
    induction n with
    | zero => simp
    | succ n ih =>
        have h1 : θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            2 * Real.pi + (θ + (n : ℝ) * (2 * Real.pi)) := by push_cast; ring
        rw [h1, endSpatialFlow3_add S A (2 * Real.pi) _ hy_end (hstay _), ih]
        have hy' : endSpatialFlow3 S A θ y ∈ exteriorBall3 S.R_end :=
          S.Φ_end_inv_maps (hstay θ)
        exact endSpatialFlow3_period S A hy'
  have hadd_int : ∀ (θ : ℝ) (k : ℤ),
      endSpatialFlow3 S A (θ + (k : ℝ) * (2 * Real.pi)) y = endSpatialFlow3 S A θ y := by
    intro θ k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hadd_per θ n
    · have h := hadd_per (θ - (n : ℝ) * (2 * Real.pi)) n
      have harg : θ - (n : ℝ) * (2 * Real.pi) + (n : ℝ) * (2 * Real.pi) = θ := by ring
      have hneg : θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
          θ - (n : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [harg] at h
      rw [hneg]
      exact h.symm
  let k : ℤ := Int.floor (α / (2 * Real.pi))
  let θ₀ : ℝ := α - (k : ℝ) * (2 * Real.pi)
  have hα_eq : α = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
  have hθ₀_Icc : θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have hle : (k : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le (α / (2 * Real.pi))
    have hlt : α / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one (α / (2 * Real.pi))
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ α := (le_div_iff₀ htwo_pi_pos).mp hle
    have h2 : α < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ htwo_pi_pos).mp hlt
    exact ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
  rw [hα_eq, hadd_int θ₀ k]
  exact hlo_Icc θ₀ hθ₀_Icc

/-- Elementary `3`-product perturbation bound:
`|a₁ b₁ c₁ - a₂ b₂ c₂| ≤ |a₁ - a₂| |b₁| |c₁| + |a₂| |b₁ - b₂| |c₁| + |a₂| |b₂| |c₁ - c₂|`. -/
private lemma abs_mul3_sub_le (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    |a₁ * b₁ * c₁ - a₂ * b₂ * c₂| ≤
      |a₁ - a₂| * |b₁| * |c₁| + |a₂| * |b₁ - b₂| * |c₁| + |a₂| * |b₂| * |c₁ - c₂| := by
  have h : a₁ * b₁ * c₁ - a₂ * b₂ * c₂ =
      ((a₁ - a₂) * b₁ * c₁ + a₂ * (b₁ - b₂) * c₁) + a₂ * b₂ * (c₁ - c₂) := by ring
  rw [h]
  calc |((a₁ - a₂) * b₁ * c₁ + a₂ * (b₁ - b₂) * c₁) + a₂ * b₂ * (c₁ - c₂)|
      ≤ |(a₁ - a₂) * b₁ * c₁ + a₂ * (b₁ - b₂) * c₁| + |a₂ * b₂ * (c₁ - c₂)| := abs_add_le _ _
    _ ≤ (|(a₁ - a₂) * b₁ * c₁| + |a₂ * (b₁ - b₂) * c₁|) + |a₂ * b₂ * (c₁ - c₂)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ = |a₁ - a₂| * |b₁| * |c₁| + |a₂| * |b₁ - b₂| * |c₁| + |a₂| * |b₂| * |c₁ - c₂| := by
        simp only [abs_mul]

/-- Orthogonal matrix entries have absolute value `≤ 1`. -/
private lemma coord_abs_le_euclidNorm3 (u : Vec3) (i : Fin 3) :
    |u i| ≤ euclidNorm3 u := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))

private lemma abs_leviCivita4_le_one (a b c d : Fin 4) : |leviCivita4 a b c d| ≤ 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> (unfold leviCivita4; norm_num)

private lemma leviCivita4_succ_eq_zero (p' m' c' d' : Fin 3) :
    leviCivita4 p'.succ m'.succ c'.succ d'.succ = 0 := by
  fin_cases p' <;> fin_cases m' <;> fin_cases c' <;> fin_cases d' <;> (unfold leviCivita4; norm_num)

private lemma mem_exteriorBall3_of_gt {R : ℝ} (hR : 0 ≤ R) {u : Vec3}
    (h : R < euclidNorm3 u) : u ∈ exteriorBall3 R := by
  change R ^ 2 < euclidNormSq3 u
  have hsq : (euclidNorm3 u) ^ 2 = euclidNormSq3 u := sq_euclidNorm3 u
  nlinarith

private def sp0CLM : Vec3 →L[ℝ] Vec4 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := spacetimePoint4 0
       map_add' := fun u v => by
         ext μ; refine Fin.cases ?_ ?_ μ <;> simp [spacetimePoint4]
       map_smul' := fun c u => by
         ext μ; refine Fin.cases ?_ ?_ μ <;> simp [spacetimePoint4] } : Vec3 →ₗ[ℝ] Vec4)

private lemma sp0CLM_eq_sum (v : Vec3) :
    sp0CLM v = ∑ k : Fin 3, (v k) • basisVec4 k.succ := by
  ext μ; refine Fin.cases ?_ ?_ μ
  · simp [sp0CLM, spacetimePoint4, Finset.sum_apply, basisVec4_apply, Fin.succ_ne_zero, eq_comm]
  · intro m; simp [sp0CLM, spacetimePoint4, Finset.sum_apply, basisVec4_apply]

private lemma stationaryFlow4_eq_add_smul_pkg (s : ℝ) (x : Vec4) :
    stationaryFlow4 s x = x + s • basisVec4 0 := by
  ext μ; refine Fin.cases ?_ ?_ μ
  · simp [stationaryFlow4, spacetimePoint4, basisVec4_apply]
  · intro i
    simp [stationaryFlow4, spacetimePoint4, spatialProj4, basisVec4_apply, Fin.succ_ne_zero]

private lemma pderiv4_zero_of_stationaryFlow4_eq
    {F : Vec4 → ℝ} {x : Vec4} (hF : DifferentiableAt ℝ F x)
    (hstat : ∀ s : ℝ, F (stationaryFlow4 s x) = F x) :
    pderiv4 0 F x = 0 := by
  have hflow_hd : HasDerivAt (fun s : ℝ => stationaryFlow4 s x) (basisVec4 0) 0 := by
    have hfn : (fun s : ℝ => stationaryFlow4 s x) = fun s : ℝ => x + s • basisVec4 0 :=
      funext fun s => stationaryFlow4_eq_add_smul_pkg s x
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add x
  have hFlow0 : stationaryFlow4 0 x = x := by
    rw [stationaryFlow4_eq_add_smul_pkg]; simp
  have hF' : DifferentiableAt ℝ F (stationaryFlow4 0 x) := hFlow0.symm ▸ hF
  have hcomp : HasDerivAt (fun s : ℝ => F (stationaryFlow4 s x)) (pderiv4 0 F x) 0 := by
    simpa [Function.comp_def, pderiv4, hFlow0] using hF'.hasFDerivAt.comp_hasDerivAt 0 hflow_hd
  have hconst : HasDerivAt (fun s : ℝ => F (stationaryFlow4 s x)) 0 0 := by
    have heq : (fun s : ℝ => F (stationaryFlow4 s x)) = fun _ : ℝ => F x := funext hstat
    rw [heq]; exact hasDerivAt_const 0 (F x)
  exact hcomp.unique hconst

private lemma abs_entry_le_one_of_transpose_mul_self_eq_one3
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (i j : Fin 3) :
    |R i j| ≤ 1 := by
  have h1 := congr_fun (congr_fun hR j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at h1
  have hle : R i j * R i j ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (R k j)) (Finset.mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.mpr hle


/-- Continuous linear map `v ↦ M.mulVec v` on `Vec3`. -/
private def matMulVecCLM3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := M.mulVec
       map_add' := fun u v => Matrix.mulVec_add M u v
       map_smul' := fun c u => Matrix.mulVec_smul M c u } : Vec3 →ₗ[ℝ] Vec3)

@[simp]
private lemma matMulVecCLM3_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Vec3) :
    matMulVecCLM3 M v = M.mulVec v := rfl

private lemma neg_skewGen3_mulVec_rotGenVec3 (w : Vec3) :
    -(skewGen3.mulVec (rotGenVec3 w)) = ![w 0, w 1, 0] := by
  ext m
  fin_cases m <;>
    simp [skewGen3, rotGenVec3]

private structure AlignedSetup4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) where
  Ω_inf : Matrix (Fin 3) (Fin 3) ℝ
  R_align : Matrix (Fin 3) (Fin 3) ℝ
  C_lim : ℝ
  C_D : ℝ
  K_max : ℝ
  C_pre : ℝ
  R_inj : ℝ
  R_out₀ : ℝ
  R_final : ℝ
  ε_z : ℝ
  σ_end : ℝ
  Q_final : Set Vec3
  Ψ_align_inv : Vec3 → Vec3
  Φ_align : Vec3 → Vec3
  Φ_align_inv : Vec3 → Vec3
  hClim_pos : 0 < C_lim
  hCD_pos : 0 < C_D
  hCpre_pos : 0 < C_pre
  hRf_ge1 : (1 : ℝ) ≤ R_final
  hRf_pos : 0 < R_final
  hK1 : (1 : ℝ) ≤ K_max
  hK_af : S.C_af ≤ K_max
  hK_lim : C_lim ≤ K_max
  hK_CD : C_D ≤ K_max
  hK2 : K_max ≤ K_max ^ 2
  hK2_le_Cpre : 50000000 * K_max ^ 2 ≤ C_pre
  hCpre_gt_CD : 18 * C_D ≤ C_pre
  hskew : Ω_inf.transpose = -Ω_inf
  hRRt : R_align * R_align.transpose = 1
  hRtR : R_align.transpose * R_align = 1
  hRt_orth : (R_align.transpose).transpose * R_align.transpose = 1
  hΩ_conj : R_align * Ω_inf * R_align.transpose = skewGen3
  hΩ_entry_le1 : ∀ i k : Fin 3, |Ω_inf i k| ≤ 1
  hnorm_Rt : ∀ v : Vec3, euclidNorm3 (R_align.transpose.mulVec v) = euclidNorm3 v
  hR_det_cases : R_align.det = 1 ∨ R_align.det = -1
  hε_z_def : ε_z = σ_end * R_align.det
  hε_z_cases : ε_z = 1 ∨ ε_z = -1
  hσ_end_eq : ∀ y ∈ exteriorBall3 S.R_end,
    (jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) (spacetimePoint4 0 y)).det /
      |(jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) (spacetimePoint4 0 y)).det| = σ_end
  hRf_sub_out₀ : exteriorBall3 R_final ⊆ exteriorBall3 R_out₀
  hinj_sub_end : exteriorBall3 R_inj ⊆ exteriorBall3 S.R_end
  hRf_max_R₀ : 3 * asymptoticKillingRadius S + 2 ≤ R_final
  hRf_max_Caf : 4000 * S.C_af + 20 ≤ R_final
  hRf_max_Cpre : 4 * C_pre + 20 ≤ R_final
  hΨ_align_inv_cd_out₀ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_align_inv (exteriorBall3 R_out₀)
  hΨ_align_inv_maps_out₀ : MapsTo Ψ_align_inv (exteriorBall3 R_out₀) (exteriorBall3 R_inj)
  hy_lo_out₀ : ∀ w ∈ exteriorBall3 R_out₀, (2 / 3 : ℝ) * euclidNorm3 w ≤ euclidNorm3 (Ψ_align_inv w)
  hΦ_align_def : ∀ w, Φ_align w = S.Φ_end (Ψ_align_inv w)
  hQf_open : IsOpen Q_final
  hQf_sub_Qend : Q_final ⊆ S.Q_end
  hΦ_align_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_align (exteriorBall3 R_final)
  hΦ_align_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_align_inv Q_final
  hΦ_align_maps : MapsTo Φ_align (exteriorBall3 R_final) Q_final
  hΦ_align_inv_maps : MapsTo Φ_align_inv Q_final (exteriorBall3 R_final)
  hΦ_align_left : ∀ w ∈ exteriorBall3 R_final, Φ_align_inv (Φ_align w) = w
  hΦ_align_right : ∀ q ∈ Q_final, Φ_align (Φ_align_inv q) = q
  hcovers_outer : ∀ B > R_final, ∃ R_B > (1 : ℝ),
    ∀ q ∈ S.toExterior.Q, R_B < euclidNorm3 (S.toExterior.Ψ₃_inv q) →
      q ∈ Q_final ∧ B < euclidNorm3 (Φ_align_inv q)
  hequiv_Φ : ∀ (α : ℝ), ∀ w ∈ exteriorBall3 R_final,
    exteriorSpatialFlow3 S A α (Φ_align w) = Φ_align ((rotMat3 α).mulVec w)
  hequiv_Φ_inv : ∀ (α : ℝ), ∀ q ∈ Q_final,
    Φ_align_inv (exteriorSpatialFlow3 S A α q) = (rotMat3 α).mulVec (Φ_align_inv q)
  haxis_iff : ∀ w ∈ exteriorBall3 R_final,
    A.Z (spacetimePoint4 0 (Φ_align w)) = 0 ↔ w 0 = 0 ∧ w 1 = 0
  hfderiv_Ψ_align_inv : ∀ w ∈ exteriorBall3 R_out₀, ∀ v : Vec3,
    euclidNorm3 (fderiv ℝ Ψ_align_inv w v - R_align.transpose.mulVec v) ≤
      (3 * C_D / euclidNorm3 w) * euclidNorm3 v
  hfderiv_Ψ_align_inv_le2 : ∀ w ∈ exteriorBall3 R_out₀,
    6 * C_D ≤ euclidNorm3 w → ∀ v : Vec3,
    euclidNorm3 (fderiv ℝ Ψ_align_inv w v) ≤ 2 * euclidNorm3 v
  hZ_end_spatial_eq : ∀ w ∈ exteriorBall3 R_final,
    (fun i : Fin 3 => endKillingVec4 S A (spacetimePoint4 0 (Ψ_align_inv w)) i.succ) =
      fderiv ℝ Ψ_align_inv w (rotGenVec3 w)
  hZ_end_zero_bound : ∀ w ∈ exteriorBall3 R_final,
    |endKillingVec4 S A (spacetimePoint4 0 (Ψ_align_inv w)) 0| ≤
      (54 * C_lim / (euclidNorm3 w) ^ 2) * cylRadius3 w
  hΩ_deriv : ∀ x_end : Vec4,
    asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
    ∀ i k : Fin 3,
      |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| ≤
        C_lim / euclidNorm3 (spatialProj4 x_end)
  hZ0_deriv : ∀ x_end : Vec4,
    asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
    ∀ k : Fin 3,
      |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end| ≤
        C_lim / (euclidNorm3 (spatialProj4 x_end)) ^ 2

private lemma exists_aligned_setup4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    Nonempty (AlignedSetup4 S A) := by
  -- 1. Extract `Ω_inf`, `C_lim`, unit rotation frequency `skewFreq3 Ω_inf = 1`, and `R_align`:
  obtain ⟨Ω_inf, C_lim, hClim_pos, hskew, hso3⟩ := endKillingVec4_asymptotic_so3_limit S A
  have hΩ_deriv : ∀ x_end : Vec4,
      asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
      ∀ i k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| ≤
          C_lim / euclidNorm3 (spatialProj4 x_end) :=
    fun x hr => (hso3 x hr).1
  have hΩ_lin : ∀ x_end : Vec4,
      asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
      ∀ i : Fin 3,
        |endKillingVec4 S A x_end i.succ - (Ω_inf.mulVec (spatialProj4 x_end)) i| ≤
          C_lim * (1 + Real.log (euclidNorm3 (spatialProj4 x_end))) :=
    fun x hr => (hso3 x hr).2.1
  have hZ0_deriv : ∀ x_end : Vec4,
      asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
      ∀ k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end| ≤
          C_lim / (euclidNorm3 (spatialProj4 x_end)) ^ 2 :=
    fun x hr => (hso3 x hr).2.2.1
  have hZ0_val : ∀ x_end : Vec4,
      asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
      |endKillingVec4 S A x_end 0| ≤ C_lim / euclidNorm3 (spatialProj4 x_end) :=
    fun x hr => (hso3 x hr).2.2.2
  have hfreq1 : skewFreq3 Ω_inf = 1 :=
    asymptotic_skew_freq_eq_one S A Ω_inf C_lim hClim_pos hskew hΩ_deriv hΩ_lin
  have hper_Ω : expMatFin Ω_inf (2 * Real.pi) = 1 :=
    expMatFin_asymptotic_period_eq_one S A Ω_inf C_lim hClim_pos hskew hΩ_lin
  obtain ⟨R_align, hRRt, hRtR, hΩ_conj, hrot_conj⟩ := exists_so3_align_of_skew3 Ω_inf hskew
  rw [hfreq1, one_smul] at hΩ_conj
  have hrot_conj1 : ∀ θ : ℝ, R_align * expMatFin Ω_inf θ * R_align.transpose = rotMat3 θ := by
    intro θ; simpa [hfreq1] using hrot_conj θ
  have hΩ_entry_le1 : ∀ i k : Fin 3, |Ω_inf i k| ≤ 1 := by
    have hsq1 : (Ω_inf 0 1) ^ 2 + (Ω_inf 0 2) ^ 2 + (Ω_inf 1 2) ^ 2 = 1 := by
      have h1 : skewFreq3 Ω_inf ^ 2 = 1 := by rw [hfreq1]; norm_num
      unfold skewFreq3 at h1
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hsk_entry : ∀ i k : Fin 3, Ω_inf k i = -Ω_inf i k := fun i k => by
      have := congr_fun (congr_fun hskew i) k; simpa [Matrix.transpose_apply] using this
    have hsum_all : (∑ a : Fin 3, ∑ b : Fin 3, (Ω_inf a b) ^ 2) = 2 := by
      simp only [Fin.sum_univ_three]
      have h0 : Ω_inf 0 0 = 0 := by linarith [hsk_entry 0 0]
      have h1 : Ω_inf 1 1 = 0 := by linarith [hsk_entry 1 1]
      have h2 : Ω_inf 2 2 = 0 := by linarith [hsk_entry 2 2]
      rw [h0, h1, h2, hsk_entry 0 1, hsk_entry 0 2, hsk_entry 1 2]
      linarith [hsq1]
    intro i k
    have h2sq : 2 * (Ω_inf i k) ^ 2 ≤ 2 := by
      conv_rhs => rw [← hsum_all]
      by_cases hik : i = k
      · subst hik; have h0 := hsk_entry i i; nlinarith [Finset.sum_nonneg fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
          Finset.sum_nonneg fun b (_ : b ∈ (Finset.univ : Finset (Fin 3))) => sq_nonneg (Ω_inf a b)]
      · have hpair : (Ω_inf i k) ^ 2 + (Ω_inf k i) ^ 2 = 2 * (Ω_inf i k) ^ 2 := by
          rw [hsk_entry i k]; ring
        rw [← hpair]
        have hsub : ({(i, k), (k, i)} : Finset (Fin 3 × Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
        have hne_pair : (i, k) ≠ (k, i) := fun h => hik (Prod.mk.inj h).1
        have hsum_prod : (∑ p : Fin 3 × Fin 3, (Ω_inf p.1 p.2) ^ 2) =
            ∑ a : Fin 3, ∑ b : Fin 3, (Ω_inf a b) ^ 2 := Fintype.sum_prod_type _
        rw [← hsum_prod]
        calc (Ω_inf i k) ^ 2 + (Ω_inf k i) ^ 2
            = ∑ p ∈ ({(i, k), (k, i)} : Finset (Fin 3 × Fin 3)), (Ω_inf p.1 p.2) ^ 2 := by
              rw [Finset.sum_pair hne_pair]
          _ ≤ ∑ p : Fin 3 × Fin 3, (Ω_inf p.1 p.2) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  -- 2. Extract `Ψ_inf_inv` on `exteriorBall3 R_out₀` from `asymptoticBochnerMap3_global_inverse`:
  obtain ⟨R_traj, C_traj, hRtraj_gt, hCtraj_pos, htraj⟩ :=
    endSpatialFlow3_trajectory_approx S A Ω_inf C_lim hClim_pos hskew hΩ_lin
  have hR₀_ge1 : (1 : ℝ) ≤ asymptoticKillingRadius S := asymptoticKillingRadius_ge_one S
  have hR₀_gt_end : S.R_end < asymptoticKillingRadius S := asymptoticKillingRadius_gt_R_end S
  have hRtraj_gt_end : S.R_end < R_traj := lt_trans hR₀_gt_end hRtraj_gt
  obtain ⟨hRD_gt_traj, hCD_pos, hfderiv_id⟩ :=
    fderiv_asymptoticBochnerMap3_sub_id_bound S A Ω_inf C_lim hClim_pos hskew hΩ_deriv
      hRtraj_gt (fun y hy θ => (htraj y hy).1 θ)
      (fun y hy θ hθ => ((htraj y hy).2 θ hθ).1)
  set R_D : ℝ := max (R_traj + 1) (648 * Real.pi * C_lim + 2)
  set C_D : ℝ := 648 * Real.pi * C_lim + 1
  have hRD_gt_end : S.R_end < R_D := lt_trans hRtraj_gt_end hRD_gt_traj
  have hRD_ge1 : (1 : ℝ) ≤ R_D :=
    le_trans hR₀_ge1 (le_of_lt (lt_trans hRtraj_gt hRD_gt_traj))
  have hRD_sub_traj : exteriorBall3 R_D ⊆ exteriorBall3 R_traj :=
    exteriorBall3_mono (le_trans zero_le_one (le_trans hR₀_ge1 (le_of_lt hRtraj_gt)))
      (le_of_lt hRD_gt_traj)
  have hsub_id_RD : ∀ y ∈ exteriorBall3 R_D,
      euclidNorm3 (asymptoticBochnerMap3 S A Ω_inf y - y) ≤
        3 * C_traj * (1 + Real.log (euclidNorm3 y)) :=
    asymptoticBochnerMap3_sub_id_bound S A Ω_inf hskew hRD_gt_end hCtraj_pos
      (fun y hy θ => ((htraj y (hRD_sub_traj hy)).1 θ).1)
      (fun y hy θ hθ => ((htraj y (hRD_sub_traj hy)).2 θ hθ).2.2)
  obtain ⟨Ψ_inf_inv, hRb_gt_RD, hRinj_gt_Rb, hRout₀_gt_Rinj, _, hinv_cd, hinv_maps,
      hinv_spec, hleft_inv, hinv_fderiv⟩ :=
    asymptoticBochnerMap3_global_inverse S A Ω_inf hRD_gt_end hRD_ge1 hCtraj_pos hCD_pos
      (fun y hy θ => ((htraj y (hRD_sub_traj hy)).1 θ).1) hsub_id_RD hfderiv_id
  set R_base : ℝ := max (R_D + 1) (max (18 * C_D + 2) ((72 * C_traj + 2) ^ 2))
  set R_inj : ℝ := 2 * R_base
  set R_out₀ : ℝ := 2 * R_inj
  set Ψ_inf : Vec3 → Vec3 := asymptoticBochnerMap3 S A Ω_inf
  have hRb_pos : 0 < R_base := lt_of_lt_of_le zero_lt_one (le_trans hRD_ge1 (le_of_lt hRb_gt_RD))
  have hRinj_pos : 0 < R_inj := lt_trans hRb_pos hRinj_gt_Rb
  have hRout₀_pos : 0 < R_out₀ := lt_trans hRinj_pos hRout₀_gt_Rinj
  have hRinj_gt_end : S.R_end < R_inj := lt_trans hRD_gt_end (lt_trans hRb_gt_RD hRinj_gt_Rb)
  have hinj_sub_RD : exteriorBall3 R_inj ⊆ exteriorBall3 R_D :=
    exteriorBall3_mono (le_trans zero_le_one hRD_ge1)
      (le_of_lt (lt_trans hRb_gt_RD hRinj_gt_Rb))
  have hinj_sub_end : exteriorBall3 R_inj ⊆ exteriorBall3 S.R_end :=
    exteriorBall3_mono (le_of_lt S.R_end_pos) (le_of_lt hRinj_gt_end)
  -- 3. Define aligned outer Bochner maps and large outer radius `R_final`:
  let Ψ_align : Vec3 → Vec3 := fun y => R_align.mulVec (Ψ_inf y)
  let Ψ_align_inv : Vec3 → Vec3 := fun w => Ψ_inf_inv (R_align.transpose.mulVec w)
  let Φ_align : Vec3 → Vec3 := fun w => S.Φ_end (Ψ_align_inv w)
  let Φ_align_inv : Vec3 → Vec3 := fun q => Ψ_align (S.Φ_end_inv q)
  have hRt_orth : (R_align.transpose).transpose * R_align.transpose = 1 := by
    rwa [Matrix.transpose_transpose]
  have hnorm_R : ∀ v : Vec3, euclidNorm3 (R_align.mulVec v) = euclidNorm3 v :=
    euclidNorm3_mulVec_of_transpose_mul_self_eq_one R_align hRtR
  have hnorm_Rt : ∀ v : Vec3, euclidNorm3 (R_align.transpose.mulVec v) = euclidNorm3 v :=
    euclidNorm3_mulVec_of_transpose_mul_self_eq_one R_align.transpose hRt_orth
  have hmem_R : ∀ {R : ℝ} {v : Vec3}, v ∈ exteriorBall3 R ↔ R_align.mulVec v ∈ exteriorBall3 R := by
    intro R v
    change R ^ 2 < euclidNormSq3 v ↔ R ^ 2 < euclidNormSq3 (R_align.mulVec v)
    rw [euclidNormSq3_mulVec_of_transpose_mul_self_eq_one R_align hRtR]
  have hmem_Rt : ∀ {R : ℝ} {v : Vec3},
      v ∈ exteriorBall3 R ↔ R_align.transpose.mulVec v ∈ exteriorBall3 R := by
    intro R v
    change R ^ 2 < euclidNormSq3 v ↔ R ^ 2 < euclidNormSq3 (R_align.transpose.mulVec v)
    rw [euclidNormSq3_mulVec_of_transpose_mul_self_eq_one R_align.transpose hRt_orth]
  let C_pre : ℝ := 50000000 * (S.C_af + 1) ^ 2 * (C_lim + 1) ^ 3 * (C_D + 1) ^ 2
  have hCpre_pos : 0 < C_pre := by
    dsimp [C_pre]; positivity [S.C_af_pos, hClim_pos, hCD_pos]
  let R_final : ℝ :=
    max (2 * R_out₀ + 2)
      (max (3 * asymptoticKillingRadius S + 2)
        (max (4000 * S.C_af + 20) (4 * C_pre + 20)))
  have hRf_gt_2out₀ : 2 * R_out₀ < R_final :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRf_gt_out₀ : R_out₀ < R_final := by linarith
  have hRf_ge1 : (1 : ℝ) ≤ R_final := by
    have : (1 : ℝ) ≤ R_out₀ := le_trans hRD_ge1
      (le_of_lt (lt_trans hRb_gt_RD (lt_trans hRinj_gt_Rb hRout₀_gt_Rinj)))
    linarith
  have hRf_pos : 0 < R_final := lt_of_lt_of_le zero_lt_one hRf_ge1
  have hRf_sub_out₀ : exteriorBall3 R_final ⊆ exteriorBall3 R_out₀ :=
    exteriorBall3_mono (le_of_lt hRout₀_pos) (le_of_lt hRf_gt_out₀)
  let Q_final : Set Vec3 :=
    {q ∈ S.Q_end | S.Φ_end_inv q ∈ exteriorBall3 R_inj ∧ Φ_align_inv q ∈ exteriorBall3 R_final}
  -- 4. Openness, `C^∞` smoothness, `MapsTo`, and two-sided inverse of `(Φ_align, Φ_align_inv)`:
  have hΨ_cd_RD : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inf (exteriorBall3 R_D) :=
    contDiffOn_asymptoticBochnerMap3 S A Ω_inf hRD_gt_end
      fun θ y hy => ((htraj y (hRD_sub_traj hy)).1 θ).1
  have hΨ_align_inv_cd_out₀ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_align_inv (exteriorBall3 R_out₀) :=
    hinv_cd.comp (matMulVecCLM3 R_align.transpose).contDiff.contDiffOn
      fun _ hw => hmem_Rt.mp hw
  have hΨ_align_inv_maps_out₀ : MapsTo Ψ_align_inv (exteriorBall3 R_out₀) (exteriorBall3 R_inj) :=
    fun _ hw => hinv_maps (hmem_Rt.mp hw)
  have hΦ_align_cd_out₀ : ContDiffOn ℝ (⊤ : ℕ∞) Φ_align (exteriorBall3 R_out₀) :=
    (contDiffOn_pi.mpr S.Φ_end_smooth).comp hΨ_align_inv_cd_out₀
      fun _ hw => hinj_sub_end (hΨ_align_inv_maps_out₀ hw)
  have hΦ_align_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_align (exteriorBall3 R_final) :=
    hΦ_align_cd_out₀.mono hRf_sub_out₀
  let U₁_end : Set Vec3 := S.Q_end ∩ S.Φ_end_inv ⁻¹' exteriorBall3 R_inj
  have hU₁_open : IsOpen U₁_end :=
    (contDiffOn_pi.mpr S.Φ_end_inv_smooth).continuousOn.isOpen_inter_preimage
      S.Q_end_open (isOpen_exteriorBall3 R_inj)
  have hΦ_align_inv_cd_U₁ : ContDiffOn ℝ (⊤ : ℕ∞) Φ_align_inv U₁_end := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ_inf (S.Φ_end_inv q)) U₁_end :=
      (hΨ_cd_RD.mono hinj_sub_RD).comp
        ((contDiffOn_pi.mpr S.Φ_end_inv_smooth).mono inter_subset_left)
        fun _ hq => hq.2
    exact (matMulVecCLM3 R_align).contDiff.comp_contDiffOn h1
  have hQf_eq : Q_final = U₁_end ∩ Φ_align_inv ⁻¹' exteriorBall3 R_final := by
    ext q
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  have hQf_open : IsOpen Q_final := by
    rw [hQf_eq]
    exact hΦ_align_inv_cd_U₁.continuousOn.isOpen_inter_preimage hU₁_open
      (isOpen_exteriorBall3 R_final)
  have hΦ_align_inv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_align_inv Q_final := by
    rw [hQf_eq]; exact hΦ_align_inv_cd_U₁.mono inter_subset_left
  have hQf_sub_Qend : Q_final ⊆ S.Q_end := fun _ hq => hq.1
  have hΨ_align_left_out₀ : ∀ w ∈ exteriorBall3 R_out₀, Ψ_align (Ψ_align_inv w) = w := by
    intro w hw
    dsimp [Ψ_align, Ψ_align_inv]
    rw [(hinv_spec _ (hmem_Rt.mp hw)).1, Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]
  have hΦ_align_left : ∀ w ∈ exteriorBall3 R_final, Φ_align_inv (Φ_align w) = w := by
    intro w hw
    have hw₀ : w ∈ exteriorBall3 R_out₀ := hRf_sub_out₀ hw
    have hy_end : Ψ_align_inv w ∈ exteriorBall3 S.R_end :=
      hinj_sub_end (hΨ_align_inv_maps_out₀ hw₀)
    dsimp [Φ_align_inv, Φ_align]
    rw [S.Φ_end_left_inv _ hy_end]
    exact hΨ_align_left_out₀ w hw₀
  have hΦ_align_maps : MapsTo Φ_align (exteriorBall3 R_final) Q_final := by
    intro w hw
    have hw₀ : w ∈ exteriorBall3 R_out₀ := hRf_sub_out₀ hw
    have hy_inj : Ψ_align_inv w ∈ exteriorBall3 R_inj := hΨ_align_inv_maps_out₀ hw₀
    have hy_end : Ψ_align_inv w ∈ exteriorBall3 S.R_end := hinj_sub_end hy_inj
    refine ⟨S.Φ_end_maps hy_end, ?_, ?_⟩
    · dsimp [Φ_align]; rwa [S.Φ_end_left_inv _ hy_end]
    · rw [hΦ_align_left w hw]; exact hw
  have hΦ_align_inv_maps : MapsTo Φ_align_inv Q_final (exteriorBall3 R_final) :=
    fun _ hq => hq.2.2
  have hΦ_align_right : ∀ q ∈ Q_final, Φ_align (Φ_align_inv q) = q := by
    intro q hq
    have hy_inj : S.Φ_end_inv q ∈ exteriorBall3 R_inj := hq.2.1
    have hw_Rf : Φ_align_inv q ∈ exteriorBall3 R_final := hq.2.2
    have hΨy_out₀ : Ψ_inf (S.Φ_end_inv q) ∈ exteriorBall3 R_out₀ := by
      have h1 : R_align.mulVec (Ψ_inf (S.Φ_end_inv q)) ∈ exteriorBall3 R_out₀ :=
        hRf_sub_out₀ hw_Rf
      exact hmem_R.mpr h1
    dsimp [Φ_align, Ψ_align_inv, Φ_align_inv, Ψ_align]
    rw [Matrix.mulVec_mulVec, hRtR, Matrix.one_mulVec,
        hleft_inv (S.Φ_end_inv q) hy_inj hΨy_out₀,
        S.Φ_end_right_inv q hq.1]
  -- 5. Outer coverage (`covers_outer`):
  have hcovers_outer :
      ∀ B > R_final, ∃ R_B > (1 : ℝ),
        ∀ q ∈ S.toExterior.Q, R_B < euclidNorm3 (S.toExterior.Ψ₃_inv q) →
          q ∈ Q_final ∧ B < euclidNorm3 (Φ_align_inv q) := by
    intro B hB
    let B_end : ℝ := 2 * B
    have hBend_gt_end : S.R_end < B_end := by
      have : S.R_end < R_final := lt_trans hRinj_gt_end (lt_trans hRout₀_gt_Rinj hRf_gt_out₀)
      dsimp [B_end]; linarith
    obtain ⟨R_cov, hRcov_gt1, hcov⟩ := S.end_covers_outer
    obtain ⟨R_prop, hRprop_gt1, hprop⟩ := S.end_proper_at_infinity B_end hBend_gt_end
    refine ⟨max R_cov R_prop, lt_of_lt_of_le hRcov_gt1 (le_max_left _ _), fun q hq hgt => ?_⟩
    have hq_end : q ∈ S.Q_end := hcov q hq (lt_of_le_of_lt (le_max_left _ _) hgt)
    let y : Vec3 := S.Φ_end_inv q
    have hy_gt_Bend : B_end < euclidNorm3 y := by
      by_contra hle
      push Not at hle
      have hle_prop := hprop q hq_end hle
      linarith [le_max_right R_cov R_prop]
    have hy_gt_inj : R_inj < euclidNorm3 y := by
      dsimp [B_end] at hy_gt_Bend
      linarith [hRout₀_gt_Rinj, hRf_gt_out₀]
    have hy_inj : y ∈ exteriorBall3 R_inj := mem_exteriorBall3_of_gt (le_of_lt hRinj_pos) hy_gt_inj
    have hy_RD : y ∈ exteriorBall3 R_D := hinj_sub_RD hy_inj
    have hy_ge1 : (1 : ℝ) ≤ euclidNorm3 y :=
      le_trans hRD_ge1 (le_of_lt (euclidNorm3_gt_of_mem_exteriorBall3 (by positivity) hy_RD))
    have hsq_ge : (72 * C_traj + 2) ^ 2 ≤ euclidNorm3 y := by
      have : R_base < euclidNorm3 y := lt_trans hRinj_gt_Rb hy_gt_inj
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt this)
    have hsr_ge : 72 * C_traj + 2 ≤ Real.sqrt (euclidNorm3 y) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 72 * C_traj + 2)]
      exact Real.sqrt_le_sqrt hsq_ge
    have hsub_12 : euclidNorm3 (Ψ_inf y - y) ≤ (1 / 12 : ℝ) * euclidNorm3 y := by
      have hy_eq : euclidNorm3 y = Real.sqrt (euclidNorm3 y) * Real.sqrt (euclidNorm3 y) :=
        (Real.mul_self_sqrt (by linarith)).symm
      calc euclidNorm3 (Ψ_inf y - y)
          ≤ 3 * C_traj * (1 + Real.log (euclidNorm3 y)) := hsub_id_RD y hy_RD
        _ ≤ 3 * C_traj * (2 * Real.sqrt (euclidNorm3 y)) :=
            mul_le_mul_of_nonneg_left (one_add_log_le_two_sqrt hy_ge1) (by positivity)
        _ ≤ (1 / 12 : ℝ) * (Real.sqrt (euclidNorm3 y) * Real.sqrt (euclidNorm3 y)) := by
            nlinarith [Real.sqrt_nonneg (euclidNorm3 y)]
        _ = (1 / 12 : ℝ) * euclidNorm3 y := by rw [← hy_eq]
    have hnorm_align : B < euclidNorm3 (Φ_align_inv q) := by
      dsimp [Φ_align_inv, Ψ_align]
      rw [hnorm_R]
      have htri : euclidNorm3 y ≤ euclidNorm3 (Ψ_inf y) + euclidNorm3 (Ψ_inf y - y) := by
        have h : y = Ψ_inf y + (y - Ψ_inf y) := by abel
        conv_lhs => rw [h]
        rw [euclidNorm3_sub_comm]
        exact euclidNorm3_add_le _ _
      dsimp [B_end] at hy_gt_Bend
      change B < euclidNorm3 (Ψ_inf y)
      linarith
    have hw_Rf : Φ_align_inv q ∈ exteriorBall3 R_final :=
      mem_exteriorBall3_of_gt (le_of_lt hRf_pos) (lt_trans hB hnorm_align)
    exact ⟨⟨hq_end, hy_inj, hw_Rf⟩, hnorm_align⟩
  -- 6. Equivariance of `Ψ_align_inv`, `Φ_align`, and `Φ_align_inv` on `exteriorBall3 R_final`:
  have hΨ_equiv_Rf : ∀ (α : ℝ), ∀ w ∈ exteriorBall3 R_final,
      endSpatialFlow3 S A α (Ψ_align_inv w) = Ψ_align_inv ((rotMat3 α).mulVec w) := by
    intro α w hw
    let z : Vec3 := R_align.transpose.mulVec w
    have hz_Rf : z ∈ exteriorBall3 R_final := hmem_Rt.mp hw
    have hz_out₀ : z ∈ exteriorBall3 R_out₀ := hRf_sub_out₀ hz_Rf
    let y : Vec3 := Ψ_inf_inv z
    have hy_inj : y ∈ exteriorBall3 R_inj := hinv_maps hz_out₀
    have hy_end : y ∈ exteriorBall3 S.R_end := hinj_sub_end hy_inj
    have hy_traj : y ∈ exteriorBall3 R_traj := hRD_sub_traj (hinj_sub_RD hy_inj)
    have hΨy : Ψ_inf y = z := (hinv_spec z hz_out₀).1
    have hy_lo : (2 / 3 : ℝ) * euclidNorm3 w ≤ euclidNorm3 y := by
      have h := (hinv_spec z hz_out₀).2.2.1
      rwa [hnorm_Rt] at h
    have hrw_gt : 2 * R_out₀ < euclidNorm3 w :=
      lt_trans hRf_gt_2out₀ (euclidNorm3_gt_of_mem_exteriorBall3 hRf_pos hw)
    have hflow_lo : (1 / 2 : ℝ) * euclidNorm3 y ≤ euclidNorm3 (endSpatialFlow3 S A α y) :=
      endSpatialFlow3_norm_lower_all_real S A hy_end
        (fun θ => ((htraj y hy_traj).1 θ).1)
        (fun θ hθ => ((htraj y hy_traj).2 θ hθ).1) α
    have hflow_inj : endSpatialFlow3 S A α y ∈ exteriorBall3 R_inj := by
      apply mem_exteriorBall3_of_gt (le_of_lt hRinj_pos)
      have : R_out₀ = 2 * R_inj := rfl
      linarith
    have heq_Ψ : Ψ_inf (endSpatialFlow3 S A α y) =
        R_align.transpose.mulVec ((rotMat3 α).mulVec w) := by
      have hΨy' : asymptoticBochnerMap3 S A Ω_inf y = z := hΨy
      dsimp only [Ψ_inf]
      rw [asymptoticBochnerMap3_equivariant S A Ω_inf hper_Ω hy_end
            (fun θ => ((htraj y hy_traj).1 θ).1) α, hΨy']
      have hconj_t : expMatFin Ω_inf α * R_align.transpose =
          R_align.transpose * rotMat3 α := by
        calc expMatFin Ω_inf α * R_align.transpose
            = (R_align.transpose * R_align) * expMatFin Ω_inf α * R_align.transpose := by
              rw [hRtR, Matrix.one_mul]
          _ = R_align.transpose * (R_align * expMatFin Ω_inf α * R_align.transpose) := by
              simp only [Matrix.mul_assoc]
          _ = R_align.transpose * rotMat3 α := by rw [hrot_conj1 α]
      dsimp [z]
      rw [Matrix.mulVec_mulVec, hconj_t, ← Matrix.mulVec_mulVec]
    have hrot_w_Rf : (rotMat3 α).mulVec w ∈ exteriorBall3 R_final := by
      change R_final ^ 2 < euclidNormSq3 ((rotMat3 α).mulVec w)
      rw [euclidNormSq3_mulVec_of_transpose_mul_self_eq_one (rotMat3 α)
        (rotMat3_transpose_mul_self α)]
      exact hw
    have hΨflow_out₀ : Ψ_inf (endSpatialFlow3 S A α y) ∈ exteriorBall3 R_out₀ := by
      rw [heq_Ψ]
      exact hRf_sub_out₀ (hmem_Rt.mp hrot_w_Rf)
    have hinv_flow := hleft_inv (endSpatialFlow3 S A α y) hflow_inj hΨflow_out₀
    rw [heq_Ψ] at hinv_flow
    exact hinv_flow.symm
  have hequiv_Φ : ∀ (α : ℝ), ∀ w ∈ exteriorBall3 R_final,
      exteriorSpatialFlow3 S A α (Φ_align w) = Φ_align ((rotMat3 α).mulVec w) := by
    intro α w hw
    have hy_traj : Ψ_align_inv w ∈ exteriorBall3 R_traj :=
      hRD_sub_traj (hinj_sub_RD (hΨ_align_inv_maps_out₀ (hRf_sub_out₀ hw)))
    have hstay_α : exteriorSpatialFlow3 S A α (S.Φ_end (Ψ_align_inv w)) ∈ S.Q_end :=
      ((htraj (Ψ_align_inv w) hy_traj).1 α).1
    have h1 := congr_arg S.Φ_end (hΨ_equiv_Rf α w hw)
    unfold endSpatialFlow3 at h1
    rwa [S.Φ_end_right_inv _ hstay_α] at h1
  have hequiv_Φ_inv : ∀ (α : ℝ), ∀ q ∈ Q_final,
      Φ_align_inv (exteriorSpatialFlow3 S A α q) = (rotMat3 α).mulVec (Φ_align_inv q) := by
    intro α q hq
    let w : Vec3 := Φ_align_inv q
    have hw : w ∈ exteriorBall3 R_final := hΦ_align_inv_maps hq
    have hrot_w : (rotMat3 α).mulVec w ∈ exteriorBall3 R_final := by
      change R_final ^ 2 < euclidNormSq3 ((rotMat3 α).mulVec w)
      rw [euclidNormSq3_mulVec_of_transpose_mul_self_eq_one (rotMat3 α)
        (rotMat3_transpose_mul_self α)]
      exact hw
    conv_lhs => rw [← hΦ_align_right q hq]
    rw [hequiv_Φ α w hw, hΦ_align_left _ hrot_w]
  -- Backward axis vanishing on `{(3/2) R_out₀ < ‖w‖}` (covers segment endpoint `γ 0` too):
  have haxis_back_32 : ∀ w : Vec3, (3 / 2 : ℝ) * R_out₀ < euclidNorm3 w →
      w 0 = 0 → w 1 = 0 → A.Z (spacetimePoint4 0 (Φ_align w)) = 0 := by
    intro w hrw hw0 hw1
    have hw_out₀ : w ∈ exteriorBall3 R_out₀ :=
      mem_exteriorBall3_of_gt (le_of_lt hRout₀_pos) (by linarith)
    let z : Vec3 := R_align.transpose.mulVec w
    have hz_out₀ : z ∈ exteriorBall3 R_out₀ := hmem_Rt.mp hw_out₀
    let y : Vec3 := Ψ_inf_inv z
    have hy_inj : y ∈ exteriorBall3 R_inj := hinv_maps hz_out₀
    have hy_end : y ∈ exteriorBall3 S.R_end := hinj_sub_end hy_inj
    have hy_traj : y ∈ exteriorBall3 R_traj := hRD_sub_traj (hinj_sub_RD hy_inj)
    have hΨy : Ψ_inf y = z := (hinv_spec z hz_out₀).1
    have hy_lo : (2 / 3 : ℝ) * euclidNorm3 w ≤ euclidNorm3 y := by
      have h := (hinv_spec z hz_out₀).2.2.1; rwa [hnorm_Rt] at h
    have hrot_fix : ∀ α : ℝ, (rotMat3 α).mulVec w = w :=
      (rotMat3_mulVec_fix_iff w).mpr ⟨hw0, hw1⟩
    have hsp_fix : ∀ α : ℝ, exteriorSpatialFlow3 S A α (Φ_align w) = Φ_align w := by
      intro α
      have hflow_lo : (1 / 2 : ℝ) * euclidNorm3 y ≤ euclidNorm3 (endSpatialFlow3 S A α y) :=
        endSpatialFlow3_norm_lower_all_real S A hy_end
          (fun θ => ((htraj y hy_traj).1 θ).1)
          (fun θ hθ => ((htraj y hy_traj).2 θ hθ).1) α
      have hflow_inj : endSpatialFlow3 S A α y ∈ exteriorBall3 R_inj := by
        apply mem_exteriorBall3_of_gt (le_of_lt hRinj_pos)
        have : R_out₀ = 2 * R_inj := rfl
        linarith
      have heq_Ψ : Ψ_inf (endSpatialFlow3 S A α y) = z := by
        have hΨy' : asymptoticBochnerMap3 S A Ω_inf y = z := hΨy
        dsimp only [Ψ_inf]
        rw [asymptoticBochnerMap3_equivariant S A Ω_inf hper_Ω hy_end
              (fun θ => ((htraj y hy_traj).1 θ).1) α, hΨy']
        have hconj_t : expMatFin Ω_inf α * R_align.transpose =
            R_align.transpose * rotMat3 α := by
          calc expMatFin Ω_inf α * R_align.transpose
              = (R_align.transpose * R_align) * expMatFin Ω_inf α * R_align.transpose := by
                rw [hRtR, Matrix.one_mul]
            _ = R_align.transpose * (R_align * expMatFin Ω_inf α * R_align.transpose) := by
                simp only [Matrix.mul_assoc]
            _ = R_align.transpose * rotMat3 α := by rw [hrot_conj1 α]
        dsimp [z]
        rw [Matrix.mulVec_mulVec, hconj_t, ← Matrix.mulVec_mulVec, hrot_fix α]
      have hΨflow_out₀ : Ψ_inf (endSpatialFlow3 S A α y) ∈ exteriorBall3 R_out₀ := by
        rw [heq_Ψ]; exact hz_out₀
      have hy_fix : endSpatialFlow3 S A α y = y := by
        have h := hleft_inv (endSpatialFlow3 S A α y) hflow_inj hΨflow_out₀
        rw [heq_Ψ] at h; exact h.symm
      have h1 := congr_arg S.Φ_end hy_fix
      unfold endSpatialFlow3 at h1
      have hstay_α : exteriorSpatialFlow3 S A α (S.Φ_end y) ∈ S.Q_end :=
        ((htraj y hy_traj).1 α).1
      rw [S.Φ_end_right_inv _ hstay_α] at h1
      exact h1
    let q : Vec3 := Φ_align w
    have hq_Q : q ∈ S.toExterior.Q := S.Q_end_sub_Q (S.Φ_end_maps hy_end)
    let x_ext : Vec4 := spacetimePoint4 0 q
    have hx_ext : x_ext ∈ S.toExterior.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q).mpr hq_Q
    let c : ℝ → ℝ := fun α => (A.Φ α x_ext) 0
    have hΦ_eq : ∀ α : ℝ, A.Φ α x_ext = stationaryFlow4 (c α) x_ext := by
      intro α
      ext μ; refine Fin.cases ?_ ?_ μ
      · simp [stationaryFlow4, x_ext, spacetimePoint4, c]
      · intro i
        change (spatialProj4 (A.Φ α x_ext)) i = q i
        rw [spatialProj4_flow_eq_exteriorSpatialFlow3 S A α hx_ext,
            spatialProj4_spacetimePoint4]
        exact congr_fun (hsp_fix α) i
    have hc_deriv : ∀ α : ℝ, HasDerivAt c (A.Z x_ext 0) α := by
      intro α
      have hd := (coordCLM4 0).hasFDerivAt.comp_hasDerivAt α
        (hasDerivAt_exteriorFlow_at S A α hx_ext)
      change HasDerivAt c (A.Z (A.Φ α x_ext) 0) α at hd
      rwa [hΦ_eq α, exteriorKilling_stationaryFlow4_eq S A (c α) hx_ext] at hd
    have hc0 : c 0 = 0 := by
      dsimp [c]; rw [A.periodic_flow.flow_zero x_ext hx_ext]; rfl
    have hc2pi : c (2 * Real.pi) = 0 := by
      dsimp [c]; rw [A.periodic_flow.flow_period x_ext hx_ext]; rfl
    have hc_lin : ∀ α : ℝ, c α = α * A.Z x_ext 0 := by
      intro α
      have hd_sub : ∀ t : ℝ, HasDerivAt (fun s => c s - s * A.Z x_ext 0) 0 t := fun t => by
        simpa using (hc_deriv t).fun_sub ((hasDerivAt_id t).mul_const (A.Z x_ext 0))
      have hconst := is_const_of_deriv_eq_zero (fun t => (hd_sub t).differentiableAt)
        (fun t => (hd_sub t).deriv) α 0
      simp only [hc0, zero_mul, sub_zero] at hconst
      linarith
    have hZ0 : A.Z x_ext 0 = 0 := by
      have h := hc_lin (2 * Real.pi)
      rw [hc2pi] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)
    have hZi : ∀ i : Fin 3, A.Z x_ext i.succ = 0 := by
      intro i
      have hd := (coordCLM4 i.succ).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_exteriorFlow_at S A 0 hx_ext)
      change HasDerivAt (fun α => (A.Φ α x_ext) i.succ) (A.Z (A.Φ 0 x_ext) i.succ) 0 at hd
      rw [A.periodic_flow.flow_zero x_ext hx_ext] at hd
      have hconst_fn : (fun α : ℝ => (A.Φ α x_ext) i.succ) = fun _ : ℝ => q i := by
        ext α; rw [hΦ_eq α]; rfl
      rw [hconst_fn] at hd
      exact hd.unique (hasDerivAt_const 0 (q i))
    ext μ; refine Fin.cases hZ0 hZi μ
  -- 7. Derivative of `Ψ_align_inv` on `exteriorBall3 R_out₀` and spatial `Z_end` identity on `R_final`:
  have hfderiv_Ψ_align_inv : ∀ w ∈ exteriorBall3 R_out₀, ∀ v : Vec3,
      euclidNorm3 (fderiv ℝ Ψ_align_inv w v - R_align.transpose.mulVec v) ≤
        (3 * C_D / euclidNorm3 w) * euclidNorm3 v := by
    intro w hw v
    let z : Vec3 := R_align.transpose.mulVec w
    have hz : z ∈ exteriorBall3 R_out₀ := hmem_Rt.mp hw
    have hinv_d : DifferentiableAt ℝ Ψ_inf_inv z :=
      ((hinv_cd.contDiffAt ((isOpen_exteriorBall3 R_out₀).mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hcomp_fd : fderiv ℝ Ψ_align_inv w v =
        fderiv ℝ Ψ_inf_inv z (R_align.transpose.mulVec v) := by
      change fderiv ℝ (Ψ_inf_inv ∘ ⇑(matMulVecCLM3 R_align.transpose)) w v = _
      rw [fderiv_comp w hinv_d (matMulVecCLM3 R_align.transpose).differentiableAt,
          ContinuousLinearMap.comp_apply, (matMulVecCLM3 R_align.transpose).fderiv]
      rfl
    rw [hcomp_fd]
    have hb := hinv_fderiv z hz (R_align.transpose.mulVec v)
    rwa [hnorm_Rt w, hnorm_Rt v] at hb
  have hfderiv_Ψ_align_inv_le2 : ∀ w ∈ exteriorBall3 R_out₀,
      6 * C_D ≤ euclidNorm3 w → ∀ v : Vec3,
      euclidNorm3 (fderiv ℝ Ψ_align_inv w v) ≤ 2 * euclidNorm3 v := by
    intro w hw hrw v
    have hdiv : 3 * C_D / euclidNorm3 w ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hb := le_trans (hfderiv_Ψ_align_inv w hw v)
      (mul_le_mul_of_nonneg_right hdiv (euclidNorm3_nonneg v))
    have htri : euclidNorm3 (fderiv ℝ Ψ_align_inv w v) ≤
        euclidNorm3 (R_align.transpose.mulVec v) +
        euclidNorm3 (fderiv ℝ Ψ_align_inv w v - R_align.transpose.mulVec v) := by
      have h : fderiv ℝ Ψ_align_inv w v =
          R_align.transpose.mulVec v +
          (fderiv ℝ Ψ_align_inv w v - R_align.transpose.mulVec v) := by abel
      conv_lhs => rw [h]
      exact euclidNorm3_add_le _ _
    rw [hnorm_Rt v] at htri
    linarith
  have hZ_end_spatial_eq : ∀ w ∈ exteriorBall3 R_final,
      (fun i : Fin 3 => endKillingVec4 S A (spacetimePoint4 0 (Ψ_align_inv w)) i.succ) =
        fderiv ℝ Ψ_align_inv w (rotGenVec3 w) := by
    intro w hw
    have hw₀ : w ∈ exteriorBall3 R_out₀ := hRf_sub_out₀ hw
    let y : Vec3 := Ψ_align_inv w
    have hy_inj : y ∈ exteriorBall3 R_inj := hΨ_align_inv_maps_out₀ hw₀
    have hy_end : y ∈ exteriorBall3 S.R_end := hinj_sub_end hy_inj
    have hy_traj : y ∈ exteriorBall3 R_traj := hRD_sub_traj (hinj_sub_RD hy_inj)
    have hstay0 : exteriorSpatialFlow3 S A 0 (S.Φ_end y) ∈ S.Q_end :=
      ((htraj y hy_traj).1 0).1
    have hΨ_d : DifferentiableAt ℝ Ψ_align_inv w :=
      ((hΨ_align_inv_cd_out₀.contDiffAt ((isOpen_exteriorBall3 R_out₀).mem_nhds hw₀)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hrot_hd : HasDerivAt (fun α : ℝ => (rotMat3 α).mulVec w) (rotGenVec3 w) 0 := by
      have hsum : HasDerivAt (fun α : ℝ => ∑ j : Fin 3, (((rotMat3 α).mulVec w) j) • basisVec3 j)
          (∑ j : Fin 3, (rotGenVec3 w j) • basisVec3 j) 0 :=
        HasDerivAt.fun_sum fun j _ => (hasDerivAt_rotMat3_mulVec_zero w j).smul_const (basisVec3 j)
      have hf : (fun α : ℝ => ∑ j : Fin 3, (((rotMat3 α).mulVec w) j) • basisVec3 j) =
          fun α => (rotMat3 α).mulVec w := by
        ext α m; simp [Finset.sum_apply, basisVec3]
      have hg : (∑ j : Fin 3, (rotGenVec3 w j) • basisVec3 j) = rotGenVec3 w := by
        ext m; simp [Finset.sum_apply, basisVec3]
      rwa [hf, hg] at hsum
    have hrot0 : (rotMat3 0).mulVec w = w := by rw [rotMat3_zero, Matrix.one_mulVec]
    have hΨ_d' : DifferentiableAt ℝ Ψ_align_inv ((rotMat3 0).mulVec w) := hrot0.symm ▸ hΨ_d
    ext i
    have hlhs_hd := hasDerivAt_endSpatialFlow3_coord S A 0 hy_end hstay0 i
    rw [endSpatialFlow3_zero S A hy_end] at hlhs_hd
    have hrhs_hd : HasDerivAt (fun α : ℝ => Ψ_align_inv ((rotMat3 α).mulVec w) i)
        ((fderiv ℝ Ψ_align_inv w (rotGenVec3 w)) i) 0 := by
      have h1 := (((ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt).comp _
        hΨ_d'.hasFDerivAt).comp_hasDerivAt 0 hrot_hd
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, hrot0] using h1
    have heq_fn : (fun α : ℝ => endSpatialFlow3 S A α y i) =
        fun α : ℝ => Ψ_align_inv ((rotMat3 α).mulVec w) i := by
      ext α; exact congr_fun (hΨ_equiv_Rf α w hw) i
    rw [heq_fn] at hlhs_hd
    exact hlhs_hd.unique hrhs_hd
  -- Immediate `axis_iff` on `exteriorBall3 R_final`:
  have hCpre_gt_CD : 18 * C_D ≤ C_pre := by
    have h1 : (1 : ℝ) ≤ (S.C_af + 1) ^ 2 := one_le_pow₀ (by linarith [S.C_af_pos])
    have h2 : (1 : ℝ) ≤ (C_lim + 1) ^ 3 := one_le_pow₀ (by linarith [hClim_pos])
    have h3 : C_D ≤ (C_D + 1) ^ 2 := by
      have heq : (C_D + 1) ^ 2 = C_D ^ 2 + 2 * C_D + 1 := by ring
      linarith only [heq, sq_nonneg C_D, hCD_pos]
    have h4 : C_D ≤ (S.C_af + 1) ^ 2 * (C_lim + 1) ^ 3 * (C_D + 1) ^ 2 := by
      have hm : (1 : ℝ) ≤ (S.C_af + 1) ^ 2 * (C_lim + 1) ^ 3 := by
        simpa using mul_le_mul h1 h2 zero_le_one (by positivity)
      simpa using mul_le_mul hm h3 (le_of_lt hCD_pos) (by positivity)
    have hCpre_eq : C_pre = 50000000 * ((S.C_af + 1) ^ 2 * (C_lim + 1) ^ 3 * (C_D + 1) ^ 2) := by
      dsimp [C_pre]; ring
    rw [hCpre_eq]
    linarith only [h4, hCD_pos]
  have haxis_iff : ∀ w ∈ exteriorBall3 R_final,
      A.Z (spacetimePoint4 0 (Φ_align w)) = 0 ↔ w 0 = 0 ∧ w 1 = 0 := by
    intro w hw
    have hw₀ : w ∈ exteriorBall3 R_out₀ := hRf_sub_out₀ hw
    have hrw_gt : R_final < euclidNorm3 w := euclidNorm3_gt_of_mem_exteriorBall3 hRf_pos hw
    constructor
    · intro hZ0
      have hy_end : Ψ_align_inv w ∈ exteriorBall3 S.R_end :=
        hinj_sub_end (hΨ_align_inv_maps_out₀ hw₀)
      have hZend0 : endKillingVec4 S A (spacetimePoint4 0 (Ψ_align_inv w)) = 0 :=
        (end_killing_invariants_eq_exterior4 S A hy_end).2.2.2.2.mpr hZ0
      have hsp0 : (fun i : Fin 3 =>
          endKillingVec4 S A (spacetimePoint4 0 (Ψ_align_inv w)) i.succ) = 0 := by
        ext i; simp [hZend0]
      have hb := hfderiv_Ψ_align_inv w hw₀ (rotGenVec3 w)
      rw [← hZ_end_spatial_eq w hw, hsp0, zero_sub, euclidNorm3_neg,
          hnorm_Rt (rotGenVec3 w), euclidNorm3_rotGenVec3] at hb
      have h18 : 18 * C_D < euclidNorm3 w := by
        have : 4 * C_pre + 20 ≤ R_final :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        linarith
      have hdiv : 3 * C_D / euclidNorm3 w ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 6)]
        linarith
      have hle : cylRadius3 w ≤ (1 / 6 : ℝ) * cylRadius3 w :=
        le_trans hb (mul_le_mul_of_nonneg_right hdiv (cylRadius3_nonneg w))
      have hρ0 : cylRadius3 w = 0 := by linarith [cylRadius3_nonneg w]
      have hsq0 : (w 0) ^ 2 + (w 1) ^ 2 = 0 := by
        rw [← sq_cylRadius3 w, hρ0]; ring
      exact ⟨sq_eq_zero_iff.mp (by linarith only [hsq0, sq_nonneg (w 0), sq_nonneg (w 1)]),
             sq_eq_zero_iff.mp (by linarith only [hsq0, sq_nonneg (w 0), sq_nonneg (w 1)])⟩
    · rintro ⟨hw0, hw1⟩
      exact haxis_back_32 w (by linarith [hRout₀_pos, hRf_gt_2out₀]) hw0 hw1
  -- 8. Zero-`τ_boch` straight-segment bound for `Z_end^0`:
  have hsp0_sum : ∀ v : Vec3, sp0CLM v = ∑ k : Fin 3, (v k) • basisVec4 k.succ := sp0CLM_eq_sum
  have hZ_end_zero_bound : ∀ w ∈ exteriorBall3 R_final,
      |endKillingVec4 S A (spacetimePoint4 0 (Ψ_align_inv w)) 0| ≤
        (54 * C_lim / (euclidNorm3 w) ^ 2) * cylRadius3 w := by
    intro w hw
    let r_w : ℝ := euclidNorm3 w
    let ρ_w : ℝ := cylRadius3 w
    have hrw_gt : R_final < r_w := euclidNorm3_gt_of_mem_exteriorBall3 hRf_pos hw
    have hrw_pos : 0 < r_w := lt_trans hRf_pos hrw_gt
    have hw₀ : w ∈ exteriorBall3 R_out₀ := hRf_sub_out₀ hw
    let y : Vec3 := Ψ_align_inv w
    have hy_lo : (2 / 3 : ℝ) * r_w ≤ euclidNorm3 y := by
      have h := (hinv_spec (R_align.transpose.mulVec w) (hmem_Rt.mp hw₀)).2.2.1
      rwa [hnorm_Rt] at h
    have hy_ge_R₀ : asymptoticKillingRadius S ≤ euclidNorm3 y := by
      have : 3 * asymptoticKillingRadius S + 2 ≤ R_final :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    rcases le_or_gt ((1 / 2 : ℝ) * r_w) ρ_w with hlarge_ρ | hsmall_ρ
    · have hb := hZ0_val (spacetimePoint4 0 y)
        (by simpa [spatialProj4_spacetimePoint4] using hy_ge_R₀)
      rw [spatialProj4_spacetimePoint4] at hb
      calc |endKillingVec4 S A (spacetimePoint4 0 y) 0|
          ≤ C_lim / ((2 / 3 : ℝ) * r_w) :=
            le_trans hb (div_le_div_of_nonneg_left (le_of_lt hClim_pos) (by positivity) hy_lo)
        _ = (3 * C_lim / r_w ^ 2) * ((1 / 2 : ℝ) * r_w) := by
            field_simp [ne_of_gt hrw_pos]
        _ ≤ (54 * C_lim / r_w ^ 2) * ρ_w := by
            have h1 : (3 * C_lim / r_w ^ 2) * ((1 / 2 : ℝ) * r_w) ≤
                (3 * C_lim / r_w ^ 2) * ρ_w :=
              mul_le_mul_of_nonneg_left hlarge_ρ (by positivity)
            have h2 : 3 * C_lim / r_w ^ 2 ≤ 54 * C_lim / r_w ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (cylRadius3_nonneg w))
    · let w_perp : Vec3 := ![w 0, w 1, 0]
      have hw_perp_norm : euclidNorm3 w_perp = ρ_w := by
        unfold euclidNorm3 euclidNormSq3 ρ_w cylRadius3
        simp [w_perp, Fin.sum_univ_three]
      let γ : ℝ → Vec3 := fun t => ![0, 0, w 2] + t • w_perp
      have hγ_norm_gt : ∀ t ∈ Icc (0 : ℝ) 1, (3 / 4 : ℝ) * r_w < euclidNorm3 (γ t) := by
        intro t _
        have hsq_rw : r_w ^ 2 = ρ_w ^ 2 + (w 2) ^ 2 := by
          have h1 : r_w ^ 2 = euclidNormSq3 w := sq_euclidNorm3 w
          have h2 : ρ_w ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := sq_cylRadius3 w
          unfold euclidNormSq3 at h1; simp only [Fin.sum_univ_three] at h1
          linarith
        have hρ_sq_lt : ρ_w ^ 2 < (1 / 4 : ℝ) * r_w ^ 2 := by
          have h1 : ρ_w ^ 2 < ((1 / 2 : ℝ) * r_w) ^ 2 :=
            sq_lt_sq' (by linarith only [cylRadius3_nonneg w, hrw_pos, hsmall_ρ]) hsmall_ρ
          have h2 : ((1 / 2 : ℝ) * r_w) ^ 2 = (1 / 4 : ℝ) * r_w ^ 2 := by ring
          rwa [h2] at h1
        have hw2_sq_gt : (3 / 4 : ℝ) * r_w ^ 2 < (w 2) ^ 2 := by linarith only [hsq_rw, hρ_sq_lt]
        have hγ_sq : (w 2) ^ 2 ≤ euclidNormSq3 (γ t) := by
          have heq : euclidNormSq3 (γ t) = (t * w 0) ^ 2 + (t * w 1) ^ 2 + (w 2) ^ 2 := by
            unfold euclidNormSq3
            simp only [γ, w_perp, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
              Matrix.tail_cons]
            ring
          linarith only [heq, sq_nonneg (t * w 0), sq_nonneg (t * w 1)]
        have h916 : ((3 / 4 : ℝ) * r_w) ^ 2 < euclidNormSq3 (γ t) := by
          have heq : ((3 / 4 : ℝ) * r_w) ^ 2 = (9 / 16 : ℝ) * r_w ^ 2 := by ring
          linarith only [heq, hw2_sq_gt, hγ_sq, sq_nonneg r_w]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (3 / 4 : ℝ) * r_w)]
        exact Real.sqrt_lt_sqrt (by positivity) h916
      have hγ_out₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ exteriorBall3 R_out₀ := fun t ht =>
        mem_exteriorBall3_of_gt (le_of_lt hRout₀_pos)
          (by linarith [hγ_norm_gt t ht, hRf_gt_2out₀])
      have hγ0_zero : endKillingVec4 S A (spacetimePoint4 0 (Ψ_align_inv (γ 0))) 0 = 0 := by
        have hγ0_32 : (3 / 2 : ℝ) * R_out₀ < euclidNorm3 (γ 0) := by
          linarith [hγ_norm_gt 0 ⟨le_rfl, zero_le_one⟩, hRf_gt_2out₀]
        have hZ0 := haxis_back_32 (γ 0) hγ0_32 (by simp [γ, w_perp]) (by simp [γ, w_perp])
        have hy0_end : Ψ_align_inv (γ 0) ∈ exteriorBall3 S.R_end :=
          hinj_sub_end (hΨ_align_inv_maps_out₀ (hγ_out₀ 0 ⟨le_rfl, zero_le_one⟩))
        have hZend0 := (end_killing_invariants_eq_exterior4 S A hy0_end).2.2.2.2.mpr hZ0
        exact congr_fun hZend0 0
      let f_seg : ℝ → ℝ := fun t => endKillingVec4 S A (spacetimePoint4 0 (Ψ_align_inv (γ t))) 0
      let f_seg' : ℝ → ℝ := fun t =>
        ∑ k : Fin 3, (fderiv ℝ Ψ_align_inv (γ t) w_perp) k *
          pderiv4 k.succ (fun z => endKillingVec4 S A z 0) (spacetimePoint4 0 (Ψ_align_inv (γ t)))
      have hf_hd : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt f_seg (f_seg' t) t ∧ |f_seg' t| ≤ (54 * C_lim / r_w ^ 2) * ρ_w := by
        intro t ht
        have hγt_out₀ := hγ_out₀ t ht
        let yt : Vec3 := Ψ_align_inv (γ t)
        have hyt_end : yt ∈ exteriorBall3 S.R_end :=
          hinj_sub_end (hΨ_align_inv_maps_out₀ hγt_out₀)
        have hyt_lo : (1 / 2 : ℝ) * r_w ≤ euclidNorm3 yt := by
          have h1 : (2 / 3 : ℝ) * euclidNorm3 (γ t) ≤ euclidNorm3 yt := by
            have h := (hinv_spec (R_align.transpose.mulVec (γ t)) (hmem_Rt.mp hγt_out₀)).2.2.1
            rwa [hnorm_Rt] at h
          linarith [hγ_norm_gt t ht]
        have hyt_ge_R₀ : asymptoticKillingRadius S ≤ euclidNorm3 yt := by
          have : 3 * asymptoticKillingRadius S + 2 ≤ R_final :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        have hΨ_d : DifferentiableAt ℝ Ψ_align_inv (γ t) :=
          ((hΨ_align_inv_cd_out₀.contDiffAt ((isOpen_exteriorBall3 R_out₀).mem_nhds hγt_out₀)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hγ_hd : HasDerivAt γ w_perp t := by
          simpa [γ] using ((hasDerivAt_id t).smul_const w_perp).const_add ![0, 0, w 2]
        have hZ0_d : DifferentiableAt ℝ (fun z => endKillingVec4 S A z 0) (spacetimePoint4 0 yt) := by
          have hx_U : spacetimePoint4 0 yt ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
            change spatialProj4 (spacetimePoint4 0 yt) ∈ exteriorBall3 S.R_end
            rwa [spatialProj4_spacetimePoint4]
          exact ((((isKillingField4_endKillingVec4 S A).smooth 0).contDiffAt
            ((isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)).mem_nhds hx_U)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hcurve_hd : HasDerivAt (fun τ => spacetimePoint4 0 (Ψ_align_inv (γ τ)))
            (sp0CLM (fderiv ℝ Ψ_align_inv (γ t) w_perp)) t :=
          (sp0CLM.hasFDerivAt.comp (γ t) hΨ_d.hasFDerivAt).comp_hasDerivAt t hγ_hd
        have hcomp_hd := hZ0_d.hasFDerivAt.comp_hasDerivAt t hcurve_hd
        have hval_eq : fderiv ℝ (fun z => endKillingVec4 S A z 0) (spacetimePoint4 0 yt)
            (sp0CLM (fderiv ℝ Ψ_align_inv (γ t) w_perp)) = f_seg' t := by
          rw [hsp0_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ContinuousLinearMap.map_smul, smul_eq_mul]; rfl
        rw [hval_eq] at hcomp_hd
        have h6CD : 6 * C_D ≤ euclidNorm3 (γ t) := by
          have : 4 * C_pre + 20 ≤ R_final :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          linarith [hγ_norm_gt t ht, hCpre_gt_CD]
        have hfd_le : euclidNorm3 (fderiv ℝ Ψ_align_inv (γ t) w_perp) ≤ 2 * ρ_w := by
          rw [← hw_perp_norm]
          exact hfderiv_Ψ_align_inv_le2 (γ t) hγt_out₀ h6CD w_perp
        have hb_f' : |f_seg' t| ≤ (54 * C_lim / r_w ^ 2) * ρ_w := by
          calc |f_seg' t|
              ≤ ∑ k : Fin 3, |(fderiv ℝ Ψ_align_inv (γ t) w_perp) k *
                  pderiv4 k.succ (fun z => endKillingVec4 S A z 0) (spacetimePoint4 0 yt)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin 3, ((2 * ρ_w) * (C_lim / ((1 / 2 : ℝ) * r_w) ^ 2)) := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [abs_mul]
                have h1 : |(fderiv ℝ Ψ_align_inv (γ t) w_perp) k| ≤ 2 * ρ_w :=
                  le_trans (coord_abs_le_euclidNorm3 _ k) hfd_le
                have h2_raw := hZ0_deriv (spacetimePoint4 0 yt)
                  (by simpa [spatialProj4_spacetimePoint4] using hyt_ge_R₀) k
                rw [spatialProj4_spacetimePoint4] at h2_raw
                have h2 : |pderiv4 k.succ (fun z => endKillingVec4 S A z 0)
                    (spacetimePoint4 0 yt)| ≤ C_lim / ((1 / 2 : ℝ) * r_w) ^ 2 :=
                  le_trans h2_raw (div_le_div_of_nonneg_left (le_of_lt hClim_pos) (by positivity)
                    (pow_le_pow_left₀ (by positivity) hyt_lo 2))
                exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity [cylRadius3_nonneg w])
            _ = (24 * C_lim / r_w ^ 2) * ρ_w := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                have hdiv4 : C_lim / ((1 / 2 : ℝ) * r_w) ^ 2 = 4 * C_lim / r_w ^ 2 := by
                  have hpow : ((1 / 2 : ℝ) * r_w) ^ 2 = r_w ^ 2 / 4 := by ring
                  rw [hpow, div_div_eq_mul_div]; ring
                rw [hdiv4]; ring
            _ ≤ (54 * C_lim / r_w ^ 2) * ρ_w :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (by linarith) (by positivity))
                  (cylRadius3_nonneg w)
        exact ⟨hcomp_hd, hb_f'⟩
      have habs := abs_sub_le_of_deriv_le_on_Icc_pkg (zero_le_one : (0 : ℝ) ≤ 1)
        (fun t ht => (hf_hd t ht).1)
        (g := fun t => ((54 * C_lim / r_w ^ 2) * ρ_w) * t)
        (g' := fun _ => (54 * C_lim / r_w ^ 2) * ρ_w)
        (fun t _ => by simpa using (hasDerivAt_id t).const_mul ((54 * C_lim / r_w ^ 2) * ρ_w))
        (fun t ht => (hf_hd t ht).2)
      have hf1 : f_seg 1 = endKillingVec4 S A (spacetimePoint4 0 y) 0 := by
        dsimp [f_seg, y]
        have hγ1 : γ 1 = w := by
          ext i; fin_cases i <;> simp [γ, w_perp]
        rw [hγ1]
      have hf0 : f_seg 0 = 0 := hγ0_zero
      rw [hf1, hf0, sub_zero, mul_one, mul_zero, sub_zero] at habs
      exact habs
  -- 9. Orientation sign `ε_z = σ_end * R_align.det ∈ {1, -1}` and majorant scale `K_max`:
  obtain ⟨σ_end, hσ_end_cases, hσ_end_eq⟩ := endMap_jacobian_sign_const4 S
  have hR_det_cases : R_align.det = 1 ∨ R_align.det = -1 :=
    det_cases_of_transpose_mul_self_eq_one3 R_align hRtR
  let ε_z : ℝ := σ_end * R_align.det
  have hε_z_cases : ε_z = 1 ∨ ε_z = -1 := by
    rcases hσ_end_cases with h1 | hm1 <;> rcases hR_det_cases with h2 | hm2
    · left; dsimp [ε_z]; rw [h1, h2]; ring
    · right; dsimp [ε_z]; rw [h1, hm2]; ring
    · right; dsimp [ε_z]; rw [hm1, h2]; ring
    · left; dsimp [ε_z]; rw [hm1, hm2]; ring
  let K_max : ℝ := max 1 (max S.C_af (max C_lim C_D))
  have hK1 : (1 : ℝ) ≤ K_max := le_max_left _ _
  have hK_af : S.C_af ≤ K_max := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK_lim : C_lim ≤ K_max :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hK_CD : C_D ≤ K_max :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hK2 : K_max ≤ K_max ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_right hK1 (by linarith only [hK1])
  have hK2_le_Cpre : 50000000 * K_max ^ 2 ≤ C_pre := by
    have hCpre_eq : C_pre = 50000000 * ((S.C_af + 1) ^ 2 * (C_lim + 1) ^ 3 * (C_D + 1) ^ 2) := by
      dsimp [C_pre]; ring
    rw [hCpre_eq]
    have hK_le_prod : K_max ^ 2 ≤ (S.C_af + 1) ^ 2 * (C_lim + 1) ^ 3 * (C_D + 1) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (S.C_af + 1) ^ 2 := one_le_pow₀ (by linarith only [S.C_af_pos])
      have h2 : (1 : ℝ) ≤ (C_lim + 1) ^ 3 := one_le_pow₀ (by linarith only [hClim_pos])
      have h3 : (1 : ℝ) ≤ (C_D + 1) ^ 2 := one_le_pow₀ (by linarith only [hCD_pos])
      have hKm : K_max ≤ S.C_af + 1 ∨ K_max ≤ C_lim + 1 ∨ K_max ≤ C_D + 1 := by
        dsimp [K_max]
        rcases le_total 1 (max S.C_af (max C_lim C_D)) with hle | hge
        · rw [max_eq_right hle]
          rcases le_total S.C_af (max C_lim C_D) with hle2 | hge2
          · rw [max_eq_right hle2]
            rcases le_total C_lim C_D with hle3 | hge3
            · right; right; rw [max_eq_right hle3]; linarith only
            · right; left; rw [max_eq_left hge3]; linarith only
          · left; rw [max_eq_left hge2]; linarith only
        · left; rw [max_eq_left hge]; linarith only [S.C_af_pos]
      rcases hKm with ha | hb | hc
      · have hsq : K_max ^ 2 ≤ (S.C_af + 1) ^ 2 := sq_le_sq' (by linarith only [hK1, ha]) ha
        have h23 : (1 : ℝ) ≤ (C_lim + 1) ^ 3 * (C_D + 1) ^ 2 := by
          simpa using mul_le_mul h2 h3 zero_le_one (by positivity)
        calc K_max ^ 2 ≤ (S.C_af + 1) ^ 2 * 1 := by linarith only [hsq]
          _ ≤ (S.C_af + 1) ^ 2 * ((C_lim + 1) ^ 3 * (C_D + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left h23 (by positivity)
          _ = (S.C_af + 1) ^ 2 * (C_lim + 1) ^ 3 * (C_D + 1) ^ 2 := by ring
      · have hsq : K_max ^ 2 ≤ (C_lim + 1) ^ 3 := by
          have hpow : (C_lim + 1) ^ 2 ≤ (C_lim + 1) ^ 3 := by
            have heq : (C_lim + 1) ^ 3 = (C_lim + 1) ^ 2 * (C_lim + 1) := by ring
            rw [heq]
            exact le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hClim_pos])
          exact le_trans (sq_le_sq' (by linarith only [hK1, hb]) hb) hpow
        have h13 : (1 : ℝ) ≤ (S.C_af + 1) ^ 2 * (C_D + 1) ^ 2 := by
          simpa using mul_le_mul h1 h3 zero_le_one (by positivity)
        calc K_max ^ 2 ≤ (C_lim + 1) ^ 3 * 1 := by linarith only [hsq]
          _ ≤ (C_lim + 1) ^ 3 * ((S.C_af + 1) ^ 2 * (C_D + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left h13 (by positivity)
          _ = (S.C_af + 1) ^ 2 * (C_lim + 1) ^ 3 * (C_D + 1) ^ 2 := by ring
      · have hsq : K_max ^ 2 ≤ (C_D + 1) ^ 2 := sq_le_sq' (by linarith only [hK1, hc]) hc
        have h12 : (1 : ℝ) ≤ (S.C_af + 1) ^ 2 * (C_lim + 1) ^ 3 := by
          simpa using mul_le_mul h1 h2 zero_le_one (by positivity)
        calc K_max ^ 2 ≤ 1 * (C_D + 1) ^ 2 := by linarith only [hsq]
          _ ≤ ((S.C_af + 1) ^ 2 * (C_lim + 1) ^ 3) * (C_D + 1) ^ 2 :=
              mul_le_mul_of_nonneg_right h12 (by positivity)
    linarith only [hK_le_prod]
  refine ⟨
    { Ω_inf := Ω_inf, R_align := R_align, C_lim := C_lim, C_D := C_D, K_max := K_max,
      C_pre := C_pre, R_inj := R_inj, R_out₀ := R_out₀, R_final := R_final,
      ε_z := ε_z, σ_end := σ_end, Q_final := Q_final,
      Ψ_align_inv := Ψ_align_inv, Φ_align := Φ_align, Φ_align_inv := Φ_align_inv,
      hClim_pos := hClim_pos, hCD_pos := hCD_pos, hCpre_pos := hCpre_pos,
      hRf_ge1 := hRf_ge1, hRf_pos := hRf_pos,
      hK1 := hK1, hK_af := hK_af, hK_lim := hK_lim, hK_CD := hK_CD,
      hK2 := hK2, hK2_le_Cpre := hK2_le_Cpre, hCpre_gt_CD := hCpre_gt_CD,
      hskew := hskew, hRRt := hRRt, hRtR := hRtR, hRt_orth := hRt_orth,
      hΩ_conj := hΩ_conj, hΩ_entry_le1 := hΩ_entry_le1, hnorm_Rt := hnorm_Rt,
      hR_det_cases := hR_det_cases, hε_z_def := rfl, hε_z_cases := hε_z_cases,
      hσ_end_eq := hσ_end_eq, hRf_sub_out₀ := hRf_sub_out₀, hinj_sub_end := hinj_sub_end,
      hRf_max_R₀ := le_trans (le_max_left _ _) (le_max_right _ _),
      hRf_max_Caf := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      hRf_max_Cpre := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      hΨ_align_inv_cd_out₀ := hΨ_align_inv_cd_out₀,
      hΨ_align_inv_maps_out₀ := hΨ_align_inv_maps_out₀,
      hy_lo_out₀ := fun w hw => by
        have h := (hinv_spec (R_align.transpose.mulVec w) (hmem_Rt.mp hw)).2.2.1
        rwa [hnorm_Rt] at h,
      hΦ_align_def := fun _ => rfl,
      hQf_open := hQf_open, hQf_sub_Qend := hQf_sub_Qend,
      hΦ_align_cd := hΦ_align_cd, hΦ_align_inv_cd := hΦ_align_inv_cd,
      hΦ_align_maps := hΦ_align_maps, hΦ_align_inv_maps := hΦ_align_inv_maps,
      hΦ_align_left := hΦ_align_left, hΦ_align_right := hΦ_align_right,
      hcovers_outer := hcovers_outer,
      hequiv_Φ := hequiv_Φ, hequiv_Φ_inv := hequiv_Φ_inv, haxis_iff := haxis_iff,
      hfderiv_Ψ_align_inv := hfderiv_Ψ_align_inv,
      hfderiv_Ψ_align_inv_le2 := hfderiv_Ψ_align_inv_le2,
      hZ_end_spatial_eq := hZ_end_spatial_eq,
      hZ_end_zero_bound := hZ_end_zero_bound,
      hΩ_deriv := hΩ_deriv, hZ0_deriv := hZ0_deriv }⟩

private lemma aligned_setup_bounds_ABCD
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (B : AlignedSetup4 S A) {w : Vec3} (hw : w ∈ exteriorBall3 B.R_final) :
    let r_w : ℝ := euclidNorm3 w
    let ρ_w : ℝ := cylRadius3 w
    let x_ext : Vec4 := spacetimePoint4 0 (B.Φ_align w)
    let x_end : Vec4 := spacetimePoint4 0 (B.Ψ_align_inv w)
    let W2_end : Vec4 → ℝ :=
      orbitAreaInvariant4 stationaryVec4 (endKillingVec4 S A) (endMetric4 S)
    (|killingNorm4 stationaryVec4 S.toExterior.g x_ext - (-1)| ≤ B.C_pre / r_w) ∧
    (|bilinForm4 (S.toExterior.g x_ext) (stationaryVec4 x_ext) (A.Z x_ext)| ≤
      (B.C_pre / r_w ^ 2) * ρ_w) ∧
    (|killingNorm4 A.Z S.toExterior.g x_ext - ρ_w ^ 2| ≤ (B.C_pre / r_w) * ρ_w ^ 2) ∧
    (|orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g x_ext - ρ_w ^ 2| ≤
      (B.C_pre / r_w) * ρ_w ^ 2) ∧
    (|killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end| ≤ 2 * ρ_w ^ 2) ∧
    (|W2_end x_end - ρ_w ^ 2| ≤ (25000 * B.K_max ^ 2 / r_w) * ρ_w ^ 2) ∧
    (|covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0| ≤
      (126 * B.K_max / r_w ^ 2) * ρ_w) ∧
    (∀ k : Fin 3,
      |pderiv4 k.succ (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z 0) x_end| ≤
        65 * B.K_max / r_w ^ 2) := by
  rcases B with ⟨Ω_inf, R_align, C_lim, C_D, K_max, C_pre, R_inj, R_out₀, R_final,
    ε_z, σ_end, Q_final, Ψ_align_inv, Φ_align, Φ_align_inv,
    hClim_pos, hCD_pos, hCpre_pos, hRf_ge1, hRf_pos,
    hK1, hK_af, hK_lim, hK_CD, hK2, hK2_le_Cpre, hCpre_gt_CD,
    hskew, hRRt, hRtR, hRt_orth, hΩ_conj, hΩ_entry_le1, hnorm_Rt,
    hR_det_cases, hε_z_def, hε_z_cases, hσ_end_eq,
    hRf_sub_out₀, hinj_sub_end, hRf_max_R₀, hRf_max_Caf, hRf_max_Cpre,
    hΨ_align_inv_cd_out₀, hΨ_align_inv_maps_out₀, hy_lo_out₀, hΦ_align_def,
    hQf_open, hQf_sub_Qend, hΦ_align_cd, hΦ_align_inv_cd,
    hΦ_align_maps, hΦ_align_inv_maps, hΦ_align_left, hΦ_align_right,
    hcovers_outer, hequiv_Φ, hequiv_Φ_inv, haxis_iff,
    hfderiv_Ψ_align_inv, hfderiv_Ψ_align_inv_le2,
    hZ_end_spatial_eq, hZ_end_zero_bound, hΩ_deriv, hZ0_deriv⟩
  dsimp only at hw ⊢
  ·
    let r_w : ℝ := euclidNorm3 w
    let ρ_w : ℝ := cylRadius3 w
    let x_ext : Vec4 := spacetimePoint4 0 (Φ_align w)
    have hw₀ : w ∈ exteriorBall3 R_out₀ := hRf_sub_out₀ hw
    have hrw_gt : R_final < r_w := euclidNorm3_gt_of_mem_exteriorBall3 hRf_pos hw
    have hrw_ge1 : (1 : ℝ) ≤ r_w := le_trans hRf_ge1 (le_of_lt hrw_gt)
    have hrw_pos : 0 < r_w := lt_of_lt_of_le zero_lt_one hrw_ge1
    have hρ_nn : 0 ≤ ρ_w := cylRadius3_nonneg w
    have hρ_le_rw : ρ_w ≤ r_w := cylRadius3_le_euclidNorm3 w
    have hrw_gt_4Cpre : 4 * C_pre < r_w := by linarith [hRf_max_Cpre]
    have hrw_pow2 : r_w ≤ r_w ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_right hrw_ge1 (by linarith only [hrw_ge1])
    have hrw_pow4 : r_w ≤ r_w ^ 4 := by
      have h3 : (1 : ℝ) ≤ r_w ^ 3 := one_le_pow₀ hrw_ge1
      calc r_w = 1 * r_w := (one_mul _).symm
        _ ≤ r_w ^ 3 * r_w := mul_le_mul_of_nonneg_right h3 (by linarith only [hrw_ge1])
        _ = r_w ^ 4 := by ring
    let y : Vec3 := Ψ_align_inv w
    let x_end : Vec4 := spacetimePoint4 0 y
    let U_end : Set Vec4 := stationaryCylinder4 (exteriorBall3 S.R_end)
    have hU_open : IsOpen U_end := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
    have hy_inj : y ∈ exteriorBall3 R_inj := hΨ_align_inv_maps_out₀ hw₀
    have hy_end : y ∈ exteriorBall3 S.R_end := hinj_sub_end hy_inj
    have hx_end_U : x_end ∈ U_end := by
      change spatialProj4 x_end ∈ exteriorBall3 S.R_end
      rwa [spatialProj4_spacetimePoint4]
    have hy_lo : (2 / 3 : ℝ) * r_w ≤ euclidNorm3 y := hy_lo_out₀ w hw₀
    have hy_pos : 0 < euclidNorm3 y := by linarith
    have hy_ge_R₀ : asymptoticKillingRadius S ≤ euclidNorm3 y := by linarith [hRf_max_R₀]
    have hCaf_small : S.C_af / euclidNorm3 y ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ hy_pos (by norm_num : (0 : ℝ) < 2000)]
      linarith [hRf_max_Caf]
    have hx_ext_eq : x_ext = spacetimePoint4 0 (S.Φ_end y) := by dsimp [x_ext, y]; rw [hΦ_align_def w]
    have hinv_eq := end_killing_invariants_eq_exterior4 S A hy_end
    rw [← hx_ext_eq] at hinv_eq
    have hdecay := S.asymptotic_flatness_decay x_end hx_end_U
    have hr_sp : euclidNorm3 (spatialProj4 x_end) = euclidNorm3 y := by
      rw [spatialProj4_spacetimePoint4]
    -- Metric & derivative bounds at `x_end`:
    have hg_diff : ∀ μ ν : Fin 4,
        |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| ≤ 2 * K_max / r_w := by
      intro μ ν
      have h1 := hdecay.1 μ ν; rw [hr_sp] at h1
      calc |endMetric4 S x_end μ ν - minkowskiMat4 μ ν|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity) hy_lo)
        _ = (3 / 2 : ℝ) * S.C_af / r_w := by ring
        _ ≤ 2 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    have hg_le2 : ∀ μ ν : Fin 4, |endMetric4 S x_end μ ν| ≤ 2 := by
      intro μ ν
      have h1 := hdecay.1 μ ν; rw [hr_sp] at h1
      have h2 : |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| ≤ 1 / 2000 :=
        le_trans h1 hCaf_small
      have hη : |minkowskiMat4 μ ν| ≤ 1 := by
        fin_cases μ <;> fin_cases ν <;> simp [minkowskiMat4, Matrix.diagonal]
      have hsp : endMetric4 S x_end μ ν =
          minkowskiMat4 μ ν + (endMetric4 S x_end μ ν - minkowskiMat4 μ ν) := by ring
      calc |endMetric4 S x_end μ ν|
          ≤ |minkowskiMat4 μ ν| + |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| := by
            conv_lhs => rw [hsp]
            exact abs_add_le _ _
        _ ≤ 2 := by linarith
    have hg0i_le : ∀ i : Fin 3,
        |endMetric4 S x_end 0 i.succ| ≤ 3 * K_max / r_w ^ 2 := by
      intro i
      have h1 := hdecay.2.1 i; rw [hr_sp] at h1
      calc |endMetric4 S x_end 0 i.succ|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * S.C_af / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpg_le : ∀ (k : Fin 3) (μ ν : Fin 4),
        |pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end| ≤ 3 * K_max / r_w ^ 2 := by
      intro k μ ν
      have h1 := hdecay.2.2.1 k μ ν; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * S.C_af / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpg0i_le : ∀ (k i : Fin 3),
        |pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end| ≤ 4 * K_max / r_w ^ 3 := by
      intro k i
      have h1 := hdecay.2.2.2.1 k i; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 3 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 3))
        _ = (27 / 8 : ℝ) * S.C_af / r_w ^ 3 := by ring
        _ ≤ 4 * K_max / r_w ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hg_symm_on : ∀ z ∈ U_end, ∀ μ ν : Fin 4, endMetric4 S z μ ν = endMetric4 S z ν μ := by
      intro z hz μ ν
      have hFz_Ω : stationaryEndMap4 S.τ_end S.Φ_end z ∈
          stationaryCylinder4 S.toExterior.Ω₃ :=
        S.toExterior.Q_sub_Ω₃ (S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hz))
      have hsymm := isSymm_pullbackSym2_4 (S.toExterior.vacuum.lorentzian _ hFz_Ω).symm
      have htr := congr_fun (congr_fun hsymm ν) μ
      rw [Matrix.transpose_apply] at htr
      exact htr
    -- Killing vector & derivative bounds at `x_end`:
    let u_rot : Vec3 := R_align.transpose.mulVec (rotGenVec3 w)
    have hu_rot_norm : euclidNorm3 u_rot = ρ_w := by
      dsimp [u_rot]; rw [hnorm_Rt, euclidNorm3_rotGenVec3]
    have hu_rot_sq : euclidNormSq3 u_rot = ρ_w ^ 2 := by
      rw [← sq_euclidNorm3, hu_rot_norm]
    let Z_sp : Vec3 := fun i => endKillingVec4 S A x_end i.succ
    have hZ_sp_approx : euclidNorm3 (Z_sp - u_rot) ≤ (3 * K_max / r_w) * ρ_w := by
      have h1 := hfderiv_Ψ_align_inv w hw₀ (rotGenVec3 w)
      rw [← hZ_end_spatial_eq w hw, euclidNorm3_rotGenVec3] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hrw_pos.le) hρ_nn)
    have hZ_sp_le2 : euclidNorm3 Z_sp ≤ 2 * ρ_w := by
      have h6CD : 6 * C_D ≤ r_w := by linarith [hCpre_gt_CD]
      dsimp only [ρ_w]
      rw [show Z_sp = fderiv ℝ Ψ_align_inv w (rotGenVec3 w) from hZ_end_spatial_eq w hw,
          ← euclidNorm3_rotGenVec3 w]
      exact hfderiv_Ψ_align_inv_le2 w hw₀ h6CD (rotGenVec3 w)
    have hZ_sp_coord_le : ∀ i : Fin 3, |Z_sp i| ≤ 2 * ρ_w :=
      fun i => le_trans (coord_abs_le_euclidNorm3 Z_sp i) hZ_sp_le2
    have hZ0_le : |endKillingVec4 S A x_end 0| ≤ (54 * K_max / r_w ^ 2) * ρ_w :=
      le_trans (hZ_end_zero_bound w hw)
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (by positivity)) hρ_nn)
    have hZ_all_le2 : ∀ μ : Fin 4, |endKillingVec4 S A x_end μ| ≤ 2 * ρ_w := by
      intro μ; refine Fin.cases ?_ hZ_sp_coord_le μ
      have h54 : 54 * K_max / r_w ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2]
      exact le_trans hZ0_le (mul_le_mul_of_nonneg_right h54 hρ_nn)
    have hpZ_sp_diff : ∀ i k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| ≤
          2 * K_max / r_w := by
      intro i k
      have h1 := hΩ_deriv x_end (by rwa [hr_sp]) i k; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k|
          ≤ C_lim / ((2 / 3 : ℝ) * r_w) :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt hClim_pos) (by positivity) hy_lo)
        _ = (3 / 2 : ℝ) * C_lim / r_w := by ring
        _ ≤ 2 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    have hpZ_sp_le3 : ∀ i k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end| ≤ 3 := by
      intro i k
      have h2K : 2 * K_max / r_w ≤ 2 := by
        rw [div_le_iff₀ hrw_pos]
        have : 2 * K_max ≤ C_pre := by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
        linarith
      have hb := le_trans (hpZ_sp_diff i k) h2K
      have hΩ1 := hΩ_entry_le1 i k
      have hsp : pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end =
          Ω_inf i k + (pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k) := by
        ring
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end|
          ≤ |Ω_inf i k| +
            |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| := by
            conv_lhs => rw [hsp]
            exact abs_add_le _ _
        _ ≤ 3 := by linarith
    have hpZ0_le : ∀ k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end| ≤ 3 * K_max / r_w ^ 2 := by
      intro k
      have h1 := hZ0_deriv x_end (by rwa [hr_sp]) k; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end|
          ≤ C_lim / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt hClim_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * C_lim / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)

    -- (A) `stationary_norm_bound`:
    have hA_bnd : |killingNorm4 stationaryVec4 S.toExterior.g x_ext - (-1)| ≤ C_pre / r_w := by
      rw [← hinv_eq.2.1]
      have hTT : killingNorm4 stationaryVec4 (endMetric4 S) x_end = endMetric4 S x_end 0 0 := by
        unfold killingNorm4 quadForm4 bilinForm4; simp [stationaryVec4, basisVec4_apply]
      rw [hTT]
      have hb := hg_diff 0 0
      rw [show minkowskiMat4 0 0 = -1 from rfl] at hb
      exact le_trans hb (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le)
    -- (B) `mixed_gram_bound` (`g_end(T, Z_end) = covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0`):
    have hlow0_le :
        |covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0| ≤
          (126 * K_max / r_w ^ 2) * ρ_w := by
      unfold covectorLower4
      rw [Fin.sum_univ_succ]
      have ht1 : |endMetric4 S x_end 0 0 * endKillingVec4 S A x_end 0| ≤
          (108 * K_max / r_w ^ 2) * ρ_w := by
        rw [abs_mul]
        calc |endMetric4 S x_end 0 0| * |endKillingVec4 S A x_end 0|
            ≤ 2 * ((54 * K_max / r_w ^ 2) * ρ_w) :=
              mul_le_mul (hg_le2 0 0) hZ0_le (abs_nonneg _) (by norm_num)
          _ = (108 * K_max / r_w ^ 2) * ρ_w := by ring
      have ht2 : |∑ i : Fin 3, endMetric4 S x_end 0 i.succ * endKillingVec4 S A x_end i.succ| ≤
          (18 * K_max / r_w ^ 2) * ρ_w := by
        calc |∑ i : Fin 3, endMetric4 S x_end 0 i.succ * endKillingVec4 S A x_end i.succ|
            ≤ ∑ i : Fin 3, |endMetric4 S x_end 0 i.succ * endKillingVec4 S A x_end i.succ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 3, ((3 * K_max / r_w ^ 2) * (2 * ρ_w)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hg0i_le i) (hZ_sp_coord_le i) (abs_nonneg _) (by positivity)
          _ = (18 * K_max / r_w ^ 2) * ρ_w := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      calc |endMetric4 S x_end 0 0 * endKillingVec4 S A x_end 0 +
              ∑ i : Fin 3, endMetric4 S x_end 0 i.succ * endKillingVec4 S A x_end i.succ|
          ≤ |endMetric4 S x_end 0 0 * endKillingVec4 S A x_end 0| +
            |∑ i : Fin 3, endMetric4 S x_end 0 i.succ * endKillingVec4 S A x_end i.succ| :=
            abs_add_le _ _
        _ ≤ (126 * K_max / r_w ^ 2) * ρ_w := by
            have : (108 * K_max / r_w ^ 2) * ρ_w + (18 * K_max / r_w ^ 2) * ρ_w =
                (126 * K_max / r_w ^ 2) * ρ_w := by ring
            linarith
    have hTZ_eq_low0 :
        bilinForm4 (endMetric4 S x_end) (stationaryVec4 x_end) (endKillingVec4 S A x_end) =
          covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0 := by
      unfold bilinForm4 covectorLower4
      simp [stationaryVec4, basisVec4_apply]
    have hB_bnd :
        |bilinForm4 (S.toExterior.g x_ext) (stationaryVec4 x_ext) (A.Z x_ext)| ≤
          (C_pre / r_w ^ 2) * ρ_w := by
      rw [← hinv_eq.2.2.1, hTZ_eq_low0]
      exact le_trans hlow0_le
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) (by positivity)) hρ_nn)
    -- (C) `axial_norm_bound`:
    have hZZ_raw :
        |killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end - ρ_w ^ 2| ≤
          (8000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
      have hdecomp :
          killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end - ρ_w ^ 2 =
          (euclidNormSq3 Z_sp - ρ_w ^ 2) +
          (∑ i : Fin 3, ∑ j : Fin 3,
            (endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp i * Z_sp j) +
          (endMetric4 S x_end 0 0 * (endKillingVec4 S A x_end 0) ^ 2 +
            2 * endKillingVec4 S A x_end 0 * ∑ i : Fin 3, endMetric4 S x_end 0 i.succ * Z_sp i) := by
        unfold killingNorm4 quadForm4 bilinForm4 euclidNormSq3
        have hs : ∀ i : Fin 3, endMetric4 S x_end i.succ 0 = endMetric4 S x_end 0 i.succ :=
          fun i => hg_symm_on x_end hx_end_U i.succ 0
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, minkowskiMat4, Matrix.diagonal,
          Z_sp, Fin.isValue]
        rw [show endMetric4 S x_end 1 0 = endMetric4 S x_end 0 1 from hs 0,
            show endMetric4 S x_end 2 0 = endMetric4 S x_end 0 2 from hs 1,
            show endMetric4 S x_end 3 0 = endMetric4 S x_end 0 3 from hs 2]
        norm_num; ring
      rw [hdecomp]
      have hp1 : |euclidNormSq3 Z_sp - ρ_w ^ 2| ≤ (27 * K_max / r_w) * ρ_w ^ 2 := by
        conv_lhs => rw [← hu_rot_sq]
        have hident : euclidNormSq3 Z_sp - euclidNormSq3 u_rot =
            ∑ i : Fin 3, (Z_sp i - u_rot i) * (Z_sp i + u_rot i) := by
          unfold euclidNormSq3; simp only [Fin.sum_univ_three]; ring
        rw [hident]
        calc |∑ i : Fin 3, (Z_sp i - u_rot i) * (Z_sp i + u_rot i)|
            ≤ ∑ i : Fin 3, |(Z_sp i - u_rot i) * (Z_sp i + u_rot i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 3, (((3 * K_max / r_w) * ρ_w) * (3 * ρ_w)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have h1 : |Z_sp i - u_rot i| ≤ (3 * K_max / r_w) * ρ_w :=
                le_trans (coord_abs_le_euclidNorm3 (Z_sp - u_rot) i) hZ_sp_approx
              have h2 : |Z_sp i + u_rot i| ≤ 3 * ρ_w := by
                have hu_i : |u_rot i| ≤ ρ_w := by
                  rw [← hu_rot_norm]; exact coord_abs_le_euclidNorm3 u_rot i
                linarith [abs_add_le (Z_sp i) (u_rot i), hZ_sp_coord_le i]
              exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = (27 * K_max / r_w) * ρ_w ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have hp2 :
          |∑ i : Fin 3, ∑ j : Fin 3,
            (endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp i * Z_sp j| ≤
          (72 * K_max / r_w) * ρ_w ^ 2 := by
        calc |∑ i : Fin 3, ∑ j : Fin 3,
              (endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp i * Z_sp j|
            ≤ ∑ i : Fin 3, ∑ j : Fin 3,
                |(endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp i * Z_sp j| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ((2 * K_max / r_w) * (2 * ρ_w) * (2 * ρ_w)) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              exact mul_le_mul
                (mul_le_mul (hg_diff i.succ j.succ) (hZ_sp_coord_le i) (abs_nonneg _) (by positivity))
                (hZ_sp_coord_le j) (abs_nonneg _) (by positivity)
          _ = (72 * K_max / r_w) * ρ_w ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
      have hp3 :
          |endMetric4 S x_end 0 0 * (endKillingVec4 S A x_end 0) ^ 2 +
            2 * endKillingVec4 S A x_end 0 * ∑ i : Fin 3, endMetric4 S x_end 0 i.succ * Z_sp i| ≤
          (7800 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
        have hZ0_sq : (endKillingVec4 S A x_end 0) ^ 2 ≤
            (2916 * K_max ^ 2 / r_w ^ 4) * ρ_w ^ 2 := by
          have hsq := sq_le_sq' (by linarith [(abs_le.mp hZ0_le).1, hK1, hρ_nn])
            (abs_le.mp hZ0_le).2
          calc (endKillingVec4 S A x_end 0) ^ 2
              ≤ ((54 * K_max / r_w ^ 2) * ρ_w) ^ 2 := hsq
            _ = (2916 * K_max ^ 2 / r_w ^ 4) * ρ_w ^ 2 := by ring
        have h3a : |endMetric4 S x_end 0 0 * (endKillingVec4 S A x_end 0) ^ 2| ≤
            (5832 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (endKillingVec4 S A x_end 0))]
          calc |endMetric4 S x_end 0 0| * (endKillingVec4 S A x_end 0) ^ 2
              ≤ 2 * ((2916 * K_max ^ 2 / r_w ^ 4) * ρ_w ^ 2) :=
                mul_le_mul (hg_le2 0 0) hZ0_sq (sq_nonneg _) (by norm_num)
            _ = (5832 * K_max ^ 2 / r_w ^ 4) * ρ_w ^ 2 := by ring
            _ ≤ (5832 * K_max ^ 2 / r_w) * ρ_w ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left (by positivity) hrw_pos hrw_pow4) (sq_nonneg ρ_w)
        have hsum_0i : |∑ i : Fin 3, endMetric4 S x_end 0 i.succ * Z_sp i| ≤
            (18 * K_max / r_w ^ 2) * ρ_w := by
          calc |∑ i : Fin 3, endMetric4 S x_end 0 i.succ * Z_sp i|
              ≤ ∑ i : Fin 3, |endMetric4 S x_end 0 i.succ * Z_sp i| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin 3, ((3 * K_max / r_w ^ 2) * (2 * ρ_w)) := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul]
                exact mul_le_mul (hg0i_le i) (hZ_sp_coord_le i) (abs_nonneg _) (by positivity)
            _ = (18 * K_max / r_w ^ 2) * ρ_w := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        have h3b : |2 * endKillingVec4 S A x_end 0 *
            ∑ i : Fin 3, endMetric4 S x_end 0 i.succ * Z_sp i| ≤
            (1944 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |endKillingVec4 S A x_end 0| *
                |∑ i : Fin 3, endMetric4 S x_end 0 i.succ * Z_sp i|
              ≤ 2 * ((54 * K_max / r_w ^ 2) * ρ_w) * ((18 * K_max / r_w ^ 2) * ρ_w) := by
                have hm1 := mul_le_mul_of_nonneg_left hZ0_le (by norm_num : (0 : ℝ) ≤ 2)
                exact mul_le_mul hm1 hsum_0i (abs_nonneg _) (by positivity)
            _ = (1944 * K_max ^ 2 / r_w ^ 4) * ρ_w ^ 2 := by ring
            _ ≤ (1944 * K_max ^ 2 / r_w) * ρ_w ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left (by positivity) hrw_pos hrw_pow4) (sq_nonneg ρ_w)
        calc |endMetric4 S x_end 0 0 * (endKillingVec4 S A x_end 0) ^ 2 +
                2 * endKillingVec4 S A x_end 0 * ∑ i : Fin 3, endMetric4 S x_end 0 i.succ * Z_sp i|
            ≤ |endMetric4 S x_end 0 0 * (endKillingVec4 S A x_end 0) ^ 2| +
              |2 * endKillingVec4 S A x_end 0 *
                ∑ i : Fin 3, endMetric4 S x_end 0 i.succ * Z_sp i| := abs_add_le _ _
          _ ≤ (7800 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
              have : (5832 * K_max ^ 2 / r_w) * ρ_w ^ 2 + (1944 * K_max ^ 2 / r_w) * ρ_w ^ 2 =
                  (7776 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by ring
              have hle78 : 7776 * K_max ^ 2 / r_w ≤ 7800 * K_max ^ 2 / r_w :=
                div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le
              linarith [mul_le_mul_of_nonneg_right hle78 (sq_nonneg ρ_w)]
      have htot : (27 * K_max / r_w) * ρ_w ^ 2 + (72 * K_max / r_w) * ρ_w ^ 2 +
          (7800 * K_max ^ 2 / r_w) * ρ_w ^ 2 ≤ (8000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
        have h1 : (27 * K_max / r_w) * ρ_w ^ 2 + (72 * K_max / r_w) * ρ_w ^ 2 +
            (7800 * K_max ^ 2 / r_w) * ρ_w ^ 2 =
            ((99 * K_max + 7800 * K_max ^ 2) / r_w) * ρ_w ^ 2 := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) (sq_nonneg ρ_w)
      linarith [abs_add_le
        ((euclidNormSq3 Z_sp - ρ_w ^ 2) +
          ∑ i : Fin 3, ∑ j : Fin 3,
            (endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp i * Z_sp j)
        (endMetric4 S x_end 0 0 * (endKillingVec4 S A x_end 0) ^ 2 +
          2 * endKillingVec4 S A x_end 0 * ∑ i : Fin 3, endMetric4 S x_end 0 i.succ * Z_sp i),
        abs_add_le (euclidNormSq3 Z_sp - ρ_w ^ 2)
          (∑ i : Fin 3, ∑ j : Fin 3,
            (endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp i * Z_sp j)]
    have hC_bnd : |killingNorm4 A.Z S.toExterior.g x_ext - ρ_w ^ 2| ≤ (C_pre / r_w) * ρ_w ^ 2 := by
      rw [← hinv_eq.1]
      exact le_trans hZZ_raw
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) (sq_nonneg ρ_w))
    -- (D) `orbit_area_bound`:
    have hZZ_le2 : |killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end| ≤ 2 * ρ_w ^ 2 := by
      have h8000 : 8000 * K_max ^ 2 / r_w ≤ 1 := by
        rw [div_le_one hrw_pos]; linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
      have hb := le_trans hZZ_raw (mul_le_mul_of_nonneg_right h8000 (sq_nonneg ρ_w))
      rw [abs_le]
      exact ⟨by linarith [(abs_le.mp hb).1, sq_nonneg ρ_w],
             by linarith [(abs_le.mp hb).2, sq_nonneg ρ_w]⟩
    have hW2_raw :
        |orbitAreaInvariant4 stationaryVec4 (endKillingVec4 S A) (endMetric4 S) x_end - ρ_w ^ 2| ≤
          (25000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
      unfold orbitAreaInvariant4
      have hTT : killingNorm4 stationaryVec4 (endMetric4 S) x_end = endMetric4 S x_end 0 0 := by
        unfold killingNorm4 quadForm4 bilinForm4; simp [stationaryVec4, basisVec4_apply]
      rw [hTZ_eq_low0, hTT]
      have hsplit :
          (covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0) ^ 2 -
            endMetric4 S x_end 0 0 * killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end -
            ρ_w ^ 2 =
          (covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0) ^ 2 +
          (-(endMetric4 S x_end 0 0 - (-1)) *
              killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end +
            (killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end - ρ_w ^ 2)) := by ring
      rw [hsplit]
      have h1 : |(covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0) ^ 2| ≤
          (15876 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        have hsq := sq_le_sq' (by linarith [(abs_le.mp hlow0_le).1, hK1, hρ_nn])
          (abs_le.mp hlow0_le).2
        calc (covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0) ^ 2
            ≤ ((126 * K_max / r_w ^ 2) * ρ_w) ^ 2 := hsq
          _ = (15876 * K_max ^ 2 / r_w ^ 4) * ρ_w ^ 2 := by ring
          _ ≤ (15876 * K_max ^ 2 / r_w) * ρ_w ^ 2 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) hrw_pos hrw_pow4) (sq_nonneg ρ_w)
      have h2 : |-(endMetric4 S x_end 0 0 - (-1)) *
          killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end| ≤
          (4 * K_max / r_w) * ρ_w ^ 2 := by
        rw [abs_mul, abs_neg]
        have hg00 := hg_diff 0 0; rw [show minkowskiMat4 0 0 = -1 from rfl] at hg00
        calc |endMetric4 S x_end 0 0 - (-1)| *
              |killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end|
            ≤ (2 * K_max / r_w) * (2 * ρ_w ^ 2) :=
              mul_le_mul hg00 hZZ_le2 (abs_nonneg _) (by positivity)
          _ = (4 * K_max / r_w) * ρ_w ^ 2 := by ring
      have htot : (15876 * K_max ^ 2 / r_w) * ρ_w ^ 2 + (4 * K_max / r_w) * ρ_w ^ 2 +
          (8000 * K_max ^ 2 / r_w) * ρ_w ^ 2 ≤ (25000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
        have hsum_eq : (15876 * K_max ^ 2 / r_w) * ρ_w ^ 2 + (4 * K_max / r_w) * ρ_w ^ 2 +
            (8000 * K_max ^ 2 / r_w) * ρ_w ^ 2 =
            ((23876 * K_max ^ 2 + 4 * K_max) / r_w) * ρ_w ^ 2 := by ring
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) (sq_nonneg ρ_w)
      linarith [abs_add_le
        ((covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0) ^ 2)
        (-(endMetric4 S x_end 0 0 - (-1)) *
            killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end +
          (killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end - ρ_w ^ 2)),
        abs_add_le
          (-(endMetric4 S x_end 0 0 - (-1)) *
            killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end)
          (killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end - ρ_w ^ 2)]
    have hD_bnd :
        |orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g x_ext - ρ_w ^ 2| ≤
          (C_pre / r_w) * ρ_w ^ 2 := by
      rw [← hinv_eq.2.2.2.1]
      exact le_trans hW2_raw
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) (sq_nonneg ρ_w))
    -- Derivatives of `covectorLower4` at `x_end` (used across `(E)`, `(F)`, `(G)`!):
    have hg_d : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => endMetric4 S z μ ν) x_end :=
      fun μ ν => (((contDiffOn_endMetric4_entry S μ ν).contDiffAt
        (hU_open.mem_nhds hx_end_U)).of_le (by simp)).differentiableAt one_ne_zero
    have hZ_d : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z => endKillingVec4 S A z ν) x_end :=
      fun ν => ((((isKillingField4_endKillingVec4 S A).smooth ν).contDiffAt
        (hU_open.mem_nhds hx_end_U)).of_le (by simp)).differentiableAt one_ne_zero
    have hZ0_le1 : |endKillingVec4 S A x_end 0| ≤ 1 := by
      have h1 : (54 * K_max / r_w ^ 2) * ρ_w ≤ 54 * K_max / r_w := by
        calc (54 * K_max / r_w ^ 2) * ρ_w
            ≤ (54 * K_max / r_w ^ 2) * r_w :=
              mul_le_mul_of_nonneg_left hρ_le_rw (by positivity)
          _ = 54 * K_max / r_w := by field_simp [ne_of_gt hrw_pos]
      have h2 : 54 * K_max / r_w ≤ 1 := by
        rw [div_le_one hrw_pos]; linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
      exact le_trans hZ0_le (le_trans h1 h2)
    have hp_low0_le : ∀ k : Fin 3,
        |pderiv4 k.succ (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z 0) x_end| ≤
          65 * K_max / r_w ^ 2 := by
      intro k
      unfold covectorLower4
      rw [pderiv4_sum Finset.univ (fun ν _ => (hg_d 0 ν).fun_mul (hZ_d ν)) k.succ]
      have hpmul : ∀ ν : Fin 4,
          pderiv4 k.succ (fun z => endMetric4 S z 0 ν * endKillingVec4 S A z ν) x_end =
            pderiv4 k.succ (fun z => endMetric4 S z 0 ν) x_end * endKillingVec4 S A x_end ν +
            endMetric4 S x_end 0 ν * pderiv4 k.succ (fun z => endKillingVec4 S A z ν) x_end :=
        fun ν => pderiv4_mul (hg_d 0 ν) (hZ_d ν) k.succ
      simp_rw [hpmul]
      rw [Fin.sum_univ_succ]
      have h0 : |pderiv4 k.succ (fun z => endMetric4 S z 0 0) x_end *
            endKillingVec4 S A x_end 0 +
          endMetric4 S x_end 0 0 *
            pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end| ≤
          9 * K_max / r_w ^ 2 := by
        have h0a : |pderiv4 k.succ (fun z => endMetric4 S z 0 0) x_end *
            endKillingVec4 S A x_end 0| ≤ 3 * K_max / r_w ^ 2 := by
          rw [abs_mul]
          calc |pderiv4 k.succ (fun z => endMetric4 S z 0 0) x_end| *
                |endKillingVec4 S A x_end 0|
              ≤ (3 * K_max / r_w ^ 2) * 1 :=
                mul_le_mul (hpg_le k 0 0) hZ0_le1 (abs_nonneg _) (by positivity)
            _ = 3 * K_max / r_w ^ 2 := by ring
        have h0b : |endMetric4 S x_end 0 0 *
            pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end| ≤ 6 * K_max / r_w ^ 2 := by
          rw [abs_mul]
          calc |endMetric4 S x_end 0 0| *
                |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end|
              ≤ 2 * (3 * K_max / r_w ^ 2) :=
                mul_le_mul (hg_le2 0 0) (hpZ0_le k) (abs_nonneg _) (by norm_num)
            _ = 6 * K_max / r_w ^ 2 := by ring
        have hsum9 : 3 * K_max / r_w ^ 2 + 6 * K_max / r_w ^ 2 = 9 * K_max / r_w ^ 2 := by ring
        linarith [abs_add_le
          (pderiv4 k.succ (fun z => endMetric4 S z 0 0) x_end * endKillingVec4 S A x_end 0)
          (endMetric4 S x_end 0 0 * pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end)]
      have hsp_sum :
          |∑ i : Fin 3,
            (pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end *
              endKillingVec4 S A x_end i.succ +
            endMetric4 S x_end 0 i.succ *
              pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end)| ≤
          51 * K_max / r_w ^ 2 := by
        calc _ ≤ ∑ i : Fin 3,
                  |pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end *
                    endKillingVec4 S A x_end i.succ +
                  endMetric4 S x_end 0 i.succ *
                    pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 3, (17 * K_max / r_w ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hia : |pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end *
                  endKillingVec4 S A x_end i.succ| ≤ 8 * K_max / r_w ^ 2 := by
                rw [abs_mul]
                calc |pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end| *
                      |endKillingVec4 S A x_end i.succ|
                    ≤ (4 * K_max / r_w ^ 3) * (2 * r_w) :=
                      mul_le_mul (hpg0i_le k i) (le_trans (hZ_sp_coord_le i) (by linarith))
                        (abs_nonneg _) (by positivity)
                  _ = 8 * K_max / r_w ^ 2 := by field_simp [ne_of_gt hrw_pos]; ring
              have hib : |endMetric4 S x_end 0 i.succ *
                  pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end| ≤
                  9 * K_max / r_w ^ 2 := by
                rw [abs_mul]
                calc |endMetric4 S x_end 0 i.succ| *
                      |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end|
                    ≤ (3 * K_max / r_w ^ 2) * 3 :=
                      mul_le_mul (hg0i_le i) (hpZ_sp_le3 i k) (abs_nonneg _) (by positivity)
                  _ = 9 * K_max / r_w ^ 2 := by ring
              have h17 : 8 * K_max / r_w ^ 2 + 9 * K_max / r_w ^ 2 = 17 * K_max / r_w ^ 2 := by ring
              linarith [abs_add_le
                (pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end *
                  endKillingVec4 S A x_end i.succ)
                (endMetric4 S x_end 0 i.succ *
                  pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end)]
          _ = 51 * K_max / r_w ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have h60 : 9 * K_max / r_w ^ 2 + 51 * K_max / r_w ^ 2 ≤ 65 * K_max / r_w ^ 2 := by
        have h60eq : 9 * K_max / r_w ^ 2 + 51 * K_max / r_w ^ 2 = 60 * K_max / r_w ^ 2 := by ring
        rw [h60eq]
        exact div_le_div_of_nonneg_right (by linarith only [hK1]) (by positivity)
      linarith [abs_add_le
        (pderiv4 k.succ (fun z => endMetric4 S z 0 0) x_end * endKillingVec4 S A x_end 0 +
          endMetric4 S x_end 0 0 * pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end)
        (∑ i : Fin 3,
          (pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end *
            endKillingVec4 S A x_end i.succ +
          endMetric4 S x_end 0 i.succ *
            pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end))]
    exact ⟨hA_bnd, hB_bnd, hC_bnd, hD_bnd, hZZ_le2, hW2_raw, hlow0_le, hp_low0_le⟩

private lemma aligned_setup_bound_E
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (B : AlignedSetup4 S A) {w : Vec3} (hw : w ∈ exteriorBall3 B.R_final) :
    let r_w : ℝ := euclidNorm3 w
    let ρ_w : ℝ := cylRadius3 w
    let x_end : Vec4 := spacetimePoint4 0 (B.Ψ_align_inv w)
    let W2_end : Vec4 → ℝ :=
      orbitAreaInvariant4 stationaryVec4 (endKillingVec4 S A) (endMetric4 S)
    (∀ a : Fin 3,
      |fderiv ℝ (fun u => orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g
        (spacetimePoint4 0 (B.Φ_align u))) w (basisVec3 a) - 2 * (![w 0, w 1, 0] a)| ≤
        (B.C_pre / r_w) * ρ_w) ∧
    (∀ k : Fin 3,
      |pderiv4 k.succ W2_end x_end - 2 * (B.R_align.transpose.mulVec ![w 0, w 1, 0]) k| ≤
        (20000 * B.K_max ^ 2 / r_w) * ρ_w) ∧
    (∀ k : Fin 3, |pderiv4 k.succ W2_end x_end| ≤ 3 * ρ_w) := by
  have hZZ_le2_0 := (aligned_setup_bounds_ABCD S A B hw).2.2.2.2.1
  obtain ⟨hlow0_le0, hp_low0_le0⟩ := (aligned_setup_bounds_ABCD S A B hw).2.2.2.2.2.2
  rcases B with ⟨Ω_inf, R_align, C_lim, C_D, K_max, C_pre, R_inj, R_out₀, R_final,
    ε_z, σ_end, Q_final, Ψ_align_inv, Φ_align, Φ_align_inv,
    hClim_pos, hCD_pos, hCpre_pos, hRf_ge1, hRf_pos,
    hK1, hK_af, hK_lim, hK_CD, hK2, hK2_le_Cpre, hCpre_gt_CD,
    hskew, hRRt, hRtR, hRt_orth, hΩ_conj, hΩ_entry_le1, hnorm_Rt,
    hR_det_cases, hε_z_def, hε_z_cases, hσ_end_eq,
    hRf_sub_out₀, hinj_sub_end, hRf_max_R₀, hRf_max_Caf, hRf_max_Cpre,
    hΨ_align_inv_cd_out₀, hΨ_align_inv_maps_out₀, hy_lo_out₀, hΦ_align_def,
    hQf_open, hQf_sub_Qend, hΦ_align_cd, hΦ_align_inv_cd,
    hΦ_align_maps, hΦ_align_inv_maps, hΦ_align_left, hΦ_align_right,
    hcovers_outer, hequiv_Φ, hequiv_Φ_inv, haxis_iff,
    hfderiv_Ψ_align_inv, hfderiv_Ψ_align_inv_le2,
    hZ_end_spatial_eq, hZ_end_zero_bound, hΩ_deriv, hZ0_deriv⟩
  dsimp only at hw hZZ_le2_0 hlow0_le0 hp_low0_le0 ⊢
  ·
    let r_w : ℝ := euclidNorm3 w
    let ρ_w : ℝ := cylRadius3 w
    let x_ext : Vec4 := spacetimePoint4 0 (Φ_align w)
    have hw₀ : w ∈ exteriorBall3 R_out₀ := hRf_sub_out₀ hw
    have hrw_gt : R_final < r_w := euclidNorm3_gt_of_mem_exteriorBall3 hRf_pos hw
    have hrw_ge1 : (1 : ℝ) ≤ r_w := le_trans hRf_ge1 (le_of_lt hrw_gt)
    have hrw_pos : 0 < r_w := lt_of_lt_of_le zero_lt_one hrw_ge1
    have hρ_nn : 0 ≤ ρ_w := cylRadius3_nonneg w
    have hρ_le_rw : ρ_w ≤ r_w := cylRadius3_le_euclidNorm3 w
    have hrw_gt_4Cpre : 4 * C_pre < r_w := by linarith [hRf_max_Cpre]
    have hrw_pow2 : r_w ≤ r_w ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_right hrw_ge1 (by linarith only [hrw_ge1])
    have hrw_pow4 : r_w ≤ r_w ^ 4 := by
      have h3 : (1 : ℝ) ≤ r_w ^ 3 := one_le_pow₀ hrw_ge1
      calc r_w = 1 * r_w := (one_mul _).symm
        _ ≤ r_w ^ 3 * r_w := mul_le_mul_of_nonneg_right h3 (by linarith only [hrw_ge1])
        _ = r_w ^ 4 := by ring
    let y : Vec3 := Ψ_align_inv w
    let x_end : Vec4 := spacetimePoint4 0 y
    let U_end : Set Vec4 := stationaryCylinder4 (exteriorBall3 S.R_end)
    have hU_open : IsOpen U_end := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
    have hy_inj : y ∈ exteriorBall3 R_inj := hΨ_align_inv_maps_out₀ hw₀
    have hy_end : y ∈ exteriorBall3 S.R_end := hinj_sub_end hy_inj
    have hx_end_U : x_end ∈ U_end := by
      change spatialProj4 x_end ∈ exteriorBall3 S.R_end
      rwa [spatialProj4_spacetimePoint4]
    have hy_lo : (2 / 3 : ℝ) * r_w ≤ euclidNorm3 y := hy_lo_out₀ w hw₀
    have hy_pos : 0 < euclidNorm3 y := by linarith
    have hy_ge_R₀ : asymptoticKillingRadius S ≤ euclidNorm3 y := by linarith [hRf_max_R₀]
    have hCaf_small : S.C_af / euclidNorm3 y ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ hy_pos (by norm_num : (0 : ℝ) < 2000)]
      linarith [hRf_max_Caf]
    have hx_ext_eq : x_ext = spacetimePoint4 0 (S.Φ_end y) := by dsimp [x_ext, y]; rw [hΦ_align_def w]
    have hinv_eq := end_killing_invariants_eq_exterior4 S A hy_end
    rw [← hx_ext_eq] at hinv_eq
    have hdecay := S.asymptotic_flatness_decay x_end hx_end_U
    have hr_sp : euclidNorm3 (spatialProj4 x_end) = euclidNorm3 y := by
      rw [spatialProj4_spacetimePoint4]
    -- Metric & derivative bounds at `x_end`:
    have hg_diff : ∀ μ ν : Fin 4,
        |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| ≤ 2 * K_max / r_w := by
      intro μ ν
      have h1 := hdecay.1 μ ν; rw [hr_sp] at h1
      calc |endMetric4 S x_end μ ν - minkowskiMat4 μ ν|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity) hy_lo)
        _ = (3 / 2 : ℝ) * S.C_af / r_w := by ring
        _ ≤ 2 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    have hg_le2 : ∀ μ ν : Fin 4, |endMetric4 S x_end μ ν| ≤ 2 := by
      intro μ ν
      have h1 := hdecay.1 μ ν; rw [hr_sp] at h1
      have h2 : |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| ≤ 1 / 2000 :=
        le_trans h1 hCaf_small
      have hη : |minkowskiMat4 μ ν| ≤ 1 := by
        fin_cases μ <;> fin_cases ν <;> simp [minkowskiMat4, Matrix.diagonal]
      have hsp : endMetric4 S x_end μ ν =
          minkowskiMat4 μ ν + (endMetric4 S x_end μ ν - minkowskiMat4 μ ν) := by ring
      calc |endMetric4 S x_end μ ν|
          ≤ |minkowskiMat4 μ ν| + |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| := by
            conv_lhs => rw [hsp]
            exact abs_add_le _ _
        _ ≤ 2 := by linarith
    have hg0i_le : ∀ i : Fin 3,
        |endMetric4 S x_end 0 i.succ| ≤ 3 * K_max / r_w ^ 2 := by
      intro i
      have h1 := hdecay.2.1 i; rw [hr_sp] at h1
      calc |endMetric4 S x_end 0 i.succ|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * S.C_af / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpg_le : ∀ (k : Fin 3) (μ ν : Fin 4),
        |pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end| ≤ 3 * K_max / r_w ^ 2 := by
      intro k μ ν
      have h1 := hdecay.2.2.1 k μ ν; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * S.C_af / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpg0i_le : ∀ (k i : Fin 3),
        |pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end| ≤ 4 * K_max / r_w ^ 3 := by
      intro k i
      have h1 := hdecay.2.2.2.1 k i; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 3 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 3))
        _ = (27 / 8 : ℝ) * S.C_af / r_w ^ 3 := by ring
        _ ≤ 4 * K_max / r_w ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hg_symm_on : ∀ z ∈ U_end, ∀ μ ν : Fin 4, endMetric4 S z μ ν = endMetric4 S z ν μ := by
      intro z hz μ ν
      have hFz_Ω : stationaryEndMap4 S.τ_end S.Φ_end z ∈
          stationaryCylinder4 S.toExterior.Ω₃ :=
        S.toExterior.Q_sub_Ω₃ (S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hz))
      have hsymm := isSymm_pullbackSym2_4 (S.toExterior.vacuum.lorentzian _ hFz_Ω).symm
      have htr := congr_fun (congr_fun hsymm ν) μ
      rw [Matrix.transpose_apply] at htr
      exact htr
    -- Killing vector & derivative bounds at `x_end`:
    let u_rot : Vec3 := R_align.transpose.mulVec (rotGenVec3 w)
    have hu_rot_norm : euclidNorm3 u_rot = ρ_w := by
      dsimp [u_rot]; rw [hnorm_Rt, euclidNorm3_rotGenVec3]
    have hu_rot_sq : euclidNormSq3 u_rot = ρ_w ^ 2 := by
      rw [← sq_euclidNorm3, hu_rot_norm]
    let Z_sp : Vec3 := fun i => endKillingVec4 S A x_end i.succ
    have hZ_sp_approx : euclidNorm3 (Z_sp - u_rot) ≤ (3 * K_max / r_w) * ρ_w := by
      have h1 := hfderiv_Ψ_align_inv w hw₀ (rotGenVec3 w)
      rw [← hZ_end_spatial_eq w hw, euclidNorm3_rotGenVec3] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hrw_pos.le) hρ_nn)
    have hZ_sp_le2 : euclidNorm3 Z_sp ≤ 2 * ρ_w := by
      have h6CD : 6 * C_D ≤ r_w := by linarith [hCpre_gt_CD]
      dsimp only [ρ_w]
      rw [show Z_sp = fderiv ℝ Ψ_align_inv w (rotGenVec3 w) from hZ_end_spatial_eq w hw,
          ← euclidNorm3_rotGenVec3 w]
      exact hfderiv_Ψ_align_inv_le2 w hw₀ h6CD (rotGenVec3 w)
    have hZ_sp_coord_le : ∀ i : Fin 3, |Z_sp i| ≤ 2 * ρ_w :=
      fun i => le_trans (coord_abs_le_euclidNorm3 Z_sp i) hZ_sp_le2
    have hZ0_le : |endKillingVec4 S A x_end 0| ≤ (54 * K_max / r_w ^ 2) * ρ_w :=
      le_trans (hZ_end_zero_bound w hw)
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (by positivity)) hρ_nn)
    have hZ_all_le2 : ∀ μ : Fin 4, |endKillingVec4 S A x_end μ| ≤ 2 * ρ_w := by
      intro μ; refine Fin.cases ?_ hZ_sp_coord_le μ
      have h54 : 54 * K_max / r_w ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2]
      exact le_trans hZ0_le (mul_le_mul_of_nonneg_right h54 hρ_nn)
    have hpZ_sp_diff : ∀ i k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| ≤
          2 * K_max / r_w := by
      intro i k
      have h1 := hΩ_deriv x_end (by rwa [hr_sp]) i k; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k|
          ≤ C_lim / ((2 / 3 : ℝ) * r_w) :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt hClim_pos) (by positivity) hy_lo)
        _ = (3 / 2 : ℝ) * C_lim / r_w := by ring
        _ ≤ 2 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    have hpZ_sp_le3 : ∀ i k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end| ≤ 3 := by
      intro i k
      have h2K : 2 * K_max / r_w ≤ 2 := by
        rw [div_le_iff₀ hrw_pos]
        have : 2 * K_max ≤ C_pre := by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
        linarith
      have hb := le_trans (hpZ_sp_diff i k) h2K
      have hΩ1 := hΩ_entry_le1 i k
      have hsp : pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end =
          Ω_inf i k + (pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k) := by
        ring
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end|
          ≤ |Ω_inf i k| +
            |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| := by
            conv_lhs => rw [hsp]
            exact abs_add_le _ _
        _ ≤ 3 := by linarith
    have hpZ0_le : ∀ k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end| ≤ 3 * K_max / r_w ^ 2 := by
      intro k
      have h1 := hZ0_deriv x_end (by rwa [hr_sp]) k; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end|
          ≤ C_lim / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt hClim_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * C_lim / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)

    have hZZ_le2 : |killingNorm4 (endKillingVec4 S A) (endMetric4 S) x_end| ≤ 2 * ρ_w ^ 2 :=
      hZZ_le2_0
    have hlow0_le : |covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0| ≤
        (126 * K_max / r_w ^ 2) * ρ_w := hlow0_le0
    have hp_low0_le : ∀ k : Fin 3,
        |pderiv4 k.succ (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z 0) x_end| ≤
          65 * K_max / r_w ^ 2 := hp_low0_le0
    have hg_d : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => endMetric4 S z μ ν) x_end :=
      fun μ ν => (((contDiffOn_endMetric4_entry S μ ν).contDiffAt
        (hU_open.mem_nhds hx_end_U)).of_le (by simp)).differentiableAt one_ne_zero
    have hZ_d : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z => endKillingVec4 S A z ν) x_end :=
      fun ν => ((((isKillingField4_endKillingVec4 S A).smooth ν).contDiffAt
        (hU_open.mem_nhds hx_end_U)).of_le (by simp)).differentiableAt one_ne_zero
    -- (E) `orbit_area_fderiv_bound` (via `pderiv4 k.succ W2_end x_end`):
    let W2_end : Vec4 → ℝ :=
      orbitAreaInvariant4 stationaryVec4 (endKillingVec4 S A) (endMetric4 S)
    let w_perp : Vec3 := ![w 0, w 1, 0]
    have hw_perp_norm : euclidNorm3 w_perp = ρ_w := by
      unfold euclidNorm3 euclidNormSq3 ρ_w cylRadius3
      simp [w_perp, Fin.sum_univ_three]
    have hΩt_urot : ∀ k : Fin 3,
        (∑ i : Fin 3, Ω_inf i k * u_rot i) = (R_align.transpose.mulVec w_perp) k := by
      have hmat : Ω_inf.transpose.mulVec u_rot = R_align.transpose.mulVec w_perp := by
        rw [hskew]
        have hΩ_eq : -Ω_inf = R_align.transpose * (-skewGen3) * R_align := by
          calc -Ω_inf
              = -(R_align.transpose * R_align * Ω_inf * (R_align.transpose * R_align)) := by
                rw [hRtR, Matrix.one_mul, Matrix.mul_one]
            _ = -(R_align.transpose * (R_align * Ω_inf * R_align.transpose) * R_align) := by
                simp only [Matrix.mul_assoc]
            _ = R_align.transpose * (-skewGen3) * R_align := by
                rw [hΩ_conj]; simp
        dsimp [u_rot]
        have hneg_mul : (-Ω_inf).mulVec (R_align.transpose.mulVec (rotGenVec3 w)) =
            (R_align.transpose * (-skewGen3) * R_align).mulVec
              (R_align.transpose.mulVec (rotGenVec3 w)) := by
          rw [hΩ_eq]
        rw [hneg_mul, Matrix.mulVec_mulVec]
        have hassoc : R_align.transpose * (-skewGen3) * R_align * R_align.transpose =
            R_align.transpose * (-skewGen3) := by
          calc R_align.transpose * (-skewGen3) * R_align * R_align.transpose
              = R_align.transpose * (-skewGen3) * (R_align * R_align.transpose) := by
                simp only [Matrix.mul_assoc]
            _ = R_align.transpose * (-skewGen3) := by rw [hRRt, Matrix.mul_one]
        rw [hassoc, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, neg_skewGen3_mulVec_rotGenVec3]
      intro k
      rw [← hmat]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hpW2_end_approx : ∀ k : Fin 3,
        |pderiv4 k.succ W2_end x_end - 2 * (R_align.transpose.mulVec w_perp) k| ≤
          (20000 * K_max ^ 2 / r_w) * ρ_w := by
      intro k
      -- Differentiate `W2_end z = (Z_♭ z 0) ^ 2 - g_{end, 00}(z) * ZZ(z)`:
      let low0_fn : Vec4 → ℝ :=
        fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z 0
      let TT_fn : Vec4 → ℝ := fun z => endMetric4 S z 0 0
      let ZZ_fn : Vec4 → ℝ := killingNorm4 (endKillingVec4 S A) (endMetric4 S)
      have hW2_fn_eq : W2_end = fun z => (low0_fn z) ^ 2 - TT_fn z * ZZ_fn z := by
        ext z
        unfold W2_end orbitAreaInvariant4 low0_fn TT_fn ZZ_fn killingNorm4 quadForm4 bilinForm4
          covectorLower4
        simp [stationaryVec4, basisVec4_apply]
      have hlow0_d : DifferentiableAt ℝ low0_fn x_end :=
        DifferentiableAt.fun_sum fun ν _ => (hg_d 0 ν).fun_mul (hZ_d ν)
      have hTT_d : DifferentiableAt ℝ TT_fn x_end := hg_d 0 0
      have hZZ_d : DifferentiableAt ℝ ZZ_fn x_end := by
        unfold ZZ_fn killingNorm4 quadForm4 bilinForm4
        exact DifferentiableAt.fun_sum fun μ _ =>
          DifferentiableAt.fun_sum fun ν _ => ((hZ_d μ).fun_mul (hg_d μ ν)).fun_mul (hZ_d ν)
      have hp_W2_split :
          pderiv4 k.succ W2_end x_end =
            2 * low0_fn x_end * pderiv4 k.succ low0_fn x_end -
            (pderiv4 k.succ TT_fn x_end * ZZ_fn x_end +
              TT_fn x_end * pderiv4 k.succ ZZ_fn x_end) := by
        rw [hW2_fn_eq]
        have hsq_eq : (fun z => (low0_fn z) ^ 2 - TT_fn z * ZZ_fn z) =
            fun z => low0_fn z * low0_fn z - TT_fn z * ZZ_fn z := by
          ext z; ring
        rw [hsq_eq]
        have hsub_pd : pderiv4 k.succ (fun z => low0_fn z * low0_fn z - TT_fn z * ZZ_fn z) x_end =
            pderiv4 k.succ (fun z => low0_fn z * low0_fn z) x_end -
              pderiv4 k.succ (fun z => TT_fn z * ZZ_fn z) x_end := by
          unfold pderiv4
          rw [fderiv_fun_sub (hlow0_d.fun_mul hlow0_d) (hTT_d.fun_mul hZZ_d)]
          rfl
        rw [hsub_pd, pderiv4_mul hlow0_d hlow0_d k.succ, pderiv4_mul hTT_d hZZ_d k.succ]
        ring
      -- Compute `pderiv4 k.succ ZZ_fn x_end`:
      have hp_ZZ_split :
          pderiv4 k.succ ZZ_fn x_end =
            (∑ μ : Fin 4, ∑ ν : Fin 4,
              endKillingVec4 S A x_end μ *
                pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end *
                endKillingVec4 S A x_end ν) +
            2 * (∑ μ : Fin 4, ∑ ν : Fin 4,
              pderiv4 k.succ (fun z => endKillingVec4 S A z μ) x_end *
                endMetric4 S x_end μ ν * endKillingVec4 S A x_end ν) := by
        unfold ZZ_fn killingNorm4 quadForm4 bilinForm4
        rw [pderiv4_sum Finset.univ
          (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
            ((hZ_d μ).fun_mul (hg_d μ ν)).fun_mul (hZ_d ν)) k.succ]
        have hrow : ∀ μ : Fin 4,
            pderiv4 k.succ (fun z => ∑ ν : Fin 4,
              endKillingVec4 S A z μ * endMetric4 S z μ ν * endKillingVec4 S A z ν) x_end =
            ∑ ν : Fin 4,
              ((pderiv4 k.succ (fun z => endKillingVec4 S A z μ) x_end *
                  endMetric4 S x_end μ ν +
                endKillingVec4 S A x_end μ *
                  pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end) *
                endKillingVec4 S A x_end ν +
              (endKillingVec4 S A x_end μ * endMetric4 S x_end μ ν) *
                pderiv4 k.succ (fun z => endKillingVec4 S A z ν) x_end) := by
          intro μ
          rw [pderiv4_sum Finset.univ
            (fun ν _ => ((hZ_d μ).fun_mul (hg_d μ ν)).fun_mul (hZ_d ν)) k.succ]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [pderiv4_mul ((hZ_d μ).fun_mul (hg_d μ ν)) (hZ_d ν) k.succ,
              pderiv4_mul (hZ_d μ) (hg_d μ ν) k.succ]
        simp_rw [hrow]
        have hsymm_x : ∀ μ ν : Fin 4, endMetric4 S x_end μ ν = endMetric4 S x_end ν μ :=
          hg_symm_on x_end hx_end_U
        simp only [Fin.sum_univ_four]
        simp_rw [hsymm_x 1 0, hsymm_x 2 0, hsymm_x 3 0, hsymm_x 2 1, hsymm_x 3 1, hsymm_x 3 2]
        ring
      -- Bound `|pderiv4 k.succ ZZ_fn x_end - 2 * (R_alignᵀ *ᵥ w_perp) k|`:
      have hp_ZZ_approx :
          |pderiv4 k.succ ZZ_fn x_end - 2 * (R_align.transpose.mulVec w_perp) k| ≤
            (1600 * K_max ^ 2 / r_w) * ρ_w := by
        rw [hp_ZZ_split, ← hΩt_urot k]
        -- 1st sum (`16` terms of `Z μ * ∂g_{μν} * Z ν`):
        have hs1 :
            |∑ μ : Fin 4, ∑ ν : Fin 4,
              endKillingVec4 S A x_end μ *
                pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end *
                endKillingVec4 S A x_end ν| ≤
            (192 * K_max / r_w) * ρ_w := by
          have hρ2_le : (3 * K_max / r_w ^ 2) * (2 * ρ_w) * (2 * ρ_w) ≤
              (12 * K_max / r_w) * ρ_w := by
            have h1 : (3 * K_max / r_w ^ 2) * (2 * ρ_w) * (2 * ρ_w) =
                (12 * K_max * ρ_w / r_w ^ 2) * ρ_w := by ring
            have h2 : 12 * K_max * ρ_w / r_w ^ 2 ≤ 12 * K_max / r_w := by
              calc 12 * K_max * ρ_w / r_w ^ 2
                  ≤ 12 * K_max * r_w / r_w ^ 2 :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hρ_le_rw (by positivity)) (by positivity)
                _ = 12 * K_max / r_w := by field_simp [ne_of_gt hrw_pos]
            rw [h1]
            exact mul_le_mul_of_nonneg_right h2 hρ_nn
          calc _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4,
                    |endKillingVec4 S A x_end μ *
                      pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end *
                      endKillingVec4 S A x_end ν| :=
                le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, ((12 * K_max / r_w) * ρ_w) := by
                refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
                rw [abs_mul, abs_mul]
                have hm : |endKillingVec4 S A x_end μ| *
                    |pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end| *
                    |endKillingVec4 S A x_end ν| ≤
                    (2 * ρ_w) * (3 * K_max / r_w ^ 2) * (2 * ρ_w) :=
                  mul_le_mul
                    (mul_le_mul (hZ_all_le2 μ) (hpg_le k μ ν) (abs_nonneg _) (by positivity))
                    (hZ_all_le2 ν) (abs_nonneg _) (by positivity)
                linarith
            _ = (192 * K_max / r_w) * ρ_w := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                norm_num; ring
        -- 2nd sum (`2 * ∑_{μ,ν} ∂_k Z^μ * g_{μν} * Z^ν - 2 * ∑_i Ω_{ik} u_rot_i`):
        have hs2 :
            |2 * (∑ μ : Fin 4, ∑ ν : Fin 4,
              pderiv4 k.succ (fun z => endKillingVec4 S A z μ) x_end *
                endMetric4 S x_end μ ν * endKillingVec4 S A x_end ν) -
              2 * (∑ i : Fin 3, Ω_inf i k * u_rot i)| ≤
            (1350 * K_max ^ 2 / r_w) * ρ_w := by
          have hsplit_2 :
              2 * (∑ μ : Fin 4, ∑ ν : Fin 4,
                pderiv4 k.succ (fun z => endKillingVec4 S A z μ) x_end *
                  endMetric4 S x_end μ ν * endKillingVec4 S A x_end ν) -
                2 * (∑ i : Fin 3, Ω_inf i k * u_rot i) =
              2 * (pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end *
                covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0) +
              2 * (∑ i : Fin 3,
                pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                  endMetric4 S x_end i.succ 0 * endKillingVec4 S A x_end 0) +
              2 * (∑ i : Fin 3, ∑ j : Fin 3,
                pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                  (endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp j) +
              2 * (∑ i : Fin 3,
                (pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end * Z_sp i -
                  Ω_inf i k * u_rot i)) := by
            unfold covectorLower4
            rw [Fin.sum_univ_succ]
            simp only [Fin.sum_univ_succ, minkowskiMat4, Matrix.diagonal,
              Z_sp, Fin.isValue]
            norm_num; ring
          rw [hsplit_2]
          -- Bound the 4 sub-terms:
          have ht_a : |2 * (pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end *
              covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0)| ≤
              (756 * K_max ^ 2 / r_w) * ρ_w := by
            rw [← mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            calc 2 * |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end| *
                  |covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0|
                ≤ 2 * (3 * K_max / r_w ^ 2) * ((126 * K_max / r_w ^ 2) * ρ_w) := by
                  have hm := mul_le_mul_of_nonneg_left (hpZ0_le k) (by norm_num : (0 : ℝ) ≤ 2)
                  exact mul_le_mul hm hlow0_le (abs_nonneg _) (by positivity)
              _ = (756 * K_max ^ 2 / r_w ^ 4) * ρ_w := by ring
              _ ≤ (756 * K_max ^ 2 / r_w) * ρ_w :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_left (by positivity) hrw_pos hrw_pow4) hρ_nn
          have ht_b : |2 * (∑ i : Fin 3,
              pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                endMetric4 S x_end i.succ 0 * endKillingVec4 S A x_end 0)| ≤
              (300 * K_max ^ 2 / r_w) * ρ_w := by
            -- Note `|g_{i+1, 0}| = |g_{0, i+1}| ≤ 3 K_max / r_w²`, `|∂Z^{i+1}| ≤ 3`, `|Z^0| ≤ 1` -> wait: need `ρ_w`!
            -- `|Z^0| ≤ (54 K_max / r_w²) ρ_w`, `|g_{i+1, 0}| ≤ 2` (`hg_le2`!), so `2 * 3 * (3 * 2 * 54 K_max / r_w²) ρ_w`!
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hsum_b : |∑ i : Fin 3,
                pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                  endMetric4 S x_end i.succ 0 * endKillingVec4 S A x_end 0| ≤
                (972 * K_max / r_w ^ 2) * ρ_w := by
              calc _ ≤ ∑ i : Fin 3, |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                        endMetric4 S x_end i.succ 0 * endKillingVec4 S A x_end 0| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _i : Fin 3, (3 * 2 * ((54 * K_max / r_w ^ 2) * ρ_w)) := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    rw [abs_mul, abs_mul]
                    exact mul_le_mul
                      (mul_le_mul (hpZ_sp_le3 i k) (hg_le2 i.succ 0) (abs_nonneg _) (by norm_num))
                      hZ0_le (abs_nonneg _) (by norm_num)
                _ = (972 * K_max / r_w ^ 2) * ρ_w := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
            -- Wait: using `hg0i_le` (`|g_{i+1, 0}| ≤ 3 K_max / r_w²`) gives `(972 K_max² / r_w⁴) ρ_w ≤ (2000 K_max² / r_w) ρ_w` or even `|g_{i+1,0}| ≤ 3 K_max / r_w² <= 1/4`:
            have hg_i0_small : ∀ i : Fin 3, |endMetric4 S x_end i.succ 0| ≤ 1 / 10 := by
              intro i
              rw [hg_symm_on x_end hx_end_U i.succ 0]
              have h1 : 3 * K_max / r_w ^ 2 ≤ 3 * K_max / r_w :=
                div_le_div_of_nonneg_left (by positivity) hrw_pos hrw_pow2
              have h2 : 3 * K_max / r_w ≤ 1 / 10 := by
                rw [div_le_div_iff₀ hrw_pos (by norm_num : (0 : ℝ) < 10)]
                linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
              exact le_trans (hg0i_le i) (le_trans h1 h2)
            have hsum_b' : |∑ i : Fin 3,
                pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                  endMetric4 S x_end i.succ 0 * endKillingVec4 S A x_end 0| ≤
                (100 * K_max / r_w) * ρ_w := by
              calc _ ≤ ∑ i : Fin 3, |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                        endMetric4 S x_end i.succ 0 * endKillingVec4 S A x_end 0| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _i : Fin 3, (3 * (1 / 10 : ℝ) * ((54 * K_max / r_w ^ 2) * ρ_w)) := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    rw [abs_mul, abs_mul]
                    exact mul_le_mul
                      (mul_le_mul (hpZ_sp_le3 i k) (hg_i0_small i) (abs_nonneg _) (by norm_num))
                      hZ0_le (abs_nonneg _) (by norm_num)
                _ = ((486 / 10 : ℝ) * K_max / r_w ^ 2) * ρ_w := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
                _ ≤ (100 * K_max / r_w) * ρ_w := by
                    refine mul_le_mul_of_nonneg_right ?_ hρ_nn
                    exact le_trans
                      (div_le_div_of_nonneg_left (by positivity) hrw_pos hrw_pow2)
                      (div_le_div_of_nonneg_right (by linarith) hrw_pos.le)
            calc 2 * |∑ i : Fin 3,
                  pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                    endMetric4 S x_end i.succ 0 * endKillingVec4 S A x_end 0|
                ≤ 2 * ((100 * K_max / r_w) * ρ_w) :=
                  mul_le_mul_of_nonneg_left hsum_b' (by norm_num)
              _ = (200 * K_max / r_w) * ρ_w := by ring
              _ ≤ (300 * K_max ^ 2 / r_w) * ρ_w :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) hρ_nn
          have ht_c : |2 * (∑ i : Fin 3, ∑ j : Fin 3,
              pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                (endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp j)| ≤
              (216 * K_max / r_w) * ρ_w := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hsum_c : |∑ i : Fin 3, ∑ j : Fin 3,
                pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                  (endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp j| ≤
                (108 * K_max / r_w) * ρ_w := by
              calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
                        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                          (endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp j| :=
                    le_trans (Finset.abs_sum_le_sum_abs _ _)
                      (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
                _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (3 * (2 * K_max / r_w) * (2 * ρ_w)) := by
                    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                    rw [abs_mul, abs_mul]
                    exact mul_le_mul
                      (mul_le_mul (hpZ_sp_le3 i k) (hg_diff i.succ j.succ) (abs_nonneg _) (by norm_num))
                      (hZ_sp_coord_le j) (abs_nonneg _) (by positivity)
                _ = (108 * K_max / r_w) * ρ_w := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                    norm_num; ring
            have h216 : 2 * ((108 * K_max / r_w) * ρ_w) = (216 * K_max / r_w) * ρ_w := by ring
            linarith only [hsum_c, h216]
          have ht_d : |2 * (∑ i : Fin 3,
              (pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end * Z_sp i -
                Ω_inf i k * u_rot i))| ≤
              (42 * K_max / r_w) * ρ_w := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hsum_d : |∑ i : Fin 3,
                (pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end * Z_sp i -
                  Ω_inf i k * u_rot i)| ≤ (21 * K_max / r_w) * ρ_w := by
              calc _ ≤ ∑ i : Fin 3,
                        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end * Z_sp i -
                          Ω_inf i k * u_rot i| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _i : Fin 3, ((7 * K_max / r_w) * ρ_w) := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    have htel :
                        pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end * Z_sp i -
                          Ω_inf i k * u_rot i =
                        (pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k) *
                          Z_sp i +
                        Ω_inf i k * (Z_sp i - u_rot i) := by ring
                    rw [htel]
                    have hd1 : |(pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end -
                        Ω_inf i k) * Z_sp i| ≤ (4 * K_max / r_w) * ρ_w := by
                      rw [abs_mul]
                      calc _ ≤ (2 * K_max / r_w) * (2 * ρ_w) :=
                            mul_le_mul (hpZ_sp_diff i k) (hZ_sp_coord_le i) (abs_nonneg _) (by positivity)
                        _ = (4 * K_max / r_w) * ρ_w := by ring
                    have hd2 : |Ω_inf i k * (Z_sp i - u_rot i)| ≤ (3 * K_max / r_w) * ρ_w := by
                      rw [abs_mul]
                      have hdiff_i : |Z_sp i - u_rot i| ≤ (3 * K_max / r_w) * ρ_w :=
                        le_trans (coord_abs_le_euclidNorm3 (Z_sp - u_rot) i) hZ_sp_approx
                      calc |Ω_inf i k| * |Z_sp i - u_rot i|
                          ≤ 1 * ((3 * K_max / r_w) * ρ_w) :=
                            mul_le_mul (hΩ_entry_le1 i k) hdiff_i (abs_nonneg _) zero_le_one
                        _ = (3 * K_max / r_w) * ρ_w := one_mul _
                    have h43 : (4 * K_max / r_w) * ρ_w + (3 * K_max / r_w) * ρ_w =
                        (7 * K_max / r_w) * ρ_w := by ring
                    linarith [abs_add_le
                      ((pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k) *
                        Z_sp i)
                      (Ω_inf i k * (Z_sp i - u_rot i))]
                _ = (21 * K_max / r_w) * ρ_w := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
            have h42 : 2 * ((21 * K_max / r_w) * ρ_w) = (42 * K_max / r_w) * ρ_w := by ring
            linarith only [hsum_d, h42]
          have htot_2 : (756 * K_max ^ 2 / r_w) * ρ_w + (300 * K_max ^ 2 / r_w) * ρ_w +
              (216 * K_max / r_w) * ρ_w + (42 * K_max / r_w) * ρ_w ≤
              (1350 * K_max ^ 2 / r_w) * ρ_w := by
            have heq : (756 * K_max ^ 2 / r_w) * ρ_w + (300 * K_max ^ 2 / r_w) * ρ_w +
                (216 * K_max / r_w) * ρ_w + (42 * K_max / r_w) * ρ_w =
                ((1056 * K_max ^ 2 + 258 * K_max) / r_w) * ρ_w := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) hρ_nn
          -- Wait: `1056 + 258 = 1314 > 1300`, so use `1350` in `hs2`!
          have htri1 := abs_add_le
            (2 * (pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end *
              covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0) +
              2 * (∑ i : Fin 3,
                pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                  endMetric4 S x_end i.succ 0 * endKillingVec4 S A x_end 0) +
              2 * (∑ i : Fin 3, ∑ j : Fin 3,
                pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                  (endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp j))
            (2 * (∑ i : Fin 3,
              (pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end * Z_sp i -
                Ω_inf i k * u_rot i)))
          have htri2 := abs_add_le
            (2 * (pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end *
              covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0) +
              2 * (∑ i : Fin 3,
                pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                  endMetric4 S x_end i.succ 0 * endKillingVec4 S A x_end 0))
            (2 * (∑ i : Fin 3, ∑ j : Fin 3,
              pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                (endMetric4 S x_end i.succ j.succ - minkowskiMat4 i.succ j.succ) * Z_sp j))
          have htri3 := abs_add_le
            (2 * (pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end *
              covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0))
            (2 * (∑ i : Fin 3,
              pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end *
                endMetric4 S x_end i.succ 0 * endKillingVec4 S A x_end 0))
          linarith only [htri1, htri2, htri3, ht_a, ht_b, ht_c, ht_d, htot_2]
        rw [add_sub_assoc]
        linarith only [hs1, hs2, abs_add_le
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            endKillingVec4 S A x_end μ *
              pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end *
              endKillingVec4 S A x_end ν)
          (2 * (∑ μ : Fin 4, ∑ ν : Fin 4,
            pderiv4 k.succ (fun z => endKillingVec4 S A z μ) x_end *
              endMetric4 S x_end μ ν * endKillingVec4 S A x_end ν) -
            2 * (∑ i : Fin 3, Ω_inf i k * u_rot i)),
          show (192 * K_max / r_w) * ρ_w + (1350 * K_max ^ 2 / r_w) * ρ_w ≤
            (1600 * K_max ^ 2 / r_w) * ρ_w from by
            have h1 : (192 * K_max / r_w) * ρ_w + (1350 * K_max ^ 2 / r_w) * ρ_w =
                ((192 * K_max + 1350 * K_max ^ 2) / r_w) * ρ_w := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) hρ_nn]
      -- Combine `hp_W2_split` + `hp_ZZ_approx` to finish `hpW2_end_approx`:
      rw [hp_W2_split]
      have hsplit_W2 :
          (2 * low0_fn x_end * pderiv4 k.succ low0_fn x_end -
            (pderiv4 k.succ TT_fn x_end * ZZ_fn x_end +
              TT_fn x_end * pderiv4 k.succ ZZ_fn x_end)) -
            2 * (R_align.transpose.mulVec w_perp) k =
          (2 * low0_fn x_end * pderiv4 k.succ low0_fn x_end -
            pderiv4 k.succ TT_fn x_end * ZZ_fn x_end) +
          (-(TT_fn x_end - (-1)) * pderiv4 k.succ ZZ_fn x_end +
            (pderiv4 k.succ ZZ_fn x_end - 2 * (R_align.transpose.mulVec w_perp) k)) := by ring
      rw [hsplit_W2]
      have hw1 : |2 * low0_fn x_end * pderiv4 k.succ low0_fn x_end| ≤
          (16380 * K_max ^ 2 / r_w) * ρ_w := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |low0_fn x_end| * |pderiv4 k.succ low0_fn x_end|
            ≤ 2 * ((126 * K_max / r_w ^ 2) * ρ_w) * (65 * K_max / r_w ^ 2) := by
              have hm := mul_le_mul_of_nonneg_left hlow0_le (by norm_num : (0 : ℝ) ≤ 2)
              exact mul_le_mul hm (hp_low0_le k) (abs_nonneg _) (by positivity)
          _ = (16380 * K_max ^ 2 / r_w ^ 4) * ρ_w := by ring
          _ ≤ (16380 * K_max ^ 2 / r_w) * ρ_w :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) hrw_pos hrw_pow4) hρ_nn
      have hw2 : |pderiv4 k.succ TT_fn x_end * ZZ_fn x_end| ≤ (6 * K_max / r_w) * ρ_w := by
        rw [abs_mul]
        calc |pderiv4 k.succ TT_fn x_end| * |ZZ_fn x_end|
            ≤ (3 * K_max / r_w ^ 2) * (2 * ρ_w ^ 2) :=
              mul_le_mul (hpg_le k 0 0) hZZ_le2 (abs_nonneg _) (by positivity)
          _ = (6 * K_max * ρ_w / r_w ^ 2) * ρ_w := by ring
          _ ≤ (6 * K_max / r_w) * ρ_w := by
              refine mul_le_mul_of_nonneg_right ?_ hρ_nn
              calc 6 * K_max * ρ_w / r_w ^ 2
                  ≤ 6 * K_max * r_w / r_w ^ 2 :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hρ_le_rw (by positivity)) (by positivity)
                _ = 6 * K_max / r_w := by field_simp [ne_of_gt hrw_pos]
      have hpZZ_le3 : |pderiv4 k.succ ZZ_fn x_end| ≤ 3 * ρ_w := by
        have h1600 : 1600 * K_max ^ 2 / r_w ≤ 1 := by
          rw [div_le_one hrw_pos]; linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
        have hb := le_trans hp_ZZ_approx (mul_le_mul_of_nonneg_right h1600 hρ_nn)
        have hlead : |2 * (R_align.transpose.mulVec w_perp) k| ≤ 2 * ρ_w := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hc := coord_abs_le_euclidNorm3 (R_align.transpose.mulVec w_perp) k
          rw [hnorm_Rt, hw_perp_norm] at hc
          linarith only [hc]
        have hsp_zz : pderiv4 k.succ ZZ_fn x_end =
            2 * (R_align.transpose.mulVec w_perp) k +
              (pderiv4 k.succ ZZ_fn x_end - 2 * (R_align.transpose.mulVec w_perp) k) := by ring
        calc |pderiv4 k.succ ZZ_fn x_end|
            ≤ |2 * (R_align.transpose.mulVec w_perp) k| +
              |pderiv4 k.succ ZZ_fn x_end - 2 * (R_align.transpose.mulVec w_perp) k| := by
              conv_lhs => rw [hsp_zz]
              exact abs_add_le _ _
          _ ≤ 3 * ρ_w := by linarith only [hlead, hb]
      have hw3 : |-(TT_fn x_end - (-1)) * pderiv4 k.succ ZZ_fn x_end| ≤
          (6 * K_max / r_w) * ρ_w := by
        rw [abs_mul, abs_neg]
        have hg00 := hg_diff 0 0; rw [show minkowskiMat4 0 0 = -1 from rfl] at hg00
        calc |TT_fn x_end - (-1)| * |pderiv4 k.succ ZZ_fn x_end|
            ≤ (2 * K_max / r_w) * (3 * ρ_w) :=
              mul_le_mul hg00 hpZZ_le3 (abs_nonneg _) (by positivity)
          _ = (6 * K_max / r_w) * ρ_w := by ring
      have htot_w : (16380 * K_max ^ 2 / r_w) * ρ_w + (6 * K_max / r_w) * ρ_w +
          (6 * K_max / r_w) * ρ_w + (1600 * K_max ^ 2 / r_w) * ρ_w ≤
          (20000 * K_max ^ 2 / r_w) * ρ_w := by
        have heq : (16380 * K_max ^ 2 / r_w) * ρ_w + (6 * K_max / r_w) * ρ_w +
            (6 * K_max / r_w) * ρ_w + (1600 * K_max ^ 2 / r_w) * ρ_w =
            ((17980 * K_max ^ 2 + 12 * K_max) / r_w) * ρ_w := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) hρ_nn
      have htri_a := abs_sub (2 * low0_fn x_end * pderiv4 k.succ low0_fn x_end)
        (pderiv4 k.succ TT_fn x_end * ZZ_fn x_end)
      have htri_b := abs_add_le
        (-(TT_fn x_end - (-1)) * pderiv4 k.succ ZZ_fn x_end)
        (pderiv4 k.succ ZZ_fn x_end - 2 * (R_align.transpose.mulVec w_perp) k)
      have htri_ab := abs_add_le
        (2 * low0_fn x_end * pderiv4 k.succ low0_fn x_end -
          pderiv4 k.succ TT_fn x_end * ZZ_fn x_end)
        (-(TT_fn x_end - (-1)) * pderiv4 k.succ ZZ_fn x_end +
          (pderiv4 k.succ ZZ_fn x_end - 2 * (R_align.transpose.mulVec w_perp) k))
      linarith only [htri_a, htri_b, htri_ab, hw1, hw2, hw3, hp_ZZ_approx, htot_w]
    have hpW2_end_le3 : ∀ k : Fin 3, |pderiv4 k.succ W2_end x_end| ≤ 3 * ρ_w := by
      intro k
      have h20 : 20000 * K_max ^ 2 / r_w ≤ 1 := by
        rw [div_le_one hrw_pos]; linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
      have hb := le_trans (hpW2_end_approx k) (mul_le_mul_of_nonneg_right h20 hρ_nn)
      have hlead : |2 * (R_align.transpose.mulVec w_perp) k| ≤ 2 * ρ_w := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hc := coord_abs_le_euclidNorm3 (R_align.transpose.mulVec w_perp) k
        rw [hnorm_Rt, hw_perp_norm] at hc
        linarith only [hc]
      have hsp_w2 : pderiv4 k.succ W2_end x_end =
          2 * (R_align.transpose.mulVec w_perp) k +
            (pderiv4 k.succ W2_end x_end - 2 * (R_align.transpose.mulVec w_perp) k) := by ring
      calc |pderiv4 k.succ W2_end x_end|
          ≤ |2 * (R_align.transpose.mulVec w_perp) k| +
            |pderiv4 k.succ W2_end x_end - 2 * (R_align.transpose.mulVec w_perp) k| := by
            conv_lhs => rw [hsp_w2]
            exact abs_add_le _ _
        _ ≤ 3 * ρ_w := by linarith only [hlead, hb]
    have hE_bnd : ∀ a : Fin 3,
        |fderiv ℝ (fun u => orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g
          (spacetimePoint4 0 (Φ_align u))) w (basisVec3 a) - 2 * (w_perp a)| ≤
          (C_pre / r_w) * ρ_w := by
      intro a
      have hev_W2 :
          (fun u => orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g
            (spacetimePoint4 0 (Φ_align u))) =ᶠ[nhds w]
          (W2_end ∘ sp0CLM ∘ Ψ_align_inv) := by
        filter_upwards [(isOpen_exteriorBall3 R_out₀).mem_nhds hw₀] with u hu
        have hyu : Ψ_align_inv u ∈ exteriorBall3 S.R_end :=
          hinj_sub_end (hΨ_align_inv_maps_out₀ hu)
        dsimp only [Function.comp_def, sp0CLM]; rw [hΦ_align_def u]
        exact (end_killing_invariants_eq_exterior4 S A hyu).2.2.2.1.symm
      have hW2_end_d : DifferentiableAt ℝ W2_end x_end := by
        have h1 : DifferentiableAt ℝ (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z 0) x_end :=
          DifferentiableAt.fun_sum fun ν _ => (hg_d 0 ν).fun_mul (hZ_d ν)
        have h2 : DifferentiableAt ℝ (killingNorm4 (endKillingVec4 S A) (endMetric4 S)) x_end := by
          unfold killingNorm4 quadForm4 bilinForm4
          exact DifferentiableAt.fun_sum fun μ _ =>
            DifferentiableAt.fun_sum fun ν _ => ((hZ_d μ).fun_mul (hg_d μ ν)).fun_mul (hZ_d ν)
        have hfn : W2_end = fun z =>
            (covectorLower4 (endMetric4 S) (endKillingVec4 S A) z 0) ^ 2 -
              endMetric4 S z 0 0 * killingNorm4 (endKillingVec4 S A) (endMetric4 S) z := by
          ext z; unfold W2_end orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 covectorLower4
          simp [stationaryVec4, basisVec4_apply]
        rw [hfn]
        exact (h1.pow 2).fun_sub ((hg_d 0 0).fun_mul h2)
      have hΨ_d : DifferentiableAt ℝ Ψ_align_inv w :=
        ((hΨ_align_inv_cd_out₀.contDiffAt ((isOpen_exteriorBall3 R_out₀).mem_nhds hw₀)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hchain_W2 :
          fderiv ℝ (fun u => orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g
            (spacetimePoint4 0 (Φ_align u))) w (basisVec3 a) =
          ∑ k : Fin 3, (fderiv ℝ Ψ_align_inv w (basisVec3 a)) k * pderiv4 k.succ W2_end x_end := by
        rw [hev_W2.fderiv_eq,
            fderiv_comp w hW2_end_d (sp0CLM.differentiableAt.comp w hΨ_d),
            fderiv_comp w sp0CLM.differentiableAt hΨ_d,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            sp0CLM.hasFDerivAt.fderiv, sp0CLM_eq_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ContinuousLinearMap.map_smul, smul_eq_mul]; rfl
      rw [hchain_W2]
      have horth_dot :
          (∑ k : Fin 3, (R_align.transpose.mulVec (basisVec3 a)) k *
            (2 * (R_align.transpose.mulVec w_perp) k)) = 2 * (w_perp a) := by
        have hba : ∀ k : Fin 3, (R_align.transpose.mulVec (basisVec3 a)) k = R_align a k := by
          intro k; simp [Matrix.mulVec, dotProduct, basisVec3, Matrix.transpose_apply]
        simp_rw [hba]
        have hmul : (∑ k : Fin 3, R_align a k * (2 * (R_align.transpose.mulVec w_perp) k)) =
            2 * ((R_align * R_align.transpose).mulVec w_perp) a := by
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_three]
          ring
        rw [hmul, hRRt, Matrix.one_mulVec]
      rw [← horth_dot, ← Finset.sum_sub_distrib]
      have h6CD : 6 * C_D ≤ r_w := by linarith only [hCpre_gt_CD, hrw_gt_4Cpre, hCpre_pos]
      have hba_norm : euclidNorm3 (basisVec3 a) = 1 := by
        fin_cases a <;>
          (unfold euclidNorm3 euclidNormSq3; simp [basisVec3])
      have hfd_a_diff : ∀ k : Fin 3,
          |(fderiv ℝ Ψ_align_inv w (basisVec3 a)) k -
            (R_align.transpose.mulVec (basisVec3 a)) k| ≤ 3 * K_max / r_w := by
        intro k
        have h1 := le_trans (coord_abs_le_euclidNorm3 _ k)
          (hfderiv_Ψ_align_inv w hw₀ (basisVec3 a))
        rw [hba_norm, mul_one] at h1
        exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) hrw_pos.le)
      have hfd_a_le2 : ∀ k : Fin 3, |(fderiv ℝ Ψ_align_inv w (basisVec3 a)) k| ≤ 2 := by
        intro k
        have h1 := le_trans (coord_abs_le_euclidNorm3 _ k)
          (hfderiv_Ψ_align_inv_le2 w hw₀ h6CD (basisVec3 a))
        rwa [hba_norm, mul_one] at h1
      calc |∑ k : Fin 3, ((fderiv ℝ Ψ_align_inv w (basisVec3 a)) k * pderiv4 k.succ W2_end x_end -
              (R_align.transpose.mulVec (basisVec3 a)) k *
                (2 * (R_align.transpose.mulVec w_perp) k))|
          ≤ ∑ k : Fin 3, |(fderiv ℝ Ψ_align_inv w (basisVec3 a)) k * pderiv4 k.succ W2_end x_end -
              (R_align.transpose.mulVec (basisVec3 a)) k *
                (2 * (R_align.transpose.mulVec w_perp) k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 3, ((40010 * K_max ^ 2 / r_w) * ρ_w) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have htel :
                (fderiv ℝ Ψ_align_inv w (basisVec3 a)) k * pderiv4 k.succ W2_end x_end -
                  (R_align.transpose.mulVec (basisVec3 a)) k *
                    (2 * (R_align.transpose.mulVec w_perp) k) =
                (fderiv ℝ Ψ_align_inv w (basisVec3 a)) k *
                  (pderiv4 k.succ W2_end x_end - 2 * (R_align.transpose.mulVec w_perp) k) +
                ((fderiv ℝ Ψ_align_inv w (basisVec3 a)) k -
                  (R_align.transpose.mulVec (basisVec3 a)) k) *
                  (2 * (R_align.transpose.mulVec w_perp) k) := by ring
            rw [htel]
            have he1 : |(fderiv ℝ Ψ_align_inv w (basisVec3 a)) k *
                (pderiv4 k.succ W2_end x_end - 2 * (R_align.transpose.mulVec w_perp) k)| ≤
                (40000 * K_max ^ 2 / r_w) * ρ_w := by
              rw [abs_mul]
              calc _ ≤ 2 * ((20000 * K_max ^ 2 / r_w) * ρ_w) :=
                    mul_le_mul (hfd_a_le2 k) (hpW2_end_approx k) (abs_nonneg _) (by norm_num)
                _ = (40000 * K_max ^ 2 / r_w) * ρ_w := by ring
            have he2 : |((fderiv ℝ Ψ_align_inv w (basisVec3 a)) k -
                (R_align.transpose.mulVec (basisVec3 a)) k) *
                (2 * (R_align.transpose.mulVec w_perp) k)| ≤
                (6 * K_max / r_w) * ρ_w := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hc := coord_abs_le_euclidNorm3 (R_align.transpose.mulVec w_perp) k
              rw [hnorm_Rt, hw_perp_norm] at hc
              calc _ ≤ (3 * K_max / r_w) * (2 * ρ_w) :=
                    mul_le_mul (hfd_a_diff k) (by linarith) (by positivity) (by positivity)
                _ = (6 * K_max / r_w) * ρ_w := by ring
            have htot_e : (40000 * K_max ^ 2 / r_w) * ρ_w + (6 * K_max / r_w) * ρ_w ≤
                (40010 * K_max ^ 2 / r_w) * ρ_w := by
              have h1 : (40000 * K_max ^ 2 / r_w) * ρ_w + (6 * K_max / r_w) * ρ_w =
                  ((40000 * K_max ^ 2 + 6 * K_max) / r_w) * ρ_w := by ring
              rw [h1]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) hρ_nn
            linarith [abs_add_le
              ((fderiv ℝ Ψ_align_inv w (basisVec3 a)) k *
                (pderiv4 k.succ W2_end x_end - 2 * (R_align.transpose.mulVec w_perp) k))
              (((fderiv ℝ Ψ_align_inv w (basisVec3 a)) k -
                (R_align.transpose.mulVec (basisVec3 a)) k) *
                (2 * (R_align.transpose.mulVec w_perp) k))]
        _ = (120030 * K_max ^ 2 / r_w) * ρ_w := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ (C_pre / r_w) * ρ_w :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre]) hrw_pos.le) hρ_nn

    exact ⟨hE_bnd, hpW2_end_approx, hpW2_end_le3⟩

private lemma aligned_setup_bound_F
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (B : AlignedSetup4 S A) {w : Vec3} (hw : w ∈ exteriorBall3 B.R_final) :
    let r_w : ℝ := euclidNorm3 w
    let ρ_w : ℝ := cylRadius3 w
    let x_ext : Vec4 := spacetimePoint4 0 (B.Φ_align w)
    0 < ρ_w → ∀ a : Fin 3,
      |B.ε_z * (∑ i : Fin 3,
        (fderiv ℝ B.Φ_align w (basisVec3 a)) i *
          weylConjugateOneForm4 S.toExterior.g stationaryVec4 A.Z x_ext i.succ) -
        (if a = 2 then 1 else 0)| ≤ B.C_pre / r_w := by
  obtain ⟨hW2_raw0, hlow0_le0, hp_low0_le0⟩ :=
    (aligned_setup_bounds_ABCD S A B hw).2.2.2.2.2
  obtain ⟨hpW2_end_approx0, hpW2_end_le3_0⟩ :=
    (aligned_setup_bound_E S A B hw).2
  rcases B with ⟨Ω_inf, R_align, C_lim, C_D, K_max, C_pre, R_inj, R_out₀, R_final,
    ε_z, σ_end, Q_final, Ψ_align_inv, Φ_align, Φ_align_inv,
    hClim_pos, hCD_pos, hCpre_pos, hRf_ge1, hRf_pos,
    hK1, hK_af, hK_lim, hK_CD, hK2, hK2_le_Cpre, hCpre_gt_CD,
    hskew, hRRt, hRtR, hRt_orth, hΩ_conj, hΩ_entry_le1, hnorm_Rt,
    hR_det_cases, hε_z_def, hε_z_cases, hσ_end_eq,
    hRf_sub_out₀, hinj_sub_end, hRf_max_R₀, hRf_max_Caf, hRf_max_Cpre,
    hΨ_align_inv_cd_out₀, hΨ_align_inv_maps_out₀, hy_lo_out₀, hΦ_align_def,
    hQf_open, hQf_sub_Qend, hΦ_align_cd, hΦ_align_inv_cd,
    hΦ_align_maps, hΦ_align_inv_maps, hΦ_align_left, hΦ_align_right,
    hcovers_outer, hequiv_Φ, hequiv_Φ_inv, haxis_iff,
    hfderiv_Ψ_align_inv, hfderiv_Ψ_align_inv_le2,
    hZ_end_spatial_eq, hZ_end_zero_bound, hΩ_deriv, hZ0_deriv⟩
  dsimp only at hw hW2_raw0 hpW2_end_approx0 hpW2_end_le3_0 hlow0_le0 hp_low0_le0 ⊢
  ·
    let r_w : ℝ := euclidNorm3 w
    let ρ_w : ℝ := cylRadius3 w
    let x_ext : Vec4 := spacetimePoint4 0 (Φ_align w)
    have hw₀ : w ∈ exteriorBall3 R_out₀ := hRf_sub_out₀ hw
    have hrw_gt : R_final < r_w := euclidNorm3_gt_of_mem_exteriorBall3 hRf_pos hw
    have hrw_ge1 : (1 : ℝ) ≤ r_w := le_trans hRf_ge1 (le_of_lt hrw_gt)
    have hrw_pos : 0 < r_w := lt_of_lt_of_le zero_lt_one hrw_ge1
    have hρ_nn : 0 ≤ ρ_w := cylRadius3_nonneg w
    have hρ_le_rw : ρ_w ≤ r_w := cylRadius3_le_euclidNorm3 w
    have hrw_gt_4Cpre : 4 * C_pre < r_w := by linarith [hRf_max_Cpre]
    have hrw_pow2 : r_w ≤ r_w ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_right hrw_ge1 (by linarith only [hrw_ge1])
    have hrw_pow4 : r_w ≤ r_w ^ 4 := by
      have h3 : (1 : ℝ) ≤ r_w ^ 3 := one_le_pow₀ hrw_ge1
      calc r_w = 1 * r_w := (one_mul _).symm
        _ ≤ r_w ^ 3 * r_w := mul_le_mul_of_nonneg_right h3 (by linarith only [hrw_ge1])
        _ = r_w ^ 4 := by ring
    let y : Vec3 := Ψ_align_inv w
    let x_end : Vec4 := spacetimePoint4 0 y
    let U_end : Set Vec4 := stationaryCylinder4 (exteriorBall3 S.R_end)
    have hU_open : IsOpen U_end := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
    have hy_inj : y ∈ exteriorBall3 R_inj := hΨ_align_inv_maps_out₀ hw₀
    have hy_end : y ∈ exteriorBall3 S.R_end := hinj_sub_end hy_inj
    have hx_end_U : x_end ∈ U_end := by
      change spatialProj4 x_end ∈ exteriorBall3 S.R_end
      rwa [spatialProj4_spacetimePoint4]
    have hy_lo : (2 / 3 : ℝ) * r_w ≤ euclidNorm3 y := hy_lo_out₀ w hw₀
    have hy_pos : 0 < euclidNorm3 y := by linarith
    have hy_ge_R₀ : asymptoticKillingRadius S ≤ euclidNorm3 y := by linarith [hRf_max_R₀]
    have hCaf_small : S.C_af / euclidNorm3 y ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ hy_pos (by norm_num : (0 : ℝ) < 2000)]
      linarith [hRf_max_Caf]
    have hx_ext_eq : x_ext = spacetimePoint4 0 (S.Φ_end y) := by dsimp [x_ext, y]; rw [hΦ_align_def w]
    have hinv_eq := end_killing_invariants_eq_exterior4 S A hy_end
    rw [← hx_ext_eq] at hinv_eq
    have hdecay := S.asymptotic_flatness_decay x_end hx_end_U
    have hr_sp : euclidNorm3 (spatialProj4 x_end) = euclidNorm3 y := by
      rw [spatialProj4_spacetimePoint4]
    -- Metric & derivative bounds at `x_end`:
    have hg_diff : ∀ μ ν : Fin 4,
        |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| ≤ 2 * K_max / r_w := by
      intro μ ν
      have h1 := hdecay.1 μ ν; rw [hr_sp] at h1
      calc |endMetric4 S x_end μ ν - minkowskiMat4 μ ν|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity) hy_lo)
        _ = (3 / 2 : ℝ) * S.C_af / r_w := by ring
        _ ≤ 2 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    have hg_le2 : ∀ μ ν : Fin 4, |endMetric4 S x_end μ ν| ≤ 2 := by
      intro μ ν
      have h1 := hdecay.1 μ ν; rw [hr_sp] at h1
      have h2 : |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| ≤ 1 / 2000 :=
        le_trans h1 hCaf_small
      have hη : |minkowskiMat4 μ ν| ≤ 1 := by
        fin_cases μ <;> fin_cases ν <;> simp [minkowskiMat4, Matrix.diagonal]
      have hsp : endMetric4 S x_end μ ν =
          minkowskiMat4 μ ν + (endMetric4 S x_end μ ν - minkowskiMat4 μ ν) := by ring
      calc |endMetric4 S x_end μ ν|
          ≤ |minkowskiMat4 μ ν| + |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| := by
            conv_lhs => rw [hsp]
            exact abs_add_le _ _
        _ ≤ 2 := by linarith
    have hg0i_le : ∀ i : Fin 3,
        |endMetric4 S x_end 0 i.succ| ≤ 3 * K_max / r_w ^ 2 := by
      intro i
      have h1 := hdecay.2.1 i; rw [hr_sp] at h1
      calc |endMetric4 S x_end 0 i.succ|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * S.C_af / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpg_le : ∀ (k : Fin 3) (μ ν : Fin 4),
        |pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end| ≤ 3 * K_max / r_w ^ 2 := by
      intro k μ ν
      have h1 := hdecay.2.2.1 k μ ν; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * S.C_af / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpg0i_le : ∀ (k i : Fin 3),
        |pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end| ≤ 4 * K_max / r_w ^ 3 := by
      intro k i
      have h1 := hdecay.2.2.2.1 k i; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 3 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 3))
        _ = (27 / 8 : ℝ) * S.C_af / r_w ^ 3 := by ring
        _ ≤ 4 * K_max / r_w ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hg_symm_on : ∀ z ∈ U_end, ∀ μ ν : Fin 4, endMetric4 S z μ ν = endMetric4 S z ν μ := by
      intro z hz μ ν
      have hFz_Ω : stationaryEndMap4 S.τ_end S.Φ_end z ∈
          stationaryCylinder4 S.toExterior.Ω₃ :=
        S.toExterior.Q_sub_Ω₃ (S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hz))
      have hsymm := isSymm_pullbackSym2_4 (S.toExterior.vacuum.lorentzian _ hFz_Ω).symm
      have htr := congr_fun (congr_fun hsymm ν) μ
      rw [Matrix.transpose_apply] at htr
      exact htr
    -- Killing vector & derivative bounds at `x_end`:
    let u_rot : Vec3 := R_align.transpose.mulVec (rotGenVec3 w)
    have hu_rot_norm : euclidNorm3 u_rot = ρ_w := by
      dsimp [u_rot]; rw [hnorm_Rt, euclidNorm3_rotGenVec3]
    have hu_rot_sq : euclidNormSq3 u_rot = ρ_w ^ 2 := by
      rw [← sq_euclidNorm3, hu_rot_norm]
    let Z_sp : Vec3 := fun i => endKillingVec4 S A x_end i.succ
    have hZ_sp_approx : euclidNorm3 (Z_sp - u_rot) ≤ (3 * K_max / r_w) * ρ_w := by
      have h1 := hfderiv_Ψ_align_inv w hw₀ (rotGenVec3 w)
      rw [← hZ_end_spatial_eq w hw, euclidNorm3_rotGenVec3] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hrw_pos.le) hρ_nn)
    have hZ_sp_le2 : euclidNorm3 Z_sp ≤ 2 * ρ_w := by
      have h6CD : 6 * C_D ≤ r_w := by linarith [hCpre_gt_CD]
      dsimp only [ρ_w]
      rw [show Z_sp = fderiv ℝ Ψ_align_inv w (rotGenVec3 w) from hZ_end_spatial_eq w hw,
          ← euclidNorm3_rotGenVec3 w]
      exact hfderiv_Ψ_align_inv_le2 w hw₀ h6CD (rotGenVec3 w)
    have hZ_sp_coord_le : ∀ i : Fin 3, |Z_sp i| ≤ 2 * ρ_w :=
      fun i => le_trans (coord_abs_le_euclidNorm3 Z_sp i) hZ_sp_le2
    have hZ0_le : |endKillingVec4 S A x_end 0| ≤ (54 * K_max / r_w ^ 2) * ρ_w :=
      le_trans (hZ_end_zero_bound w hw)
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (by positivity)) hρ_nn)
    have hZ_all_le2 : ∀ μ : Fin 4, |endKillingVec4 S A x_end μ| ≤ 2 * ρ_w := by
      intro μ; refine Fin.cases ?_ hZ_sp_coord_le μ
      have h54 : 54 * K_max / r_w ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2]
      exact le_trans hZ0_le (mul_le_mul_of_nonneg_right h54 hρ_nn)
    have hpZ_sp_diff : ∀ i k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| ≤
          2 * K_max / r_w := by
      intro i k
      have h1 := hΩ_deriv x_end (by rwa [hr_sp]) i k; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k|
          ≤ C_lim / ((2 / 3 : ℝ) * r_w) :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt hClim_pos) (by positivity) hy_lo)
        _ = (3 / 2 : ℝ) * C_lim / r_w := by ring
        _ ≤ 2 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    have hpZ_sp_le3 : ∀ i k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end| ≤ 3 := by
      intro i k
      have h2K : 2 * K_max / r_w ≤ 2 := by
        rw [div_le_iff₀ hrw_pos]
        have : 2 * K_max ≤ C_pre := by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
        linarith
      have hb := le_trans (hpZ_sp_diff i k) h2K
      have hΩ1 := hΩ_entry_le1 i k
      have hsp : pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end =
          Ω_inf i k + (pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k) := by
        ring
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end|
          ≤ |Ω_inf i k| +
            |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| := by
            conv_lhs => rw [hsp]
            exact abs_add_le _ _
        _ ≤ 3 := by linarith
    have hpZ0_le : ∀ k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end| ≤ 3 * K_max / r_w ^ 2 := by
      intro k
      have h1 := hZ0_deriv x_end (by rwa [hr_sp]) k; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end|
          ≤ C_lim / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt hClim_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * C_lim / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)

    let W2_end : Vec4 → ℝ :=
      orbitAreaInvariant4 stationaryVec4 (endKillingVec4 S A) (endMetric4 S)
    let w_perp : Vec3 := ![w 0, w 1, 0]
    have hw_perp_norm : euclidNorm3 w_perp = ρ_w := by
      unfold euclidNorm3 euclidNormSq3 ρ_w cylRadius3
      simp [w_perp, Fin.sum_univ_three]
    have hg_d : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => endMetric4 S z μ ν) x_end :=
      fun μ ν => (((contDiffOn_endMetric4_entry S μ ν).contDiffAt
        (hU_open.mem_nhds hx_end_U)).of_le (by simp)).differentiableAt one_ne_zero
    have hZ_d : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z => endKillingVec4 S A z ν) x_end :=
      fun ν => ((((isKillingField4_endKillingVec4 S A).smooth ν).contDiffAt
        (hU_open.mem_nhds hx_end_U)).of_le (by simp)).differentiableAt one_ne_zero
    have hW2_raw : |W2_end x_end - ρ_w ^ 2| ≤ (25000 * K_max ^ 2 / r_w) * ρ_w ^ 2 :=
      hW2_raw0
    have hpW2_end_approx : ∀ k : Fin 3,
        |pderiv4 k.succ W2_end x_end - 2 * (R_align.transpose.mulVec w_perp) k| ≤
          (20000 * K_max ^ 2 / r_w) * ρ_w := hpW2_end_approx0
    have hpW2_end_le3 : ∀ k : Fin 3, |pderiv4 k.succ W2_end x_end| ≤ 3 * ρ_w :=
      hpW2_end_le3_0
    have hlow0_le : |covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0| ≤
        (126 * K_max / r_w ^ 2) * ρ_w := hlow0_le0
    have hp_low0_le : ∀ k : Fin 3,
        |pderiv4 k.succ (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z 0) x_end| ≤
          65 * K_max / r_w ^ 2 := hp_low0_le0
    -- Shared chain-rule helper for `fderiv ℝ Φ_align w (basisVec3 a)` (used in `(F)` and `(G)`):
    have hfderiv_Φ_align_pull : ∀ (ω_vec : Vec3) (a : Fin 3),
        (∑ i : Fin 3, (fderiv ℝ Φ_align w (basisVec3 a)) i * ω_vec i) =
          ∑ k : Fin 3, (fderiv ℝ Ψ_align_inv w (basisVec3 a)) k *
            (∑ i : Fin 3, (fderiv ℝ S.Φ_end y (basisVec3 k)) i * ω_vec i) := by
      intro ω_vec a
      have hΦend_d : DifferentiableAt ℝ S.Φ_end y :=
        differentiableAt_pi.mpr fun m =>
          (((S.Φ_end_smooth m).contDiffAt ((isOpen_exteriorBall3 S.R_end).mem_nhds hy_end)).of_le
            (by simp)).differentiableAt one_ne_zero
      have hΨ_d : DifferentiableAt ℝ Ψ_align_inv w :=
        ((hΨ_align_inv_cd_out₀.contDiffAt ((isOpen_exteriorBall3 R_out₀).mem_nhds hw₀)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hcomp_Φ : fderiv ℝ Φ_align w (basisVec3 a) =
          fderiv ℝ S.Φ_end y (fderiv ℝ Ψ_align_inv w (basisVec3 a)) := by
        have hΦ_comp : Φ_align = S.Φ_end ∘ Ψ_align_inv := funext hΦ_align_def
        rw [hΦ_comp]
        rw [fderiv_comp w hΦend_d hΨ_d, ContinuousLinearMap.comp_apply]
      rw [hcomp_Φ]
      have hvec_exp : fderiv ℝ Ψ_align_inv w (basisVec3 a) =
          ∑ k : Fin 3, ((fderiv ℝ Ψ_align_inv w (basisVec3 a)) k) • basisVec3 k := by
        ext m; simp [Finset.sum_apply, basisVec3]
      conv_lhs => rw [hvec_exp]
      simp only [map_sum, ContinuousLinearMap.map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    -- Apply `matrix4_near_minkowski_det_and_inv` to `endMetric4 S x_end` (with `δ = S.C_af / ‖y‖`):
    obtain ⟨hdet_end_le, _, hsdet_end_diff, hinv_end_diff⟩ :=
      matrix4_near_minkowski_det_and_inv (endMetric4 S x_end)
        (div_nonneg S.C_af_pos.le hy_pos.le) hCaf_small
        (fun μ ν => by have h1 := hdecay.1 μ ν; rwa [hr_sp] at h1)
    have hsdet_rw : |Real.sqrt (-(endMetric4 S x_end).det) - 1| ≤ 1536 * K_max / r_w := by
      calc |Real.sqrt (-(endMetric4 S x_end).det) - 1|
          ≤ 768 * (S.C_af / ((2 / 3 : ℝ) * r_w)) :=
            le_trans hsdet_end_diff
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity) hy_lo)
                (by norm_num))
        _ = 1152 * S.C_af / r_w := by ring
        _ ≤ 1536 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    have hinv_rw : ∀ α β : Fin 4,
        |(endMetric4 S x_end)⁻¹ α β - minkowskiMat4 α β| ≤ 20000 * K_max / r_w := by
      intro α β
      calc |(endMetric4 S x_end)⁻¹ α β - minkowskiMat4 α β|
          ≤ 12288 * (S.C_af / ((2 / 3 : ℝ) * r_w)) :=
            le_trans (hinv_end_diff α β)
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity) hy_lo)
                (by norm_num))
        _ = 18432 * S.C_af / r_w := by ring
        _ ≤ 20000 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    -- (F) `weyl_conjugate_pullback_bound`:
    have hF_bnd : 0 < ρ_w → ∀ a : Fin 3,
        |ε_z * (∑ i : Fin 3,
          (fderiv ℝ Φ_align w (basisVec3 a)) i *
            weylConjugateOneForm4 S.toExterior.g stationaryVec4 A.Z x_ext i.succ) -
          (if a = 2 then 1 else 0)| ≤ C_pre / r_w := by
      intro hρ_pos a
      have hρ2_pos : 0 < ρ_w ^ 2 := sq_pos_of_pos hρ_pos
      rw [hfderiv_Φ_align_pull _ a]
      -- Pull `σ_end` inside using `ε_z = σ_end * R_align.det` and `pullback_weylConjugateOneForm4_end_eq4`:
      have hpull_σ :
          ε_z * (∑ k : Fin 3, (fderiv ℝ Ψ_align_inv w (basisVec3 a)) k *
            (∑ i : Fin 3, (fderiv ℝ S.Φ_end y (basisVec3 k)) i *
              weylConjugateOneForm4 S.toExterior.g stationaryVec4 A.Z x_ext i.succ)) =
          R_align.det * (∑ k : Fin 3, (fderiv ℝ Ψ_align_inv w (basisVec3 a)) k *
            weylConjugateOneForm4 (endMetric4 S) stationaryVec4 (endKillingVec4 S A) x_end k.succ) := by
        rw [hε_z_def]
        have h1 : ∀ k : Fin 3,
            σ_end * (∑ i : Fin 3, (fderiv ℝ S.Φ_end y (basisVec3 k)) i *
              weylConjugateOneForm4 S.toExterior.g stationaryVec4 A.Z x_ext i.succ) =
            weylConjugateOneForm4 (endMetric4 S) stationaryVec4 (endKillingVec4 S A) x_end k.succ := by
          intro k
          rw [← hσ_end_eq y hy_end]
          rw [hx_ext_eq]; exact pullback_weylConjugateOneForm4_end_eq4 S A hy_end k
        simp_rw [← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hpull_σ]
      -- Simplify `weylConjugateOneForm4 (endMetric4 S) stationaryVec4 (endKillingVec4 S A) x_end k.succ`:
      have hp0_W2 : pderiv4 0 W2_end x_end = 0 := by
        have hW2_d : DifferentiableAt ℝ W2_end x_end := by
          have h1 : DifferentiableAt ℝ (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z 0) x_end :=
            DifferentiableAt.fun_sum fun ν _ => (hg_d 0 ν).fun_mul (hZ_d ν)
          have h2 : DifferentiableAt ℝ (killingNorm4 (endKillingVec4 S A) (endMetric4 S)) x_end := by
            unfold killingNorm4 quadForm4 bilinForm4
            exact DifferentiableAt.fun_sum fun μ _ =>
              DifferentiableAt.fun_sum fun ν _ => ((hZ_d μ).fun_mul (hg_d μ ν)).fun_mul (hZ_d ν)
          have hfn : W2_end = fun z =>
              (covectorLower4 (endMetric4 S) (endKillingVec4 S A) z 0) ^ 2 -
                endMetric4 S z 0 0 * killingNorm4 (endKillingVec4 S A) (endMetric4 S) z := by
            ext z; unfold W2_end orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 covectorLower4
            simp [stationaryVec4, basisVec4_apply]
          rw [hfn]
          exact (h1.pow 2).fun_sub ((hg_d 0 0).fun_mul h2)
        exact pderiv4_zero_of_stationaryFlow4_eq hW2_d fun s => by
          unfold W2_end orbitAreaInvariant4 killingNorm4 quadForm4
          rw [endMetric4_stationaryFlow4 S s hx_end_U, endKillingVec4_stationaryFlow4 S A s hx_end_U]
          rfl
      let V_sp : Vec3 := fun l =>
        ∑ m : Fin 3, (endMetric4 S x_end)⁻¹ l.succ m.succ * pderiv4 m.succ W2_end x_end
      have hweyl_end_red : ∀ k : Fin 3,
          weylConjugateOneForm4 (endMetric4 S) stationaryVec4 (endKillingVec4 S A) x_end k.succ =
          -(Real.sqrt (-(endMetric4 S x_end).det) / (2 * W2_end x_end)) *
            ∑ j : Fin 3, ∑ l : Fin 3,
              leviCivita4 0 j.succ l.succ k.succ * Z_sp j * V_sp l := by
        intro k
        unfold weylConjugateOneForm4
        congr 1
        rw [Fin.sum_univ_succ]
        have hμ_succ :
            (∑ i : Fin 3, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
              leviCivita4 i.succ ν α k.succ * stationaryVec4 x_end i.succ *
                endKillingVec4 S A x_end ν * (endMetric4 S x_end)⁻¹ α lam *
                pderiv4 lam W2_end x_end) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ν _ =>
            Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun lam _ => ?_
          simp [stationaryVec4, basisVec4_apply]
        rw [hμ_succ, add_zero]
        have hT0 : stationaryVec4 x_end 0 = 1 := by simp [stationaryVec4, basisVec4_apply]
        simp_rw [hT0, mul_one]
        rw [Fin.sum_univ_succ]
        have hν0 :
            (∑ α : Fin 4, ∑ lam : Fin 4,
              leviCivita4 0 0 α k.succ * endKillingVec4 S A x_end 0 *
                (endMetric4 S x_end)⁻¹ α lam * pderiv4 lam W2_end x_end) = 0 := by
          refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun lam _ => ?_
          have h0 : leviCivita4 0 0 α k.succ = 0 := by unfold leviCivita4; simp
          rw [h0]; ring
        rw [hν0, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.sum_univ_succ]
        have hα0 :
            (∑ lam : Fin 4,
              leviCivita4 0 j.succ 0 k.succ * endKillingVec4 S A x_end j.succ *
                (endMetric4 S x_end)⁻¹ 0 lam * pderiv4 lam W2_end x_end) = 0 := by
          refine Finset.sum_eq_zero fun lam _ => ?_
          have h0 : leviCivita4 0 j.succ 0 k.succ = 0 := by unfold leviCivita4; simp
          rw [h0]; ring
        rw [hα0, zero_add]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Fin.sum_univ_succ, hp0_W2, mul_zero, zero_add]
        dsimp only [Z_sp, V_sp]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      -- Approximate `V_sp l` by `2 * (R_alignᵀ *ᵥ w_perp) l`:
      let v_rad : Vec3 := (2 : ℝ) • (R_align.transpose.mulVec w_perp)
      have hv_rad_coord_le : ∀ l : Fin 3, |v_rad l| ≤ 2 * ρ_w := by
        intro l
        change |2 * (R_align.transpose.mulVec w_perp) l| ≤ 2 * ρ_w
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hc := coord_abs_le_euclidNorm3 (R_align.transpose.mulVec w_perp) l
        rw [hnorm_Rt, hw_perp_norm] at hc
        linarith
      have hV_sp_approx : ∀ l : Fin 3, |V_sp l - v_rad l| ≤ (240000 * K_max ^ 2 / r_w) * ρ_w := by
        intro l
        have hv_eq : v_rad l = ∑ m : Fin 3, minkowskiMat4 l.succ m.succ * v_rad m := by
          fin_cases l <;> simp [Fin.sum_univ_three, minkowskiMat4, Matrix.diagonal]
        dsimp only [V_sp]
        conv_lhs => rw [hv_eq]
        rw [← Finset.sum_sub_distrib]
        calc |∑ m : Fin 3, ((endMetric4 S x_end)⁻¹ l.succ m.succ * pderiv4 m.succ W2_end x_end -
                minkowskiMat4 l.succ m.succ * v_rad m)|
            ≤ ∑ m : Fin 3, |(endMetric4 S x_end)⁻¹ l.succ m.succ * pderiv4 m.succ W2_end x_end -
                minkowskiMat4 l.succ m.succ * v_rad m| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m : Fin 3, ((80000 * K_max ^ 2 / r_w) * ρ_w) := by
              refine Finset.sum_le_sum fun m _ => ?_
              have htel :
                  (endMetric4 S x_end)⁻¹ l.succ m.succ * pderiv4 m.succ W2_end x_end -
                    minkowskiMat4 l.succ m.succ * v_rad m =
                  ((endMetric4 S x_end)⁻¹ l.succ m.succ - minkowskiMat4 l.succ m.succ) *
                    pderiv4 m.succ W2_end x_end +
                  minkowskiMat4 l.succ m.succ * (pderiv4 m.succ W2_end x_end - v_rad m) := by ring
              rw [htel]
              have hv1 : |((endMetric4 S x_end)⁻¹ l.succ m.succ - minkowskiMat4 l.succ m.succ) *
                  pderiv4 m.succ W2_end x_end| ≤ (60000 * K_max / r_w) * ρ_w := by
                rw [abs_mul]
                calc _ ≤ (20000 * K_max / r_w) * (3 * ρ_w) :=
                      mul_le_mul (hinv_rw l.succ m.succ) (hpW2_end_le3 m)
                        (abs_nonneg _) (by positivity)
                  _ = (60000 * K_max / r_w) * ρ_w := by ring
              have hη_lm : |minkowskiMat4 l.succ m.succ| ≤ 1 := by
                fin_cases l <;> fin_cases m <;> simp [minkowskiMat4, Matrix.diagonal]
              have hv2 : |minkowskiMat4 l.succ m.succ * (pderiv4 m.succ W2_end x_end - v_rad m)| ≤
                  (20000 * K_max ^ 2 / r_w) * ρ_w := by
                rw [abs_mul]
                calc _ ≤ 1 * ((20000 * K_max ^ 2 / r_w) * ρ_w) :=
                      mul_le_mul hη_lm (hpW2_end_approx m) (abs_nonneg _) zero_le_one
                  _ = (20000 * K_max ^ 2 / r_w) * ρ_w := one_mul _
              have htot_v : (60000 * K_max / r_w) * ρ_w + (20000 * K_max ^ 2 / r_w) * ρ_w ≤
                  (80000 * K_max ^ 2 / r_w) * ρ_w := by
                have h1 : (60000 * K_max / r_w) * ρ_w + (20000 * K_max ^ 2 / r_w) * ρ_w =
                    ((60000 * K_max + 20000 * K_max ^ 2) / r_w) * ρ_w := by ring
                rw [h1]
                exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) hρ_nn
              -- Wait: `3 * 80000 = 240000`, so use `240000` for `hV_sp_approx`!
              linarith [abs_add_le
                (((endMetric4 S x_end)⁻¹ l.succ m.succ - minkowskiMat4 l.succ m.succ) *
                  pderiv4 m.succ W2_end x_end)
                (minkowskiMat4 l.succ m.succ * (pderiv4 m.succ W2_end x_end - v_rad m))]
          _ = (240000 * K_max ^ 2 / r_w) * ρ_w := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
          -- Note: we'll state `240000` as the target of `hV_sp_approx`!
      -- Let's also bound `|V_sp l| ≤ 3 * ρ_w`:
      have hV_sp_le3 : ∀ l : Fin 3, |V_sp l| ≤ 3 * ρ_w := by
        intro l
        have h24 : 240000 * K_max ^ 2 / r_w ≤ 1 := by
          rw [div_le_one hrw_pos]; linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
        have hb := le_trans (hV_sp_approx l) (mul_le_mul_of_nonneg_right h24 hρ_nn)
        have hsp_v : V_sp l = v_rad l + (V_sp l - v_rad l) := by ring
        calc |V_sp l| ≤ |v_rad l| + |V_sp l - v_rad l| := by
              conv_lhs => rw [hsp_v]
              exact abs_add_le _ _
          _ ≤ 3 * ρ_w := by linarith only [hv_rad_coord_le l, hb]
      -- Exact leading cross-product identity:
      have hcross_lead :
          R_align.det * (∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
            leviCivita4 0 j.succ l.succ k.succ * u_rot j * v_rad l * R_align.transpose k a) =
          if a = 2 then -(2 * ρ_w ^ 2) else 0 := by
        have hmul2 : v_rad = R_align.transpose.mulVec ((2 : ℝ) • w_perp) := by
          dsimp [v_rad]; rw [Matrix.mulVec_smul]
        rw [hmul2]
        have hdet_id := sum_leviCivita3_mulVec_eq_det R_align.transpose
          (rotGenVec3 w) ((2 : ℝ) • w_perp) a
        change R_align.det * (∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
            leviCivita4 0 j.succ l.succ k.succ *
              (R_align.transpose.mulVec (rotGenVec3 w)) j *
              (R_align.transpose.mulVec ((2 : ℝ) • w_perp)) l *
              R_align.transpose k a) = _
        rw [hdet_id, Matrix.det_transpose]
        have hdet_sq1 : R_align.det * R_align.det = 1 := by
          rcases hR_det_cases with h1 | hm1
          · rw [h1]; ring
          · rw [hm1]; ring
        have hmul_assoc :
            R_align.det * (R_align.det * ∑ p : Fin 3, ∑ q : Fin 3,
              leviCivita4 0 p.succ q.succ a.succ * rotGenVec3 w p * ((2 : ℝ) • w_perp) q) =
            (R_align.det * R_align.det) * ∑ p : Fin 3, ∑ q : Fin 3,
              leviCivita4 0 p.succ q.succ a.succ * rotGenVec3 w p * ((2 : ℝ) • w_perp) q := by
          ring
        rw [hmul_assoc, hdet_sq1, one_mul]
        have hρ_sq_eq : ρ_w ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := sq_cylRadius3 w
        fin_cases a <;>
          simp only [Fin.sum_univ_three, leviCivita4, rotGenVec3, w_perp, Pi.smul_apply,
            smul_eq_mul, Fin.isValue, Fin.succ, Fin.val_zero, Fin.val_one, Fin.val_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons] <;>
          norm_num
        rw [hρ_sq_eq]; ring
      -- Bound the `27`-term sum perturbation:
      let D_a : Vec3 := fderiv ℝ Ψ_align_inv w (basisVec3 a)
      have h6CD : 6 * C_D ≤ r_w := by linarith only [hCpre_gt_CD, hrw_gt_4Cpre, hCpre_pos]
      have hba_norm : euclidNorm3 (basisVec3 a) = 1 := by
        fin_cases a <;>
          (unfold euclidNorm3 euclidNormSq3; simp [basisVec3])
      have hDa_diff : ∀ k : Fin 3, |D_a k - R_align.transpose k a| ≤ 3 * K_max / r_w := by
        intro k
        have hRk : (R_align.transpose.mulVec (basisVec3 a)) k = R_align.transpose k a := by
          simp [Matrix.mulVec, dotProduct, basisVec3]
        rw [← hRk]
        have h1 := le_trans (coord_abs_le_euclidNorm3 _ k)
          (hfderiv_Ψ_align_inv w hw₀ (basisVec3 a))
        rw [hba_norm, mul_one] at h1
        exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) hrw_pos.le)
      have hDa_le2 : ∀ k : Fin 3, |D_a k| ≤ 2 := by
        intro k
        have h1 := le_trans (coord_abs_le_euclidNorm3 _ k)
          (hfderiv_Ψ_align_inv_le2 w hw₀ h6CD (basisVec3 a))
        rwa [hba_norm, mul_one] at h1
      have hRt_le1 : ∀ k : Fin 3, |R_align.transpose k a| ≤ 1 :=
        fun k => abs_entry_le_one_of_transpose_mul_self_eq_one3 R_align.transpose hRt_orth k a
      have hcross_diff :
          |R_align.det * (∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
              leviCivita4 0 j.succ l.succ k.succ * Z_sp j * V_sp l * D_a k) -
            (if a = 2 then -(2 * ρ_w ^ 2) else 0)| ≤
          (13500000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
        rw [← hcross_lead, ← mul_sub, abs_mul]
        have hdet_abs1 : |R_align.det| = 1 := by
          rcases hR_det_cases with h1 | hm1
          · rw [h1]; norm_num
          · rw [hm1]; norm_num
        rw [hdet_abs1, one_mul]
        have hsub3 :
            (∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
              leviCivita4 0 j.succ l.succ k.succ * Z_sp j * V_sp l * D_a k) -
            (∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
              leviCivita4 0 j.succ l.succ k.succ * u_rot j * v_rad l * R_align.transpose k a) =
            ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
              leviCivita4 0 j.succ l.succ k.succ *
                (Z_sp j * V_sp l * D_a k - u_rot j * v_rad l * R_align.transpose k a) := by
          simp_rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun k _ => by ring
        rw [hsub3]
        calc _ ≤ ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
                  |leviCivita4 0 j.succ l.succ k.succ *
                    (Z_sp j * V_sp l * D_a k - u_rot j * v_rad l * R_align.transpose k a)| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun _ _ =>
                  le_trans (Finset.abs_sum_le_sum_abs _ _)
                    (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ∑ _j : Fin 3, ∑ _l : Fin 3, ∑ _k : Fin 3,
                ((500000 * K_max ^ 2 / r_w) * ρ_w ^ 2) := by
              refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
                Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              have hlev_le1 : |leviCivita4 0 j.succ l.succ k.succ| ≤ 1 :=
                abs_leviCivita4_le_one 0 j.succ l.succ k.succ
              have hm3 := abs_mul3_sub_le (Z_sp j) (V_sp l) (D_a k)
                (u_rot j) (v_rad l) (R_align.transpose k a)
              have hZ_j_diff : |Z_sp j - u_rot j| ≤ (3 * K_max / r_w) * ρ_w :=
                le_trans (coord_abs_le_euclidNorm3 (Z_sp - u_rot) j) hZ_sp_approx
              have hu_j_le : |u_rot j| ≤ ρ_w := by
                rw [← hu_rot_norm]; exact coord_abs_le_euclidNorm3 u_rot j
              have ht1 : |Z_sp j - u_rot j| * |V_sp l| * |D_a k| ≤
                  (18 * K_max / r_w) * ρ_w ^ 2 := by
                calc _ ≤ ((3 * K_max / r_w) * ρ_w) * (3 * ρ_w) * 2 :=
                      mul_le_mul
                        (mul_le_mul hZ_j_diff (hV_sp_le3 l) (abs_nonneg _) (by positivity))
                        (hDa_le2 k) (abs_nonneg _) (by positivity)
                  _ = (18 * K_max / r_w) * ρ_w ^ 2 := by ring
              have ht2 : |u_rot j| * |V_sp l - v_rad l| * |D_a k| ≤
                  (480000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
                calc _ ≤ ρ_w * ((240000 * K_max ^ 2 / r_w) * ρ_w) * 2 :=
                      mul_le_mul
                        (mul_le_mul hu_j_le (hV_sp_approx l) (abs_nonneg _) hρ_nn)
                        (hDa_le2 k) (abs_nonneg _) (by positivity)
                  _ = (480000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by ring
              have ht3 : |u_rot j| * |v_rad l| * |D_a k - R_align.transpose k a| ≤
                  (6 * K_max / r_w) * ρ_w ^ 2 := by
                calc _ ≤ ρ_w * (2 * ρ_w) * (3 * K_max / r_w) :=
                      mul_le_mul
                        (mul_le_mul hu_j_le (hv_rad_coord_le l) (abs_nonneg _) hρ_nn)
                        (hDa_diff k) (abs_nonneg _) (by positivity)
                  _ = (6 * K_max / r_w) * ρ_w ^ 2 := by ring
              have h500k : (18 * K_max / r_w) * ρ_w ^ 2 + (480000 * K_max ^ 2 / r_w) * ρ_w ^ 2 +
                  (6 * K_max / r_w) * ρ_w ^ 2 ≤ (500000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
                have h1 : (18 * K_max / r_w) * ρ_w ^ 2 + (480000 * K_max ^ 2 / r_w) * ρ_w ^ 2 +
                    (6 * K_max / r_w) * ρ_w ^ 2 =
                    ((24 * K_max + 480000 * K_max ^ 2) / r_w) * ρ_w ^ 2 := by ring
                rw [h1]
                exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) (sq_nonneg ρ_w)
              have hm3_le : |Z_sp j * V_sp l * D_a k - u_rot j * v_rad l * R_align.transpose k a| ≤
                  (500000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by linarith
              calc _ ≤ 1 * ((500000 * K_max ^ 2 / r_w) * ρ_w ^ 2) :=
                    mul_le_mul hlev_le1 hm3_le (abs_nonneg _) zero_le_one
                _ = (500000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := one_mul _
          _ = (13500000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
      -- Combine prefactor `pref = √(-det) / (2 W2)` with `hcross_diff`:
      let pref : ℝ := Real.sqrt (-(endMetric4 S x_end).det) / (2 * W2_end x_end)
      let S_cross : ℝ := R_align.det * (∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
        leviCivita4 0 j.succ l.succ k.succ * Z_sp j * V_sp l * D_a k)
      let L_a : ℝ := if a = 2 then -(2 * ρ_w ^ 2) else 0
      let I_a : ℝ := if a = 2 then 1 else 0
      have hpull_weyl_eq :
          R_align.det * (∑ k : Fin 3, D_a k *
            weylConjugateOneForm4 (endMetric4 S) stationaryVec4 (endKillingVec4 S A) x_end k.succ) =
          -pref * S_cross := by
        simp_rw [hweyl_end_red]
        dsimp only [pref, S_cross]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      change |R_align.det * (∑ k : Fin 3, D_a k *
          weylConjugateOneForm4 (endMetric4 S) stationaryVec4 (endKillingVec4 S A) x_end k.succ) -
        I_a| ≤ C_pre / r_w
      rw [hpull_weyl_eq]
      have hLa_eq : L_a = -(2 * ρ_w ^ 2) * I_a := by
        dsimp [L_a, I_a]; split_ifs <;> ring
      have hsplit_F :
          -pref * S_cross - I_a =
            -pref * (S_cross - L_a) + (pref * (2 * ρ_w ^ 2) - 1) * I_a := by
        rw [hLa_eq]; ring
      rw [hsplit_F]
      have hW2_half : (1 / 2 : ℝ) * ρ_w ^ 2 ≤ W2_end x_end := by
        have h25 : 25000 * K_max ^ 2 / r_w ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hrw_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
        have hb := le_trans hW2_raw (mul_le_mul_of_nonneg_right h25 (sq_nonneg ρ_w))
        linarith [(abs_le.mp hb).1]
      have hW2_pos : 0 < W2_end x_end := lt_of_lt_of_le (by positivity) hW2_half
      have hsdet_le2 : Real.sqrt (-(endMetric4 S x_end).det) ≤ 2 := by
        have h15 : 1536 * K_max / r_w ≤ 1 := by
          rw [div_le_one hrw_pos]; linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
        have hb := le_trans hsdet_rw h15
        linarith [(abs_le.mp hb).2]
      have hpref_nn : 0 ≤ pref := div_nonneg (Real.sqrt_nonneg _) (by positivity)
      have hpref_le : pref ≤ 2 / ρ_w ^ 2 := by
        dsimp [pref]
        calc Real.sqrt (-(endMetric4 S x_end).det) / (2 * W2_end x_end)
            ≤ 2 / (2 * ((1 / 2 : ℝ) * ρ_w ^ 2)) :=
              div_le_div₀ zero_le_two hsdet_le2 (by positivity) (by linarith)
          _ = 2 / ρ_w ^ 2 := by field_simp [ne_of_gt hρ2_pos]
      have hF1 : |-pref * (S_cross - L_a)| ≤ 27000000 * K_max ^ 2 / r_w := by
        rw [abs_mul, abs_neg, abs_of_nonneg hpref_nn]
        calc pref * |S_cross - L_a|
            ≤ (2 / ρ_w ^ 2) * ((13500000 * K_max ^ 2 / r_w) * ρ_w ^ 2) :=
              mul_le_mul hpref_le hcross_diff (abs_nonneg _) (by positivity)
          _ = 27000000 * K_max ^ 2 / r_w := by field_simp [ne_of_gt hρ2_pos, ne_of_gt hrw_pos]; ring
      have hpref_diff : |pref * (2 * ρ_w ^ 2) - 1| ≤ 60000 * K_max ^ 2 / r_w := by
        have hid : pref * (2 * ρ_w ^ 2) - 1 =
            ((Real.sqrt (-(endMetric4 S x_end).det) - 1) * ρ_w ^ 2 -
              (W2_end x_end - ρ_w ^ 2)) / W2_end x_end := by
          dsimp [pref]; field_simp [ne_of_gt hW2_pos]; ring
        rw [hid, abs_div, abs_of_pos hW2_pos]
        have hnum : |(Real.sqrt (-(endMetric4 S x_end).det) - 1) * ρ_w ^ 2 -
            (W2_end x_end - ρ_w ^ 2)| ≤ (27000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
          have hn1 : |(Real.sqrt (-(endMetric4 S x_end).det) - 1) * ρ_w ^ 2| ≤
              (1536 * K_max / r_w) * ρ_w ^ 2 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ρ_w)]
            exact mul_le_mul_of_nonneg_right hsdet_rw (sq_nonneg _)
          have htot_n : (1536 * K_max / r_w) * ρ_w ^ 2 + (25000 * K_max ^ 2 / r_w) * ρ_w ^ 2 ≤
              (27000 * K_max ^ 2 / r_w) * ρ_w ^ 2 := by
            have h1 : (1536 * K_max / r_w) * ρ_w ^ 2 + (25000 * K_max ^ 2 / r_w) * ρ_w ^ 2 =
                ((1536 * K_max + 25000 * K_max ^ 2) / r_w) * ρ_w ^ 2 := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le) (sq_nonneg _)
          linarith [abs_sub ((Real.sqrt (-(endMetric4 S x_end).det) - 1) * ρ_w ^ 2)
            (W2_end x_end - ρ_w ^ 2)]
        calc _ ≤ ((27000 * K_max ^ 2 / r_w) * ρ_w ^ 2) / ((1 / 2 : ℝ) * ρ_w ^ 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hW2_half
          _ = 54000 * K_max ^ 2 / r_w := by field_simp [ne_of_gt hρ2_pos, ne_of_gt hrw_pos]; ring
          _ ≤ 60000 * K_max ^ 2 / r_w :=
              div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) hrw_pos.le
      have hIa_le1 : |I_a| ≤ 1 := by dsimp [I_a]; split_ifs <;> norm_num
      have hF2 : |(pref * (2 * ρ_w ^ 2) - 1) * I_a| ≤ 60000 * K_max ^ 2 / r_w := by
        rw [abs_mul]
        calc _ ≤ (60000 * K_max ^ 2 / r_w) * 1 :=
              mul_le_mul hpref_diff hIa_le1 (abs_nonneg _) (by positivity)
          _ = 60000 * K_max ^ 2 / r_w := mul_one _
      calc |-pref * (S_cross - L_a) + (pref * (2 * ρ_w ^ 2) - 1) * I_a|
          ≤ |-pref * (S_cross - L_a)| + |(pref * (2 * ρ_w ^ 2) - 1) * I_a| := abs_add_le _ _
        _ ≤ 27000000 * K_max ^ 2 / r_w + 60000 * K_max ^ 2 / r_w := add_le_add hF1 hF2
        _ ≤ C_pre / r_w := by
            have h1 : 27000000 * K_max ^ 2 / r_w + 60000 * K_max ^ 2 / r_w =
                27060000 * K_max ^ 2 / r_w := by ring
            rw [h1]
            exact div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre]) hrw_pos.le
    exact hF_bnd

private lemma aligned_setup_bound_G
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (B : AlignedSetup4 S A) {w : Vec3} (hw : w ∈ exteriorBall3 B.R_final) :
    let r_w : ℝ := euclidNorm3 w
    let ρ_w : ℝ := cylRadius3 w
    let x_ext : Vec4 := spacetimePoint4 0 (B.Φ_align w)
    ∀ a : Fin 3,
      |∑ i : Fin 3,
        (fderiv ℝ B.Φ_align w (basisVec3 a)) i *
          twistOneForm4 S.toExterior.g A.Z x_ext i.succ| ≤
        (B.C_pre / r_w ^ 2) * ρ_w := by
  obtain ⟨hW2_raw0, hlow0_le0, hp_low0_le0⟩ :=
    (aligned_setup_bounds_ABCD S A B hw).2.2.2.2.2
  obtain ⟨hpW2_end_approx0, hpW2_end_le3_0⟩ :=
    (aligned_setup_bound_E S A B hw).2
  rcases B with ⟨Ω_inf, R_align, C_lim, C_D, K_max, C_pre, R_inj, R_out₀, R_final,
    ε_z, σ_end, Q_final, Ψ_align_inv, Φ_align, Φ_align_inv,
    hClim_pos, hCD_pos, hCpre_pos, hRf_ge1, hRf_pos,
    hK1, hK_af, hK_lim, hK_CD, hK2, hK2_le_Cpre, hCpre_gt_CD,
    hskew, hRRt, hRtR, hRt_orth, hΩ_conj, hΩ_entry_le1, hnorm_Rt,
    hR_det_cases, hε_z_def, hε_z_cases, hσ_end_eq,
    hRf_sub_out₀, hinj_sub_end, hRf_max_R₀, hRf_max_Caf, hRf_max_Cpre,
    hΨ_align_inv_cd_out₀, hΨ_align_inv_maps_out₀, hy_lo_out₀, hΦ_align_def,
    hQf_open, hQf_sub_Qend, hΦ_align_cd, hΦ_align_inv_cd,
    hΦ_align_maps, hΦ_align_inv_maps, hΦ_align_left, hΦ_align_right,
    hcovers_outer, hequiv_Φ, hequiv_Φ_inv, haxis_iff,
    hfderiv_Ψ_align_inv, hfderiv_Ψ_align_inv_le2,
    hZ_end_spatial_eq, hZ_end_zero_bound, hΩ_deriv, hZ0_deriv⟩
  dsimp only at hw hW2_raw0 hpW2_end_approx0 hpW2_end_le3_0 hlow0_le0 hp_low0_le0 ⊢
  ·
    let r_w : ℝ := euclidNorm3 w
    let ρ_w : ℝ := cylRadius3 w
    let x_ext : Vec4 := spacetimePoint4 0 (Φ_align w)
    have hw₀ : w ∈ exteriorBall3 R_out₀ := hRf_sub_out₀ hw
    have hrw_gt : R_final < r_w := euclidNorm3_gt_of_mem_exteriorBall3 hRf_pos hw
    have hrw_ge1 : (1 : ℝ) ≤ r_w := le_trans hRf_ge1 (le_of_lt hrw_gt)
    have hrw_pos : 0 < r_w := lt_of_lt_of_le zero_lt_one hrw_ge1
    have hρ_nn : 0 ≤ ρ_w := cylRadius3_nonneg w
    have hρ_le_rw : ρ_w ≤ r_w := cylRadius3_le_euclidNorm3 w
    have hrw_gt_4Cpre : 4 * C_pre < r_w := by linarith [hRf_max_Cpre]
    have hrw_pow2 : r_w ≤ r_w ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_right hrw_ge1 (by linarith only [hrw_ge1])
    have hrw_pow4 : r_w ≤ r_w ^ 4 := by
      have h3 : (1 : ℝ) ≤ r_w ^ 3 := one_le_pow₀ hrw_ge1
      calc r_w = 1 * r_w := (one_mul _).symm
        _ ≤ r_w ^ 3 * r_w := mul_le_mul_of_nonneg_right h3 (by linarith only [hrw_ge1])
        _ = r_w ^ 4 := by ring
    let y : Vec3 := Ψ_align_inv w
    let x_end : Vec4 := spacetimePoint4 0 y
    let U_end : Set Vec4 := stationaryCylinder4 (exteriorBall3 S.R_end)
    have hU_open : IsOpen U_end := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)
    have hy_inj : y ∈ exteriorBall3 R_inj := hΨ_align_inv_maps_out₀ hw₀
    have hy_end : y ∈ exteriorBall3 S.R_end := hinj_sub_end hy_inj
    have hx_end_U : x_end ∈ U_end := by
      change spatialProj4 x_end ∈ exteriorBall3 S.R_end
      rwa [spatialProj4_spacetimePoint4]
    have hy_lo : (2 / 3 : ℝ) * r_w ≤ euclidNorm3 y := hy_lo_out₀ w hw₀
    have hy_pos : 0 < euclidNorm3 y := by linarith
    have hy_ge_R₀ : asymptoticKillingRadius S ≤ euclidNorm3 y := by linarith [hRf_max_R₀]
    have hCaf_small : S.C_af / euclidNorm3 y ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ hy_pos (by norm_num : (0 : ℝ) < 2000)]
      linarith [hRf_max_Caf]
    have hx_ext_eq : x_ext = spacetimePoint4 0 (S.Φ_end y) := by dsimp [x_ext, y]; rw [hΦ_align_def w]
    have hinv_eq := end_killing_invariants_eq_exterior4 S A hy_end
    rw [← hx_ext_eq] at hinv_eq
    have hdecay := S.asymptotic_flatness_decay x_end hx_end_U
    have hr_sp : euclidNorm3 (spatialProj4 x_end) = euclidNorm3 y := by
      rw [spatialProj4_spacetimePoint4]
    -- Metric & derivative bounds at `x_end`:
    have hg_diff : ∀ μ ν : Fin 4,
        |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| ≤ 2 * K_max / r_w := by
      intro μ ν
      have h1 := hdecay.1 μ ν; rw [hr_sp] at h1
      calc |endMetric4 S x_end μ ν - minkowskiMat4 μ ν|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity) hy_lo)
        _ = (3 / 2 : ℝ) * S.C_af / r_w := by ring
        _ ≤ 2 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    have hg_le2 : ∀ μ ν : Fin 4, |endMetric4 S x_end μ ν| ≤ 2 := by
      intro μ ν
      have h1 := hdecay.1 μ ν; rw [hr_sp] at h1
      have h2 : |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| ≤ 1 / 2000 :=
        le_trans h1 hCaf_small
      have hη : |minkowskiMat4 μ ν| ≤ 1 := by
        fin_cases μ <;> fin_cases ν <;> simp [minkowskiMat4, Matrix.diagonal]
      have hsp : endMetric4 S x_end μ ν =
          minkowskiMat4 μ ν + (endMetric4 S x_end μ ν - minkowskiMat4 μ ν) := by ring
      calc |endMetric4 S x_end μ ν|
          ≤ |minkowskiMat4 μ ν| + |endMetric4 S x_end μ ν - minkowskiMat4 μ ν| := by
            conv_lhs => rw [hsp]
            exact abs_add_le _ _
        _ ≤ 2 := by linarith
    have hg0i_le : ∀ i : Fin 3,
        |endMetric4 S x_end 0 i.succ| ≤ 3 * K_max / r_w ^ 2 := by
      intro i
      have h1 := hdecay.2.1 i; rw [hr_sp] at h1
      calc |endMetric4 S x_end 0 i.succ|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * S.C_af / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpg_le : ∀ (k : Fin 3) (μ ν : Fin 4),
        |pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end| ≤ 3 * K_max / r_w ^ 2 := by
      intro k μ ν
      have h1 := hdecay.2.2.1 k μ ν; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endMetric4 S z μ ν) x_end|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * S.C_af / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hpg0i_le : ∀ (k i : Fin 3),
        |pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end| ≤ 4 * K_max / r_w ^ 3 := by
      intro k i
      have h1 := hdecay.2.2.2.1 k i; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endMetric4 S z 0 i.succ) x_end|
          ≤ S.C_af / ((2 / 3 : ℝ) * r_w) ^ 3 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 3))
        _ = (27 / 8 : ℝ) * S.C_af / r_w ^ 3 := by ring
        _ ≤ 4 * K_max / r_w ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hg_symm_on : ∀ z ∈ U_end, ∀ μ ν : Fin 4, endMetric4 S z μ ν = endMetric4 S z ν μ := by
      intro z hz μ ν
      have hFz_Ω : stationaryEndMap4 S.τ_end S.Φ_end z ∈
          stationaryCylinder4 S.toExterior.Ω₃ :=
        S.toExterior.Q_sub_Ω₃ (S.Q_end_sub_Q (mapsTo_stationaryEndMap4 S hz))
      have hsymm := isSymm_pullbackSym2_4 (S.toExterior.vacuum.lorentzian _ hFz_Ω).symm
      have htr := congr_fun (congr_fun hsymm ν) μ
      rw [Matrix.transpose_apply] at htr
      exact htr
    -- Killing vector & derivative bounds at `x_end`:
    let u_rot : Vec3 := R_align.transpose.mulVec (rotGenVec3 w)
    have hu_rot_norm : euclidNorm3 u_rot = ρ_w := by
      dsimp [u_rot]; rw [hnorm_Rt, euclidNorm3_rotGenVec3]
    have hu_rot_sq : euclidNormSq3 u_rot = ρ_w ^ 2 := by
      rw [← sq_euclidNorm3, hu_rot_norm]
    let Z_sp : Vec3 := fun i => endKillingVec4 S A x_end i.succ
    have hZ_sp_approx : euclidNorm3 (Z_sp - u_rot) ≤ (3 * K_max / r_w) * ρ_w := by
      have h1 := hfderiv_Ψ_align_inv w hw₀ (rotGenVec3 w)
      rw [← hZ_end_spatial_eq w hw, euclidNorm3_rotGenVec3] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hrw_pos.le) hρ_nn)
    have hZ_sp_le2 : euclidNorm3 Z_sp ≤ 2 * ρ_w := by
      have h6CD : 6 * C_D ≤ r_w := by linarith [hCpre_gt_CD]
      dsimp only [ρ_w]
      rw [show Z_sp = fderiv ℝ Ψ_align_inv w (rotGenVec3 w) from hZ_end_spatial_eq w hw,
          ← euclidNorm3_rotGenVec3 w]
      exact hfderiv_Ψ_align_inv_le2 w hw₀ h6CD (rotGenVec3 w)
    have hZ_sp_coord_le : ∀ i : Fin 3, |Z_sp i| ≤ 2 * ρ_w :=
      fun i => le_trans (coord_abs_le_euclidNorm3 Z_sp i) hZ_sp_le2
    have hZ0_le : |endKillingVec4 S A x_end 0| ≤ (54 * K_max / r_w ^ 2) * ρ_w :=
      le_trans (hZ_end_zero_bound w hw)
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (by positivity)) hρ_nn)
    have hZ_all_le2 : ∀ μ : Fin 4, |endKillingVec4 S A x_end μ| ≤ 2 * ρ_w := by
      intro μ; refine Fin.cases ?_ hZ_sp_coord_le μ
      have h54 : 54 * K_max / r_w ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2]
      exact le_trans hZ0_le (mul_le_mul_of_nonneg_right h54 hρ_nn)
    have hpZ_sp_diff : ∀ i k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| ≤
          2 * K_max / r_w := by
      intro i k
      have h1 := hΩ_deriv x_end (by rwa [hr_sp]) i k; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k|
          ≤ C_lim / ((2 / 3 : ℝ) * r_w) :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt hClim_pos) (by positivity) hy_lo)
        _ = (3 / 2 : ℝ) * C_lim / r_w := by ring
        _ ≤ 2 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    have hpZ_sp_le3 : ∀ i k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end| ≤ 3 := by
      intro i k
      have h2K : 2 * K_max / r_w ≤ 2 := by
        rw [div_le_iff₀ hrw_pos]
        have : 2 * K_max ≤ C_pre := by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
        linarith
      have hb := le_trans (hpZ_sp_diff i k) h2K
      have hΩ1 := hΩ_entry_le1 i k
      have hsp : pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end =
          Ω_inf i k + (pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k) := by
        ring
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end|
          ≤ |Ω_inf i k| +
            |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| := by
            conv_lhs => rw [hsp]
            exact abs_add_le _ _
        _ ≤ 3 := by linarith
    have hpZ0_le : ∀ k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end| ≤ 3 * K_max / r_w ^ 2 := by
      intro k
      have h1 := hZ0_deriv x_end (by rwa [hr_sp]) k; rw [hr_sp] at h1
      calc |pderiv4 k.succ (fun z => endKillingVec4 S A z 0) x_end|
          ≤ C_lim / ((2 / 3 : ℝ) * r_w) ^ 2 :=
            le_trans h1 (div_le_div_of_nonneg_left (le_of_lt hClim_pos) (by positivity)
              (pow_le_pow_left₀ (by positivity) hy_lo 2))
        _ = (9 / 4 : ℝ) * C_lim / r_w ^ 2 := by ring
        _ ≤ 3 * K_max / r_w ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)

    let W2_end : Vec4 → ℝ :=
      orbitAreaInvariant4 stationaryVec4 (endKillingVec4 S A) (endMetric4 S)
    let w_perp : Vec3 := ![w 0, w 1, 0]
    have hw_perp_norm : euclidNorm3 w_perp = ρ_w := by
      unfold euclidNorm3 euclidNormSq3 ρ_w cylRadius3
      simp [w_perp, Fin.sum_univ_three]
    have hg_d : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => endMetric4 S z μ ν) x_end :=
      fun μ ν => (((contDiffOn_endMetric4_entry S μ ν).contDiffAt
        (hU_open.mem_nhds hx_end_U)).of_le (by simp)).differentiableAt one_ne_zero
    have hZ_d : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z => endKillingVec4 S A z ν) x_end :=
      fun ν => ((((isKillingField4_endKillingVec4 S A).smooth ν).contDiffAt
        (hU_open.mem_nhds hx_end_U)).of_le (by simp)).differentiableAt one_ne_zero
    have hW2_raw : |W2_end x_end - ρ_w ^ 2| ≤ (25000 * K_max ^ 2 / r_w) * ρ_w ^ 2 :=
      hW2_raw0
    have hpW2_end_approx : ∀ k : Fin 3,
        |pderiv4 k.succ W2_end x_end - 2 * (R_align.transpose.mulVec w_perp) k| ≤
          (20000 * K_max ^ 2 / r_w) * ρ_w := hpW2_end_approx0
    have hpW2_end_le3 : ∀ k : Fin 3, |pderiv4 k.succ W2_end x_end| ≤ 3 * ρ_w :=
      hpW2_end_le3_0
    have hlow0_le : |covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end 0| ≤
        (126 * K_max / r_w ^ 2) * ρ_w := hlow0_le0
    have hp_low0_le : ∀ k : Fin 3,
        |pderiv4 k.succ (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z 0) x_end| ≤
          65 * K_max / r_w ^ 2 := hp_low0_le0
    -- Shared chain-rule helper for `fderiv ℝ Φ_align w (basisVec3 a)` (used in `(F)` and `(G)`):
    have hfderiv_Φ_align_pull : ∀ (ω_vec : Vec3) (a : Fin 3),
        (∑ i : Fin 3, (fderiv ℝ Φ_align w (basisVec3 a)) i * ω_vec i) =
          ∑ k : Fin 3, (fderiv ℝ Ψ_align_inv w (basisVec3 a)) k *
            (∑ i : Fin 3, (fderiv ℝ S.Φ_end y (basisVec3 k)) i * ω_vec i) := by
      intro ω_vec a
      have hΦend_d : DifferentiableAt ℝ S.Φ_end y :=
        differentiableAt_pi.mpr fun m =>
          (((S.Φ_end_smooth m).contDiffAt ((isOpen_exteriorBall3 S.R_end).mem_nhds hy_end)).of_le
            (by simp)).differentiableAt one_ne_zero
      have hΨ_d : DifferentiableAt ℝ Ψ_align_inv w :=
        ((hΨ_align_inv_cd_out₀.contDiffAt ((isOpen_exteriorBall3 R_out₀).mem_nhds hw₀)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hcomp_Φ : fderiv ℝ Φ_align w (basisVec3 a) =
          fderiv ℝ S.Φ_end y (fderiv ℝ Ψ_align_inv w (basisVec3 a)) := by
        have hΦ_comp : Φ_align = S.Φ_end ∘ Ψ_align_inv := funext hΦ_align_def
        rw [hΦ_comp]
        rw [fderiv_comp w hΦend_d hΨ_d, ContinuousLinearMap.comp_apply]
      rw [hcomp_Φ]
      have hvec_exp : fderiv ℝ Ψ_align_inv w (basisVec3 a) =
          ∑ k : Fin 3, ((fderiv ℝ Ψ_align_inv w (basisVec3 a)) k) • basisVec3 k := by
        ext m; simp [Finset.sum_apply, basisVec3]
      conv_lhs => rw [hvec_exp]
      simp only [map_sum, ContinuousLinearMap.map_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    -- Apply `matrix4_near_minkowski_det_and_inv` to `endMetric4 S x_end` (with `δ = S.C_af / ‖y‖`):
    obtain ⟨hdet_end_le, _, hsdet_end_diff, hinv_end_diff⟩ :=
      matrix4_near_minkowski_det_and_inv (endMetric4 S x_end)
        (div_nonneg S.C_af_pos.le hy_pos.le) hCaf_small
        (fun μ ν => by have h1 := hdecay.1 μ ν; rwa [hr_sp] at h1)
    have hsdet_rw : |Real.sqrt (-(endMetric4 S x_end).det) - 1| ≤ 1536 * K_max / r_w := by
      calc |Real.sqrt (-(endMetric4 S x_end).det) - 1|
          ≤ 768 * (S.C_af / ((2 / 3 : ℝ) * r_w)) :=
            le_trans hsdet_end_diff
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity) hy_lo)
                (by norm_num))
        _ = 1152 * S.C_af / r_w := by ring
        _ ≤ 1536 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    have hinv_rw : ∀ α β : Fin 4,
        |(endMetric4 S x_end)⁻¹ α β - minkowskiMat4 α β| ≤ 20000 * K_max / r_w := by
      intro α β
      calc |(endMetric4 S x_end)⁻¹ α β - minkowskiMat4 α β|
          ≤ 12288 * (S.C_af / ((2 / 3 : ℝ) * r_w)) :=
            le_trans (hinv_end_diff α β)
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (le_of_lt S.C_af_pos) (by positivity) hy_lo)
                (by norm_num))
        _ = 18432 * S.C_af / r_w := by ring
        _ ≤ 20000 * K_max / r_w := div_le_div_of_nonneg_right (by linarith) hrw_pos.le
    -- (G) `twist_pullback_bound`:
    have hlow_sp_le : ∀ j : Fin 3,
        |covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end j.succ| ≤ 16 * ρ_w := by
      intro j
      unfold covectorLower4
      rw [Fin.sum_univ_succ]
      have h0 : |endMetric4 S x_end j.succ 0 * endKillingVec4 S A x_end 0| ≤ 4 * ρ_w := by
        rw [abs_mul]
        calc _ ≤ 2 * (2 * ρ_w) :=
              mul_le_mul (hg_le2 j.succ 0) (hZ_all_le2 0) (abs_nonneg _) (by norm_num)
          _ = 4 * ρ_w := by ring
      have hs : |∑ i : Fin 3, endMetric4 S x_end j.succ i.succ *
          endKillingVec4 S A x_end i.succ| ≤ 12 * ρ_w := by
        calc _ ≤ ∑ i : Fin 3, |endMetric4 S x_end j.succ i.succ *
                  endKillingVec4 S A x_end i.succ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 3, (2 * (2 * ρ_w)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hg_le2 j.succ i.succ) (hZ_sp_coord_le i) (abs_nonneg _) (by norm_num)
          _ = 12 * ρ_w := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      linarith [abs_add_le
        (endMetric4 S x_end j.succ 0 * endKillingVec4 S A x_end 0)
        (∑ i : Fin 3, endMetric4 S x_end j.succ i.succ * endKillingVec4 S A x_end i.succ)]
    have hp_low_sp_le : ∀ (c' d' : Fin 3),
        |pderiv4 c'.succ
          (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z d'.succ) x_end| ≤
          48 * K_max := by
      intro c' d'
      unfold covectorLower4
      rw [pderiv4_sum Finset.univ (fun ν _ => (hg_d d'.succ ν).fun_mul (hZ_d ν)) c'.succ]
      calc _ ≤ ∑ ν : Fin 4,
                |pderiv4 c'.succ (fun z => endMetric4 S z d'.succ ν *
                  endKillingVec4 S A z ν) x_end| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ν : Fin 4, (12 * K_max) := by
            refine Finset.sum_le_sum fun ν _ => ?_
            rw [pderiv4_mul (hg_d d'.succ ν) (hZ_d ν) c'.succ]
            have ha : |pderiv4 c'.succ (fun z => endMetric4 S z d'.succ ν) x_end *
                endKillingVec4 S A x_end ν| ≤ 6 * K_max := by
              rw [abs_mul]
              have hZ_2rw : |endKillingVec4 S A x_end ν| ≤ 2 * r_w :=
                le_trans (hZ_all_le2 ν) (by linarith)
              calc _ ≤ (3 * K_max / r_w ^ 2) * (2 * r_w) :=
                    mul_le_mul (hpg_le c' d'.succ ν) hZ_2rw (abs_nonneg _) (by positivity)
                _ = 6 * K_max / r_w := by
                    calc (3 * K_max / r_w ^ 2) * (2 * r_w)
                        = (6 * K_max * r_w) / (r_w * r_w) := by ring
                      _ = 6 * K_max / r_w := mul_div_mul_right (6 * K_max) r_w (ne_of_gt hrw_pos)
                _ ≤ 6 * K_max := div_le_self (by positivity) hrw_ge1
            have hb : |endMetric4 S x_end d'.succ ν *
                pderiv4 c'.succ (fun z => endKillingVec4 S A z ν) x_end| ≤ 6 * K_max := by
              rw [abs_mul]
              have hpZ_3K : |pderiv4 c'.succ (fun z => endKillingVec4 S A z ν) x_end| ≤ 3 * K_max := by
                refine Fin.cases ?_ ?_ ν
                · exact le_trans (hpZ0_le c')
                    (div_le_self (by positivity) (one_le_pow₀ hrw_ge1))
                · intro i
                  exact le_trans (hpZ_sp_le3 i c') (by linarith)
              calc _ ≤ 2 * (3 * K_max) :=
                    mul_le_mul (hg_le2 d'.succ ν) hpZ_3K (abs_nonneg _) (by norm_num)
                _ = 6 * K_max := by ring
            linarith [abs_add_le
              (pderiv4 c'.succ (fun z => endMetric4 S z d'.succ ν) x_end *
                endKillingVec4 S A x_end ν)
              (endMetric4 S x_end d'.succ ν *
                pderiv4 c'.succ (fun z => endKillingVec4 S A z ν) x_end)]
        _ = 48 * K_max := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
    have hp0_low_zero : ∀ d : Fin 4,
        pderiv4 0 (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z d) x_end = 0 := by
      intro d
      have hd_d : DifferentiableAt ℝ
          (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z d) x_end :=
        DifferentiableAt.fun_sum fun ν _ => (hg_d d ν).fun_mul (hZ_d ν)
      exact pderiv4_zero_of_stationaryFlow4_eq hd_d fun s => by
        unfold covectorLower4
        rw [endMetric4_stationaryFlow4 S s hx_end_U, endKillingVec4_stationaryFlow4 S A s hx_end_U]
    -- Symmetry of Christoffel symbols cancels inside `twistDualVec4`:
    have hdual_eq_pderiv : ∀ p : Fin 4,
        twistDualVec4 (endMetric4 S) (endKillingVec4 S A) x_end p =
          ∑ m : Fin 4, ∑ c' : Fin 3, ∑ d : Fin 4,
            leviCivita4 p m c'.succ d *
              covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end m *
              pderiv4 c'.succ
                (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z d) x_end := by
      intro p
      unfold twistDualVec4 covDerivCovec4
      have hchr_symm : ∀ τ c d : Fin 4,
          christoffel4 (endMetric4 S) x_end τ d c =
            christoffel4 (endMetric4 S) x_end τ c d := by
        intro τ c d
        have hev_dc : (fun z => endMetric4 S z d c) =ᶠ[nhds x_end]
            (fun z => endMetric4 S z c d) := by
          filter_upwards [hU_open.mem_nhds hx_end_U] with z hz
          exact hg_symm_on z hz d c
        have hpd_dc : ∀ ρ : Fin 4,
            pderiv4 ρ (fun z => endMetric4 S z d c) x_end =
              pderiv4 ρ (fun z => endMetric4 S z c d) x_end := fun ρ => by
          unfold pderiv4
          rw [hev_dc.fderiv_eq]
        unfold christoffel4
        congr 1
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [hpd_dc ρ]; ring
      have hchr_cancel : ∀ m : Fin 4,
          (∑ c : Fin 4, ∑ d : Fin 4,
            leviCivita4 p m c d *
              covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end m *
              (pderiv4 c (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z d) x_end -
                ∑ τ : Fin 4, christoffel4 (endMetric4 S) x_end τ c d *
                  covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end τ)) =
          ∑ c : Fin 4, ∑ d : Fin 4,
            leviCivita4 p m c d *
              covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end m *
              pderiv4 c (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z d) x_end := by
        intro m
        have hzero :
            (∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 p m c d *
                covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end m *
                (∑ τ : Fin 4, christoffel4 (endMetric4 S) x_end τ c d *
                  covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end τ)) = 0 := by
          let S_cd : Fin 4 → Fin 4 → ℝ := fun c d =>
            ∑ τ : Fin 4, christoffel4 (endMetric4 S) x_end τ c d *
              covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end τ
          have hS_sym : ∀ c d : Fin 4, S_cd d c = S_cd c d := fun c d => by
            dsimp [S_cd]; simp_rw [hchr_symm]
          change (∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 p m c d *
                covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end m * S_cd c d) = 0
          have hswap : ∀ c d : Fin 4, leviCivita4 p m d c = -leviCivita4 p m c d :=
            leviCivita4_swap34 p m
          simp only [Fin.sum_univ_four]
          simp_rw [hS_sym 1 0, hS_sym 2 0, hS_sym 3 0, hS_sym 2 1, hS_sym 3 1, hS_sym 3 2,
            hswap 0 1, hswap 0 2, hswap 0 3, hswap 1 2, hswap 1 3, hswap 2 3,
            show leviCivita4 p m 0 0 = 0 by unfold leviCivita4; simp,
            show leviCivita4 p m 1 1 = 0 by unfold leviCivita4; simp,
            show leviCivita4 p m 2 2 = 0 by unfold leviCivita4; simp,
            show leviCivita4 p m 3 3 = 0 by unfold leviCivita4; simp]
          ring
        have hsub_dist :
            (∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 p m c d *
                covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end m *
                (pderiv4 c (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z d) x_end -
                  ∑ τ : Fin 4, christoffel4 (endMetric4 S) x_end τ c d *
                    covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end τ)) =
            (∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 p m c d *
                covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end m *
                pderiv4 c (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z d) x_end) -
            (∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 p m c d *
                covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end m *
                (∑ τ : Fin 4, christoffel4 (endMetric4 S) x_end τ c d *
                  covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end τ)) := by
          simp_rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        rw [hsub_dist, hzero, sub_zero]
      simp_rw [hchr_cancel]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.sum_univ_succ]
      have hc0 :
          (∑ d : Fin 4,
            leviCivita4 p m 0 d *
              covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end m *
              pderiv4 0 (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z d) x_end) =
          0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [hp0_low_zero d, mul_zero]
      rw [hc0, zero_add]
    have htw_end_le : ∀ k : Fin 3,
        |twistOneForm4 (endMetric4 S) (endKillingVec4 S A) x_end k.succ| ≤
          (6000000 * K_max ^ 2 / r_w ^ 2) * ρ_w := by
      intro k
      unfold twistOneForm4
      rw [abs_mul, abs_neg, abs_inv]
      have hsdet_ge_half : (1 / 2 : ℝ) ≤ |Real.sqrt (-(endMetric4 S x_end).det)| := by
        have h15 : 1536 * K_max / r_w ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hrw_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]
        have hb := le_trans hsdet_rw h15
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        linarith [(abs_le.mp hb).1]
      have hsdet_inv_le2 : |Real.sqrt (-(endMetric4 S x_end).det)|⁻¹ ≤ 2 := by
        calc |Real.sqrt (-(endMetric4 S x_end).det)|⁻¹
            ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsdet_ge_half
          _ = 2 := by norm_num
      simp_rw [hdual_eq_pderiv]
      have hsum_tw :
          |∑ p : Fin 4, endMetric4 S x_end k.succ p *
            ∑ m : Fin 4, ∑ c' : Fin 3, ∑ d : Fin 4,
              leviCivita4 p m c'.succ d *
                covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end m *
                pderiv4 c'.succ
                  (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z d) x_end| ≤
          (3000000 * K_max ^ 2 / r_w ^ 2) * ρ_w := by
        simp_rw [Finset.mul_sum]
        calc _ ≤ ∑ p : Fin 4, ∑ m : Fin 4, ∑ c' : Fin 3, ∑ d : Fin 4,
                  |endMetric4 S x_end k.succ p *
                    (leviCivita4 p m c'.succ d *
                      covectorLower4 (endMetric4 S) (endKillingVec4 S A) x_end m *
                      pderiv4 c'.succ
                        (fun z => covectorLower4 (endMetric4 S) (endKillingVec4 S A) z d) x_end)| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun _ _ =>
                  le_trans (Finset.abs_sum_le_sum_abs _ _)
                    (Finset.sum_le_sum fun _ _ =>
                      le_trans (Finset.abs_sum_le_sum_abs _ _)
                        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)))
          _ ≤ ∑ _p : Fin 4, ∑ _m : Fin 4, ∑ _c' : Fin 3, ∑ _d : Fin 4,
                ((13000 * K_max ^ 2 / r_w ^ 2) * ρ_w) := by
              refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun m _ =>
                Finset.sum_le_sum fun c' _ => Finset.sum_le_sum fun d _ => ?_
              by_cases hlev0 : leviCivita4 p m c'.succ d = 0
              · rw [hlev0, zero_mul, zero_mul, mul_zero, abs_zero]
                positivity
              · have hlev1 : |leviCivita4 p m c'.succ d| ≤ 1 :=
                  abs_leviCivita4_le_one p m c'.succ d
                rw [abs_mul, abs_mul, abs_mul]
                -- Since `c'.succ ≠ 0` and `leviCivita4 p m c'.succ d ≠ 0`, at least one of `p, m, d` is `0`!
                have hzero_in : p = 0 ∨ m = 0 ∨ d = 0 := by
                  by_contra hnone
                  push Not at hnone
                  obtain ⟨p', rfl⟩ := Fin.exists_succ_eq.mpr hnone.1
                  obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.mpr hnone.2.1
                  obtain ⟨d', rfl⟩ := Fin.exists_succ_eq.mpr hnone.2.2
                  exact hlev0 (leviCivita4_succ_eq_zero p' m' c' d')
                rcases hzero_in with rfl | rfl | rfl
                · -- Case `p = 0`: `m ≠ 0` and `d ≠ 0` (since `leviCivita4 0 m c'.succ d ≠ 0`)!
                  have hm_ne : m ≠ 0 := fun hm => hlev0 (by subst hm; unfold leviCivita4; simp)
                  have hd_ne : d ≠ 0 := fun hd => hlev0 (by subst hd; unfold leviCivita4; simp)
                  obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.mpr hm_ne
                  obtain ⟨d', rfl⟩ := Fin.exists_succ_eq.mpr hd_ne
                  have hgk0 : |endMetric4 S x_end k.succ 0| ≤ 3 * K_max / r_w ^ 2 := by
                    rw [hg_symm_on x_end hx_end_U k.succ 0]; exact hg0i_le k
                  calc _ ≤ (3 * K_max / r_w ^ 2) * (1 * (16 * ρ_w) * (48 * K_max)) :=
                        mul_le_mul hgk0
                          (mul_le_mul
                            (mul_le_mul hlev1 (hlow_sp_le m') (abs_nonneg _) zero_le_one)
                            (hp_low_sp_le c' d') (abs_nonneg _) (by positivity))
                          (by positivity) (by positivity)
                    _ = (2304 * K_max ^ 2 / r_w ^ 2) * ρ_w := by ring
                    _ ≤ (13000 * K_max ^ 2 / r_w ^ 2) * ρ_w :=
                        mul_le_mul_of_nonneg_right
                          (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) (by positivity)) hρ_nn
                · -- Case `m = 0`: `d ≠ 0`!
                  have hd_ne : d ≠ 0 := fun hd => hlev0 (by subst hd; unfold leviCivita4; simp)
                  obtain ⟨d', rfl⟩ := Fin.exists_succ_eq.mpr hd_ne
                  calc _ ≤ 2 * (1 * ((126 * K_max / r_w ^ 2) * ρ_w) * (48 * K_max)) :=
                        mul_le_mul (hg_le2 k.succ p)
                          (mul_le_mul
                            (mul_le_mul hlev1 hlow0_le (abs_nonneg _) zero_le_one)
                            (hp_low_sp_le c' d') (abs_nonneg _) (by positivity))
                          (by positivity) (by norm_num)
                    _ = (12096 * K_max ^ 2 / r_w ^ 2) * ρ_w := by ring
                    _ ≤ (13000 * K_max ^ 2 / r_w ^ 2) * ρ_w :=
                        mul_le_mul_of_nonneg_right
                          (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) (by positivity)) hρ_nn
                · -- Case `d = 0`: `m ≠ 0`!
                  have hm_ne : m ≠ 0 := fun hm => hlev0 (by subst hm; unfold leviCivita4; simp)
                  obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.mpr hm_ne
                  calc _ ≤ 2 * (1 * (16 * ρ_w) * (65 * K_max / r_w ^ 2)) :=
                        mul_le_mul (hg_le2 k.succ p)
                          (mul_le_mul
                            (mul_le_mul hlev1 (hlow_sp_le m') (abs_nonneg _) zero_le_one)
                            (hp_low0_le c') (abs_nonneg _) (by positivity))
                          (by positivity) (by norm_num)
                    _ = (2080 * K_max / r_w ^ 2) * ρ_w := by ring
                    _ ≤ (13000 * K_max ^ 2 / r_w ^ 2) * ρ_w :=
                        mul_le_mul_of_nonneg_right
                          (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) (by positivity)) hρ_nn
          _ = (2496000 * K_max ^ 2 / r_w ^ 2) * ρ_w := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              norm_num; ring
          _ ≤ (3000000 * K_max ^ 2 / r_w ^ 2) * ρ_w :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre, hrw_gt_4Cpre, hrw_pow2, hrw_pow4]) (by positivity)) hρ_nn
      calc _ ≤ 2 * ((3000000 * K_max ^ 2 / r_w ^ 2) * ρ_w) :=
            mul_le_mul hsdet_inv_le2 hsum_tw (abs_nonneg _) (by norm_num)
        _ = (6000000 * K_max ^ 2 / r_w ^ 2) * ρ_w := by ring
    have hG_bnd : ∀ a : Fin 3,
        |∑ i : Fin 3,
          (fderiv ℝ Φ_align w (basisVec3 a)) i *
            twistOneForm4 S.toExterior.g A.Z x_ext i.succ| ≤
          (C_pre / r_w ^ 2) * ρ_w := by
      intro a
      rw [hfderiv_Φ_align_pull _ a]
      have h6CD : 6 * C_D ≤ r_w := by linarith only [hCpre_gt_CD, hrw_gt_4Cpre, hCpre_pos]
      have hba_norm : euclidNorm3 (basisVec3 a) = 1 := by
        fin_cases a <;>
          (unfold euclidNorm3 euclidNormSq3; simp [basisVec3])
      have hfd_a_le2 : ∀ k : Fin 3, |(fderiv ℝ Ψ_align_inv w (basisVec3 a)) k| ≤ 2 := by
        intro k
        have h1 := le_trans (coord_abs_le_euclidNorm3 _ k)
          (hfderiv_Ψ_align_inv_le2 w hw₀ h6CD (basisVec3 a))
        rwa [hba_norm, mul_one] at h1
      calc _ ≤ ∑ k : Fin 3,
                |(fderiv ℝ Ψ_align_inv w (basisVec3 a)) k *
                  (∑ i : Fin 3, (fderiv ℝ S.Φ_end y (basisVec3 k)) i *
                    twistOneForm4 S.toExterior.g A.Z x_ext i.succ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 3, (2 * ((6000000 * K_max ^ 2 / r_w ^ 2) * ρ_w)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, hx_ext_eq, abs_pullback_twistOneForm4_end_eq4 S A hy_end k]
            exact mul_le_mul (hfd_a_le2 k) (htw_end_le k) (abs_nonneg _) (by norm_num)
        _ = (36000000 * K_max ^ 2 / r_w ^ 2) * ρ_w := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ (C_pre / r_w ^ 2) * ρ_w :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith only [hK1, hK2, hK2_le_Cpre]) (by positivity)) hρ_nn

    exact hG_bnd

/-- Global construction of the outer `SO(3)`-aligned Bochner chart and `ρ_w`-factored asymptotic
package `OuterAlignedBochnerData4 S A`. -/
theorem exists_outer_aligned_bochner_data4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    Nonempty (OuterAlignedBochnerData4 S A) := by
  obtain ⟨B⟩ := exists_aligned_setup4 S A
  exact ⟨
    { R_out := B.R_final
      R_out_ge_one := B.hRf_ge1
      C_out := B.C_pre
      C_out_pos := B.hCpre_pos
      ε_z := B.ε_z
      ε_z_cases := B.hε_z_cases
      Q_out := B.Q_final
      Q_out_open := B.hQf_open
      Q_out_sub_Q_end := B.hQf_sub_Qend
      Φ_align := B.Φ_align
      Φ_align_inv := B.Φ_align_inv
      Φ_align_smooth := B.hΦ_align_cd
      Φ_align_inv_smooth := B.hΦ_align_inv_cd
      Φ_align_maps := B.hΦ_align_maps
      Φ_align_inv_maps := B.hΦ_align_inv_maps
      Φ_align_left_inv := B.hΦ_align_left
      Φ_align_right_inv := B.hΦ_align_right
      covers_outer := B.hcovers_outer
      equivariant := B.hequiv_Φ
      equivariant_inv := B.hequiv_Φ_inv
      axis_iff := B.haxis_iff
      stationary_norm_bound := fun w hw => (aligned_setup_bounds_ABCD S A B hw).1
      mixed_gram_bound := fun w hw => (aligned_setup_bounds_ABCD S A B hw).2.1
      axial_norm_bound := fun w hw => (aligned_setup_bounds_ABCD S A B hw).2.2.1
      orbit_area_bound := fun w hw => (aligned_setup_bounds_ABCD S A B hw).2.2.2.1
      orbit_area_fderiv_bound := fun w hw => (aligned_setup_bound_E S A B hw).1
      weyl_conjugate_pullback_bound := fun w hw => aligned_setup_bound_F S A B hw
      twist_pullback_bound := fun w hw => aligned_setup_bound_G S A B hw }⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
