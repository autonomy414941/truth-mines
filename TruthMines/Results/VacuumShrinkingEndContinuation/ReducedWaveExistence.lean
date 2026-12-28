module

public import TruthMines.Results.VacuumShrinkingEndContinuation.PeriodicReducedWave

/-!
# Subgraph Uniqueness, Bianchi Constraint Propagation, and Synchronous Vacuum Continuation (Stage IIIc)

Completes **Proof III** (`Equality and propagation of the constraints` and synchronous coordinate
restoration near the candidate tip):

1. **Section 1 — Unified Scalar-Family Wave Current and Smooth-Cutoff Outflow Divergence–Grönwall**:
   * Packages any finite family of `C²` scalar fields `u : ι → SpacetimePt4 → ℝ` and symmetric
     near-Minkowski principal metric `g_p` into the quadratic symmetric-hyperbolic current
     `waveFamilyCurrent4 g_p u z μ = (1 / 2) ∑_a (jetVec5 (u a) z)ᵀ A^μ(g_p z) (jetVec5 (u a) z)`,
     reusing `redWaveA0`, `redWaveAk`, `redWaveA0_posDef_and_quad_bounds`, and
     `redWaveConormal_quad_nonneg` directly from `PeriodicReducedWave.lean`.
   * Proves uniform `L²` 1-jet coercivity, future-causal conormal nonnegativity, polynomial
     shrinking-ball conormal timelikeness (`d(‖x‖² - R(s)²)` with speed `4`), exact coordinate
     divergence, and the master smooth-cutoff outflow Grönwall vanishing theorem
     (`smooth_cutoff_outflow_current_zero`) with inner cylinder excision `O(r_exc²)`.
2. **Section 2 — Old-Subgraph Metric Identification (`g = D.g_bar` below `u = D.L_trans x`)**:
   * Applies `exists_periodic_reduced_wave_at_slice D` at an initial slice `s₀ < 0` close to `0`,
     rewrites `g - D.g_bar` on `D.U_sub_tip` with `D.g_bar` principal matrices via
     `reducedRicci4_eq_wave_plus_symLower`, converts `D.hL_off_tip_spacelike` into strict
     conormal timelikeness for `(D.g_bar)⁻¹`, and deduces `g = D.g_bar` on the shrinking-ball
     subgraph `{s₀ ≤ u < D.L_trans x, ‖x‖ < R(u)}` (and up to `u = D.L_trans x` by continuity).
3. **Section 3 — Contracted Second Bianchi Wave Equation and Enlarged-Graph Constraint Propagation**:
   * Contracts `covDerivRiemann4_second_bianchi` twice for any smooth Lorentzian solution of
     `reducedRicci4 g P = 0` (`Ric_{ab} = (1/2)(∇_a C_b + ∇_b C_a)`) to obtain the homogeneous
     linear wave bound `|∑_{α, β} (g z)⁻¹ α β * ∂_α ∂_β C_ν(z)| ≤ M_C ∑_d ‖jetVec5 (C_d) z‖`.
   * Propagates `waveGaugeCovec4 g P = 0` across `u - D.L_trans x < α(u)` (linear slope `m₀ > 0`
     away from `x = 0` on `[s₀, s₁]`, then `α' = -K₁ α` across `u = 0` on `[s₁, s_top]`), proving
     `SatisfiesEinsteinVacuum4 g U_vac` on an open ball `U_vac = Metric.ball 0 r_vac` around `0`.
4. **Section 4 — Normal-Geodesic Synchronous Coordinate Restoration (`SynchronousTipVacuumData4`)**:
   * Shoots unit normal geodesics in `(U_vac, g)` from an earlier synchronous disk
     `{u = s_sync} ⊂ {u < D.L_trans x}` (`g = D.g_bar`), proves by geodesic ODE uniqueness that the
     old subgraph is fixed point-by-point (`Ψ_sync z = z` for `z 0 < D.L_trans (spatialPart4 z)`),
     verifies invertibility at `0` and Gauss's Lemma (`g_sync 0 0 = -1`, `g_sync 0 (i+1) = 0`),
     and delivers `exists_synchronous_vacuum_continuation_near_tip`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set Topology
open scoped ENNReal NNReal Real ContDiff Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Unified Scalar-Family Wave Current and Smooth-Cutoff Outflow Divergence–Grönwall -/

/-- Smooth polynomial squared Euclidean norm `∑_{i=0}^2 (x i)² = ‖x‖²` on `Vec3`. -/
def rweNormSq3 (x : Vec3) : ℝ :=
  ∑ i : Fin 3, (x i) ^ 2

lemma rweNormSq3_eq_norm_sq (x : Vec3) : rweNormSq3 x = ‖x‖ ^ 2 := by
  simp [rweNormSq3, PiLp.norm_sq_eq_of_L2]

lemma contDiff_rweNormSq3 : ContDiff ℝ (⊤ : ℕ∞) rweNormSq3 := by
  unfold rweNormSq3
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).pow 2

lemma hasFDerivAt_rweNormSq3 (x : Vec3) :
    HasFDerivAt rweNormSq3
      (∑ i : Fin 3, (2 * x i) • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) x := by
  unfold rweNormSq3
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have h1 := ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  have heq_clm : ((2 : ℕ) • ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) x) ^ (2 - 1)) •
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) =
      (2 * x i) • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) := by
    ext v
    change ((2 : ℕ) • (x i) ^ 1) * v i = (2 * x i) * v i
    rw [nsmul_eq_mul]; push_cast; ring
  rwa [heq_clm] at h1

lemma pderiv3_rweNormSq3 (x : Vec3) (k : Fin 3) :
    pderiv3 k rweNormSq3 x = 2 * x k := by
  unfold pderiv3
  rw [(hasFDerivAt_rweNormSq3 x).fderiv]
  change (∑ i : Fin 3, (2 * x i) * (basisVec3 k) i) = 2 * x k
  simp only [Fin.sum_univ_three]
  fin_cases k <;> simp [basisVec3, EuclideanSpace.single]

/-- `5`-component 1-jet `(f(z), ∂_0 f(z), ∂_1 f(z), ∂_2 f(z), ∂_3 f(z))` of a scalar field `f`. -/
def jetVec5 (f : SpacetimePt4 → ℝ) (z : SpacetimePt4) : Fin 5 → ℝ :=
  fun c =>
    if c = 0 then f z
    else if c = 1 then pderivE4 0 f z
    else if hc : 2 ≤ c.val then pderivE4 (spatialIdx4 ⟨c.val - 2, by omega⟩) f z
    else 0

@[simp]
lemma jetVec5_zero (f : SpacetimePt4 → ℝ) (z : SpacetimePt4) :
    jetVec5 f z 0 = f z := rfl

@[simp]
lemma jetVec5_one (f : SpacetimePt4 → ℝ) (z : SpacetimePt4) :
    jetVec5 f z 1 = pderivE4 0 f z := rfl

@[simp]
lemma jetVec5_qSlot (f : SpacetimePt4 → ℝ) (z : SpacetimePt4) (i : Fin 3) :
    jetVec5 f z (qSlotIdx5 i) = pderivE4 (spatialIdx4 i) f z := by
  dsimp only [jetVec5, qSlotIdx5]
  have h0 : (⟨i.val + 2, by omega⟩ : Fin 5) ≠ 0 := by intro h; cases h
  have h1 : (⟨i.val + 2, by omega⟩ : Fin 5) ≠ 1 := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h2 : 2 ≤ (⟨i.val + 2, by omega⟩ : Fin 5).val := by dsimp; omega
  have hs : (⟨(⟨i.val + 2, by omega⟩ : Fin 5).val - 2, by omega⟩ : Fin 3) = i := by
    ext; dsimp; omega
  simp only [h0, h1, h2, hs, ↓reduceIte, ↓reduceDIte]

/-- Principal matrix `A^μ(G)` (`μ : Fin 4`): `redWaveA0 G` for `μ = 0` and
`redWaveAk G ⟨μ.val - 1, _⟩` for `μ = 1, 2, 3`. -/
def redWaveMat4 (G : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) : Matrix (Fin 5) (Fin 5) ℝ :=
  if hμ : μ = 0 then redWaveA0 G else redWaveAk G ⟨μ.val - 1, by omega⟩

@[simp]
lemma redWaveMat4_zero (G : Matrix (Fin 4) (Fin 4) ℝ) :
    redWaveMat4 G 0 = redWaveA0 G := rfl

@[simp]
lemma redWaveMat4_spatial (G : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 3) :
    redWaveMat4 G (spatialIdx4 k) = redWaveAk G k := rfl

private lemma dotProduct_mulVec_eq_sum {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    dotProduct v (M.mulVec v) = ∑ c : n, ∑ d : n, (v c * M c d) * v d := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

private lemma redWaveMat4_entry_cases (μ : Fin 4) (c d : Fin 5) :
    (∀ G : Matrix (Fin 4) (Fin 4) ℝ, redWaveMat4 G μ c d = 0) ∨
    (∀ G : Matrix (Fin 4) (Fin 4) ℝ, redWaveMat4 G μ c d = 1) ∨
    (∃ α β : Fin 4, ∀ G : Matrix (Fin 4) (Fin 4) ℝ,
      redWaveMat4 G μ c d = (symPart4 G)⁻¹ α β) ∨
    (∃ α β : Fin 4, ∀ G : Matrix (Fin 4) (Fin 4) ℝ,
      redWaveMat4 G μ c d = - (symPart4 G)⁻¹ α β) ∨
    (∃ α β : Fin 4, ∀ G : Matrix (Fin 4) (Fin 4) ℝ,
      redWaveMat4 G μ c d = -2 * (symPart4 G)⁻¹ α β) := by
  by_cases hμ : μ = 0
  · subst hμ
    by_cases h00 : c = 0 ∧ d = 0
    · exact Or.inr (Or.inl fun G => by simp [redWaveMat4, redWaveA0, h00])
    · by_cases h11 : c = 1 ∧ d = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 0, fun G => by
          simp [redWaveMat4, redWaveA0, h11]⟩)))
      · by_cases hc : 2 ≤ c.val
        · by_cases hd : 2 ≤ d.val
          · exact Or.inr (Or.inr (Or.inl
              ⟨spatialIdx4 ⟨c.val - 2, by omega⟩, spatialIdx4 ⟨d.val - 2, by omega⟩,
               fun G => by simp [redWaveMat4, redWaveA0, h00, h11, hc, hd]⟩))
          · exact Or.inl fun G => by simp [redWaveMat4, redWaveA0, h00, h11, hc, hd]
        · exact Or.inl fun G => by simp [redWaveMat4, redWaveA0, h00, h11, hc]
  · let k : Fin 3 := ⟨μ.val - 1, by omega⟩
    by_cases hc1 : c = 1
    · by_cases hd1 : d = 1
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, spatialIdx4 k, fun G => by
          simp [redWaveMat4, redWaveAk, hμ, hc1, hd1, k]⟩)))
      · by_cases hd : 2 ≤ d.val
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨spatialIdx4 k, spatialIdx4 ⟨d.val - 2, by omega⟩, fun G => by
              simp [redWaveMat4, redWaveAk, hμ, hc1, hd1, hd, k]⟩)))
        · exact Or.inl fun G => by simp [redWaveMat4, redWaveAk, hμ, hc1, hd1, hd]
    · by_cases hd1 : d = 1
      · by_cases hc : 2 ≤ c.val
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨spatialIdx4 ⟨c.val - 2, by omega⟩, spatialIdx4 k, fun G => by
              simp [redWaveMat4, redWaveAk, hμ, hc1, hd1, hc, k]⟩)))
        · exact Or.inl fun G => by simp [redWaveMat4, redWaveAk, hμ, hc1, hd1, hc]
      · exact Or.inl fun G => by simp [redWaveMat4, redWaveAk, hμ, hc1, hd1]

lemma redWaveMat4_isSymm (G : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) :
    (redWaveMat4 G μ).IsSymm := by
  by_cases hμ : μ = 0
  · subst hμ; exact redWaveA0_isSymm G
  · dsimp only [redWaveMat4]; simp only [hμ, ↓reduceDIte]; exact redWaveAk_isSymm G _

/-- Quadratic symmetric-hyperbolic wave current
`J^μ(z) = (1 / 2) ∑_{a : ι} (jetVec5 (u a) z)ᵀ A^μ(g_p z) (jetVec5 (u a) z)` for a finite family
of scalar fields `u : ι → SpacetimePt4 → ℝ` and principal metric `g_p`. -/
def waveFamilyCurrent4 {ι : Type*} [Fintype ι] (g_p : Sym2Field4)
    (u : ι → SpacetimePt4 → ℝ) (z : SpacetimePt4) (μ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : ι,
    dotProduct (jetVec5 (u a) z) ((redWaveMat4 (g_p z) μ).mulVec (jetVec5 (u a) z))

/-- Squared Euclidean 1-jet norm `∑_{a : ι} ∑_{c : Fin 5} (jetVec5 (u a) z c)²`. -/
def waveFamilyJetSq {ι : Type*} [Fintype ι]
    (u : ι → SpacetimePt4 → ℝ) (z : SpacetimePt4) : ℝ :=
  ∑ a : ι, ∑ c : Fin 5, (jetVec5 (u a) z c) ^ 2

lemma waveFamilyJetSq_nonneg {ι : Type*} [Fintype ι]
    (u : ι → SpacetimePt4 → ℝ) (z : SpacetimePt4) :
    0 ≤ waveFamilyJetSq u z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Spectral equivalence `(1 / 4) ‖V‖² ≤ J⁰ ≤ (3 / 4) ‖V‖²` and future-causal conormal
nonnegativity `0 ≤ ∑_μ ξ_μ J^μ(z)` of `waveFamilyCurrent4`. -/
lemma waveFamilyCurrent4_coercive_and_conormal {ι : Type*} [Fintype ι]
    {g_p : Sym2Field4} {z : SpacetimePt4}
    (hnear : matL1Norm4 (symPart4 (g_p z) - etaMat4) ≤ 1 / 5)
    (u : ι → SpacetimePt4 → ℝ) :
    ((1 / 4 : ℝ) * waveFamilyJetSq u z ≤ waveFamilyCurrent4 g_p u z 0 ∧
     waveFamilyCurrent4 g_p u z 0 ≤ (3 / 4 : ℝ) * waveFamilyJetSq u z) ∧
    (∀ {ξ : Fin 4 → ℝ}, 0 < ξ 0 →
      dotProduct ξ (((symPart4 (g_p z))⁻¹).mulVec ξ) ≤ 0 →
      0 ≤ ∑ μ : Fin 4, ξ μ * waveFamilyCurrent4 g_p u z μ) := by
  obtain ⟨hquad, _, _⟩ := redWaveA0_posDef_and_quad_bounds hnear
  refine ⟨⟨?_, ?_⟩, fun {ξ} hξ0 hξc => ?_⟩
  · dsimp only [waveFamilyCurrent4, waveFamilyJetSq, redWaveMat4_zero]
    have hsum : ∑ a : ι, (1 / 2 : ℝ) * ∑ c : Fin 5, (jetVec5 (u a) z c) ^ 2 ≤
        ∑ a : ι, dotProduct (jetVec5 (u a) z) ((redWaveA0 (g_p z)).mulVec (jetVec5 (u a) z)) :=
      Finset.sum_le_sum fun a _ => (hquad (jetVec5 (u a) z)).1
    rw [← Finset.mul_sum] at hsum; linarith
  · dsimp only [waveFamilyCurrent4, waveFamilyJetSq, redWaveMat4_zero]
    have hsum : ∑ a : ι, dotProduct (jetVec5 (u a) z) ((redWaveA0 (g_p z)).mulVec (jetVec5 (u a) z)) ≤
        ∑ a : ι, (3 / 2 : ℝ) * ∑ c : Fin 5, (jetVec5 (u a) z c) ^ 2 :=
      Finset.sum_le_sum fun a _ => (hquad (jetVec5 (u a) z)).2
    rw [← Finset.mul_sum] at hsum; linarith
  · have hterm : ∀ a : ι,
        (∑ μ : Fin 4, ξ μ *
          dotProduct (jetVec5 (u a) z) ((redWaveMat4 (g_p z) μ).mulVec (jetVec5 (u a) z))) =
        dotProduct (jetVec5 (u a) z) ((redWaveConormal (g_p z) ξ).mulVec (jetVec5 (u a) z)) := by
      intro a
      have s1 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have s2 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have s3 : (3 : Fin 4) = spatialIdx4 2 := rfl
      dsimp only [redWaveConormal, dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_five,
        s1, s2, s3, redWaveMat4_zero, redWaveMat4_spatial,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hrw : (∑ μ : Fin 4, ξ μ * waveFamilyCurrent4 g_p u z μ) =
        (1 / 2 : ℝ) * ∑ a : ι,
          dotProduct (jetVec5 (u a) z) ((redWaveConormal (g_p z) ξ).mulVec (jetVec5 (u a) z)) := by
      dsimp only [waveFamilyCurrent4]
      simp_rw [← mul_assoc, mul_comm (ξ _) (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => hterm a
    rw [hrw]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a _ => redWaveConormal_quad_nonneg hnear hξ0 hξc (jetVec5 (u a) z))

/-- Polynomial outer shrinking-ball conormal `(8 * ρ, 2 * x_0, 2 * x_1, 2 * x_2)` of
`‖x‖² - R(s)²` (`R'(s) = -4`, `ρ = R(s) > 0`) is strictly future-timelike for every near-Minkowski
metric (`matL1Norm4 (symPart4 G - etaMat4) ≤ 1 / 5`) whenever `‖x‖² ≤ (2 * ρ)²`. -/
lemma outerBall_conormal_timelike {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hnear : matL1Norm4 (symPart4 G - etaMat4) ≤ 1 / 5)
    {ρ : ℝ} (hρ : 0 < ρ) {x : Vec3} (hx : rweNormSq3 x ≤ (2 * ρ) ^ 2) :
    let ξ : Fin 4 → ℝ := fun μ =>
      if hμ : μ = 0 then 8 * ρ else 2 * x ⟨μ.val - 1, by omega⟩
    0 < ξ 0 ∧ dotProduct ξ (((symPart4 G)⁻¹).mulVec ξ) ≤ - (4 * ρ ^ 2) := by
  intro ξ
  have hξ0 : 0 < ξ 0 := by change 0 < 8 * ρ; positivity
  refine ⟨hξ0, ?_⟩
  obtain ⟨_, _, hinv_l1⟩ := near_etaMat4_invertible_and_inv_bound hnear
  have hl1 : matL1Norm4 ((symPart4 G)⁻¹ - etaMat4) ≤ 1 / 4 := by linarith [hinv_l1, hnear]
  let D_inv := (symPart4 G)⁻¹ - etaMat4
  have hdecomp : dotProduct ξ (((symPart4 G)⁻¹).mulVec ξ) =
      dotProduct ξ (etaMat4.mulVec ξ) + dotProduct ξ (D_inv.mulVec ξ) := by
    have heq : (symPart4 G)⁻¹ = etaMat4 + D_inv := by dsimp only [D_inv]; abel
    rw [heq, Matrix.add_mulVec, dotProduct_add]
  have heta : dotProduct ξ (etaMat4.mulVec ξ) = - (64 * ρ ^ 2) + 4 * rweNormSq3 x := by
    dsimp only [ξ, etaMat4, minkowskiMetric4, dotProduct, Matrix.mulVec, rweNormSq3]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.diagonal_apply]
    norm_num; ring
  have hξ_sup : ∀ μ : Fin 4, |ξ μ| ≤ 8 * ρ := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ; change |8 * ρ| ≤ 8 * ρ; rw [abs_of_pos (by positivity)]
    · dsimp only [ξ]; simp only [hμ, ↓reduceDIte]
      let j : Fin 3 := ⟨μ.val - 1, by omega⟩
      have hxj_sq : (x j) ^ 2 ≤ (2 * ρ) ^ 2 :=
        le_trans (Finset.single_le_sum (f := fun i : Fin 3 => (x i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hx
      have hxj_abs : |x j| ≤ 2 * ρ := by
        have h1 := Real.sqrt_le_sqrt hxj_sq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h1
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      linarith
  have hpert : |dotProduct ξ (D_inv.mulVec ξ)| ≤ (1 / 4 : ℝ) * (8 * ρ) ^ 2 := by
    dsimp only [dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    calc |∑ μ : Fin 4, ∑ ν : Fin 4, ξ μ * (D_inv μ ν * ξ ν)|
        ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |ξ μ * (D_inv μ ν * ξ ν)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun μ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |D_inv μ ν| * (8 * ρ) ^ 2 := by
          refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
          rw [abs_mul, abs_mul]
          have hm : |ξ μ| * |ξ ν| ≤ (8 * ρ) * (8 * ρ) :=
            mul_le_mul (hξ_sup μ) (hξ_sup ν) (abs_nonneg _) (by positivity)
          nlinarith [abs_nonneg (D_inv μ ν), hm]
      _ = matL1Norm4 D_inv * (8 * ρ) ^ 2 := by
          dsimp only [matL1Norm4]
          simp_rw [← Finset.sum_mul]
      _ ≤ (1 / 4 : ℝ) * (8 * ρ) ^ 2 := mul_le_mul_of_nonneg_right hl1 (sq_nonneg _)
  have hpert_le : dotProduct ξ (D_inv.mulVec ξ) ≤ 16 * ρ ^ 2 := by
    have h1 := (abs_le.mp hpert).2
    linarith [show (1 / 4 : ℝ) * (8 * ρ) ^ 2 = 16 * ρ ^ 2 by ring]
  rw [hdecomp, heta]
  nlinarith [hx, hpert_le]

/-- Smoothness (`ContDiffOn ℝ 1`) of `waveFamilyCurrent4 g_p u` on an open set `U` when `g_p` is
`C¹` symmetric near-Minkowski (`≤ 1 / 5`) and each `u a` is `C²` on `U`. -/
lemma contDiffOn_one_waveFamilyCurrent4 {ι : Type*} [Fintype ι]
    {U : Set SpacetimePt4} (hU : IsOpen U)
    {g_p : Sym2Field4} (hg_cd : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun z => g_p z α β) U)
    (hg_sym : ∀ z ∈ U, (g_p z).IsSymm)
    (hg_near : ∀ z ∈ U, matL1Norm4 (g_p z - etaMat4) ≤ 1 / 5)
    {u : ι → SpacetimePt4 → ℝ}
    (hu_cd : ∀ a : ι, ContDiffOn ℝ (2 : ℕ) (u a) U)
    (μ : Fin 4) :
    ContDiffOn ℝ (1 : ℕ) (fun z => waveFamilyCurrent4 g_p u z μ) U := by
  have hdet_nz : ∀ z ∈ U, (g_p z).det ≠ 0 := fun z hz => by
    have hn : matL1Norm4 (symPart4 (g_p z) - etaMat4) ≤ 1 / 5 := by
      rw [symPart4_eq_self (hg_sym z hz)]; exact hg_near z hz
    have hlt := (near_etaMat4_invertible_and_inv_bound hn).2.1
    rw [symPart4_eq_self (hg_sym z hz)] at hlt
    exact ne_of_lt hlt
  have hinv_cd : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun z => (g_p z)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hg_cd hdet_nz
  have hsym_inv_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (1 : ℕ) (fun z => (symPart4 (g_p z))⁻¹ α β) U := by
    intro α β
    refine (hinv_cd α β).congr fun z hz => ?_
    rw [symPart4_eq_self (hg_sym z hz)]
  have hV_cd : ∀ (a : ι) (c : Fin 5), ContDiffOn ℝ (1 : ℕ) (fun z => jetVec5 (u a) z c) U := by
    intro a c
    have hu2 : ContDiffOn ℝ (1 + 1 : ℕ) (u a) U := hu_cd a
    fin_cases c
    · exact (hu_cd a).of_le (by decide)
    · exact contDiffOn_pderivE4 hU hu2 0
    · exact contDiffOn_pderivE4 hU hu2 (spatialIdx4 0)
    · exact contDiffOn_pderivE4 hU hu2 (spatialIdx4 1)
    · exact contDiffOn_pderivE4 hU hu2 (spatialIdx4 2)
  have hA_cd : ∀ c d : Fin 5,
      ContDiffOn ℝ (1 : ℕ) (fun z => redWaveMat4 (g_p z) μ c d) U := by
    intro c d
    rcases redWaveMat4_entry_cases μ c d with
      h0 | h1 | ⟨α, β, hij⟩ | ⟨α, β, hnij⟩ | ⟨α, β, h2ij⟩
    · simp_rw [h0]; exact contDiffOn_const
    · simp_rw [h1]; exact contDiffOn_const
    · simp_rw [hij]; exact hsym_inv_cd α β
    · simp_rw [hnij]; exact (hsym_inv_cd α β).neg
    · simp_rw [h2ij]; exact contDiffOn_const.mul (hsym_inv_cd α β)
  dsimp only [waveFamilyCurrent4, dotProduct, Matrix.mulVec]
  exact contDiffOn_const.mul (ContDiffOn.sum fun a _ =>
    ContDiffOn.sum fun c _ => (hV_cd a c).mul
      (ContDiffOn.sum fun d _ => (hA_cd c d).mul (hV_cd a d)))

/-- Exact single-scalar coordinate divergence identity for
`j_f^μ(z) = (1 / 2) (jetVec5 f z)ᵀ A^μ(g_p z) (jetVec5 f z)`. -/
private lemma single_scalar_waveCurrent_coordDiv_eq
    {U : Set SpacetimePt4} (hU : IsOpen U)
    {g_p : Sym2Field4} (hg_cd : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun z => g_p z α β) U)
    (hg_sym : ∀ z ∈ U, (g_p z).IsSymm)
    (hg_near : ∀ z ∈ U, matL1Norm4 (g_p z - etaMat4) ≤ 1 / 5)
    {f : SpacetimePt4 → ℝ} (hf_cd : ContDiffOn ℝ (2 : ℕ) f U)
    {z : SpacetimePt4} (hz : z ∈ U) :
    let J1 : SpacetimePt4 → Fin 4 → ℝ := fun w μ =>
      (1 / 2 : ℝ) * dotProduct (jetVec5 f w) ((redWaveMat4 (g_p w) μ).mulVec (jetVec5 f w))
    ∑ μ : Fin 4, pderivE4 μ (fun w => J1 w μ) z =
      f z * pderivE4 0 f z -
      pderivE4 0 f z *
        (∑ α : Fin 4, ∑ β : Fin 4, (g_p z)⁻¹ α β * pderivE4 α (pderivE4 β f) z) +
      (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ c : Fin 5, ∑ d : Fin 5,
        jetVec5 f z c * pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z * jetVec5 f z d := by
  intro J1
  have hdet_nz : ∀ w ∈ U, (g_p w).det ≠ 0 := fun w hw => by
    have hn : matL1Norm4 (symPart4 (g_p w) - etaMat4) ≤ 1 / 5 := by
      rw [symPart4_eq_self (hg_sym w hw)]; exact hg_near w hw
    have hlt := (near_etaMat4_invertible_and_inv_bound hn).2.1
    rw [symPart4_eq_self (hg_sym w hw)] at hlt
    exact ne_of_lt hlt
  have hinv_cd : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun w => (g_p w)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hg_cd hdet_nz
  have hsym_inv_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (1 : ℕ) (fun w => (symPart4 (g_p w))⁻¹ α β) U := fun α β =>
    (hinv_cd α β).congr fun w hw => by rw [symPart4_eq_self (hg_sym w hw)]
  have hV_diff : ∀ c : Fin 5, DifferentiableAt ℝ (fun w => jetVec5 f w c) z := by
    intro c
    have hf2 : ContDiffOn ℝ (1 + 1 : ℕ) f U := hf_cd
    have hc1 : ContDiffOn ℝ (1 : ℕ) (fun w => jetVec5 f w c) U := by
      fin_cases c
      · exact hf_cd.of_le (by decide)
      · exact contDiffOn_pderivE4 hU hf2 0
      · exact contDiffOn_pderivE4 hU hf2 (spatialIdx4 0)
      · exact contDiffOn_pderivE4 hU hf2 (spatialIdx4 1)
      · exact contDiffOn_pderivE4 hU hf2 (spatialIdx4 2)
    exact differentiableAt_of_contDiffOn hU le_rfl hc1 hz
  have hA_diff : ∀ (μ : Fin 4) (c d : Fin 5),
      DifferentiableAt ℝ (fun w => redWaveMat4 (g_p w) μ c d) z := by
    intro μ c d
    have hc1 : ContDiffOn ℝ (1 : ℕ) (fun w => redWaveMat4 (g_p w) μ c d) U := by
      rcases redWaveMat4_entry_cases μ c d with
        h0 | h1 | ⟨α, β, hij⟩ | ⟨α, β, hnij⟩ | ⟨α, β, h2ij⟩
      · simp_rw [h0]; exact contDiffOn_const
      · simp_rw [h1]; exact contDiffOn_const
      · simp_rw [hij]; exact hsym_inv_cd α β
      · simp_rw [hnij]; exact (hsym_inv_cd α β).neg
      · simp_rw [h2ij]; exact contDiffOn_const.mul (hsym_inv_cd α β)
    exact differentiableAt_of_contDiffOn hU le_rfl hc1 hz
  -- Product rule for `(1 / 2) ∑_{c, d} V_c A^μ_{cd} V_d` using symmetry of `A^μ`:
  have hμ_deriv : ∀ μ : Fin 4,
      pderivE4 μ (fun w => J1 w μ) z =
        (∑ c : Fin 5, ∑ d : Fin 5,
          jetVec5 f z c * redWaveMat4 (g_p z) μ c d * pderivE4 μ (fun w => jetVec5 f w d) z) +
        (1 / 2 : ℝ) * ∑ c : Fin 5, ∑ d : Fin 5,
          jetVec5 f z c * pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z * jetVec5 f z d := by
    intro μ
    have hfn : (fun w => J1 w μ) = fun w =>
        (1 / 2 : ℝ) * ∑ c : Fin 5, ∑ d : Fin 5,
          (jetVec5 f w c * redWaveMat4 (g_p w) μ c d) * jetVec5 f w d := by
      funext w
      change (1 / 2 : ℝ) * dotProduct (jetVec5 f w) ((redWaveMat4 (g_p w) μ).mulVec (jetVec5 f w)) = _
      rw [dotProduct_mulVec_eq_sum]
    rw [hfn, pderivE4_const_mul,
      pderivE4_finset_sum Finset.univ (fun c _ =>
        DifferentiableAt.fun_sum fun d _ => ((hV_diff c).fun_mul (hA_diff μ c d)).fun_mul (hV_diff d)) μ]
    have hinner : ∀ c : Fin 5,
        pderivE4 μ (fun w => ∑ d : Fin 5,
            (jetVec5 f w c * redWaveMat4 (g_p w) μ c d) * jetVec5 f w d) z =
          ∑ d : Fin 5,
            ((pderivE4 μ (fun w => jetVec5 f w c) z * redWaveMat4 (g_p z) μ c d +
              jetVec5 f z c * pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z) * jetVec5 f z d +
             (jetVec5 f z c * redWaveMat4 (g_p z) μ c d) * pderivE4 μ (fun w => jetVec5 f w d) z) := by
      intro c
      rw [pderivE4_finset_sum Finset.univ
        (fun d _ => ((hV_diff c).fun_mul (hA_diff μ c d)).fun_mul (hV_diff d)) μ]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [pderivE4_mul ((hV_diff c).fun_mul (hA_diff μ c d)) (hV_diff d) μ,
        pderivE4_mul (hV_diff c) (hA_diff μ c d) μ]
    simp_rw [hinner]
    have hsym_A := redWaveMat4_isSymm (g_p z) μ
    have hswap :
        (∑ c : Fin 5, ∑ d : Fin 5,
          pderivE4 μ (fun w => jetVec5 f w c) z * redWaveMat4 (g_p z) μ c d * jetVec5 f z d) =
        ∑ c : Fin 5, ∑ d : Fin 5,
          jetVec5 f z c * redWaveMat4 (g_p z) μ c d * pderivE4 μ (fun w => jetVec5 f w d) z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
      have hs : redWaveMat4 (g_p z) μ c d = redWaveMat4 (g_p z) μ d c := hsym_A.apply d c
      rw [hs]; ring
    linarith [show
      (1 / 2 : ℝ) * ∑ c : Fin 5, ∑ d : Fin 5,
        ((pderivE4 μ (fun w => jetVec5 f w c) z * redWaveMat4 (g_p z) μ c d +
          jetVec5 f z c * pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z) * jetVec5 f z d +
         (jetVec5 f z c * redWaveMat4 (g_p z) μ c d) * pderivE4 μ (fun w => jetVec5 f w d) z) =
      (1 / 2 : ℝ) * (∑ c : Fin 5, ∑ d : Fin 5,
        pderivE4 μ (fun w => jetVec5 f w c) z * redWaveMat4 (g_p z) μ c d * jetVec5 f z d) +
      (1 / 2 : ℝ) * (∑ c : Fin 5, ∑ d : Fin 5,
        jetVec5 f z c * redWaveMat4 (g_p z) μ c d * pderivE4 μ (fun w => jetVec5 f w d) z) +
      (1 / 2 : ℝ) * ∑ c : Fin 5, ∑ d : Fin 5,
        jetVec5 f z c * pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z * jetVec5 f z d by
      simp only [Fin.sum_univ_five]; ring]
  simp_rw [hμ_deriv, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  -- Principal sum `∑_μ Vᵀ A^μ (∂_μ V)` reduces via Clairaut + symmetry of `(g_p z)⁻¹`:
  have hinv_sym : (g_p z)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (hg_sym z hz).eq]
  have hf_at : ContDiffAt ℝ 2 f z := hf_cd.contDiffAt (hU.mem_nhds hz)
  have hc01 : pderivE4 0 (pderivE4 1 f) z = pderivE4 1 (pderivE4 0 f) z := pderivE4_comm hf_at 0 1
  have hc02 : pderivE4 0 (pderivE4 2 f) z = pderivE4 2 (pderivE4 0 f) z := pderivE4_comm hf_at 0 2
  have hc03 : pderivE4 0 (pderivE4 3 f) z = pderivE4 3 (pderivE4 0 f) z := pderivE4_comm hf_at 0 3
  have hV0_eq : ∀ μ : Fin 4, pderivE4 μ (fun w => jetVec5 f w 0) z = pderivE4 μ f z := fun _ => rfl
  have hV1_eq : ∀ μ : Fin 4, pderivE4 μ (fun w => jetVec5 f w 1) z = pderivE4 μ (pderivE4 0 f) z :=
    fun _ => rfl
  have hV2_eq : ∀ μ : Fin 4, pderivE4 μ (fun w => jetVec5 f w 2) z = pderivE4 μ (pderivE4 1 f) z :=
    fun _ => rfl
  have hV3_eq : ∀ μ : Fin 4, pderivE4 μ (fun w => jetVec5 f w 3) z = pderivE4 μ (pderivE4 2 f) z :=
    fun _ => rfl
  have hV4_eq : ∀ μ : Fin 4, pderivE4 μ (fun w => jetVec5 f w 4) z = pderivE4 μ (pderivE4 3 f) z :=
    fun _ => rfl
  have hj2 : jetVec5 f z 2 = pderivE4 1 f z := jetVec5_qSlot f z 0
  have hj3 : jetVec5 f z 3 = pderivE4 2 f z := jetVec5_qSlot f z 1
  have hj4 : jetVec5 f z 4 = pderivE4 3 f z := jetVec5_qSlot f z 2
  simp only [Fin.sum_univ_four, Fin.sum_univ_five,
    hV2_eq, hV3_eq, hV4_eq,
    jetVec5_zero, jetVec5_one, hj2, hj3, hj4]
  simp only [redWaveMat4, redWaveA0, redWaveAk, spatialIdx4,
    symPart4_eq_self (hg_sym z hz)]
  norm_num
  rw [hc01, hc02, hc03,
    hinv_sym.apply 0 1, hinv_sym.apply 0 2, hinv_sym.apply 0 3,
    hinv_sym.apply 1 2, hinv_sym.apply 1 3, hinv_sym.apply 2 3]
  ring

/-- **Coordinate Divergence Bound for `waveFamilyCurrent4` (`waveFamilyCurrent4_coordDiv_le`)**:
If on `U` (`IsOpen U`), `g_p` is `C¹` symmetric near-Minkowski (`≤ 1 / 5`) with
`|∂_μ ((g_p)⁻¹ α β)(z)| ≤ M_inv`, and `u : ι → SpacetimePt4 → ℝ` is `C²` satisfying the linear
homogeneous wave inequality
`(∑_{α, β} (g_p z)⁻¹ α β * ∂_α ∂_β (u a) z)² ≤ M_wave² * waveFamilyJetSq u z` at `z ∈ U`,
then `∑_μ ∂_μ J^μ(z) ≤ 4 * (1 + Fintype.card ι * M_wave + 20 * M_inv) * J⁰(z)`. -/
lemma waveFamilyCurrent4_coordDiv_le {ι : Type*} [Fintype ι]
    {U : Set SpacetimePt4} (hU : IsOpen U)
    {g_p : Sym2Field4} (hg_cd : ∀ α β : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun z => g_p z α β) U)
    (hg_sym : ∀ z ∈ U, (g_p z).IsSymm)
    (hg_near : ∀ z ∈ U, matL1Norm4 (g_p z - etaMat4) ≤ 1 / 5)
    {M_inv M_wave : ℝ} (hMinv_nn : 0 ≤ M_inv) (hMwave_nn : 0 ≤ M_wave)
    {u : ι → SpacetimePt4 → ℝ} (hu_cd : ∀ a : ι, ContDiffOn ℝ (2 : ℕ) (u a) U)
    {z : SpacetimePt4} (hz : z ∈ U)
    (hMinv : ∀ μ α β : Fin 4, |pderivE4 μ (fun w => (g_p w)⁻¹ α β) z| ≤ M_inv)
    (hwave : ∀ a : ι,
      (∑ α : Fin 4, ∑ β : Fin 4, (g_p z)⁻¹ α β * pderivE4 α (pderivE4 β (u a)) z) ^ 2 ≤
        M_wave ^ 2 * waveFamilyJetSq u z) :
    ∑ μ : Fin 4, pderivE4 μ (fun w => waveFamilyCurrent4 g_p u w μ) z ≤
      4 * (1 + (Fintype.card ι : ℝ) * M_wave + 20 * M_inv) * waveFamilyCurrent4 g_p u z 0 := by
  let J1 : ι → SpacetimePt4 → Fin 4 → ℝ := fun a w μ =>
    (1 / 2 : ℝ) * dotProduct (jetVec5 (u a) w) ((redWaveMat4 (g_p w) μ).mulVec (jetVec5 (u a) w))
  have hJ1_diff : ∀ (a : ι) (μ : Fin 4), DifferentiableAt ℝ (fun w => J1 a w μ) z := by
    intro a μ
    have hc1 := contDiffOn_one_waveFamilyCurrent4 (ι := Unit) hU hg_cd hg_sym hg_near
      (u := fun _ => u a) (fun _ => hu_cd a) μ
    have hfn : (fun w => J1 a w μ) = fun w => waveFamilyCurrent4 g_p (fun _ : Unit => u a) w μ := by
      funext w; simp [J1, waveFamilyCurrent4]
    rw [hfn]
    exact differentiableAt_of_contDiffOn hU le_rfl hc1 hz
  have hsum_swap :
      (∑ μ : Fin 4, pderivE4 μ (fun w => waveFamilyCurrent4 g_p u w μ) z) =
        ∑ a : ι, ∑ μ : Fin 4, pderivE4 μ (fun w => J1 a w μ) z := by
    have h1 : ∀ μ : Fin 4,
        pderivE4 μ (fun w => waveFamilyCurrent4 g_p u w μ) z =
          ∑ a : ι, pderivE4 μ (fun w => J1 a w μ) z := by
      intro μ
      have hfn : (fun w => waveFamilyCurrent4 g_p u w μ) = fun w => ∑ a : ι, J1 a w μ := by
        funext w; dsimp only [waveFamilyCurrent4, J1]; rw [Finset.mul_sum]
      rw [hfn]
      exact pderivE4_finset_sum Finset.univ (fun a _ => hJ1_diff a μ) μ
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hsum_swap]
  -- Entrywise derivative bound `|∂_μ A^μ_{cd}(z)| ≤ 2 * M_inv`:
  have hdA_le : ∀ (μ : Fin 4) (c d : Fin 5),
      |pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z| ≤ 2 * M_inv := by
    intro μ c d
    have hsym_ev : ∀ α β : Fin 4,
        (fun w => (symPart4 (g_p w))⁻¹ α β) =ᶠ[nhds z] fun w => (g_p w)⁻¹ α β := by
      intro α β
      filter_upwards [hU.mem_nhds hz] with w hw
      rw [symPart4_eq_self (hg_sym w hw)]
    rcases redWaveMat4_entry_cases μ c d with
      h0 | h1 | ⟨α, β, hij⟩ | ⟨α, β, hnij⟩ | ⟨α, β, h2ij⟩
    · simp_rw [h0]; rw [pderivE4_const]; simp; linarith
    · simp_rw [h1]; rw [pderivE4_const]; simp; linarith
    · simp_rw [hij]
      rw [pderivE4_eq_of_eventuallyEq _ (hsym_ev α β)]
      linarith [hMinv μ α β, hMinv_nn]
    · simp_rw [hnij]
      have hev : (fun w => - (symPart4 (g_p w))⁻¹ α β) =ᶠ[nhds z]
          fun w => (-1 : ℝ) * (g_p w)⁻¹ α β := by
        filter_upwards [hsym_ev α β] with w hw; rw [hw]; ring
      rw [pderivE4_eq_of_eventuallyEq _ hev, pderivE4_const_mul, abs_mul]
      have := hMinv μ α β; norm_num at *; linarith
    · simp_rw [h2ij]
      have hev : (fun w => -2 * (symPart4 (g_p w))⁻¹ α β) =ᶠ[nhds z]
          fun w => (-2 : ℝ) * (g_p w)⁻¹ α β := by
        filter_upwards [hsym_ev α β] with w hw; rw [hw]
      rw [pderivE4_eq_of_eventuallyEq _ hev, pderivE4_const_mul, abs_mul]
      have := hMinv μ α β; norm_num at *; linarith
  -- Bound each scalar `a : ι`:
  have hterm_a : ∀ a : ι,
      (∑ μ : Fin 4, pderivE4 μ (fun w => J1 a w μ) z) ≤
        (1 + 20 * M_inv) * (∑ c : Fin 5, (jetVec5 (u a) z c) ^ 2) +
        M_wave * waveFamilyJetSq u z := by
    intro a
    rw [single_scalar_waveCurrent_coordDiv_eq hU hg_cd hg_sym hg_near (hu_cd a) hz]
    let V := jetVec5 (u a) z
    have h1 : u a z * pderivE4 0 (u a) z ≤ (1 / 2 : ℝ) * ((V 0) ^ 2 + (V 1) ^ 2) := by
      have : 0 ≤ (V 0 - V 1) ^ 2 := sq_nonneg _
      change V 0 * V 1 ≤ _; nlinarith
    have hV1_sq : (pderivE4 0 (u a) z) ^ 2 ≤ waveFamilyJetSq u z := by
      have hc : (V 1) ^ 2 ≤ ∑ c : Fin 5, (V c) ^ 2 :=
        Finset.single_le_sum (f := fun c : Fin 5 => (V c) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ 1)
      exact le_trans hc (Finset.single_le_sum
        (f := fun b : ι => ∑ c : Fin 5, (jetVec5 (u b) z c) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    have h2 : - pderivE4 0 (u a) z *
        (∑ α : Fin 4, ∑ β : Fin 4, (g_p z)⁻¹ α β * pderivE4 α (pderivE4 β (u a)) z) ≤
        M_wave * waveFamilyJetSq u z := by
      let W_box := ∑ α : Fin 4, ∑ β : Fin 4, (g_p z)⁻¹ α β * pderivE4 α (pderivE4 β (u a)) z
      by_cases hMw0 : M_wave = 0
      · have hW0 : W_box ^ 2 ≤ 0 := by
          have hw := hwave a; rw [hMw0] at hw; simpa using hw
        have hWeq : W_box = 0 := sq_eq_zero_iff.mp (le_antisymm hW0 (sq_nonneg _))
        change - pderivE4 0 (u a) z * W_box ≤ _
        rw [hWeq, hMw0]; simp
      · have hMw_pos : 0 < M_wave := lt_of_le_of_ne hMwave_nn (Ne.symm hMw0)
        have hsq : 0 ≤ (M_wave * pderivE4 0 (u a) z + W_box) ^ 2 := sq_nonneg _
        have hprod : - (2 * M_wave) * (pderivE4 0 (u a) z * W_box) ≤
            M_wave ^ 2 * (pderivE4 0 (u a) z) ^ 2 + W_box ^ 2 := by nlinarith
        have hsum_le : M_wave ^ 2 * (pderivE4 0 (u a) z) ^ 2 + W_box ^ 2 ≤
            2 * M_wave ^ 2 * waveFamilyJetSq u z := by
          have hm := mul_le_mul_of_nonneg_left hV1_sq (sq_nonneg M_wave)
          have hw := hwave a
          dsimp only [W_box] at *; linarith
        have hle := le_trans hprod hsum_le
        change - pderivE4 0 (u a) z * W_box ≤ M_wave * waveFamilyJetSq u z
        nlinarith [hMw_pos, hle]
    have h3 : (1 / 2 : ℝ) * (∑ μ : Fin 4, ∑ c : Fin 5, ∑ d : Fin 5,
        V c * pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z * V d) ≤
        20 * M_inv * ∑ c : Fin 5, (V c) ^ 2 := by
      have hcd_le : ∀ (μ : Fin 4) (c d : Fin 5),
          V c * pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z * V d ≤
            M_inv * ((V c) ^ 2 + (V d) ^ 2) := by
        intro μ c d
        have habs : V c * pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z * V d ≤
            |pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z| * (|V c| * |V d|) := by
          have hle_abs := le_abs_self (V c * pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z * V d)
          rw [abs_mul, abs_mul] at hle_abs; linarith
        have h2cd : |V c| * |V d| ≤ (1 / 2 : ℝ) * ((V c) ^ 2 + (V d) ^ 2) := by
          have : 0 ≤ (|V c| - |V d|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs (V c), sq_abs (V d)]
        have hm1 := mul_le_mul (hdA_le μ c d) h2cd (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (by positivity)
        linarith
      have hsum_μ : ∀ μ : Fin 4,
          (∑ c : Fin 5, ∑ d : Fin 5,
            V c * pderivE4 μ (fun w => redWaveMat4 (g_p w) μ c d) z * V d) ≤
          10 * M_inv * ∑ c : Fin 5, (V c) ^ 2 := by
        intro μ
        calc ∑ c : Fin 5, ∑ d : Fin 5, _
            ≤ ∑ c : Fin 5, ∑ d : Fin 5, M_inv * ((V c) ^ 2 + (V d) ^ 2) :=
              Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hcd_le μ c d
          _ = 10 * M_inv * ∑ c : Fin 5, (V c) ^ 2 := by
              simp only [Fin.sum_univ_five]; ring
      calc (1 / 2 : ℝ) * ∑ μ : Fin 4, _
          ≤ (1 / 2 : ℝ) * ∑ _μ : Fin 4, (10 * M_inv * ∑ c : Fin 5, (V c) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => hsum_μ μ) (by norm_num)
        _ = 20 * M_inv * ∑ c : Fin 5, (V c) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hV01 : (1 / 2 : ℝ) * ((V 0) ^ 2 + (V 1) ^ 2) ≤ ∑ c : Fin 5, (V c) ^ 2 := by
      simp only [Fin.sum_univ_five]
      nlinarith [sq_nonneg (V 0), sq_nonneg (V 1), sq_nonneg (V 2), sq_nonneg (V 3), sq_nonneg (V 4)]
    linarith [h1, h2, h3, hV01]
  have hnear_sym : matL1Norm4 (symPart4 (g_p z) - etaMat4) ≤ 1 / 5 := by
    rw [symPart4_eq_self (hg_sym z hz)]; exact hg_near z hz
  have hcoer := ((waveFamilyCurrent4_coercive_and_conormal hnear_sym u).1).1
  calc ∑ a : ι, ∑ μ : Fin 4, pderivE4 μ (fun w => J1 a w μ) z
      ≤ ∑ a : ι, ((1 + 20 * M_inv) * (∑ c : Fin 5, (jetVec5 (u a) z c) ^ 2) +
          M_wave * waveFamilyJetSq u z) :=
        Finset.sum_le_sum fun a _ => hterm_a a
    _ = (1 + (Fintype.card ι : ℝ) * M_wave + 20 * M_inv) * waveFamilyJetSq u z := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        dsimp only [waveFamilyJetSq]; ring
    _ ≤ 4 * (1 + (Fintype.card ι : ℝ) * M_wave + 20 * M_inv) * waveFamilyCurrent4 g_p u z 0 := by
        have hpos : 0 ≤ 1 + (Fintype.card ι : ℝ) * M_wave + 20 * M_inv := by positivity
        nlinarith [hcoer, hpos]

/-! #### 1B. Inhomogeneous 1D Grönwall, Global 3D Cutoff IBP, and Master Outflow Vanishing -/

/-- Elementary inhomogeneous 1D Grönwall inequality on `[s_a, s_b]`:
if `E(t) ≥ 0`, `HasDerivAt E (E' t) t`, and `E'(t) ≤ C * E(t) + η` on `[s_a, s_b]` (`C ≥ 0`,
`η ≥ 0`), then `E(t) ≤ exp((C + 1) * (s_b - s_a)) * (E(s_a) + η)` for all `t ∈ [s_a, s_b]`. -/
lemma inhomog_linear_gronwall_Icc {s_a s_b C η : ℝ}
    (hab : s_a ≤ s_b) (hC : 0 ≤ C) (hη : 0 ≤ η)
    {E E' : ℝ → ℝ}
    (hE_nn : ∀ t ∈ Icc s_a s_b, 0 ≤ E t)
    (hE_deriv : ∀ t ∈ Icc s_a s_b, HasDerivAt E (E' t) t)
    (hE'_le : ∀ t ∈ Icc s_a s_b, E' t ≤ C * E t + η)
    {t : ℝ} (ht : t ∈ Icc s_a s_b) :
    E t ≤ Real.exp ((C + 1) * (s_b - s_a)) * (E s_a + η) := by
  have hC1_pos : 0 < C + 1 := by linarith
  let G : ℝ → ℝ := fun τ => Real.exp (-(C + 1) * (τ - s_a)) * (E τ + η / (C + 1))
  have hE_cont : ContinuousOn E (Icc s_a s_b) :=
    fun τ hτ => (hE_deriv τ hτ).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn G (Icc s_a s_b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
      (hE_cont.add continuousOn_const)
  have hG_d : ∀ τ ∈ interior (Icc s_a s_b),
      HasDerivWithinAt G
        (Real.exp (-(C + 1) * (τ - s_a)) * (E' τ - (C + 1) * E τ - η))
        (interior (Icc s_a s_b)) τ ∧
      Real.exp (-(C + 1) * (τ - s_a)) * (E' τ - (C + 1) * E τ - η) ≤ 0 := by
    intro τ hτ_int
    rw [interior_Icc] at hτ_int
    have hτ : τ ∈ Icc s_a s_b := ⟨hτ_int.1.le, hτ_int.2.le⟩
    have hexp : HasDerivAt (fun u => Real.exp (-(C + 1) * (u - s_a)))
        (-(C + 1) * Real.exp (-(C + 1) * (τ - s_a))) τ := by
      have hlin : HasDerivAt (fun u : ℝ => -(C + 1) * (u - s_a)) (-(C + 1)) τ := by
        simpa using ((hasDerivAt_id τ).sub_const s_a).const_mul (-(C + 1))
      simpa [mul_comm] using hlin.exp
    have hsum : HasDerivAt (fun u => E u + η / (C + 1)) (E' τ) τ := by
      simpa using (hE_deriv τ hτ).add_const (η / (C + 1))
    have hprod := hexp.mul hsum
    have halg : -(C + 1) * Real.exp (-(C + 1) * (τ - s_a)) * (E τ + η / (C + 1)) +
        Real.exp (-(C + 1) * (τ - s_a)) * E' τ =
        Real.exp (-(C + 1) * (τ - s_a)) * (E' τ - (C + 1) * E τ - η) := by
      field_simp [hC1_pos.ne']; ring
    rw [halg] at hprod
    refine ⟨hprod.hasDerivWithinAt, ?_⟩
    have hle : E' τ - (C + 1) * E τ - η ≤ 0 := by
      linarith [hE'_le τ hτ, hE_nn τ hτ]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
  have hanti : AntitoneOn G (Icc s_a s_b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s_a s_b) hG_cont
      (fun τ hτ => (hG_d τ hτ).1) (fun τ hτ => (hG_d τ hτ).2)
  have hsa_mem : s_a ∈ Icc s_a s_b := ⟨le_rfl, hab⟩
  have hgle : G t ≤ G s_a := hanti hsa_mem ht ht.1
  dsimp only [G] at hgle
  rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hgle
  have hmul := mul_le_mul_of_nonneg_left hgle (Real.exp_pos ((C + 1) * (t - s_a))).le
  have hexp_cancel :
      Real.exp ((C + 1) * (t - s_a)) *
        (Real.exp (-(C + 1) * (t - s_a)) * (E t + η / (C + 1))) =
      E t + η / (C + 1) := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : (C + 1) * (t - s_a) + -(C + 1) * (t - s_a) = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  have hexp_mono : Real.exp ((C + 1) * (t - s_a)) ≤ Real.exp ((C + 1) * (s_b - s_a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC1_pos.le)
  have hdiv_le : η / (C + 1) ≤ η :=
    div_le_self hη (by linarith [hC])
  have hnn_rhs : 0 ≤ E s_a + η / (C + 1) := add_nonneg (hE_nn s_a hsa_mem) (div_nonneg hη hC1_pos.le)
  have hdiv_nn : 0 ≤ η / (C + 1) := div_nonneg hη hC1_pos.le
  calc E t ≤ E t + η / (C + 1) := le_add_of_nonneg_right hdiv_nn
    _ ≤ Real.exp ((C + 1) * (t - s_a)) * (E s_a + η / (C + 1)) := hmul
    _ ≤ Real.exp ((C + 1) * (s_b - s_a)) * (E s_a + η) :=
        mul_le_mul hexp_mono (by linarith) hnn_rhs (Real.exp_pos _).le

/-- Vanishing of `deriv Real.smoothTransition u` outside `(0, 1)`: for `u ≤ 0` or `1 ≤ u`,
`deriv Real.smoothTransition u = 0`, and `deriv Real.smoothTransition` is globally bounded. -/
private lemma smoothTransition_deriv_vanish_and_bound :
    (∀ u : ℝ, u ≤ 0 → deriv Real.smoothTransition u = 0) ∧
    (∀ u : ℝ, 1 ≤ u → deriv Real.smoothTransition u = 0) ∧
    (∀ u : ℝ, 0 ≤ deriv Real.smoothTransition u) ∧
    ∃ M_st : ℝ, 0 ≤ M_st ∧ ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M_st := by
  have hd_cont : Continuous (deriv Real.smoothTransition) := by
    have hc1 : ContDiff ℝ (1 : ℕ) Real.smoothTransition := Real.smoothTransition.contDiff
    exact hc1.continuous_deriv le_rfl
  have hle0 : ∀ u : ℝ, u ≤ 0 → deriv Real.smoothTransition u = 0 := by
    intro u hu
    rcases lt_or_eq_of_le hu with hlt | rfl
    · have hev : Real.smoothTransition =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hlt] with v hv
        exact Real.smoothTransition.zero_of_nonpos hv.le
      rw [hev.deriv_eq, deriv_const]
    · have ht1 : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0)
          (𝓝 (deriv Real.smoothTransition 0)) :=
        hd_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht0 : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with v hv
          have hev : Real.smoothTransition =ᶠ[nhds v] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hv] with w hw
            exact Real.smoothTransition.zero_of_nonpos hw.le
          rw [hev.deriv_eq, deriv_const])
      exact tendsto_nhds_unique ht1 ht0
  have hge1 : ∀ u : ℝ, 1 ≤ u → deriv Real.smoothTransition u = 0 := by
    intro u hu
    rcases lt_or_eq_of_le hu with hlt | rfl
    · have hev : Real.smoothTransition =ᶠ[nhds u] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hlt] with v hv
        exact Real.smoothTransition.one_of_one_le hv.le
      rw [hev.deriv_eq, deriv_const]
    · have ht1 : Tendsto (deriv Real.smoothTransition) (𝓝[>] 1)
          (𝓝 (deriv Real.smoothTransition 1)) :=
        hd_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht0 : Tendsto (deriv Real.smoothTransition) (𝓝[>] 1) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with v hv
          have hev : Real.smoothTransition =ᶠ[nhds v] fun _ => (1 : ℝ) := by
            filter_upwards [(isOpen_lt' (1 : ℝ)).mem_nhds hv] with w hw
            exact Real.smoothTransition.one_of_one_le hw.le
          rw [hev.deriv_eq, deriv_const])
      exact tendsto_nhds_unique ht1 ht0
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hd_cont.continuousOn
  refine ⟨hle0, hge1, fun _ => Real.smoothTransition.monotone.deriv_nonneg,
    max 0 M₀, le_max_left _ _, fun u => ?_⟩
  by_cases hu0 : u ≤ 0
  · rw [hle0 u hu0, abs_zero]; exact le_max_left _ _
  · by_cases hu1 : 1 ≤ u
    · rw [hge1 u hu1, abs_zero]; exact le_max_left _ _
    · have hmem : u ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_ge hu0, le_of_not_ge hu1⟩
      have hb := hM₀ u hmem; rw [Real.norm_eq_abs] at hb
      exact le_trans hb (le_max_right _ _)

/-- For any `C¹` function `G : Vec3 → ℝ` vanishing outside `Metric.ball 0 r_mid` (`r_mid > 0`),
`∫ x : Vec3, pderiv3 k G x = 0` and `∫ x : Vec3, F x = ∫ x in Metric.closedBall 0 r_mid, F x`. -/
private lemma integral_pderiv3_eq_zero_of_support_ball {r_mid : ℝ} (hr_mid : 0 < r_mid)
    {G : Vec3 → ℝ} (hG_cd : ContDiff ℝ (1 : ℕ) G)
    (hG_out : ∀ x : Vec3, r_mid ^ 2 ≤ rweNormSq3 x → G x = 0) (k : Fin 3) :
    ∫ x : Vec3, pderiv3 k G x = 0 := by
  let ψ : Vec3 → ℝ := fun x => Real.smoothTransition (2 * r_mid ^ 2 + 1 - rweNormSq3 x)
  have hψ_cd : ContDiff ℝ (1 : ℕ) ψ :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).comp
      (contDiff_const.sub contDiff_rweNormSq3)).of_le (by simp)
  have hψ_one : ∀ x : Vec3, rweNormSq3 x < r_mid ^ 2 + (1 / 2 : ℝ) * r_mid ^ 2 → ψ x = 1 := by
    intro x hx
    exact Real.smoothTransition.one_of_one_le (by nlinarith)
  have hψ_zero : ∀ x : Vec3, 2 * r_mid ^ 2 + 1 ≤ rweNormSq3 x → ψ x = 0 := by
    intro x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  let R_big : ℝ := Real.sqrt (2 * r_mid ^ 2 + 2)
  have hψ_cpt : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) R_big) fun x hx => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hsq : 2 * r_mid ^ 2 + 2 < rweNormSq3 x := by
      rw [rweNormSq3_eq_norm_sq]
      have h1 := mul_lt_mul hx (le_of_lt hx) (Real.sqrt_pos.mpr (by positivity)) (norm_nonneg x)
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at h1
    exact hψ_zero x (by linarith)
  have hdG_cont : Continuous (pderiv3 k G) := by
    have hfd : ContDiff ℝ 0 (fderiv ℝ G) := hG_cd.fderiv_right (m := 0) (by exact_mod_cast le_rfl)
    exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).contDiff.of_le le_top).comp hfd).continuous
  have hdψ_cont : Continuous (pderiv3 k ψ) := by
    have hfd : ContDiff ℝ 0 (fderiv ℝ ψ) := hψ_cd.fderiv_right (m := 0) (by exact_mod_cast le_rfl)
    exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).contDiff.of_le le_top).comp hfd).continuous
  have hG_cpt : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) r_mid) fun x hx => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    apply hG_out x
    rw [rweNormSq3_eq_norm_sq]; nlinarith [hr_mid]
  have hcpt1 : HasCompactSupport (fun x => pderiv3 k ψ x * G x) :=
    HasCompactSupport.intro hG_cpt.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hcpt2 : HasCompactSupport (fun x => ψ x * pderiv3 k G x) :=
    HasCompactSupport.intro hψ_cpt.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hcpt3 : HasCompactSupport (fun x => ψ x * G x) :=
    HasCompactSupport.intro hG_cpt.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := basisVec3 k)
    ((hdψ_cont.mul hG_cd.continuous).integrable_of_hasCompactSupport (μ := volume) hcpt1)
    ((hψ_cd.continuous.mul hdG_cont).integrable_of_hasCompactSupport (μ := volume) hcpt2)
    ((hψ_cd.continuous.mul hG_cd.continuous).integrable_of_hasCompactSupport (μ := volume) hcpt3)
    (fun x _ => hψ_cd.differentiable one_ne_zero x)
    (fun x _ => hG_cd.differentiable one_ne_zero x)
  have hlhs : (fun x : Vec3 => ψ x * fderiv ℝ G x (basisVec3 k)) = pderiv3 k G := by
    funext x
    by_cases hx : rweNormSq3 x < r_mid ^ 2 + (1 / 4 : ℝ) * r_mid ^ 2
    · rw [hψ_one x (by nlinarith [hr_mid]), one_mul]; rfl
    · have hgt : r_mid ^ 2 < rweNormSq3 x := by nlinarith [hr_mid]
      have hev0 : G =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const contDiff_rweNormSq3.continuous).mem_nhds hgt]
          with y hy
        exact hG_out y hy.le
      unfold pderiv3
      rw [hev0.fderiv_eq]; simp [fderiv_const_apply]
  have hrhs : (fun x : Vec3 => fderiv ℝ ψ x (basisVec3 k) * G x) = fun _ => (0 : ℝ) := by
    funext x
    by_cases hx : r_mid ^ 2 ≤ rweNormSq3 x
    · rw [hG_out x hx, mul_zero]
    · have hlt : rweNormSq3 x < r_mid ^ 2 + (1 / 2 : ℝ) * r_mid ^ 2 := by nlinarith [hr_mid]
      have hev1 : ψ =ᶠ[nhds x] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt contDiff_rweNormSq3.continuous continuous_const).mem_nhds hlt]
          with y hy
        exact hψ_one y hy
      rw [hev1.fderiv_eq]; simp [fderiv_const_apply]
  rw [hlhs, hrhs] at hibp
  simpa using hibp

/-- Helper translating an all-space integral `∫ x : Vec3, G x` to `Metric.closedBall 0 r_mid` when
`G x = 0` for `r_mid ^ 2 ≤ rweNormSq3 x`. -/
private lemma integral_univ_eq_closedBall_of_support {r_mid : ℝ} (hr_mid : 0 < r_mid)
    {G : Vec3 → ℝ} (hG_out : ∀ x : Vec3, r_mid ^ 2 ≤ rweNormSq3 x → G x = 0) :
    (∫ x : Vec3, G x) = ∫ x in Metric.closedBall (0 : Vec3) r_mid, G x := by
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : Vec3) r_mid
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hG_out x (by rw [rweNormSq3_eq_norm_sq]; nlinarith [hr_mid])

private lemma hasDerivAt_congr_val {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ y, f y = g y) (hd : f' = g') :
    HasDerivAt g g' x := by
  have heq : f = g := funext hfg
  subst heq hd
  exact hf

private lemma hasDerivAt_along_basisVec3 {g : Vec3 → ℝ} {x : Vec3} (k : Fin 3)
    (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun r : ℝ => g (x + r • basisVec3 k)) (pderiv3 k g x) 0 := by
  have hline : HasDerivAt (fun r : ℝ => x + r • basisVec3 k) (basisVec3 k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 k)).const_add x
  have hx0 : x + (0 : ℝ) • basisVec3 k = x := by simp
  have hfd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • basisVec3 k) := by
    rw [hx0]; exact hg.hasFDerivAt
  exact hfd.comp_hasDerivAt 0 hline

private def rweAnnOpen (r_exc r_mid : ℝ) : Set Vec3 :=
  {x : Vec3 | (r_exc / 2) ^ 2 < rweNormSq3 x ∧ rweNormSq3 x < r_mid ^ 2}

private def rweTheta1 (R_fn : ℝ → ℝ) (ε s : ℝ) (x : Vec3) : ℝ :=
  Real.smoothTransition ((R_fn s ^ 2 - rweNormSq3 x) / ε)

private def rweTheta2 (L : Vec3 → ℝ) (α : ℝ → ℝ) (ε s : ℝ) (x : Vec3) : ℝ :=
  Real.smoothTransition ((L x + α s - s) / ε)

private def rweEtaIn (r_exc : ℝ) (x : Vec3) : ℝ :=
  Real.smoothTransition ((rweNormSq3 x - r_exc ^ 2) / (3 * r_exc ^ 2))

private def rweChiRaw (R_fn : ℝ → ℝ) (L : Vec3 → ℝ) (α : ℝ → ℝ) (r_exc ε s : ℝ) (x : Vec3) : ℝ :=
  rweTheta1 R_fn ε s x * rweTheta2 L α ε s x * rweEtaIn r_exc x

open Classical in
private def rweFCut (R_fn : ℝ → ℝ) (L : Vec3 → ℝ) (α : ℝ → ℝ)
    (J : SpacetimePt4 → Fin 4 → ℝ) (r_mid r_exc ε : ℝ)
    (μ : Fin 4) (s : ℝ) (x : Vec3) : ℝ :=
  if x ∈ rweAnnOpen r_exc r_mid then
    rweChiRaw R_fn L α r_exc ε s x * J (mkSpacetimePt4 s x) μ
  else 0

private lemma rweEtaIn_zero_of_le {r_exc : ℝ} (hrexc_pos : 0 < r_exc)
    {x : Vec3} (hx : rweNormSq3 x ≤ r_exc ^ 2) :
    rweEtaIn r_exc x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

private lemma rweFCut_joint_contDiffOn
    {s_0 s_a s_b δ_t δ_s r_0 r_cut r_mid r_dom r_exc ε : ℝ}
    (hrexc_pos : 0 < r_exc)
    (hr0_pos : 0 < r_0) (hr0_lt_cut : r_0 < r_cut) (hcut_lt_mid : r_cut < r_mid)
    (hI_sub_t : Ioo (s_a - δ_s) (s_b + δ_s) ⊆ Ioo (s_a - δ_t) (s_b + δ_t))
    (hA_open : IsOpen (rweAnnOpen r_exc r_mid))
    (hA_sub_dom : rweAnnOpen r_exc r_mid ⊆ Metric.ball (0 : Vec3) r_dom \ {0})
    (hθ₁_zero : ∀ s ∈ Ioo (s_a - δ_s) (s_b + δ_s), ∀ x : Vec3,
      r_cut ^ 2 ≤ rweNormSq3 x → rweTheta1 (fun τ => r_0 - 4 * (τ - s_0)) ε s x = 0)
    {L : Vec3 → ℝ} (hL_cd : ContDiffOn ℝ (⊤ : ℕ∞) L (Metric.ball (0 : Vec3) r_dom \ {0}))
    {α : ℝ → ℝ} (hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α (Ioo (s_a - δ_t) (s_b + δ_t)))
    {J : SpacetimePt4 → Fin 4 → ℝ}
    (hJ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun z => J z μ)
      {z : SpacetimePt4 | z 0 ∈ Ioo (s_a - δ_t) (s_b + δ_t) ∧
        spatialPart4 z ∈ Metric.ball (0 : Vec3) r_dom})
    (μ : Fin 4) :
    ContDiffOn ℝ (1 : ℕ)
      (fun p : ℝ × Vec3 =>
        rweFCut (fun τ => r_0 - 4 * (τ - s_0)) L α J r_mid r_exc ε μ p.1 p.2)
      (Ioo (s_a - δ_s) (s_b + δ_s) ×ˢ Set.univ) := by
  let I_sub : Set ℝ := Ioo (s_a - δ_s) (s_b + δ_s)
  let A_open : Set Vec3 := rweAnnOpen r_exc r_mid
  let R_fn : ℝ → ℝ := fun τ => r_0 - 4 * (τ - s_0)
  refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
  have hs_in : p.1 ∈ I_sub := hp.1
  by_cases hxA : p.2 ∈ A_open
  · refine ⟨I_sub ×ˢ A_open, isOpen_Ioo.prod hA_open, ⟨hs_in, hxA⟩, ?_⟩
    have hinter : (I_sub ×ˢ Set.univ) ∩ (I_sub ×ˢ A_open) = I_sub ×ˢ A_open :=
      Set.inter_eq_right.mpr (Set.prod_mono Subset.rfl (subset_univ _))
    rw [hinter]
    have hmk_j : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) := by
      have heq : (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) = fun q =>
          q.1 • basisE4 0 + ∑ j : Fin 3, (q.2 j) • basisE4 (spatialIdx4 j) := by
        funext q; ext ν; rw [mkSpacetimePt4_eq_basis_sum]
      rw [heq]
      exact (contDiff_fst.smul contDiff_const).add (ContDiff.sum fun j _ =>
        (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).smul contDiff_const))
    have hθ₁_j : ContDiffOn ℝ (1 : ℕ)
        (fun q : ℝ × Vec3 => rweTheta1 R_fn ε q.1 q.2) (I_sub ×ˢ A_open) := by
      have hR_cd : ContDiff ℝ (⊤ : ℕ∞) R_fn :=
        contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))
      exact (((Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).comp
        (((hR_cd.comp contDiff_fst).pow 2).sub
          (contDiff_rweNormSq3.comp contDiff_snd) |>.div_const ε)).of_le (by simp)).contDiffOn
    have hθ₂_j : ContDiffOn ℝ (1 : ℕ)
        (fun q : ℝ × Vec3 => rweTheta2 L α ε q.1 q.2) (I_sub ×ˢ A_open) := by
      have hL1 : ContDiffOn ℝ (1 : ℕ) (fun q : ℝ × Vec3 => L q.2) (I_sub ×ˢ A_open) :=
        ((hL_cd.of_le (by simp)).mono hA_sub_dom).comp contDiff_snd.contDiffOn
          (fun q hq => hq.2)
      have hα1 : ContDiffOn ℝ (1 : ℕ) (fun q : ℝ × Vec3 => α q.1) (I_sub ×ˢ A_open) :=
        ((hα_cd.of_le (by simp)).mono hI_sub_t).comp contDiff_fst.contDiffOn
          (fun q hq => hq.1)
      have hfst1 : ContDiffOn ℝ (1 : ℕ) (fun q : ℝ × Vec3 => q.1) (I_sub ×ˢ A_open) :=
        contDiff_fst.contDiffOn
      exact (((Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).of_le
        (by simp)).comp_contDiffOn (((hL1.add hα1).sub hfst1).div_const ε))
    have hη_j : ContDiffOn ℝ (1 : ℕ)
        (fun q : ℝ × Vec3 => rweEtaIn r_exc q.2) (I_sub ×ˢ A_open) :=
      (((Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).comp
        (((contDiff_rweNormSq3.comp contDiff_snd).sub contDiff_const).div_const
          (3 * r_exc ^ 2))).of_le (by simp)).contDiffOn
    have hJ_j : ContDiffOn ℝ (1 : ℕ)
        (fun q : ℝ × Vec3 => J (mkSpacetimePt4 q.1 q.2) μ) (I_sub ×ˢ A_open) :=
      (hJ_cd μ).comp (hmk_j.of_le (by simp)).contDiffOn fun q hq => by
        refine ⟨?_, ?_⟩
        · rw [mkSpacetimePt4_zero]; exact hI_sub_t hq.1
        · rw [spatialPart4_mkSpacetimePt4]; exact (hA_sub_dom hq.2).1
    exact (((hθ₁_j.mul hθ₂_j).mul hη_j).mul hJ_j).congr fun q hq => by
      dsimp only [rweFCut, rweChiRaw, R_fn]
      have hqA : q.2 ∈ rweAnnOpen r_exc r_mid := hq.2
      simp [hqA]
  · by_cases hlow : rweNormSq3 p.2 < r_exc ^ 2
    · let U_in : Set Vec3 := {x : Vec3 | rweNormSq3 x < r_exc ^ 2}
      refine ⟨I_sub ×ˢ U_in, isOpen_Ioo.prod
        (isOpen_lt contDiff_rweNormSq3.continuous continuous_const), ⟨hs_in, hlow⟩, ?_⟩
      have hinter : (I_sub ×ˢ Set.univ) ∩ (I_sub ×ˢ U_in) = I_sub ×ˢ U_in :=
        Set.inter_eq_right.mpr (Set.prod_mono Subset.rfl (subset_univ _))
      rw [hinter]
      refine (contDiffOn_const (c := (0 : ℝ))).congr fun q hq => ?_
      dsimp only [rweFCut, rweChiRaw]
      by_cases hqA : q.2 ∈ rweAnnOpen r_exc r_mid
      · simp [hqA, rweEtaIn_zero_of_le hrexc_pos (le_of_lt hq.2)]
      · simp [hqA]
    · have hhi : r_cut ^ 2 < rweNormSq3 p.2 := by
        have hnlow : r_exc ^ 2 ≤ rweNormSq3 p.2 := le_of_not_gt hlow
        have hgt_in : (r_exc / 2) ^ 2 < rweNormSq3 p.2 := by nlinarith only [hrexc_pos, hnlow]
        have hge_mid : r_mid ^ 2 ≤ rweNormSq3 p.2 := by
          by_contra hlt; exact hxA ⟨hgt_in, lt_of_not_ge hlt⟩
        nlinarith only [hr0_pos, hr0_lt_cut, hcut_lt_mid, hge_mid]
      let U_out : Set Vec3 := {x : Vec3 | r_cut ^ 2 < rweNormSq3 x}
      refine ⟨I_sub ×ˢ U_out, isOpen_Ioo.prod
        (isOpen_lt continuous_const contDiff_rweNormSq3.continuous), ⟨hs_in, hhi⟩, ?_⟩
      have hinter : (I_sub ×ˢ Set.univ) ∩ (I_sub ×ˢ U_out) = I_sub ×ˢ U_out :=
        Set.inter_eq_right.mpr (Set.prod_mono Subset.rfl (subset_univ _))
      rw [hinter]
      refine (contDiffOn_const (c := (0 : ℝ))).congr fun q hq => ?_
      dsimp only [rweFCut, rweChiRaw]
      by_cases hqA : q.2 ∈ rweAnnOpen r_exc r_mid
      · simp [hqA, hθ₁_zero q.1 hq.1 q.2 (le_of_lt hq.2)]
      · simp [hqA]

private lemma rweFCut_div_pointwise_inside
    {s_0 s_a s_b δ_t δ_s r_0 r_cut r_mid r_dom C_bulk M_st M_J r_exc δ_Ψ ε : ℝ}
    (hs0_le : s_0 ≤ s_a) (hRb_pos : 0 < r_0 - 4 * (s_b - s_0))
    (hr0_lt_cut : r_0 < r_cut) (hcut_lt_mid : r_cut < r_mid)
    (hδs_pos : 0 < δ_s) (hrexc_pos : 0 < r_exc) (hε_pos : 0 < ε) (hε_lt_Ψ : ε < δ_Ψ)
    (hMst_nn : 0 ≤ M_st) (hMJ_nn : 0 ≤ M_J)
    (hst_ge1 : ∀ u : ℝ, 1 ≤ u → deriv Real.smoothTransition u = 0)
    (hst_nn : ∀ u : ℝ, 0 ≤ deriv Real.smoothTransition u)
    (hMst_bd : ∀ u : ℝ, |deriv Real.smoothTransition u| ≤ M_st)
    (hI_sub_t : Ioo (s_a - δ_s) (s_b + δ_s) ⊆ Ioo (s_a - δ_t) (s_b + δ_t))
    (hA_open : IsOpen (rweAnnOpen r_exc r_mid))
    (hA_sub_dom : rweAnnOpen r_exc r_mid ⊆ Metric.ball (0 : Vec3) r_dom \ {0})
    {L : Vec3 → ℝ} (hL_cd : ContDiffOn ℝ (⊤ : ℕ∞) L (Metric.ball (0 : Vec3) r_dom \ {0}))
    {α : ℝ → ℝ} (hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α (Ioo (s_a - δ_t) (s_b + δ_t)))
    {J : SpacetimePt4 → Fin 4 → ℝ}
    (hJ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun z => J z μ)
      {z : SpacetimePt4 | z 0 ∈ Ioo (s_a - δ_t) (s_b + δ_t) ∧
        spatialPart4 z ∈ Metric.ball (0 : Vec3) r_dom})
    (hJ_div : ∀ s ∈ Icc s_a s_b, ∀ x : Vec3,
      0 < ‖x‖ → ‖x‖ < r_0 - 4 * (s - s_0) → s - L x < α s →
        (∑ μ : Fin 4, pderivE4 μ (fun w => J w μ) (mkSpacetimePt4 s x)) ≤
          C_bulk * J (mkSpacetimePt4 s x) 0)
    (hJ_out : ∀ s ∈ Icc s_a s_b, ∀ x : Vec3,
      0 < ‖x‖ → ‖x‖ < r_0 - 4 * (s - s_0) → s - L x < α s →
        0 ≤ 8 * (r_0 - 4 * (s - s_0)) * J (mkSpacetimePt4 s x) 0 +
          ∑ k : Fin 3, (2 * x k) * J (mkSpacetimePt4 s x) (spatialIdx4 k))
    (hJ_bd : ∀ s ∈ Icc s_a s_b, ∀ x ∈ Metric.closedBall (0 : Vec3) r_0, ∀ k : Fin 3,
      |J (mkSpacetimePt4 s x) (spatialIdx4 k)| ≤ M_J)
    (hJ_top : ∀ s ∈ Icc s_a s_b, ∀ x : Vec3,
      r_exc ≤ ‖x‖ → ‖x‖ ≤ r_0 - 4 * (s - s_0) →
      -δ_Ψ ≤ s - L x - α s → s - L x - α s ≤ 0 →
        0 ≤ (1 - deriv α s) * J (mkSpacetimePt4 s x) 0 -
          ∑ k : Fin 3, pderiv3 k L x * J (mkSpacetimePt4 s x) (spatialIdx4 k))
    {dF0_time : ℝ → Vec3 → ℝ}
    (hF_slice_cd : ∀ (μ : Fin 4), ∀ s ∈ Ioo (s_a - δ_s) (s_b + δ_s),
      ContDiff ℝ (1 : ℕ) (rweFCut (fun τ => r_0 - 4 * (τ - s_0)) L α J r_mid r_exc ε μ s))
    (hdF0_hasDeriv : ∀ s ∈ Ioo (s_a - δ_s) (s_b + δ_s), ∀ x : Vec3,
      HasDerivAt
        (fun τ : ℝ => rweFCut (fun τ => r_0 - 4 * (τ - s_0)) L α J r_mid r_exc ε 0 τ x)
        (dF0_time s x) s)
    {s : ℝ} (hs : s ∈ Icc s_a s_b) {x : Vec3}
    (hgt_in : r_exc ^ 2 < rweNormSq3 x)
    (hlt_out : rweNormSq3 x < (r_0 - 4 * (s - s_0)) ^ 2)
    (hlt_top : s < L x + α s) :
    dF0_time s x +
      (∑ k : Fin 3, pderiv3 k
        (rweFCut (fun τ => r_0 - 4 * (τ - s_0)) L α J r_mid r_exc ε (spatialIdx4 k) s) x) ≤
    C_bulk * rweFCut (fun τ => r_0 - 4 * (τ - s_0)) L α J r_mid r_exc ε 0 s x +
      (Metric.closedBall (0 : Vec3) (2 * r_exc)).indicator
        (fun _ => 4 * (M_st + 1) * (M_J + 1) / r_exc) x := by
  have hs_sub : s ∈ Ioo (s_a - δ_s) (s_b + δ_s) :=
    ⟨by linarith only [hs.1, hδs_pos], by linarith only [hs.2, hδs_pos]⟩
  obtain ⟨R_fn, hR_def⟩ : ∃ f : ℝ → ℝ, f = fun τ => r_0 - 4 * (τ - s_0) := ⟨_, rfl⟩
  rw [← hR_def] at hF_slice_cd hdF0_hasDeriv ⊢
  have hRs_eq : R_fn s = r_0 - 4 * (s - s_0) := by rw [hR_def]
  rw [← hRs_eq] at hlt_out
  have hRs_pos : 0 < R_fn s := by linarith only [hRs_eq, hRb_pos, hs.2]
  have hRs_le_r0 : R_fn s ≤ r_0 := by linarith only [hRs_eq, hs0_le, hs.1]
  have hx_norm_gt : r_exc < ‖x‖ := by
    have h1 : r_exc ^ 2 < ‖x‖ ^ 2 := by rwa [← rweNormSq3_eq_norm_sq]
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rwa [Real.sqrt_sq hrexc_pos.le, Real.sqrt_sq (norm_nonneg _)] at h2
  have hx_norm_lt : ‖x‖ < R_fn s := by
    have h1 : ‖x‖ ^ 2 < R_fn s ^ 2 := by rwa [← rweNormSq3_eq_norm_sq]
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hRs_pos.le] at h2
  have hxA : x ∈ rweAnnOpen r_exc r_mid :=
    ⟨by nlinarith only [hrexc_pos, hgt_in],
     by nlinarith only [hRs_pos, hRs_le_r0, hr0_lt_cut, hcut_lt_mid, hlt_out]⟩
  have hx_dom : x ∈ Metric.ball (0 : Vec3) r_dom \ {0} := hA_sub_dom hxA
  have hz_dom : mkSpacetimePt4 s x ∈
      {z : SpacetimePt4 | z 0 ∈ Ioo (s_a - δ_t) (s_b + δ_t) ∧
        spatialPart4 z ∈ Metric.ball (0 : Vec3) r_dom} :=
    ⟨by rw [mkSpacetimePt4_zero]; exact hI_sub_t hs_sub,
     by rw [spatialPart4_mkSpacetimePt4]; exact hx_dom.1⟩
  have hopen_cyl : IsOpen
      {z : SpacetimePt4 | z 0 ∈ Ioo (s_a - δ_t) (s_b + δ_t) ∧
        spatialPart4 z ∈ Metric.ball (0 : Vec3) r_dom} :=
    (isOpen_Ioo.preimage (coordCLM4 0).continuous).inter
      (Metric.isOpen_ball.preimage continuous_spatialPart4)
  have hJ_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => J z μ) (mkSpacetimePt4 s x) :=
    fun μ => differentiableAt_of_contDiffOn hopen_cyl le_rfl (hJ_cd μ) hz_dom
  have hst_hd : ∀ u : ℝ, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u :=
    fun u => ((Real.smoothTransition.contDiff :
      ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).differentiable (by simp) u).hasDerivAt
  have hα_hd : HasDerivAt α (deriv α s) s :=
    (((hα_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
      (isOpen_Ioo.mem_nhds (hI_sub_t hs_sub))).differentiableAt one_ne_zero).hasDerivAt
  have hL_diff : DifferentiableAt ℝ L x :=
    (((hL_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
      ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hx_dom)).differentiableAt
      one_ne_zero)
  obtain ⟨dθ₁_r, hdθ₁_eq⟩ :
      ∃ v : ℝ, v = deriv Real.smoothTransition ((R_fn s ^ 2 - rweNormSq3 x) / ε) / ε := ⟨_, rfl⟩
  obtain ⟨dθ₂_r, hdθ₂_eq⟩ :
      ∃ v : ℝ, v = deriv Real.smoothTransition ((L x + α s - s) / ε) / ε := ⟨_, rfl⟩
  obtain ⟨dη_r, hdη_eq⟩ :
      ∃ v : ℝ, v = deriv Real.smoothTransition
        ((rweNormSq3 x - r_exc ^ 2) / (3 * r_exc ^ 2)) / (3 * r_exc ^ 2) := ⟨_, rfl⟩
  have hdθ₁_nn : 0 ≤ dθ₁_r := by rw [hdθ₁_eq]; exact div_nonneg (hst_nn _) hε_pos.le
  have hdθ₂_nn : 0 ≤ dθ₂_r := by rw [hdθ₂_eq]; exact div_nonneg (hst_nn _) hε_pos.le
  have hθ₁_01 : 0 ≤ rweTheta1 R_fn ε s x ∧ rweTheta1 R_fn ε s x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hθ₂_01 : 0 ≤ rweTheta2 L α ε s x ∧ rweTheta2 L α ε s x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hη_01 : 0 ≤ rweEtaIn r_exc x ∧ rweEtaIn r_exc x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hR1 : HasDerivAt R_fn (-4) s := by
    rw [hR_def]
    exact hasDerivAt_congr_val
      ((((hasDerivAt_id s).sub_const s_0).const_mul 4).const_sub r_0)
      (fun _ => rfl) (by ring)
  have hdF0_val : dF0_time s x =
      ((- 8 * R_fn s * dθ₁_r) * rweTheta2 L α ε s x * rweEtaIn r_exc x +
       rweTheta1 R_fn ε s x * ((deriv α s - 1) * dθ₂_r) * rweEtaIn r_exc x) *
        J (mkSpacetimePt4 s x) 0 +
      rweChiRaw R_fn L α r_exc ε s x * pderivE4 0 (fun w => J w 0) (mkSpacetimePt4 s x) := by
    have hR_hd : HasDerivAt (fun τ : ℝ => (R_fn τ ^ 2 - rweNormSq3 x) / ε)
        (- 8 * R_fn s / ε) s :=
      hasDerivAt_congr_val (((hR1.pow 2).sub_const (rweNormSq3 x)).div_const ε)
        (fun _ => rfl) (by ring)
    have hθ₁_t : HasDerivAt (fun τ : ℝ => rweTheta1 R_fn ε τ x) (- 8 * R_fn s * dθ₁_r) s :=
      hasDerivAt_congr_val ((hst_hd _).comp s hR_hd) (fun _ => rfl)
        (by rw [hdθ₁_eq]; ring)
    have hθ₂_t : HasDerivAt (fun τ : ℝ => rweTheta2 L α ε τ x) ((deriv α s - 1) * dθ₂_r) s := by
      have h1 : HasDerivAt (fun τ : ℝ => (L x + α τ - τ) / ε) ((deriv α s - 1) / ε) s :=
        hasDerivAt_congr_val
          (((hα_hd.const_add (L x)).add (hasDerivAt_id s).neg).div_const ε)
          (fun τ => by dsimp; ring) (by ring)
      exact hasDerivAt_congr_val ((hst_hd _).comp s h1) (fun _ => rfl)
        (by rw [hdθ₂_eq]; ring)
    have hχ_t : HasDerivAt (fun τ : ℝ => rweChiRaw R_fn L α r_exc ε τ x)
        ((- 8 * R_fn s * dθ₁_r) * rweTheta2 L α ε s x * rweEtaIn r_exc x +
         rweTheta1 R_fn ε s x * ((deriv α s - 1) * dθ₂_r) * rweEtaIn r_exc x) s :=
      hasDerivAt_congr_val ((hθ₁_t.mul hθ₂_t).mul_const (rweEtaIn r_exc x))
        (fun _ => rfl) (by ring)
    have hJ0_t : HasDerivAt (fun τ : ℝ => J (mkSpacetimePt4 τ x) 0)
        (pderivE4 0 (fun w => J w 0) (mkSpacetimePt4 s x)) s := by
      have hmk_t : HasDerivAt (fun τ : ℝ => mkSpacetimePt4 τ x) (basisE4 0) s := by
        have heq : (fun τ : ℝ => mkSpacetimePt4 τ x) =
            fun τ => τ • basisE4 0 + ∑ j : Fin 3, (x j) • basisE4 (spatialIdx4 j) := by
          funext τ; ext ν; rw [mkSpacetimePt4_eq_basis_sum]
        rw [heq]
        simpa using ((hasDerivAt_id s).smul_const (basisE4 0)).add_const
          (∑ j : Fin 3, (x j) • basisE4 (spatialIdx4 j))
      exact (hJ_diff 0).hasFDerivAt.comp_hasDerivAt s hmk_t
    have hprod := hasDerivAt_congr_val (hχ_t.mul hJ0_t) (fun _ => rfl) rfl
    have hev : (fun τ : ℝ => rweFCut R_fn L α J r_mid r_exc ε 0 τ x) =ᶠ[nhds s]
        fun τ : ℝ => rweChiRaw R_fn L α r_exc ε τ x * J (mkSpacetimePt4 τ x) 0 :=
      Eventually.of_forall fun τ => by dsimp only [rweFCut]; simp [hxA]
    exact (hdF0_hasDeriv s hs_sub x).unique (hprod.congr_of_eventuallyEq hev)
  have hdFk_val : ∀ k : Fin 3,
      pderiv3 k (rweFCut R_fn L α J r_mid r_exc ε (spatialIdx4 k) s) x =
        ((- 2 * x k * dθ₁_r) * rweTheta2 L α ε s x * rweEtaIn r_exc x +
         rweTheta1 R_fn ε s x * (pderiv3 k L x * dθ₂_r) * rweEtaIn r_exc x +
         rweTheta1 R_fn ε s x * rweTheta2 L α ε s x * (2 * x k * dη_r)) *
          J (mkSpacetimePt4 s x) (spatialIdx4 k) +
        rweChiRaw R_fn L α r_exc ε s x *
          pderivE4 (spatialIdx4 k) (fun w => J w (spatialIdx4 k)) (mkSpacetimePt4 s x) := by
    intro k
    have hline_mk : HasDerivAt (fun r : ℝ => mkSpacetimePt4 s (x + r • basisVec3 k))
        (basisE4 (spatialIdx4 k)) 0 := by
      have heq : (fun r : ℝ => mkSpacetimePt4 s (x + r • basisVec3 k)) =
          fun r => mkSpacetimePt4 s x + r • basisE4 (spatialIdx4 k) := by
        funext r; ext ν
        have hν : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> simp
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        rcases hν with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
          simp [mkSpacetimePt4, basisVec3, basisE4, spatialIdx4]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisE4 (spatialIdx4 k))).const_add
        (mkSpacetimePt4 s x)
    have hnsq_r : HasDerivAt (fun r : ℝ => rweNormSq3 (x + r • basisVec3 k)) (2 * x k) 0 := by
      rw [← pderiv3_rweNormSq3 x k]
      exact hasDerivAt_along_basisVec3 k (contDiff_rweNormSq3.differentiable (by simp) x)
    have h0_sm : x + (0 : ℝ) • basisVec3 k = x := by simp
    have hθ₁_r : HasDerivAt (fun r : ℝ => rweTheta1 R_fn ε s (x + r • basisVec3 k))
        (- 2 * x k * dθ₁_r) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => (R_fn s ^ 2 - rweNormSq3 (x + r • basisVec3 k)) / ε)
          (- 2 * x k / ε) 0 :=
        hasDerivAt_congr_val ((hnsq_r.const_sub (R_fn s ^ 2)).div_const ε)
          (fun _ => rfl) (by ring)
      exact hasDerivAt_congr_val ((hst_hd _).comp 0 h1)
        (fun _ => rfl) (by rw [h0_sm, hdθ₁_eq]; ring)
    have hL_r : HasDerivAt (fun r : ℝ => L (x + r • basisVec3 k)) (pderiv3 k L x) 0 :=
      hasDerivAt_along_basisVec3 k hL_diff
    have hθ₂_r : HasDerivAt (fun r : ℝ => rweTheta2 L α ε s (x + r • basisVec3 k))
        (pderiv3 k L x * dθ₂_r) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => (L (x + r • basisVec3 k) + α s - s) / ε)
          (pderiv3 k L x / ε) 0 :=
        (((hL_r.add_const (α s)).sub_const s).div_const ε)
      exact hasDerivAt_congr_val ((hst_hd _).comp 0 h1)
        (fun _ => rfl) (by rw [h0_sm, hdθ₂_eq]; ring)
    have hη_r : HasDerivAt (fun r : ℝ => rweEtaIn r_exc (x + r • basisVec3 k))
        (2 * x k * dη_r) 0 := by
      have h1 : HasDerivAt
          (fun r : ℝ => (rweNormSq3 (x + r • basisVec3 k) - r_exc ^ 2) / (3 * r_exc ^ 2))
          (2 * x k / (3 * r_exc ^ 2)) 0 :=
        (hnsq_r.sub_const (r_exc ^ 2)).div_const (3 * r_exc ^ 2)
      exact hasDerivAt_congr_val ((hst_hd _).comp 0 h1)
        (fun _ => rfl) (by rw [h0_sm, hdη_eq]; ring)
    have hχ_r : HasDerivAt (fun r : ℝ => rweChiRaw R_fn L α r_exc ε s (x + r • basisVec3 k))
        ((- 2 * x k * dθ₁_r) * rweTheta2 L α ε s x * rweEtaIn r_exc x +
         rweTheta1 R_fn ε s x * (pderiv3 k L x * dθ₂_r) * rweEtaIn r_exc x +
         rweTheta1 R_fn ε s x * rweTheta2 L α ε s x * (2 * x k * dη_r)) 0 :=
      hasDerivAt_congr_val ((hθ₁_r.mul hθ₂_r).mul hη_r)
        (fun _ => rfl) (by dsimp; rw [h0_sm]; ring)
    have h0_eq : mkSpacetimePt4 s (x + (0 : ℝ) • basisVec3 k) = mkSpacetimePt4 s x := by simp
    have hd' : DifferentiableAt ℝ (fun w => J w (spatialIdx4 k))
        (mkSpacetimePt4 s (x + (0 : ℝ) • basisVec3 k)) := by
      rw [h0_eq]; exact hJ_diff (spatialIdx4 k)
    have hJk_r : HasDerivAt
        (fun r : ℝ => J (mkSpacetimePt4 s (x + r • basisVec3 k)) (spatialIdx4 k))
        (pderivE4 (spatialIdx4 k) (fun w => J w (spatialIdx4 k)) (mkSpacetimePt4 s x)) 0 := by
      have hc := hd'.hasFDerivAt.comp_hasDerivAt 0 hline_mk
      rw [h0_eq] at hc
      exact hasDerivAt_congr_val hc (fun _ => rfl) rfl
    have hprod : HasDerivAt
        (fun r : ℝ => rweChiRaw R_fn L α r_exc ε s (x + r • basisVec3 k) *
          J (mkSpacetimePt4 s (x + r • basisVec3 k)) (spatialIdx4 k))
        (((- 2 * x k * dθ₁_r) * rweTheta2 L α ε s x * rweEtaIn r_exc x +
          rweTheta1 R_fn ε s x * (pderiv3 k L x * dθ₂_r) * rweEtaIn r_exc x +
          rweTheta1 R_fn ε s x * rweTheta2 L α ε s x * (2 * x k * dη_r)) *
          J (mkSpacetimePt4 s x) (spatialIdx4 k) +
         rweChiRaw R_fn L α r_exc ε s x *
           pderivE4 (spatialIdx4 k) (fun w => J w (spatialIdx4 k)) (mkSpacetimePt4 s x)) 0 :=
      hasDerivAt_congr_val (hχ_r.mul hJk_r) (fun _ => rfl) (by dsimp; rw [h0_sm])
    have hev : (fun r : ℝ => rweFCut R_fn L α J r_mid r_exc ε (spatialIdx4 k) s
        (x + r • basisVec3 k)) =ᶠ[nhds 0]
        fun r : ℝ => rweChiRaw R_fn L α r_exc ε s (x + r • basisVec3 k) *
          J (mkSpacetimePt4 s (x + r • basisVec3 k)) (spatialIdx4 k) := by
      have hopen_r : IsOpen {r : ℝ | x + r • basisVec3 k ∈ rweAnnOpen r_exc r_mid} :=
        hA_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have h0_r : (0 : ℝ) ∈ {r : ℝ | x + r • basisVec3 k ∈ rweAnnOpen r_exc r_mid} := by
        change x + (0 : ℝ) • basisVec3 k ∈ rweAnnOpen r_exc r_mid; simpa using hxA
      filter_upwards [hopen_r.mem_nhds h0_r] with r hr
      dsimp only [rweFCut]; simp [hr]
    have hfk_diff := (hF_slice_cd (spatialIdx4 k) s hs_sub).differentiable one_ne_zero x
    have hd_fk := hasDerivAt_along_basisVec3 k hfk_diff
    exact hd_fk.unique (hprod.congr_of_eventuallyEq hev)
  rw [hdF0_val]
  simp_rw [hdFk_val]
  have hχ_nn : 0 ≤ rweChiRaw R_fn L α r_exc ε s x :=
    mul_nonneg (mul_nonneg hθ₁_01.1 hθ₂_01.1) hη_01.1
  have hbulk : rweChiRaw R_fn L α r_exc ε s x *
      (pderivE4 0 (fun w => J w 0) (mkSpacetimePt4 s x) +
       ∑ k : Fin 3, pderivE4 (spatialIdx4 k) (fun w => J w (spatialIdx4 k))
         (mkSpacetimePt4 s x)) ≤
      C_bulk * rweFCut R_fn L α J r_mid r_exc ε 0 s x := by
    have hs1 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have hs2 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have hs3 : (3 : Fin 4) = spatialIdx4 2 := rfl
    have hsum4 : pderivE4 0 (fun w => J w 0) (mkSpacetimePt4 s x) +
        ∑ k : Fin 3, pderivE4 (spatialIdx4 k) (fun w => J w (spatialIdx4 k))
          (mkSpacetimePt4 s x) =
        ∑ μ : Fin 4, pderivE4 μ (fun w => J w μ) (mkSpacetimePt4 s x) := by
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, hs1, hs2, hs3]; ring
    rw [hsum4]
    have hd := hJ_div s hs x (lt_trans hrexc_pos hx_norm_gt)
      (by rwa [← hRs_eq]) (by linarith only [hlt_top])
    have hm := mul_le_mul_of_nonneg_left hd hχ_nn
    dsimp only [rweFCut]; simp only [hxA, ↓reduceIte]
    linarith only [hm]
  have hout_term :
      - (dθ₁_r * rweTheta2 L α ε s x * rweEtaIn r_exc x) *
        (8 * R_fn s * J (mkSpacetimePt4 s x) 0 +
         ∑ k : Fin 3, (2 * x k) * J (mkSpacetimePt4 s x) (spatialIdx4 k)) ≤ 0 := by
    have h1 := hJ_out s hs x (lt_trans hrexc_pos hx_norm_gt)
      (by rwa [← hRs_eq]) (by linarith only [hlt_top])
    rw [← hRs_eq] at h1
    have h2 : 0 ≤ dθ₁_r * rweTheta2 L α ε s x * rweEtaIn r_exc x :=
      mul_nonneg (mul_nonneg hdθ₁_nn hθ₂_01.1) hη_01.1
    nlinarith only [h1, h2]
  have htop_term :
      - (rweTheta1 R_fn ε s x * dθ₂_r * rweEtaIn r_exc x) *
        ((1 - deriv α s) * J (mkSpacetimePt4 s x) 0 -
         ∑ k : Fin 3, pderiv3 k L x * J (mkSpacetimePt4 s x) (spatialIdx4 k)) ≤ 0 := by
    by_cases hge1 : 1 ≤ (L x + α s - s) / ε
    · have hz0 : dθ₂_r = 0 := by rw [hdθ₂_eq, hst_ge1 _ hge1, zero_div]
      rw [hz0]; simp
    · have hlt1 : L x + α s - s < ε := (div_lt_one hε_pos).mp (lt_of_not_ge hge1)
      have h1 := hJ_top s hs x hx_norm_gt.le (by rw [← hRs_eq]; exact hx_norm_lt.le)
        (by linarith only [hε_lt_Ψ, hlt1]) (by linarith only [hlt_top])
      have h2 : 0 ≤ rweTheta1 R_fn ε s x * dθ₂_r * rweEtaIn r_exc x :=
        mul_nonneg (mul_nonneg hθ₁_01.1 hdθ₂_nn) hη_01.1
      nlinarith only [h1, h2]
  have hcyl_nn : 0 ≤ (Metric.closedBall (0 : Vec3) (2 * r_exc)).indicator
      (fun _ => 4 * (M_st + 1) * (M_J + 1) / r_exc) x := by
    by_cases hx2 : x ∈ Metric.closedBall (0 : Vec3) (2 * r_exc)
    · rw [Set.indicator_of_mem hx2]; positivity
    · rw [Set.indicator_of_notMem hx2]
  have hcyl_term :
      rweTheta1 R_fn ε s x * rweTheta2 L α ε s x *
        (∑ k : Fin 3, (2 * x k * dη_r) * J (mkSpacetimePt4 s x) (spatialIdx4 k)) ≤
      (Metric.closedBall (0 : Vec3) (2 * r_exc)).indicator
        (fun _ => 4 * (M_st + 1) * (M_J + 1) / r_exc) x := by
    by_cases hx2 : x ∈ Metric.closedBall (0 : Vec3) (2 * r_exc)
    · rw [Set.indicator_of_mem hx2]
      simp only [Metric.mem_closedBall, dist_zero_right] at hx2
      have hx_cb0 : x ∈ Metric.closedBall (0 : Vec3) r_0 := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact le_trans hx_norm_lt.le hRs_le_r0
      have hsum_abs :
          |∑ k : Fin 3, (2 * x k * dη_r) * J (mkSpacetimePt4 s x) (spatialIdx4 k)| ≤
            4 * (M_st + 1) * (M_J + 1) / r_exc := by
        calc |∑ k : Fin 3, (2 * x k * dη_r) * J (mkSpacetimePt4 s x) (spatialIdx4 k)|
            ≤ ∑ k : Fin 3, |(2 * x k * dη_r) * J (mkSpacetimePt4 s x) (spatialIdx4 k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin 3, ((4 / 3 : ℝ) * (M_st + 1) * (M_J + 1) / r_exc) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
              have hxk_le : |x k| ≤ 2 * r_exc :=
                le_trans (by simpa [Real.norm_eq_abs] using
                  PiLp.norm_apply_le (p := (2 : ℝ≥0∞)) x k) hx2
              have hdη_le : |dη_r| ≤ M_st / (3 * r_exc ^ 2) := by
                have h3pos : 0 < 3 * r_exc ^ 2 := by positivity
                rw [hdη_eq, abs_div, abs_of_pos h3pos]
                exact div_le_div_of_nonneg_right (hMst_bd _) h3pos.le
              have hJk_le := hJ_bd s hs x hx_cb0 k
              have hprod1 : 2 * |x k| * |dη_r| ≤ (4 / 3 : ℝ) * (M_st + 1) / r_exc := by
                have hm1 : 2 * |x k| * |dη_r| ≤ 2 * (2 * r_exc) * (M_st / (3 * r_exc ^ 2)) :=
                  mul_le_mul (by linarith only [hxk_le] : 2 * |x k| ≤ 2 * (2 * r_exc)) hdη_le
                    (abs_nonneg _) (by positivity)
                have heq : 2 * (2 * r_exc) * (M_st / (3 * r_exc ^ 2)) =
                    (4 / 3 : ℝ) * M_st / r_exc := by
                  field_simp [hrexc_pos.ne']; ring
                rw [heq] at hm1
                exact le_trans hm1
                  (div_le_div_of_nonneg_right (by linarith only [hMst_nn]) hrexc_pos.le)
              have h43_nn : 0 ≤ (4 / 3 : ℝ) * (M_st + 1) / r_exc :=
                div_nonneg (mul_nonneg (by norm_num) (by linarith only [hMst_nn])) hrexc_pos.le
              have hprod2 := mul_le_mul hprod1
                (show |J (mkSpacetimePt4 s x) (spatialIdx4 k)| ≤ M_J + 1 by linarith only [hJk_le])
                (abs_nonneg _) h43_nn
              convert hprod2 using 1; ring
          _ = 4 * (M_st + 1) * (M_J + 1) / r_exc := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have h01_prod : |rweTheta1 R_fn ε s x * rweTheta2 L α ε s x| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hθ₁_01.1, abs_of_nonneg hθ₂_01.1]
        nlinarith only [hθ₁_01.1, hθ₁_01.2, hθ₂_01.1, hθ₂_01.2]
      have hle_tot :
          rweTheta1 R_fn ε s x * rweTheta2 L α ε s x *
            (∑ k : Fin 3, (2 * x k * dη_r) * J (mkSpacetimePt4 s x) (spatialIdx4 k)) ≤
          |∑ k : Fin 3, (2 * x k * dη_r) * J (mkSpacetimePt4 s x) (spatialIdx4 k)| := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left
          (abs_nonneg (∑ k : Fin 3, (2 * x k * dη_r) * J (mkSpacetimePt4 s x) (spatialIdx4 k)))
          h01_prod
      exact le_trans hle_tot hsum_abs
    · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx2
      have hge1 : 1 ≤ (rweNormSq3 x - r_exc ^ 2) / (3 * r_exc ^ 2) := by
        rw [le_div_iff₀ (by positivity : 0 < 3 * r_exc ^ 2), rweNormSq3_eq_norm_sq]
        nlinarith only [hrexc_pos, hx2]
      have hz0 : dη_r = 0 := by rw [hdη_eq, hst_ge1 _ hge1, zero_div]
      simp [hz0, hcyl_nn]
  have halg :
      ((- 8 * R_fn s * dθ₁_r) * rweTheta2 L α ε s x * rweEtaIn r_exc x +
        rweTheta1 R_fn ε s x * ((deriv α s - 1) * dθ₂_r) * rweEtaIn r_exc x) *
        J (mkSpacetimePt4 s x) 0 +
      rweChiRaw R_fn L α r_exc ε s x * pderivE4 0 (fun w => J w 0) (mkSpacetimePt4 s x) +
      ∑ k : Fin 3,
        (((- 2 * x k * dθ₁_r) * rweTheta2 L α ε s x * rweEtaIn r_exc x +
          rweTheta1 R_fn ε s x * (pderiv3 k L x * dθ₂_r) * rweEtaIn r_exc x +
          rweTheta1 R_fn ε s x * rweTheta2 L α ε s x * (2 * x k * dη_r)) *
          J (mkSpacetimePt4 s x) (spatialIdx4 k) +
         rweChiRaw R_fn L α r_exc ε s x *
           pderivE4 (spatialIdx4 k) (fun w => J w (spatialIdx4 k)) (mkSpacetimePt4 s x)) =
      rweChiRaw R_fn L α r_exc ε s x *
        (pderivE4 0 (fun w => J w 0) (mkSpacetimePt4 s x) +
         ∑ k : Fin 3, pderivE4 (spatialIdx4 k) (fun w => J w (spatialIdx4 k))
           (mkSpacetimePt4 s x)) +
      (- (dθ₁_r * rweTheta2 L α ε s x * rweEtaIn r_exc x) *
        (8 * R_fn s * J (mkSpacetimePt4 s x) 0 +
         ∑ k : Fin 3, (2 * x k) * J (mkSpacetimePt4 s x) (spatialIdx4 k))) +
      (- (rweTheta1 R_fn ε s x * dθ₂_r * rweEtaIn r_exc x) *
        ((1 - deriv α s) * J (mkSpacetimePt4 s x) 0 -
         ∑ k : Fin 3, pderiv3 k L x * J (mkSpacetimePt4 s x) (spatialIdx4 k))) +
      rweTheta1 R_fn ε s x * rweTheta2 L α ε s x *
        (∑ k : Fin 3, (2 * x k * dη_r) * J (mkSpacetimePt4 s x) (spatialIdx4 k)) := by
    dsimp only [rweChiRaw]
    simp only [Fin.sum_univ_three]; ring
  rw [halg]
  linarith only [hbulk, hout_term, htop_term, hcyl_term]

private lemma rweFCut_div_pointwise_outside
    {s_0 s_a s_b δ_t δ_s r_0 r_cut r_mid r_dom r_exc ε : ℝ}
    (hr0_pos : 0 < r_0) (hr0_lt_cut : r_0 < r_cut) (hcut_lt_mid : r_cut < r_mid)
    (hδs_pos : 0 < δ_s) (hrexc_pos : 0 < r_exc) (hε_pos : 0 < ε)
    (hst_le0 : ∀ u : ℝ, u ≤ 0 → deriv Real.smoothTransition u = 0)
    (hI_sub_t : Ioo (s_a - δ_s) (s_b + δ_s) ⊆ Ioo (s_a - δ_t) (s_b + δ_t))
    (hA_open : IsOpen (rweAnnOpen r_exc r_mid))
    (hA_sub_dom : rweAnnOpen r_exc r_mid ⊆ Metric.ball (0 : Vec3) r_dom \ {0})
    (hθ₁_zero : ∀ s ∈ Ioo (s_a - δ_s) (s_b + δ_s), ∀ x : Vec3,
      r_cut ^ 2 ≤ rweNormSq3 x → rweTheta1 (fun τ => r_0 - 4 * (τ - s_0)) ε s x = 0)
    {L : Vec3 → ℝ} (hL_cd : ContDiffOn ℝ (⊤ : ℕ∞) L (Metric.ball (0 : Vec3) r_dom \ {0}))
    {α : ℝ → ℝ} (hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α (Ioo (s_a - δ_t) (s_b + δ_t)))
    {J : SpacetimePt4 → Fin 4 → ℝ}
    (hJ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun z => J z μ)
      {z : SpacetimePt4 | z 0 ∈ Ioo (s_a - δ_t) (s_b + δ_t) ∧
        spatialPart4 z ∈ Metric.ball (0 : Vec3) r_dom})
    {dF0_time : ℝ → Vec3 → ℝ}
    (hF_slice_cd : ∀ (μ : Fin 4), ∀ s ∈ Ioo (s_a - δ_s) (s_b + δ_s),
      ContDiff ℝ (1 : ℕ) (rweFCut (fun τ => r_0 - 4 * (τ - s_0)) L α J r_mid r_exc ε μ s))
    (hdF0_hasDeriv : ∀ s ∈ Ioo (s_a - δ_s) (s_b + δ_s), ∀ x : Vec3,
      HasDerivAt
        (fun τ : ℝ => rweFCut (fun τ => r_0 - 4 * (τ - s_0)) L α J r_mid r_exc ε 0 τ x)
        (dF0_time s x) s)
    {s : ℝ} (hs : s ∈ Icc s_a s_b) {x : Vec3}
    (h_out : ¬ (r_exc ^ 2 < rweNormSq3 x ∧
      rweNormSq3 x < (r_0 - 4 * (s - s_0)) ^ 2 ∧ s < L x + α s)) :
    rweFCut (fun τ => r_0 - 4 * (τ - s_0)) L α J r_mid r_exc ε 0 s x = 0 ∧
    dF0_time s x = 0 ∧
    ∀ k : Fin 3,
      pderiv3 k (rweFCut (fun τ => r_0 - 4 * (τ - s_0)) L α J r_mid r_exc ε (spatialIdx4 k) s) x =
        0 := by
  have hs_sub : s ∈ Ioo (s_a - δ_s) (s_b + δ_s) :=
    ⟨by linarith only [hs.1, hδs_pos], by linarith only [hs.2, hδs_pos]⟩
  obtain ⟨R_fn, hR_def⟩ : ∃ f : ℝ → ℝ, f = fun τ => r_0 - 4 * (τ - s_0) := ⟨_, rfl⟩
  rw [← hR_def] at hθ₁_zero hF_slice_cd hdF0_hasDeriv ⊢
  have hRs_eq : R_fn s = r_0 - 4 * (s - s_0) := by rw [hR_def]
  rw [← hRs_eq] at h_out
  have hF0_x : rweFCut R_fn L α J r_mid r_exc ε 0 s x = 0 := by
    dsimp only [rweFCut, rweChiRaw]
    by_cases hxA : x ∈ rweAnnOpen r_exc r_mid
    · simp only [hxA, ↓reduceIte]
      by_cases h1 : rweNormSq3 x ≤ r_exc ^ 2
      · simp [rweEtaIn_zero_of_le hrexc_pos h1]
      · by_cases h2 : R_fn s ^ 2 ≤ rweNormSq3 x
        · have : rweTheta1 R_fn ε s x = 0 := Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith only [h2]) hε_pos.le)
          simp [this]
        · have h3 : L x + α s ≤ s := by
            by_contra hlt; exact h_out ⟨lt_of_not_ge h1, lt_of_not_ge h2, lt_of_not_ge hlt⟩
          have : rweTheta2 L α ε s x = 0 := Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith only [h3]) hε_pos.le)
          simp [this]
    · simp [hxA]
  refine ⟨hF0_x, ?_⟩
  by_cases hxA : x ∈ rweAnnOpen r_exc r_mid
  · have hx_dom : x ∈ Metric.ball (0 : Vec3) r_dom \ {0} := hA_sub_dom hxA
    have hz_dom : mkSpacetimePt4 s x ∈
        {z : SpacetimePt4 | z 0 ∈ Ioo (s_a - δ_t) (s_b + δ_t) ∧
          spatialPart4 z ∈ Metric.ball (0 : Vec3) r_dom} :=
      ⟨by rw [mkSpacetimePt4_zero]; exact hI_sub_t hs_sub,
       by rw [spatialPart4_mkSpacetimePt4]; exact hx_dom.1⟩
    have hopen_cyl : IsOpen
        {z : SpacetimePt4 | z 0 ∈ Ioo (s_a - δ_t) (s_b + δ_t) ∧
          spatialPart4 z ∈ Metric.ball (0 : Vec3) r_dom} :=
      (isOpen_Ioo.preimage (coordCLM4 0).continuous).inter
        (Metric.isOpen_ball.preimage continuous_spatialPart4)
    have hJ_diff : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => J z μ) (mkSpacetimePt4 s x) :=
      fun μ => differentiableAt_of_contDiffOn hopen_cyl le_rfl (hJ_cd μ) hz_dom
    have hst_hd : ∀ u : ℝ, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u :=
      fun u => ((Real.smoothTransition.contDiff :
        ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).differentiable (by simp) u).hasDerivAt
    have hα_hd : HasDerivAt α (deriv α s) s :=
      (((hα_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
        (isOpen_Ioo.mem_nhds (hI_sub_t hs_sub))).differentiableAt one_ne_zero).hasDerivAt
    have hL_diff : DifferentiableAt ℝ L x :=
      (((hL_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt
        ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hx_dom)).differentiableAt
        one_ne_zero)
    have hR1 : HasDerivAt R_fn (-4) s := by
      rw [hR_def]
      exact hasDerivAt_congr_val
        ((((hasDerivAt_id s).sub_const s_0).const_mul 4).const_sub r_0)
        (fun _ => rfl) (by ring)
    have hvan_chi : rweChiRaw R_fn L α r_exc ε s x = 0 ∧
        HasDerivAt (fun τ : ℝ => rweChiRaw R_fn L α r_exc ε τ x) 0 s ∧
        ∀ k : Fin 3,
          HasDerivAt (fun r : ℝ => rweChiRaw R_fn L α r_exc ε s (x + r • basisVec3 k)) 0 0 := by
      have hR_hd : HasDerivAt (fun τ : ℝ => (R_fn τ ^ 2 - rweNormSq3 x) / ε)
          (- 8 * R_fn s / ε) s :=
        hasDerivAt_congr_val (((hR1.pow 2).sub_const (rweNormSq3 x)).div_const ε)
          (fun _ => rfl) (by ring)
      have hθ₁_t : HasDerivAt (fun τ : ℝ => rweTheta1 R_fn ε τ x)
          (deriv Real.smoothTransition ((R_fn s ^ 2 - rweNormSq3 x) / ε) *
            (- 8 * R_fn s / ε)) s :=
        hasDerivAt_congr_val ((hst_hd _).comp s hR_hd) (fun _ => rfl) rfl
      have hθ₂_t : HasDerivAt (fun τ : ℝ => rweTheta2 L α ε τ x)
          (deriv Real.smoothTransition ((L x + α s - s) / ε) * ((deriv α s - 1) / ε)) s := by
        have h1 : HasDerivAt (fun τ : ℝ => (L x + α τ - τ) / ε) ((deriv α s - 1) / ε) s :=
          hasDerivAt_congr_val
            (((hα_hd.const_add (L x)).add (hasDerivAt_id s).neg).div_const ε)
            (fun τ => by dsimp; ring) (by ring)
        exact hasDerivAt_congr_val ((hst_hd _).comp s h1) (fun _ => rfl) rfl
      have hχ_t : HasDerivAt (fun τ : ℝ => rweChiRaw R_fn L α r_exc ε τ x)
          (((deriv Real.smoothTransition ((R_fn s ^ 2 - rweNormSq3 x) / ε) *
              (- 8 * R_fn s / ε)) * rweTheta2 L α ε s x +
            rweTheta1 R_fn ε s x *
              (deriv Real.smoothTransition ((L x + α s - s) / ε) *
                ((deriv α s - 1) / ε))) * rweEtaIn r_exc x) s :=
        hasDerivAt_congr_val ((hθ₁_t.mul hθ₂_t).mul_const (rweEtaIn r_exc x)) (fun _ => rfl) rfl
      have hχ_k : ∀ k : Fin 3,
          HasDerivAt (fun r : ℝ => rweChiRaw R_fn L α r_exc ε s (x + r • basisVec3 k))
            (((deriv Real.smoothTransition ((R_fn s ^ 2 - rweNormSq3 x) / ε) *
                (- 2 * x k / ε)) * rweTheta2 L α ε s x +
              rweTheta1 R_fn ε s x * (deriv Real.smoothTransition ((L x + α s - s) / ε) *
                (pderiv3 k L x / ε))) * rweEtaIn r_exc x +
             (rweTheta1 R_fn ε s x * rweTheta2 L α ε s x) *
              (deriv Real.smoothTransition ((rweNormSq3 x - r_exc ^ 2) / (3 * r_exc ^ 2)) *
                (2 * x k / (3 * r_exc ^ 2)))) 0 := by
        intro k
        have h0_sm : x + (0 : ℝ) • basisVec3 k = x := by simp
        have hnsq_r : HasDerivAt (fun r : ℝ => rweNormSq3 (x + r • basisVec3 k))
            (2 * x k) 0 := by
          rw [← pderiv3_rweNormSq3 x k]
          exact hasDerivAt_along_basisVec3 k (contDiff_rweNormSq3.differentiable (by simp) x)
        have h1_in : HasDerivAt
            (fun r : ℝ => (R_fn s ^ 2 - rweNormSq3 (x + r • basisVec3 k)) / ε)
            (- 2 * x k / ε) 0 :=
          hasDerivAt_congr_val ((hnsq_r.const_sub (R_fn s ^ 2)).div_const ε)
            (fun _ => rfl) (by ring)
        have h1 : HasDerivAt (fun r : ℝ => rweTheta1 R_fn ε s (x + r • basisVec3 k))
            (deriv Real.smoothTransition ((R_fn s ^ 2 - rweNormSq3 x) / ε) *
              (- 2 * x k / ε)) 0 :=
          hasDerivAt_congr_val ((hst_hd _).comp 0 h1_in)
            (fun _ => rfl) (by rw [h0_sm])
        have hL_r : HasDerivAt (fun r : ℝ => L (x + r • basisVec3 k)) (pderiv3 k L x) 0 :=
          hasDerivAt_along_basisVec3 k hL_diff
        have h2_in := (((hL_r.add_const (α s)).sub_const s).div_const ε)
        have h2 : HasDerivAt (fun r : ℝ => rweTheta2 L α ε s (x + r • basisVec3 k))
            (deriv Real.smoothTransition ((L x + α s - s) / ε) *
              (pderiv3 k L x / ε)) 0 :=
          hasDerivAt_congr_val ((hst_hd _).comp 0 h2_in)
            (fun _ => rfl) (by rw [h0_sm])
        have h3_in := ((hnsq_r.sub_const (r_exc ^ 2)).div_const (3 * r_exc ^ 2))
        have h3 : HasDerivAt (fun r : ℝ => rweEtaIn r_exc (x + r • basisVec3 k))
            (deriv Real.smoothTransition
              ((rweNormSq3 x - r_exc ^ 2) / (3 * r_exc ^ 2)) *
              (2 * x k / (3 * r_exc ^ 2))) 0 :=
          hasDerivAt_congr_val ((hst_hd _).comp 0 h3_in)
            (fun _ => rfl) (by rw [h0_sm])
        exact hasDerivAt_congr_val ((h1.mul h2).mul h3)
          (fun _ => rfl) (by dsimp; rw [h0_sm])
      have hcase_z :
          (rweTheta1 R_fn ε s x = 0 ∧
            deriv Real.smoothTransition ((R_fn s ^ 2 - rweNormSq3 x) / ε) = 0) ∨
          (rweTheta2 L α ε s x = 0 ∧
            deriv Real.smoothTransition ((L x + α s - s) / ε) = 0) ∨
          (rweEtaIn r_exc x = 0 ∧ deriv Real.smoothTransition
            ((rweNormSq3 x - r_exc ^ 2) / (3 * r_exc ^ 2)) = 0) := by
        by_cases h1 : rweNormSq3 x ≤ r_exc ^ 2
        · right; right
          have hu : (rweNormSq3 x - r_exc ^ 2) / (3 * r_exc ^ 2) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) (by positivity)
          exact ⟨Real.smoothTransition.zero_of_nonpos hu, hst_le0 _ hu⟩
        · by_cases h2 : R_fn s ^ 2 ≤ rweNormSq3 x
          · left
            have hu : (R_fn s ^ 2 - rweNormSq3 x) / ε ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith only [h2]) hε_pos.le
            exact ⟨Real.smoothTransition.zero_of_nonpos hu, hst_le0 _ hu⟩
          · right; left
            have h3 : L x + α s ≤ s := by
              by_contra hlt; exact h_out ⟨lt_of_not_ge h1, lt_of_not_ge h2, lt_of_not_ge hlt⟩
            have hu : (L x + α s - s) / ε ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith only [h3]) hε_pos.le
            exact ⟨Real.smoothTransition.zero_of_nonpos hu, hst_le0 _ hu⟩
      rcases hcase_z with ⟨hv, hd⟩ | ⟨hv, hd⟩ | ⟨hv, hd⟩
      · refine ⟨by dsimp only [rweChiRaw]; simp [hv],
          hasDerivAt_congr_val hχ_t (fun _ => rfl) (by simp [hv, hd]),
          fun k => hasDerivAt_congr_val (hχ_k k) (fun _ => rfl) (by simp [hv, hd])⟩
      · refine ⟨by dsimp only [rweChiRaw]; simp [hv],
          hasDerivAt_congr_val hχ_t (fun _ => rfl) (by simp [hv, hd]),
          fun k => hasDerivAt_congr_val (hχ_k k) (fun _ => rfl) (by simp [hv, hd])⟩
      · refine ⟨by dsimp only [rweChiRaw]; simp [hv],
          hasDerivAt_congr_val hχ_t (fun _ => rfl) (by simp [hv]),
          fun k => hasDerivAt_congr_val (hχ_k k) (fun _ => rfl) (by simp [hv, hd])⟩
    obtain ⟨hχ0, hχ_t0, hχ_k0⟩ := hvan_chi
    refine ⟨?_, fun k => ?_⟩
    · have hJ0_t : HasDerivAt (fun τ : ℝ => J (mkSpacetimePt4 τ x) 0)
          (pderivE4 0 (fun w => J w 0) (mkSpacetimePt4 s x)) s := by
        have hmk_t : HasDerivAt (fun τ : ℝ => mkSpacetimePt4 τ x) (basisE4 0) s := by
          have heq : (fun τ : ℝ => mkSpacetimePt4 τ x) =
              fun τ => τ • basisE4 0 + ∑ j : Fin 3, (x j) • basisE4 (spatialIdx4 j) := by
            funext τ; ext ν; rw [mkSpacetimePt4_eq_basis_sum]
          rw [heq]
          simpa using ((hasDerivAt_id s).smul_const (basisE4 0)).add_const
            (∑ j : Fin 3, (x j) • basisE4 (spatialIdx4 j))
        exact (hJ_diff 0).hasFDerivAt.comp_hasDerivAt s hmk_t
      have hp : HasDerivAt
          (fun τ : ℝ => rweChiRaw R_fn L α r_exc ε τ x * J (mkSpacetimePt4 τ x) 0) 0 s :=
        hasDerivAt_congr_val (hχ_t0.mul hJ0_t) (fun _ => rfl) (by rw [hχ0]; ring)
      have hev : (fun τ : ℝ => rweFCut R_fn L α J r_mid r_exc ε 0 τ x) =ᶠ[nhds s]
          fun τ => rweChiRaw R_fn L α r_exc ε τ x * J (mkSpacetimePt4 τ x) 0 :=
        Eventually.of_forall fun τ => by dsimp only [rweFCut]; simp [hxA]
      exact (hdF0_hasDeriv s hs_sub x).unique (hp.congr_of_eventuallyEq hev)
    · have hline_mk : HasDerivAt (fun r : ℝ => mkSpacetimePt4 s (x + r • basisVec3 k))
          (basisE4 (spatialIdx4 k)) 0 := by
        have heq : (fun r : ℝ => mkSpacetimePt4 s (x + r • basisVec3 k)) =
            fun r => mkSpacetimePt4 s x + r • basisE4 (spatialIdx4 k) := by
          funext r; ext ν
          have hν : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> simp
          have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
          rcases hν with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
            simp [mkSpacetimePt4, basisVec3, basisE4, spatialIdx4]
        rw [heq]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisE4 (spatialIdx4 k))).const_add
          (mkSpacetimePt4 s x)
      have h0_eq : mkSpacetimePt4 s (x + (0 : ℝ) • basisVec3 k) = mkSpacetimePt4 s x := by simp
      have hd' : DifferentiableAt ℝ (fun w => J w (spatialIdx4 k))
          (mkSpacetimePt4 s (x + (0 : ℝ) • basisVec3 k)) := by
        rw [h0_eq]; exact hJ_diff (spatialIdx4 k)
      have hJk_r : HasDerivAt
          (fun r : ℝ => J (mkSpacetimePt4 s (x + r • basisVec3 k)) (spatialIdx4 k))
          (pderivE4 (spatialIdx4 k) (fun w => J w (spatialIdx4 k)) (mkSpacetimePt4 s x)) 0 := by
        have hc := hd'.hasFDerivAt.comp_hasDerivAt 0 hline_mk
        rw [h0_eq] at hc
        exact hasDerivAt_congr_val hc (fun _ => rfl) rfl
      have h0_sm : x + (0 : ℝ) • basisVec3 k = x := by simp
      have hp : HasDerivAt
          (fun r : ℝ => rweChiRaw R_fn L α r_exc ε s (x + r • basisVec3 k) *
            J (mkSpacetimePt4 s (x + r • basisVec3 k)) (spatialIdx4 k)) (0 : ℝ) (0 : ℝ) :=
        hasDerivAt_congr_val ((hχ_k0 k).mul hJk_r) (fun _ => rfl)
          (by rw [h0_sm, hχ0]; ring)
      have hev : (fun r : ℝ => rweFCut R_fn L α J r_mid r_exc ε (spatialIdx4 k) s
          (x + r • basisVec3 k)) =ᶠ[nhds 0]
          fun r => rweChiRaw R_fn L α r_exc ε s (x + r • basisVec3 k) *
            J (mkSpacetimePt4 s (x + r • basisVec3 k)) (spatialIdx4 k) := by
        have hopen_r : IsOpen {r : ℝ | x + r • basisVec3 k ∈ rweAnnOpen r_exc r_mid} :=
          hA_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
        have h0_r : (0 : ℝ) ∈ {r : ℝ | x + r • basisVec3 k ∈ rweAnnOpen r_exc r_mid} := by
          change x + (0 : ℝ) • basisVec3 k ∈ rweAnnOpen r_exc r_mid; simpa using hxA
        filter_upwards [hopen_r.mem_nhds h0_r] with r hr
        dsimp only [rweFCut]; simp [hr]
      have hfk_diff := (hF_slice_cd (spatialIdx4 k) s hs_sub).differentiable one_ne_zero x
      have hd_fk := hasDerivAt_along_basisVec3 k hfk_diff
      exact hd_fk.unique (hp.congr_of_eventuallyEq hev)
  · by_cases hlow : rweNormSq3 x < r_exc ^ 2
    · have hopen_x : IsOpen {y : Vec3 | rweNormSq3 y < r_exc ^ 2} :=
        isOpen_lt contDiff_rweNormSq3.continuous continuous_const
      have hev_t : (fun τ : ℝ => rweFCut R_fn L α J r_mid r_exc ε 0 τ x) =ᶠ[nhds s]
          fun _ => (0 : ℝ) :=
        Eventually.of_forall fun τ => by
          dsimp only [rweFCut, rweChiRaw]
          by_cases hA : x ∈ rweAnnOpen r_exc r_mid
          · simp [hA, rweEtaIn_zero_of_le hrexc_pos hlow.le]
          · simp [hA]
      refine ⟨(hdF0_hasDeriv s hs_sub x).unique
        ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev_t), fun k => ?_⟩
      have hev_k : rweFCut R_fn L α J r_mid r_exc ε (spatialIdx4 k) s =ᶠ[nhds x]
          fun _ => (0 : ℝ) := by
        filter_upwards [hopen_x.mem_nhds hlow] with y hy
        dsimp only [rweFCut, rweChiRaw]
        by_cases hA : y ∈ rweAnnOpen r_exc r_mid
        · simp [hA, rweEtaIn_zero_of_le hrexc_pos hy.le]
        · simp [hA]
      unfold pderiv3; rw [hev_k.fderiv_eq]; simp [fderiv_const_apply]
    · have hhi : r_cut ^ 2 < rweNormSq3 x := by
        have hnlow : r_exc ^ 2 ≤ rweNormSq3 x := le_of_not_gt hlow
        have hgt_in : (r_exc / 2) ^ 2 < rweNormSq3 x := by nlinarith only [hrexc_pos, hnlow]
        have hge_mid : r_mid ^ 2 ≤ rweNormSq3 x := by
          by_contra hlt; exact hxA ⟨hgt_in, lt_of_not_ge hlt⟩
        nlinarith only [hr0_pos, hr0_lt_cut, hcut_lt_mid, hge_mid]
      have hopen_x : IsOpen {y : Vec3 | r_cut ^ 2 < rweNormSq3 y} :=
        isOpen_lt continuous_const contDiff_rweNormSq3.continuous
      have hev_t : (fun τ : ℝ => rweFCut R_fn L α J r_mid r_exc ε 0 τ x) =ᶠ[nhds s]
          fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs_sub] with τ hτ
        dsimp only [rweFCut, rweChiRaw]
        by_cases hA : x ∈ rweAnnOpen r_exc r_mid
        · simp [hA, hθ₁_zero τ hτ x hhi.le]
        · simp [hA]
      refine ⟨(hdF0_hasDeriv s hs_sub x).unique
        ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev_t), fun k => ?_⟩
      have hev_k : rweFCut R_fn L α J r_mid r_exc ε (spatialIdx4 k) s =ᶠ[nhds x]
          fun _ => (0 : ℝ) := by
        filter_upwards [hopen_x.mem_nhds hhi] with y hy
        dsimp only [rweFCut, rweChiRaw]
        by_cases hA : y ∈ rweAnnOpen r_exc r_mid
        · simp [hA, hθ₁_zero s hs_sub y hy.le]
        · simp [hA]
      unfold pderiv3; rw [hev_k.fderiv_eq]; simp [fderiv_const_apply]

/-- **Smooth-Cutoff Outflow Energy Bound at Fixed `(r_exc, ε)` (`smooth_cutoff_outflow_energy_bound`)**:
Integrates `χ_{ε, r_exc}(s, x) * J⁰(s, x)` across `[s_a, s_b]` inside the shrinking ball
`‖x‖ < R(s) = r_0 - 4 * (s - s_0)` and below `s - L(x) < α(s)` while excising `‖x‖ ≤ r_exc`,
dropping the two nonpositive outer/upper boundary terms at finite `ε > 0` and bounding the inner
cylinder contribution by `C_cyl * r_exc²`. -/
private lemma smooth_cutoff_outflow_energy_bound
    {s_0 s_a s_b δ_t r_0 r_dom C_bulk : ℝ}
    (hs0_le : s_0 ≤ s_a) (hab : s_a ≤ s_b) (hδ_t : 0 < δ_t)
    (hr0_pos : 0 < r_0) (hr0_lt : r_0 < r_dom)
    (hRb_pos : 0 < r_0 - 4 * (s_b - s_0)) (hCb_nn : 0 ≤ C_bulk)
    {L : Vec3 → ℝ} (hL_cd : ContDiffOn ℝ (⊤ : ℕ∞) L (Metric.ball (0 : Vec3) r_dom \ {0}))
    {α : ℝ → ℝ} (hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α (Ioo (s_a - δ_t) (s_b + δ_t)))
    {J : SpacetimePt4 → Fin 4 → ℝ}
    (hJ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun z => J z μ)
      {z : SpacetimePt4 | z 0 ∈ Ioo (s_a - δ_t) (s_b + δ_t) ∧
        spatialPart4 z ∈ Metric.ball (0 : Vec3) r_dom})
    (hJ0_nn : ∀ s ∈ Icc s_a s_b, ∀ x : Vec3,
      0 < ‖x‖ → ‖x‖ < r_0 - 4 * (s - s_0) → s - L x < α s →
        0 ≤ J (mkSpacetimePt4 s x) 0)
    (hJ_init : ∀ x : Vec3,
      0 < ‖x‖ → ‖x‖ < r_0 - 4 * (s_a - s_0) → s_a - L x < α s_a →
        J (mkSpacetimePt4 s_a x) 0 = 0)
    (hJ_div : ∀ s ∈ Icc s_a s_b, ∀ x : Vec3,
      0 < ‖x‖ → ‖x‖ < r_0 - 4 * (s - s_0) → s - L x < α s →
        (∑ μ : Fin 4, pderivE4 μ (fun w => J w μ) (mkSpacetimePt4 s x)) ≤
          C_bulk * J (mkSpacetimePt4 s x) 0)
    (hJ_out : ∀ s ∈ Icc s_a s_b, ∀ x : Vec3,
      0 < ‖x‖ → ‖x‖ < r_0 - 4 * (s - s_0) → s - L x < α s →
        0 ≤ 8 * (r_0 - 4 * (s - s_0)) * J (mkSpacetimePt4 s x) 0 +
          ∑ k : Fin 3, (2 * x k) * J (mkSpacetimePt4 s x) (spatialIdx4 k))
    {M_J : ℝ} (hMJ_nn : 0 ≤ M_J)
    (hJ_bd : ∀ s ∈ Icc s_a s_b, ∀ x ∈ Metric.closedBall (0 : Vec3) r_0, ∀ k : Fin 3,
      |J (mkSpacetimePt4 s x) (spatialIdx4 k)| ≤ M_J) :
    ∃ C_tot : ℝ, 0 ≤ C_tot ∧
      ∀ {r_exc δ_Ψ ε : ℝ}, 0 < r_exc →
        2 * r_exc < r_0 - 4 * (s_b - s_0) →
        0 < ε → ε < δ_Ψ →
        (∀ s ∈ Icc s_a s_b, ∀ x : Vec3,
          r_exc ≤ ‖x‖ → ‖x‖ ≤ r_0 - 4 * (s - s_0) →
          -δ_Ψ ≤ s - L x - α s → s - L x - α s ≤ 0 →
            0 ≤ (1 - deriv α s) * J (mkSpacetimePt4 s x) 0 -
              ∑ k : Fin 3, pderiv3 k L x * J (mkSpacetimePt4 s x) (spatialIdx4 k)) →
        ∀ s_star ∈ Icc s_a s_b, ∀ (x_star : Vec3) (ρ_star : ℝ), 0 < ρ_star →
          (∀ x ∈ Metric.closedBall x_star ρ_star,
            2 * r_exc ≤ ‖x‖ ∧
            ε ≤ (r_0 - 4 * (s_star - s_0)) ^ 2 - rweNormSq3 x ∧
            ε ≤ L x + α s_star - s_star) →
          (∫ x in Metric.closedBall x_star ρ_star, J (mkSpacetimePt4 s_star x) 0) ≤
            C_tot * r_exc ^ 2 := by
  obtain ⟨hst_le0, hst_ge1, hst_nn, M_st, hMst_nn, hMst_bd⟩ :=
    smoothTransition_deriv_vanish_and_bound
  obtain ⟨V₁, hV₁_eq, hV₁_nn⟩ :
      ∃ V₁ : ℝ, V₁ = (volume : Measure Vec3).real (Metric.closedBall (0 : Vec3) 1) ∧ 0 ≤ V₁ :=
    ⟨_, rfl, ENNReal.toReal_nonneg⟩
  obtain ⟨C_cyl, hCcyl_eq, hCcyl_nn⟩ :
      ∃ C_cyl : ℝ, C_cyl = 32 * (M_st + 1) * (M_J + 1) * V₁ ∧ 0 ≤ C_cyl :=
    ⟨_, rfl, by positivity⟩
  refine ⟨Real.exp ((C_bulk + 1) * (s_b - s_a)) * C_cyl, by positivity, ?_⟩
  intro r_exc δ_Ψ ε hrexc_pos hrexc_lt hε_pos hε_lt_Ψ hJ_top
  let r_mid : ℝ := (r_0 + r_dom) / 2
  have hr_mid_pos : 0 < r_mid := by dsimp only [r_mid]; linarith
  let r_cut : ℝ := (r_0 + r_mid) / 2
  have hr0_lt_cut : r_0 < r_cut := by dsimp only [r_cut, r_mid]; linarith
  have hcut_lt_mid : r_cut < r_mid := by dsimp only [r_cut, r_mid]; linarith
  have hmid_lt_dom : r_mid < r_dom := by dsimp only [r_mid]; linarith
  let δ_s : ℝ := min (δ_t / 2) ((r_cut - r_0) / 8)
  have hδs_pos : 0 < δ_s := lt_min (half_pos hδ_t) (by linarith)
  let I_sub : Set ℝ := Ioo (s_a - δ_s) (s_b + δ_s)
  have hI_sub_t : I_sub ⊆ Ioo (s_a - δ_t) (s_b + δ_t) := fun s hs =>
    ⟨by have := min_le_left (δ_t / 2) ((r_cut - r_0) / 8); linarith [hs.1],
     by have := min_le_left (δ_t / 2) ((r_cut - r_0) / 8); linarith [hs.2]⟩
  have hR_lt_cut : ∀ s ∈ I_sub, r_0 - 4 * (s - s_0) < r_cut := fun s hs => by
    have := min_le_right (δ_t / 2) ((r_cut - r_0) / 8)
    linarith [hs.1, hs0_le]
  have hA_open : IsOpen (rweAnnOpen r_exc r_mid) :=
    (isOpen_lt continuous_const contDiff_rweNormSq3.continuous).inter
      (isOpen_lt contDiff_rweNormSq3.continuous continuous_const)
  have hA_sub_dom : rweAnnOpen r_exc r_mid ⊆ Metric.ball (0 : Vec3) r_dom \ {0} := by
    intro x hx
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right]
      have h1 : ‖x‖ ^ 2 < r_mid ^ 2 := by rw [← rweNormSq3_eq_norm_sq]; exact hx.2
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr_mid_pos.le] at h2
      linarith
    · simp only [Set.mem_singleton_iff]
      intro h0; subst h0
      have : (r_exc / 2) ^ 2 < 0 := by simpa [rweNormSq3] using hx.1
      nlinarith [hrexc_pos]
  have hθ₁_zero : ∀ s ∈ I_sub, ∀ x : Vec3,
      r_cut ^ 2 ≤ rweNormSq3 x → rweTheta1 (fun τ => r_0 - 4 * (τ - s_0)) ε s x = 0 := by
    intro s hs x hx
    apply Real.smoothTransition.zero_of_nonpos
    refine div_nonpos_of_nonpos_of_nonneg ?_ hε_pos.le
    have hRs_lt : r_0 - 4 * (s - s_0) < r_cut := hR_lt_cut s hs
    by_cases hR0 : 0 ≤ r_0 - 4 * (s - s_0)
    · nlinarith only [hR0, hRs_lt, hx]
    · have : (r_0 - 4 * (s - s_0)) ^ 2 < r_cut ^ 2 := by
        have hdm : δ_s ≤ (r_cut - r_0) / 8 := min_le_right _ _
        have : r_0 - 4 * (s - s_0) > (r_0 - 4 * (s_b - s_0)) - (r_cut - r_0) / 2 := by
          linarith [hs.2]
        nlinarith [hRb_pos, hr0_lt_cut]
      linarith only [this, hx]
  let F_cut : Fin 4 → ℝ → Vec3 → ℝ :=
    rweFCut (fun τ => r_0 - 4 * (τ - s_0)) L α J r_mid r_exc ε
  have hF_out_mid : ∀ (μ : Fin 4), ∀ s ∈ I_sub, ∀ x : Vec3,
      r_mid ^ 2 ≤ rweNormSq3 x → F_cut μ s x = 0 := by
    intro μ s _ x hx
    dsimp only [F_cut, rweFCut]
    have hnA : x ∉ rweAnnOpen r_exc r_mid := fun h => not_lt_of_ge hx h.2
    simp [hnA]
  have hF_joint_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × Vec3 => F_cut μ p.1 p.2) (I_sub ×ˢ Set.univ) :=
    rweFCut_joint_contDiffOn hrexc_pos hr0_pos hr0_lt_cut hcut_lt_mid
      hI_sub_t hA_open hA_sub_dom hθ₁_zero hL_cd hα_cd hJ_cd
  have hF_slice_cd : ∀ (μ : Fin 4), ∀ s ∈ I_sub, ContDiff ℝ (1 : ℕ) (F_cut μ s) := by
    intro μ s hs
    have hcomp : ContDiffOn ℝ (1 : ℕ) (fun x : Vec3 => F_cut μ s x) Set.univ :=
      (hF_joint_cd μ).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun x _ => ⟨hs, trivial⟩
    exact contDiffOn_univ.mp hcomp
  let I_mid : Set ℝ := Icc (s_a - δ_s / 2) (s_b + δ_s / 2)
  have hImid_sub : I_mid ⊆ I_sub := fun τ hτ =>
    ⟨by dsimp only [I_mid] at hτ; linarith [hτ.1, hδs_pos],
     by dsimp only [I_mid] at hτ; linarith [hτ.2, hδs_pos]⟩
  let dF0_time : ℝ → Vec3 → ℝ := fun s x =>
    fderiv ℝ (fun p : ℝ × Vec3 => F_cut 0 p.1 p.2) (s, x) ((1 : ℝ), (0 : Vec3))
  have hdF0_hasDeriv : ∀ s ∈ I_sub, ∀ x : Vec3,
      HasDerivAt (fun τ : ℝ => F_cut 0 τ x) (dF0_time s x) s := by
    intro s hs x
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × Vec3 => F_cut 0 p.1 p.2) (s, x) :=
      ((hF_joint_cd 0).contDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩)).differentiableAt one_ne_zero
    have hemb : HasDerivAt (fun τ : ℝ => (τ, x)) ((1 : ℝ), (0 : Vec3)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    exact hdiff.hasFDerivAt.comp_hasDerivAt s hemb
  have hdF0_cont : ContinuousOn (fun p : ℝ × Vec3 => dF0_time p.1 p.2) (I_sub ×ˢ Set.univ) := by
    have hopen : IsOpen (I_sub ×ˢ (Set.univ : Set Vec3)) := isOpen_Ioo.prod isOpen_univ
    have hfd_cd : ContDiffOn ℝ 0
        (fderivWithin ℝ (fun p : ℝ × Vec3 => F_cut 0 p.1 p.2) (I_sub ×ˢ Set.univ))
        (I_sub ×ˢ Set.univ) :=
      (hF_joint_cd 0).fderivWithin hopen.uniqueDiffOn (m := 0) (by exact_mod_cast le_rfl)
    refine (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).contDiff.of_le
      le_top).comp_contDiffOn hfd_cd).continuousOn.congr fun p hp => ?_
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, dF0_time]
    rw [fderivWithin_of_isOpen hopen hp]
  obtain ⟨B_t, hBt_bd⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) r_mid)).exists_bound_of_continuousOn
      (hdF0_cont.mono (Set.prod_mono hImid_sub (subset_univ _)))
  let B_mid : Set Vec3 := Metric.closedBall (0 : Vec3) r_mid
  let E_fn : ℝ → ℝ := fun s => ∫ x in B_mid, F_cut 0 s x
  let E'_fn : ℝ → ℝ := fun s => ∫ x in B_mid, dF0_time s x
  have hE_hasDeriv : ∀ s ∈ Icc s_a s_b, HasDerivAt E_fn (E'_fn s) s := by
    intro s hs
    have hs_sub : s ∈ I_sub := ⟨by linarith [hs.1, hδs_pos], by linarith [hs.2, hδs_pos]⟩
    have hball_mid : Metric.ball s (δ_s / 2) ⊆ I_mid := fun τ hτ => by
      rw [Metric.mem_ball, Real.dist_eq] at hτ
      have := abs_lt.mp hτ
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball s (δ_s / 2)) (Metric.ball_mem_nhds s (half_pos hδs_pos))
      (F := F_cut 0) (F' := dF0_time) (bound := fun _ => max 0 B_t)
      (μ := volume.restrict B_mid)
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδs_pos))]
        with τ hτ
      exact (hF_slice_cd 0 τ (hImid_sub (hball_mid hτ))).continuous.aestronglyMeasurable
    · exact (hF_slice_cd 0 s hs_sub).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Vec3) r_mid)
    · exact (hdF0_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ => ⟨hs_sub, trivial⟩)).aestronglyMeasurable measurableSet_closedBall
    · refine (ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall fun x hx τ hτ => ?_)
      exact le_trans (hBt_bd (τ, x) ⟨hball_mid hτ, hx⟩) (le_max_right _ _)
    · exact integrableOn_const (by exact measure_closedBall_lt_top.ne) (by simp)
    · refine (ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall fun x _ τ hτ => ?_)
      exact hdF0_hasDeriv τ (hImid_sub (hball_mid hτ)) x
  let div_tot : ℝ → Vec3 → ℝ := fun s x =>
    dF0_time s x + ∑ k : Fin 3, pderiv3 k (F_cut (spatialIdx4 k) s) x
  have hE'_eq_div : ∀ s ∈ Icc s_a s_b, E'_fn s = ∫ x in B_mid, div_tot s x := by
    intro s hs
    have hs_sub : s ∈ I_sub := ⟨by linarith [hs.1, hδs_pos], by linarith [hs.2, hδs_pos]⟩
    have hsp_zero : ∀ k : Fin 3, ∫ x in B_mid, pderiv3 k (F_cut (spatialIdx4 k) s) x = 0 := by
      intro k
      have hout : ∀ x : Vec3, r_mid ^ 2 ≤ rweNormSq3 x →
          pderiv3 k (F_cut (spatialIdx4 k) s) x = 0 := by
        intro x hx
        have hgt_cut : r_cut ^ 2 < rweNormSq3 x := by
          nlinarith only [hr0_pos, hr0_lt_cut, hcut_lt_mid, hx]
        have hev0 : F_cut (spatialIdx4 k) s =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const
            contDiff_rweNormSq3.continuous).mem_nhds hgt_cut] with y hy
          dsimp only [F_cut, rweFCut, rweChiRaw]
          by_cases hyA : y ∈ rweAnnOpen r_exc r_mid
          · simp [hyA, hθ₁_zero s hs_sub y hy.le]
          · simp [hyA]
        unfold pderiv3; rw [hev0.fderiv_eq]; simp [fderiv_const_apply]
      rw [← integral_univ_eq_closedBall_of_support hr_mid_pos hout]
      exact integral_pderiv3_eq_zero_of_support_ball hr_mid_pos
        (hF_slice_cd (spatialIdx4 k) s hs_sub) (hF_out_mid (spatialIdx4 k) s hs_sub) k
    have hint0 : IntegrableOn (dF0_time s) B_mid volume :=
      (hdF0_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ => ⟨hs_sub, trivial⟩)).integrableOn_compact (isCompact_closedBall _ _)
    have hintk : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
        IntegrableOn (pderiv3 k (F_cut (spatialIdx4 k) s)) B_mid volume := by
      intro k _
      have hcd_k := hF_slice_cd (spatialIdx4 k) s hs_sub
      have hfd : ContDiff ℝ 0 (fderiv ℝ (F_cut (spatialIdx4 k) s)) :=
        hcd_k.fderiv_right (m := 0) (by exact_mod_cast le_rfl)
      have hc : Continuous (pderiv3 k (F_cut (spatialIdx4 k) s)) :=
        (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).contDiff.of_le le_top).comp hfd).continuous
      exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    dsimp only [E'_fn, div_tot]
    rw [integral_add hint0 (integrable_finsetSum _ hintk),
      integral_finsetSum _ hintk]
    simp [hsp_zero]
  let cyl_ind : Vec3 → ℝ :=
    (Metric.closedBall (0 : Vec3) (2 * r_exc)).indicator
      (fun _ => 4 * (M_st + 1) * (M_J + 1) / r_exc)
  have hdiv_pt : ∀ s ∈ Icc s_a s_b, ∀ x ∈ B_mid,
      div_tot s x ≤ C_bulk * F_cut 0 s x + cyl_ind x := by
    intro s hs x _
    by_cases h_in : r_exc ^ 2 < rweNormSq3 x ∧
        rweNormSq3 x < (r_0 - 4 * (s - s_0)) ^ 2 ∧ s < L x + α s
    · exact rweFCut_div_pointwise_inside hs0_le hRb_pos hr0_lt_cut hcut_lt_mid
        hδs_pos hrexc_pos hε_pos hε_lt_Ψ hMst_nn hMJ_nn hst_ge1 hst_nn hMst_bd
        hI_sub_t hA_open hA_sub_dom hL_cd hα_cd hJ_cd hJ_div hJ_out hJ_bd hJ_top
        hF_slice_cd hdF0_hasDeriv hs h_in.1 h_in.2.1 h_in.2.2
    · obtain ⟨hF0_z, hd0_z, hdk_z⟩ :=
        rweFCut_div_pointwise_outside hr0_pos hr0_lt_cut hcut_lt_mid hδs_pos
          hrexc_pos hε_pos hst_le0 hI_sub_t hA_open hA_sub_dom hθ₁_zero
          hL_cd hα_cd hJ_cd hF_slice_cd hdF0_hasDeriv hs h_in
      have hcyl_nn : 0 ≤ cyl_ind x := by
        dsimp only [cyl_ind]
        by_cases hx2 : x ∈ Metric.closedBall (0 : Vec3) (2 * r_exc)
        · rw [Set.indicator_of_mem hx2]; positivity
        · rw [Set.indicator_of_notMem hx2]
      dsimp only [div_tot, F_cut]
      rw [hd0_z, Finset.sum_eq_zero fun k _ => hdk_z k, hF0_z, mul_zero, zero_add, zero_add]
      exact hcyl_nn
  have hsub_cb : Metric.closedBall (0 : Vec3) (2 * r_exc) ⊆ B_mid := by
    refine Metric.closedBall_subset_closedBall ?_
    have : r_0 - 4 * (s_b - s_0) ≤ r_0 := by linarith only [hs0_le, hab]
    linarith only [this, hrexc_lt, hr0_lt_cut, hcut_lt_mid]
  have hint_cyl_all : Integrable cyl_ind volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (by exact measure_closedBall_lt_top.ne) (by simp))
  have hcyl_int_eq : (∫ x in B_mid, cyl_ind x) = C_cyl * r_exc ^ 2 := by
    rw [← integral_indicator measurableSet_closedBall]
    have hfn : B_mid.indicator cyl_ind = cyl_ind := by
      funext x; dsimp only [cyl_ind]
      by_cases hx2 : x ∈ Metric.closedBall (0 : Vec3) (2 * r_exc)
      · rw [Set.indicator_of_mem (hsub_cb hx2)]
      · by_cases hxB : x ∈ B_mid <;> simp [hxB, hx2]
    rw [hfn]; dsimp only [cyl_ind]
    rw [integral_indicator measurableSet_closedBall,
      setIntegral_closedBall_smul (by positivity : 0 < 2 * r_exc),
      setIntegral_const, smul_eq_mul, ← hV₁_eq, hCcyl_eq]
    field_simp [hrexc_pos.ne']; ring
  have hF0_nn : ∀ s ∈ Icc s_a s_b, ∀ x : Vec3, 0 ≤ F_cut 0 s x := by
    intro s hs x
    by_cases h_in : r_exc ^ 2 < rweNormSq3 x ∧
        rweNormSq3 x < (r_0 - 4 * (s - s_0)) ^ 2 ∧ s < L x + α s
    · rcases h_in with ⟨h1, h2, h3⟩
      have hRs_pos : 0 < r_0 - 4 * (s - s_0) := by linarith only [hRb_pos, hs.2]
      dsimp only [F_cut, rweFCut, rweChiRaw]
      by_cases hxA : x ∈ rweAnnOpen r_exc r_mid
      · simp only [hxA, ↓reduceIte]
        have hnx_gt : 0 < ‖x‖ := by
          have hsq : r_exc ^ 2 < ‖x‖ ^ 2 := by rwa [← rweNormSq3_eq_norm_sq]
          have hs' := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
          rw [Real.sqrt_sq hrexc_pos.le, Real.sqrt_sq (norm_nonneg _)] at hs'
          linarith only [hrexc_pos, hs']
        have hnx_lt : ‖x‖ < r_0 - 4 * (s - s_0) := by
          have hsq : ‖x‖ ^ 2 < (r_0 - 4 * (s - s_0)) ^ 2 := by rwa [← rweNormSq3_eq_norm_sq]
          have hs' := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hRs_pos.le] at hs'
        exact mul_nonneg (mul_nonneg
          (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
          (Real.smoothTransition.nonneg _))
          (hJ0_nn s hs x hnx_gt hnx_lt (by linarith only [h3]))
      · simp [hxA]
    · dsimp only [F_cut]
      rw [(rweFCut_div_pointwise_outside hr0_pos hr0_lt_cut hcut_lt_mid hδs_pos
        hrexc_pos hε_pos hst_le0 hI_sub_t hA_open hA_sub_dom hθ₁_zero
        hL_cd hα_cd hJ_cd hF_slice_cd hdF0_hasDeriv hs h_in).1]
  have hE_nn : ∀ s ∈ Icc s_a s_b, 0 ≤ E_fn s :=
    fun s hs => setIntegral_nonneg measurableSet_closedBall fun x _ => hF0_nn s hs x
  have hE_init_zero : E_fn s_a = 0 := by
    dsimp only [E_fn]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
    have hsa : s_a ∈ Icc s_a s_b := ⟨le_rfl, hab⟩
    by_cases h_in : r_exc ^ 2 < rweNormSq3 x ∧
        rweNormSq3 x < (r_0 - 4 * (s_a - s_0)) ^ 2 ∧ s_a < L x + α s_a
    · rcases h_in with ⟨h1, h2, h3⟩
      have hRa_pos : 0 < r_0 - 4 * (s_a - s_0) := by linarith only [hRb_pos, hab]
      dsimp only [F_cut, rweFCut, rweChiRaw]
      by_cases hxA : x ∈ rweAnnOpen r_exc r_mid
      · simp only [hxA, ↓reduceIte]
        have hnx_gt : 0 < ‖x‖ := by
          have hsq : r_exc ^ 2 < ‖x‖ ^ 2 := by rwa [← rweNormSq3_eq_norm_sq]
          have hs' := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
          rw [Real.sqrt_sq hrexc_pos.le, Real.sqrt_sq (norm_nonneg _)] at hs'
          linarith only [hrexc_pos, hs']
        have hnx_lt : ‖x‖ < r_0 - 4 * (s_a - s_0) := by
          have hsq : ‖x‖ ^ 2 < (r_0 - 4 * (s_a - s_0)) ^ 2 := by rwa [← rweNormSq3_eq_norm_sq]
          have hs' := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hRa_pos.le] at hs'
        rw [hJ_init x hnx_gt hnx_lt (by linarith only [h3]), mul_zero]
      · simp [hxA]
    · exact (rweFCut_div_pointwise_outside hr0_pos hr0_lt_cut hcut_lt_mid hδs_pos
        hrexc_pos hε_pos hst_le0 hI_sub_t hA_open hA_sub_dom hθ₁_zero
        hL_cd hα_cd hJ_cd hF_slice_cd hdF0_hasDeriv hsa h_in).1
  have hE'_le : ∀ s ∈ Icc s_a s_b, E'_fn s ≤ C_bulk * E_fn s + C_cyl * r_exc ^ 2 := by
    intro s hs
    have hs_sub : s ∈ I_sub := ⟨by linarith [hs.1, hδs_pos], by linarith [hs.2, hδs_pos]⟩
    rw [hE'_eq_div s hs]
    have hint_div : IntegrableOn (div_tot s) B_mid volume := by
      have hint0 : IntegrableOn (dF0_time s) B_mid volume :=
        (hdF0_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun x _ => ⟨hs_sub, trivial⟩)).integrableOn_compact (isCompact_closedBall _ _)
      have hintk : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
          IntegrableOn (pderiv3 k (F_cut (spatialIdx4 k) s)) B_mid volume := by
        intro k _
        have hcd_k := hF_slice_cd (spatialIdx4 k) s hs_sub
        have hfd : ContDiff ℝ 0 (fderiv ℝ (F_cut (spatialIdx4 k) s)) :=
          hcd_k.fderiv_right (m := 0) (by exact_mod_cast le_rfl)
        have hc : Continuous (pderiv3 k (F_cut (spatialIdx4 k) s)) :=
          (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).contDiff.of_le le_top).comp hfd).continuous
        exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      exact hint0.add (integrable_finsetSum _ hintk)
    have hint_F0 : IntegrableOn (F_cut 0 s) B_mid volume :=
      (hF_slice_cd 0 s hs_sub).continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    have hint_rhs : IntegrableOn (fun x => C_bulk * F_cut 0 s x + cyl_ind x) B_mid volume :=
      (hint_F0.const_mul C_bulk).add hint_cyl_all.integrableOn
    have hle := setIntegral_mono_on hint_div hint_rhs measurableSet_closedBall (hdiv_pt s hs)
    rw [integral_add (hint_F0.const_mul C_bulk) hint_cyl_all.integrableOn,
      integral_const_mul, hcyl_int_eq] at hle
    exact hle
  intro s_star hs_star x_star ρ_star _ hball_one
  have hs_sub : s_star ∈ I_sub :=
    ⟨by linarith [hs_star.1, hδs_pos], by linarith [hs_star.2, hδs_pos]⟩
  have hRs_le_r0 : r_0 - 4 * (s_star - s_0) ≤ r_0 := by linarith only [hs0_le, hs_star.1]
  have hRs_pos : 0 < r_0 - 4 * (s_star - s_0) := by linarith only [hRb_pos, hs_star.2]
  have hgron := inhomog_linear_gronwall_Icc hab hCb_nn
    (mul_nonneg hCcyl_nn (sq_nonneg r_exc)) hE_nn hE_hasDeriv hE'_le hs_star
  rw [hE_init_zero, zero_add] at hgron
  have hsub_mid : Metric.closedBall x_star ρ_star ⊆ B_mid := by
    intro x hx
    obtain ⟨_, h2, _⟩ := hball_one x hx
    simp only [B_mid, Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 < r_mid ^ 2 := by
      rw [← rweNormSq3_eq_norm_sq]
      nlinarith only [hε_pos, h2, hRs_pos, hRs_le_r0, hr0_lt_cut, hcut_lt_mid]
    have hs := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr_mid_pos.le] at hs
    exact hs.le
  have hχ_one_on : ∀ x ∈ Metric.closedBall x_star ρ_star,
      F_cut 0 s_star x = J (mkSpacetimePt4 s_star x) 0 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hball_one x hx
    have hxA : x ∈ rweAnnOpen r_exc r_mid := by
      refine ⟨?_, ?_⟩
      · rw [rweNormSq3_eq_norm_sq]; nlinarith only [hrexc_pos, h1]
      · nlinarith only [hε_pos, h2, hRs_pos, hRs_le_r0, hr0_lt_cut, hcut_lt_mid]
    have hθ₁_1 : rweTheta1 (fun τ => r_0 - 4 * (τ - s_0)) ε s_star x = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hε_pos).mpr h2)
    have hθ₂_1 : rweTheta2 L α ε s_star x = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hε_pos).mpr h3)
    have hη_1 : rweEtaIn r_exc x = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [le_div_iff₀ (by positivity : 0 < 3 * r_exc ^ 2), rweNormSq3_eq_norm_sq]
      nlinarith only [hrexc_pos, h1]
    dsimp only [F_cut, rweFCut, rweChiRaw]
    simp [hxA, hθ₁_1, hθ₂_1, hη_1]
  have hint_F0 : IntegrableOn (F_cut 0 s_star) B_mid volume :=
    (hF_slice_cd 0 s_star hs_sub).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hle_sub : (∫ x in Metric.closedBall x_star ρ_star,
      J (mkSpacetimePt4 s_star x) 0) ≤ E_fn s_star := by
    have heq_int :
        (∫ x in Metric.closedBall x_star ρ_star, J (mkSpacetimePt4 s_star x) 0) =
        ∫ x in Metric.closedBall x_star ρ_star, F_cut 0 s_star x :=
      setIntegral_congr_fun measurableSet_closedBall fun x hx => (hχ_one_on x hx).symm
    rw [heq_int]
    exact setIntegral_mono_set hint_F0
      ((ae_restrict_iff' measurableSet_closedBall).mpr
        (Eventually.of_forall fun x _ => hF0_nn s_star hs_star x))
      (Eventually.of_forall hsub_mid)
  calc (∫ x in Metric.closedBall x_star ρ_star, J (mkSpacetimePt4 s_star x) 0)
      ≤ E_fn s_star := hle_sub
    _ ≤ Real.exp ((C_bulk + 1) * (s_b - s_a)) * (C_cyl * r_exc ^ 2) := hgron
    _ = Real.exp ((C_bulk + 1) * (s_b - s_a)) * C_cyl * r_exc ^ 2 := by ring


/-- **Master Smooth-Cutoff Outflow Grönwall Vanishing Theorem (`smooth_cutoff_outflow_current_zero`)**:
If a `C¹` 4-current `J` on `(s_a - δ_t, s_b + δ_t) × B(0, r_dom)` has:
1. nonnegative energy density `J⁰ ≥ 0` on `{0 < ‖x‖ < R(s), s - L(x) < α(s)}`,
2. vanishing initial energy density `J⁰(s_a, x) = 0` on `{0 < ‖x‖ < R(s_a), s_a - L(x) < α(s_a)}`,
3. linear divergence growth `∑_μ ∂_μ J^μ ≤ C_bulk * J⁰`,
4. future-outflow nonnegativity on the shrinking outer sphere (`8 R(s) J⁰ + 2 x · J⃗ ≥ 0`), and
5. thickened future-outflow nonnegativity `(1 - α'(s)) J⁰ - ∇L(x) · J⃗ ≥ 0` in a thin collar
   `-δ_Ψ(r_exc) ≤ s - L(x) - α(s) ≤ 0` on each excised annulus `r_exc ≤ ‖x‖ ≤ R(s)`,
then `J⁰(s_star, x_star) = 0` everywhere on
`{s_star ∈ [s_a, s_b], ‖x_star‖ < R(s_star), s_star - L(x_star) < α(s_star)}`
(including at the spatial origin `x_star = 0`). -/
private theorem smooth_cutoff_outflow_current_zero
    {s_0 s_a s_b δ_t r_0 r_dom C_bulk : ℝ}
    (hs0_le : s_0 ≤ s_a) (hab : s_a ≤ s_b) (hδ_t : 0 < δ_t)
    (hr0_pos : 0 < r_0) (hr0_lt : r_0 < r_dom)
    (hRb_pos : 0 < r_0 - 4 * (s_b - s_0)) (hCb_nn : 0 ≤ C_bulk)
    {L : Vec3 → ℝ} (hL_cont : ContinuousOn L (Metric.ball (0 : Vec3) r_dom))
    (hL_cd : ContDiffOn ℝ (⊤ : ℕ∞) L (Metric.ball (0 : Vec3) r_dom \ {0}))
    {α : ℝ → ℝ} (hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α (Ioo (s_a - δ_t) (s_b + δ_t)))
    {J : SpacetimePt4 → Fin 4 → ℝ}
    (hJ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun z => J z μ)
      {z : SpacetimePt4 | z 0 ∈ Ioo (s_a - δ_t) (s_b + δ_t) ∧
        spatialPart4 z ∈ Metric.ball (0 : Vec3) r_dom})
    (hJ0_nn : ∀ s ∈ Icc s_a s_b, ∀ x : Vec3,
      0 < ‖x‖ → ‖x‖ < r_0 - 4 * (s - s_0) → s - L x < α s →
        0 ≤ J (mkSpacetimePt4 s x) 0)
    (hJ_init : ∀ x : Vec3,
      0 < ‖x‖ → ‖x‖ < r_0 - 4 * (s_a - s_0) → s_a - L x < α s_a →
        J (mkSpacetimePt4 s_a x) 0 = 0)
    (hJ_div : ∀ s ∈ Icc s_a s_b, ∀ x : Vec3,
      0 < ‖x‖ → ‖x‖ < r_0 - 4 * (s - s_0) → s - L x < α s →
        (∑ μ : Fin 4, pderivE4 μ (fun w => J w μ) (mkSpacetimePt4 s x)) ≤
          C_bulk * J (mkSpacetimePt4 s x) 0)
    (hJ_out : ∀ s ∈ Icc s_a s_b, ∀ x : Vec3,
      0 < ‖x‖ → ‖x‖ < r_0 - 4 * (s - s_0) → s - L x < α s →
        0 ≤ 8 * (r_0 - 4 * (s - s_0)) * J (mkSpacetimePt4 s x) 0 +
          ∑ k : Fin 3, (2 * x k) * J (mkSpacetimePt4 s x) (spatialIdx4 k))
    (hJ_top_thick : ∀ r_exc : ℝ, 0 < r_exc → 2 * r_exc < r_0 - 4 * (s_b - s_0) →
      ∃ δ_Ψ : ℝ, 0 < δ_Ψ ∧
        ∀ s ∈ Icc s_a s_b, ∀ x : Vec3,
          r_exc ≤ ‖x‖ → ‖x‖ ≤ r_0 - 4 * (s - s_0) →
          -δ_Ψ ≤ s - L x - α s → s - L x - α s ≤ 0 →
            0 ≤ (1 - deriv α s) * J (mkSpacetimePt4 s x) 0 -
              ∑ k : Fin 3, pderiv3 k L x * J (mkSpacetimePt4 s x) (spatialIdx4 k)) :
    ∀ s_star ∈ Icc s_a s_b, ∀ x_star : Vec3,
      ‖x_star‖ < r_0 - 4 * (s_star - s_0) → s_star - L x_star < α s_star →
        J (mkSpacetimePt4 s_star x_star) 0 = 0 := by
  have hr_dom_pos : 0 < r_dom := lt_trans hr0_pos hr0_lt
  have hmk_cont : Continuous (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) := by
    have heq : (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) = fun q =>
        q.1 • basisE4 0 + ∑ j : Fin 3, (q.2 j) • basisE4 (spatialIdx4 j) := by
      funext q; ext ν; rw [mkSpacetimePt4_eq_basis_sum]
    rw [heq]
    exact (continuous_fst.smul continuous_const).add (continuous_finsetSum _ fun j _ =>
      (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).smul continuous_const))
  -- Uniform spatial current bound `M_J` on `[s_a, s_b] × closedBall 0 r_0`:
  let K_prod : Set (ℝ × Vec3) := Icc s_a s_b ×ˢ Metric.closedBall (0 : Vec3) r_0
  have hJ_prod_cont : ∀ μ : Fin 4, ContinuousOn
      (fun q : ℝ × Vec3 => J (mkSpacetimePt4 q.1 q.2) μ)
      (Icc s_a s_b ×ˢ Metric.ball (0 : Vec3) r_dom) := by
    intro μ
    exact (hJ_cd μ).continuousOn.comp hmk_cont.continuousOn fun q hq => by
      refine ⟨?_, ?_⟩
      · rw [mkSpacetimePt4_zero]; exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      · rw [spatialPart4_mkSpacetimePt4]; exact hq.2
  have hsum_cont : ContinuousOn
      (fun q : ℝ × Vec3 => ∑ k : Fin 3, |J (mkSpacetimePt4 q.1 q.2) (spatialIdx4 k)|) K_prod := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact ((hJ_prod_cont (spatialIdx4 k)).mono
      (Set.prod_mono Subset.rfl (Metric.closedBall_subset_ball hr0_lt))).abs
  obtain ⟨B_J, hBJ⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) r_0)).exists_bound_of_continuousOn hsum_cont
  let M_J : ℝ := max B_J 0
  have hMJ_nn : 0 ≤ M_J := le_max_right _ _
  have hJ_bd : ∀ s ∈ Icc s_a s_b, ∀ x ∈ Metric.closedBall (0 : Vec3) r_0, ∀ k : Fin 3,
      |J (mkSpacetimePt4 s x) (spatialIdx4 k)| ≤ M_J := by
    intro s hs x hx k
    have h1 : |J (mkSpacetimePt4 s x) (spatialIdx4 k)| ≤
        ∑ j : Fin 3, |J (mkSpacetimePt4 s x) (spatialIdx4 j)| :=
      Finset.single_le_sum (f := fun j : Fin 3 => |J (mkSpacetimePt4 s x) (spatialIdx4 j)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ j : Fin 3, |J (mkSpacetimePt4 s x) (spatialIdx4 j)| ≤ B_J :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBJ (s, x) ⟨hs, hx⟩)
    exact h1.trans (h2.trans (le_max_left _ _))
  obtain ⟨C_tot, hCtot_nn, hC_bound⟩ := smooth_cutoff_outflow_energy_bound
    hs0_le hab hδ_t hr0_pos hr0_lt hRb_pos hCb_nn hL_cd hα_cd hJ_cd
    hJ0_nn hJ_init hJ_div hJ_out hMJ_nn hJ_bd
  -- Step 1: `J⁰(s_star, x_star) = 0` for `x_star ≠ 0`.
  have h_off0 : ∀ s_star ∈ Icc s_a s_b, ∀ x_star : Vec3,
      0 < ‖x_star‖ → ‖x_star‖ < r_0 - 4 * (s_star - s_0) → s_star - L x_star < α s_star →
        J (mkSpacetimePt4 s_star x_star) 0 = 0 := by
    intro s_star hs_star x_star hx_pos hx_lt htop_lt
    let R_star : ℝ := r_0 - 4 * (s_star - s_0)
    have hR_star_pos : 0 < R_star := by dsimp only [R_star]; linarith [hRb_pos, hs_star.2]
    have hR_star_le_r0 : R_star ≤ r_0 := by dsimp only [R_star]; linarith [hs0_le, hs_star.1]
    have hx_dom : x_star ∈ Metric.ball (0 : Vec3) r_dom := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    have hJ0_slice_cont : ContinuousOn (fun x : Vec3 => J (mkSpacetimePt4 s_star x) 0)
        (Metric.ball (0 : Vec3) r_dom) :=
      (hJ_prod_cont 0).comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => ⟨hs_star, hx⟩)
    have hJ0_cat : ContinuousAt (fun x : Vec3 => J (mkSpacetimePt4 s_star x) 0) x_star :=
      hJ0_slice_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx_dom)
    have hL_cat : ContinuousAt L x_star :=
      hL_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx_dom)
    by_contra hne
    have hc₀_pos : 0 < J (mkSpacetimePt4 s_star x_star) 0 :=
      lt_of_le_of_ne (hJ0_nn s_star hs_star x_star hx_pos hx_lt htop_lt) (Ne.symm hne)
    let c₀ : ℝ := J (mkSpacetimePt4 s_star x_star) 0
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.continuousAt_iff.mp hJ0_cat (c₀ / 2) (half_pos hc₀_pos)
    let g₁ : ℝ := R_star ^ 2 - rweNormSq3 x_star
    have hg₁_pos : 0 < g₁ := by
      dsimp only [g₁]; rw [rweNormSq3_eq_norm_sq]; nlinarith [norm_nonneg x_star, hx_lt]
    have hg₁_cat : ContinuousAt (fun x : Vec3 => R_star ^ 2 - rweNormSq3 x) x_star :=
      (continuous_const.sub contDiff_rweNormSq3.continuous).continuousAt
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.continuousAt_iff.mp hg₁_cat (g₁ / 2) (half_pos hg₁_pos)
    let g₂ : ℝ := L x_star + α s_star - s_star
    have hg₂_pos : 0 < g₂ := by dsimp only [g₂]; linarith
    have hg₂_cat : ContinuousAt (fun x : Vec3 => L x + α s_star - s_star) x_star :=
      (hL_cat.add continuousAt_const).sub continuousAt_const
    obtain ⟨ρ₃, hρ₃_pos, hρ₃⟩ := Metric.continuousAt_iff.mp hg₂_cat (g₂ / 2) (half_pos hg₂_pos)
    have hrd_gap : 0 < r_dom - ‖x_star‖ := by linarith
    let ρ_star : ℝ :=
      (1 / 2) * min (‖x_star‖ / 2) (min (r_dom - ‖x_star‖) (min ρ₁ (min ρ₂ ρ₃)))
    have hρ_star_pos : 0 < ρ_star := by
      dsimp only [ρ_star]
      exact mul_pos (by norm_num)
        (lt_min (half_pos hx_pos) (lt_min hrd_gap (lt_min hρ₁_pos (lt_min hρ₂_pos hρ₃_pos))))
    have hm1 := min_le_left (‖x_star‖ / 2) (min (r_dom - ‖x_star‖) (min ρ₁ (min ρ₂ ρ₃)))
    have hm2_all := min_le_right (‖x_star‖ / 2) (min (r_dom - ‖x_star‖) (min ρ₁ (min ρ₂ ρ₃)))
    have hm_dom := le_trans hm2_all (min_le_left _ _)
    have hm123 := le_trans hm2_all (min_le_right _ _)
    have hm_ρ1 := le_trans hm123 (min_le_left _ _)
    have hm23 := le_trans hm123 (min_le_right _ _)
    have hm_ρ2 := le_trans hm23 (min_le_left _ _)
    have hm_ρ3 := le_trans hm23 (min_le_right _ _)
    have hsub_dom : Metric.closedBall x_star ρ_star ⊆ Metric.ball (0 : Vec3) r_dom := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖x‖ ≤ ‖x_star‖ + ‖x - x_star‖ := by
        calc ‖x‖ = ‖x_star + (x - x_star)‖ := by congr 1; abel
          _ ≤ ‖x_star‖ + ‖x - x_star‖ := norm_add_le _ _
      dsimp only [ρ_star] at hx; linarith
    have hball_props : ∀ x ∈ Metric.closedBall x_star ρ_star,
        ‖x_star‖ / 2 ≤ ‖x‖ ∧
        g₁ / 2 ≤ R_star ^ 2 - rweNormSq3 x ∧
        g₂ / 2 ≤ L x + α s_star - s_star ∧
        c₀ / 2 ≤ J (mkSpacetimePt4 s_star x) 0 := by
      intro x hx
      rw [Metric.mem_closedBall] at hx
      have hd1 : dist x x_star < ρ₁ := by dsimp only [ρ_star] at hx; linarith
      have hd2 : dist x x_star < ρ₂ := by dsimp only [ρ_star] at hx; linarith
      have hd3 : dist x x_star < ρ₃ := by dsimp only [ρ_star] at hx; linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · have htri : ‖x_star‖ ≤ ‖x‖ + ‖x - x_star‖ := by
          calc ‖x_star‖ = ‖x + (x_star - x)‖ := by congr 1; abel
            _ ≤ ‖x‖ + ‖x_star - x‖ := norm_add_le _ _
            _ = ‖x‖ + ‖x - x_star‖ := by rw [norm_sub_rev]
        rw [dist_eq_norm] at hx; dsimp only [ρ_star] at hx; linarith
      · have h := abs_lt.mp (by simpa [Real.dist_eq] using hρ₂ hd2)
        dsimp only [g₁] at h ⊢; linarith
      · have h := abs_lt.mp (by simpa [Real.dist_eq] using hρ₃ hd3)
        dsimp only [g₂] at h ⊢; linarith
      · have h := abs_lt.mp (by simpa [Real.dist_eq] using hρ₁ hd1)
        dsimp only [c₀] at h ⊢; linarith
    let B_star : Set Vec3 := Metric.closedBall x_star ρ_star
    let I_star : ℝ := ∫ x in B_star, J (mkSpacetimePt4 s_star x) 0
    have hB_fin : volume B_star ≠ ⊤ := (isCompact_closedBall x_star ρ_star).measure_lt_top.ne
    have hB_pos : 0 < (volume B_star).toReal := by
      have hmp : 0 < volume (Metric.ball x_star ρ_star) :=
        Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hρ_star_pos)
      exact ENNReal.toReal_pos (pos_iff_ne_zero.mp (lt_of_lt_of_le hmp
        (measure_mono Metric.ball_subset_closedBall))) hB_fin
    have hint_J : IntegrableOn (fun x : Vec3 => J (mkSpacetimePt4 s_star x) 0) B_star volume :=
      (hJ0_slice_cont.mono hsub_dom).integrableOn_compact (isCompact_closedBall x_star ρ_star)
    have hint_c : IntegrableOn (fun _ : Vec3 => c₀ / 2) B_star volume :=
      integrableOn_const hB_fin
    have hI_star_pos : 0 < I_star := by
      have hle := setIntegral_mono_on hint_c hint_J measurableSet_closedBall
        fun x hx => (hball_props x hx).2.2.2
      rw [setIntegral_const, smul_eq_mul] at hle
      exact lt_of_lt_of_le (mul_pos hB_pos (half_pos hc₀_pos)) hle
    let q_rad : ℝ := Real.sqrt (I_star / (C_tot + 1))
    have hq_pos : 0 < q_rad := Real.sqrt_pos.mpr (div_pos hI_star_pos (by linarith))
    let r_exc : ℝ :=
      (1 / 4) * min (r_0 - 4 * (s_b - s_0)) (min (‖x_star‖ / 2) q_rad)
    have hrexc_pos : 0 < r_exc :=
      mul_pos (by norm_num) (lt_min hRb_pos (lt_min (half_pos hx_pos) hq_pos))
    have hrm1 := min_le_left (r_0 - 4 * (s_b - s_0)) (min (‖x_star‖ / 2) q_rad)
    have hrm23 := min_le_right (r_0 - 4 * (s_b - s_0)) (min (‖x_star‖ / 2) q_rad)
    have hrm2 := le_trans hrm23 (min_le_left _ _)
    have hrm3 := le_trans hrm23 (min_le_right _ _)
    have hrexc_lt : 2 * r_exc < r_0 - 4 * (s_b - s_0) := by
      have : r_exc ≤ (1 / 4) * (r_0 - 4 * (s_b - s_0)) :=
        mul_le_mul_of_nonneg_left hrm1 (by norm_num)
      linarith only [this, hRb_pos]
    obtain ⟨δ_Ψ, hδΨ_pos, htop⟩ := hJ_top_thick r_exc hrexc_pos hrexc_lt
    let ε : ℝ := (1 / 2) * min δ_Ψ (min (g₁ / 2) (g₂ / 2))
    have hε_pos : 0 < ε :=
      mul_pos (by norm_num) (lt_min hδΨ_pos (lt_min (half_pos hg₁_pos) (half_pos hg₂_pos)))
    have hem1 := min_le_left δ_Ψ (min (g₁ / 2) (g₂ / 2))
    have hem23 := min_le_right δ_Ψ (min (g₁ / 2) (g₂ / 2))
    have hem2 := le_trans hem23 (min_le_left _ _)
    have hem3 := le_trans hem23 (min_le_right _ _)
    have hε_lt_Ψ : ε < δ_Ψ := by
      have : ε ≤ (1 / 2) * δ_Ψ := mul_le_mul_of_nonneg_left hem1 (by norm_num)
      linarith only [this, hδΨ_pos]
    have hrexc_le_x : 2 * r_exc ≤ ‖x_star‖ / 2 := by
      have : r_exc ≤ (1 / 4) * (‖x_star‖ / 2) := mul_le_mul_of_nonneg_left hrm2 (by norm_num)
      linarith only [this, hx_pos]
    have hε_le_g1 : ε ≤ g₁ / 2 := by
      have : ε ≤ (1 / 2) * (g₁ / 2) := mul_le_mul_of_nonneg_left hem2 (by norm_num)
      linarith only [this, hg₁_pos]
    have hε_le_g2 : ε ≤ g₂ / 2 := by
      have : ε ≤ (1 / 2) * (g₂ / 2) := mul_le_mul_of_nonneg_left hem3 (by norm_num)
      linarith only [this, hg₂_pos]
    have hbound := hC_bound hrexc_pos hrexc_lt hε_pos hε_lt_Ψ htop
      s_star hs_star x_star ρ_star hρ_star_pos fun x hx => by
        obtain ⟨hb1, hb2, hb3, _⟩ := hball_props x hx
        exact ⟨le_trans hrexc_le_x hb1,
               le_trans hε_le_g1 hb2,
               le_trans hε_le_g2 hb3⟩
    have hrexc_lt_q : r_exc < q_rad := by
      have : r_exc ≤ (1 / 4) * q_rad := mul_le_mul_of_nonneg_left hrm3 (by norm_num)
      linarith only [this, hq_pos]
    have hsq_lt : r_exc ^ 2 < I_star / (C_tot + 1) := by
      have h1 : r_exc ^ 2 < q_rad ^ 2 := by nlinarith only [hrexc_pos, hrexc_lt_q]
      rwa [Real.sq_sqrt (div_nonneg hI_star_pos.le (by linarith only [hCtot_nn]))] at h1
    have hlt_I : C_tot * r_exc ^ 2 < I_star := by
      have h1 : (C_tot + 1) * r_exc ^ 2 < I_star :=
        (lt_div_iff₀' (by linarith only [hCtot_nn])).mp hsq_lt
      have hnn : 0 ≤ r_exc ^ 2 := sq_nonneg r_exc
      linarith only [h1, hnn]
    linarith only [hlt_I, hbound]
  -- Step 2: conclude for arbitrary `x_star` (extending to `x_star = 0` by continuity).
  intro s_star hs_star x_star hx_lt htop_lt
  by_cases hx0 : x_star = 0
  · subst hx0
    let R_star : ℝ := r_0 - 4 * (s_star - s_0)
    have hR_star_pos : 0 < R_star := by dsimp only [R_star]; linarith [hRb_pos, hs_star.2]
    have h0_dom : (0 : Vec3) ∈ Metric.ball (0 : Vec3) r_dom := by
      simp [hr_dom_pos]
    have hJ0_cat : ContinuousAt (fun x : Vec3 => J (mkSpacetimePt4 s_star x) 0) 0 :=
      ((hJ_prod_cont 0).comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => ⟨hs_star, hx⟩)).continuousAt (Metric.isOpen_ball.mem_nhds h0_dom)
    have hg₀_cat : ContinuousAt (fun x : Vec3 => L x + α s_star - s_star) 0 :=
      ((hL_cont.continuousAt (Metric.isOpen_ball.mem_nhds h0_dom)).add
        continuousAt_const).sub continuousAt_const
    by_contra hne
    let d₀ : ℝ := |J (mkSpacetimePt4 s_star 0) 0|
    have hd₀_pos : 0 < d₀ := abs_pos.mpr hne
    let g₀ : ℝ := L 0 + α s_star - s_star
    have hg₀_pos : 0 < g₀ := by dsimp only [g₀]; linarith
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hg₀_cat (g₀ / 2) (half_pos hg₀_pos)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hJ0_cat (d₀ / 2) (half_pos hd₀_pos)
    let r_p : ℝ := (1 / 2) * min R_star (min δ₀ δ₁)
    have hrp_pos : 0 < r_p :=
      mul_pos (by norm_num) (lt_min hR_star_pos (lt_min hδ₀_pos hδ₁_pos))
    have hpm1 := min_le_left R_star (min δ₀ δ₁)
    have hpm23 := min_le_right R_star (min δ₀ δ₁)
    have hpm2 := le_trans hpm23 (min_le_left _ _)
    have hpm3 := le_trans hpm23 (min_le_right _ _)
    let x_p : Vec3 := r_p • basisVec3 0
    have hxp_norm : ‖x_p‖ = r_p := by
      dsimp only [x_p]
      rw [norm_smul, Real.norm_of_nonneg hrp_pos.le,
        show ‖basisVec3 0‖ = 1 by simp [basisVec3], mul_one]
    have hxp_pos : 0 < ‖x_p‖ := by linarith
    have hxp_lt : ‖x_p‖ < R_star := by dsimp only [r_p] at hxp_norm; linarith
    have hxp_d0 : dist x_p 0 < δ₀ := by
      rw [dist_zero_right, hxp_norm]; dsimp only [r_p]; linarith
    have hxp_d1 : dist x_p 0 < δ₁ := by
      rw [dist_zero_right, hxp_norm]; dsimp only [r_p]; linarith
    have hxp_top : s_star - L x_p < α s_star := by
      have h := abs_lt.mp (by simpa [Real.dist_eq] using hδ₀ hxp_d0)
      dsimp only [g₀] at h; linarith
    have hJ_xp_zero : J (mkSpacetimePt4 s_star x_p) 0 = 0 :=
      h_off0 s_star hs_star x_p hxp_pos hxp_lt hxp_top
    have hd_lt : |J (mkSpacetimePt4 s_star x_p) 0 - J (mkSpacetimePt4 s_star 0) 0| < d₀ / 2 := by
      simpa [Real.dist_eq] using hδ₁ hxp_d1
    rw [hJ_xp_zero, zero_sub, abs_neg] at hd_lt
    dsimp only [d₀] at hd_lt
    linarith
  · exact h_off0 s_star hs_star x_star (norm_pos_iff.mpr hx0) hx_lt htop_lt

/-! ### 2. Old-Subgraph Metric Identification (`g = D.g_bar` below `u = D.L_trans x`) -/

/-- Compactness collar lemma: if `Ψ` and `F` are continuous on a compact set `K` and `F < 0` on
`{p ∈ K | Ψ p = 0}`, then there exists `δ_Ψ > 0` such that `F p ≤ 0` on
`{p ∈ K | -δ_Ψ ≤ Ψ p ≤ 0}`. -/
private lemma exists_thick_collar_of_neg_on_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K)
    {Ψ F : X → ℝ} (hΨ : ContinuousOn Ψ K) (hF : ContinuousOn F K)
    (h0 : ∀ p ∈ K, Ψ p = 0 → F p < 0) :
    ∃ δ_Ψ : ℝ, 0 < δ_Ψ ∧
      ∀ p ∈ K, -δ_Ψ ≤ Ψ p → Ψ p ≤ 0 → F p ≤ 0 := by
  by_cases hne : K.Nonempty
  · let G : X → ℝ := fun p => max (- F p) |Ψ p|
    have hG_cont : ContinuousOn G K := hF.neg.sup hΨ.abs
    have hG_pos : ∀ p ∈ K, 0 < G p := by
      intro p hp
      by_cases h : Ψ p = 0
      · exact lt_of_lt_of_le (neg_pos.mpr (h0 p hp h)) (le_max_left _ _)
      · exact lt_of_lt_of_le (abs_pos.mpr h) (le_max_right _ _)
    obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hG_cont
    have hc_pos : 0 < G p₀ := hG_pos p₀ hp₀
    refine ⟨G p₀ / 2, half_pos hc_pos, fun p hp hlo hhi => ?_⟩
    have habs : |Ψ p| ≤ G p₀ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hlt : |Ψ p| < G p₀ := by linarith
    have hle : G p₀ ≤ max (- F p) |Ψ p| := hmin hp
    rcases le_max_iff.mp hle with h1 | h2
    · linarith
    · linarith
  · exact ⟨1, zero_lt_one, fun p hp _ _ => False.elim (hne ⟨p, hp⟩)⟩

/-- Explicit block-diagonal inverse of any nonsingular `4 × 4` synchronous matrix `G`
(`G 0 0 = -1`, `G 0 (i+1) = G (i+1) 0 = 0`). -/
lemma sync_matrix4_inv_eq {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hdet : IsUnit G.det) (h00 : G 0 0 = -1)
    (h0i : ∀ i : Fin 3, G 0 (spatialIdx4 i) = 0 ∧ G (spatialIdx4 i) 0 = 0) :
    let H : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => G (spatialIdx4 i) (spatialIdx4 j)
    IsUnit H.det ∧ G⁻¹ = mkSyncMetric4 (fun _ => H⁻¹) 0 := by
  intro H
  have s0 : (1 : Fin 4) = spatialIdx4 0 := rfl
  have s1 : (2 : Fin 4) = spatialIdx4 1 := rfl
  have s2 : (3 : Fin 4) = spatialIdx4 2 := rfl
  have hdet_eq : G.det = - H.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four,
      h00, s0, s1, s2, (h0i 0).1, (h0i 1).1, (h0i 2).1]
    have hsub : G.submatrix Fin.succ (0 : Fin 4).succAbove = H := by
      ext i j
      have hi : Fin.succ i = spatialIdx4 i := by fin_cases i <;> rfl
      have hj : (0 : Fin 4).succAbove j = spatialIdx4 j := by fin_cases j <;> rfl
      change G (Fin.succ i) ((0 : Fin 4).succAbove j) = G (spatialIdx4 i) (spatialIdx4 j)
      rw [hi, hj]
    rw [hsub]; norm_num
  have hH_unit : IsUnit H.det :=
    isUnit_iff_ne_zero.mpr fun h0 => hdet.ne_zero (by rw [hdet_eq, h0, neg_zero])
  refine ⟨hH_unit, ?_⟩
  let M_cand : Matrix (Fin 4) (Fin 4) ℝ := mkSyncMetric4 (fun _ => H⁻¹) 0
  have hH_mul := Matrix.mul_nonsing_inv H hH_unit
  have hmul : G * M_cand = 1 := by
    ext μ ν
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
    by_cases hμ : μ = 0
    · subst hμ
      rw [h00, s0, s1, s2, (h0i 0).1, (h0i 1).1, (h0i 2).1]
      fin_cases ν <;> simp [M_cand, mkSyncMetric4]
    · let i : Fin 3 := ⟨μ.val - 1, by omega⟩
      have hμi : μ = spatialIdx4 i := by ext; dsimp [i, spatialIdx4]; omega
      rw [hμi, (h0i i).2]
      by_cases hν : ν = 0
      · subst hν
        simp [M_cand, mkSyncMetric4]
      · let j : Fin 3 := ⟨ν.val - 1, by omega⟩
        have hνj : ν = spatialIdx4 j := by ext; dsimp [j, spatialIdx4]; omega
        rw [hνj, s0, s1, s2]
        have hij : (∑ k : Fin 3, G (spatialIdx4 i) (spatialIdx4 k) * H⁻¹ k j) =
            if i = j then 1 else 0 := by
          simpa [H, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hH_mul i) j
        simp only [Fin.sum_univ_three] at hij
        simp only [M_cand, mkSyncMetric4_spatial_spatial, spatialIdx4_injective.eq_iff]
        linarith only [hij]
  calc G⁻¹ = G⁻¹ * 1 := (Matrix.mul_one G⁻¹).symm
    _ = G⁻¹ * (G * M_cand) := by rw [hmul]
    _ = (G⁻¹ * G) * M_cand := (Matrix.mul_assoc G⁻¹ G M_cand).symm
    _ = 1 * M_cand := by rw [Matrix.nonsing_inv_mul G hdet]
    _ = M_cand := Matrix.one_mul M_cand

/-- Inverse of `D.g_bar z` in synchronous block-diagonal form, and strict `(D.g_bar)⁻¹`-timelikeness
of the stopping-time conormal `ξ_old(x) = (1, -∇ D.L_trans(x))` for every `x ∈ B(0, D.r_x) \ {0}`. -/
lemma g_bar_spacelike_conormal_neg {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A) :
    (∀ z : SpacetimePt4,
      (D.g_bar z)⁻¹ = mkSyncMetric4 (fun w => (admSpatialBlock4 D.g_bar w)⁻¹) z) ∧
    (∀ x ∈ Metric.ball (0 : Vec3) D.r_x \ {0},
      let ξ_old : Fin 4 → ℝ := fun μ =>
        if _ : μ = 0 then 1 else - pderiv3 ⟨μ.val - 1, by omega⟩ D.L_trans x
      (∀ z : SpacetimePt4, (((D.g_bar z)⁻¹).mulVec ξ_old) 0 = -1) ∧
      dotProduct ξ_old
        (((D.g_bar (mkSpacetimePt4 (D.L_trans x) x))⁻¹).mulVec ξ_old) < 0) := by
  have hinv_sync : ∀ z : SpacetimePt4,
      (D.g_bar z)⁻¹ = mkSyncMetric4 (fun w => (admSpatialBlock4 D.g_bar w)⁻¹) z := by
    intro z
    have hdet : IsUnit (D.g_bar z).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (D.hg_bar_lorentz.det_neg z trivial))
    obtain ⟨h00, h0i⟩ := D.hg_bar_sync z
    have h := (sync_matrix4_inv_eq hdet h00 h0i).2
    simpa [admSpatialBlock4, mkSyncMetric4] using h
  refine ⟨hinv_sync, fun x hx => ?_⟩
  intro ξ_old
  have h0_comp : ∀ z : SpacetimePt4, (((D.g_bar z)⁻¹).mulVec ξ_old) 0 = -1 := by
    intro z
    rw [hinv_sync z]
    change ∑ ν : Fin 4, mkSyncMetric4 (fun w => (admSpatialBlock4 D.g_bar w)⁻¹) z 0 ν * ξ_old ν = -1
    simp [Fin.sum_univ_four, mkSyncMetric4, ξ_old]
  refine ⟨h0_comp, ?_⟩
  let z_L : SpacetimePt4 := mkSpacetimePt4 (D.L_trans x) x
  let H : Matrix (Fin 3) (Fin 3) ℝ := admSpatialBlock4 D.g_bar z_L
  let g_L : Fin 3 → ℝ := fun k => pderiv3 k D.L_trans x
  have hdet_zL : IsUnit (D.g_bar z_L).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (D.hg_bar_lorentz.det_neg z_L trivial))
  have hH_unit : IsUnit H.det :=
    (sync_matrix4_inv_eq hdet_zL (D.hg_bar_sync z_L).1 (D.hg_bar_sync z_L).2).1
  have hH_sym : H.IsSymm := by
    ext i j
    exact (D.hg_bar_lorentz.symm z_L trivial).apply (spatialIdx4 i) (spatialIdx4 j)
  have hHinv_sym : H⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hH_sym.eq]
  have hquad_eq :
      dotProduct ξ_old (((D.g_bar z_L)⁻¹).mulVec ξ_old) =
        -1 + dotProduct g_L (H⁻¹.mulVec g_L) := by
    rw [hinv_sync z_L]
    have hξ0 : ξ_old 0 = 1 := rfl
    have hξs : ∀ i : Fin 3, ξ_old (spatialIdx4 i) = - g_L i := by
      intro i
      dsimp only [ξ_old, g_L]
      have hne : spatialIdx4 i ≠ 0 := spatialIdx4_ne_zero i
      simp only [hne, ↓reduceDIte]
      rfl
    dsimp only [dotProduct, Matrix.mulVec]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three]
    have s0 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have s1 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have s2 : (3 : Fin 4) = spatialIdx4 2 := rfl
    rw [s0, s1, s2, hξ0, hξs 0, hξs 1, hξs 2]
    simp only [mkSyncMetric4_zero_zero, mkSyncMetric4_zero_spatial,
      mkSyncMetric4_spatial_zero, mkSyncMetric4_spatial_spatial, H]
    ring
  rw [hquad_eq]
  by_cases hg0 : g_L = 0
  · have hq0 : dotProduct g_L (H⁻¹.mulVec g_L) = 0 := by rw [hg0]; simp
    linarith
  · let w : Fin 3 → ℝ := H⁻¹.mulVec g_L
    let v : Vec3 := ∑ k : Fin 3, (w k) • basisVec3 k
    have hv_apply : ∀ i : Fin 3, v i = w i := by
      intro i
      dsimp only [v]
      simp only [Fin.sum_univ_three]
      fin_cases i <;> simp [basisVec3, EuclideanSpace.single]
    have hHw : H.mulVec w = g_L := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH_unit, Matrix.one_mulVec]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hw0 : w = 0 := funext fun i => by rw [← hv_apply i, hv0]; rfl
      apply hg0
      rw [← hHw, hw0, Matrix.mulVec_zero]
    have hfd_eq : fderiv ℝ D.L_trans x v = dotProduct g_L (H⁻¹.mulVec g_L) := by
      have h1 : fderiv ℝ D.L_trans x v = ∑ k : Fin 3, w k * g_L k := by
        dsimp only [v, g_L, pderiv3]
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
      rw [h1]
      dsimp only [w, dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_three,
        hHinv_sym.apply 0 1, hHinv_sym.apply 0 2, hHinv_sym.apply 1 2]
      ring
    have hrhs_eq :
        dotProduct (fun i => v i) (H.mulVec (fun i => v i)) =
          dotProduct g_L (H⁻¹.mulVec g_L) := by
      have hfun : (fun i => v i) = w := funext hv_apply
      rw [hfun, hHw]
      dsimp only [w, dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_three,
        hHinv_sym.apply 0 1, hHinv_sym.apply 0 2, hHinv_sym.apply 1 2]
      ring
    have hsp := D.hL_off_tip_spacelike x hx v hv_ne
    change (fderiv ℝ D.L_trans x v) ^ 2 <
      dotProduct (fun i => v i) (H.mulVec (fun i => v i)) at hsp
    rw [hfd_eq, hrhs_eq] at hsp
    nlinarith [sq_nonneg (dotProduct g_L (H⁻¹.mulVec g_L)), hsp]

/-- Normed tuple representation of `(G, G_inv, dG, P_val, dP_val)` for global `NormedSpace ℝ`
mean-value Lipschitz bounds on `reducedRicciSymLower4`. -/
private abbrev JetTuple4 : Type :=
  (Fin 4 → Fin 4 → ℝ) ×
  (Fin 4 → Fin 4 → ℝ) ×
  (Fin 4 → Fin 4 → Fin 4 → ℝ) ×
  (Fin 4 → ℝ) ×
  (Fin 4 → Fin 4 → ℝ)

private def rweSymLowerTuple (α β : Fin 4) (q : JetTuple4) : ℝ :=
  reducedRicciSymLower4
    (Matrix.of q.1) (Matrix.of q.2.1) (fun c => Matrix.of (q.2.2.1 c))
    q.2.2.2.1 q.2.2.2.2 α β

private lemma jetTuple4_norm_le {q : JetTuple4} {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ a b : Fin 4, |q.1 a b| ≤ M)
    (h2 : ∀ a b : Fin 4, |q.2.1 a b| ≤ M)
    (h3 : ∀ c a b : Fin 4, |q.2.2.1 c a b| ≤ M)
    (h4 : ∀ lam : Fin 4, |q.2.2.2.1 lam| ≤ M)
    (h5 : ∀ c lam : Fin 4, |q.2.2.2.2 c lam| ≤ M) :
    ‖q‖ ≤ M := by
  have n1 : ‖q.1‖ ≤ M :=
    (pi_norm_le_iff_of_nonneg hM).mpr fun a =>
      (pi_norm_le_iff_of_nonneg hM).mpr fun b => by simpa [Real.norm_eq_abs] using h1 a b
  have n2 : ‖q.2.1‖ ≤ M :=
    (pi_norm_le_iff_of_nonneg hM).mpr fun a =>
      (pi_norm_le_iff_of_nonneg hM).mpr fun b => by simpa [Real.norm_eq_abs] using h2 a b
  have n3 : ‖q.2.2.1‖ ≤ M :=
    (pi_norm_le_iff_of_nonneg hM).mpr fun c =>
      (pi_norm_le_iff_of_nonneg hM).mpr fun a =>
        (pi_norm_le_iff_of_nonneg hM).mpr fun b => by simpa [Real.norm_eq_abs] using h3 c a b
  have n4 : ‖q.2.2.2.1‖ ≤ M :=
    (pi_norm_le_iff_of_nonneg hM).mpr fun lam => by simpa [Real.norm_eq_abs] using h4 lam
  have n5 : ‖q.2.2.2.2‖ ≤ M :=
    (pi_norm_le_iff_of_nonneg hM).mpr fun c =>
      (pi_norm_le_iff_of_nonneg hM).mpr fun lam => by simpa [Real.norm_eq_abs] using h5 c lam
  rw [Prod.norm_def]
  refine max_le n1 ?_
  rw [Prod.norm_def]
  refine max_le n2 ?_
  rw [Prod.norm_def]
  refine max_le n3 ?_
  rw [Prod.norm_def]
  exact max_le n4 n5

private lemma fin4_sum2_entry_le {f : Fin 4 → Fin 4 → ℝ}
    (hf : ∀ a b : Fin 4, 0 ≤ f a b) (a b : Fin 4) :
    f a b ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, f a' b' :=
  le_trans
    (Finset.single_le_sum (f := fun b' => f a b') (fun b' _ => hf a b') (Finset.mem_univ b))
    (Finset.single_le_sum (f := fun a' => ∑ b' : Fin 4, f a' b')
      (fun a' _ => Finset.sum_nonneg fun b' _ => hf a' b') (Finset.mem_univ a))

private lemma fin4_sum3_entry_le {f : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hf : ∀ c a b : Fin 4, 0 ≤ f c a b) (c a b : Fin 4) :
    f c a b ≤ ∑ c' : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4, f c' a' b' :=
  le_trans (fin4_sum2_entry_le (hf c) a b)
    (Finset.single_le_sum (f := fun c' => ∑ a' : Fin 4, ∑ b' : Fin 4, f c' a' b')
      (fun c' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => hf c' a' b')
      (Finset.mem_univ c))

private lemma contDiff_rweSymLowerTuple (α β : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (rweSymLowerTuple α β) := by
  have hq1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.1) := contDiff_fst
  have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.2) := contDiff_snd
  have hq21 : ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.2.1) := hp2.fst
  have hp3 : ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.2.2) := hp2.snd
  have hq31 : ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.2.2.1) := hp3.fst
  have hp4 : ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.2.2.2) := hp3.snd
  have hq41 : ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.2.2.2.1) := hp4.fst
  have hq52 : ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.2.2.2.2) := hp4.snd
  have h1 : ∀ a b : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.1 a b) :=
    fun a b => contDiff_pi.mp (contDiff_pi.mp hq1 a) b
  have h2 : ∀ a b : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.2.1 a b) :=
    fun a b => contDiff_pi.mp (contDiff_pi.mp hq21 a) b
  have h3 : ∀ c a b : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.2.2.1 c a b) :=
    fun c a b => contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hq31 c) a) b
  have h4 : ∀ lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.2.2.2.1 lam) :=
    fun lam => contDiff_pi.mp hq41 lam
  have h5 : ∀ c lam : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 => q.2.2.2.2 c lam) :=
    fun c lam => contDiff_pi.mp (contDiff_pi.mp hq52 c) lam
  have hInvD : ∀ c ρ σ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 =>
      algInvDeriv4 (Matrix.of q.2.1) (fun c' => Matrix.of (q.2.2.1 c')) c ρ σ) :=
    fun c ρ σ => (ContDiff.sum fun τ _ => ContDiff.sum fun κ _ =>
      ((h2 ρ τ).mul (h3 c τ κ)).mul (h2 κ σ)).neg
  have hChr : ∀ ρ a b : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 =>
      algChristoffel4 (Matrix.of q.2.1) (fun c' => Matrix.of (q.2.2.1 c')) ρ a b) :=
    fun ρ a b => contDiff_const.mul (ContDiff.sum fun σ _ =>
      (h2 ρ σ).mul (((h3 a b σ).add (h3 b a σ)).sub (h3 σ a b)))
  have hChrD1 : ∀ c ρ a b : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 =>
      algChristoffelDeriv1 (Matrix.of q.2.1) (fun c' => Matrix.of (q.2.2.1 c')) c ρ a b) :=
    fun c ρ a b => contDiff_const.mul (ContDiff.sum fun σ _ =>
      (hInvD c ρ σ).mul (((h3 a b σ).add (h3 b a σ)).sub (h3 σ a b)))
  have hCov : ∀ ρ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 =>
      algGaugeCovec4 (Matrix.of q.1) (Matrix.of q.2.1)
        (fun c' => Matrix.of (q.2.2.1 c')) q.2.2.2.1 ρ) :=
    fun ρ => (contDiff_const.mul (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      (h2 a b).mul (((h3 a b ρ).add (h3 b a ρ)).sub (h3 ρ a b)))).sub
      (ContDiff.sum fun lam _ => (h1 ρ lam).mul (h4 lam))
  have hCovD1 : ∀ μ ν : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 =>
      algGaugeCovecDeriv1 (Matrix.of q.1) (Matrix.of q.2.1)
        (fun c' => Matrix.of (q.2.2.1 c')) q.2.2.2.1 q.2.2.2.2 μ ν) :=
    fun μ ν => (contDiff_const.mul (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      (hInvD μ a b).mul (((h3 a b ν).add (h3 b a ν)).sub (h3 ν a b)))).sub
      (ContDiff.sum fun lam _ => ((h3 μ ν lam).mul (h4 lam)).add ((h1 ν lam).mul (h5 μ lam)))
  have hRaw : ∀ a b : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q : JetTuple4 =>
      reducedRicciRawLower4 (Matrix.of q.1) (Matrix.of q.2.1)
        (fun c' => Matrix.of (q.2.2.1 c')) q.2.2.2.1 q.2.2.2.2 a b) :=
    fun a b =>
      (((ContDiff.sum fun μ _ => (hChrD1 μ μ b a).sub (hChrD1 b μ μ a)).add
        (ContDiff.sum fun μ _ => ContDiff.sum fun κ _ =>
          ((hChr μ μ κ).mul (hChr κ b a)).sub ((hChr μ b κ).mul (hChr κ μ a)))).sub
        (contDiff_const.mul ((hCovD1 a b).add (hCovD1 b a)))).add
      (contDiff_const.mul (ContDiff.sum fun ρ _ => ((hChr ρ a b).add (hChr ρ b a)).mul (hCov ρ)))
  unfold rweSymLowerTuple reducedRicciSymLower4
  exact contDiff_const.mul ((hRaw α β).add (hRaw β α))

private lemma rweSymLowerTuple_lipschitz_on_closedBall (R_jet : ℝ) :
    ∃ L_Q : ℝ, 0 ≤ L_Q ∧
      ∀ α β : Fin 4,
      ∀ q₁ ∈ Metric.closedBall (0 : JetTuple4) R_jet,
      ∀ q₂ ∈ Metric.closedBall (0 : JetTuple4) R_jet,
        |rweSymLowerTuple α β q₁ - rweSymLowerTuple α β q₂| ≤ L_Q * ‖q₁ - q₂‖ := by
  let B_jet : Set JetTuple4 := Metric.closedBall (0 : JetTuple4) R_jet
  have hcomp : IsCompact B_jet := isCompact_closedBall (0 : JetTuple4) R_jet
  have hfd_cont : ContinuousOn
      (fun q : JetTuple4 => ∑ α : Fin 4, ∑ β : Fin 4, ‖fderiv ℝ (rweSymLowerTuple α β) q‖)
      B_jet :=
    continuousOn_finsetSum _ fun α _ => continuousOn_finsetSum _ fun β _ =>
      ((contDiff_rweSymLowerTuple α β).continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨B_f, hBf⟩ := hcomp.exists_bound_of_continuousOn hfd_cont
  let L_Q : ℝ := max B_f 0
  have hLQ_nn : 0 ≤ L_Q := le_max_right _ _
  refine ⟨L_Q, hLQ_nn, fun α β q₁ hq₁ q₂ hq₂ => ?_⟩
  have hfd_le : ∀ q ∈ B_jet, ‖fderiv ℝ (rweSymLowerTuple α β) q‖ ≤ L_Q := by
    intro q hq
    have h1 : ‖fderiv ℝ (rweSymLowerTuple α β) q‖ ≤
        ∑ a : Fin 4, ∑ b : Fin 4, ‖fderiv ℝ (rweSymLowerTuple a b) q‖ :=
      fin4_sum2_entry_le (fun a b => norm_nonneg (fderiv ℝ (rweSymLowerTuple a b) q)) α β
    have h2 : ∑ a : Fin 4, ∑ b : Fin 4, ‖fderiv ℝ (rweSymLowerTuple a b) q‖ ≤ B_f :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBf q hq)
    exact h1.trans (h2.trans (le_max_left _ _))
  simpa [Real.norm_eq_abs] using
    (convex_closedBall (0 : JetTuple4) R_jet).norm_image_sub_le_of_norm_fderiv_le
      (fun q _ => (contDiff_rweSymLowerTuple α β).differentiable (by simp) q)
      hfd_le hq₂ hq₁

private lemma jetVec5_component_le_sqrt_waveFamilyJetSq {ι : Type*} [Fintype ι]
    (u : ι → SpacetimePt4 → ℝ) (a : ι) (z : SpacetimePt4) :
    |u a z| ≤ Real.sqrt (waveFamilyJetSq u z) ∧
    ∀ c : Fin 4, |pderivE4 c (u a) z| ≤ Real.sqrt (waveFamilyJetSq u z) := by
  have hslot : ∀ idx : Fin 5, |jetVec5 (u a) z idx| ≤ Real.sqrt (waveFamilyJetSq u z) := by
    intro idx
    have hsq : (jetVec5 (u a) z idx) ^ 2 ≤ waveFamilyJetSq u z :=
      le_trans
        (Finset.single_le_sum (f := fun d : Fin 5 => (jetVec5 (u a) z d) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ idx))
        (Finset.single_le_sum (f := fun b : ι => ∑ d : Fin 5, (jetVec5 (u b) z d) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a))
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs] at hs
  refine ⟨by simpa using hslot 0, fun c => ?_⟩
  by_cases hc : c = 0
  · subst hc; simpa using hslot 1
  · let k : Fin 3 := ⟨c.val - 1, by omega⟩
    have hck : c = spatialIdx4 k := by ext; dsimp [k, spatialIdx4]; omega
    rw [hck, ← jetVec5_qSlot (u a) z k]
    exact hslot (qSlotIdx5 k)

/-- **Section 2 Main Theorem — Old-Subgraph Metric & Wave-Gauge Identification
(`reduced_wave_eq_gbar_on_old_subgraph`)**:
For any periodic reduced-wave solution `S : PeriodicReducedWaveData4 dev R Λ Φ W A D` on a time
window `[S.s₀, s_top]` (`S.s₀ < 0 < s_top`) strictly inside `S.U_slab` and `(-D.r_u, D.r_u)` with
shrinking outer radius `r_0 - 4(s - S.s₀) > 0` (`0 < r_0 < D.r_x`):
1. `S.g = D.g_bar` on `{s ∈ [S.s₀, s_top], ‖x‖ < r_0 - 4(s - S.s₀), s < D.L_trans x}`,
2. When `4(s_top - S.s₀) ≤ r_0 / 4`, `S.g = D.g_bar` up to the boundary `s ≤ D.L_trans x` on
   `[S.s₀, s_top] × closedBall 0 (r_0 / 2)`, and
3. On `{‖x‖ ≤ r_0 / 2, S.s₀ < D.L_trans x}`, the initial wave-gauge covector
   `C = waveGaugeCovec4 S.g (prescribedGaugeVec4 D.g_bar)` and all spacetime first derivatives
   `∂_c C_ν` vanish at `(S.s₀, x)`. -/
theorem reduced_wave_eq_gbar_on_old_subgraph {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    (S : PeriodicReducedWaveData4 dev R Λ Φ W A D)
    {s_top δ_t r_0 : ℝ}
    (hs_top_pos : 0 < s_top) (hδ_t_pos : 0 < δ_t)
    (hr0_pos : 0 < r_0) (hr0_lt_rx : r_0 < D.r_x)
    (hRb_pos : 0 < r_0 - 4 * (s_top - S.s₀))
    (hslab_lo : S.s₀ - S.δ_life < S.s₀ - δ_t)
    (hslab_hi : s_top + δ_t < S.s₀ + S.δ_life)
    (hru_lo : -D.r_u < S.s₀ - δ_t) :
    (∀ s ∈ Icc S.s₀ s_top, ∀ x : Vec3,
      ‖x‖ < r_0 - 4 * (s - S.s₀) → s < D.L_trans x →
        S.g (mkSpacetimePt4 s x) = D.g_bar (mkSpacetimePt4 s x)) ∧
    (4 * (s_top - S.s₀) ≤ r_0 / 4 →
      (∀ s ∈ Icc S.s₀ s_top, ∀ x : Vec3,
        ‖x‖ ≤ r_0 / 2 → s ≤ D.L_trans x →
          S.g (mkSpacetimePt4 s x) = D.g_bar (mkSpacetimePt4 s x)) ∧
      (∀ x : Vec3, ‖x‖ ≤ r_0 / 2 → S.s₀ < D.L_trans x → ∀ ν : Fin 4,
        waveGaugeCovec4 S.g (prescribedGaugeVec4 D.g_bar) (mkSpacetimePt4 S.s₀ x) ν = 0 ∧
        ∀ c : Fin 4,
          pderivE4 c (fun w => waveGaugeCovec4 S.g (prescribedGaugeVec4 D.g_bar) w ν)
            (mkSpacetimePt4 S.s₀ x) = 0)) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hs0_lt_top : S.s₀ < s_top := lt_trans S.hs₀_neg hs_top_pos
  let P : SpacetimePt4 → Fin 4 → ℝ := prescribedGaugeVec4 D.g_bar
  obtain ⟨hP_cd, _, _⟩ :=
    prescribedGaugeVec4_smooth_and_periodic D.hg_bar_cd D.hg_bar_lorentz D.hg_bar_per
  obtain ⟨_, hCcov_gbar0, hred_gbar0⟩ :=
    g_bar_solves_reducedRicci4_on_vacuum D.hg_bar_vacuum_sub
  let U_cyl : Set SpacetimePt4 :=
    {z : SpacetimePt4 | z 0 ∈ Ioo (S.s₀ - δ_t) (s_top + δ_t) ∧
      spatialPart4 z ∈ Metric.ball (0 : Vec3) D.r_x}
  have hsp_cont : Continuous spatialPart4 := by
    have heq : spatialPart4 = fun z : SpacetimePt4 =>
        ∑ i : Fin 3, (coordCLM4 (spatialIdx4 i) z) • basisVec3 i := by
      funext z; ext j
      simp only [Fin.sum_univ_three]
      fin_cases j <;> simp [basisVec3, EuclideanSpace.single, coordCLM4, spatialIdx4]
    rw [heq]
    exact continuous_finsetSum _ fun i _ =>
      ((coordCLM4 (spatialIdx4 i)).continuous.smul continuous_const)
  have hU_cyl_open : IsOpen U_cyl :=
    (isOpen_Ioo.preimage (coordCLM4 0).continuous).inter (Metric.isOpen_ball.preimage hsp_cont)
  have hU_cyl_sub_slab : U_cyl ⊆ S.U_slab := by
    intro z hz
    rw [S.hU_slab_def]
    exact ⟨lt_trans hslab_lo hz.1.1, lt_trans hz.1.2 hslab_hi⟩
  -- Compact box `K_box` inside `S.U_slab` containing `[S.s₀, s_top] × closedBall 0 r_0`:
  let K_box : Set SpacetimePt4 :=
    (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) ''
      (Icc S.s₀ s_top ×ˢ Metric.closedBall (0 : Vec3) r_0)
  have hmk_cont : Continuous (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) := by
    have heq : (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) = fun q =>
        q.1 • basisE4 0 + ∑ j : Fin 3, (q.2 j) • basisE4 (spatialIdx4 j) := by
      funext q; ext ν; rw [mkSpacetimePt4_eq_basis_sum]
    rw [heq]
    exact (continuous_fst.smul continuous_const).add (continuous_finsetSum _ fun j _ =>
      (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).smul continuous_const))
  have hK_box_comp : IsCompact K_box :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) r_0)).image hmk_cont
  have hK_box_sub_cyl : K_box ⊆ U_cyl := by
    rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mkSpacetimePt4_zero]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [spatialPart4_mkSpacetimePt4]; exact Metric.closedBall_subset_ball hr0_lt_rx hx
  have hK_box_sub_slab : K_box ⊆ S.U_slab := hK_box_sub_cyl.trans hU_cyl_sub_slab
  -- Continuity of `D.L_trans` on `ball 0 D.r_x`:
  have hL_cont : ContinuousOn D.L_trans (Metric.ball (0 : Vec3) D.r_x) := by
    refine Metric.continuousOn_iff.mpr fun x hx ε hε => ?_
    refine ⟨min (D.r_x - ‖x‖) (ε / (4 * Λ + 1)),
      lt_min (by rw [Metric.mem_ball, dist_zero_right] at hx; linarith) (div_pos hε (by positivity)),
      fun y hy hdist => ?_⟩
    have hx_cl : x ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
    have hy_cl : y ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
    rw [Real.dist_eq]
    have hlip := D.hL_trans_lip y hy_cl x hx_cl
    rw [← dist_eq_norm] at hlip
    have hd_lt : dist y x < ε / (4 * Λ + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hm : (4 * Λ) * dist y x < (4 * Λ + 1) * (ε / (4 * Λ + 1)) := by
      nlinarith [dist_nonneg (x := y) (y := x), hΛ_pos, hd_lt]
    rw [mul_div_cancel₀ _ (by positivity)] at hm
    linarith
  -- Smoothness and near-Minkowski bounds for `D.g_bar`, `S.g`, and `u (a, b) = S.g a b - D.g_bar a b`:
  let u : (Fin 4 × Fin 4) → SpacetimePt4 → ℝ :=
    fun ab z => S.g z ab.1 ab.2 - D.g_bar z ab.1 ab.2
  have hgbar_sym : ∀ z : SpacetimePt4, (D.g_bar z).IsSymm :=
    fun z => D.hg_bar_lorentz.symm z trivial
  have hgbar_near5 : ∀ z : SpacetimePt4, matL1Norm4 (D.g_bar z - etaMat4) ≤ 1 / 5 :=
    fun z => le_trans (D.hg_bar_near_mink z) (by norm_num)
  have hgbar_inv_cd : ∀ α β : Fin 4,
      ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => (D.g_bar z)⁻¹ α β) := fun α β =>
    contDiffOn_univ.mp
      (contDiffOn_inv_matrix4 (fun a b => (D.hg_bar_cd a b).contDiffOn)
        (fun z _ => ne_of_lt (D.hg_bar_lorentz.det_neg z trivial)) α β)
  have hSg_inv_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => (S.g z)⁻¹ α β) S.U_slab :=
    contDiffOn_inv_matrix4 S.hg_cd fun z hz => ne_of_lt (S.hg_lorentz.det_neg z hz)
  have hu_cd_slab : ∀ ab : Fin 4 × Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (u ab) S.U_slab :=
    fun ab => (S.hg_cd ab.1 ab.2).sub (D.hg_bar_cd ab.1 ab.2).contDiffOn
  let J : SpacetimePt4 → Fin 4 → ℝ := waveFamilyCurrent4 D.g_bar u
  have hJ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun z => J z μ) U_cyl := fun μ =>
    contDiffOn_one_waveFamilyCurrent4 hU_cyl_open
      (fun a b => ((D.hg_bar_cd a b).of_le (by simp)).contDiffOn)
      (fun z _ => hgbar_sym z) (fun z _ => hgbar_near5 z)
      (fun ab => ((hu_cd_slab ab).of_le (by simp)).mono hU_cyl_sub_slab) μ
  -- Uniform bounds on `K_box` for `∂_μ ((D.g_bar)⁻¹)`, `(S.g)⁻¹`, `(D.g_bar)⁻¹`, `2`-jets of `S.g`, and `1`-jets:
  have hdginv_cont : ContinuousOn
      (fun z : SpacetimePt4 =>
        ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          |pderivE4 μ (fun w => (D.g_bar w)⁻¹ α β) z|) K_box := by
    refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun α _ =>
      continuousOn_finsetSum _ fun β _ => ?_
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (pderivE4 μ (fun w => (D.g_bar w)⁻¹ α β)) :=
      (ContinuousLinearMap.apply ℝ ℝ (basisE4 μ)).contDiff.comp
        ((hgbar_inv_cd α β).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    exact hcd.continuous.abs.continuousOn
  obtain ⟨B_dinv, hBdinv⟩ := hK_box_comp.exists_bound_of_continuousOn hdginv_cont
  obtain ⟨M_inv, hMinv_def⟩ : ∃ v : ℝ, v = max B_dinv 0 := ⟨_, rfl⟩
  have hMinv_nn : 0 ≤ M_inv := hMinv_def ▸ le_max_right _ _
  have hMinv_bd : ∀ z ∈ K_box, ∀ μ α β : Fin 4,
      |pderivE4 μ (fun w => (D.g_bar w)⁻¹ α β) z| ≤ M_inv := by
    intro z hz μ α β
    have h1 : |pderivE4 μ (fun w => (D.g_bar w)⁻¹ α β) z| ≤
        ∑ m : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, |pderivE4 m (fun w => (D.g_bar w)⁻¹ a b) z| :=
      fin4_sum3_entry_le (fun m a b => abs_nonneg (pderivE4 m (fun w => (D.g_bar w)⁻¹ a b) z)) μ α β
    have h2 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBdinv z hz)
    exact h1.trans (h2.trans (hMinv_def ▸ le_max_left _ _))
  -- Jet radius `R_jet` and 2nd-derivative bound `M_d2g` on `K_box`:
  let jetSupFn : SpacetimePt4 → ℝ := fun z =>
    (∑ a : Fin 4, ∑ b : Fin 4, (|S.g z a b| + |D.g_bar z a b| +
      |(S.g z)⁻¹ a b| + |(D.g_bar z)⁻¹ a b|)) +
    (∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
      (|pderivE4 c (fun w => S.g w a b) z| + |pderivE4 c (fun w => D.g_bar w a b) z|)) +
    (∑ lam : Fin 4, |P z lam|) +
    (∑ c : Fin 4, ∑ lam : Fin 4, |pderivE4 c (fun w => P w lam) z|) +
    (∑ μ : Fin 4, ∑ σ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
      |pderivE4 μ (pderivE4 σ (fun w => S.g w a b)) z|)
  have hjetSup_cont : ContinuousOn jetSupFn K_box := by
    have hSg_c : ∀ a b : Fin 4, ContinuousOn (fun z => S.g z a b) K_box :=
      fun a b => (S.hg_cd a b).continuousOn.mono hK_box_sub_slab
    have hSginv_c : ∀ a b : Fin 4, ContinuousOn (fun z => (S.g z)⁻¹ a b) K_box :=
      fun a b => (hSg_inv_cd a b).continuousOn.mono hK_box_sub_slab
    have hdSg_cd : ∀ c a b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 c (fun w => S.g w a b)) S.U_slab :=
      fun c a b => contDiffOn_pderivE4_top S.hU_slab_open (S.hg_cd a b) c
    have hd2Sg_cd : ∀ μ σ a b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 μ (pderivE4 σ (fun w => S.g w a b))) S.U_slab :=
      fun μ σ a b => contDiffOn_pderivE4_top S.hU_slab_open (hdSg_cd σ a b) μ
    have hdgb_c : ∀ c a b : Fin 4, Continuous (pderivE4 c (fun w => D.g_bar w a b)) :=
      fun c a b => ((ContinuousLinearMap.apply ℝ ℝ (basisE4 c)).contDiff.comp
        ((D.hg_bar_cd a b).fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
    have hdP_c : ∀ c lam : Fin 4, Continuous (pderivE4 c (fun w => P w lam)) :=
      fun c lam => ((ContinuousLinearMap.apply ℝ ℝ (basisE4 c)).contDiff.comp
        ((hP_cd lam).fderiv_right (m := (⊤ : ℕ∞)) (by simp))).continuous
    dsimp only [jetSupFn]
    refine ((((continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
      (((hSg_c a b).abs.add (D.hg_bar_cd a b).continuous.abs.continuousOn).add
        (hSginv_c a b).abs).add (hgbar_inv_cd a b).continuous.abs.continuousOn).add
      (continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun a _ =>
        continuousOn_finsetSum _ fun b _ =>
          ((hdSg_cd c a b).continuousOn.mono hK_box_sub_slab).abs.add
          (hdgb_c c a b).abs.continuousOn)).add
      (continuousOn_finsetSum _ fun lam _ => (hP_cd lam).continuous.abs.continuousOn)).add
      (continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun lam _ =>
        (hdP_c c lam).abs.continuousOn)).add
      (continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun σ _ =>
        continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
          ((hd2Sg_cd μ σ a b).continuousOn.mono hK_box_sub_slab).abs)
  obtain ⟨B_jet, hBjet⟩ := hK_box_comp.exists_bound_of_continuousOn hjetSup_cont
  obtain ⟨R_jet, hRjet_def⟩ : ∃ v : ℝ, v = max B_jet 1 := ⟨_, rfl⟩
  have hRjet_pos : 0 < R_jet := hRjet_def ▸ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hjetSup_le : ∀ z ∈ K_box, jetSupFn z ≤ R_jet := fun z hz =>
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBjet z hz)).trans
      (hRjet_def ▸ le_max_left _ _)
  obtain ⟨L_Q, hLQ_nn, hLQ_lip⟩ := rweSymLowerTuple_lipschitz_on_closedBall R_jet
  obtain ⟨M_wave, hMwave_def⟩ : ∃ v : ℝ, v = 16 * R_jet ^ 3 + 2 * L_Q * (1 + 16 * R_jet ^ 2) :=
    ⟨_, rfl⟩
  have hMwave_nn : 0 ≤ M_wave := by rw [hMwave_def]; positivity
  -- Homogeneous wave inequality on `K_box ∩ D.U_sub_tip`:
  have hwave_sub : ∀ z ∈ K_box, z ∈ D.U_sub_tip → ∀ ab : Fin 4 × Fin 4,
      (∑ μ : Fin 4, ∑ σ : Fin 4,
        (D.g_bar z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (u ab)) z) ^ 2 ≤
      M_wave ^ 2 * waveFamilyJetSq u z := by
    intro z hz_box hz_sub ab
    let U_com : Set SpacetimePt4 := S.U_slab ∩ D.U_sub_tip
    have hUcom_open : IsOpen U_com := S.hU_slab_open.inter D.hU_sub_open
    have hz_com : z ∈ U_com := ⟨hK_box_sub_slab hz_box, hz_sub⟩
    have hSg2 : ∀ a b : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun q => S.g q a b) U_com :=
      fun a b => ((S.hg_cd a b).of_le (by simp)).mono inter_subset_left
    have hgb2 : ∀ a b : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun q => D.g_bar q a b) U_com :=
      fun a b => ((D.hg_bar_cd a b).of_le (by simp)).contDiffOn
    have hP1 : ∀ lam : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun q => P q lam) U_com :=
      fun lam => ((hP_cd lam).of_le (by simp)).contDiffOn
    have hS_unit : ∀ q ∈ U_com, IsUnit (S.g q).det := fun q hq =>
      isUnit_iff_ne_zero.mpr (ne_of_lt (S.hg_lorentz.det_neg q hq.1))
    have hgb_unit : ∀ q ∈ U_com, IsUnit (D.g_bar q).det := fun q _ =>
      isUnit_iff_ne_zero.mpr (ne_of_lt (D.hg_bar_lorentz.det_neg q trivial))
    have hred_S := reducedRicci4_eq_wave_plus_symLower hUcom_open hSg2
      (fun q hq => S.hg_lorentz.symm q hq.1) hS_unit hP1 hz_com ab.1 ab.2
    have hred_gb := reducedRicci4_eq_wave_plus_symLower hUcom_open hgb2
      (fun q _ => hgbar_sym q) hgb_unit hP1 hz_com ab.1 ab.2
    rw [S.hg_reduced_ricci z hz_com.1 ab.1 ab.2] at hred_S
    rw [hred_gbar0 z hz_sub ab.1 ab.2] at hred_gb
    -- Second derivative linearity `∂_μ ∂_σ (S.g - D.g_bar) = ∂_μ ∂_σ S.g - ∂_μ ∂_σ D.g_bar`:
    have hSg1_slab : ∀ a b : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun q => S.g q a b) S.U_slab :=
      fun a b => (S.hg_cd a b).of_le (by simp)
    have hdSg1_slab : ∀ c a b : Fin 4,
        ContDiffOn ℝ (1 : ℕ) (pderivE4 c (fun w => S.g w a b)) S.U_slab :=
      fun c a b => (contDiffOn_pderivE4_top S.hU_slab_open (S.hg_cd a b) c).of_le (by simp)
    have hd2_sub : ∀ μ σ : Fin 4,
        pderivE4 μ (pderivE4 σ (u ab)) z =
          pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z -
          pderivE4 μ (pderivE4 σ (fun w => D.g_bar w ab.1 ab.2)) z := by
      intro μ σ
      have hev1 : pderivE4 σ (u ab) =ᶠ[nhds z]
          fun q => pderivE4 σ (fun w => S.g w ab.1 ab.2) q -
            pderivE4 σ (fun w => D.g_bar w ab.1 ab.2) q := by
        filter_upwards [S.hU_slab_open.mem_nhds hz_com.1] with q hq
        exact pderivE4_sub
          (differentiableAt_of_contDiffOn S.hU_slab_open le_rfl (hSg1_slab ab.1 ab.2) hq)
          ((D.hg_bar_cd ab.1 ab.2).differentiable (by simp) q) σ
      rw [pderivE4_eq_of_eventuallyEq μ hev1]
      exact pderivE4_sub
        (differentiableAt_of_contDiffOn S.hU_slab_open le_rfl (hdSg1_slab σ ab.1 ab.2) hz_com.1)
        (((ContinuousLinearMap.apply ℝ ℝ (basisE4 σ)).contDiff.comp
          ((D.hg_bar_cd ab.1 ab.2).fderiv_right (m := (⊤ : ℕ∞)) (by simp))).differentiable
            (by simp) z) μ
    let q_S : JetTuple4 :=
      (fun a b => S.g z a b, fun a b => (S.g z)⁻¹ a b,
       fun c a b => pderivE4 c (fun w => S.g w a b) z,
       fun lam => P z lam, fun c lam => pderivE4 c (fun w => P w lam) z)
    let q_gb : JetTuple4 :=
      (fun a b => D.g_bar z a b, fun a b => (D.g_bar z)⁻¹ a b,
       fun c a b => pderivE4 c (fun w => D.g_bar w a b) z,
       fun lam => P z lam, fun c lam => pderivE4 c (fun w => P w lam) z)
    have hwave_id :
        (∑ μ : Fin 4, ∑ σ : Fin 4,
          (D.g_bar z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (u ab)) z) =
        (∑ μ : Fin 4, ∑ σ : Fin 4,
          ((D.g_bar z)⁻¹ μ σ - (S.g z)⁻¹ μ σ) *
            pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z) +
        2 * (rweSymLowerTuple ab.1 ab.2 q_S - rweSymLowerTuple ab.1 ab.2 q_gb) := by
      simp_rw [hd2_sub]
      have h1 : (∑ μ : Fin 4, ∑ σ : Fin 4,
          (S.g z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z) =
          2 * rweSymLowerTuple ab.1 ab.2 q_S := by
        dsimp only [rweSymLowerTuple, q_S]
        have hS_mat : (Matrix.of fun a b => S.g z a b) = S.g z := by ext; rfl
        have hSi_mat : (Matrix.of fun a b => (S.g z)⁻¹ a b) = (S.g z)⁻¹ := by ext; rfl
        rw [hS_mat, hSi_mat]
        linarith only [hred_S]
      have h2 : (∑ μ : Fin 4, ∑ σ : Fin 4,
          (D.g_bar z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (fun w => D.g_bar w ab.1 ab.2)) z) =
          2 * rweSymLowerTuple ab.1 ab.2 q_gb := by
        dsimp only [rweSymLowerTuple, q_gb]
        have hG_mat : (Matrix.of fun a b => D.g_bar z a b) = D.g_bar z := by ext; rfl
        have hGi_mat : (Matrix.of fun a b => (D.g_bar z)⁻¹ a b) = (D.g_bar z)⁻¹ := by ext; rfl
        rw [hG_mat, hGi_mat]
        linarith only [hred_gb]
      have halg :
          (∑ μ : Fin 4, ∑ σ : Fin 4,
            (D.g_bar z)⁻¹ μ σ *
              (pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z -
               pderivE4 μ (pderivE4 σ (fun w => D.g_bar w ab.1 ab.2)) z)) =
          (∑ μ : Fin 4, ∑ σ : Fin 4,
            ((D.g_bar z)⁻¹ μ σ - (S.g z)⁻¹ μ σ) *
              pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z) +
          (∑ μ : Fin 4, ∑ σ : Fin 4,
            (S.g z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z) -
          (∑ μ : Fin 4, ∑ σ : Fin 4,
            (D.g_bar z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (fun w => D.g_bar w ab.1 ab.2)) z) := by
        simp only [Fin.sum_univ_four]; ring
      rw [halg, h1, h2]; ring
    -- Individual entry bounds by `R_jet` from `hjetSup_le z hz_box`:
    have hj_le := hjetSup_le z hz_box
    obtain ⟨s1, hs1⟩ : ∃ v : ℝ, v = ∑ a : Fin 4, ∑ b : Fin 4,
        (|S.g z a b| + |D.g_bar z a b| + |(S.g z)⁻¹ a b| + |(D.g_bar z)⁻¹ a b|) := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ v : ℝ, v = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
        (|pderivE4 c (fun w => S.g w a b) z| + |pderivE4 c (fun w => D.g_bar w a b) z|) := ⟨_, rfl⟩
    obtain ⟨s3, hs3⟩ : ∃ v : ℝ, v = ∑ lam : Fin 4, |P z lam| := ⟨_, rfl⟩
    obtain ⟨s4, hs4⟩ : ∃ v : ℝ, v = ∑ c : Fin 4, ∑ lam : Fin 4,
        |pderivE4 c (fun w => P w lam) z| := ⟨_, rfl⟩
    obtain ⟨s5, hs5⟩ : ∃ v : ℝ, v = ∑ μ : Fin 4, ∑ σ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
        |pderivE4 μ (pderivE4 σ (fun w => S.g w a b)) z| := ⟨_, rfl⟩
    have hs_sum : s1 + s2 + s3 + s4 + s5 ≤ R_jet := by
      rw [hs1, hs2, hs3, hs4, hs5]; exact hj_le
    have hs1_nn : 0 ≤ s1 := by
      rw [hs1]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hs2_nn : 0 ≤ s2 := by
      rw [hs2]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by positivity
    have hs3_nn : 0 ≤ s3 := by rw [hs3]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hs4_nn : 0 ≤ s4 := by
      rw [hs4]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hs5_nn : 0 ≤ s5 := by
      rw [hs5]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1_tot : s1 ≤ R_jet := by linarith only [hs_sum, hs2_nn, hs3_nn, hs4_nn, hs5_nn]
    have h2_tot : s2 ≤ R_jet := by linarith only [hs_sum, hs1_nn, hs3_nn, hs4_nn, hs5_nn]
    have h3_tot : s3 ≤ R_jet := by linarith only [hs_sum, hs1_nn, hs2_nn, hs4_nn, hs5_nn]
    have h4_tot : s4 ≤ R_jet := by linarith only [hs_sum, hs1_nn, hs2_nn, hs3_nn, hs5_nn]
    have h5_tot : s5 ≤ R_jet := by linarith only [hs_sum, hs1_nn, hs2_nn, hs3_nn, hs4_nn]
    have h_entry1 : ∀ a b : Fin 4,
        |S.g z a b| ≤ R_jet ∧ |D.g_bar z a b| ≤ R_jet ∧
        |(S.g z)⁻¹ a b| ≤ R_jet ∧ |(D.g_bar z)⁻¹ a b| ≤ R_jet := by
      intro a b
      have hterm : |S.g z a b| + |D.g_bar z a b| + |(S.g z)⁻¹ a b| + |(D.g_bar z)⁻¹ a b| ≤ R_jet := by
        have hle := fin4_sum2_entry_le
          (f := fun a' b' => |S.g z a' b'| + |D.g_bar z a' b'| +
            |(S.g z)⁻¹ a' b'| + |(D.g_bar z)⁻¹ a' b'|)
          (fun a' b' => by positivity) a b
        rw [← hs1] at hle
        exact hle.trans h1_tot
      have p1 := abs_nonneg (S.g z a b)
      have p2 := abs_nonneg (D.g_bar z a b)
      have p3 := abs_nonneg ((S.g z)⁻¹ a b)
      have p4 := abs_nonneg ((D.g_bar z)⁻¹ a b)
      exact ⟨by linarith only [hterm, p2, p3, p4], by linarith only [hterm, p1, p3, p4],
             by linarith only [hterm, p1, p2, p4], by linarith only [hterm, p1, p2, p3]⟩
    have h_entry2 : ∀ c a b : Fin 4,
        |pderivE4 c (fun w => S.g w a b) z| ≤ R_jet ∧
        |pderivE4 c (fun w => D.g_bar w a b) z| ≤ R_jet := by
      intro c a b
      have hterm : |pderivE4 c (fun w => S.g w a b) z| +
          |pderivE4 c (fun w => D.g_bar w a b) z| ≤ R_jet := by
        have hle := fin4_sum3_entry_le
          (f := fun c' a' b' => |pderivE4 c' (fun w => S.g w a' b') z| +
            |pderivE4 c' (fun w => D.g_bar w a' b') z|)
          (fun c' a' b' => by positivity) c a b
        rw [← hs2] at hle
        exact hle.trans h2_tot
      have p1 := abs_nonneg (pderivE4 c (fun w => S.g w a b) z)
      have p2 := abs_nonneg (pderivE4 c (fun w => D.g_bar w a b) z)
      exact ⟨by linarith only [hterm, p2], by linarith only [hterm, p1]⟩
    have h_entry3 : ∀ lam : Fin 4, |P z lam| ≤ R_jet := fun lam => by
      have hle := Finset.single_le_sum (f := fun l : Fin 4 => |P z l|)
        (fun l _ => abs_nonneg (P z l)) (Finset.mem_univ lam)
      rw [← hs3] at hle
      exact hle.trans h3_tot
    have h_entry4 : ∀ c lam : Fin 4, |pderivE4 c (fun w => P w lam) z| ≤ R_jet := fun c lam => by
      have hle := fin4_sum2_entry_le
        (f := fun c' l => |pderivE4 c' (fun w => P w l) z|)
        (fun c' l => abs_nonneg _) c lam
      rw [← hs4] at hle
      exact hle.trans h4_tot
    have hqS_mem : q_S ∈ Metric.closedBall (0 : JetTuple4) R_jet := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact jetTuple4_norm_le hRjet_pos.le
        (fun a b => (h_entry1 a b).1) (fun a b => (h_entry1 a b).2.2.1)
        (fun c a b => (h_entry2 c a b).1) h_entry3 h_entry4
    have hqgb_mem : q_gb ∈ Metric.closedBall (0 : JetTuple4) R_jet := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact jetTuple4_norm_le hRjet_pos.le
        (fun a b => (h_entry1 a b).2.1) (fun a b => (h_entry1 a b).2.2.2)
        (fun c a b => (h_entry2 c a b).2) h_entry3 h_entry4
    obtain ⟨V_norm, hV_def⟩ : ∃ v : ℝ, v = Real.sqrt (waveFamilyJetSq u z) := ⟨_, rfl⟩
    have hV_nn : 0 ≤ V_norm := hV_def ▸ Real.sqrt_nonneg _
    -- Inverse matrix difference `|(D.g_bar z)⁻¹ μ σ - (S.g z)⁻¹ μ σ| ≤ 16 * R_jet ^ 2 * V_norm`:
    have hinv_diff_mat :
        (D.g_bar z)⁻¹ - (S.g z)⁻¹ = (D.g_bar z)⁻¹ * (S.g z - D.g_bar z) * (S.g z)⁻¹ := by
      calc (D.g_bar z)⁻¹ - (S.g z)⁻¹
          = (D.g_bar z)⁻¹ * 1 - 1 * (S.g z)⁻¹ := by rw [Matrix.mul_one, Matrix.one_mul]
        _ = (D.g_bar z)⁻¹ * (S.g z * (S.g z)⁻¹) -
            ((D.g_bar z)⁻¹ * D.g_bar z) * (S.g z)⁻¹ := by
            rw [Matrix.mul_nonsing_inv (S.g z) (hS_unit z hz_com),
              Matrix.nonsing_inv_mul (D.g_bar z) (hgb_unit z hz_com)]
        _ = (D.g_bar z)⁻¹ * S.g z * (S.g z)⁻¹ -
            (D.g_bar z)⁻¹ * D.g_bar z * (S.g z)⁻¹ := by
            rw [← Matrix.mul_assoc]
        _ = (D.g_bar z)⁻¹ * (S.g z - D.g_bar z) * (S.g z)⁻¹ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    have hinv_diff_le : ∀ μ σ : Fin 4,
        |(D.g_bar z)⁻¹ μ σ - (S.g z)⁻¹ μ σ| ≤ 16 * R_jet ^ 2 * V_norm := by
      intro μ σ
      have hent := congrFun (congrFun hinv_diff_mat μ) σ
      simp only [Matrix.sub_apply, Matrix.mul_apply] at hent
      rw [hent]
      simp_rw [Finset.sum_mul]
      calc |∑ τ : Fin 4, ∑ κ : Fin 4,
              (D.g_bar z)⁻¹ μ κ * (S.g z κ τ - D.g_bar z κ τ) * (S.g z)⁻¹ τ σ|
          ≤ ∑ τ : Fin 4, ∑ κ : Fin 4,
              |(D.g_bar z)⁻¹ μ κ * (S.g z κ τ - D.g_bar z κ τ) * (S.g z)⁻¹ τ σ| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _τ : Fin 4, ∑ _κ : Fin 4, R_jet ^ 2 * V_norm := by
            refine Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun κ _ => ?_
            rw [abs_mul, abs_mul]
            have h1 := (h_entry1 μ κ).2.2.2
            have h2 : |u (κ, τ) z| ≤ V_norm :=
              hV_def ▸ (jetVec5_component_le_sqrt_waveFamilyJetSq u (κ, τ) z).1
            have h3 := (h_entry1 τ σ).2.2.1
            have hm12 : |(D.g_bar z)⁻¹ μ κ| * |u (κ, τ) z| ≤ R_jet * V_norm :=
              mul_le_mul h1 h2 (abs_nonneg _) hRjet_pos.le
            have hm123 : (|(D.g_bar z)⁻¹ μ κ| * |u (κ, τ) z|) * |(S.g z)⁻¹ τ σ| ≤
                (R_jet * V_norm) * R_jet :=
              mul_le_mul hm12 h3 (abs_nonneg _) (mul_nonneg hRjet_pos.le hV_nn)
            have hmul_eq : (R_jet * V_norm) * R_jet = R_jet ^ 2 * V_norm := by ring
            dsimp only [u] at hm123
            linarith only [hm123, hmul_eq]
        _ = 16 * R_jet ^ 2 * V_norm := by simp; ring
    have hq_diff_le : ‖q_S - q_gb‖ ≤ (1 + 16 * R_jet ^ 2) * V_norm := by
      refine jetTuple4_norm_le (by positivity)
        (fun a b => ?_) (fun a b => ?_) (fun c a b => ?_) (fun lam => ?_) (fun c lam => ?_)
      · change |u (a, b) z| ≤ (1 + 16 * R_jet ^ 2) * V_norm
        have h : |u (a, b) z| ≤ V_norm :=
          hV_def ▸ (jetVec5_component_le_sqrt_waveFamilyJetSq u (a, b) z).1
        have hnn : 0 ≤ R_jet ^ 2 * V_norm := mul_nonneg (sq_nonneg _) hV_nn
        linarith only [h, hnn]
      · change |(S.g z)⁻¹ a b - (D.g_bar z)⁻¹ a b| ≤ (1 + 16 * R_jet ^ 2) * V_norm
        rw [abs_sub_comm]
        have h := hinv_diff_le a b
        linarith only [h, hV_nn]
      · change |pderivE4 c (fun w => S.g w a b) z - pderivE4 c (fun w => D.g_bar w a b) z| ≤
          (1 + 16 * R_jet ^ 2) * V_norm
        have hsub_d : pderivE4 c (fun w => S.g w a b) z - pderivE4 c (fun w => D.g_bar w a b) z =
            pderivE4 c (u (a, b)) z :=
          (pderivE4_sub
            (differentiableAt_of_contDiffOn S.hU_slab_open le_rfl (hSg1_slab a b) hz_com.1)
            ((D.hg_bar_cd a b).differentiable (by simp) z) c).symm
        rw [hsub_d]
        have h : |pderivE4 c (u (a, b)) z| ≤ V_norm :=
          hV_def ▸ (jetVec5_component_le_sqrt_waveFamilyJetSq u (a, b) z).2 c
        have hnn : 0 ≤ R_jet ^ 2 * V_norm := mul_nonneg (sq_nonneg _) hV_nn
        linarith only [h, hnn]
      · change |P z lam - P z lam| ≤ _; rw [sub_self, abs_zero]; positivity
      · change |pderivE4 c (fun w => P w lam) z - pderivE4 c (fun w => P w lam) z| ≤ _
        rw [sub_self, abs_zero]; positivity
    have hterm1_le :
        |∑ μ : Fin 4, ∑ σ : Fin 4,
          ((D.g_bar z)⁻¹ μ σ - (S.g z)⁻¹ μ σ) *
            pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z| ≤
        16 * R_jet ^ 3 * V_norm := by
      calc |∑ μ : Fin 4, ∑ σ : Fin 4,
              ((D.g_bar z)⁻¹ μ σ - (S.g z)⁻¹ μ σ) *
                pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z|
          ≤ ∑ μ : Fin 4, ∑ σ : Fin 4,
              |(D.g_bar z)⁻¹ μ σ - (S.g z)⁻¹ μ σ| *
                |pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun μ _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun σ _ => by rw [abs_mul])
        _ ≤ ∑ μ : Fin 4, ∑ σ : Fin 4,
              (16 * R_jet ^ 2 * V_norm) *
                |pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z| :=
            Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun σ _ =>
              mul_le_mul_of_nonneg_right (hinv_diff_le μ σ) (abs_nonneg _)
        _ = (16 * R_jet ^ 2 * V_norm) *
              (∑ μ : Fin 4, ∑ σ : Fin 4,
                |pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z|) := by
            simp_rw [← Finset.mul_sum]
        _ ≤ (16 * R_jet ^ 2 * V_norm) * R_jet := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle : (∑ μ : Fin 4, ∑ σ : Fin 4,
                |pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z|) ≤ s5 := by
              rw [hs5]
              refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun σ _ => ?_
              exact fin4_sum2_entry_le
                (fun a b => abs_nonneg (pderivE4 μ (pderivE4 σ (fun w => S.g w a b)) z))
                ab.1 ab.2
            exact hle.trans h5_tot
        _ = 16 * R_jet ^ 3 * V_norm := by ring
    have hterm2_le :
        |2 * (rweSymLowerTuple ab.1 ab.2 q_S - rweSymLowerTuple ab.1 ab.2 q_gb)| ≤
        2 * L_Q * (1 + 16 * R_jet ^ 2) * V_norm := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have h1 := hLQ_lip ab.1 ab.2 q_S hqS_mem q_gb hqgb_mem
      have h2 := mul_le_mul_of_nonneg_left hq_diff_le hLQ_nn
      have h3 : 2 * (L_Q * ((1 + 16 * R_jet ^ 2) * V_norm)) =
          2 * L_Q * (1 + 16 * R_jet ^ 2) * V_norm := by ring
      linarith only [h1, h2, h3]
    have htot_abs :
        |∑ μ : Fin 4, ∑ σ : Fin 4,
          (D.g_bar z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (u ab)) z| ≤
        M_wave * V_norm := by
      rw [hwave_id]
      calc |(∑ μ : Fin 4, ∑ σ : Fin 4,
              ((D.g_bar z)⁻¹ μ σ - (S.g z)⁻¹ μ σ) *
                pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z) +
            2 * (rweSymLowerTuple ab.1 ab.2 q_S - rweSymLowerTuple ab.1 ab.2 q_gb)|
          ≤ |∑ μ : Fin 4, ∑ σ : Fin 4,
              ((D.g_bar z)⁻¹ μ σ - (S.g z)⁻¹ μ σ) *
                pderivE4 μ (pderivE4 σ (fun w => S.g w ab.1 ab.2)) z| +
            |2 * (rweSymLowerTuple ab.1 ab.2 q_S - rweSymLowerTuple ab.1 ab.2 q_gb)| :=
            abs_add_le _ _
        _ ≤ 16 * R_jet ^ 3 * V_norm + 2 * L_Q * (1 + 16 * R_jet ^ 2) * V_norm :=
            add_le_add hterm1_le hterm2_le
        _ = M_wave * V_norm := by rw [hMwave_def]; ring
    have hsq :
        (∑ μ : Fin 4, ∑ σ : Fin 4,
          (D.g_bar z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (u ab)) z) ^ 2 ≤
        (M_wave * V_norm) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) htot_abs 2
    have hmul_sq : (M_wave * V_norm) ^ 2 = M_wave ^ 2 * V_norm ^ 2 := by ring
    calc (∑ μ : Fin 4, ∑ σ : Fin 4,
            (D.g_bar z)⁻¹ μ σ * pderivE4 μ (pderivE4 σ (u ab)) z) ^ 2
        ≤ M_wave ^ 2 * V_norm ^ 2 := hmul_sq ▸ hsq
      _ = M_wave ^ 2 * waveFamilyJetSq u z := by
          rw [hV_def, Real.sq_sqrt (waveFamilyJetSq_nonneg u z)]
  -- Apply `smooth_cutoff_outflow_current_zero` with `α = 0`:
  obtain ⟨C_bulk, hCb_def⟩ : ∃ v : ℝ,
      v = 4 * (1 + (Fintype.card (Fin 4 × Fin 4) : ℝ) * M_wave + 20 * M_inv) := ⟨_, rfl⟩
  have hCb_nn : 0 ≤ C_bulk := by rw [hCb_def]; positivity
  have hJ_zero : ∀ s_star ∈ Icc S.s₀ s_top, ∀ x_star : Vec3,
      ‖x_star‖ < r_0 - 4 * (s_star - S.s₀) → s_star - D.L_trans x_star < 0 →
        J (mkSpacetimePt4 s_star x_star) 0 = 0 := by
    refine smooth_cutoff_outflow_current_zero
      le_rfl hs0_lt_top.le hδ_t_pos hr0_pos hr0_lt_rx hRb_pos hCb_nn
      hL_cont D.hL_off_tip_cd contDiffOn_const hJ_cd
      (fun s _ x _ _ _ => ?_)
      (fun x _ _ _ => ?_)
      (fun s hs x _ hx_lt htop => ?_)
      (fun s hs x _ hx_lt _ => ?_)
      (fun r_exc hrexc_pos hrexc_lt => ?_)
    · -- `hJ0_nn`:
      have hnear_s : matL1Norm4 (symPart4 (D.g_bar (mkSpacetimePt4 s x)) - etaMat4) ≤ 1 / 5 := by
        rw [symPart4_eq_self (hgbar_sym _)]; exact hgbar_near5 _
      have hc := (waveFamilyCurrent4_coercive_and_conormal hnear_s u).1.1
      exact le_trans (mul_nonneg (by norm_num) (waveFamilyJetSq_nonneg u _)) hc
    · -- `hJ_init`:
      have hV0 : ∀ (ab : Fin 4 × Fin 4) (c : Fin 5),
          jetVec5 (u ab) (mkSpacetimePt4 S.s₀ x) c = 0 := by
        intro ab c
        have hSg1 : ContDiffOn ℝ (1 : ℕ) (fun q => S.g q ab.1 ab.2) S.U_slab :=
          (S.hg_cd ab.1 ab.2).of_le (by simp)
        have hdiff_s0 : ∀ a : Fin 4,
            pderivE4 a (u ab) (mkSpacetimePt4 S.s₀ x) = 0 := by
          intro a
          rw [pderivE4_sub
            (differentiableAt_of_contDiffOn S.hU_slab_open le_rfl hSg1 (S.hs₀_mem x))
            ((D.hg_bar_cd ab.1 ab.2).differentiable (by simp) _) a,
            S.hdg_init x a ab.1 ab.2, sub_self]
        fin_cases c
        · change S.g (mkSpacetimePt4 S.s₀ x) ab.1 ab.2 -
            D.g_bar (mkSpacetimePt4 S.s₀ x) ab.1 ab.2 = 0
          rw [S.hg_init x, sub_self]
        · change pderivE4 0 (u ab) (mkSpacetimePt4 S.s₀ x) = 0
          exact hdiff_s0 0
        · exact (jetVec5_qSlot (u ab) _ 0).trans (hdiff_s0 (spatialIdx4 0))
        · exact (jetVec5_qSlot (u ab) _ 1).trans (hdiff_s0 (spatialIdx4 1))
        · exact (jetVec5_qSlot (u ab) _ 2).trans (hdiff_s0 (spatialIdx4 2))
      dsimp only [J, waveFamilyCurrent4]
      have h0 : ∀ ab : Fin 4 × Fin 4, jetVec5 (u ab) (mkSpacetimePt4 S.s₀ x) = 0 :=
        fun ab => funext (hV0 ab)
      simp [h0]
    · -- `hJ_div`:
      let z := mkSpacetimePt4 s x
      have hx_le_r0 : ‖x‖ ≤ r_0 := by linarith only [hx_lt, hs.1]
      have hz_box : z ∈ K_box := ⟨(s, x), ⟨hs, by simpa using hx_le_r0⟩, rfl⟩
      have hz_cyl : z ∈ U_cyl := hK_box_sub_cyl hz_box
      have hz_sub : z ∈ D.U_sub_tip := by
        rw [D.hU_sub_def]
        refine ⟨?_, ?_, ?_⟩
        · rw [mkSpacetimePt4_zero]; linarith only [hru_lo, hδ_t_pos, hs.1]
        · rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]; linarith only [htop]
        · rw [spatialPart4_mkSpacetimePt4, Metric.mem_ball, dist_zero_right]
          exact lt_of_le_of_lt hx_le_r0 hr0_lt_rx
      rw [hCb_def]
      exact waveFamilyCurrent4_coordDiv_le hU_cyl_open
        (fun a b => ((D.hg_bar_cd a b).of_le (by simp)).contDiffOn)
        (fun q _ => hgbar_sym q) (fun q _ => hgbar_near5 q)
        hMinv_nn hMwave_nn
        (fun ab => ((hu_cd_slab ab).of_le (by simp)).mono hU_cyl_sub_slab)
        hz_cyl (hMinv_bd z hz_box) (hwave_sub z hz_box hz_sub)
    · -- `hJ_out`:
      let ρ := r_0 - 4 * (s - S.s₀)
      have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith only [hRb_pos, hs.2]
      have hnear_s : matL1Norm4 (symPart4 (D.g_bar (mkSpacetimePt4 s x)) - etaMat4) ≤ 1 / 5 := by
        rw [symPart4_eq_self (hgbar_sym _)]; exact hgbar_near5 _
      have hnorm_sq : rweNormSq3 x ≤ (2 * ρ) ^ 2 := by
        rw [rweNormSq3_eq_norm_sq]; nlinarith only [norm_nonneg x, hx_lt, hρ_pos]
      obtain ⟨hξ0, hξ_tl⟩ := outerBall_conormal_timelike hnear_s hρ_pos hnorm_sq
      have hcon := (waveFamilyCurrent4_coercive_and_conormal hnear_s u).2 hξ0
        (le_trans hξ_tl (by nlinarith only [hρ_pos]))
      have hsum_eq :
          (∑ μ : Fin 4,
            (if hμ : μ = 0 then 8 * ρ else 2 * x ⟨μ.val - 1, by omega⟩) *
              J (mkSpacetimePt4 s x) μ) =
          8 * ρ * J (mkSpacetimePt4 s x) 0 +
            ∑ k : Fin 3, (2 * x k) * J (mkSpacetimePt4 s x) (spatialIdx4 k) := by
        have s0 : (1 : Fin 4) = spatialIdx4 0 := rfl
        have s1 : (2 : Fin 4) = spatialIdx4 1 := rfl
        have s2 : (3 : Fin 4) = spatialIdx4 2 := rfl
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, s0, s1, s2,
          spatialIdx4_ne_zero, ↓reduceDIte]
        have i0 : (⟨(spatialIdx4 0).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 0 := rfl
        have i1 : (⟨(spatialIdx4 1).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 1 := rfl
        have i2 : (⟨(spatialIdx4 2).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 2 := rfl
        rw [i0, i1, i2]
        ring
      rwa [← hsum_eq]
    · -- `hJ_top_thick`:
      let K_ann : Set (ℝ × Vec3) :=
        Icc S.s₀ s_top ×ˢ {x : Vec3 | r_exc ≤ ‖x‖ ∧ ‖x‖ ≤ r_0}
      have hAnn_comp : IsCompact {x : Vec3 | r_exc ≤ ‖x‖ ∧ ‖x‖ ≤ r_0} := by
        have heq : {x : Vec3 | r_exc ≤ ‖x‖ ∧ ‖x‖ ≤ r_0} =
            Metric.closedBall (0 : Vec3) r_0 ∩ {x : Vec3 | r_exc ≤ ‖x‖} := by
          ext x; simp [Metric.mem_closedBall, dist_zero_right, and_comm]
        rw [heq]
        exact (isCompact_closedBall (0 : Vec3) r_0).inter_right
          (isClosed_le continuous_const continuous_norm)
      have hKann_comp : IsCompact K_ann := isCompact_Icc.prod hAnn_comp
      have hAnn_sub : {x : Vec3 | r_exc ≤ ‖x‖ ∧ ‖x‖ ≤ r_0} ⊆
          Metric.ball (0 : Vec3) D.r_x \ {0} := by
        intro x hx
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hx.2 hr0_lt_rx
        · simp only [mem_singleton_iff]; intro h0; subst h0; simp at hx; linarith only [hrexc_pos, hx.1]
      let ξ_fn : Vec3 → Fin 4 → ℝ := fun x μ =>
        if hμ : μ = 0 then 1 else - pderiv3 ⟨μ.val - 1, by omega⟩ D.L_trans x
      let F_con : ℝ × Vec3 → ℝ := fun q =>
        dotProduct (ξ_fn q.2) (((D.g_bar (mkSpacetimePt4 q.1 q.2))⁻¹).mulVec (ξ_fn q.2))
      let Ψ_top : ℝ × Vec3 → ℝ := fun q => q.1 - D.L_trans q.2
      have hΨ_cont : ContinuousOn Ψ_top K_ann :=
        continuousOn_fst.sub (hL_cont.comp continuousOn_snd
          fun q hq => (hAnn_sub hq.2).1)
      have hpL_cont : ∀ k : Fin 3,
          ContinuousOn (pderiv3 k D.L_trans) {x : Vec3 | r_exc ≤ ‖x‖ ∧ ‖x‖ ≤ r_0} := by
        intro k
        have hopen_off : IsOpen (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
          Metric.isOpen_ball.sdiff isClosed_singleton
        have hfd : ContinuousOn (fderiv ℝ D.L_trans) (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
          D.hL_off_tip_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)
        exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).continuous.comp_continuousOn
          hfd)).mono hAnn_sub
      have hξ_cont : ∀ μ : Fin 4, ContinuousOn (fun q : ℝ × Vec3 => ξ_fn q.2 μ) K_ann := by
        intro μ
        by_cases hμ : μ = 0
        · subst hμ; exact continuousOn_const
        · dsimp only [ξ_fn]; simp only [hμ, ↓reduceDIte]
          exact ((hpL_cont ⟨μ.val - 1, by omega⟩).comp continuousOn_snd fun q hq => hq.2).neg
      have hF_cont : ContinuousOn F_con K_ann := by
        dsimp only [F_con, dotProduct, Matrix.mulVec]
        refine continuousOn_finsetSum _ fun μ _ => (hξ_cont μ).mul
          (continuousOn_finsetSum _ fun ν _ => ?_)
        exact (((hgbar_inv_cd μ ν).continuous.comp hmk_cont).continuousOn).mul (hξ_cont ν)
      have hF_neg0 : ∀ q ∈ K_ann, Ψ_top q = 0 → F_con q < 0 := by
        rintro ⟨s, x⟩ hq hΨ0
        have hs_eq : s = D.L_trans x := sub_eq_zero.mp hΨ0
        dsimp only [F_con]
        rw [hs_eq]
        exact ((g_bar_spacelike_conormal_neg D).2 x (hAnn_sub hq.2)).2
      obtain ⟨δ_Ψ, hδΨ_pos, hcollar⟩ :=
        exists_thick_collar_of_neg_on_compact hKann_comp hΨ_cont hF_cont hF_neg0
      refine ⟨δ_Ψ, hδΨ_pos, fun s hs x hx_lo hx_hi hΨ_lo hΨ_hi => ?_⟩
      have hx_le_r0 : ‖x‖ ≤ r_0 := by linarith only [hx_hi, hs.1]
      have hF_le : F_con (s, x) ≤ 0 :=
        hcollar (s, x) ⟨hs, hx_lo, hx_le_r0⟩ (by simpa [Ψ_top] using hΨ_lo)
          (by simpa [Ψ_top] using hΨ_hi)
      have hnear_s : matL1Norm4 (symPart4 (D.g_bar (mkSpacetimePt4 s x)) - etaMat4) ≤ 1 / 5 := by
        rw [symPart4_eq_self (hgbar_sym _)]; exact hgbar_near5 _
      have hF_sym :
          dotProduct (ξ_fn x) (((symPart4 (D.g_bar (mkSpacetimePt4 s x)))⁻¹).mulVec (ξ_fn x)) ≤ 0 := by
        rw [symPart4_eq_self (hgbar_sym _)]; exact hF_le
      have hcon := (waveFamilyCurrent4_coercive_and_conormal hnear_s u).2
        (show 0 < ξ_fn x 0 by simp [ξ_fn]) hF_sym
      rw [deriv_const]
      have hsum_eq :
          (∑ μ : Fin 4, ξ_fn x μ * J (mkSpacetimePt4 s x) μ) =
          (1 - 0) * J (mkSpacetimePt4 s x) 0 -
            ∑ k : Fin 3, pderiv3 k D.L_trans x * J (mkSpacetimePt4 s x) (spatialIdx4 k) := by
        have s0 : (1 : Fin 4) = spatialIdx4 0 := rfl
        have s1 : (2 : Fin 4) = spatialIdx4 1 := rfl
        have s2 : (3 : Fin 4) = spatialIdx4 2 := rfl
        dsimp only [ξ_fn]
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, s0, s1, s2,
          spatialIdx4_ne_zero, ↓reduceDIte]
        have i0 : (⟨(spatialIdx4 0).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 0 := rfl
        have i1 : (⟨(spatialIdx4 1).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 1 := rfl
        have i2 : (⟨(spatialIdx4 2).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 2 := rfl
        rw [i0, i1, i2]
        ring
      rwa [← hsum_eq]
  -- Extract strict-subgraph equality `S.g = D.g_bar`:
  have h_strict : ∀ s ∈ Icc S.s₀ s_top, ∀ x : Vec3,
      ‖x‖ < r_0 - 4 * (s - S.s₀) → s < D.L_trans x →
        S.g (mkSpacetimePt4 s x) = D.g_bar (mkSpacetimePt4 s x) := by
    intro s hs x hx_lt htop
    have hJ0 : waveFamilyCurrent4 D.g_bar u (mkSpacetimePt4 s x) 0 = 0 :=
      hJ_zero s hs x hx_lt (by linarith only [htop])
    have hnear_s : matL1Norm4 (symPart4 (D.g_bar (mkSpacetimePt4 s x)) - etaMat4) ≤ 1 / 5 := by
      rw [symPart4_eq_self (hgbar_sym _)]; exact hgbar_near5 _
    have hc := (waveFamilyCurrent4_coercive_and_conormal hnear_s u).1.1
    rw [hJ0] at hc
    have hnn := waveFamilyJetSq_nonneg u (mkSpacetimePt4 s x)
    have hsq0 : waveFamilyJetSq u (mkSpacetimePt4 s x) = 0 :=
      le_antisymm (by linarith only [hc]) hnn
    ext a b
    have h := (jetVec5_component_le_sqrt_waveFamilyJetSq u (a, b) (mkSpacetimePt4 s x)).1
    rw [hsq0, Real.sqrt_zero] at h
    have hu0 : u (a, b) (mkSpacetimePt4 s x) = 0 := abs_nonpos_iff.mp h
    dsimp only [u] at hu0
    linarith only [hu0]
  refine ⟨h_strict, fun hshrink_small => ?_⟩
  -- Part 2a: extend `S.g = D.g_bar` up to `s ≤ D.L_trans x` on `[S.s₀, s_top] × closedBall 0 (r_0 / 2)`:
  have h_upto : ∀ s ∈ Icc S.s₀ s_top, ∀ x : Vec3,
      ‖x‖ ≤ r_0 / 2 → s ≤ D.L_trans x →
        S.g (mkSpacetimePt4 s x) = D.g_bar (mkSpacetimePt4 s x) := by
    intro s hs x hx hle
    by_cases hs0 : s = S.s₀
    · subst hs0; exact S.hg_init x
    · have hs_gt : S.s₀ < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      ext a b
      let τ : ℕ → ℝ := fun n => S.s₀ + (1 - 1 / ((n : ℝ) + 2)) * (s - S.s₀)
      have hτ_tend : Tendsto τ atTop (𝓝 s) := by
        have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa [one_div, Function.comp_def] using
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 : Tendsto (fun n : ℕ => S.s₀ + (1 - 1 / ((n : ℝ) + 2)) * (s - S.s₀))
            atTop (𝓝 (S.s₀ + (1 - 0) * (s - S.s₀))) :=
          tendsto_const_nhds.add ((tendsto_const_nhds.sub h1).mul tendsto_const_nhds)
        simpa [τ] using h2
      have hpt_tend : Tendsto (fun n : ℕ => mkSpacetimePt4 (τ n) x) atTop
          (𝓝 (mkSpacetimePt4 s x)) :=
        (hmk_cont.tendsto (s, x)).comp (hτ_tend.prodMk_nhds tendsto_const_nhds)
      have hpt_eq : ∀ n : ℕ,
          S.g (mkSpacetimePt4 (τ n) x) a b = D.g_bar (mkSpacetimePt4 (τ n) x) a b := by
        intro n
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith only [hn_nn]
        obtain ⟨q_n, hqn_def⟩ : ∃ v : ℝ, v = 1 / ((n : ℝ) + 2) := ⟨_, rfl⟩
        have hfrac_pos : 0 < q_n := hqn_def ▸ div_pos zero_lt_one hn_pos
        have hfrac_lt1 : q_n < 1 := by
          rw [hqn_def, div_lt_one hn_pos]; linarith only [hn_nn]
        have hτ_def : τ n = S.s₀ + (1 - q_n) * (s - S.s₀) := by dsimp only [τ]; rw [hqn_def]
        have hτ_gt : S.s₀ < τ n := by
          rw [hτ_def]; nlinarith only [hs_gt, hfrac_lt1]
        have hτ_lt : τ n < s := by
          rw [hτ_def]; nlinarith only [hs_gt, hfrac_pos]
        have hτ_Icc : τ n ∈ Icc S.s₀ s_top := ⟨hτ_gt.le, le_trans hτ_lt.le hs.2⟩
        have hx_rad : ‖x‖ < r_0 - 4 * (τ n - S.s₀) := by
          have h2 : 4 * (τ n - S.s₀) ≤ 4 * (s_top - S.s₀) := by linarith only [hτ_Icc.2]
          linarith only [hx, h2, hshrink_small, hr0_pos]
        exact congrFun (congrFun (h_strict (τ n) hτ_Icc x hx_rad (lt_of_lt_of_le hτ_lt hle)) a) b
      have hx_le_r0 : ‖x‖ ≤ r_0 := by linarith only [hx, hr0_pos]
      have hz_slab : mkSpacetimePt4 s x ∈ S.U_slab :=
        hK_box_sub_slab ⟨(s, x), ⟨hs, by simpa [Metric.mem_closedBall, dist_zero_right] using hx_le_r0⟩, rfl⟩
      have hS_tend : Tendsto (fun n : ℕ => S.g (mkSpacetimePt4 (τ n) x) a b) atTop
          (𝓝 (S.g (mkSpacetimePt4 s x) a b)) :=
        ((S.hg_cd a b).continuousOn.continuousAt
          (S.hU_slab_open.mem_nhds hz_slab)).tendsto.comp hpt_tend
      have hgb_tend : Tendsto (fun n : ℕ => D.g_bar (mkSpacetimePt4 (τ n) x) a b) atTop
          (𝓝 (D.g_bar (mkSpacetimePt4 s x) a b)) :=
        ((D.hg_bar_cd a b).continuous.tendsto _).comp hpt_tend
      exact tendsto_nhds_unique hS_tend (by simpa only [hpt_eq] using hgb_tend)
  refine ⟨h_upto, fun x hx hL_gt ν => ?_⟩
  -- Part 2b: `C_ν` and `∂_c C_ν` vanish on the open set `Ω_sub` and hence at `(S.s₀, x)` by limit!
  let C_S : SpacetimePt4 → Fin 4 → ℝ := waveGaugeCovec4 S.g P
  let Ω_sub : Set SpacetimePt4 :=
    {z : SpacetimePt4 | z 0 ∈ Ioo S.s₀ s_top ∧
      spatialPart4 z ∈ Metric.ball (0 : Vec3) (r_0 * (3 / 5)) ∧
      z 0 < D.L_trans (spatialPart4 z)}
  have hr35_lt_rx : r_0 * (3 / 5) < D.r_x := by linarith only [hr0_pos, hr0_lt_rx]
  have hΩ_open : IsOpen Ω_sub := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    let U1 : Set SpacetimePt4 :=
      {w : SpacetimePt4 | w 0 ∈ Ioo S.s₀ s_top ∧
        spatialPart4 w ∈ Metric.ball (0 : Vec3) (r_0 * (3 / 5))}
    have hU1_open : IsOpen U1 :=
      (isOpen_Ioo.preimage (coordCLM4 0).continuous).inter
        (Metric.isOpen_ball.preimage hsp_cont)
    have hz_U1 : z ∈ U1 := ⟨hz.1, hz.2.1⟩
    have hgap_cont : ContinuousAt (fun w : SpacetimePt4 => D.L_trans (spatialPart4 w) - w 0) z := by
      have hcL : ContinuousOn (fun w : SpacetimePt4 => D.L_trans (spatialPart4 w)) U1 :=
        hL_cont.comp hsp_cont.continuousOn fun w hw =>
          Metric.ball_subset_ball hr35_lt_rx.le hw.2
      exact (hcL.continuousAt (hU1_open.mem_nhds hz_U1)).sub
        (coordCLM4 0).continuous.continuousAt
    have hgap_pos : 0 < D.L_trans (spatialPart4 z) - z 0 := sub_pos.mpr hz.2.2
    filter_upwards [hU1_open.mem_nhds hz_U1, hgap_cont.eventually (lt_mem_nhds hgap_pos)]
      with w hw1 hw2
    exact ⟨hw1.1, hw1.2, sub_pos.mp hw2⟩
  have hΩ_eq_gbar : ∀ z ∈ Ω_sub, S.g z = D.g_bar z := by
    intro z hz
    have hrad : ‖spatialPart4 z‖ < r_0 - 4 * (z 0 - S.s₀) := by
      have h1 : ‖spatialPart4 z‖ < r_0 * (3 / 5) := by
        simpa [Metric.mem_ball, dist_zero_right] using hz.2.1
      have h2 : 4 * (z 0 - S.s₀) ≤ 4 * (s_top - S.s₀) := by linarith only [hz.1.2]
      linarith only [h1, h2, hshrink_small, hr0_pos]
    simpa [mkSpacetimePt4_eta] using
      h_strict (z 0) ⟨hz.1.1.le, hz.1.2.le⟩ (spatialPart4 z) hrad hz.2.2
  have hCS_zero_on_Ω : ∀ z ∈ Ω_sub, ∀ μ : Fin 4, C_S z μ = 0 := by
    intro z hz μ
    have hev_g : ∀ a b : Fin 4, (fun w => S.g w a b) =ᶠ[nhds z] fun w => D.g_bar w a b := by
      intro a b
      filter_upwards [hΩ_open.mem_nhds hz] with w hw
      exact congrFun (congrFun (hΩ_eq_gbar w hw) a) b
    have hchr_eq : ∀ ρ a b : Fin 4, christoffel4 S.g z ρ a b = christoffel4 D.g_bar z ρ a b := by
      intro ρ a b
      dsimp only [christoffel4]
      rw [hΩ_eq_gbar z hz]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderivE4_eq_of_eventuallyEq a (hev_g b σ),
        pderivE4_eq_of_eventuallyEq b (hev_g a σ),
        pderivE4_eq_of_eventuallyEq σ (hev_g a b)]
    have hCC_eq : ∀ lam : Fin 4,
        contractedChristoffel4 S.g z lam = contractedChristoffel4 D.g_bar z lam := by
      intro lam
      dsimp only [contractedChristoffel4]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hΩ_eq_gbar z hz, hchr_eq lam a b]
    dsimp only [C_S, waveGaugeCovec4, waveGaugeVec4]
    rw [hΩ_eq_gbar z hz]
    have h1 : ∀ lam : Fin 4, contractedChristoffel4 S.g z lam - P z lam =
        contractedChristoffel4 D.g_bar z lam - P z lam :=
      fun lam => by rw [hCC_eq lam]
    simp_rw [h1]
    exact hCcov_gbar0 z μ
  have hdCS_zero_on_Ω : ∀ z ∈ Ω_sub, ∀ c μ : Fin 4,
      pderivE4 c (fun w => C_S w μ) z = 0 := by
    intro z hz c μ
    have hev : (fun w => C_S w μ) =ᶠ[nhds z] fun _ => 0 := by
      filter_upwards [hΩ_open.mem_nhds hz] with w hw using hCS_zero_on_Ω w hw μ
    rw [pderivE4_eq_of_eventuallyEq c hev, pderivE4_const]
  -- Smoothness (`C^∞`) of `C_S · ν` on `S.U_slab`:
  have hCS_cd_slab : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => C_S w ν) S.U_slab := by
    have hdSg_cd : ∀ a μ' σ' : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 a (fun w => S.g w μ' σ')) S.U_slab :=
      fun a μ' σ' => contDiffOn_pderivE4_top S.hU_slab_open (S.hg_cd μ' σ') a
    have hchrS_cd : ∀ lam a b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun w => christoffel4 S.g w lam a b) S.U_slab :=
      fun lam a b => contDiffOn_const.mul (ContDiffOn.sum fun σ _ =>
        (hSg_inv_cd lam σ).mul (((hdSg_cd a b σ).add (hdSg_cd b a σ)).sub (hdSg_cd σ a b)))
    have hCCS_cd : ∀ lam : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun w => contractedChristoffel4 S.g w lam) S.U_slab :=
      fun lam => ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (hSg_inv_cd a b).mul (hchrS_cd lam a b)
    dsimp only [C_S, waveGaugeCovec4, waveGaugeVec4]
    exact ContDiffOn.sum fun lam _ =>
      (S.hg_cd ν lam).mul ((hCCS_cd lam).sub (hP_cd lam).contDiffOn)
  -- Approach `(S.s₀, x)` from inside `Ω_sub` via `τ_n = S.s₀ + gap / (n + 2)`:
  obtain ⟨gap, hgap_def⟩ : ∃ v : ℝ, v = min (s_top - S.s₀) (D.L_trans x - S.s₀) := ⟨_, rfl⟩
  have hgap_pos : 0 < gap := hgap_def ▸ lt_min (sub_pos.mpr hs0_lt_top) (sub_pos.mpr hL_gt)
  have hgap_le1 : gap ≤ s_top - S.s₀ := hgap_def ▸ min_le_left _ _
  have hgap_le2 : gap ≤ D.L_trans x - S.s₀ := hgap_def ▸ min_le_right _ _
  let τ : ℕ → ℝ := fun n => S.s₀ + gap / ((n : ℝ) + 2)
  have hτ_tend : Tendsto τ atTop (𝓝 S.s₀) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ => S.s₀ + gap * ((n : ℝ) + 2)⁻¹)
        atTop (𝓝 (S.s₀ + gap * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
    simpa [τ, div_eq_mul_inv] using h2
  have hpt_tend : Tendsto (fun n : ℕ => mkSpacetimePt4 (τ n) x) atTop
      (𝓝 (mkSpacetimePt4 S.s₀ x)) :=
    (hmk_cont.tendsto (S.s₀, x)).comp (hτ_tend.prodMk_nhds tendsto_const_nhds)
  have hpt_in_Ω : ∀ n : ℕ, mkSpacetimePt4 (τ n) x ∈ Ω_sub := by
    intro n
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith only [hn_nn]
    obtain ⟨d_n, hdn_def⟩ : ∃ v : ℝ, v = gap / ((n : ℝ) + 2) := ⟨_, rfl⟩
    have hdiv_pos : 0 < d_n := hdn_def ▸ div_pos hgap_pos hn_pos
    have hdiv_lt : d_n < gap := by
      rw [hdn_def, div_lt_iff₀ hn_pos]; nlinarith only [hgap_pos, hn_nn]
    have hτ_def : τ n = S.s₀ + d_n := by dsimp only [τ]; rw [hdn_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [mkSpacetimePt4_zero, hτ_def]
      exact ⟨by linarith only [hdiv_pos],
             by linarith only [hdiv_lt, hgap_le1]⟩
    · rw [spatialPart4_mkSpacetimePt4, Metric.mem_ball, dist_zero_right]
      linarith only [hx, hr0_pos]
    · rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, hτ_def]
      linarith only [hdiv_lt, hgap_le2]
  have hz0_slab : mkSpacetimePt4 S.s₀ x ∈ S.U_slab := S.hs₀_mem x
  have hC0 : C_S (mkSpacetimePt4 S.s₀ x) ν = 0 := by
    have ht := ((hCS_cd_slab.continuousOn.continuousAt
      (S.hU_slab_open.mem_nhds hz0_slab)).tendsto).comp hpt_tend
    have ht0 : Tendsto ((fun w => C_S w ν) ∘ fun n : ℕ => mkSpacetimePt4 (τ n) x) atTop (𝓝 0) := by
      have hfn : ((fun w => C_S w ν) ∘ fun n : ℕ => mkSpacetimePt4 (τ n) x) = fun _ => 0 :=
        funext fun n => hCS_zero_on_Ω _ (hpt_in_Ω n) ν
      rw [hfn]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht0
  refine ⟨hC0, fun c => ?_⟩
  have hdCS_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 c (fun w => C_S w ν)) S.U_slab :=
    contDiffOn_pderivE4_top S.hU_slab_open hCS_cd_slab c
  have ht := ((hdCS_cd.continuousOn.continuousAt
    (S.hU_slab_open.mem_nhds hz0_slab)).tendsto).comp hpt_tend
  have ht0 : Tendsto
      ((pderivE4 c (fun w => C_S w ν)) ∘ fun n : ℕ => mkSpacetimePt4 (τ n) x) atTop (𝓝 0) := by
    have hfn : ((pderivE4 c (fun w => C_S w ν)) ∘ fun n : ℕ => mkSpacetimePt4 (τ n) x) =
        fun _ => 0 :=
      funext fun n => hdCS_zero_on_Ω _ (hpt_in_Ω n) c ν
    rw [hfn]; exact tendsto_const_nhds
  exact tendsto_nhds_unique ht ht0

/-! ### 3. Contracted Second Bianchi Wave Equation and Enlarged-Graph Constraint Propagation -/

/-- Covariant derivative `(∇_λ T)_{αβ}(p)` of a `(0, 2)` spacetime tensor field `T`. -/
def covDerivSym2Field4 (g4 T : Sym2Field4) (p : SpacetimePt4) (lam α β : Fin 4) : ℝ :=
  pderivE4 lam (fun q => T q α β) p -
    ∑ κ : Fin 4, (christoffel4 g4 p κ lam α * T p κ β + christoffel4 g4 p κ lam β * T p α κ)

/-- Single-contraction identity `(∇_γ R)^λ_{σλβ} = (∇_γ Ric)_{σβ}` and
`(∇_γ R)^λ_{σβλ} = - (∇_γ Ric)_{σβ}` for any `C³` Lorentzian metric `g4`. -/
lemma sum_covDerivRiemann4_contract_13 {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U)
    (γ σ β : Fin 4) :
    (∑ lam : Fin 4, covDerivRiemann4 g4 p γ lam σ lam β =
      covDerivSym2Field4 g4 (ricci4 g4) p γ σ β) ∧
    (∑ lam : Fin 4, covDerivRiemann4 g4 p γ lam σ β lam =
      - covDerivSym2Field4 g4 (ricci4 g4) p γ σ β) := by
  have hR1 := (contDiffOn_christoffel4_and_riemann4 hU hg4 hlor).2
  have hR_diff : ∀ ρ' σ' α' β' : Fin 4,
      DifferentiableAt ℝ (fun q => riemann4 g4 q ρ' σ' α' β') p :=
    fun ρ' σ' α' β' => differentiableAt_of_contDiffOn hU (by decide) (hR1 ρ' σ' α' β') hp
  have hfirst :
      ∑ lam : Fin 4, covDerivRiemann4 g4 p γ lam σ lam β =
        covDerivSym2Field4 g4 (ricci4 g4) p γ σ β := by
    unfold covDerivRiemann4 covDerivSym2Field4
    rw [Finset.sum_add_distrib]
    have hpd :
        (∑ lam : Fin 4, pderivE4 γ (fun q => riemann4 g4 q lam σ lam β) p) =
          pderivE4 γ (fun q => ricci4 g4 q σ β) p := by
      change _ = pderivE4 γ (fun q => ∑ lam : Fin 4, riemann4 g4 q lam σ lam β) p
      exact (pderivE4_finset_sum Finset.univ (fun lam _ => hR_diff lam σ lam β) γ).symm
    rw [hpd]
    unfold ricci4
    simp only [Fin.sum_univ_four]
    ring
  refine ⟨hfirst, ?_⟩
  have hneg : ∀ lam : Fin 4,
      covDerivRiemann4 g4 p γ lam σ β lam = - covDerivRiemann4 g4 p γ lam σ lam β := by
    intro lam
    have hp_neg :
        pderivE4 γ (fun q => riemann4 g4 q lam σ β lam) p =
          - pderivE4 γ (fun q => riemann4 g4 q lam σ lam β) p := by
      have hfn : (fun q => riemann4 g4 q lam σ β lam) =
          fun q => (-1 : ℝ) * riemann4 g4 q lam σ lam β := by
        ext q; rw [riemann4_skew_right g4 q lam σ β lam]; ring
      rw [hfn, pderivE4_const_mul]; ring
    unfold covDerivRiemann4
    rw [hp_neg]
    have hs : ∀ μ : Fin 4,
        riemann4 g4 p μ σ β lam = - riemann4 g4 p μ σ lam β ∧
        riemann4 g4 p lam μ β lam = - riemann4 g4 p lam μ lam β ∧
        riemann4 g4 p lam σ μ lam = - riemann4 g4 p lam σ lam μ ∧
        riemann4 g4 p lam σ β μ = - riemann4 g4 p lam σ μ β :=
      fun μ => ⟨riemann4_skew_right g4 p μ σ β lam,
                riemann4_skew_right g4 p lam μ β lam,
                riemann4_skew_right g4 p lam σ μ lam,
                riemann4_skew_right g4 p lam σ β μ⟩
    have hsum :
        (∑ μ : Fin 4,
          (christoffel4 g4 p lam γ μ * riemann4 g4 p μ σ β lam -
           christoffel4 g4 p μ γ σ * riemann4 g4 p lam μ β lam -
           christoffel4 g4 p μ γ β * riemann4 g4 p lam σ μ lam -
           christoffel4 g4 p μ γ lam * riemann4 g4 p lam σ β μ)) =
        - (∑ μ : Fin 4,
          (christoffel4 g4 p lam γ μ * riemann4 g4 p μ σ lam β -
           christoffel4 g4 p μ γ σ * riemann4 g4 p lam μ lam β -
           christoffel4 g4 p μ γ lam * riemann4 g4 p lam σ μ β -
           christoffel4 g4 p μ γ β * riemann4 g4 p lam σ lam μ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [(hs μ).1, (hs μ).2.1, (hs μ).2.2.1, (hs μ).2.2.2]
      ring
    rw [hsum]; ring
  simp_rw [hneg, Finset.sum_neg_distrib, hfirst]

/-- **Twice-Contracted Differential Second Bianchi Identity (`twice_contracted_second_bianchi`)**:
For any `C³` Lorentzian metric `g4` on an open set `U` (without assuming `Ric = 0`),
`∑_{α, σ} g^{ασ} (∇_α Ric)_{σβ} - (1 / 2) ∑_{σ, α} g^{σα} (∇_β Ric)_{σα} = 0`. -/
theorem twice_contracted_second_bianchi {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hU : IsOpen U) (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U) {p : SpacetimePt4} (hp : p ∈ U) (β : Fin 4) :
    ∑ α : Fin 4, ∑ σ : Fin 4, (g4 p)⁻¹ α σ * covDerivSym2Field4 g4 (ricci4 g4) p α σ β -
      (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ α : Fin 4,
        (g4 p)⁻¹ σ α * covDerivSym2Field4 g4 (ricci4 g4) p β σ α = 0 := by
  obtain ⟨_, hId, hsym_inv⟩ := g4_mul_inv_of_lorentzian hlor hp
  have hinv_sym : ∀ a b : Fin 4, (g4 p)⁻¹ a b = (g4 p)⁻¹ b a :=
    fun a b => hsym_inv.apply b a
  have hdelta : ∀ a b : Fin 4,
      (∑ μ : Fin 4, (g4 p)⁻¹ a μ * g4 p μ b) = if a = b then 1 else 0 :=
    fun a b => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hId a) b
  -- Once-contracted Bianchi identity:
  have h_once : ∀ σ α : Fin 4,
      ∑ lam : Fin 4, covDerivRiemann4 g4 p lam lam σ α β =
        covDerivSym2Field4 g4 (ricci4 g4) p α σ β -
        covDerivSym2Field4 g4 (ricci4 g4) p β σ α := by
    intro σ α
    have hb :
        (∑ lam : Fin 4, covDerivRiemann4 g4 p lam lam σ α β) +
        (∑ lam : Fin 4, covDerivRiemann4 g4 p α lam σ β lam) +
        (∑ lam : Fin 4, covDerivRiemann4 g4 p β lam σ lam α) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun lam _ =>
        covDerivRiemann4_second_bianchi hU hg4 hlor hp lam lam σ α β
    rw [(sum_covDerivRiemann4_contract_13 hU hg4 hlor hp α σ β).2,
      (sum_covDerivRiemann4_contract_13 hU hg4 hlor hp β σ α).1] at hb
    linarith
  -- Skew-symmetry in the first pair of `covDerivRiemannCov4`:
  have hskew_l : ∀ lam τ σ α : Fin 4,
      covDerivRiemannCov4 g4 p lam τ σ α β = - covDerivRiemannCov4 g4 p lam σ τ α β := by
    intro lam τ σ α
    rw [covDerivRiemannCov4_pair_symm hU hg4 hlor hp lam τ σ α β,
      covDerivRiemannCov4_skew_right g4 p lam α β τ σ,
      covDerivRiemannCov4_pair_symm hU hg4 hlor hp lam α β σ τ]
  -- Express `covDerivRiemann4 g4 p lam lam σ α β` via `covDerivRiemannCov4`:
  have hraise_1 : ∀ lam σ α : Fin 4,
      covDerivRiemann4 g4 p lam lam σ α β =
        ∑ τ : Fin 4, (g4 p)⁻¹ lam τ * covDerivRiemannCov4 g4 p lam τ σ α β := by
    intro lam σ α
    simp_rw [covDerivRiemannCov4_eq_lowered hU hg4 hlor hp lam _ σ α β]
    have h1 :
        (∑ τ : Fin 4, (g4 p)⁻¹ lam τ * ∑ ρ : Fin 4, g4 p τ ρ * covDerivRiemann4 g4 p lam ρ σ α β) =
        ∑ ρ : Fin 4, (∑ τ : Fin 4, (g4 p)⁻¹ lam τ * g4 p τ ρ) *
          covDerivRiemann4 g4 p lam ρ σ α β := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    rw [Finset.sum_eq_single lam]
    · rw [hdelta lam lam]; simp only [↓reduceIte, one_mul]
    · intro ρ _ hρ; rw [hdelta lam ρ]; simp only [hρ.symm, ↓reduceIte, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ lam))
  -- Contract `(σ, α)` on `covDerivRiemannCov4 g4 p lam σ τ α β`:
  have hcontract_13_cov : ∀ lam τ : Fin 4,
      ∑ σ : Fin 4, ∑ α : Fin 4, (g4 p)⁻¹ σ α * covDerivRiemannCov4 g4 p lam σ τ α β =
        covDerivSym2Field4 g4 (ricci4 g4) p lam τ β := by
    intro lam τ
    have h0 :
        (∑ σ : Fin 4, ∑ α : Fin 4, (g4 p)⁻¹ σ α * covDerivRiemannCov4 g4 p lam σ τ α β) =
        ∑ σ : Fin 4, ∑ α : Fin 4,
          (g4 p)⁻¹ σ α * ∑ ρ : Fin 4, g4 p σ ρ * covDerivRiemann4 g4 p lam ρ τ α β :=
      Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => by
        rw [covDerivRiemannCov4_eq_lowered hU hg4 hlor hp lam σ τ α β]
    rw [h0]
    have h1 :
        (∑ σ : Fin 4, ∑ α : Fin 4,
          (g4 p)⁻¹ σ α * ∑ ρ : Fin 4, g4 p σ ρ * covDerivRiemann4 g4 p lam ρ τ α β) =
        ∑ α : Fin 4, ∑ ρ : Fin 4,
          (∑ σ : Fin 4, (g4 p)⁻¹ α σ * g4 p σ ρ) * covDerivRiemann4 g4 p lam ρ τ α β := by
      simp only [Fin.sum_univ_four,
        hinv_sym 0 1, hinv_sym 0 2, hinv_sym 0 3,
        hinv_sym 1 2, hinv_sym 1 3, hinv_sym 2 3]
      ring
    rw [h1]
    have h2 :
        (∑ α : Fin 4, ∑ ρ : Fin 4,
          (∑ σ : Fin 4, (g4 p)⁻¹ α σ * g4 p σ ρ) * covDerivRiemann4 g4 p lam ρ τ α β) =
        ∑ α : Fin 4, covDerivRiemann4 g4 p lam α τ α β := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single α]
      · rw [hdelta α α]; simp only [↓reduceIte, one_mul]
      · intro ρ _ hρ; rw [hdelta α ρ]; simp only [hρ.symm, ↓reduceIte, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ α))
    rw [h2]
    exact (sum_covDerivRiemann4_contract_13 hU hg4 hlor hp lam τ β).1
  -- Combine both expressions for `∑_{σ, α} g^{σα} ∑_λ (∇_λ R)^λ_{σαβ}`:
  have h_lhs :
      (∑ σ : Fin 4, ∑ α : Fin 4, (g4 p)⁻¹ σ α *
        (∑ lam : Fin 4, covDerivRiemann4 g4 p lam lam σ α β)) =
      - ∑ α : Fin 4, ∑ σ : Fin 4, (g4 p)⁻¹ α σ * covDerivSym2Field4 g4 (ricci4 g4) p α σ β := by
    have hstep1 :
        (∑ σ : Fin 4, ∑ α : Fin 4, (g4 p)⁻¹ σ α *
          (∑ lam : Fin 4, covDerivRiemann4 g4 p lam lam σ α β)) =
        ∑ σ : Fin 4, ∑ α : Fin 4, (g4 p)⁻¹ σ α *
          (∑ lam : Fin 4, ∑ τ : Fin 4,
            (g4 p)⁻¹ lam τ * (- covDerivRiemannCov4 g4 p lam σ τ α β)) :=
      Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ => by
        congr 1
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [hraise_1 lam σ α]
        exact Finset.sum_congr rfl fun τ _ => by rw [hskew_l lam τ σ α]
    rw [hstep1]
    have hswap :
        (∑ σ : Fin 4, ∑ α : Fin 4, (g4 p)⁻¹ σ α *
          (∑ lam : Fin 4, ∑ τ : Fin 4,
            (g4 p)⁻¹ lam τ * (- covDerivRiemannCov4 g4 p lam σ τ α β))) =
        - ∑ lam : Fin 4, ∑ τ : Fin 4, (g4 p)⁻¹ lam τ *
          (∑ σ : Fin 4, ∑ α : Fin 4, (g4 p)⁻¹ σ α * covDerivRiemannCov4 g4 p lam σ τ α β) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hswap]
    congr 1
    exact Finset.sum_congr rfl fun lam _ => Finset.sum_congr rfl fun τ _ => by
      rw [hcontract_13_cov lam τ]
  have h_rhs :
      (∑ σ : Fin 4, ∑ α : Fin 4, (g4 p)⁻¹ σ α *
        (∑ lam : Fin 4, covDerivRiemann4 g4 p lam lam σ α β)) =
      (∑ α : Fin 4, ∑ σ : Fin 4, (g4 p)⁻¹ α σ * covDerivSym2Field4 g4 (ricci4 g4) p α σ β) -
      (∑ σ : Fin 4, ∑ α : Fin 4, (g4 p)⁻¹ σ α * covDerivSym2Field4 g4 (ricci4 g4) p β σ α) := by
    simp_rw [h_once]
    simp only [Fin.sum_univ_four,
      hinv_sym 0 1, hinv_sym 0 2, hinv_sym 0 3,
      hinv_sym 1 2, hinv_sym 1 3, hinv_sym 2 3]
    ring
  linarith [h_lhs, h_rhs]

/-- Homogeneous linear `1`-jet remainder in `∇_γ (∇_a C_b)` after extracting `∂_γ ∂_a C_b`. -/
def covDeriv1FormLower4 (g4 : Sym2Field4) (C : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (γ a b : Fin 4) : ℝ :=
  - (∑ ρ : Fin 4,
      (pderivE4 γ (fun q => christoffel4 g4 q ρ a b) p * C p ρ +
       christoffel4 g4 p ρ a b * pderivE4 γ (fun w => C w ρ) p)) -
  (∑ κ : Fin 4,
      (christoffel4 g4 p κ γ a * covDeriv1Form4 g4 C p κ b +
       christoffel4 g4 p κ γ b * covDeriv1Form4 g4 C p a κ))

/-- **Exact Homogeneous Wave Equation for the Wave-Gauge Covector `C = waveGaugeCovec4 g4 P`
(`reducedRicci_zero_gaugeCovec_wave_eq`)**:
When `reducedRicci4 g4 P = 0` on an open set `U` (`g4, P` smooth, `g4` Lorentzian), substituting
`Ric_{ab} = (1 / 2)(∇_a C_b + ∇_b C_a)` into `twice_contracted_second_bianchi` cancels all mixed
`∂_α ∂_β C_σ` derivatives by Clairaut's theorem, leaving `g^{ασ} ∂_α ∂_σ C_β` equal to a
homogeneous linear combination of `(C, ∂C)`. -/
theorem reducedRicci_zero_gaugeCovec_wave_eq {g4 : Sym2Field4} {P : SpacetimePt4 → Fin 4 → ℝ}
    {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    (hP : ∀ lam : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => P p lam) U)
    (hred : ∀ q ∈ U, ∀ α β : Fin 4, reducedRicci4 g4 P q α β = 0)
    {p : SpacetimePt4} (hp : p ∈ U) (β : Fin 4) :
    let C : SpacetimePt4 → Fin 4 → ℝ := waveGaugeCovec4 g4 P
    ∑ α : Fin 4, ∑ σ : Fin 4, (g4 p)⁻¹ α σ * pderivE4 α (pderivE4 σ (fun w => C w β)) p =
      - (∑ α : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ α σ *
            (covDeriv1FormLower4 g4 C p α σ β + covDeriv1FormLower4 g4 C p α β σ)) +
      (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ α : Fin 4,
          (g4 p)⁻¹ σ α *
            (covDeriv1FormLower4 g4 C p β σ α + covDeriv1FormLower4 g4 C p β α σ) := by
  intro C
  have hg4_3 : ∀ α' β' : Fin 4, ContDiffOn ℝ 3 (fun q => g4 q α' β') U :=
    fun α' β' => (hg4 α' β').of_le (by simp)
  have hinv_cd : ∀ α' β' : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (g4 q)⁻¹ α' β') U :=
    contDiffOn_inv_matrix4 hg4 fun q hq => ne_of_lt (hlor.det_neg q hq)
  have hdg_cd : ∀ c a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 c (fun w => g4 w a b)) U :=
    fun c a b => contDiffOn_pderivE4_top hU (hg4 a b) c
  have hchr_cd : ∀ ρ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel4 g4 q ρ a b) U :=
    fun ρ a b => contDiffOn_const.mul (ContDiffOn.sum fun σ' _ =>
      (hinv_cd ρ σ').mul (((hdg_cd a b σ').add (hdg_cd b a σ')).sub (hdg_cd σ' a b)))
  have hCC_cd : ∀ lam : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => contractedChristoffel4 g4 q lam) U :=
    fun lam => ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (hinv_cd a b).mul (hchr_cd lam a b)
  have hC_cd : ∀ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => C q ν) U := fun ν => by
    dsimp only [C, waveGaugeCovec4, waveGaugeVec4]
    exact ContDiffOn.sum fun lam _ => (hg4 ν lam).mul ((hCC_cd lam).sub (hP lam))
  have hdC_cd : ∀ c ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 c (fun w => C w ν)) U :=
    fun c ν => contDiffOn_pderivE4_top hU (hC_cd ν) c
  have hchr_diff : ∀ ρ a b : Fin 4, DifferentiableAt ℝ (fun q => christoffel4 g4 q ρ a b) p :=
    fun ρ a b => differentiableAt_of_contDiffOn hU le_rfl ((hchr_cd ρ a b).of_le (by simp)) hp
  have hC_diff : ∀ ν : Fin 4, DifferentiableAt ℝ (fun q => C q ν) p :=
    fun ν => differentiableAt_of_contDiffOn hU le_rfl ((hC_cd ν).of_le (by simp)) hp
  have hdC_diff : ∀ c ν : Fin 4, DifferentiableAt ℝ (pderivE4 c (fun w => C w ν)) p :=
    fun c ν => differentiableAt_of_contDiffOn hU le_rfl ((hdC_cd c ν).of_le (by simp)) hp
  have hcov_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun q => covDeriv1Form4 g4 C q a b) p :=
    fun a b => (hdC_diff a b).fun_sub
      (DifferentiableAt.fun_sum fun ρ _ => (hchr_diff ρ a b).fun_mul (hC_diff ρ))
  have hric_on_U : ∀ q ∈ U, ∀ a b : Fin 4,
      ricci4 g4 q a b = (1 / 2 : ℝ) * (covDeriv1Form4 g4 C q a b + covDeriv1Form4 g4 C q b a) := by
    intro q hq a b
    have h := hred q hq a b
    dsimp only [reducedRicci4] at h
    dsimp only [C]
    linarith
  have hcov_deriv : ∀ γ a b : Fin 4,
      pderivE4 γ (fun q => covDeriv1Form4 g4 C q a b) p =
        pderivE4 γ (pderivE4 a (fun w => C w b)) p -
        ∑ ρ : Fin 4,
          (pderivE4 γ (fun q => christoffel4 g4 q ρ a b) p * C p ρ +
           christoffel4 g4 p ρ a b * pderivE4 γ (fun w => C w ρ) p) := by
    intro γ a b
    unfold covDeriv1Form4
    rw [pderivE4_sub (hdC_diff a b)
      (DifferentiableAt.fun_sum fun ρ _ => (hchr_diff ρ a b).fun_mul (hC_diff ρ)) γ,
      pderivE4_finset_sum Finset.univ (fun ρ _ => (hchr_diff ρ a b).fun_mul (hC_diff ρ)) γ]
    congr 1
    exact Finset.sum_congr rfl fun ρ _ => pderivE4_mul (hchr_diff ρ a b) (hC_diff ρ) γ
  have hric_covDeriv : ∀ γ a b : Fin 4,
      covDerivSym2Field4 g4 (ricci4 g4) p γ a b =
        (1 / 2 : ℝ) *
          (pderivE4 γ (pderivE4 a (fun w => C w b)) p +
           pderivE4 γ (pderivE4 b (fun w => C w a)) p +
           covDeriv1FormLower4 g4 C p γ a b +
           covDeriv1FormLower4 g4 C p γ b a) := by
    intro γ a b
    have hev : (fun q => ricci4 g4 q a b) =ᶠ[nhds p]
        fun q => (1 / 2 : ℝ) * (covDeriv1Form4 g4 C q a b + covDeriv1Form4 g4 C q b a) := by
      filter_upwards [hU.mem_nhds hp] with q hq using hric_on_U q hq a b
    unfold covDerivSym2Field4
    rw [pderivE4_eq_of_eventuallyEq γ hev, pderivE4_const_mul,
      pderivE4_add (hcov_diff a b) (hcov_diff b a) γ,
      hcov_deriv γ a b, hcov_deriv γ b a]
    simp_rw [hric_on_U p hp _ _]
    unfold covDeriv1FormLower4
    simp only [Fin.sum_univ_four]; ring
  have hcomm_C : ∀ α σ ν : Fin 4,
      pderivE4 α (pderivE4 σ (fun w => C w ν)) p =
        pderivE4 σ (pderivE4 α (fun w => C w ν)) p :=
    fun α σ ν =>
      pderivE4_comm (((hC_cd ν).of_le (by simp)).contDiffAt (hU.mem_nhds hp)) α σ
  obtain ⟨_, _, hsym_inv⟩ := g4_mul_inv_of_lorentzian hlor hp
  have hinv_sym : ∀ a b : Fin 4, (g4 p)⁻¹ a b = (g4 p)⁻¹ b a :=
    fun a b => hsym_inv.apply b a
  have hb := twice_contracted_second_bianchi hU hg4_3 hlor hp β
  simp_rw [hric_covDeriv] at hb
  -- Isolate the principal part and cancel `∂_α ∂_β C_σ - ∂_β ∂_α C_σ = 0`:
  have hcancel :
      (∑ α : Fin 4, ∑ σ : Fin 4,
        (g4 p)⁻¹ α σ * pderivE4 α (pderivE4 β (fun w => C w σ)) p) -
      (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ α : Fin 4,
        (g4 p)⁻¹ σ α *
          (pderivE4 β (pderivE4 σ (fun w => C w α)) p +
           pderivE4 β (pderivE4 α (fun w => C w σ)) p) = 0 := by
    have h1 :
        (∑ σ : Fin 4, ∑ α : Fin 4,
          (g4 p)⁻¹ σ α * pderivE4 β (pderivE4 σ (fun w => C w α)) p) =
        ∑ α : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ α σ * pderivE4 α (pderivE4 β (fun w => C w σ)) p := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [hcomm_C β α σ]
    have h2 :
        (∑ σ : Fin 4, ∑ α : Fin 4,
          (g4 p)⁻¹ σ α * pderivE4 β (pderivE4 α (fun w => C w σ)) p) =
        ∑ α : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ α σ * pderivE4 α (pderivE4 β (fun w => C w σ)) p := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [hinv_sym σ α, hcomm_C β α σ]
    simp_rw [mul_add, Finset.sum_add_distrib, h1, h2]
    ring
  have hsplit_hb :
      (∑ α : Fin 4, ∑ σ : Fin 4,
        (g4 p)⁻¹ α σ *
          ((1 / 2 : ℝ) *
            (pderivE4 α (pderivE4 σ (fun w => C w β)) p +
             pderivE4 α (pderivE4 β (fun w => C w σ)) p +
             covDeriv1FormLower4 g4 C p α σ β +
             covDeriv1FormLower4 g4 C p α β σ))) -
      (1 / 2 : ℝ) * (∑ σ : Fin 4, ∑ α : Fin 4,
        (g4 p)⁻¹ σ α *
          ((1 / 2 : ℝ) *
            (pderivE4 β (pderivE4 σ (fun w => C w α)) p +
             pderivE4 β (pderivE4 α (fun w => C w σ)) p +
             covDeriv1FormLower4 g4 C p β σ α +
             covDeriv1FormLower4 g4 C p β α σ))) =
      (1 / 2 : ℝ) *
        (∑ α : Fin 4, ∑ σ : Fin 4, (g4 p)⁻¹ α σ * pderivE4 α (pderivE4 σ (fun w => C w β)) p) +
      (1 / 2 : ℝ) *
        ((∑ α : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ α σ * pderivE4 α (pderivE4 β (fun w => C w σ)) p) -
         (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ α : Fin 4,
          (g4 p)⁻¹ σ α *
            (pderivE4 β (pderivE4 σ (fun w => C w α)) p +
             pderivE4 β (pderivE4 α (fun w => C w σ)) p)) +
      (1 / 2 : ℝ) *
        (∑ α : Fin 4, ∑ σ : Fin 4,
          (g4 p)⁻¹ α σ *
            (covDeriv1FormLower4 g4 C p α σ β + covDeriv1FormLower4 g4 C p α β σ)) -
      (1 / 4 : ℝ) *
        (∑ σ : Fin 4, ∑ α : Fin 4,
          (g4 p)⁻¹ σ α *
            (covDeriv1FormLower4 g4 C p β σ α + covDeriv1FormLower4 g4 C p β α σ)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit_hb, hcancel] at hb
  linarith only [hb]

/-- Uniform quadratic wave bound `(g^{ασ} ∂_α ∂_σ C_β)² ≤ M_C² * waveFamilyJetSq C_u` on any
compact subset `K_box ⊆ U` of a smooth reduced-Ricci solution `reducedRicci4 g4 P = 0`. -/
lemma reducedRicci_zero_gaugeCovec_wave_bound {g4 : Sym2Field4} {P : SpacetimePt4 → Fin 4 → ℝ}
    {U : Set SpacetimePt4} (hU : IsOpen U)
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    (hP : ∀ lam : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => P p lam) U)
    (hred : ∀ q ∈ U, ∀ α β : Fin 4, reducedRicci4 g4 P q α β = 0)
    {K_box : Set SpacetimePt4} (hK_comp : IsCompact K_box) (hK_sub : K_box ⊆ U) :
    let C_u : Fin 4 → SpacetimePt4 → ℝ := fun ν z => waveGaugeCovec4 g4 P z ν
    ∃ M_C : ℝ, 0 ≤ M_C ∧
      ∀ z ∈ K_box, ∀ β : Fin 4,
        (∑ α : Fin 4, ∑ σ : Fin 4,
          (g4 z)⁻¹ α σ * pderivE4 α (pderivE4 σ (C_u β)) z) ^ 2 ≤
        M_C ^ 2 * waveFamilyJetSq C_u z := by
  intro C_u
  have hinv_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (g4 q)⁻¹ α β) U :=
    contDiffOn_inv_matrix4 hg4 fun q hq => ne_of_lt (hlor.det_neg q hq)
  have hdg_cd : ∀ c a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 c (fun w => g4 w a b)) U :=
    fun c a b => contDiffOn_pderivE4_top hU (hg4 a b) c
  have hchr_cd : ∀ ρ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel4 g4 q ρ a b) U :=
    fun ρ a b => contDiffOn_const.mul (ContDiffOn.sum fun σ' _ =>
      (hinv_cd ρ σ').mul (((hdg_cd a b σ').add (hdg_cd b a σ')).sub (hdg_cd σ' a b)))
  have hdchr_cd : ∀ γ ρ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 γ (fun q => christoffel4 g4 q ρ a b)) U :=
    fun γ ρ a b => contDiffOn_pderivE4_top hU (hchr_cd ρ a b) γ
  let coeffSupFn : SpacetimePt4 → ℝ := fun z =>
    (∑ a : Fin 4, ∑ b : Fin 4, |(g4 z)⁻¹ a b|) +
    (∑ ρ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, |christoffel4 g4 z ρ a b|) +
    (∑ γ : Fin 4, ∑ ρ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
      |pderivE4 γ (fun q => christoffel4 g4 q ρ a b) z|)
  have hcoeff_cont : ContinuousOn coeffSupFn K_box := by
    dsimp only [coeffSupFn]
    refine ((continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
        ((hinv_cd a b).continuousOn.mono hK_sub).abs).add
      (continuousOn_finsetSum _ fun ρ _ => continuousOn_finsetSum _ fun a _ =>
        continuousOn_finsetSum _ fun b _ =>
          ((hchr_cd ρ a b).continuousOn.mono hK_sub).abs)).add
      (continuousOn_finsetSum _ fun γ _ => continuousOn_finsetSum _ fun ρ _ =>
        continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
          ((hdchr_cd γ ρ a b).continuousOn.mono hK_sub).abs)
  obtain ⟨B_c, hBc⟩ := hK_comp.exists_bound_of_continuousOn hcoeff_cont
  obtain ⟨B_max, hBmax_def⟩ : ∃ v : ℝ, v = max B_c 1 := ⟨_, rfl⟩
  have hBmax_pos : 0 < B_max := hBmax_def ▸ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨M_low, hMlow_def⟩ : ∃ v : ℝ, v = 2 * B_max + 2 * B_max * (1 + B_max) := ⟨_, rfl⟩
  obtain ⟨M_C, hMC_def⟩ : ∃ v : ℝ, v = 48 * B_max * M_low := ⟨_, rfl⟩
  have hMC_nn : 0 ≤ M_C := by rw [hMC_def, hMlow_def]; positivity
  refine ⟨M_C, hMC_nn, fun z hz β => ?_⟩
  have hcoeff_le : coeffSupFn z ≤ B_max :=
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBc z hz)).trans
      (hBmax_def ▸ le_max_left _ _)
  obtain ⟨c1, hc1⟩ : ∃ v : ℝ, v = ∑ a : Fin 4, ∑ b : Fin 4, |(g4 z)⁻¹ a b| := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ v : ℝ, v = ∑ ρ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
      |christoffel4 g4 z ρ a b| := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ v : ℝ, v = ∑ γ : Fin 4, ∑ ρ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
      |pderivE4 γ (fun q => christoffel4 g4 q ρ a b) z| := ⟨_, rfl⟩
  have hcsum : c1 + c2 + c3 ≤ B_max := by rw [hc1, hc2, hc3]; exact hcoeff_le
  have hc1_nn : 0 ≤ c1 := by
    rw [hc1]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc2_nn : 0 ≤ c2 := by
    rw [hc2]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc3_nn : 0 ≤ c3 := by
    rw [hc3]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc1_le : c1 ≤ B_max := by linarith only [hcsum, hc2_nn, hc3_nn]
  have hc2_le : c2 ≤ B_max := by linarith only [hcsum, hc1_nn, hc3_nn]
  have hc3_le : c3 ≤ B_max := by linarith only [hcsum, hc1_nn, hc2_nn]
  obtain ⟨V_norm, hV_def⟩ : ∃ v : ℝ, v = Real.sqrt (waveFamilyJetSq C_u z) := ⟨_, rfl⟩
  have hV_nn : 0 ≤ V_norm := hV_def ▸ Real.sqrt_nonneg _
  have hC_le : ∀ ρ : Fin 4, |waveGaugeCovec4 g4 P z ρ| ≤ V_norm :=
    fun ρ => hV_def ▸ (jetVec5_component_le_sqrt_waveFamilyJetSq C_u ρ z).1
  have hdC_le : ∀ γ ρ : Fin 4, |pderivE4 γ (fun w => waveGaugeCovec4 g4 P w ρ) z| ≤ V_norm :=
    fun γ ρ => hV_def ▸ (jetVec5_component_le_sqrt_waveFamilyJetSq C_u ρ z).2 γ
  have hcov_le : ∀ x y : Fin 4,
      |covDeriv1Form4 g4 (waveGaugeCovec4 g4 P) z x y| ≤ (1 + B_max) * V_norm := by
    intro x y
    dsimp only [covDeriv1Form4]
    calc |pderivE4 x (fun q => waveGaugeCovec4 g4 P q y) z -
            ∑ ρ : Fin 4, christoffel4 g4 z ρ x y * waveGaugeCovec4 g4 P z ρ|
        ≤ |pderivE4 x (fun q => waveGaugeCovec4 g4 P q y) z| +
          ∑ ρ : Fin 4, |christoffel4 g4 z ρ x y| * |waveGaugeCovec4 g4 P z ρ| := by
          refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun ρ _ => by rw [abs_mul])
      _ ≤ V_norm + (∑ ρ : Fin 4, |christoffel4 g4 z ρ x y|) * V_norm := by
          rw [Finset.sum_mul]
          exact add_le_add (hdC_le x y)
            (Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hC_le ρ) (abs_nonneg _))
      _ ≤ V_norm + B_max * V_norm := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hV_nn)
          have hle : (∑ ρ : Fin 4, |christoffel4 g4 z ρ x y|) ≤ c2 := by
            rw [hc2]
            exact Finset.sum_le_sum fun ρ _ =>
              fin4_sum2_entry_le (fun a b => abs_nonneg (christoffel4 g4 z ρ a b)) x y
          exact hle.trans hc2_le
      _ = (1 + B_max) * V_norm := by ring
  have hlow_le : ∀ γ a b : Fin 4,
      |covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z γ a b| ≤ M_low * V_norm := by
    intro γ a b
    dsimp only [covDeriv1FormLower4]
    have hsum1 :
        |∑ ρ : Fin 4,
          (pderivE4 γ (fun q => christoffel4 g4 q ρ a b) z * waveGaugeCovec4 g4 P z ρ +
           christoffel4 g4 z ρ a b * pderivE4 γ (fun w => waveGaugeCovec4 g4 P w ρ) z)| ≤
        2 * B_max * V_norm := by
      calc |∑ ρ : Fin 4,
              (pderivE4 γ (fun q => christoffel4 g4 q ρ a b) z * waveGaugeCovec4 g4 P z ρ +
               christoffel4 g4 z ρ a b * pderivE4 γ (fun w => waveGaugeCovec4 g4 P w ρ) z)|
          ≤ ∑ ρ : Fin 4,
              (|pderivE4 γ (fun q => christoffel4 g4 q ρ a b) z| * V_norm +
               |christoffel4 g4 z ρ a b| * V_norm) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hC_le ρ) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (hdC_le γ ρ) (abs_nonneg _))
        _ = ((∑ ρ : Fin 4, |pderivE4 γ (fun q => christoffel4 g4 q ρ a b) z|) +
             (∑ ρ : Fin 4, |christoffel4 g4 z ρ a b|)) * V_norm := by
            rw [Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.sum_mul]
        _ ≤ (B_max + B_max) * V_norm := by
            refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hV_nn
            · have hle : (∑ ρ : Fin 4, |pderivE4 γ (fun q => christoffel4 g4 q ρ a b) z|) ≤ c3 := by
                rw [hc3]
                have h1 : (∑ ρ : Fin 4, |pderivE4 γ (fun q => christoffel4 g4 q ρ a b) z|) ≤
                    ∑ ρ : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4,
                      |pderivE4 γ (fun q => christoffel4 g4 q ρ a' b') z| :=
                  Finset.sum_le_sum fun ρ _ =>
                    fin4_sum2_entry_le
                      (fun a' b' => abs_nonneg (pderivE4 γ (fun q => christoffel4 g4 q ρ a' b') z))
                      a b
                exact h1.trans (Finset.single_le_sum
                  (f := fun γ' : Fin 4 => ∑ ρ : Fin 4, ∑ a' : Fin 4, ∑ b' : Fin 4,
                    |pderivE4 γ' (fun q => christoffel4 g4 q ρ a' b') z|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                    Finset.sum_nonneg fun _ _ => abs_nonneg _)
                  (Finset.mem_univ γ))
              exact hle.trans hc3_le
            · have hle : (∑ ρ : Fin 4, |christoffel4 g4 z ρ a b|) ≤ c2 := by
                rw [hc2]
                exact Finset.sum_le_sum fun ρ _ =>
                  fin4_sum2_entry_le (fun a' b' => abs_nonneg (christoffel4 g4 z ρ a' b')) a b
              exact hle.trans hc2_le
        _ = 2 * B_max * V_norm := by ring
    have hsum2 :
        |∑ κ : Fin 4,
          (christoffel4 g4 z κ γ a * covDeriv1Form4 g4 (waveGaugeCovec4 g4 P) z κ b +
           christoffel4 g4 z κ γ b * covDeriv1Form4 g4 (waveGaugeCovec4 g4 P) z a κ)| ≤
        2 * B_max * (1 + B_max) * V_norm := by
      calc |∑ κ : Fin 4,
              (christoffel4 g4 z κ γ a * covDeriv1Form4 g4 (waveGaugeCovec4 g4 P) z κ b +
               christoffel4 g4 z κ γ b * covDeriv1Form4 g4 (waveGaugeCovec4 g4 P) z a κ)|
          ≤ ∑ κ : Fin 4,
              (|christoffel4 g4 z κ γ a| * ((1 + B_max) * V_norm) +
               |christoffel4 g4 z κ γ b| * ((1 + B_max) * V_norm)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun κ _ => ?_)
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hcov_le κ b) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (hcov_le a κ) (abs_nonneg _))
        _ = ((∑ κ : Fin 4, |christoffel4 g4 z κ γ a|) +
             (∑ κ : Fin 4, |christoffel4 g4 z κ γ b|)) * ((1 + B_max) * V_norm) := by
            simp only [Fin.sum_univ_four]; ring
        _ ≤ (B_max + B_max) * ((1 + B_max) * V_norm) := by
            refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
            · have hle : (∑ κ : Fin 4, |christoffel4 g4 z κ γ a|) ≤ c2 := by
                rw [hc2]
                exact Finset.sum_le_sum fun κ _ =>
                  fin4_sum2_entry_le (fun a' b' => abs_nonneg (christoffel4 g4 z κ a' b')) γ a
              exact hle.trans hc2_le
            · have hle : (∑ κ : Fin 4, |christoffel4 g4 z κ γ b|) ≤ c2 := by
                rw [hc2]
                exact Finset.sum_le_sum fun κ _ =>
                  fin4_sum2_entry_le (fun a' b' => abs_nonneg (christoffel4 g4 z κ a' b')) γ b
              exact hle.trans hc2_le
        _ = 2 * B_max * (1 + B_max) * V_norm := by ring
    have hneg_add :
        |- (∑ ρ : Fin 4,
            (pderivE4 γ (fun q => christoffel4 g4 q ρ a b) z * waveGaugeCovec4 g4 P z ρ +
             christoffel4 g4 z ρ a b * pderivE4 γ (fun w => waveGaugeCovec4 g4 P w ρ) z)) -
          (∑ κ : Fin 4,
            (christoffel4 g4 z κ γ a * covDeriv1Form4 g4 (waveGaugeCovec4 g4 P) z κ b +
             christoffel4 g4 z κ γ b * covDeriv1Form4 g4 (waveGaugeCovec4 g4 P) z a κ))| ≤
        2 * B_max * V_norm + 2 * B_max * (1 + B_max) * V_norm := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      exact add_le_add hsum1 hsum2
    have hrw : 2 * B_max * V_norm + 2 * B_max * (1 + B_max) * V_norm = M_low * V_norm := by
      rw [hMlow_def]; ring
    exact hneg_add.trans_eq hrw
  -- Combine with `reducedRicci_zero_gaugeCovec_wave_eq`:
  have hwave_eq := reducedRicci_zero_gaugeCovec_wave_eq hU hg4 hlor hP hred (hK_sub hz) β
  have hMlow_nn : 0 ≤ M_low := by rw [hMlow_def]; positivity
  have hpart_le : ∀ f : Fin 4 → Fin 4 → ℝ,
      (∀ a b : Fin 4, |f a b| ≤ 2 * M_low * V_norm) →
      |∑ a : Fin 4, ∑ b : Fin 4, (g4 z)⁻¹ a b * f a b| ≤ B_max * (2 * M_low * V_norm) := by
    intro f hf
    calc |∑ a : Fin 4, ∑ b : Fin 4, (g4 z)⁻¹ a b * f a b|
        ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(g4 z)⁻¹ a b| * |f a b| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ => by rw [abs_mul])
      _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(g4 z)⁻¹ a b| * (2 * M_low * V_norm) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hf a b) (abs_nonneg _)
      _ = c1 * (2 * M_low * V_norm) := by
          rw [hc1]; simp_rw [← Finset.sum_mul]
      _ ≤ B_max * (2 * M_low * V_norm) :=
          mul_le_mul_of_nonneg_right hc1_le (by positivity)
  have hp1 := hpart_le
    (fun α σ => covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z α σ β +
      covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z α β σ)
    fun α σ => by
      have h1 := hlow_le α σ β
      have h2 := hlow_le α β σ
      have h3 := abs_add_le
        (covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z α σ β)
        (covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z α β σ)
      linarith only [h1, h2, h3]
  have hp2 := hpart_le
    (fun σ α => covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z β σ α +
      covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z β α σ)
    fun σ α => by
      have h1 := hlow_le β σ α
      have h2 := hlow_le β α σ
      have h3 := abs_add_le
        (covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z β σ α)
        (covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z β α σ)
      linarith only [h1, h2, h3]
  have htot_abs :
      |∑ α : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ α σ * pderivE4 α (pderivE4 σ (C_u β)) z| ≤
      M_C * V_norm := by
    change |∑ α : Fin 4, ∑ σ : Fin 4,
      (g4 z)⁻¹ α σ * pderivE4 α (pderivE4 σ (fun w => waveGaugeCovec4 g4 P w β)) z| ≤ _
    rw [hwave_eq]
    have htri := abs_add_le
      (- (∑ α : Fin 4, ∑ σ : Fin 4,
          (g4 z)⁻¹ α σ *
            (covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z α σ β +
             covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z α β σ)))
      ((1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ α : Fin 4,
          (g4 z)⁻¹ σ α *
            (covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z β σ α +
             covDeriv1FormLower4 g4 (waveGaugeCovec4 g4 P) z β α σ))
    rw [abs_neg, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri
    have hnn : 0 ≤ B_max * M_low * V_norm := by positivity
    have hMC_eq : M_C * V_norm = 48 * (B_max * M_low * V_norm) := by rw [hMC_def]; ring
    have h1' : B_max * (2 * M_low * V_norm) = 2 * (B_max * M_low * V_norm) := by ring
    linarith only [htri, hp1, hp2, hnn, hMC_eq, h1']
  have hsq :
      (∑ α : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ α σ * pderivE4 α (pderivE4 σ (C_u β)) z) ^ 2 ≤
      (M_C * V_norm) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) htot_abs 2
  have hmul_sq : (M_C * V_norm) ^ 2 = M_C ^ 2 * V_norm ^ 2 := by ring
  calc (∑ α : Fin 4, ∑ σ : Fin 4, (g4 z)⁻¹ α σ * pderivE4 α (pderivE4 σ (C_u β)) z) ^ 2
      ≤ M_C ^ 2 * V_norm ^ 2 := hmul_sq ▸ hsq
    _ = M_C ^ 2 * waveFamilyJetSq C_u z := by
        rw [hV_def, Real.sq_sqrt (waveFamilyJetSq_nonneg C_u z)]

/-- Pointwise gradient bound `|pderiv3 k D.L_trans x| ≤ 4 * Λ` off the tip `x ∈ B(0, D.r_x) \ {0}`
from the `4 * Λ`-Lipschitz property of `D.L_trans`. -/
lemma pderiv3_L_trans_abs_le {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    {x : Vec3} (hx : x ∈ Metric.ball (0 : Vec3) D.r_x \ {0}) (k : Fin 3) :
    |pderiv3 k D.L_trans x| ≤ 4 * Λ := by
  have hopen_off : IsOpen (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hL1 : ContDiffOn ℝ (1 : ℕ) D.L_trans (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
    D.hL_off_tip_cd.of_le (by simp)
  have hdiff : DifferentiableAt ℝ D.L_trans x :=
    (hL1.contDiffAt (hopen_off.mem_nhds hx)).differentiableAt one_ne_zero
  have hhd := hasDerivAt_along_basisVec3 k hdiff
  have hsl : Tendsto (fun t : ℝ => |(D.L_trans (x + t • basisVec3 k) - D.L_trans x) / t|)
      (𝓝[>] (0 : ℝ)) (𝓝 |pderiv3 k D.L_trans x|) := by
    have hs := hhd.tendsto_slope_zero_right
    have hs' : Tendsto (fun t : ℝ => (D.L_trans (x + t • basisVec3 k) - D.L_trans x) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (pderiv3 k D.L_trans x)) := by
      simpa [slope_def_field, div_eq_inv_mul] using hs
    exact hs'.abs
  have hx_lt : ‖x‖ < D.r_x := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  have hgap : 0 < D.r_x - ‖x‖ := sub_pos.mpr hx_lt
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |(D.L_trans (x + t • basisVec3 k) - D.L_trans x) / t| ≤ 4 * Λ := by
    filter_upwards [Ioo_mem_nhdsGT hgap] with t ht
    have hbk : ‖basisVec3 k‖ = 1 := by fin_cases k <;> simp [basisVec3]
    have ht_norm : ‖t • basisVec3 k‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le, hbk, mul_one]
    have hx_cl : x ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
    have hxt_cl : x + t • basisVec3 k ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖x + t • basisVec3 k‖ ≤ ‖x‖ + ‖t • basisVec3 k‖ := norm_add_le _ _
      linarith [ht.2, ht_norm, D.hrx_pos]
    have hlip := D.hL_trans_lip (x + t • basisVec3 k) hxt_cl x hx_cl
    rw [add_sub_cancel_left, ht_norm] at hlip
    rw [abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
    exact hlip
  exact le_of_tendsto hsl hev

/-- Algebraic conormal perturbation inequality comparing `ξ_τᵀ G_s_inv ξ_τ` (`ξ_τ = ξ_old + τ e₀`)
against `ξ_oldᵀ G_bar_inv ξ_old` when `G_bar_inv` is symmetric with `(G_bar_inv *ᵥ ξ_old) 0 = -1`
and `G_bar_inv 0 0 = -1`. -/
private lemma sg_conormal_quadratic_perturbation
    {G_s_inv G_bar_inv : Matrix (Fin 4) (Fin 4) ℝ}
    (hbar_sym : G_bar_inv.IsSymm)
    (hbar_00 : G_bar_inv 0 0 = -1)
    {ξ_old : Fin 4 → ℝ} (hξ0 : ξ_old 0 = 1)
    (hbar_mul0 : (G_bar_inv.mulVec ξ_old) 0 = -1)
    {δ_G B_sp : ℝ} (_hδ_nn : 0 ≤ δ_G) (hB_nn : 0 ≤ B_sp)
    (hdiff_G : ∀ μ ν : Fin 4, |G_s_inv μ ν - G_bar_inv μ ν| ≤ δ_G)
    (hsp_bd : ∀ k : Fin 3, |ξ_old (spatialIdx4 k)| ≤ B_sp)
    (τ : ℝ) :
    let ξ_τ : Fin 4 → ℝ := fun μ => if μ = 0 then 1 + τ else ξ_old μ
    dotProduct ξ_τ (G_s_inv.mulVec ξ_τ) ≤
      dotProduct ξ_old (G_bar_inv.mulVec ξ_old) - 2 * τ - τ ^ 2 +
        16 * δ_G * (1 + B_sp + |τ|) ^ 2 := by
  intro ξ_τ
  have hbar_τ :
      dotProduct ξ_τ (G_bar_inv.mulVec ξ_τ) =
        dotProduct ξ_old (G_bar_inv.mulVec ξ_old) - 2 * τ - τ ^ 2 := by
    have hm0 : G_bar_inv 0 0 * ξ_old 0 + G_bar_inv 0 1 * ξ_old 1 +
        G_bar_inv 0 2 * ξ_old 2 + G_bar_inv 0 3 * ξ_old 3 = -1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hbar_mul0
    rw [hξ0, hbar_00,
      hbar_sym.apply 1 0, hbar_sym.apply 2 0, hbar_sym.apply 3 0] at hm0
    have hsp0 : G_bar_inv 1 0 * ξ_old 1 + G_bar_inv 2 0 * ξ_old 2 +
        G_bar_inv 3 0 * ξ_old 3 = 0 := by linarith [hm0]
    dsimp only [dotProduct, Matrix.mulVec, ξ_τ]
    simp only [Fin.sum_univ_four]
    norm_num
    rw [hξ0, hbar_00,
      hbar_sym.apply 1 0, hbar_sym.apply 2 0, hbar_sym.apply 3 0]
    linear_combination 2 * τ * hsp0
  have hξτ_bd : ∀ μ : Fin 4, |ξ_τ μ| ≤ 1 + B_sp + |τ| := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      change |1 + τ| ≤ 1 + B_sp + |τ|
      have h1 := abs_add_le (1 : ℝ) τ
      rw [show |(1 : ℝ)| = 1 by norm_num] at h1
      linarith
    · dsimp only [ξ_τ]; simp only [hμ, ↓reduceIte]
      let k : Fin 3 := ⟨μ.val - 1, by omega⟩
      have hμk : μ = spatialIdx4 k := by ext; dsimp [k, spatialIdx4]; omega
      rw [hμk]
      have hk := hsp_bd k
      linarith [abs_nonneg τ]
  have hpert :
      |dotProduct ξ_τ (G_s_inv.mulVec ξ_τ) - dotProduct ξ_τ (G_bar_inv.mulVec ξ_τ)| ≤
        16 * δ_G * (1 + B_sp + |τ|) ^ 2 := by
    have heq : dotProduct ξ_τ (G_s_inv.mulVec ξ_τ) - dotProduct ξ_τ (G_bar_inv.mulVec ξ_τ) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ξ_τ μ * ((G_s_inv μ ν - G_bar_inv μ ν) * ξ_τ ν) := by
      dsimp only [dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_four]; ring
    rw [heq]
    calc |∑ μ : Fin 4, ∑ ν : Fin 4, ξ_τ μ * ((G_s_inv μ ν - G_bar_inv μ ν) * ξ_τ ν)|
        ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |ξ_τ μ| * (|G_s_inv μ ν - G_bar_inv μ ν| * |ξ_τ ν|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
          rw [abs_mul, abs_mul]
      _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, δ_G * (1 + B_sp + |τ|) ^ 2 := by
          refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
          have hm1 : |ξ_τ μ| * |ξ_τ ν| ≤ (1 + B_sp + |τ|) * (1 + B_sp + |τ|) :=
            mul_le_mul (hξτ_bd μ) (hξτ_bd ν) (abs_nonneg _) (by positivity)
          have hm2 : (|ξ_τ μ| * |ξ_τ ν|) * |G_s_inv μ ν - G_bar_inv μ ν| ≤
              ((1 + B_sp + |τ|) * (1 + B_sp + |τ|)) * δ_G :=
            mul_le_mul hm1 (hdiff_G μ ν) (abs_nonneg _) (by positivity)
          linarith [show ((1 + B_sp + |τ|) * (1 + B_sp + |τ|)) * δ_G =
            δ_G * (1 + B_sp + |τ|) ^ 2 by ring,
            show (|ξ_τ μ| * |ξ_τ ν|) * |G_s_inv μ ν - G_bar_inv μ ν| =
            |ξ_τ μ| * (|G_s_inv μ ν - G_bar_inv μ ν| * |ξ_τ ν|) by ring]
      _ = 16 * δ_G * (1 + B_sp + |τ|) ^ 2 := by simp; ring
  have hle := (abs_le.mp hpert).2
  linarith [hbar_τ, hle]

/-- Uniform time-Lipschitz bound on `(S.g (mkSpacetimePt4 s x))⁻¹` over `[S.s₀, s_top] × closedBall 0 r_1`. -/
private lemma sg_inv_time_lipschitz_on_box {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    (S : PeriodicReducedWaveData4 dev R Λ Φ W A D)
    {s_top r_1 : ℝ}
    (hslab_lo : S.s₀ - S.δ_life < S.s₀) (hslab_hi : s_top < S.s₀ + S.δ_life) :
    ∃ L_inv : ℝ, 0 ≤ L_inv ∧
      ∀ x ∈ Metric.closedBall (0 : Vec3) r_1,
      ∀ s₁ ∈ Icc S.s₀ s_top, ∀ s₂ ∈ Icc S.s₀ s_top, ∀ μ ν : Fin 4,
        |(S.g (mkSpacetimePt4 s₂ x))⁻¹ μ ν - (S.g (mkSpacetimePt4 s₁ x))⁻¹ μ ν| ≤
          L_inv * |s₂ - s₁| := by
  have hSg_inv_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => (S.g z)⁻¹ α β) S.U_slab :=
    contDiffOn_inv_matrix4 S.hg_cd fun z hz => ne_of_lt (S.hg_lorentz.det_neg z hz)
  have hd0_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 0 (fun z => (S.g z)⁻¹ α β)) S.U_slab :=
    fun α β => contDiffOn_pderivE4_top S.hU_slab_open (hSg_inv_cd α β) 0
  have hmk_cont : Continuous (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) := by
    have heq : (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) = fun q =>
        q.1 • basisE4 0 + ∑ j : Fin 3, (q.2 j) • basisE4 (spatialIdx4 j) := by
      funext q; ext ν; rw [mkSpacetimePt4_eq_basis_sum]
    rw [heq]
    exact (continuous_fst.smul continuous_const).add (continuous_finsetSum _ fun j _ =>
      (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).smul continuous_const))
  let K_box : Set SpacetimePt4 :=
    (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) ''
      (Icc S.s₀ s_top ×ˢ Metric.closedBall (0 : Vec3) r_1)
  have hK_comp : IsCompact K_box :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) r_1)).image hmk_cont
  have hK_sub : K_box ⊆ S.U_slab := by
    rintro _ ⟨⟨s, x⟩, ⟨hs, _⟩, rfl⟩
    rw [S.hU_slab_def]
    change (mkSpacetimePt4 s x) 0 ∈ Ioo (S.s₀ - S.δ_life) (S.s₀ + S.δ_life)
    rw [mkSpacetimePt4_zero]
    exact ⟨lt_of_lt_of_le hslab_lo hs.1, lt_of_le_of_lt hs.2 hslab_hi⟩
  have hsum_cont : ContinuousOn
      (fun z : SpacetimePt4 => ∑ μ : Fin 4, ∑ ν : Fin 4,
        |pderivE4 0 (fun w => (S.g w)⁻¹ μ ν) z|) K_box :=
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((hd0_cd μ ν).continuousOn.mono hK_sub).abs
  obtain ⟨B_d0, hBd0⟩ := hK_comp.exists_bound_of_continuousOn hsum_cont
  obtain ⟨L_inv, hLinv_def⟩ : ∃ v : ℝ, v = max B_d0 0 := ⟨_, rfl⟩
  have hLinv_nn : 0 ≤ L_inv := hLinv_def ▸ le_max_right _ _
  refine ⟨L_inv, hLinv_nn, fun x hx s₁ hs₁ s₂ hs₂ μ ν => ?_⟩
  let φ : ℝ → ℝ := fun s => (S.g (mkSpacetimePt4 s x))⁻¹ μ ν
  have hφ_hd : ∀ s ∈ Icc S.s₀ s_top,
      HasDerivAt φ (pderivE4 0 (fun w => (S.g w)⁻¹ μ ν) (mkSpacetimePt4 s x)) s := by
    intro s hs
    have hz_slab : mkSpacetimePt4 s x ∈ S.U_slab := hK_sub ⟨(s, x), ⟨hs, hx⟩, rfl⟩
    have hdiff_z : DifferentiableAt ℝ (fun w => (S.g w)⁻¹ μ ν) (mkSpacetimePt4 s x) :=
      differentiableAt_of_contDiffOn S.hU_slab_open le_rfl ((hSg_inv_cd μ ν).of_le (by simp)) hz_slab
    have hline : HasDerivAt (fun τ : ℝ => mkSpacetimePt4 τ x) (basisE4 0) s := by
      have heq : (fun τ : ℝ => mkSpacetimePt4 τ x) = fun τ =>
          mkSpacetimePt4 0 x + τ • basisE4 0 := by
        funext τ; ext κ
        fin_cases κ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      rw [heq]
      simpa using ((hasDerivAt_id s).smul_const (basisE4 0)).const_add (mkSpacetimePt4 0 x)
    exact hdiff_z.hasFDerivAt.comp_hasDerivAt s hline
  have hφ_bd : ∀ s ∈ Icc S.s₀ s_top, |deriv φ s| ≤ L_inv := by
    intro s hs
    rw [(hφ_hd s hs).deriv]
    have hz_box : mkSpacetimePt4 s x ∈ K_box := ⟨(s, x), ⟨hs, hx⟩, rfl⟩
    have h1 := fin4_sum2_entry_le
      (fun a b => abs_nonneg (pderivE4 0 (fun w => (S.g w)⁻¹ a b) (mkSpacetimePt4 s x))) μ ν
    have h2 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBd0 _ hz_box)
    exact h1.trans (h2.trans (hLinv_def ▸ le_max_left _ _))
  simpa [Real.norm_eq_abs, φ] using
    (convex_Icc S.s₀ s_top).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hφ_hd s hs).differentiableAt)
      (fun s hs => by simpa [Real.norm_eq_abs] using hφ_bd s hs)
      hs₁ hs₂

/-- Stage A (`[S.s₀, s₁]`) thick-collar conormal positivity for `J_C = waveFamilyCurrent4 S.g C_u`
along the linearly tilting graph `s - D.L_trans x = α_A(s) = m₀ * (s - S.s₀)` (`s₁ = -η_s / 2 < 0`). -/
private lemma gaugeCovec_stageA_top_collar {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    (S : PeriodicReducedWaveData4 dev R Λ Φ W A D)
    {η_s s₁ s_top r_1 L_inv c_A m₀ : ℝ}
    (hη_pos : 0 < η_s) (hs0_eq : S.s₀ = -η_s) (hs1_eq : s₁ = -η_s / 2) (hstop_eq : s_top = η_s)
    (hr1_lt_rx : r_1 < D.r_x) (hLinv_nn : 0 ≤ L_inv) (hcA_pos : 0 < c_A)
    (hm0_pos : 0 < m₀) (hm0_le : m₀ ≤ 1 / 4)
    (hm0_small : m₀ * (2 + 16 * L_inv * η_s * (2 + 4 * Λ) ^ 2) ≤ c_A)
    (hslab_lo : S.s₀ - S.δ_life < S.s₀) (hslab_hi : s_top < S.s₀ + S.δ_life)
    (hL_cont : ContinuousOn D.L_trans (Metric.ball (0 : Vec3) D.r_x))
    (hSg_eq_upto : ∀ s ∈ Icc S.s₀ s_top, ∀ x : Vec3,
      ‖x‖ ≤ r_1 → s ≤ D.L_trans x →
        S.g (mkSpacetimePt4 s x) = D.g_bar (mkSpacetimePt4 s x))
    (hLinv_lip : ∀ x ∈ Metric.closedBall (0 : Vec3) r_1,
      ∀ t₁ ∈ Icc S.s₀ s_top, ∀ t₂ ∈ Icc S.s₀ s_top, ∀ μ ν : Fin 4,
        |(S.g (mkSpacetimePt4 t₂ x))⁻¹ μ ν - (S.g (mkSpacetimePt4 t₁ x))⁻¹ μ ν| ≤
          L_inv * |t₂ - t₁|)
    (hFold_le : ∀ x : Vec3, η_s / (8 * Λ) ≤ ‖x‖ → ‖x‖ ≤ r_1 →
      let ξ_old : Fin 4 → ℝ := fun μ =>
        if _ : μ = 0 then 1 else - pderiv3 ⟨μ.val - 1, by omega⟩ D.L_trans x
      dotProduct ξ_old (((D.g_bar (mkSpacetimePt4 (D.L_trans x) x))⁻¹).mulVec ξ_old) ≤ - 2 * c_A)
    (C_u : Fin 4 → SpacetimePt4 → ℝ)
    {r_exc : ℝ} (hrexc_pos : 0 < r_exc) :
    let α_A : ℝ → ℝ := fun s => m₀ * (s - S.s₀)
    let J_C : SpacetimePt4 → Fin 4 → ℝ := waveFamilyCurrent4 S.g C_u
    ∃ δ_Ψ : ℝ, 0 < δ_Ψ ∧
      ∀ s ∈ Icc S.s₀ s₁, ∀ x : Vec3,
        r_exc ≤ ‖x‖ → ‖x‖ ≤ r_1 - 4 * (s - S.s₀) →
        -δ_Ψ ≤ s - D.L_trans x - α_A s → s - D.L_trans x - α_A s ≤ 0 →
          0 ≤ (1 - deriv α_A s) * J_C (mkSpacetimePt4 s x) 0 -
            ∑ k : Fin 3, pderiv3 k D.L_trans x * J_C (mkSpacetimePt4 s x) (spatialIdx4 k) := by
  intro α_A J_C
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hSg_inv_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => (S.g z)⁻¹ α β) S.U_slab :=
    contDiffOn_inv_matrix4 S.hg_cd fun z hz => ne_of_lt (S.hg_lorentz.det_neg z hz)
  have hmk_cont : Continuous (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) := by
    have heq : (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) = fun q =>
        q.1 • basisE4 0 + ∑ j : Fin 3, (q.2 j) • basisE4 (spatialIdx4 j) := by
      funext q; ext ν; rw [mkSpacetimePt4_eq_basis_sum]
    rw [heq]
    exact (continuous_fst.smul continuous_const).add (continuous_finsetSum _ fun j _ =>
      (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).smul continuous_const))
  let Ann : Set Vec3 := {x : Vec3 | r_exc ≤ ‖x‖ ∧ ‖x‖ ≤ r_1}
  let K_ann : Set (ℝ × Vec3) := Icc S.s₀ s₁ ×ˢ Ann
  have hAnn_comp : IsCompact Ann := by
    have heq : Ann = Metric.closedBall (0 : Vec3) r_1 ∩ {x : Vec3 | r_exc ≤ ‖x‖} := by
      ext x; simp [Ann, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [heq]
    exact (isCompact_closedBall (0 : Vec3) r_1).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hKann_comp : IsCompact K_ann := isCompact_Icc.prod hAnn_comp
  have hAnn_sub : Ann ⊆ Metric.ball (0 : Vec3) D.r_x \ {0} := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hx.2 hr1_lt_rx
    · simp only [mem_singleton_iff]; intro h0; subst h0; simp [Ann] at hx; linarith only [hrexc_pos, hx.1]
  have hKann_slab : ∀ q ∈ K_ann, mkSpacetimePt4 q.1 q.2 ∈ S.U_slab := by
    rintro ⟨s, x⟩ ⟨hs, _⟩
    rw [S.hU_slab_def]
    change (mkSpacetimePt4 s x) 0 ∈ Ioo (S.s₀ - S.δ_life) (S.s₀ + S.δ_life)
    rw [mkSpacetimePt4_zero]
    exact ⟨lt_of_lt_of_le hslab_lo hs.1,
           lt_of_le_of_lt (by linarith [hs.2, hs1_eq, hstop_eq, hη_pos]) hslab_hi⟩
  let ξ_old : Vec3 → Fin 4 → ℝ := fun x μ =>
    if _ : μ = 0 then 1 else - pderiv3 ⟨μ.val - 1, by omega⟩ D.L_trans x
  let ξ_A : Vec3 → Fin 4 → ℝ := fun x μ =>
    if μ = 0 then 1 + (-m₀) else ξ_old x μ
  let F_con : ℝ × Vec3 → ℝ := fun q =>
    dotProduct (ξ_A q.2) (((S.g (mkSpacetimePt4 q.1 q.2))⁻¹).mulVec (ξ_A q.2))
  let Ψ_top : ℝ × Vec3 → ℝ := fun q => q.1 - D.L_trans q.2 - α_A q.1
  have hαA_cont : Continuous α_A := continuous_const.mul (continuous_id.sub continuous_const)
  have hΨ_cont : ContinuousOn Ψ_top K_ann :=
    (continuousOn_fst.sub (hL_cont.comp continuousOn_snd fun q hq => (hAnn_sub hq.2).1)).sub
      (hαA_cont.comp continuous_fst).continuousOn
  have hpL_cont : ∀ k : Fin 3, ContinuousOn (pderiv3 k D.L_trans) Ann := by
    intro k
    have hopen_off : IsOpen (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hfd : ContinuousOn (fderiv ℝ D.L_trans) (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
      D.hL_off_tip_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)
    exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).continuous.comp_continuousOn
      hfd)).mono hAnn_sub
  have hξA_cont : ∀ μ : Fin 4, ContinuousOn (fun q : ℝ × Vec3 => ξ_A q.2 μ) K_ann := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ; exact continuousOn_const
    · dsimp only [ξ_A, ξ_old]; simp only [hμ, ↓reduceIte, ↓reduceDIte]
      exact ((hpL_cont ⟨μ.val - 1, by omega⟩).comp continuousOn_snd fun q hq => hq.2).neg
  have hF_cont : ContinuousOn F_con K_ann := by
    dsimp only [F_con, dotProduct, Matrix.mulVec]
    refine continuousOn_finsetSum _ fun μ _ => (hξA_cont μ).mul
      (continuousOn_finsetSum _ fun ν _ => ?_)
    exact (((hSg_inv_cd μ ν).continuousOn.comp hmk_cont.continuousOn hKann_slab)).mul (hξA_cont ν)
  have hF_neg0 : ∀ q ∈ K_ann, Ψ_top q = 0 → F_con q < 0 := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩ hΨ0
    have hsL : s - D.L_trans x = m₀ * (s - S.s₀) := by
      dsimp only [Ψ_top, α_A] at hΨ0; linarith only [hΨ0]
    have huL_eq : D.L_trans x = (1 - m₀) * s + m₀ * S.s₀ := by linarith only [hsL]
    have huL_le_s1 : D.L_trans x ≤ s₁ := by
      rw [huL_eq]; nlinarith only [hm0_pos, hm0_le, hs.1, hs.2, hs0_eq, hs1_eq, hη_pos]
    have huL_Icc : D.L_trans x ∈ Icc S.s₀ s_top :=
      ⟨by rw [huL_eq]; nlinarith only [hm0_pos, hm0_le, hs.1, hs.2],
       by linarith only [huL_le_s1, hs1_eq, hstop_eq, hη_pos]⟩
    have hs_Icc : s ∈ Icc S.s₀ s_top :=
      ⟨hs.1, by linarith only [hs.2, hs1_eq, hstop_eq, hη_pos]⟩
    have hx_2rx : x ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [hx.2, hr1_lt_rx, D.hrx_pos]
    have h0_2rx : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_closedBall, dist_zero_right]; simp [D.hrx_pos.le]
    have hL_lip0 : |D.L_trans x| ≤ 4 * Λ * ‖x‖ := by
      simpa [D.hL_trans_zero, sub_zero] using D.hL_trans_lip x hx_2rx 0 h0_2rx
    have hL_abs_ge : η_s / 2 ≤ |D.L_trans x| := by
      have : D.L_trans x ≤ -η_s / 2 := by linarith only [huL_le_s1, hs1_eq]
      exact le_trans (by linarith) (neg_le_abs _)
    have hx_ge_min : η_s / (8 * Λ) ≤ ‖x‖ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : η_s / 2 ≤ 4 * Λ * ‖x‖ := le_trans hL_abs_ge hL_lip0
      linarith only [h1]
    have hSg_uL : S.g (mkSpacetimePt4 (D.L_trans x) x) = D.g_bar (mkSpacetimePt4 (D.L_trans x) x) :=
      hSg_eq_upto (D.L_trans x) huL_Icc x hx.2 le_rfl
    have hx_cb : x ∈ Metric.closedBall (0 : Vec3) r_1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hdiff_G : ∀ μ ν : Fin 4,
        |(S.g (mkSpacetimePt4 s x))⁻¹ μ ν -
          (D.g_bar (mkSpacetimePt4 (D.L_trans x) x))⁻¹ μ ν| ≤ L_inv * η_s * m₀ := by
      intro μ ν
      rw [← hSg_uL]
      have h1 := hLinv_lip x hx_cb (D.L_trans x) huL_Icc s hs_Icc μ ν
      have hgap_nn : 0 ≤ m₀ * (s - S.s₀) := mul_nonneg hm0_pos.le (sub_nonneg.mpr hs.1)
      have hgap_le : m₀ * (s - S.s₀) ≤ m₀ * η_s :=
        mul_le_mul_of_nonneg_left (by linarith only [hs.2, hs0_eq, hs1_eq, hη_pos]) hm0_pos.le
      rw [hsL, abs_of_nonneg hgap_nn] at h1
      calc |(S.g (mkSpacetimePt4 s x))⁻¹ μ ν - (S.g (mkSpacetimePt4 (D.L_trans x) x))⁻¹ μ ν|
          ≤ L_inv * (m₀ * (s - S.s₀)) := h1
        _ ≤ L_inv * (m₀ * η_s) := mul_le_mul_of_nonneg_left hgap_le hLinv_nn
        _ = L_inv * η_s * m₀ := by ring
    let z_L := mkSpacetimePt4 (D.L_trans x) x
    have hbar_sym : ((D.g_bar z_L)⁻¹).IsSymm :=
      (g4_mul_inv_of_lorentzian D.hg_bar_lorentz (Set.mem_univ z_L)).2.2
    have hbar_00 : (D.g_bar z_L)⁻¹ 0 0 = -1 := by
      rw [(g_bar_spacelike_conormal_neg D).1 z_L]; exact mkSyncMetric4_zero_zero _ z_L
    have hbar_mul0 : (((D.g_bar z_L)⁻¹).mulVec (ξ_old x)) 0 = -1 :=
      ((g_bar_spacelike_conormal_neg D).2 x (hAnn_sub hx)).1 z_L
    have hsp_bd : ∀ k : Fin 3, |ξ_old x (spatialIdx4 k)| ≤ 4 * Λ := by
      intro k
      have hk_ne : spatialIdx4 k ≠ 0 := spatialIdx4_ne_zero k
      have hk_idx : (⟨(spatialIdx4 k).val - 1, by omega⟩ : Fin 3) = k := by
        ext; dsimp [spatialIdx4]
      dsimp only [ξ_old]; simp only [hk_ne, ↓reduceDIte, hk_idx, abs_neg]
      exact pderiv3_L_trans_abs_le D (hAnn_sub hx) k
    have hpert := sg_conormal_quadratic_perturbation
      (G_s_inv := (S.g (mkSpacetimePt4 s x))⁻¹) (G_bar_inv := (D.g_bar z_L)⁻¹)
      hbar_sym hbar_00 (show ξ_old x 0 = 1 by simp [ξ_old]) hbar_mul0
      (by positivity : 0 ≤ L_inv * η_s * m₀) (by positivity : 0 ≤ 4 * Λ)
      hdiff_G hsp_bd (-m₀)
    have hsq_le : (1 + 4 * Λ + |-m₀|) ^ 2 ≤ (2 + 4 * Λ) ^ 2 := by
      rw [abs_neg, abs_of_pos hm0_pos]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hm0_le]) 2
    have hquad_le :
        16 * (L_inv * η_s * m₀) * (1 + 4 * Λ + |-m₀|) ^ 2 ≤
          16 * L_inv * η_s * (2 + 4 * Λ) ^ 2 * m₀ := by
      have hm := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 16 * (L_inv * η_s * m₀))
      linarith [show 16 * (L_inv * η_s * m₀) * (2 + 4 * Λ) ^ 2 =
        16 * L_inv * η_s * (2 + 4 * Λ) ^ 2 * m₀ by ring]
    have hFold_x : dotProduct (ξ_old x) (((D.g_bar z_L)⁻¹).mulVec (ξ_old x)) ≤ - 2 * c_A :=
      hFold_le x hx_ge_min hx.2
    have hm0_sq_nn : 0 ≤ (-m₀) ^ 2 := sq_nonneg (-m₀)
    change dotProduct (ξ_A x) (((S.g (mkSpacetimePt4 s x))⁻¹).mulVec (ξ_A x)) < 0
    have hle_tot :
        dotProduct (ξ_A x) (((S.g (mkSpacetimePt4 s x))⁻¹).mulVec (ξ_A x)) ≤ - c_A := by
      have hlin : - 2 * c_A - 2 * (-m₀) + 16 * L_inv * η_s * (2 + 4 * Λ) ^ 2 * m₀ =
          - 2 * c_A + m₀ * (2 + 16 * L_inv * η_s * (2 + 4 * Λ) ^ 2) := by ring
      linarith only [hpert, hquad_le, hFold_x, hm0_sq_nn, hlin, hm0_small]
    linarith only [hle_tot, hcA_pos]
  obtain ⟨δ_Ψ, hδΨ_pos, hcollar⟩ :=
    exists_thick_collar_of_neg_on_compact hKann_comp hΨ_cont hF_cont hF_neg0
  refine ⟨δ_Ψ, hδΨ_pos, fun s hs x hx_lo hx_hi hΨ_lo hΨ_hi => ?_⟩
  have hx_le_r1 : ‖x‖ ≤ r_1 := by linarith only [hx_hi, hs.1]
  have hq_mem : (s, x) ∈ K_ann := ⟨hs, hx_lo, hx_le_r1⟩
  have hF_le : F_con (s, x) ≤ 0 :=
    hcollar (s, x) hq_mem (by simpa [Ψ_top] using hΨ_lo) (by simpa [Ψ_top] using hΨ_hi)
  let z := mkSpacetimePt4 s x
  have hz_slab : z ∈ S.U_slab := hKann_slab (s, x) hq_mem
  have hSg_sym : (S.g z).IsSymm := S.hg_lorentz.symm z hz_slab
  have hnear_s : matL1Norm4 (symPart4 (S.g z) - etaMat4) ≤ 1 / 5 := by
    rw [symPart4_eq_self hSg_sym]
    exact le_trans (S.hg_near_mink z hz_slab) (by norm_num)
  have hF_sym : dotProduct (ξ_A x) (((symPart4 (S.g z))⁻¹).mulVec (ξ_A x)) ≤ 0 := by
    rw [symPart4_eq_self hSg_sym]; exact hF_le
  have hξA0_pos : 0 < ξ_A x 0 := by
    change 0 < 1 + (-m₀); linarith only [hm0_le]
  have hcon := (waveFamilyCurrent4_coercive_and_conormal hnear_s C_u).2 hξA0_pos hF_sym
  have hαA_deriv : deriv α_A s = m₀ := by
    have hd : HasDerivAt α_A (m₀ * 1) s := by
      simpa [α_A] using ((hasDerivAt_id s).sub_const S.s₀).const_mul m₀
    rw [hd.deriv, mul_one]
  rw [hαA_deriv]
  have hsum_eq :
      (∑ μ : Fin 4, ξ_A x μ * J_C z μ) =
      (1 - m₀) * J_C z 0 -
        ∑ k : Fin 3, pderiv3 k D.L_trans x * J_C z (spatialIdx4 k) := by
    have s0 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have s1 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have s2 : (3 : Fin 4) = spatialIdx4 2 := rfl
    dsimp only [ξ_A, ξ_old]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, s0, s1, s2,
      spatialIdx4_ne_zero, ↓reduceIte, ↓reduceDIte]
    have i0 : (⟨(spatialIdx4 0).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 0 := rfl
    have i1 : (⟨(spatialIdx4 1).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 1 := rfl
    have i2 : (⟨(spatialIdx4 2).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 2 := rfl
    rw [i0, i1, i2]; ring
  rwa [← hsum_eq]

/-- Stage B (`[s₁, s_top]`) thick-collar conormal positivity for `J_C = waveFamilyCurrent4 S.g C_u`
along the exponentially decaying enlarged graph `s - D.L_trans x = α_B(s) = α_1 * exp(-K₁(s - s₁))`
uniformly across the tip (`s₁ < 0 < s_top`). -/
private lemma gaugeCovec_stageB_top_collar {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    (S : PeriodicReducedWaveData4 dev R Λ Φ W A D)
    {s₁ s_top r_1 L_inv α_1 K₁ : ℝ}
    (hs0_lt_s1 : S.s₀ < s₁) (_hs1_lt_top : s₁ < s_top)
    (hr1_lt_rx : r_1 < D.r_x) (hLinv_nn : 0 ≤ L_inv)
    (hα1_pos : 0 < α_1) (hα1_le_gap : α_1 ≤ (s₁ - S.s₀) / 4)
    (hα1_Linv : 32 * L_inv * α_1 ≤ 1)
    (hK1_def : K₁ = 16 * L_inv * (1 + 4 * Λ) ^ 2 + 1)
    (hslab_lo : S.s₀ - S.δ_life < S.s₀) (hslab_hi : s_top < S.s₀ + S.δ_life)
    (hL_cont : ContinuousOn D.L_trans (Metric.ball (0 : Vec3) D.r_x))
    (hSg_eq_upto : ∀ s ∈ Icc S.s₀ s_top, ∀ x : Vec3,
      ‖x‖ ≤ r_1 → s ≤ D.L_trans x →
        S.g (mkSpacetimePt4 s x) = D.g_bar (mkSpacetimePt4 s x))
    (hLinv_lip : ∀ x ∈ Metric.closedBall (0 : Vec3) r_1,
      ∀ t₁ ∈ Icc S.s₀ s_top, ∀ t₂ ∈ Icc S.s₀ s_top, ∀ μ ν : Fin 4,
        |(S.g (mkSpacetimePt4 t₂ x))⁻¹ μ ν - (S.g (mkSpacetimePt4 t₁ x))⁻¹ μ ν| ≤
          L_inv * |t₂ - t₁|)
    (C_u : Fin 4 → SpacetimePt4 → ℝ)
    {r_exc : ℝ} (hrexc_pos : 0 < r_exc) :
    let α_B : ℝ → ℝ := fun s => α_1 * Real.exp (- K₁ * (s - s₁))
    let J_C : SpacetimePt4 → Fin 4 → ℝ := waveFamilyCurrent4 S.g C_u
    ∃ δ_Ψ : ℝ, 0 < δ_Ψ ∧
      ∀ s ∈ Icc s₁ s_top, ∀ x : Vec3,
        r_exc ≤ ‖x‖ → ‖x‖ ≤ r_1 - 4 * (s - S.s₀) →
        -δ_Ψ ≤ s - D.L_trans x - α_B s → s - D.L_trans x - α_B s ≤ 0 →
          0 ≤ (1 - deriv α_B s) * J_C (mkSpacetimePt4 s x) 0 -
            ∑ k : Fin 3, pderiv3 k D.L_trans x * J_C (mkSpacetimePt4 s x) (spatialIdx4 k) := by
  intro α_B J_C
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hK1_pos : 0 < K₁ := by rw [hK1_def]; positivity
  have hSg_inv_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => (S.g z)⁻¹ α β) S.U_slab :=
    contDiffOn_inv_matrix4 S.hg_cd fun z hz => ne_of_lt (S.hg_lorentz.det_neg z hz)
  have hmk_cont : Continuous (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) := by
    have heq : (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) = fun q =>
        q.1 • basisE4 0 + ∑ j : Fin 3, (q.2 j) • basisE4 (spatialIdx4 j) := by
      funext q; ext ν; rw [mkSpacetimePt4_eq_basis_sum]
    rw [heq]
    exact (continuous_fst.smul continuous_const).add (continuous_finsetSum _ fun j _ =>
      (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).smul continuous_const))
  let Ann : Set Vec3 := {x : Vec3 | r_exc ≤ ‖x‖ ∧ ‖x‖ ≤ r_1}
  let K_ann : Set (ℝ × Vec3) := Icc s₁ s_top ×ˢ Ann
  have hAnn_comp : IsCompact Ann := by
    have heq : Ann = Metric.closedBall (0 : Vec3) r_1 ∩ {x : Vec3 | r_exc ≤ ‖x‖} := by
      ext x; simp [Ann, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [heq]
    exact (isCompact_closedBall (0 : Vec3) r_1).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hKann_comp : IsCompact K_ann := isCompact_Icc.prod hAnn_comp
  have hAnn_sub : Ann ⊆ Metric.ball (0 : Vec3) D.r_x \ {0} := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hx.2 hr1_lt_rx
    · simp only [mem_singleton_iff]; intro h0; subst h0; simp [Ann] at hx; linarith only [hrexc_pos, hx.1]
  have hKann_slab : ∀ q ∈ K_ann, mkSpacetimePt4 q.1 q.2 ∈ S.U_slab := by
    rintro ⟨s, x⟩ ⟨hs, _⟩
    rw [S.hU_slab_def]
    change (mkSpacetimePt4 s x) 0 ∈ Ioo (S.s₀ - S.δ_life) (S.s₀ + S.δ_life)
    rw [mkSpacetimePt4_zero]
    exact ⟨lt_trans hslab_lo (lt_of_lt_of_le hs0_lt_s1 hs.1),
           lt_of_le_of_lt hs.2 hslab_hi⟩
  let ξ_old : Vec3 → Fin 4 → ℝ := fun x μ =>
    if _ : μ = 0 then 1 else - pderiv3 ⟨μ.val - 1, by omega⟩ D.L_trans x
  let ξ_B : ℝ → Vec3 → Fin 4 → ℝ := fun s x μ =>
    if μ = 0 then 1 + K₁ * α_B s else ξ_old x μ
  let F_con : ℝ × Vec3 → ℝ := fun q =>
    dotProduct (ξ_B q.1 q.2) (((S.g (mkSpacetimePt4 q.1 q.2))⁻¹).mulVec (ξ_B q.1 q.2))
  let Ψ_top : ℝ × Vec3 → ℝ := fun q => q.1 - D.L_trans q.2 - α_B q.1
  have hαB_cont : Continuous α_B :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hΨ_cont : ContinuousOn Ψ_top K_ann :=
    (continuousOn_fst.sub (hL_cont.comp continuousOn_snd fun q hq => (hAnn_sub hq.2).1)).sub
      (hαB_cont.comp continuous_fst).continuousOn
  have hpL_cont : ∀ k : Fin 3, ContinuousOn (pderiv3 k D.L_trans) Ann := by
    intro k
    have hopen_off : IsOpen (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hfd : ContinuousOn (fderiv ℝ D.L_trans) (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
      D.hL_off_tip_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)
    exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).continuous.comp_continuousOn
      hfd)).mono hAnn_sub
  have hξB_cont : ∀ μ : Fin 4, ContinuousOn (fun q : ℝ × Vec3 => ξ_B q.1 q.2 μ) K_ann := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      dsimp only [ξ_B]; simp only [↓reduceIte]
      exact continuousOn_const.add (continuousOn_const.mul (hαB_cont.comp continuous_fst).continuousOn)
    · dsimp only [ξ_B, ξ_old]; simp only [hμ, ↓reduceIte, ↓reduceDIte]
      exact ((hpL_cont ⟨μ.val - 1, by omega⟩).comp continuousOn_snd fun q hq => hq.2).neg
  have hF_cont : ContinuousOn F_con K_ann := by
    dsimp only [F_con, dotProduct, Matrix.mulVec]
    refine continuousOn_finsetSum _ fun μ _ => (hξB_cont μ).mul
      (continuousOn_finsetSum _ fun ν _ => ?_)
    exact (((hSg_inv_cd μ ν).continuousOn.comp hmk_cont.continuousOn hKann_slab)).mul (hξB_cont ν)
  have hαB_bounds : ∀ s ∈ Icc s₁ s_top, 0 < α_B s ∧ α_B s ≤ α_1 := by
    intro s hs
    dsimp only [α_B]
    refine ⟨mul_pos hα1_pos (Real.exp_pos _), ?_⟩
    have hexp_le : Real.exp (- K₁ * (s - s₁)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hK1_pos, hs.1])
    exact le_trans (mul_le_mul_of_nonneg_left hexp_le hα1_pos.le) (by rw [mul_one])
  have hF_neg0 : ∀ q ∈ K_ann, Ψ_top q = 0 → F_con q < 0 := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩ hΨ0
    obtain ⟨hαs_pos, hαs_le⟩ := hαB_bounds s hs
    have hsL : s - D.L_trans x = α_B s := by
      dsimp only [Ψ_top] at hΨ0; linarith only [hΨ0]
    have huL_eq : D.L_trans x = s - α_B s := by linarith only [hsL]
    have huL_Icc : D.L_trans x ∈ Icc S.s₀ s_top := by
      rw [huL_eq]
      exact ⟨by linarith only [hs.1, hαs_le, hα1_le_gap, hs0_lt_s1],
             by linarith only [hs.2, hαs_pos]⟩
    have hs_Icc : s ∈ Icc S.s₀ s_top := ⟨le_trans hs0_lt_s1.le hs.1, hs.2⟩
    have hSg_uL : S.g (mkSpacetimePt4 (D.L_trans x) x) = D.g_bar (mkSpacetimePt4 (D.L_trans x) x) :=
      hSg_eq_upto (D.L_trans x) huL_Icc x hx.2 le_rfl
    have hx_cb : x ∈ Metric.closedBall (0 : Vec3) r_1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hdiff_G : ∀ μ ν : Fin 4,
        |(S.g (mkSpacetimePt4 s x))⁻¹ μ ν -
          (D.g_bar (mkSpacetimePt4 (D.L_trans x) x))⁻¹ μ ν| ≤ L_inv * α_B s := by
      intro μ ν
      rw [← hSg_uL]
      have h1 := hLinv_lip x hx_cb (D.L_trans x) huL_Icc s hs_Icc μ ν
      rwa [hsL, abs_of_pos hαs_pos] at h1
    let z_L := mkSpacetimePt4 (D.L_trans x) x
    have hbar_sym : ((D.g_bar z_L)⁻¹).IsSymm :=
      (g4_mul_inv_of_lorentzian D.hg_bar_lorentz (Set.mem_univ z_L)).2.2
    have hbar_00 : (D.g_bar z_L)⁻¹ 0 0 = -1 := by
      rw [(g_bar_spacelike_conormal_neg D).1 z_L]; exact mkSyncMetric4_zero_zero _ z_L
    obtain ⟨hbar_mul0_all, hFold_neg⟩ := (g_bar_spacelike_conormal_neg D).2 x (hAnn_sub hx)
    have hsp_bd : ∀ k : Fin 3, |ξ_old x (spatialIdx4 k)| ≤ 4 * Λ := by
      intro k
      have hk_ne : spatialIdx4 k ≠ 0 := spatialIdx4_ne_zero k
      have hk_idx : (⟨(spatialIdx4 k).val - 1, by omega⟩ : Fin 3) = k := by
        ext; dsimp [spatialIdx4]
      dsimp only [ξ_old]; simp only [hk_ne, ↓reduceDIte, hk_idx, abs_neg]
      exact pderiv3_L_trans_abs_le D (hAnn_sub hx) k
    obtain ⟨τ, hτ_def⟩ : ∃ v : ℝ, v = K₁ * α_B s := ⟨_, rfl⟩
    have hτ_pos : 0 < τ := hτ_def ▸ mul_pos hK1_pos hαs_pos
    have hpert := sg_conormal_quadratic_perturbation
      (G_s_inv := (S.g (mkSpacetimePt4 s x))⁻¹) (G_bar_inv := (D.g_bar z_L)⁻¹)
      hbar_sym hbar_00 (show ξ_old x 0 = 1 by simp [ξ_old]) (hbar_mul0_all z_L)
      (mul_nonneg hLinv_nn hαs_pos.le) (by positivity : 0 ≤ 4 * Λ)
      hdiff_G hsp_bd τ
    have hsq_split : (1 + 4 * Λ + |τ|) ^ 2 ≤ 2 * (1 + 4 * Λ) ^ 2 + 2 * τ ^ 2 := by
      rw [abs_of_pos hτ_pos]
      nlinarith [sq_nonneg ((1 + 4 * Λ) - τ)]
    have hquad_le :
        16 * (L_inv * α_B s) * (1 + 4 * Λ + |τ|) ^ 2 ≤
          32 * L_inv * (1 + 4 * Λ) ^ 2 * α_B s + (32 * L_inv * α_B s) * τ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsq_split (by positivity : 0 ≤ 16 * (L_inv * α_B s))
      linarith [show 16 * (L_inv * α_B s) * (2 * (1 + 4 * Λ) ^ 2 + 2 * τ ^ 2) =
        32 * L_inv * (1 + 4 * Λ) ^ 2 * α_B s + (32 * L_inv * α_B s) * τ ^ 2 by ring]
    have h32_le1 : 32 * L_inv * α_B s ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hαs_le (by positivity)) hα1_Linv
    have hτ2_term : (32 * L_inv * α_B s) * τ ^ 2 ≤ τ ^ 2 := by
      nlinarith only [h32_le1, sq_nonneg τ]
    have hK_cancel : - 2 * τ + 32 * L_inv * (1 + 4 * Λ) ^ 2 * α_B s = - 2 * α_B s := by
      rw [hτ_def, hK1_def]; ring
    change dotProduct (ξ_B s x) (((S.g (mkSpacetimePt4 s x))⁻¹).mulVec (ξ_B s x)) < 0
    have hξ_eq : ξ_B s x = fun μ => if μ = 0 then 1 + τ else ξ_old x μ := by
      funext μ; dsimp only [ξ_B]; rw [hτ_def]
    rw [hξ_eq]
    linarith only [hpert, hquad_le, hτ2_term, hK_cancel, hFold_neg, hαs_pos]
  obtain ⟨δ_Ψ, hδΨ_pos, hcollar⟩ :=
    exists_thick_collar_of_neg_on_compact hKann_comp hΨ_cont hF_cont hF_neg0
  refine ⟨δ_Ψ, hδΨ_pos, fun s hs x hx_lo hx_hi hΨ_lo hΨ_hi => ?_⟩
  have hx_le_r1 : ‖x‖ ≤ r_1 := by linarith only [hx_hi, hs0_lt_s1, hs.1]
  have hq_mem : (s, x) ∈ K_ann := ⟨hs, hx_lo, hx_le_r1⟩
  have hF_le : F_con (s, x) ≤ 0 :=
    hcollar (s, x) hq_mem (by simpa [Ψ_top] using hΨ_lo) (by simpa [Ψ_top] using hΨ_hi)
  let z := mkSpacetimePt4 s x
  have hz_slab : z ∈ S.U_slab := hKann_slab (s, x) hq_mem
  have hSg_sym : (S.g z).IsSymm := S.hg_lorentz.symm z hz_slab
  have hnear_s : matL1Norm4 (symPart4 (S.g z) - etaMat4) ≤ 1 / 5 := by
    rw [symPart4_eq_self hSg_sym]
    exact le_trans (S.hg_near_mink z hz_slab) (by norm_num)
  have hF_sym : dotProduct (ξ_B s x) (((symPart4 (S.g z))⁻¹).mulVec (ξ_B s x)) ≤ 0 := by
    rw [symPart4_eq_self hSg_sym]; exact hF_le
  have hξB0_pos : 0 < ξ_B s x 0 := by
    change 0 < 1 + K₁ * α_B s
    have hαs_pos := (hαB_bounds s hs).1
    nlinarith only [hK1_pos, hαs_pos]
  have hcon := (waveFamilyCurrent4_coercive_and_conormal hnear_s C_u).2 hξB0_pos hF_sym
  have hαB_deriv : deriv α_B s = - K₁ * α_B s := by
    have h1 : HasDerivAt (fun τ : ℝ => - K₁ * (τ - s₁)) (- K₁ * 1) s := by
      simpa using ((hasDerivAt_id s).sub_const s₁).const_mul (- K₁)
    have h2 : HasDerivAt α_B (α_1 * (Real.exp (- K₁ * (s - s₁)) * (- K₁ * 1))) s :=
      (h1.exp).const_mul α_1
    rw [h2.deriv]; dsimp only [α_B]; ring
  rw [hαB_deriv]
  have hsum_eq :
      (∑ μ : Fin 4, ξ_B s x μ * J_C z μ) =
      (1 - (- K₁ * α_B s)) * J_C z 0 -
        ∑ k : Fin 3, pderiv3 k D.L_trans x * J_C z (spatialIdx4 k) := by
    have s0 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have s1 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have s2 : (3 : Fin 4) = spatialIdx4 2 := rfl
    dsimp only [ξ_B, ξ_old]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, s0, s1, s2,
      spatialIdx4_ne_zero, ↓reduceIte, ↓reduceDIte]
    have i0 : (⟨(spatialIdx4 0).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 0 := rfl
    have i1 : (⟨(spatialIdx4 1).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 1 := rfl
    have i2 : (⟨(spatialIdx4 2).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 2 := rfl
    rw [i0, i1, i2]; ring
  rwa [← hsum_eq]

/-- **Enlarged-Graph Constraint Propagation Across the Tip (`reduced_wave_satisfies_vacuum_near_tip`)**:
Selects an initial slice `s₀ = -η_s < 0` close enough to `0` so the periodic reduced-Ricci wave
solution `S : PeriodicReducedWaveData4 dev R Λ Φ W A D` exists across `[s₀, η_s]`, agrees with
`D.g_bar` on `{u ≤ D.L_trans x}`, and propagates `waveGaugeCovec4 S.g (prescribedGaugeVec4 D.g_bar) = 0`
into an open ball `Metric.ball (0 : SpacetimePt4) r_vac` around the tip `(0, 0)`, proving full
nonlinear 4D Einstein vacuum `SatisfiesEinsteinVacuum4 S.g (Metric.ball 0 r_vac)`. -/
theorem reduced_wave_satisfies_vacuum_near_tip {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A) :
    ∃ (S : PeriodicReducedWaveData4 dev R Λ Φ W A D) (r_vac : ℝ),
      0 < r_vac ∧
      r_vac ≤ D.r_x / 4 ∧
      r_vac ≤ D.r_u / 4 ∧
      Metric.ball (0 : SpacetimePt4) r_vac ⊆ S.U_slab ∧
      SatisfiesEinsteinVacuum4 S.g (Metric.ball (0 : SpacetimePt4) r_vac) ∧
      (∀ z ∈ Metric.ball (0 : SpacetimePt4) r_vac,
        z 0 ≤ D.L_trans (spatialPart4 z) → S.g z = D.g_bar z) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  obtain ⟨δ_life, hδ_pos, _hδ_le_ru, hslice⟩ := exists_periodic_reduced_wave_at_slice D
  obtain ⟨r_0, hr0_def⟩ : ∃ v : ℝ, v = D.r_x / 2 := ⟨_, rfl⟩
  obtain ⟨r_1, hr1_def⟩ : ∃ v : ℝ, v = r_0 / 2 := ⟨_, rfl⟩
  have hr0_pos : 0 < r_0 := by rw [hr0_def]; linarith [D.hrx_pos]
  have hr1_pos : 0 < r_1 := by rw [hr1_def]; linarith [hr0_pos]
  have hr0_lt_rx : r_0 < D.r_x := by rw [hr0_def]; linarith [D.hrx_pos]
  have hr1_lt_r0 : r_1 < r_0 := by rw [hr1_def]; linarith [hr0_pos]
  have hr1_lt_rx : r_1 < D.r_x := lt_trans hr1_lt_r0 hr0_lt_rx
  obtain ⟨η_s, hη_def⟩ : ∃ v : ℝ,
      v = min (D.r_u / 16) (min (δ_life / 8) (r_0 / (128 * Λ))) := ⟨_, rfl⟩
  have hη_pos : 0 < η_s := by
    rw [hη_def]
    exact lt_min (by linarith [D.hru_pos])
      (lt_min (by linarith [hδ_pos]) (div_pos hr0_pos (by positivity)))
  have hη_le_ru : η_s ≤ D.r_u / 16 := hη_def ▸ min_le_left _ _
  have hη_le_δ : η_s ≤ δ_life / 8 := hη_def ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le_r0Λ : η_s ≤ r_0 / (128 * Λ) :=
    hη_def ▸ le_trans (min_le_right _ _) (min_le_right _ _)
  have h128Λ_η : η_s * (128 * Λ) ≤ r_0 :=
    (le_div_iff₀ (by positivity : 0 < 128 * Λ)).mp hη_le_r0Λ
  have h256_η : 256 * η_s ≤ r_0 := by nlinarith only [h128Λ_η, hΛ, hη_pos]
  have hs0_lo : - min (D.r_u / 4) (δ_life / 2) ≤ -η_s :=
    neg_le_neg (le_min (by linarith [hη_le_ru, D.hru_pos]) (by linarith [hη_le_δ, hδ_pos]))
  obtain ⟨S, hS_δ, hS_s0⟩ := hslice (-η_s) (by linarith [hη_pos]) hs0_lo
  obtain ⟨s_top, hstop_def⟩ : ∃ v : ℝ, v = η_s := ⟨_, rfl⟩
  obtain ⟨s₁, hs1_def⟩ : ∃ v : ℝ, v = -η_s / 2 := ⟨_, rfl⟩
  obtain ⟨δ_t, hδt_def⟩ : ∃ v : ℝ, v = min (D.r_u / 16) (δ_life / 8) := ⟨_, rfl⟩
  have hδt_pos : 0 < δ_t := by
    rw [hδt_def]; exact lt_min (by linarith [D.hru_pos]) (by linarith [hδ_pos])
  have hδt_le_ru : δ_t ≤ D.r_u / 16 := hδt_def ▸ min_le_left _ _
  have hδt_le_δ : δ_t ≤ δ_life / 8 := hδt_def ▸ min_le_right _ _
  have hs0_lt_s1 : S.s₀ < s₁ := by linarith only [hS_s0, hs1_def, hη_pos]
  have hs1_lt_top : s₁ < s_top := by linarith only [hs1_def, hstop_def, hη_pos]
  have hstop_pos : 0 < s_top := by linarith only [hstop_def, hη_pos]
  have hRb_r0_pos : 0 < r_0 - 4 * (s_top - S.s₀) := by
    linarith only [hS_s0, hstop_def, h256_η, hr0_pos]
  have hRb_r1_pos : 0 < r_1 - 4 * (s_top - S.s₀) := by
    linarith only [hr1_def, hS_s0, hstop_def, h256_η, hr0_pos]
  have hshrink_small : 4 * (s_top - S.s₀) ≤ r_0 / 4 := by
    linarith only [hS_s0, hstop_def, h256_η, hr0_pos]
  have hslab_lo_t : S.s₀ - S.δ_life < S.s₀ - δ_t := by
    linarith only [hS_δ, hδt_le_δ, hδ_pos]
  have hslab_hi_t : s_top + δ_t < S.s₀ + S.δ_life := by
    linarith only [hS_s0, hS_δ, hstop_def, hη_le_δ, hδt_le_δ, hδ_pos]
  have hslab_lo : S.s₀ - S.δ_life < S.s₀ := by linarith only [hslab_lo_t, hδt_pos]
  have hslab_hi : s_top < S.s₀ + S.δ_life := by linarith only [hslab_hi_t, hδt_pos]
  have hru_lo : -D.r_u < S.s₀ - δ_t := by
    linarith only [hS_s0, hη_le_ru, hδt_le_ru, D.hru_pos]
  -- Old-subgraph metric agreement and initial vanishing of `(C, ∂C)`:
  obtain ⟨hSg_eq_upto_r0, hC_init_r0⟩ :=
    (reduced_wave_eq_gbar_on_old_subgraph hΛ D S hstop_pos hδt_pos hr0_pos hr0_lt_rx
      hRb_r0_pos hslab_lo_t hslab_hi_t hru_lo).2 hshrink_small
  have hSg_eq_upto : ∀ s ∈ Icc S.s₀ s_top, ∀ x : Vec3,
      ‖x‖ ≤ r_1 → s ≤ D.L_trans x →
        S.g (mkSpacetimePt4 s x) = D.g_bar (mkSpacetimePt4 s x) :=
    fun s hs x hx hle => hSg_eq_upto_r0 s hs x (hr1_def ▸ hx) hle
  let P : SpacetimePt4 → Fin 4 → ℝ := prescribedGaugeVec4 D.g_bar
  obtain ⟨hP_cd, _, _⟩ :=
    prescribedGaugeVec4_smooth_and_periodic D.hg_bar_cd D.hg_bar_lorentz D.hg_bar_per
  let C_u : Fin 4 → SpacetimePt4 → ℝ := fun ν z => waveGaugeCovec4 S.g P z ν
  have hC_init_zero : ∀ x : Vec3, ‖x‖ ≤ r_1 → S.s₀ < D.L_trans x → ∀ ν : Fin 4,
      C_u ν (mkSpacetimePt4 S.s₀ x) = 0 ∧
      ∀ c : Fin 4, pderivE4 c (C_u ν) (mkSpacetimePt4 S.s₀ x) = 0 :=
    fun x hx hgt ν => hC_init_r0 x (hr1_def ▸ hx) hgt ν
  -- Continuity of `D.L_trans` on `ball 0 D.r_x`:
  have hL_cont : ContinuousOn D.L_trans (Metric.ball (0 : Vec3) D.r_x) := by
    refine Metric.continuousOn_iff.mpr fun x hx ε hε => ?_
    refine ⟨min (D.r_x - ‖x‖) (ε / (4 * Λ + 1)),
      lt_min (by rw [Metric.mem_ball, dist_zero_right] at hx; linarith) (div_pos hε (by positivity)),
      fun y hy hdist => ?_⟩
    have hx_cl : x ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
    have hy_cl : y ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
    rw [Real.dist_eq]
    have hlip := D.hL_trans_lip y hy_cl x hx_cl
    rw [← dist_eq_norm] at hlip
    have hd_lt : dist y x < ε / (4 * Λ + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hm : (4 * Λ) * dist y x < (4 * Λ + 1) * (ε / (4 * Λ + 1)) := by
      nlinarith [dist_nonneg (x := y) (y := x), hΛ_pos, hd_lt]
    rw [mul_div_cancel₀ _ (by positivity)] at hm
    linarith
  have hL_cont_r0 : ContinuousOn D.L_trans (Metric.ball (0 : Vec3) r_0) :=
    hL_cont.mono (Metric.ball_subset_ball hr0_lt_rx.le)
  have hL_cd_r0 : ContDiffOn ℝ (⊤ : ℕ∞) D.L_trans (Metric.ball (0 : Vec3) r_0 \ {0}) :=
    D.hL_off_tip_cd.mono (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hr0_lt_rx.le))
  -- Regularity, wave bound, and divergence bound for `J_C = waveFamilyCurrent4 S.g C_u`:
  have hmk_cont : Continuous (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) := by
    have heq : (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) = fun q =>
        q.1 • basisE4 0 + ∑ j : Fin 3, (q.2 j) • basisE4 (spatialIdx4 j) := by
      funext q; ext ν; rw [mkSpacetimePt4_eq_basis_sum]
    rw [heq]
    exact (continuous_fst.smul continuous_const).add (continuous_finsetSum _ fun j _ =>
      (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).smul continuous_const))
  let U_cyl1 : Set SpacetimePt4 :=
    {z : SpacetimePt4 | z 0 ∈ Ioo (S.s₀ - δ_t) (s_top + δ_t) ∧
      spatialPart4 z ∈ Metric.ball (0 : Vec3) r_0}
  have hU_cyl1_open : IsOpen U_cyl1 :=
    (isOpen_Ioo.preimage (coordCLM4 0).continuous).inter
      (Metric.isOpen_ball.preimage continuous_spatialPart4)
  have hU_cyl1_sub_slab : U_cyl1 ⊆ S.U_slab := by
    intro z hz; rw [S.hU_slab_def]
    exact ⟨lt_trans hslab_lo_t hz.1.1, lt_trans hz.1.2 hslab_hi_t⟩
  let K_box1 : Set SpacetimePt4 :=
    (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) ''
      (Icc S.s₀ s_top ×ˢ Metric.closedBall (0 : Vec3) r_1)
  have hK_box1_comp : IsCompact K_box1 :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) r_1)).image hmk_cont
  have hK_box1_sub_cyl1 : K_box1 ⊆ U_cyl1 := by
    rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mkSpacetimePt4_zero]; exact ⟨by linarith [hs.1, hδt_pos], by linarith [hs.2, hδt_pos]⟩
    · rw [spatialPart4_mkSpacetimePt4]; exact Metric.closedBall_subset_ball hr1_lt_r0 hx
  have hK_box1_sub_slab : K_box1 ⊆ S.U_slab := hK_box1_sub_cyl1.trans hU_cyl1_sub_slab
  have hSg_inv_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => (S.g z)⁻¹ α β) S.U_slab :=
    contDiffOn_inv_matrix4 S.hg_cd fun z hz => ne_of_lt (S.hg_lorentz.det_neg z hz)
  have hdSg_cd : ∀ c a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 c (fun w => S.g w a b)) S.U_slab :=
    fun c a b => contDiffOn_pderivE4_top S.hU_slab_open (S.hg_cd a b) c
  have hchrS_cd : ∀ ρ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 S.g z ρ a b) S.U_slab :=
    fun ρ a b => contDiffOn_const.mul (ContDiffOn.sum fun σ' _ =>
      (hSg_inv_cd ρ σ').mul (((hdSg_cd a b σ').add (hdSg_cd b a σ')).sub (hdSg_cd σ' a b)))
  have hCCS_cd : ∀ lam : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => contractedChristoffel4 S.g z lam) S.U_slab :=
    fun lam => ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (hSg_inv_cd a b).mul (hchrS_cd lam a b)
  have hCu_cd : ∀ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (C_u ν) S.U_slab := fun ν => by
    dsimp only [C_u, waveGaugeCovec4, waveGaugeVec4]
    exact ContDiffOn.sum fun lam _ =>
      (S.hg_cd ν lam).mul ((hCCS_cd lam).sub (hP_cd lam).contDiffOn)
  let J_C : SpacetimePt4 → Fin 4 → ℝ := waveFamilyCurrent4 S.g C_u
  have hJC_cd : ∀ μ : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun z => J_C z μ) U_cyl1 := fun μ =>
    contDiffOn_one_waveFamilyCurrent4 hU_cyl1_open
      (fun a b => ((S.hg_cd a b).of_le (by simp)).mono hU_cyl1_sub_slab)
      (fun z hz => S.hg_lorentz.symm z (hU_cyl1_sub_slab hz))
      (fun z hz => le_trans (S.hg_near_mink z (hU_cyl1_sub_slab hz)) (by norm_num))
      (fun ν => ((hCu_cd ν).of_le (by simp)).mono hU_cyl1_sub_slab) μ
  obtain ⟨M_C, hMC_nn, hMC_wave⟩ :=
    reducedRicci_zero_gaugeCovec_wave_bound S.hU_slab_open S.hg_cd S.hg_lorentz
      (fun lam => (hP_cd lam).contDiffOn) S.hg_reduced_ricci hK_box1_comp hK_box1_sub_slab
  have hdSginv_cd : ∀ m a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 m (fun w => (S.g w)⁻¹ a b)) S.U_slab :=
    fun m a b => contDiffOn_pderivE4_top S.hU_slab_open (hSg_inv_cd a b) m
  have hdSginv_cont : ContinuousOn
      (fun z : SpacetimePt4 =>
        ∑ m : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          |pderivE4 m (fun w => (S.g w)⁻¹ a b) z|) K_box1 :=
    continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun a _ =>
      continuousOn_finsetSum _ fun b _ => ((hdSginv_cd m a b).continuousOn.mono hK_box1_sub_slab).abs
  obtain ⟨B_dSinv, hBdSinv⟩ := hK_box1_comp.exists_bound_of_continuousOn hdSginv_cont
  obtain ⟨M_invS, hMinvS_def⟩ : ∃ v : ℝ, v = max B_dSinv 0 := ⟨_, rfl⟩
  have hMinvS_nn : 0 ≤ M_invS := hMinvS_def ▸ le_max_right _ _
  have hMinvS_bd : ∀ z ∈ K_box1, ∀ m a b : Fin 4,
      |pderivE4 m (fun w => (S.g w)⁻¹ a b) z| ≤ M_invS := by
    intro z hz m a b
    have h1 := fin4_sum3_entry_le
      (fun m' a' b' => abs_nonneg (pderivE4 m' (fun w => (S.g w)⁻¹ a' b') z)) m a b
    have h2 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hBdSinv z hz)
    exact h1.trans (h2.trans (hMinvS_def ▸ le_max_left _ _))
  obtain ⟨C_bulk, hCb_def⟩ : ∃ v : ℝ,
      v = 4 * (1 + (Fintype.card (Fin 4) : ℝ) * M_C + 20 * M_invS) := ⟨_, rfl⟩
  have hCb_nn : 0 ≤ C_bulk := by rw [hCb_def]; positivity
  -- Shared positivity, divergence, and outer-ball outflow properties for `J_C` across `[S.s₀, s_top]`:
  have hJC0_nn_all : ∀ s ∈ Icc S.s₀ s_top, ∀ x : Vec3, ‖x‖ ≤ r_1 →
      0 ≤ J_C (mkSpacetimePt4 s x) 0 := by
    intro s hs x hx
    let z := mkSpacetimePt4 s x
    have hz_slab : z ∈ S.U_slab :=
      hK_box1_sub_slab ⟨(s, x), ⟨hs, by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩, rfl⟩
    have hsym : (S.g z).IsSymm := S.hg_lorentz.symm z hz_slab
    have hnear_s : matL1Norm4 (symPart4 (S.g z) - etaMat4) ≤ 1 / 5 := by
      rw [symPart4_eq_self hsym]; exact le_trans (S.hg_near_mink z hz_slab) (by norm_num)
    exact le_trans (mul_nonneg (by norm_num) (waveFamilyJetSq_nonneg C_u z))
      (waveFamilyCurrent4_coercive_and_conormal hnear_s C_u).1.1
  have hJC_div_all : ∀ s ∈ Icc S.s₀ s_top, ∀ x : Vec3, ‖x‖ ≤ r_1 →
      (∑ μ : Fin 4, pderivE4 μ (fun w => J_C w μ) (mkSpacetimePt4 s x)) ≤
        C_bulk * J_C (mkSpacetimePt4 s x) 0 := by
    intro s hs x hx
    let z := mkSpacetimePt4 s x
    have hz_box : z ∈ K_box1 :=
      ⟨(s, x), ⟨hs, by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩, rfl⟩
    rw [hCb_def]
    exact waveFamilyCurrent4_coordDiv_le hU_cyl1_open
      (fun a b => ((S.hg_cd a b).of_le (by simp)).mono hU_cyl1_sub_slab)
      (fun q hq => S.hg_lorentz.symm q (hU_cyl1_sub_slab hq))
      (fun q hq => le_trans (S.hg_near_mink q (hU_cyl1_sub_slab hq)) (by norm_num))
      hMinvS_nn hMC_nn
      (fun ν => ((hCu_cd ν).of_le (by simp)).mono hU_cyl1_sub_slab)
      (hK_box1_sub_cyl1 hz_box) (hMinvS_bd z hz_box) (hMC_wave z hz_box)
  have hJC_out_all : ∀ s ∈ Icc S.s₀ s_top, ∀ x : Vec3,
      ‖x‖ < r_1 - 4 * (s - S.s₀) →
        0 ≤ 8 * (r_1 - 4 * (s - S.s₀)) * J_C (mkSpacetimePt4 s x) 0 +
          ∑ k : Fin 3, (2 * x k) * J_C (mkSpacetimePt4 s x) (spatialIdx4 k) := by
    intro s hs x hx_lt
    let ρ := r_1 - 4 * (s - S.s₀)
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith only [hRb_r1_pos, hs.2]
    have hx_le : ‖x‖ ≤ r_1 := by linarith only [hx_lt, hs.1]
    let z := mkSpacetimePt4 s x
    have hz_slab : z ∈ S.U_slab :=
      hK_box1_sub_slab ⟨(s, x), ⟨hs, by simpa [Metric.mem_closedBall, dist_zero_right] using hx_le⟩, rfl⟩
    have hsym : (S.g z).IsSymm := S.hg_lorentz.symm z hz_slab
    have hnear_s : matL1Norm4 (symPart4 (S.g z) - etaMat4) ≤ 1 / 5 := by
      rw [symPart4_eq_self hsym]; exact le_trans (S.hg_near_mink z hz_slab) (by norm_num)
    have hnorm_sq : rweNormSq3 x ≤ (2 * ρ) ^ 2 := by
      rw [rweNormSq3_eq_norm_sq]; nlinarith only [norm_nonneg x, hx_lt, hρ_pos]
    obtain ⟨hξ0, hξ_tl⟩ := outerBall_conormal_timelike hnear_s hρ_pos hnorm_sq
    have hcon := (waveFamilyCurrent4_coercive_and_conormal hnear_s C_u).2 hξ0
      (le_trans hξ_tl (by nlinarith only [hρ_pos]))
    have hsum_eq :
        (∑ μ : Fin 4,
          (if _ : μ = 0 then 8 * ρ else 2 * x ⟨μ.val - 1, by omega⟩) * J_C z μ) =
        8 * ρ * J_C z 0 +
          ∑ k : Fin 3, (2 * x k) * J_C z (spatialIdx4 k) := by
      have s0 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have s1 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have s2 : (3 : Fin 4) = spatialIdx4 2 := rfl
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, s0, s1, s2,
        spatialIdx4_ne_zero, ↓reduceDIte]
      have i0 : (⟨(spatialIdx4 0).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 0 := rfl
      have i1 : (⟨(spatialIdx4 1).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 1 := rfl
      have i2 : (⟨(spatialIdx4 2).val - 1, by dsimp [spatialIdx4]; omega⟩ : Fin 3) = 2 := rfl
      rw [i0, i1, i2]; ring
    rwa [← hsum_eq]
  -- Uniform time-Lipschitz constant `L_inv` for `(S.g)⁻¹` on `[S.s₀, s_top] × closedBall 0 r_1`:
  obtain ⟨L_inv, hLinv_nn, hLinv_lip⟩ :=
    sg_inv_time_lipschitz_on_box S (s_top := s_top) (r_1 := r_1) hslab_lo hslab_hi
  -- Stage A (`[S.s₀, s₁]`): lift the zero-region of `J_C` strictly above `D.L_trans x` at `s = s₁`!
  let A_sp : Set Vec3 := {x : Vec3 | η_s / (8 * Λ) ≤ ‖x‖ ∧ ‖x‖ ≤ r_1}
  have hAsp_comp : IsCompact A_sp := by
    have heq : A_sp = Metric.closedBall (0 : Vec3) r_1 ∩ {x : Vec3 | η_s / (8 * Λ) ≤ ‖x‖} := by
      ext x; simp [A_sp, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [heq]
    exact (isCompact_closedBall (0 : Vec3) r_1).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hAsp_sub : A_sp ⊆ Metric.ball (0 : Vec3) D.r_x \ {0} := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hx.2 hr1_lt_rx
    · simp only [mem_singleton_iff]; intro h0; subst h0; simp [A_sp] at hx
      linarith [div_pos hη_pos (by positivity : 0 < 8 * Λ), hx.1]
  have hAsp_ne : A_sp.Nonempty := by
    refine ⟨r_1 • basisVec3 0, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hr1_pos.le,
        show ‖basisVec3 0‖ = 1 by simp [basisVec3], mul_one]
      have h1 : η_s / (8 * Λ) ≤ η_s / 1 :=
        div_le_div_of_nonneg_left hη_pos.le zero_lt_one (by linarith only [hΛ])
      linarith only [h1, h256_η, hr1_def, hη_pos]
    · rw [norm_smul, Real.norm_of_nonneg hr1_pos.le,
        show ‖basisVec3 0‖ = 1 by simp [basisVec3], mul_one]
  let ξ_old : Vec3 → Fin 4 → ℝ := fun x μ =>
    if _ : μ = 0 then 1 else - pderiv3 ⟨μ.val - 1, by omega⟩ D.L_trans x
  let F_old : Vec3 → ℝ := fun x =>
    dotProduct (ξ_old x) (((D.g_bar (mkSpacetimePt4 (D.L_trans x) x))⁻¹).mulVec (ξ_old x))
  have hgbar_inv_cd : ∀ α β : Fin 4,
      ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => (D.g_bar z)⁻¹ α β) := fun α β =>
    contDiffOn_univ.mp
      (contDiffOn_inv_matrix4 (fun a b => (D.hg_bar_cd a b).contDiffOn)
        (fun z _ => ne_of_lt (D.hg_bar_lorentz.det_neg z trivial)) α β)
  have hFold_cont : ContinuousOn F_old A_sp := by
    have hopen_off : IsOpen (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hfd : ContinuousOn (fderiv ℝ D.L_trans) (Metric.ball (0 : Vec3) D.r_x \ {0}) :=
      D.hL_off_tip_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)
    have hξ_c : ∀ μ : Fin 4, ContinuousOn (fun x : Vec3 => ξ_old x μ) A_sp := by
      intro μ
      by_cases hμ : μ = 0
      · subst hμ; exact continuousOn_const
      · dsimp only [ξ_old]; simp only [hμ, ↓reduceDIte]
        exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec3 ⟨μ.val - 1, by omega⟩)).continuous.comp_continuousOn
          hfd).mono hAsp_sub).neg
    have hpt_c : ContinuousOn (fun x : Vec3 => mkSpacetimePt4 (D.L_trans x) x) A_sp :=
      hmk_cont.comp_continuousOn
        ((hL_cont.mono fun x hx => (hAsp_sub hx).1).prodMk continuousOn_id)
    dsimp only [F_old, dotProduct, Matrix.mulVec]
    refine continuousOn_finsetSum _ fun μ _ => (hξ_c μ).mul
      (continuousOn_finsetSum _ fun ν _ => ?_)
    exact (((hgbar_inv_cd μ ν).continuous.comp_continuousOn hpt_c)).mul (hξ_c ν)
  obtain ⟨x_max, hxmax_mem, hxmax_max⟩ := hAsp_comp.exists_isMaxOn hAsp_ne hFold_cont
  have hFold_max_neg : F_old x_max < 0 :=
    ((g_bar_spacelike_conormal_neg D).2 x_max (hAsp_sub hxmax_mem)).2
  obtain ⟨c_A, hcA_def⟩ : ∃ v : ℝ, v = - F_old x_max / 2 := ⟨_, rfl⟩
  have hcA_pos : 0 < c_A := by rw [hcA_def]; linarith only [hFold_max_neg]
  have hFold_le : ∀ x : Vec3, η_s / (8 * Λ) ≤ ‖x‖ → ‖x‖ ≤ r_1 → F_old x ≤ - 2 * c_A := by
    intro x hlo hhi
    have h := isMaxOn_iff.mp hxmax_max x ⟨hlo, hhi⟩
    rw [hcA_def]; linarith only [h]
  obtain ⟨D_den, hDden_def⟩ : ∃ v : ℝ, v = 2 + 16 * L_inv * η_s * (2 + 4 * Λ) ^ 2 := ⟨_, rfl⟩
  have hDden_pos : 0 < D_den := by rw [hDden_def]; positivity
  obtain ⟨m₀, hm0_def⟩ : ∃ v : ℝ, v = min (1 / 4) (c_A / (D_den + 1)) := ⟨_, rfl⟩
  have hm0_pos : 0 < m₀ := by
    rw [hm0_def]; exact lt_min (by norm_num) (div_pos hcA_pos (by positivity))
  have hm0_le : m₀ ≤ 1 / 4 := hm0_def ▸ min_le_left _ _
  have hm0_small : m₀ * (2 + 16 * L_inv * η_s * (2 + 4 * Λ) ^ 2) ≤ c_A := by
    rw [← hDden_def]
    have h1 : m₀ ≤ c_A / (D_den + 1) := hm0_def ▸ min_le_right _ _
    have h2 : m₀ * (D_den + 1) ≤ c_A := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hm0_pos, hDden_pos]
  let α_A : ℝ → ℝ := fun s => m₀ * (s - S.s₀)
  have hαA_cd : ContDiff ℝ (⊤ : ℕ∞) α_A :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hRb_s1_pos : 0 < r_1 - 4 * (s₁ - S.s₀) := by linarith only [hRb_r1_pos, hs1_lt_top]
  have hJA_zero : ∀ s ∈ Icc S.s₀ s₁, ∀ x : Vec3,
      ‖x‖ < r_1 - 4 * (s - S.s₀) → s - D.L_trans x < α_A s →
        J_C (mkSpacetimePt4 s x) 0 = 0 := by
    refine smooth_cutoff_outflow_current_zero
      le_rfl hs0_lt_s1.le hδt_pos hr1_pos hr1_lt_r0 hRb_s1_pos hCb_nn
      hL_cont_r0 hL_cd_r0 hαA_cd.contDiffOn
      (fun μ => (hJC_cd μ).mono fun z hz => ⟨⟨hz.1.1, by linarith [hz.1.2, hs1_lt_top]⟩, hz.2⟩)
      (fun s hs x _ hx_lt _ =>
        hJC0_nn_all s ⟨hs.1, le_trans hs.2 hs1_lt_top.le⟩ x (by linarith only [hx_lt, hs.1]))
      (fun x _ hx_lt htop => ?_)
      (fun s hs x _ hx_lt _ =>
        hJC_div_all s ⟨hs.1, le_trans hs.2 hs1_lt_top.le⟩ x (by linarith only [hx_lt, hs.1]))
      (fun s hs x _ hx_lt _ =>
        hJC_out_all s ⟨hs.1, le_trans hs.2 hs1_lt_top.le⟩ x hx_lt)
      (fun r_exc hrexc_pos _ =>
        gaugeCovec_stageA_top_collar hΛ D S hη_pos hS_s0 hs1_def hstop_def hr1_lt_rx
          hLinv_nn hcA_pos hm0_pos hm0_le hm0_small hslab_lo hslab_hi hL_cont
          hSg_eq_upto hLinv_lip hFold_le C_u hrexc_pos)
    · have hx_le : ‖x‖ ≤ r_1 := by linarith only [hx_lt]
      have hL_gt : S.s₀ < D.L_trans x := by
        dsimp only [α_A] at htop; linarith only [htop]
      have hV0 : ∀ (ν : Fin 4) (c : Fin 5),
          jetVec5 (C_u ν) (mkSpacetimePt4 S.s₀ x) c = 0 := by
        intro ν c
        obtain ⟨h0, hd0⟩ := hC_init_zero x hx_le hL_gt ν
        fin_cases c
        · exact h0
        · exact hd0 0
        · exact (jetVec5_qSlot (C_u ν) _ 0).trans (hd0 (spatialIdx4 0))
        · exact (jetVec5_qSlot (C_u ν) _ 1).trans (hd0 (spatialIdx4 1))
        · exact (jetVec5_qSlot (C_u ν) _ 2).trans (hd0 (spatialIdx4 2))
      have h0 : ∀ ν : Fin 4, jetVec5 (C_u ν) (mkSpacetimePt4 S.s₀ x) = 0 :=
        fun ν => funext (hV0 ν)
      dsimp only [J_C, waveFamilyCurrent4]; simp [h0]
  -- Stage B (`[s₁, s_top]`): propagate `J_C = 0` uniformly across the tip `0 : SpacetimePt4`!
  have hαAs1_pos : 0 < α_A s₁ := by
    dsimp only [α_A]; exact mul_pos hm0_pos (sub_pos.mpr hs0_lt_s1)
  obtain ⟨α_1, hα1_def⟩ : ∃ v : ℝ,
      v = min (α_A s₁ / 2) (min ((s₁ - S.s₀) / 4) (1 / (64 * L_inv + 1))) := ⟨_, rfl⟩
  have hα1_pos : 0 < α_1 := by
    rw [hα1_def]
    exact lt_min (half_pos hαAs1_pos)
      (lt_min (div_pos (sub_pos.mpr hs0_lt_s1) (by norm_num)) (div_pos zero_lt_one (by positivity)))
  have hα1_lt_A : α_1 < α_A s₁ := by
    have h1 : α_1 ≤ α_A s₁ / 2 := hα1_def ▸ min_le_left _ _
    linarith only [h1, hαAs1_pos]
  have hα1_le_gap : α_1 ≤ (s₁ - S.s₀) / 4 :=
    hα1_def ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have hα1_Linv : 32 * L_inv * α_1 ≤ 1 := by
    have h1 : α_1 ≤ 1 / (64 * L_inv + 1) :=
      hα1_def ▸ le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : α_1 * (64 * L_inv + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hα1_pos, hLinv_nn]
  obtain ⟨K₁, hK1_def⟩ : ∃ v : ℝ, v = 16 * L_inv * (1 + 4 * Λ) ^ 2 + 1 := ⟨_, rfl⟩
  have hK1_pos : 0 < K₁ := by rw [hK1_def]; positivity
  let α_B : ℝ → ℝ := fun s => α_1 * Real.exp (- K₁ * (s - s₁))
  have hαB_cd : ContDiff ℝ (⊤ : ℕ∞) α_B :=
    contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hJB_zero : ∀ s ∈ Icc s₁ s_top, ∀ x : Vec3,
      ‖x‖ < r_1 - 4 * (s - S.s₀) → s - D.L_trans x < α_B s →
        J_C (mkSpacetimePt4 s x) 0 = 0 := by
    refine smooth_cutoff_outflow_current_zero
      hs0_lt_s1.le hs1_lt_top.le hδt_pos hr1_pos hr1_lt_r0 hRb_r1_pos hCb_nn
      hL_cont_r0 hL_cd_r0 hαB_cd.contDiffOn
      (fun μ => (hJC_cd μ).mono fun z hz => ⟨⟨by linarith [hz.1.1, hs0_lt_s1], hz.1.2⟩, hz.2⟩)
      (fun s hs x _ hx_lt _ =>
        hJC0_nn_all s ⟨le_trans hs0_lt_s1.le hs.1, hs.2⟩ x
          (by linarith only [hx_lt, hs0_lt_s1, hs.1]))
      (fun x _ hx_lt htop => ?_)
      (fun s hs x _ hx_lt _ =>
        hJC_div_all s ⟨le_trans hs0_lt_s1.le hs.1, hs.2⟩ x
          (by linarith only [hx_lt, hs0_lt_s1, hs.1]))
      (fun s hs x _ hx_lt _ =>
        hJC_out_all s ⟨le_trans hs0_lt_s1.le hs.1, hs.2⟩ x hx_lt)
      (fun r_exc hrexc_pos _ =>
        gaugeCovec_stageB_top_collar hΛ D S hs0_lt_s1 hs1_lt_top hr1_lt_rx hLinv_nn
          hα1_pos hα1_le_gap hα1_Linv hK1_def hslab_lo hslab_hi hL_cont
          hSg_eq_upto hLinv_lip C_u hrexc_pos)
    · have hαBs1 : α_B s₁ = α_1 := by dsimp only [α_B]; simp
      rw [hαBs1] at htop
      exact hJA_zero s₁ ⟨hs0_lt_s1.le, le_rfl⟩ x hx_lt (lt_trans htop hα1_lt_A)
  -- Extract an open tip ball `Metric.ball 0 r_vac` where `C_u = 0` and `Ric(S.g) = 0`:
  obtain ⟨α_min, hαmin_def⟩ : ∃ v : ℝ, v = α_B s_top := ⟨_, rfl⟩
  have hαmin_pos : 0 < α_min := by
    rw [hαmin_def]; dsimp only [α_B]; exact mul_pos hα1_pos (Real.exp_pos _)
  have hαmin_le : ∀ s ∈ Icc s₁ s_top, α_min ≤ α_B s := by
    intro s hs
    rw [hαmin_def]; dsimp only [α_B]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hK1_pos, hs.2])) hα1_pos.le
  obtain ⟨r_vac, hrvac_def⟩ : ∃ v : ℝ,
      v = min (- s₁ / 2) (min (r_1 / 8) (α_min / (32 * Λ))) := ⟨_, rfl⟩
  have hs1_neg : s₁ < 0 := by linarith only [hs1_def, hη_pos]
  have hrvac_pos : 0 < r_vac := by
    rw [hrvac_def]
    exact lt_min (by linarith only [hs1_neg])
      (lt_min (by linarith only [hr1_pos]) (div_pos hαmin_pos (by positivity)))
  have hrvac_le_s1 : r_vac ≤ - s₁ / 2 := hrvac_def ▸ min_le_left _ _
  have hrvac_le_r1 : r_vac ≤ r_1 / 8 :=
    hrvac_def ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have hrvac_le_α : r_vac ≤ α_min / (32 * Λ) :=
    hrvac_def ▸ le_trans (min_le_right _ _) (min_le_right _ _)
  have hrvac_le_rx4 : r_vac ≤ D.r_x / 4 := by
    linarith only [hrvac_le_r1, hr1_def, hr0_def, D.hrx_pos]
  have hrvac_le_ru4 : r_vac ≤ D.r_u / 4 := by
    linarith only [hrvac_le_rx4, D.hrx_le_ru]
  have hsp_norm_le : ∀ z : SpacetimePt4, ‖spatialPart4 z‖ ≤ 2 * ‖z‖ := by
    intro z
    have h1 : |z (spatialIdx4 0)| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (spatialIdx4 0)
    have h2 : |z (spatialIdx4 1)| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (spatialIdx4 1)
    have h3 : |z (spatialIdx4 2)| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (spatialIdx4 2)
    have hsq : ‖spatialPart4 z‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      rw [← rweNormSq3_eq_norm_sq]
      have hrw : rweNormSq3 (spatialPart4 z) =
          (z (spatialIdx4 0)) ^ 2 + (z (spatialIdx4 1)) ^ 2 + (z (spatialIdx4 2)) ^ 2 := by
        dsimp only [rweNormSq3]
        rw [Fin.sum_univ_three]
        rfl
      rw [hrw]
      have s1 : (z (spatialIdx4 0)) ^ 2 ≤ ‖z‖ ^ 2 :=
        sq_abs (z (spatialIdx4 0)) ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2
      have s2 : (z (spatialIdx4 1)) ^ 2 ≤ ‖z‖ ^ 2 :=
        sq_abs (z (spatialIdx4 1)) ▸ pow_le_pow_left₀ (abs_nonneg _) h2 2
      have s3 : (z (spatialIdx4 2)) ^ 2 ≤ ‖z‖ ^ 2 :=
        sq_abs (z (spatialIdx4 2)) ▸ pow_le_pow_left₀ (abs_nonneg _) h3 2
      nlinarith only [s1, s2, s3]
    nlinarith only [hsq, norm_nonneg (spatialPart4 z), norm_nonneg z]
  have hball_props : ∀ z ∈ Metric.ball (0 : SpacetimePt4) r_vac,
      z 0 ∈ Icc s₁ s_top ∧
      ‖spatialPart4 z‖ < r_1 - 4 * (z 0 - S.s₀) ∧
      ‖spatialPart4 z‖ ≤ r_1 ∧
      z 0 - D.L_trans (spatialPart4 z) < α_B (z 0) ∧
      z ∈ S.U_slab := by
    intro z hz
    have hzn : ‖z‖ < r_vac := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz0_abs : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    have hz0_lt : |z 0| < r_vac := lt_of_le_of_lt hz0_abs hzn
    have ⟨hz0_lo, hz0_hi⟩ := abs_lt.mp hz0_lt
    have hz0_Icc : z 0 ∈ Icc s₁ s_top :=
      ⟨by linarith only [hz0_lo, hrvac_le_s1, hs1_neg],
       by linarith only [hz0_hi, hrvac_le_s1, hs1_def, hstop_def, hη_pos]⟩
    have hsp_lt : ‖spatialPart4 z‖ < 2 * r_vac :=
      lt_of_le_of_lt (hsp_norm_le z) (by linarith only [hzn])
    have hsp_rad : ‖spatialPart4 z‖ < r_1 - 4 * (z 0 - S.s₀) := by
      linarith only [hsp_lt, hrvac_le_r1, hz0_Icc.2, hS_s0, hstop_def, hr1_def, h256_η, hr1_pos]
    have hsp_le_r1 : ‖spatialPart4 z‖ ≤ r_1 := by
      linarith only [hsp_lt, hrvac_le_r1, hr1_pos]
    have hx_2rx : spatialPart4 z ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [hsp_le_r1, hr1_lt_rx, D.hrx_pos]
    have h0_2rx : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_closedBall, dist_zero_right]; simp [D.hrx_pos.le]
    have hL_lip0 : |D.L_trans (spatialPart4 z)| ≤ 4 * Λ * ‖spatialPart4 z‖ := by
      simpa [D.hL_trans_zero, sub_zero] using D.hL_trans_lip (spatialPart4 z) hx_2rx 0 h0_2rx
    have h32Λ_rv : r_vac * (32 * Λ) ≤ α_min :=
      (le_div_iff₀ (by positivity : 0 < 32 * Λ)).mp hrvac_le_α
    have hL_abs_lt : |D.L_trans (spatialPart4 z)| < α_min / 4 := by
      nlinarith only [hL_lip0, hsp_lt, h32Λ_rv, hΛ, hrvac_pos]
    have hz0_lt_α : z 0 < α_min / 4 := by
      nlinarith only [hz0_hi, h32Λ_rv, hΛ, hrvac_pos]
    have htop_lt : z 0 - D.L_trans (spatialPart4 z) < α_B (z 0) := by
      have h1 := (abs_lt.mp hL_abs_lt).1
      have h2 := hαmin_le (z 0) hz0_Icc
      linarith only [hz0_lt_α, h1, h2, hαmin_pos]
    have hz_slab : z ∈ S.U_slab := by
      rw [S.hU_slab_def]
      exact ⟨lt_trans hslab_lo (lt_of_lt_of_le hs0_lt_s1 hz0_Icc.1),
             lt_of_le_of_lt hz0_Icc.2 hslab_hi⟩
    exact ⟨hz0_Icc, hsp_rad, hsp_le_r1, htop_lt, hz_slab⟩
  have hball_sub_slab : Metric.ball (0 : SpacetimePt4) r_vac ⊆ S.U_slab :=
    fun z hz => (hball_props z hz).2.2.2.2
  have hvac_ball : SatisfiesEinsteinVacuum4 S.g (Metric.ball (0 : SpacetimePt4) r_vac) := by
    refine {
      lorentzian := {
        symm := fun z hz => S.hg_lorentz.symm z (hball_sub_slab hz)
        det_neg := fun z hz => S.hg_lorentz.det_neg z (hball_sub_slab hz)
        exists_timelike := fun z hz => S.hg_lorentz.exists_timelike z (hball_sub_slab hz)
        spatial_posDef := fun z hz => S.hg_lorentz.spatial_posDef z (hball_sub_slab hz)
      }
      ricci_eq_zero := fun z hz a b => ?_
    }
    obtain ⟨hz0_Icc, hsp_rad, _, htop_lt, hz_slab⟩ := hball_props z hz
    have hJC0 : waveFamilyCurrent4 S.g C_u z 0 = 0 := by
      simpa [J_C, mkSpacetimePt4_eta] using hJB_zero (z 0) hz0_Icc (spatialPart4 z) hsp_rad htop_lt
    have hsym : (S.g z).IsSymm := S.hg_lorentz.symm z hz_slab
    have hnear_s : matL1Norm4 (symPart4 (S.g z) - etaMat4) ≤ 1 / 5 := by
      rw [symPart4_eq_self hsym]; exact le_trans (S.hg_near_mink z hz_slab) (by norm_num)
    have hc := (waveFamilyCurrent4_coercive_and_conormal hnear_s C_u).1.1
    rw [hJC0] at hc
    have hsq0 : waveFamilyJetSq C_u z = 0 :=
      le_antisymm (by linarith only [hc]) (waveFamilyJetSq_nonneg C_u z)
    have hC0 : ∀ ν : Fin 4, waveGaugeCovec4 S.g P z ν = 0 := fun ν =>
      abs_nonpos_iff.mp (by
        have h := (jetVec5_component_le_sqrt_waveFamilyJetSq C_u ν z).1
        rwa [hsq0, Real.sqrt_zero] at h)
    have hdC0 : ∀ c ν : Fin 4, pderivE4 c (fun w => waveGaugeCovec4 S.g P w ν) z = 0 := fun c ν =>
      abs_nonpos_iff.mp (by
        have h := (jetVec5_component_le_sqrt_waveFamilyJetSq C_u ν z).2 c
        rwa [hsq0, Real.sqrt_zero] at h)
    have hcov0 : ∀ x y : Fin 4, covDeriv1Form4 S.g (waveGaugeCovec4 S.g P) z x y = 0 := by
      intro x y
      dsimp only [covDeriv1Form4]
      simp [hdC0 x y, hC0]
    have hred := S.hg_reduced_ricci z hz_slab a b
    dsimp only [reducedRicci4] at hred
    rw [hcov0 a b, hcov0 b a] at hred
    linarith only [hred]
  refine ⟨S, r_vac, hrvac_pos, hrvac_le_rx4, hrvac_le_ru4, hball_sub_slab, hvac_ball,
    fun z hz hz_le => ?_⟩
  obtain ⟨hz0_Icc, _, hsp_le_r1, _, _⟩ := hball_props z hz
  have hs_Icc : z 0 ∈ Icc S.s₀ s_top := ⟨le_trans hs0_lt_s1.le hz0_Icc.1, hz0_Icc.2⟩
  simpa [mkSpacetimePt4_eta] using hSg_eq_upto (z 0) hs_Icc (spatialPart4 z) hsp_le_r1 hz_le

/-! ### 4. Normal-Geodesic Synchronous Gauge Restoration Near the Tip -/

/-- Degenerate `State20` frame carrying `e_0 = (1, 0, 0, 0)` and `e_1 = e_2 = e_3 = 0`. -/
private def e0OnlyFrame4 : Fin 4 → Fin 4 → ℝ :=
  fun a μ => if a = 0 ∧ μ = 0 then 1 else 0

/-- Initial `State20` configuration at `(s_i, w)` with unit normal velocity `e_0 = (1, 0, 0, 0)`. -/
private def initSyncState20 (s_i : ℝ) (w : Vec3) : State20 :=
  mkState20 (mkSpacetimePt4 s_i w) e0OnlyFrame4

private lemma initSyncState20_eq_linear (u : ℝ) (w : Vec3) :
    initSyncState20 u w =
      u • basisState20 0 +
        ((w 0) • basisState20 1 + (w 1) • basisState20 2 + (w 2) • basisState20 3) +
        basisState20 (frameIdx20 0 0) := by
  ext k
  dsimp only [initSyncState20, mkState20, e0OnlyFrame4]
  simp only [Fin.sum_univ_four, mkSpacetimePt4_zero,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have b0 : (⟨(0 : Fin 4).val, by omega⟩ : Fin 20) = 0 := rfl
  have b1 : (⟨(1 : Fin 4).val, by omega⟩ : Fin 20) = 1 := rfl
  have b2 : (⟨(2 : Fin 4).val, by omega⟩ : Fin 20) = 2 := rfl
  have b3 : (⟨(3 : Fin 4).val, by omega⟩ : Fin 20) = 3 := rfl
  have h1 : (mkSpacetimePt4 u w) 1 = w 0 := mkSpacetimePt4_succ u w 0
  have h2 : (mkSpacetimePt4 u w) 2 = w 1 := mkSpacetimePt4_succ u w 1
  have h3 : (mkSpacetimePt4 u w) 3 = w 2 := mkSpacetimePt4_succ u w 2
  rw [b0, b1, b2, b3, h1, h2, h3]
  norm_num; ring

private lemma mkSpacetimePt4_add_smul_spatial (t r : ℝ) (x : Vec3) (i : Fin 3) :
    mkSpacetimePt4 t (x + r • basisVec3 i) = mkSpacetimePt4 t x + r • basisE4 (spatialIdx4 i) := by
  ext μ
  fin_cases i <;> fin_cases μ <;>
    simp [mkSpacetimePt4, basisVec3, basisE4, spatialIdx4, EuclideanSpace.single]

private lemma pderivE4_coord_eq {Ψ : SpacetimePt4 → SpacetimePt4} {z : SpacetimePt4}
    (hΨ : DifferentiableAt ℝ Ψ z) (a γ : Fin 4) :
    pderivE4 a (fun r => Ψ r γ) z = ((fderiv ℝ Ψ z) (basisE4 a)) γ := by
  have h := ((coordCLM4 γ).hasFDerivAt.comp z hΨ.hasFDerivAt).fderiv
  exact congrArg (fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 a)) h

/-- Euclidean sum of squares on `State20 = EuclideanSpace ℝ (Fin 20)` for scalar Gronwall ODE uniqueness. -/
private def normSq20 (z : State20) : ℝ :=
  ∑ k : Fin 20, (z k) ^ 2

private lemma normSq20_nonneg (z : State20) : 0 ≤ normSq20 z :=
  Finset.sum_nonneg fun k _ => sq_nonneg (z k)

private lemma abs_coord_le_sqrt_normSq20 (z : State20) (k : Fin 20) :
    |z k| ≤ Real.sqrt (normSq20 z) := by
  have hle : (z k) ^ 2 ≤ normSq20 z :=
    Finset.single_le_sum (f := fun j : Fin 20 => (z j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hle

private lemma state20_eq_sum_basis (z : State20) :
    z = ∑ k : Fin 20, (z k) • basisState20 k := by
  ext j
  rw [piLp_sum_apply, Finset.sum_eq_single j]
  · simp [PiLp.smul_apply, basisState20]
  · intro k _ hne
    simp [PiLp.smul_apply, basisState20]
    intro h; exact False.elim (hne h.symm)
  · intro h; exact False.elim (h (Finset.mem_univ j))

private lemma norm_le_const_mul_sqrt_normSq20 (z : State20) :
    ‖z‖ ≤ (∑ k : Fin 20, ‖basisState20 k‖) * Real.sqrt (normSq20 z) := by
  calc ‖z‖ = ‖∑ k : Fin 20, (z k) • basisState20 k‖ := by rw [← state20_eq_sum_basis z]
    _ ≤ ∑ k : Fin 20, ‖(z k) • basisState20 k‖ := norm_sum_le _ _
    _ = ∑ k : Fin 20, |z k| * ‖basisState20 k‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ k : Fin 20, Real.sqrt (normSq20 z) * ‖basisState20 k‖ :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (abs_coord_le_sqrt_normSq20 z k) (norm_nonneg _)
    _ = (∑ k : Fin 20, ‖basisState20 k‖) * Real.sqrt (normSq20 z) := by
        rw [← Finset.mul_sum]; ring

/-- For any globally synchronous metric `g_bar` (`g_{00} = -1`, `g_{0, i+1} = g_{i+1, 0} = 0`),
all `(0, 0)` Christoffel components `Γ^μ_{00}` vanish identically. -/
private lemma christoffel4_sync_zero_zero {g_bar : Sym2Field4}
    (hsync : ∀ z : SpacetimePt4,
      g_bar z 0 0 = -1 ∧
      ∀ i : Fin 3, g_bar z 0 (spatialIdx4 i) = 0 ∧ g_bar z (spatialIdx4 i) 0 = 0)
    (q : SpacetimePt4) (μ : Fin 4) :
    christoffel4 g_bar q μ 0 0 = 0 := by
  have hg0σ_const : ∀ σ : Fin 4, ∃ c : ℝ, ∀ r : SpacetimePt4, g_bar r 0 σ = c := by
    intro σ
    by_cases hσ : σ = 0
    · subst hσ; exact ⟨-1, fun r => (hsync r).1⟩
    · let i : Fin 3 := ⟨σ.val - 1, by omega⟩
      have hσi : σ = spatialIdx4 i := by ext; dsimp [i, spatialIdx4]; omega
      rw [hσi]
      exact ⟨0, fun r => ((hsync r).2 i).1⟩
  have hd00 : ∀ σ : Fin 4, pderivE4 σ (fun r => g_bar r 0 0) q = 0 := by
    intro σ
    have hfn : (fun r : SpacetimePt4 => g_bar r 0 0) = fun _ => (-1 : ℝ) :=
      funext fun r => (hsync r).1
    rw [hfn]; unfold pderivE4; simp [fderiv_const_apply]
  have hd0σ : ∀ σ : Fin 4, pderivE4 0 (fun r => g_bar r 0 σ) q = 0 := by
    intro σ
    obtain ⟨c, hc⟩ := hg0σ_const σ
    have hfn : (fun r : SpacetimePt4 => g_bar r 0 σ) = fun _ => c := funext hc
    rw [hfn]; unfold pderivE4; simp [fderiv_const_apply]
  unfold christoffel4
  simp [hd00, hd0σ]

/-- Scalar-Gronwall ODE uniqueness on `[s_init, u_end]` (`s_init < u_end ≤ D.L_trans w`):
the unit normal geodesic flow `u ↦ flow (u - s_init) (initSyncState20 s_init w)` coincides with
the vertical coordinate line `initSyncState20 u w` throughout `Icc s_init (D.L_trans w)`. -/
private lemma geodesic_flow_trivial_below_graph {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    {S : PeriodicReducedWaveData4 dev R Λ Φ W A D}
    {r_vac : ℝ} (hball_sub_slab : Metric.ball (0 : SpacetimePt4) r_vac ⊆ S.U_slab)
    (hSg_eq_below : ∀ z ∈ Metric.ball (0 : SpacetimePt4) r_vac,
      z 0 ≤ D.L_trans (spatialPart4 z) → S.g z = D.g_bar z)
    (hL_cont : ContinuousOn D.L_trans (Metric.ball (0 : Vec3) D.r_x))
    {U_eq : Set State20} {V_ext : State20 → State20} {K_lip : ℝ}
    (hKlip_nn : 0 ≤ K_lip)
    (hVext_eq : ∀ z ∈ U_eq, V_ext z = geodesicFrameSpray20 S.g z)
    (hVext_lip : ∀ z₁ z₂ : State20, ‖V_ext z₁ - V_ext z₂‖ ≤ K_lip * ‖z₁ - z₂‖)
    {flow : ℝ → State20 → State20}
    (hflow_zero : ∀ z : State20, flow 0 z = z)
    (hflow_ode : ∀ t z, HasDerivAt (fun τ => flow τ z) (V_ext (flow t z)) t)
    {s_init : ℝ} {w : Vec3}
    (hw_rx : w ∈ Metric.ball (0 : Vec3) D.r_x)
    (hs_lt_L : s_init < D.L_trans w)
    (_hflow_in_Ueq : ∀ u ∈ Icc s_init (D.L_trans w),
      flow (u - s_init) (initSyncState20 s_init w) ∈ U_eq)
    (htriv_in_Ueq : ∀ u ∈ Icc s_init (D.L_trans w),
      initSyncState20 u w ∈ U_eq ∧ mkSpacetimePt4 u w ∈ Metric.ball (0 : SpacetimePt4) r_vac) :
    ∀ u ∈ Icc s_init (D.L_trans w),
      flow (u - s_init) (initSyncState20 s_init w) = initSyncState20 u w := by
  -- Step 1: `christoffel4 S.g (mkSpacetimePt4 u w) μ 0 0 = 0` on `Icc s_init (D.L_trans w)`.
  have hchr_zero_lt : ∀ u ∈ Ico s_init (D.L_trans w), ∀ μ : Fin 4,
      christoffel4 S.g (mkSpacetimePt4 u w) μ 0 0 = 0 := by
    intro u hu μ
    let z_u := mkSpacetimePt4 u w
    have hz_ball : z_u ∈ Metric.ball (0 : SpacetimePt4) r_vac :=
      (htriv_in_Ueq u ⟨hu.1, hu.2.le⟩).2
    let Ω_lt : Set SpacetimePt4 :=
      {q : SpacetimePt4 | q ∈ Metric.ball (0 : SpacetimePt4) r_vac ∧
        spatialPart4 q ∈ Metric.ball (0 : Vec3) D.r_x ∧
        q 0 < D.L_trans (spatialPart4 q)}
    have hΩ_nhds : Ω_lt ∈ nhds z_u := by
      let U1 : Set SpacetimePt4 :=
        Metric.ball (0 : SpacetimePt4) r_vac ∩
          (spatialPart4 ⁻¹' Metric.ball (0 : Vec3) D.r_x)
      have hU1_open : IsOpen U1 :=
        Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage continuous_spatialPart4)
      have hz_U1 : z_u ∈ U1 := ⟨hz_ball, by simpa [z_u, spatialPart4_mkSpacetimePt4] using hw_rx⟩
      have hgap_cont : ContinuousAt (fun q : SpacetimePt4 => D.L_trans (spatialPart4 q) - q 0) z_u := by
        have hcL : ContinuousOn (fun q : SpacetimePt4 => D.L_trans (spatialPart4 q)) U1 :=
          hL_cont.comp continuous_spatialPart4.continuousOn fun q hq => hq.2
        exact (hcL.continuousAt (hU1_open.mem_nhds hz_U1)).sub
          (coordCLM4 0).continuous.continuousAt
      have hgap_pos : 0 < D.L_trans (spatialPart4 z_u) - z_u 0 := by
        dsimp only [z_u]
        rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
        exact sub_pos.mpr hu.2
      filter_upwards [hU1_open.mem_nhds hz_U1, hgap_cont.eventually (lt_mem_nhds hgap_pos)]
        with q hq1 hq2
      exact ⟨hq1.1, hq1.2, sub_pos.mp hq2⟩
    have hev_g : ∀ a b : Fin 4, (fun q => S.g q a b) =ᶠ[nhds z_u] fun q => D.g_bar q a b := by
      intro a b
      filter_upwards [hΩ_nhds] with q hq
      exact congrFun (congrFun (hSg_eq_below q hq.1 hq.2.2.le) a) b
    have hSg_eq : S.g z_u = D.g_bar z_u := hSg_eq_below z_u hz_ball hu.2.le
    have hchr_eq : christoffel4 S.g z_u μ 0 0 = christoffel4 D.g_bar z_u μ 0 0 := by
      unfold christoffel4
      rw [hSg_eq]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderivE4_eq_of_eventuallyEq 0 (hev_g 0 σ),
        pderivE4_eq_of_eventuallyEq σ (hev_g 0 0)]
    rw [hchr_eq]
    exact christoffel4_sync_zero_zero D.hg_bar_sync z_u μ
  have hSg_inv_cd : ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => (S.g z)⁻¹ α β) S.U_slab :=
    contDiffOn_inv_matrix4 S.hg_cd fun z hz => ne_of_lt (S.hg_lorentz.det_neg z hz)
  have hdSg_cd : ∀ c a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 c (fun z => S.g z a b)) S.U_slab :=
    fun c a b => contDiffOn_pderivE4_top S.hU_slab_open (S.hg_cd a b) c
  have hchrS_cd : ∀ μ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 S.g z μ a b) S.U_slab :=
    fun μ a b => contDiffOn_const.mul (ContDiffOn.sum fun σ' _ =>
      (hSg_inv_cd μ σ').mul (((hdSg_cd a b σ').add (hdSg_cd b a σ')).sub (hdSg_cd σ' a b)))
  have hchr_zero_all : ∀ u ∈ Icc s_init (D.L_trans w), ∀ μ : Fin 4,
      christoffel4 S.g (mkSpacetimePt4 u w) μ 0 0 = 0 := by
    intro u hu μ
    by_cases hlt : u < D.L_trans w
    · exact hchr_zero_lt u ⟨hu.1, hlt⟩ μ
    · have hu_eq : u = D.L_trans w := le_antisymm hu.2 (le_of_not_gt hlt)
      subst hu_eq
      let u_seq : ℕ → ℝ := fun n => D.L_trans w - (D.L_trans w - s_init) / ((n : ℝ) + 2)
      have hu_tend : Tendsto u_seq atTop (𝓝 (D.L_trans w)) := by
        have h1 : Tendsto (fun n : ℕ => (D.L_trans w - s_init) * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
          have hi : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            simpa [one_div, Function.comp_def] using
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.mul hi
        have h2 := tendsto_const_nhds (x := D.L_trans w) |>.sub h1
        have hu_fn : u_seq = fun n : ℕ =>
            D.L_trans w - (D.L_trans w - s_init) * (1 / ((n : ℝ) + 2)) := by
          funext n; dsimp only [u_seq]; ring
        rw [hu_fn]
        simpa only [sub_zero] using h2
      have hline_cont : Continuous (fun τ : ℝ => mkSpacetimePt4 τ w) := by
        have heq : (fun τ : ℝ => mkSpacetimePt4 τ w) = fun τ =>
            mkSpacetimePt4 0 w + τ • basisE4 0 := by
          funext τ; ext κ; fin_cases κ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
        rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
      have hpt_tend : Tendsto (fun n : ℕ => mkSpacetimePt4 (u_seq n) w) atTop
          (𝓝 (mkSpacetimePt4 (D.L_trans w) w)) :=
        (hline_cont.tendsto _).comp hu_tend
      have hz_slab : mkSpacetimePt4 (D.L_trans w) w ∈ S.U_slab :=
        hball_sub_slab (htriv_in_Ueq (D.L_trans w) ⟨hs_lt_L.le, le_rfl⟩).2
      have hchr_tend : Tendsto
          (fun n : ℕ => christoffel4 S.g (mkSpacetimePt4 (u_seq n) w) μ 0 0) atTop
          (𝓝 (christoffel4 S.g (mkSpacetimePt4 (D.L_trans w) w) μ 0 0)) :=
        ((hchrS_cd μ 0 0).continuousOn.continuousAt
          (S.hU_slab_open.mem_nhds hz_slab)).tendsto.comp hpt_tend
      have hseq0 : ∀ n : ℕ, christoffel4 S.g (mkSpacetimePt4 (u_seq n) w) μ 0 0 = 0 := by
        intro n
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith only [hn_nn]
        obtain ⟨q_n, hqn_def⟩ : ∃ v : ℝ, v = 1 / ((n : ℝ) + 2) := ⟨_, rfl⟩
        have hq_pos : 0 < q_n := hqn_def ▸ div_pos zero_lt_one hn_pos
        have hq_lt1 : q_n < 1 := by rw [hqn_def, div_lt_one hn_pos]; linarith only [hn_nn]
        have hu_def : u_seq n = D.L_trans w - (D.L_trans w - s_init) * q_n := by
          dsimp only [u_seq]; rw [hqn_def]; ring
        have hu_Ico : u_seq n ∈ Ico s_init (D.L_trans w) :=
          ⟨by rw [hu_def]; nlinarith only [hs_lt_L, hq_lt1],
           by rw [hu_def]; nlinarith only [hs_lt_L, hq_pos]⟩
        exact hchr_zero_lt (u_seq n) hu_Ico μ
      exact tendsto_nhds_unique hchr_tend (by simpa only [hseq0] using tendsto_const_nhds)
  -- Step 2: Both `γ₁(u) := flow (u - s_init) (initSyncState20 s_init w)` and `γ₂(u) := initSyncState20 u w`
  -- solve `γ' = V_ext(γ)` on `Icc s_init (D.L_trans w)` with `γ₁(s_init) = γ₂(s_init)`.
  let γ₁ : ℝ → State20 := fun u => flow (u - s_init) (initSyncState20 s_init w)
  let γ₂ : ℝ → State20 := fun u => initSyncState20 u w
  have hγ₁_ode : ∀ u : ℝ, HasDerivAt γ₁ (V_ext (γ₁ u)) u := by
    intro u
    have hsub : HasDerivAt (fun r : ℝ => r - s_init) 1 u := by
      simpa using (hasDerivAt_id u).sub_const s_init
    have h1 := (hflow_ode (u - s_init) (initSyncState20 s_init w)).scomp u hsub
    rw [one_smul] at h1
    exact h1
  have hγ₂_deriv : ∀ u : ℝ, HasDerivAt γ₂ (basisState20 0) u := by
    intro u
    have heq : γ₂ = fun τ : ℝ => γ₂ 0 + τ • basisState20 0 := by
      funext τ
      dsimp only [γ₂]
      rw [initSyncState20_eq_linear τ w, initSyncState20_eq_linear 0 w, zero_smul, zero_add]
      abel
    rw [heq]
    simpa using ((hasDerivAt_id u).smul_const (basisState20 0)).const_add (γ₂ 0)
  have hV_γ₂ : ∀ u ∈ Icc s_init (D.L_trans w), V_ext (γ₂ u) = basisState20 0 := by
    intro u hu
    rw [hVext_eq (γ₂ u) (htriv_in_Ueq u hu).1]
    dsimp only [geodesicFrameSpray20, γ₂, initSyncState20]
    rw [state20Pos_mkState20]
    have hfr : ∀ a μ : Fin 4,
        state20Frame (mkState20 (mkSpacetimePt4 u w) e0OnlyFrame4) a μ = e0OnlyFrame4 a μ :=
      state20Frame_mkState20 _ _
    simp_rw [hfr]
    have hsum1 : (∑ μ : Fin 4, e0OnlyFrame4 0 μ • basisE4 μ) = basisE4 0 := by
      rw [Fin.sum_univ_four]; simp [e0OnlyFrame4]
    have hsum2 : (fun a μ : Fin 4 =>
        - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 S.g (mkSpacetimePt4 u w) μ α β * e0OnlyFrame4 0 α * e0OnlyFrame4 a β) =
        fun _ _ => (0 : ℝ) := by
      funext a μ
      simp [Fin.sum_univ_four, e0OnlyFrame4, hchr_zero_all u hu μ]
    rw [hsum1, hsum2]
    dsimp only [mkState20]
    rw [Fin.sum_univ_four]
    have b0 : (⟨(0 : Fin 4).val, by omega⟩ : Fin 20) = 0 := rfl
    rw [b0]
    simp [basisE4, EuclideanSpace.single]
  -- Step 3: Scalar Gronwall on `normSq20 (γ₁ u - γ₂ u)`.
  let Δ : ℝ → State20 := fun u => γ₁ u - γ₂ u
  have hΔ_init : Δ s_init = 0 := by
    dsimp only [Δ, γ₁, γ₂]; rw [sub_self, hflow_zero, sub_self]
  obtain ⟨B₂₀, hB20_def⟩ : ∃ v : ℝ, v = ∑ k : Fin 20, ‖basisState20 k‖ := ⟨_, rfl⟩
  have hB20_nn : 0 ≤ B₂₀ := hB20_def ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨C_gr, hCgr_def⟩ : ∃ v : ℝ, v = 40 * K_lip * B₂₀ + 1 := ⟨_, rfl⟩
  let E_gr : ℝ → ℝ := fun u => Real.exp (- C_gr * (u - s_init)) * normSq20 (Δ u)
  let dE_fn : ℝ → ℝ := fun u =>
    (Real.exp (- C_gr * (u - s_init)) * (- C_gr * 1)) * normSq20 (Δ u) +
      Real.exp (- C_gr * (u - s_init)) *
        ∑ k : Fin 20, 2 * (Δ u k) * ((V_ext (γ₁ u) - V_ext (γ₂ u)) k)
  have hE_deriv_nonpos : ∀ u ∈ Icc s_init (D.L_trans w),
      HasDerivAt E_gr (dE_fn u) u ∧ dE_fn u ≤ 0 := by
    intro u hu
    let dΔ : State20 := V_ext (γ₁ u) - V_ext (γ₂ u)
    have hdΔ : HasDerivAt Δ dΔ u := by
      have h2 : HasDerivAt γ₂ (V_ext (γ₂ u)) u := by
        rw [hV_γ₂ u hu]; exact hγ₂_deriv u
      exact (hγ₁_ode u).sub h2
    have hdk : ∀ k : Fin 20, HasDerivAt (fun τ => (Δ τ k) ^ 2) (2 * (Δ u k) * (dΔ k)) u := by
      intro k
      have hk : HasDerivAt (fun τ => Δ τ k) (dΔ k) u :=
        (EuclideanSpace.proj k : State20 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hdΔ
      have hmul := hk.mul hk
      convert hmul using 1
      · funext τ; exact sq (Δ τ k)
      · ring
    have hd_nsq : HasDerivAt (fun τ => normSq20 (Δ τ))
        (∑ k : Fin 20, 2 * (Δ u k) * (dΔ k)) u := by
      dsimp only [normSq20]
      exact HasDerivAt.fun_sum fun k _ => hdk k
    have hd_exp : HasDerivAt (fun τ => Real.exp (- C_gr * (τ - s_init)))
        (Real.exp (- C_gr * (u - s_init)) * (- C_gr * 1)) u :=
      (((hasDerivAt_id u).sub_const s_init).const_mul (- C_gr)).exp
    refine ⟨hd_exp.mul hd_nsq, ?_⟩
    obtain ⟨R_u, hRu_def⟩ : ∃ v : ℝ, v = Real.sqrt (normSq20 (Δ u)) := ⟨_, rfl⟩
    have hRu_nn : 0 ≤ R_u := hRu_def ▸ Real.sqrt_nonneg _
    have hdΔ_norm : ‖dΔ‖ ≤ K_lip * (B₂₀ * R_u) := by
      calc ‖dΔ‖ ≤ K_lip * ‖Δ u‖ := hVext_lip (γ₁ u) (γ₂ u)
        _ ≤ K_lip * (B₂₀ * R_u) := by
            refine mul_le_mul_of_nonneg_left ?_ hKlip_nn
            rw [hB20_def, hRu_def]
            exact norm_le_const_mul_sqrt_normSq20 (Δ u)
    have hsum_le : (∑ k : Fin 20, 2 * (Δ u k) * (dΔ k)) ≤
        40 * K_lip * B₂₀ * normSq20 (Δ u) := by
      calc (∑ k : Fin 20, 2 * (Δ u k) * (dΔ k))
          ≤ ∑ k : Fin 20, |2 * (Δ u k) * (dΔ k)| :=
            Finset.sum_le_sum fun k _ => le_abs_self _
        _ ≤ ∑ _ : Fin 20, 2 * R_u * (K_lip * (B₂₀ * R_u)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
            have h1 : |Δ u k| ≤ R_u := hRu_def ▸ abs_coord_le_sqrt_normSq20 (Δ u) k
            have h2_0 : |dΔ k| ≤ ‖dΔ‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le dΔ k
            have h2 : |dΔ k| ≤ K_lip * (B₂₀ * R_u) := h2_0.trans hdΔ_norm
            have hm1 : 2 * |Δ u k| ≤ 2 * R_u := by linarith only [h1]
            exact mul_le_mul hm1 h2 (abs_nonneg _) (by positivity)
        _ = 40 * K_lip * B₂₀ * R_u ^ 2 := by simp; ring
        _ = 40 * K_lip * B₂₀ * normSq20 (Δ u) := by
            rw [hRu_def, Real.sq_sqrt (normSq20_nonneg (Δ u))]
    have hexp_pos : 0 < Real.exp (- C_gr * (u - s_init)) := Real.exp_pos _
    have hnsq_nn : 0 ≤ normSq20 (Δ u) := normSq20_nonneg (Δ u)
    dsimp only [dE_fn, dΔ]
    have hdiff_le :
        (Real.exp (- C_gr * (u - s_init)) * (- C_gr * 1)) * normSq20 (Δ u) +
          Real.exp (- C_gr * (u - s_init)) * (∑ k : Fin 20, 2 * (Δ u k) * (dΔ k)) ≤
        Real.exp (- C_gr * (u - s_init)) * (- normSq20 (Δ u)) := by
      have h1 : - C_gr * normSq20 (Δ u) + 40 * K_lip * B₂₀ * normSq20 (Δ u) =
          - normSq20 (Δ u) := by rw [hCgr_def]; ring
      nlinarith only [hsum_le, hexp_pos, h1]
    nlinarith only [hdiff_le, hexp_pos, hnsq_nn]
  have hE_cont : ContinuousOn E_gr (Icc s_init (D.L_trans w)) :=
    fun u hu => (hE_deriv_nonpos u hu).1.continuousAt.continuousWithinAt
  have hE_anti : AntitoneOn E_gr (Icc s_init (D.L_trans w)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s_init (D.L_trans w)) hE_cont
      (fun u hu => (hE_deriv_nonpos u (interior_subset hu)).1.hasDerivWithinAt)
      (fun u hu => (hE_deriv_nonpos u (interior_subset hu)).2)
  intro u hu
  have hE_le : E_gr u ≤ E_gr s_init := hE_anti ⟨le_rfl, hs_lt_L.le⟩ hu hu.1
  have hE_init0 : E_gr s_init = 0 := by
    dsimp only [E_gr]; rw [hΔ_init]; simp [normSq20]
  rw [hE_init0] at hE_le
  have hexp_pos : 0 < Real.exp (- C_gr * (u - s_init)) := Real.exp_pos _
  have hnsq0 : normSq20 (Δ u) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hE_le hexp_pos) (normSq20_nonneg (Δ u))
  have hΔ0 : Δ u = 0 := by
    ext k
    have h := abs_coord_le_sqrt_normSq20 (Δ u) k
    rw [hnsq0, Real.sqrt_zero] at h
    exact abs_nonpos_iff.mp h
  exact sub_eq_zero.mp hΔ0

/-- Symbolic Christoffel-metric cancellation for Gauss's Lemma in 4D coordinates. -/
private lemma gauss_lemma_christoffel_cancel4
    (G : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (V W : Fin 4 → ℝ)
    (hG_sym : ∀ a b, G a b = G b a)
    (hΓ_sym : ∀ ρ a b, Γ ρ a b = Γ ρ b a) :
    (∑ α : Fin 4, ∑ β : Fin 4,
      ((∑ γ : Fin 4, ((∑ ρ : Fin 4, G β ρ * Γ ρ γ α) + (∑ ρ : Fin 4, G α ρ * Γ ρ γ β)) * V γ) * V α -
       G α β * (∑ ρ : Fin 4, ∑ σ : Fin 4, Γ α ρ σ * V ρ * V σ)) * W β) +
    (- (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
      (∑ γ : Fin 4, ((∑ ρ : Fin 4, G β ρ * Γ ρ γ α) + (∑ ρ : Fin 4, G α ρ * Γ ρ γ β)) * W γ) *
        V α * V β) = 0 := by
  let A1 : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ ρ : Fin 4, G β ρ * Γ ρ γ α * V γ * V α * W β
  let A2 : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ ρ : Fin 4, G α ρ * Γ ρ γ β * V γ * V α * W β
  let A3 : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, G α β * Γ α ρ σ * V ρ * V σ * W β
  let B1 : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ ρ : Fin 4, G β ρ * Γ ρ γ α * W γ * V α * V β
  let B2 : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ ρ : Fin 4, G α ρ * Γ ρ γ β * W γ * V α * V β
  have hT1 :
      (∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ γ : Fin 4, ((∑ ρ : Fin 4, G β ρ * Γ ρ γ α) + (∑ ρ : Fin 4, G α ρ * Γ ρ γ β)) * V γ) * V α -
         G α β * (∑ ρ : Fin 4, ∑ σ : Fin 4, Γ α ρ σ * V ρ * V σ)) * W β) = A1 + A2 - A3 := by
    simp only [A1, A2, A3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [Fin.sum_univ_four]; ring
  have hT2 :
      (∑ α : Fin 4, ∑ β : Fin 4,
        (∑ γ : Fin 4, ((∑ ρ : Fin 4, G β ρ * Γ ρ γ α) + (∑ ρ : Fin 4, G α ρ * Γ ρ γ β)) * W γ) *
          V α * V β) = B1 + B2 := by
    simp only [B1, B2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [Fin.sum_univ_four]; ring
  have hA1_eq_A3 : A1 = A3 := by
    have h1 : A1 = ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4, ∑ γ : Fin 4,
        G β ρ * Γ ρ γ α * V γ * V α * W β :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4, ∑ γ : Fin 4,
        G β ρ * Γ ρ γ α * V γ * V α * W β) =
        ∑ α : Fin 4, ∑ ρ : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          G β ρ * Γ ρ γ α * V γ * V α * W β :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1, h2, Finset.sum_comm]
    have h3 : (∑ ρ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        G β ρ * Γ ρ γ α * V γ * V α * W β) =
        ∑ ρ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4,
          G β ρ * Γ ρ γ α * V γ * V α * W β :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h3]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => ?_
    rw [hG_sym β ρ, hΓ_sym ρ γ α]; ring
  have hB1_eq_B2 : B1 = B2 := by
    dsimp only [B1, B2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun ρ _ => by ring
  have hA2_eq_B2 : A2 = B2 := by
    have h1 : A2 = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
        G α ρ * Γ ρ γ β * V γ * V α * W β :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [hΓ_sym ρ β γ]; ring
  rw [hT1, hT2, hA1_eq_A3, hB1_eq_B2, hA2_eq_B2]; ring

/-- **Coordinate Gauss's Lemma for the Synchronous Pullback (`sync_pullback_gauss_lemma`)**:
On the open cylinder `U_cyl_sync = {z | z 0 ∈ Ioo (-2 * η₀) (2 * η₀) ∧ spatialPart4 z ∈ ball 0 r_disk}`
where `Z_pt z = flow (z 0 - s_init) (initSyncState20 s_init (spatialPart4 z)) ∈ U_eq`,
the pulled-back metric `g_sync = pullbackSym2Field4 S.g (state20Pos ∘ Z_pt)` satisfies exact
synchronous gauge `g_sync z 0 0 = -1` and `g_sync z 0 (spatialIdx4 i) = g_sync z (spatialIdx4 i) 0 = 0`. -/
private lemma sync_pullback_gauss_lemma {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    {S : PeriodicReducedWaveData4 dev R Λ Φ W A D}
    {r_vac : ℝ}
    (hball_sub_slab : Metric.ball (0 : SpacetimePt4) r_vac ⊆ S.U_slab)
    (hvac_ball : SatisfiesEinsteinVacuum4 S.g (Metric.ball (0 : SpacetimePt4) r_vac))
    (hSg_eq_below : ∀ z ∈ Metric.ball (0 : SpacetimePt4) r_vac,
      z 0 ≤ D.L_trans (spatialPart4 z) → S.g z = D.g_bar z)
    {U_eq : Set State20} {V_ext : State20 → State20}
    (hUeq_sub : U_eq ⊆ state20Pos ⁻¹' Metric.ball (0 : SpacetimePt4) r_vac)
    (hVext_eq : ∀ z ∈ U_eq, V_ext z = geodesicFrameSpray20 S.g z)
    {flow : ℝ → State20 → State20}
    (hflow_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × State20 => flow p.1 p.2))
    (hflow_zero : ∀ z : State20, flow 0 z = z)
    (hflow_ode : ∀ t z, HasDerivAt (fun τ => flow τ z) (V_ext (flow t z)) t)
    {η₀ s_init r_disk : ℝ}
    (hη0_pos : 0 < η₀) (hs_init_def : s_init = -η₀)
    (hs_init_below : ∀ w ∈ Metric.ball (0 : Vec3) r_disk, s_init < D.L_trans w)
    (hZ_in_Ueq : ∀ u ∈ Ioo (-2 * η₀) (2 * η₀), ∀ w ∈ Metric.ball (0 : Vec3) r_disk,
      flow (u - s_init) (initSyncState20 s_init w) ∈ U_eq) :
    let Z_pt : SpacetimePt4 → State20 :=
      fun z => flow (z 0 - s_init) (initSyncState20 s_init (spatialPart4 z))
    let Ψ_sync : SpacetimePt4 → SpacetimePt4 := fun z => state20Pos (Z_pt z)
    let g_sync : Sym2Field4 := pullbackSym2Field4 S.g Ψ_sync
    ∀ z : SpacetimePt4,
      z 0 ∈ Ioo (-2 * η₀) (2 * η₀) → spatialPart4 z ∈ Metric.ball (0 : Vec3) r_disk →
        g_sync z 0 0 = -1 ∧
        ∀ i : Fin 3, g_sync z 0 (spatialIdx4 i) = 0 ∧ g_sync z (spatialIdx4 i) 0 = 0 := by
  intro Z_pt Ψ_sync g_sync
  have hinit_sp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec3 => initSyncState20 s_init w) := by
    have heq : (fun w : Vec3 => initSyncState20 s_init w) = fun w =>
        s_init • basisState20 0 +
          ((w 0) • basisState20 1 + (w 1) • basisState20 2 + (w 2) • basisState20 3) +
          basisState20 (frameIdx20 0 0) :=
      funext fun w => initSyncState20_eq_linear s_init w
    rw [heq]
    exact (contDiff_const.add
      ((((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).contDiff.smul contDiff_const).add
        ((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ).contDiff.smul contDiff_const)).add
        ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.smul contDiff_const))).add contDiff_const
  have hsp_cd : ContDiff ℝ (⊤ : ℕ∞) spatialPart4 := by
    have heq : spatialPart4 = (spatialPartCLM4 : SpacetimePt4 → Vec3) :=
      funext fun q => (spatialPartCLM4_apply q).symm
    rw [heq]; exact spatialPartCLM4.contDiff
  have hZpt_cd : ContDiff ℝ (⊤ : ℕ∞) Z_pt :=
    hflow_cd.comp (((coordCLM4 0).contDiff.sub contDiff_const).prodMk (hinit_sp_cd.comp hsp_cd))
  have hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ_sync := state20Pos.contDiff.comp hZpt_cd
  have hΨ_comp_cd : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q => Ψ_sync q μ) :=
    fun μ => (coordCLM4 μ).contDiff.comp hΨ_cd
  let U_cyl : Set SpacetimePt4 :=
    {z : SpacetimePt4 | z 0 ∈ Ioo (-2 * η₀) (2 * η₀) ∧
      spatialPart4 z ∈ Metric.ball (0 : Vec3) r_disk}
  have hU_cyl_open : IsOpen U_cyl :=
    (isOpen_Ioo.preimage (coordCLM4 0).continuous).inter
      (Metric.isOpen_ball.preimage continuous_spatialPart4)
  have hZ_line_ode : ∀ u ∈ Ioo (-2 * η₀) (2 * η₀), ∀ w ∈ Metric.ball (0 : Vec3) r_disk,
      HasDerivAt (fun τ => Z_pt (mkSpacetimePt4 τ w))
        (geodesicFrameSpray20 S.g (Z_pt (mkSpacetimePt4 u w))) u := by
    intro u hu w hw
    have hfn : (fun τ : ℝ => Z_pt (mkSpacetimePt4 τ w)) =
        fun τ => flow (τ - s_init) (initSyncState20 s_init w) := by
      funext τ; dsimp only [Z_pt]; rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
    rw [hfn]
    have hsub : HasDerivAt (fun r : ℝ => r - s_init) 1 u := by
      simpa using (hasDerivAt_id u).sub_const s_init
    have h1 := (hflow_ode (u - s_init) (initSyncState20 s_init w)).scomp u hsub
    have h2 : flow (u - s_init) (initSyncState20 s_init w) = Z_pt (mkSpacetimePt4 u w) := by
      dsimp only [Z_pt]; rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
    have hU : flow (u - s_init) (initSyncState20 s_init w) ∈ U_eq := hZ_in_Ueq u hu w hw
    rw [hVext_eq _ hU, h2, one_smul] at h1
    exact h1
  let V_fn : SpacetimePt4 → Fin 4 → ℝ := fun q α => pderivE4 0 (fun r => Ψ_sync r α) q
  let W_fn : Fin 3 → SpacetimePt4 → Fin 4 → ℝ :=
    fun i q β => pderivE4 (spatialIdx4 i) (fun r => Ψ_sync r β) q
  have hV_eq_frame : ∀ z ∈ U_cyl, ∀ α : Fin 4,
      V_fn z α = state20Frame (Z_pt z) 0 α := by
    intro z hz α
    let u := z 0
    let w := spatialPart4 z
    have hz_eta : mkSpacetimePt4 u w = z := mkSpacetimePt4_eta z
    have hd1 : HasDerivAt (fun τ : ℝ => Ψ_sync (mkSpacetimePt4 τ w) α) (V_fn z α) u := by
      have hline : HasDerivAt (fun τ : ℝ => mkSpacetimePt4 τ w) (basisE4 0) u := by
        have heq : (fun τ : ℝ => mkSpacetimePt4 τ w) = fun τ =>
            mkSpacetimePt4 0 w + τ • basisE4 0 := by
          funext τ; ext κ; fin_cases κ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
        rw [heq]
        simpa using ((hasDerivAt_id u).smul_const (basisE4 0)).const_add (mkSpacetimePt4 0 w)
      have hdiff : DifferentiableAt ℝ (fun r => Ψ_sync r α) z :=
        (hΨ_comp_cd α).differentiable (by simp) z
      rw [← hz_eta] at hdiff
      have hc := hdiff.hasFDerivAt.comp_hasDerivAt u hline
      rwa [hz_eta] at hc
    have hd2 : HasDerivAt (fun τ : ℝ => Ψ_sync (mkSpacetimePt4 τ w) α)
        (state20Frame (Z_pt z) 0 α) u := by
      have hc := ((coordCLM4 α).comp state20Pos).hasFDerivAt.comp_hasDerivAt u
        (hZ_line_ode u hz.1 w hz.2)
      have hval : ((coordCLM4 α).comp state20Pos)
          (geodesicFrameSpray20 S.g (Z_pt (mkSpacetimePt4 u w))) =
          state20Frame (Z_pt z) 0 α := by
        rw [hz_eta]
        change (state20Pos (geodesicFrameSpray20 S.g (Z_pt z))) α = _
        dsimp only [geodesicFrameSpray20]
        rw [state20Pos_mkState20, piLp_sum_apply, Finset.sum_eq_single α]
        · have hbα : (basisE4 α) α = 1 := by
            fin_cases α <;> simp [basisE4, EuclideanSpace.single]
          rw [PiLp.smul_apply, smul_eq_mul, hbα, mul_one]
        · intro ν _ hne
          have hb0 : (basisE4 ν) α = 0 := by
            fin_cases ν <;> fin_cases α <;>
              simp [basisE4, EuclideanSpace.single] at hne ⊢
          rw [PiLp.smul_apply, smul_eq_mul, hb0, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ α))
      rwa [hval] at hc
    exact hd1.unique hd2
  -- Step 1: `g_sync z 0 0 = -1` for every `z ∈ U_cyl` via `geodesicFrameSpray20_inner_const`.
  have hg00_all : ∀ z ∈ U_cyl, g_sync z 0 0 = -1 := by
    intro z hz
    let u := z 0
    let w := spatialPart4 z
    have hz_eta : mkSpacetimePt4 u w = z := mkSpacetimePt4_eta z
    have hs_in : s_init ∈ Ioo (-2 * η₀) (2 * η₀) :=
      ⟨by linarith only [hs_init_def, hη0_pos], by linarith only [hs_init_def, hη0_pos]⟩
    let a_lo := min s_init u
    let b_hi := max s_init u
    have hab : a_lo ≤ b_hi := le_trans (min_le_left _ _) (le_max_left _ _)
    have hIcc_sub : Icc a_lo b_hi ⊆ Ioo (-2 * η₀) (2 * η₀) := fun τ hτ =>
      ⟨lt_of_lt_of_le (lt_min hs_in.1 hz.1.1) hτ.1,
       lt_of_le_of_lt hτ.2 (max_lt hs_in.2 hz.1.2)⟩
    let γ_Z : ℝ → State20 := fun τ => Z_pt (mkSpacetimePt4 τ w)
    have hγ_in : ∀ τ ∈ Icc a_lo b_hi, state20Pos (γ_Z τ) ∈ Metric.ball (0 : SpacetimePt4) r_vac :=
      fun τ hτ => hUeq_sub (by
        dsimp only [γ_Z, Z_pt]
        rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
        exact hZ_in_Ueq τ (hIcc_sub hτ) w hz.2)
    have hγ_ode : ∀ τ ∈ Icc a_lo b_hi,
        HasDerivWithinAt γ_Z (geodesicFrameSpray20 S.g (γ_Z τ)) (Icc a_lo b_hi) τ :=
      fun τ hτ => (hZ_line_ode τ (hIcc_sub hτ) w hz.2).hasDerivWithinAt
    have hg1_ball : ∀ α β : Fin 4,
        ContDiffOn ℝ 1 (fun p => S.g p α β) (Metric.ball (0 : SpacetimePt4) r_vac) :=
      fun α β => ((S.hg_cd α β).of_le (by simp)).mono hball_sub_slab
    have hu_eq := geodesicFrameSpray20_inner_const Metric.isOpen_ball hg1_ball
      hvac_ball.lorentzian hab hγ_in hγ_ode 0 0 (s := u) ⟨min_le_right _ _, le_max_right _ _⟩
    have hs_eq := geodesicFrameSpray20_inner_const Metric.isOpen_ball hg1_ball
      hvac_ball.lorentzian hab hγ_in hγ_ode 0 0 (s := s_init) ⟨min_le_left _ _, le_max_left _ _⟩
    have hγ_sinit : γ_Z s_init = initSyncState20 s_init w := by
      dsimp only [γ_Z, Z_pt]
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, sub_self, hflow_zero]
    have hpos_sinit : state20Pos (γ_Z s_init) = mkSpacetimePt4 s_init w := by
      rw [hγ_sinit]; dsimp only [initSyncState20]; exact state20Pos_mkState20 _ _
    have hsinit_ball : mkSpacetimePt4 s_init w ∈ Metric.ball (0 : SpacetimePt4) r_vac := by
      rw [← hpos_sinit]; exact hγ_in s_init ⟨min_le_left _ _, le_max_left _ _⟩
    have hSg_sinit : S.g (mkSpacetimePt4 s_init w) = D.g_bar (mkSpacetimePt4 s_init w) :=
      hSg_eq_below (mkSpacetimePt4 s_init w) hsinit_ball (by
        rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
        exact (hs_init_below w hz.2).le)
    have hval_sinit :
        dotProduct (state20Frame (γ_Z s_init) 0)
          ((S.g (state20Pos (γ_Z s_init))).mulVec (state20Frame (γ_Z s_init) 0)) = -1 := by
      rw [hpos_sinit, hSg_sinit, hγ_sinit]
      dsimp only [initSyncState20]
      have hfr : state20Frame (mkState20 (mkSpacetimePt4 s_init w) e0OnlyFrame4) 0 =
          e0OnlyFrame4 0 := funext (state20Frame_mkState20 _ _ 0)
      rw [hfr]
      dsimp only [dotProduct, Matrix.mulVec, e0OnlyFrame4]
      rw [Fin.sum_univ_four]
      simp [(D.hg_bar_sync (mkSpacetimePt4 s_init w)).1]
    have hval_u :
        dotProduct (state20Frame (γ_Z u) 0)
          ((S.g (state20Pos (γ_Z u))).mulVec (state20Frame (γ_Z u) 0)) =
        g_sync z 0 0 := by
      have hγz : γ_Z u = Z_pt z := by dsimp only [γ_Z]; rw [hz_eta]
      rw [hγz]
      change dotProduct (state20Frame (Z_pt z) 0)
          ((S.g (Ψ_sync z)).mulVec (state20Frame (Z_pt z) 0)) =
        ∑ α : Fin 4, ∑ β : Fin 4, S.g (Ψ_sync z) α β * V_fn z α * V_fn z β
      dsimp only [dotProduct, Matrix.mulVec]
      simp_rw [← hV_eq_frame z hz]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    linarith only [hu_eq, hs_eq, hval_sinit, hval_u]
  -- Step 2: `g_sync z 0 (spatialIdx4 i) = 0` and `g_sync z (spatialIdx4 i) 0 = 0` for `z ∈ U_cyl`.
  intro z hz0 hzw
  have hz_cyl : z ∈ U_cyl := ⟨hz0, hzw⟩
  refine ⟨hg00_all z hz_cyl, fun i => ?_⟩
  let w := spatialPart4 z
  let f_i : ℝ → ℝ := fun τ => g_sync (mkSpacetimePt4 τ w) 0 (spatialIdx4 i)
  have hf_deriv_zero : ∀ u ∈ Ioo (-2 * η₀) (2 * η₀), HasDerivAt f_i 0 u := by
    intro u hu
    let z_u := mkSpacetimePt4 u w
    have hzu_cyl : z_u ∈ U_cyl := by
      refine ⟨?_, ?_⟩
      · dsimp only [z_u]; rw [mkSpacetimePt4_zero]; exact hu
      · dsimp only [z_u]; rw [spatialPart4_mkSpacetimePt4]; exact hzw
    let q := Ψ_sync z_u
    have hq_ball : q ∈ Metric.ball (0 : SpacetimePt4) r_vac :=
      hUeq_sub (by
        dsimp only [q, Ψ_sync, Z_pt, z_u]
        rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
        exact hZ_in_Ueq u hu w hzw)
    have hq_slab : q ∈ S.U_slab := hball_sub_slab hq_ball
    have hSg1 : ∀ a b : Fin 4, ContDiffOn ℝ (1 : ℕ) (fun p => S.g p a b) S.U_slab :=
      fun a b => (S.hg_cd a b).of_le (by simp)
    have hline_u : HasDerivAt (fun τ : ℝ => mkSpacetimePt4 τ w) (basisE4 0) u := by
      have heq : (fun τ : ℝ => mkSpacetimePt4 τ w) = fun τ =>
          mkSpacetimePt4 0 w + τ • basisE4 0 := by
        funext τ; ext κ; fin_cases κ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      rw [heq]
      simpa using ((hasDerivAt_id u).smul_const (basisE4 0)).const_add (mkSpacetimePt4 0 w)
    -- `τ`-derivatives of `S.g(Ψ(τ, w)) α β`, `V_fn(τ, w) α`, and `W_fn i (τ, w) β`:
    have hd_g : ∀ α β : Fin 4,
        HasDerivAt (fun τ : ℝ => S.g (Ψ_sync (mkSpacetimePt4 τ w)) α β)
          (∑ γ : Fin 4, pderivE4 γ (fun p => S.g p α β) q * V_fn z_u γ) u := by
      intro α β
      have hdiff_g : DifferentiableAt ℝ (fun p => S.g p α β) q :=
        differentiableAt_of_contDiffOn S.hU_slab_open le_rfl (hSg1 α β) hq_slab
      have hΨ_line : HasDerivAt (fun τ : ℝ => Ψ_sync (mkSpacetimePt4 τ w))
          (∑ γ : Fin 4, V_fn z_u γ • basisE4 γ) u := by
        have hc := (hΨ_cd.differentiable (by simp) z_u).hasFDerivAt.comp_hasDerivAt u hline_u
        have hval : (fderiv ℝ Ψ_sync z_u) (basisE4 0) =
            ∑ γ : Fin 4, V_fn z_u γ • basisE4 γ := by
          ext γ
          rw [piLp_sum_apply, Finset.sum_eq_single γ]
          · have hbγ : (basisE4 γ) γ = 1 := by
              fin_cases γ <;> simp [basisE4, EuclideanSpace.single]
            rw [PiLp.smul_apply, smul_eq_mul, hbγ, mul_one]
            exact (pderivE4_coord_eq (hΨ_cd.differentiable (by simp) z_u) 0 γ).symm
          · intro ν _ hne
            have hb0 : (basisE4 ν) γ = 0 := by
              fin_cases ν <;> fin_cases γ <;>
                simp [basisE4, EuclideanSpace.single] at hne ⊢
            rw [PiLp.smul_apply, smul_eq_mul, hb0, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ γ))
        rwa [hval] at hc
      have hcomp := hdiff_g.hasFDerivAt.comp_hasDerivAt u hΨ_line
      have hval : (fderiv ℝ (fun p => S.g p α β) q) (∑ γ : Fin 4, V_fn z_u γ • basisE4 γ) =
          ∑ γ : Fin 4, pderivE4 γ (fun p => S.g p α β) q * V_fn z_u γ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rwa [hval] at hcomp
    have hd_V : ∀ α : Fin 4,
        HasDerivAt (fun τ : ℝ => V_fn (mkSpacetimePt4 τ w) α)
          (- ∑ ρ : Fin 4, ∑ σ : Fin 4,
              christoffel4 S.g q α ρ σ * V_fn z_u ρ * V_fn z_u σ) u := by
      intro α
      have hev : (fun τ : ℝ => V_fn (mkSpacetimePt4 τ w) α) =ᶠ[nhds u]
          fun τ => state20FrameComp 0 α (Z_pt (mkSpacetimePt4 τ w)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with τ hτ
        exact hV_eq_frame (mkSpacetimePt4 τ w)
          ⟨by rw [mkSpacetimePt4_zero]; exact hτ,
           by rw [spatialPart4_mkSpacetimePt4]; exact hzw⟩ α
      have hc := (state20FrameComp 0 α).hasFDerivAt.comp_hasDerivAt u (hZ_line_ode u hu w hzw)
      have hval : state20FrameComp 0 α (geodesicFrameSpray20 S.g (Z_pt z_u)) =
          - ∑ ρ : Fin 4, ∑ σ : Fin 4,
              christoffel4 S.g q α ρ σ * V_fn z_u ρ * V_fn z_u σ := by
        change state20Frame (geodesicFrameSpray20 S.g (Z_pt z_u)) 0 α = _
        dsimp only [geodesicFrameSpray20]
        rw [state20Frame_mkState20]
        simp_rw [← hV_eq_frame z_u hzu_cyl]
        rfl
      rw [hval] at hc
      exact hc.congr_of_eventuallyEq hev
    have hV_cd : ∀ β : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun r => V_fn r β) :=
      fun β => (ContinuousLinearMap.apply ℝ ℝ (basisE4 0)).contDiff.comp
        ((hΨ_comp_cd β).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hW_cd : ∀ β : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun r => W_fn i r β) :=
      fun β => (ContinuousLinearMap.apply ℝ ℝ (basisE4 (spatialIdx4 i))).contDiff.comp
        ((hΨ_comp_cd β).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hd_W : ∀ β : Fin 4,
        HasDerivAt (fun τ : ℝ => W_fn i (mkSpacetimePt4 τ w) β)
          (pderivE4 (spatialIdx4 i) (fun r => V_fn r β) z_u) u := by
      intro β
      have hc := ((hW_cd β).differentiable (by simp) z_u).hasFDerivAt.comp_hasDerivAt u hline_u
      have hcomm : pderivE4 0 (fun r => W_fn i r β) z_u =
          pderivE4 (spatialIdx4 i) (fun r => V_fn r β) z_u :=
        pderivE4_comm (((hΨ_comp_cd β).of_le (by simp)).contDiffAt) 0 (spatialIdx4 i)
      rwa [show (fderiv ℝ (fun r => W_fn i r β) z_u) (basisE4 0) =
        pderivE4 0 (fun r => W_fn i r β) z_u from rfl, hcomm] at hc
    -- Spatial differentiation of `g_sync r 0 0 = -1` at `z_u ∈ U_cyl`:
    have hg_Ψ_diff : ∀ α β : Fin 4,
        DifferentiableAt ℝ (fun r => S.g (Ψ_sync r) α β) z_u ∧
        pderivE4 (spatialIdx4 i) (fun r => S.g (Ψ_sync r) α β) z_u =
          ∑ γ : Fin 4, pderivE4 γ (fun p => S.g p α β) q * W_fn i z_u γ := by
      intro α β
      have hdiff_g : DifferentiableAt ℝ (fun p => S.g p α β) q :=
        differentiableAt_of_contDiffOn S.hU_slab_open le_rfl (hSg1 α β) hq_slab
      have hdiff_Ψ : DifferentiableAt ℝ Ψ_sync z_u := hΨ_cd.differentiable (by simp) z_u
      let hcomp_fd := hdiff_g.hasFDerivAt.comp z_u hdiff_Ψ.hasFDerivAt
      refine ⟨hcomp_fd.differentiableAt, ?_⟩
      change (fderiv ℝ ((fun p => S.g p α β) ∘ Ψ_sync) z_u) (basisE4 (spatialIdx4 i)) = _
      rw [hcomp_fd.fderiv, ContinuousLinearMap.comp_apply]
      have hval : (fderiv ℝ Ψ_sync z_u) (basisE4 (spatialIdx4 i)) =
          ∑ γ : Fin 4, W_fn i z_u γ • basisE4 γ := by
        ext γ
        rw [piLp_sum_apply, Finset.sum_eq_single γ]
        · have hbγ : (basisE4 γ) γ = 1 := by
            fin_cases γ <;> simp [basisE4, EuclideanSpace.single]
          rw [PiLp.smul_apply, smul_eq_mul, hbγ, mul_one]
          exact (pderivE4_coord_eq hdiff_Ψ (spatialIdx4 i) γ).symm
        · intro ν _ hne
          have hb0 : (basisE4 ν) γ = 0 := by
            fin_cases ν <;> fin_cases γ <;>
              simp [basisE4, EuclideanSpace.single] at hne ⊢
          rw [PiLp.smul_apply, smul_eq_mul, hb0, mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ γ))
      rw [hval, map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have hV_diff : ∀ α : Fin 4, DifferentiableAt ℝ (fun r => V_fn r α) z_u :=
      fun α => (hV_cd α).differentiable (by simp) z_u
    have hspatial_g00 :
        pderivE4 (spatialIdx4 i) (fun r => g_sync r 0 0) z_u = 0 := by
      have hev : (fun r => g_sync r 0 0) =ᶠ[nhds z_u] fun _ => (-1 : ℝ) := by
        filter_upwards [hU_cyl_open.mem_nhds hzu_cyl] with r hr using hg00_all r hr
      rw [pderivE4_eq_of_eventuallyEq (spatialIdx4 i) hev]
      unfold pderivE4; simp [fderiv_const_apply]
    have hspatial_expand :
        pderivE4 (spatialIdx4 i) (fun r => g_sync r 0 0) z_u =
          ∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ γ : Fin 4, pderivE4 γ (fun p => S.g p α β) q * W_fn i z_u γ) *
                V_fn z_u α * V_fn z_u β +
             S.g q α β * pderivE4 (spatialIdx4 i) (fun r => V_fn r α) z_u * V_fn z_u β +
             S.g q α β * V_fn z_u α * pderivE4 (spatialIdx4 i) (fun r => V_fn r β) z_u) := by
      change pderivE4 (spatialIdx4 i)
          (fun r => ∑ α : Fin 4, ∑ β : Fin 4, S.g (Ψ_sync r) α β * V_fn r α * V_fn r β) z_u = _
      rw [pderivE4_finset_sum Finset.univ
        (fun α _ => DifferentiableAt.fun_sum fun β _ =>
          ((hg_Ψ_diff α β).1.fun_mul (hV_diff α)).fun_mul (hV_diff β)) (spatialIdx4 i)]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [pderivE4_finset_sum Finset.univ
        (fun β _ => ((hg_Ψ_diff α β).1.fun_mul (hV_diff α)).fun_mul (hV_diff β)) (spatialIdx4 i)]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [pderivE4_mul ((hg_Ψ_diff α β).1.fun_mul (hV_diff α)) (hV_diff β) (spatialIdx4 i),
        pderivE4_mul (hg_Ψ_diff α β).1 (hV_diff α) (spatialIdx4 i),
        (hg_Ψ_diff α β).2]
      dsimp only [q]; ring
    have hsym_q : ∀ α β : Fin 4, S.g q α β = S.g q β α :=
      fun α β => (hvac_ball.lorentzian.symm q hq_ball).apply β α
    have hVdV_id :
        ∑ α : Fin 4, ∑ β : Fin 4,
          S.g q α β * V_fn z_u α * pderivE4 (spatialIdx4 i) (fun r => V_fn r β) z_u =
        - (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
          (∑ γ : Fin 4, pderivE4 γ (fun p => S.g p α β) q * W_fn i z_u γ) *
            V_fn z_u α * V_fn z_u β := by
      have h0 := hspatial_g00.symm.trans hspatial_expand
      have hsym_term :
          (∑ α : Fin 4, ∑ β : Fin 4,
            S.g q α β * pderivE4 (spatialIdx4 i) (fun r => V_fn r α) z_u * V_fn z_u β) =
          ∑ α : Fin 4, ∑ β : Fin 4,
            S.g q α β * V_fn z_u α * pderivE4 (spatialIdx4 i) (fun r => V_fn r β) z_u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
        rw [hsym_q α β]; ring
      simp only [Finset.sum_add_distrib] at h0
      linarith only [h0, hsym_term]
    -- Combine into `HasDerivAt f_i 0 u`:
    have hdf_raw :
        HasDerivAt f_i
          (∑ α : Fin 4, ∑ β : Fin 4,
            (((∑ γ : Fin 4, pderivE4 γ (fun p => S.g p α β) q * V_fn z_u γ) * V_fn z_u α +
              S.g q α β * (- ∑ ρ : Fin 4, ∑ σ : Fin 4,
                christoffel4 S.g q α ρ σ * V_fn z_u ρ * V_fn z_u σ)) * W_fn i z_u β +
             (S.g q α β * V_fn z_u α) * pderivE4 (spatialIdx4 i) (fun r => V_fn r β) z_u)) u := by
      change HasDerivAt (fun τ : ℝ =>
        ∑ α : Fin 4, ∑ β : Fin 4,
          (S.g (Ψ_sync (mkSpacetimePt4 τ w)) α β * V_fn (mkSpacetimePt4 τ w) α) *
            W_fn i (mkSpacetimePt4 τ w) β) _ u
      refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => ?_
      exact ((hd_g α β).mul (hd_V α)).mul (hd_W β)
    convert hdf_raw using 1
    symm
    have hcompat : ∀ γ α β : Fin 4,
        pderivE4 γ (fun p => S.g p α β) q =
          (∑ ρ : Fin 4, S.g q β ρ * christoffel4 S.g q ρ γ α) +
          (∑ ρ : Fin 4, S.g q α ρ * christoffel4 S.g q ρ γ β) :=
      fun γ α β => pderivE4_g4_eq_christoffel4 Metric.isOpen_ball hvac_ball.lorentzian hq_ball γ α β
    have hΓ_sym : ∀ ρ a b : Fin 4, christoffel4 S.g q ρ a b = christoffel4 S.g q ρ b a := by
      intro ρ a b
      have hev_ab : (fun r => S.g r a b) =ᶠ[nhds q] fun r => S.g r b a := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hq_ball] with r hr
        exact (hvac_ball.lorentzian.symm r hr).apply b a
      unfold christoffel4
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderivE4_eq_of_eventuallyEq σ hev_ab]
      ring
    have hsplit_raw :
        (∑ α : Fin 4, ∑ β : Fin 4,
          (((∑ γ : Fin 4, pderivE4 γ (fun p => S.g p α β) q * V_fn z_u γ) * V_fn z_u α +
            S.g q α β * (- ∑ ρ : Fin 4, ∑ σ : Fin 4,
              christoffel4 S.g q α ρ σ * V_fn z_u ρ * V_fn z_u σ)) * W_fn i z_u β +
           (S.g q α β * V_fn z_u α) * pderivE4 (spatialIdx4 i) (fun r => V_fn r β) z_u)) =
        (∑ α : Fin 4, ∑ β : Fin 4,
          ((∑ γ : Fin 4, pderivE4 γ (fun p => S.g p α β) q * V_fn z_u γ) * V_fn z_u α -
           S.g q α β * (∑ ρ : Fin 4, ∑ σ : Fin 4,
             christoffel4 S.g q α ρ σ * V_fn z_u ρ * V_fn z_u σ)) * W_fn i z_u β) +
        (∑ α : Fin 4, ∑ β : Fin 4,
          S.g q α β * V_fn z_u α * pderivE4 (spatialIdx4 i) (fun r => V_fn r β) z_u) := by
      simp only [Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [hsplit_raw, hVdV_id]
    simp_rw [hcompat]
    exact gauss_lemma_christoffel_cancel4 (S.g q) (christoffel4 S.g q)
      (V_fn z_u) (W_fn i z_u) hsym_q hΓ_sym
  -- Conclude `f_i (z 0) = f_i s_init = 0`:
  let u := z 0
  have hs_in : s_init ∈ Ioo (-2 * η₀) (2 * η₀) :=
    ⟨by linarith only [hs_init_def, hη0_pos], by linarith only [hs_init_def, hη0_pos]⟩
  let a_lo := min s_init u
  let b_hi := max s_init u
  have hab : a_lo ≤ b_hi := le_trans (min_le_left _ _) (le_max_left _ _)
  have hIcc_sub : Icc a_lo b_hi ⊆ Ioo (-2 * η₀) (2 * η₀) := fun τ hτ =>
    ⟨lt_of_lt_of_le (lt_min hs_in.1 hz0.1) hτ.1,
     lt_of_le_of_lt hτ.2 (max_lt hs_in.2 hz0.2)⟩
  have hf_cont : ContinuousOn f_i (Icc a_lo b_hi) :=
    fun τ hτ => (hf_deriv_zero τ (hIcc_sub hτ)).continuousAt.continuousWithinAt
  have hf_mono : MonotoneOn f_i (Icc a_lo b_hi) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a_lo b_hi) hf_cont
      (fun τ hτ => (hf_deriv_zero τ (hIcc_sub (interior_subset hτ))).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  have hf_anti : AntitoneOn f_i (Icc a_lo b_hi) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a_lo b_hi) hf_cont
      (fun τ hτ => (hf_deriv_zero τ (hIcc_sub (interior_subset hτ))).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  have ha_mem : a_lo ∈ Icc a_lo b_hi := ⟨le_rfl, hab⟩
  have hu_mem : u ∈ Icc a_lo b_hi := ⟨min_le_right _ _, le_max_right _ _⟩
  have hs_mem : s_init ∈ Icc a_lo b_hi := ⟨min_le_left _ _, le_max_left _ _⟩
  have hfu_eq_a : f_i u = f_i a_lo :=
    le_antisymm (hf_anti ha_mem hu_mem hu_mem.1) (hf_mono ha_mem hu_mem hu_mem.1)
  have hfs_eq_a : f_i s_init = f_i a_lo :=
    le_antisymm (hf_anti ha_mem hs_mem hs_mem.1) (hf_mono ha_mem hs_mem hs_mem.1)
  -- Compute `f_i s_init = 0`:
  have hΨ_sinit : ∀ w' : Vec3, Ψ_sync (mkSpacetimePt4 s_init w') = mkSpacetimePt4 s_init w' := by
    intro w'
    dsimp only [Ψ_sync, Z_pt]
    rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, sub_self, hflow_zero]
    dsimp only [initSyncState20]; exact state20Pos_mkState20 _ _
  have hW_sinit : ∀ β : Fin 4,
      W_fn i (mkSpacetimePt4 s_init w) β = (basisE4 (spatialIdx4 i)) β := by
    intro β
    have hline_sp : HasDerivAt
        (fun r : ℝ => mkSpacetimePt4 s_init w + r • basisE4 (spatialIdx4 i))
        (basisE4 (spatialIdx4 i)) (0 : ℝ) := by
      have h0 : HasDerivAt (fun r : ℝ => r • basisE4 (spatialIdx4 i))
          (basisE4 (spatialIdx4 i)) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (basisE4 (spatialIdx4 i))
      simpa using h0.const_add (mkSpacetimePt4 s_init w)
    have hd1 : HasDerivAt
        (fun r : ℝ => Ψ_sync (mkSpacetimePt4 s_init w + r • basisE4 (spatialIdx4 i)) β)
        (W_fn i (mkSpacetimePt4 s_init w) β) (0 : ℝ) := by
      have hdiff_s := (hΨ_comp_cd β).differentiable (by simp) (mkSpacetimePt4 s_init w)
      have hpt0 : mkSpacetimePt4 s_init w + (0 : ℝ) • basisE4 (spatialIdx4 i) =
          mkSpacetimePt4 s_init w := by simp
      rw [← hpt0] at hdiff_s
      have hc := hdiff_s.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline_sp
      rw [hpt0] at hc
      exact hc
    have hfn : (fun r : ℝ => Ψ_sync (mkSpacetimePt4 s_init w + r • basisE4 (spatialIdx4 i)) β) =
        fun r => (mkSpacetimePt4 s_init w) β + r * (basisE4 (spatialIdx4 i)) β := by
      funext r
      rw [← mkSpacetimePt4_add_smul_spatial s_init r w i, hΨ_sinit, mkSpacetimePt4_add_smul_spatial]
      simp [PiLp.add_apply, PiLp.smul_apply]
    rw [hfn] at hd1
    have hd2 : HasDerivAt
        (fun r : ℝ => (mkSpacetimePt4 s_init w) β + r * (basisE4 (spatialIdx4 i)) β)
        ((basisE4 (spatialIdx4 i)) β) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((basisE4 (spatialIdx4 i)) β)).const_add
        ((mkSpacetimePt4 s_init w) β)
    exact hd1.unique hd2
  have hV_sinit : ∀ α : Fin 4, V_fn (mkSpacetimePt4 s_init w) α = e0OnlyFrame4 0 α := by
    intro α
    rw [hV_eq_frame (mkSpacetimePt4 s_init w)
      ⟨by rw [mkSpacetimePt4_zero]; exact hs_in,
       by rw [spatialPart4_mkSpacetimePt4]; exact hzw⟩ α]
    dsimp only [Z_pt]
    rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, sub_self, hflow_zero]
    dsimp only [initSyncState20]; exact state20Frame_mkState20 _ _ 0 α
  have hsinit_ball : mkSpacetimePt4 s_init w ∈ Metric.ball (0 : SpacetimePt4) r_vac := by
    rw [← hΨ_sinit w]
    exact hUeq_sub (by
      dsimp only [Z_pt]
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      exact hZ_in_Ueq s_init hs_in w hzw)
  have hSg_sinit : S.g (mkSpacetimePt4 s_init w) = D.g_bar (mkSpacetimePt4 s_init w) :=
    hSg_eq_below (mkSpacetimePt4 s_init w) hsinit_ball (by
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      exact (hs_init_below w hzw).le)
  have hfs_zero : f_i s_init = 0 := by
    change ∑ α : Fin 4, ∑ β : Fin 4,
        S.g (Ψ_sync (mkSpacetimePt4 s_init w)) α β *
          V_fn (mkSpacetimePt4 s_init w) α * W_fn i (mkSpacetimePt4 s_init w) β = 0
    have h1 :
        (∑ α : Fin 4, ∑ β : Fin 4,
          S.g (Ψ_sync (mkSpacetimePt4 s_init w)) α β *
            V_fn (mkSpacetimePt4 s_init w) α * W_fn i (mkSpacetimePt4 s_init w) β) =
        D.g_bar (mkSpacetimePt4 s_init w) 0 (spatialIdx4 i) := by
      rw [hΨ_sinit w, hSg_sinit]
      simp_rw [hV_sinit, hW_sinit]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single (spatialIdx4 i)]
        · have hb1 : (basisE4 (spatialIdx4 i)) (spatialIdx4 i) = 1 := by
            fin_cases i <;> simp [basisE4, spatialIdx4, EuclideanSpace.single]
          have he1 : e0OnlyFrame4 0 0 = 1 := rfl
          rw [he1, hb1]; ring
        · intro β _ hβ
          have hb0 : (basisE4 (spatialIdx4 i)) β = 0 := by
            fin_cases i <;> fin_cases β <;>
              simp [basisE4, spatialIdx4, EuclideanSpace.single] at hβ ⊢
          rw [hb0]; ring
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro α _ hα
        have he0 : e0OnlyFrame4 0 α = 0 := by
          dsimp only [e0OnlyFrame4]; simp [hα]
        simp_rw [he0, mul_zero, zero_mul, Finset.sum_const_zero]
      · intro h; exact False.elim (h (Finset.mem_univ 0))
    rw [h1]
    exact ((D.hg_bar_sync (mkSpacetimePt4 s_init w)).2 i).1
  have hg0i : g_sync z 0 (spatialIdx4 i) = 0 := by
    have hfu : f_i u = g_sync z 0 (spatialIdx4 i) := by
      dsimp only [f_i, u, w]; rw [mkSpacetimePt4_eta z]
    linarith only [hfu, hfu_eq_a, hfs_eq_a, hfs_zero]
  refine ⟨hg0i, ?_⟩
  -- Symmetry `g_sync z (spatialIdx4 i) 0 = g_sync z 0 (spatialIdx4 i)`:
  have hq_ball : Ψ_sync z ∈ Metric.ball (0 : SpacetimePt4) r_vac :=
    hUeq_sub (hZ_in_Ueq (z 0) hz0 (spatialPart4 z) hzw)
  have hsym_z : ∀ α β : Fin 4, S.g (Ψ_sync z) α β = S.g (Ψ_sync z) β α :=
    fun α β => (hvac_ball.lorentzian.symm (Ψ_sync z) hq_ball).apply β α
  have hpb_sym : g_sync z (spatialIdx4 i) 0 = g_sync z 0 (spatialIdx4 i) := by
    change (∑ α : Fin 4, ∑ β : Fin 4,
        S.g (Ψ_sync z) α β * pderivE4 (spatialIdx4 i) (fun r => Ψ_sync r α) z *
          pderivE4 0 (fun r => Ψ_sync r β) z) =
      ∑ α : Fin 4, ∑ β : Fin 4,
        S.g (Ψ_sync z) α β * pderivE4 0 (fun r => Ψ_sync r α) z *
          pderivE4 (spatialIdx4 i) (fun r => Ψ_sync r β) z
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    rw [hsym_z α β]; ring
  rw [hpb_sym, hg0i]

/-- **Stage IIIc Output Structure (`SynchronousTipVacuumData4`)**:
Packages a smooth (`C^∞`) local nonlinear 4D Einstein vacuum continuation `g_sync` in exact
synchronous gauge (`g_{00} = -1`, `g_{0, i+1} = g_{i+1, 0} = 0`) on an open spacetime ball
`U_sync = Metric.ball 0 r_sync` centered at the missing tip `0 : SpacetimePt4`, agreeing identically
with `D.g_bar` (and hence with the pulled-back physical vacuum metric `dev.pullbackMetric Φ` along
`D.tipToConeMap`) throughout the old subgraph `{z ∈ U_sync | z 0 < D.L_trans (spatialPart4 z)}`. -/
structure SynchronousTipVacuumData4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R Λ : ℝ) (Φ : SpacetimePt4 → M)
    (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4)
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A) where
  r_sync : ℝ
  hr_sync_pos : 0 < r_sync
  hr_sync_le_rx : r_sync ≤ D.r_x / 4
  hr_sync_le_ru : r_sync ≤ D.r_u / 4
  U_sync : Set SpacetimePt4
  hU_sync_def : U_sync = Metric.ball (0 : SpacetimePt4) r_sync
  hU_sync_open : IsOpen U_sync
  htip_mem : (0 : SpacetimePt4) ∈ U_sync
  Ψ_sync : SpacetimePt4 → SpacetimePt4
  hΨ_sync_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ_sync
  hΨ_sync_zero : Ψ_sync 0 = 0
  hΨ_sync_inj : Set.InjOn Ψ_sync U_sync
  hΨ_sync_det_pos : ∀ z ∈ U_sync, 0 < (jacMatrix4 Ψ_sync z).det
  hΨ_sync_id_below :
    ∀ z ∈ U_sync, z 0 ≤ D.L_trans (spatialPart4 z) → Ψ_sync z = z
  g_sync : Sym2Field4
  hg_sync_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_sync z μ ν) U_sync
  hg_sync_vac : SatisfiesEinsteinVacuum4 g_sync U_sync
  hg_sync_sync :
    ∀ z ∈ U_sync,
      g_sync z 0 0 = -1 ∧
      ∀ i : Fin 3, g_sync z 0 (spatialIdx4 i) = 0 ∧ g_sync z (spatialIdx4 i) 0 = 0
  hg_sync_tip : g_sync 0 = minkowskiMetric4 0
  hg_sync_near_mink :
    ∀ z ∈ U_sync, matL1Norm4 (g_sync z - etaMat4) ≤ 1 / 100
  hg_sync_eq_gbar :
    ∀ z ∈ U_sync, z 0 ≤ D.L_trans (spatialPart4 z) → g_sync z = D.g_bar z
  hg_sync_sub_tip :
    ∀ z ∈ U_sync, z 0 < D.L_trans (spatialPart4 z) →
      z ∈ D.U_sub_tip ∧
      g_sync z = pullbackSym2Field4 (dev.pullbackMetric Φ) D.tipToConeMap z

/-- **Tip Value and Identity Differential of `Ψ_sync` (`sync_map_zero_and_fderiv_id`)**:
At the translated tip `0 : SpacetimePt4`, `Ψ_sync 0 = 0` and `fderiv ℝ Ψ_sync 0 = id` via vertical
shooting along `e_0` and the `O(t²)` deviation across `D.L_trans` along spatial axes. -/
private lemma sync_map_zero_and_fderiv_id {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    (S : PeriodicReducedWaveData4 dev R Λ Φ W A D)
    {U_eq : Set State20} {V_ext : State20 → State20} {K_lip : ℝ}
    (hKlip_nn : 0 ≤ K_lip)
    (hVext_cd : ContDiff ℝ (⊤ : ℕ∞) V_ext)
    (hVext_eq : ∀ z ∈ U_eq, V_ext z = geodesicFrameSpray20 S.g z)
    (hVext_lip : ∀ z₁ z₂ : State20, ‖V_ext z₁ - V_ext z₂‖ ≤ K_lip * ‖z₁ - z₂‖)
    {flow : ℝ → State20 → State20}
    (hflow_ode : ∀ t z, HasDerivAt (fun τ => flow τ z) (V_ext (flow t z)) t)
    {η₀ s_init r_disk : ℝ}
    (hη0_pos : 0 < η₀) (hs_init_def : s_init = -η₀)
    (hrdisk_pos : 0 < r_disk) (hrdisk_lt_rx : r_disk < D.r_x)
    (hs_init_below : ∀ w ∈ Metric.ball (0 : Vec3) r_disk, s_init < D.L_trans w)
    (hZ_in_Ueq : ∀ u ∈ Ioo (-2 * η₀) (2 * η₀), ∀ w ∈ Metric.ball (0 : Vec3) r_disk,
      flow (u - s_init) (initSyncState20 s_init w) ∈ U_eq)
    {Z_pt : SpacetimePt4 → State20} {Ψ_sync : SpacetimePt4 → SpacetimePt4}
    (hZpt_def : ∀ z, Z_pt z = flow (z 0 - s_init) (initSyncState20 s_init (spatialPart4 z)))
    (hΨ_def : ∀ z, Ψ_sync z = state20Pos (Z_pt z))
    (hZpt_cd : ContDiff ℝ (⊤ : ℕ∞) Z_pt)
    (hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ_sync)
    (hZ_triv_below : ∀ w ∈ Metric.ball (0 : Vec3) r_disk,
      ∀ u ∈ Icc s_init (D.L_trans w), Z_pt (mkSpacetimePt4 u w) = initSyncState20 u w)
    (hΨ_triv_below : ∀ w ∈ Metric.ball (0 : Vec3) r_disk,
      ∀ u ∈ Icc s_init (D.L_trans w), Ψ_sync (mkSpacetimePt4 u w) = mkSpacetimePt4 u w) :
    (0 : Vec3) ∈ Metric.ball (0 : Vec3) r_disk ∧
    Ψ_sync 0 = 0 ∧
    DifferentiableAt ℝ Ψ_sync 0 ∧
    fderiv ℝ Ψ_sync 0 = ContinuousLinearMap.id ℝ SpacetimePt4 := by
  have h0_disk : (0 : Vec3) ∈ Metric.ball (0 : Vec3) r_disk := by simp [hrdisk_pos]
  have h0_Icc0 : (0 : ℝ) ∈ Icc s_init (D.L_trans 0) := by
    rw [D.hL_trans_zero]; exact ⟨by linarith only [hs_init_def, hη0_pos], le_rfl⟩
  have hmk00 : mkSpacetimePt4 0 (0 : Vec3) = 0 := by
    ext μ; fin_cases μ <;> simp [mkSpacetimePt4]
  have hΨ_zero : Ψ_sync 0 = 0 := by
    rw [← hmk00, hΨ_triv_below 0 h0_disk 0 h0_Icc0]
  have hZ_zero : Z_pt 0 = initSyncState20 0 0 := by
    rw [← hmk00]; exact hZ_triv_below 0 h0_disk 0 h0_Icc0
  have hΨ_diff0 : DifferentiableAt ℝ Ψ_sync 0 := hΨ_cd.differentiable (by simp) 0
  have hfderiv_e0 : (fderiv ℝ Ψ_sync 0) (basisE4 0) = basisE4 0 := by
    have hline : HasDerivAt (fun τ : ℝ => mkSpacetimePt4 τ (0 : Vec3)) (basisE4 0) 0 := by
      have heq : (fun τ : ℝ => mkSpacetimePt4 τ (0 : Vec3)) = fun τ => τ • basisE4 0 := by
        funext τ; ext κ; fin_cases κ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      rw [heq]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const (basisE4 0)
    have hd1 : HasDerivAt (fun τ : ℝ => Ψ_sync (mkSpacetimePt4 τ 0))
        ((fderiv ℝ Ψ_sync 0) (basisE4 0)) 0 := by
      have h0 : HasFDerivAt Ψ_sync (fderiv ℝ Ψ_sync 0) (mkSpacetimePt4 0 0) := by
        rw [hmk00]; exact hΨ_diff0.hasFDerivAt
      exact h0.comp_hasDerivAt (0 : ℝ) hline
    have hdZ : HasDerivAt (fun τ : ℝ => Z_pt (mkSpacetimePt4 τ 0))
        (geodesicFrameSpray20 S.g (initSyncState20 0 0)) 0 := by
      have hfn : (fun τ : ℝ => Z_pt (mkSpacetimePt4 τ 0)) =
          fun τ => flow (τ - s_init) (initSyncState20 s_init 0) := by
        funext τ; rw [hZpt_def, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      rw [hfn]
      have hsub0 : HasDerivAt (fun r : ℝ => r - s_init) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).sub_const s_init
      have h1 := (hflow_ode (0 - s_init) (initSyncState20 s_init 0)).scomp (0 : ℝ) hsub0
      have h2 : flow (0 - s_init) (initSyncState20 s_init 0) = Z_pt 0 := by
        rw [← hmk00, hZpt_def, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      have hU : flow (0 - s_init) (initSyncState20 s_init 0) ∈ U_eq :=
        hZ_in_Ueq 0 ⟨by linarith only [hη0_pos], by linarith only [hη0_pos]⟩ 0 h0_disk
      rw [hVext_eq _ hU, h2, hZ_zero, one_smul] at h1
      exact h1
    have hd2 : HasDerivAt (fun τ : ℝ => Ψ_sync (mkSpacetimePt4 τ 0)) (basisE4 0) 0 := by
      have hfnΨ : (fun τ : ℝ => Ψ_sync (mkSpacetimePt4 τ 0)) =
          fun τ => state20Pos (Z_pt (mkSpacetimePt4 τ 0)) := funext fun τ => hΨ_def _
      rw [hfnΨ]
      have hc := state20Pos.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdZ
      have hval : state20Pos (geodesicFrameSpray20 S.g (initSyncState20 0 0)) = basisE4 0 := by
        dsimp only [geodesicFrameSpray20, initSyncState20]
        rw [state20Pos_mkState20]
        have hfr : ∀ μ : Fin 4,
            state20Frame (mkState20 (mkSpacetimePt4 0 0) e0OnlyFrame4) 0 μ = e0OnlyFrame4 0 μ :=
          state20Frame_mkState20 _ _ 0
        simp_rw [hfr]
        rw [Fin.sum_univ_four]; simp [e0OnlyFrame4]
      rwa [hval] at hc
    exact hd1.unique hd2
  have hmk_cont : Continuous (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) := by
    have heq : (fun q : ℝ × Vec3 => mkSpacetimePt4 q.1 q.2) = fun q =>
        q.1 • basisE4 0 + ∑ j : Fin 3, (q.2 j) • basisE4 (spatialIdx4 j) := by
      funext q; ext ν; rw [mkSpacetimePt4_eq_basis_sum]
    rw [heq]
    exact (continuous_fst.smul continuous_const).add (continuous_finsetSum _ fun j _ =>
      (((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp continuous_snd).smul continuous_const))
  let K_flow : Set State20 :=
    (fun q : ℝ × Vec3 => Z_pt (mkSpacetimePt4 q.1 q.2)) ''
      (Icc s_init 0 ×ˢ Metric.closedBall (0 : Vec3) (r_disk / 2))
  have hKflow_comp : IsCompact K_flow :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) (r_disk / 2))).image
      (hZpt_cd.continuous.comp hmk_cont)
  obtain ⟨B_V, hBV⟩ := hKflow_comp.exists_bound_of_continuousOn hVext_cd.continuous.norm.continuousOn
  obtain ⟨M_V, hMV_def⟩ : ∃ v : ℝ, v = max B_V 0 := ⟨_, rfl⟩
  have hMV_nn : 0 ≤ M_V := hMV_def ▸ le_max_right _ _
  have hMV_bd : ∀ τ ∈ Icc s_init 0, ∀ w ∈ Metric.closedBall (0 : Vec3) (r_disk / 2),
      ‖V_ext (Z_pt (mkSpacetimePt4 τ w))‖ ≤ M_V := by
    intro τ hτ w hw
    have hmem : Z_pt (mkSpacetimePt4 τ w) ∈ K_flow := ⟨(τ, w), ⟨hτ, hw⟩, rfl⟩
    have h1 : ‖V_ext (Z_pt (mkSpacetimePt4 τ w))‖ ≤ B_V := by
      simpa [norm_norm] using hBV _ hmem
    exact h1.trans (hMV_def ▸ le_max_left _ _)
  have hfderiv_sp : ∀ i : Fin 3,
      (fderiv ℝ Ψ_sync 0) (basisE4 (spatialIdx4 i)) = basisE4 (spatialIdx4 i) := by
    intro i
    have hline : HasDerivAt (fun t : ℝ => t • basisE4 (spatialIdx4 i))
        (basisE4 (spatialIdx4 i)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (basisE4 (spatialIdx4 i))
    have hd_slope : Tendsto
        (fun t : ℝ => t⁻¹ • (Ψ_sync (t • basisE4 (spatialIdx4 i)) - Ψ_sync 0))
        (𝓝[>] (0 : ℝ)) (𝓝 ((fderiv ℝ Ψ_sync 0) (basisE4 (spatialIdx4 i)))) := by
      have hfd0 : HasFDerivAt Ψ_sync (fderiv ℝ Ψ_sync 0) ((0 : ℝ) • basisE4 (spatialIdx4 i)) := by
        rw [zero_smul]; exact hΨ_diff0.hasFDerivAt
      have hc := hfd0.comp_hasDerivAt (0 : ℝ) hline
      have hs := hc.tendsto_slope_zero_right
      simpa [zero_smul, zero_add] using hs
    obtain ⟨C_quad, hCq_def⟩ : ∃ v : ℝ,
        v = ‖(state20Pos : State20 →L[ℝ] SpacetimePt4)‖ * (K_lip * M_V * (4 * Λ) ^ 2) := ⟨_, rfl⟩
    have hquad_bd : ∀ t ∈ Ioo (0 : ℝ) (r_disk / 2),
        ‖Ψ_sync (t • basisE4 (spatialIdx4 i)) - t • basisE4 (spatialIdx4 i)‖ ≤ C_quad * t ^ 2 := by
      intro t ht
      let w_t : Vec3 := t • basisVec3 i
      have hbi_norm : ‖basisVec3 i‖ = 1 := by fin_cases i <;> simp [basisVec3]
      have hwt_norm : ‖w_t‖ = t := by
        dsimp only [w_t]; rw [norm_smul, Real.norm_of_nonneg ht.1.le, hbi_norm, mul_one]
      have hwt_cb : w_t ∈ Metric.closedBall (0 : Vec3) (r_disk / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right, hwt_norm]; exact ht.2.le
      have hwt_ball : w_t ∈ Metric.ball (0 : Vec3) r_disk := by
        rw [Metric.mem_ball, dist_zero_right, hwt_norm]; linarith only [ht.2, hrdisk_pos]
      have hmk_wt : mkSpacetimePt4 0 w_t = t • basisE4 (spatialIdx4 i) := by
        have h := mkSpacetimePt4_add_smul_spatial 0 t 0 i
        rw [zero_add, hmk00, zero_add] at h
        exact h
      rw [← hmk_wt]
      by_cases hL_nn : 0 ≤ D.L_trans w_t
      · have h0_in : (0 : ℝ) ∈ Icc s_init (D.L_trans w_t) :=
          ⟨by linarith only [hs_init_def, hη0_pos], hL_nn⟩
        rw [hΨ_triv_below w_t hwt_ball 0 h0_in, sub_self, norm_zero, hCq_def]
        positivity
      · have hL_neg : D.L_trans w_t < 0 := lt_of_not_ge hL_nn
        let u_L := D.L_trans w_t
        have hs_lt_uL : s_init < u_L := hs_init_below w_t hwt_ball
        have huL_Icc_s0 : Icc u_L 0 ⊆ Icc s_init 0 := fun τ hτ => ⟨le_trans hs_lt_uL.le hτ.1, hτ.2⟩
        let γ₁ : ℝ → State20 := fun τ => Z_pt (mkSpacetimePt4 τ w_t)
        let γ₂ : ℝ → State20 := fun τ => initSyncState20 τ w_t
        let g_diff : ℝ → State20 := fun τ => γ₁ τ - γ₂ τ
        have hγ₁_hd : ∀ τ : ℝ, HasDerivAt γ₁ (V_ext (γ₁ τ)) τ := by
          intro τ
          have hfn : ((fun τ' => flow τ' (initSyncState20 s_init w_t)) ∘ fun r => r - s_init) = γ₁ := by
            funext r; dsimp only [Function.comp_def, γ₁]
            rw [hZpt_def, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
          have hsub : HasDerivAt (fun r : ℝ => r - s_init) 1 τ := by
            simpa using (hasDerivAt_id τ).sub_const s_init
          have h1 := (hflow_ode (τ - s_init) (initSyncState20 s_init w_t)).scomp τ hsub
          have h2 : flow (τ - s_init) (initSyncState20 s_init w_t) = γ₁ τ := by
            rw [← hfn]; rfl
          rw [hfn, h2, one_smul] at h1
          exact h1
        have hγ₂_hd : ∀ τ : ℝ, HasDerivAt γ₂ (basisState20 0) τ := by
          intro τ
          have heq : γ₂ = fun r : ℝ => γ₂ 0 + r • basisState20 0 := by
            funext r
            dsimp only [γ₂]
            rw [initSyncState20_eq_linear r w_t, initSyncState20_eq_linear 0 w_t,
              zero_smul, zero_add]
            abel
          rw [heq]
          simpa using ((hasDerivAt_id τ).smul_const (basisState20 0)).const_add (γ₂ 0)
        have hgdiff_hd : ∀ τ : ℝ, HasDerivAt g_diff (V_ext (γ₁ τ) - basisState20 0) τ :=
          fun τ => (hγ₁_hd τ).sub (hγ₂_hd τ)
        have hgdiff_zero_below : ∀ τ ∈ Icc s_init u_L, g_diff τ = 0 :=
          fun τ hτ => sub_eq_zero.mpr (hZ_triv_below w_t hwt_ball τ hτ)
        have hVuL_eq : V_ext (γ₁ u_L) = basisState20 0 := by
          have hsl1 := (hgdiff_hd u_L).tendsto_slope_zero_left
          have hev0 : (fun h : ℝ => h⁻¹ • (g_diff (u_L + h) - g_diff u_L)) =ᶠ[𝓝[<] (0 : ℝ)]
              fun _ => (0 : State20) := by
            filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hs_lt_uL)] with h hh
            rw [hgdiff_zero_below (u_L + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩,
              hgdiff_zero_below u_L ⟨hs_lt_uL.le, le_rfl⟩, sub_zero, smul_zero]
          have h0 : V_ext (γ₁ u_L) - basisState20 0 = 0 :=
            tendsto_nhds_unique hsl1 (tendsto_const_nhds.congr' hev0.symm)
          exact sub_eq_zero.mp h0
        have hγ₁_lip_uL : ∀ τ ∈ Icc u_L 0, ‖γ₁ τ - γ₁ u_L‖ ≤ M_V * (- u_L) := by
          intro τ hτ
          have hmvt := (convex_Icc u_L 0).norm_image_sub_le_of_norm_deriv_le
            (fun r _ => (hγ₁_hd r).differentiableAt)
            (fun r hr => by
              rw [(hγ₁_hd r).deriv]
              exact hMV_bd r (huL_Icc_s0 hr) w_t hwt_cb)
            ⟨le_rfl, hL_neg.le⟩ hτ
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ.1)] at hmvt
          exact hmvt.trans (mul_le_mul_of_nonneg_left (by linarith only [hτ.2]) hMV_nn)
        have hgdiff0_le : ‖g_diff 0‖ ≤ K_lip * M_V * u_L ^ 2 := by
          have hmvt := (convex_Icc u_L 0).norm_image_sub_le_of_norm_deriv_le
            (fun r _ => (hgdiff_hd r).differentiableAt)
            (fun r hr => by
              rw [(hgdiff_hd r).deriv, ← hVuL_eq]
              exact (hVext_lip (γ₁ r) (γ₁ u_L)).trans
                (mul_le_mul_of_nonneg_left (hγ₁_lip_uL r hr) hKlip_nn))
            ⟨le_rfl, hL_neg.le⟩ ⟨hL_neg.le, le_rfl⟩
          rw [hgdiff_zero_below u_L ⟨hs_lt_uL.le, le_rfl⟩, sub_zero,
            Real.norm_eq_abs, zero_sub, abs_neg, abs_of_neg hL_neg] at hmvt
          linarith [show K_lip * (M_V * -u_L) * -u_L = K_lip * M_V * u_L ^ 2 by ring, hmvt]
        have huL_le_4Λt : |u_L| ≤ 4 * Λ * t := by
          have hw_2rx : w_t ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
            rw [Metric.mem_closedBall, dist_zero_right, hwt_norm]
            linarith only [ht.2, hrdisk_lt_rx, D.hrx_pos]
          have h0_2rx : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
            rw [Metric.mem_closedBall, dist_zero_right]; simp [D.hrx_pos.le]
          have hlip := D.hL_trans_lip w_t hw_2rx 0 h0_2rx
          simpa [u_L, D.hL_trans_zero, sub_zero, hwt_norm] using hlip
        have huL_sq : u_L ^ 2 ≤ (4 * Λ) ^ 2 * t ^ 2 := by
          have h := sq_abs u_L ▸ pow_le_pow_left₀ (abs_nonneg u_L) huL_le_4Λt 2
          linarith [show (4 * Λ * t) ^ 2 = (4 * Λ) ^ 2 * t ^ 2 by ring, h]
        have hpos_diff : Ψ_sync (mkSpacetimePt4 0 w_t) - mkSpacetimePt4 0 w_t =
            state20Pos (g_diff 0) := by
          dsimp only [g_diff, γ₁, γ₂, initSyncState20]
          rw [hΨ_def, map_sub, state20Pos_mkState20]
        rw [hpos_diff]
        calc ‖state20Pos (g_diff 0)‖
            ≤ ‖(state20Pos : State20 →L[ℝ] SpacetimePt4)‖ * ‖g_diff 0‖ :=
              state20Pos.le_opNorm _
          _ ≤ ‖(state20Pos : State20 →L[ℝ] SpacetimePt4)‖ * (K_lip * M_V * u_L ^ 2) :=
              mul_le_mul_of_nonneg_left hgdiff0_le (norm_nonneg _)
          _ ≤ ‖(state20Pos : State20 →L[ℝ] SpacetimePt4)‖ * (K_lip * M_V * ((4 * Λ) ^ 2 * t ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left huL_sq (mul_nonneg hKlip_nn hMV_nn)) (norm_nonneg _)
          _ = C_quad * t ^ 2 := by rw [hCq_def]; ring
    have hd_norm0 : Tendsto
        (fun t : ℝ => ‖t⁻¹ • (Ψ_sync (t • basisE4 (spatialIdx4 i)) - Ψ_sync 0) -
          basisE4 (spatialIdx4 i)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0_tend : Tendsto (fun t : ℝ => C_quad * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Tendsto (fun t : ℝ => C_quad * t) (𝓝 (0 : ℝ)) (𝓝 (C_quad * 0)) :=
          tendsto_const_nhds.mul tendsto_id
        rw [mul_zero] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0_tend
      filter_upwards [Ioo_mem_nhdsGT (half_pos hrdisk_pos)] with t ht
      rw [hΨ_zero, sub_zero]
      have hrew : t⁻¹ • Ψ_sync (t • basisE4 (spatialIdx4 i)) - basisE4 (spatialIdx4 i) =
          t⁻¹ • (Ψ_sync (t • basisE4 (spatialIdx4 i)) - t • basisE4 (spatialIdx4 i)) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht.1]
      have hq := hquad_bd t ht
      calc t⁻¹ * ‖Ψ_sync (t • basisE4 (spatialIdx4 i)) - t • basisE4 (spatialIdx4 i)‖
          ≤ t⁻¹ * (C_quad * t ^ 2) := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr ht.1.le)
        _ = C_quad * t := by field_simp [ht.1.ne']
    have hd_tend2 : Tendsto
        (fun t : ℝ => t⁻¹ • (Ψ_sync (t • basisE4 (spatialIdx4 i)) - Ψ_sync 0))
        (𝓝[>] (0 : ℝ)) (𝓝 (basisE4 (spatialIdx4 i))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hd_norm0
    exact tendsto_nhds_unique hd_slope hd_tend2
  refine ⟨h0_disk, hΨ_zero, hΨ_diff0, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hv_sum : v = (v 0) • basisE4 0 + ∑ i : Fin 3, (v (spatialIdx4 i)) • basisE4 (spatialIdx4 i) := by
    ext ν
    have h1 := congrArg (fun p : SpacetimePt4 => p ν) (mkSpacetimePt4_eta v).symm
    rw [h1, mkSpacetimePt4_eq_basis_sum]
    rfl
  calc (fderiv ℝ Ψ_sync 0) v
      = (fderiv ℝ Ψ_sync 0) ((v 0) • basisE4 0 + ∑ i : Fin 3, (v (spatialIdx4 i)) • basisE4 (spatialIdx4 i)) := by
          congr 1
    _ = (v 0) • basisE4 0 + ∑ i : Fin 3, (v (spatialIdx4 i)) • basisE4 (spatialIdx4 i) := by
          rw [map_add, map_smul, map_sum, hfderiv_e0]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hfderiv_sp i]
    _ = v := hv_sum.symm

private lemma basisE4_apply_eq_ite (a α : Fin 4) :
    (basisE4 a) α = if a = α then 1 else 0 := by
  fin_cases a <;> fin_cases α <;> simp [basisE4, EuclideanSpace.single]

private lemma basisE4_apply_eq_one_apply (ν μ : Fin 4) :
    (basisE4 ν) μ = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [basisE4, EuclideanSpace.single]

private lemma minkowskiMetric4_zero_eq_etaMat4 :
    minkowskiMetric4 0 = etaMat4 := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> rfl

private lemma contDiff_joint_initSyncState20 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => initSyncState20 p.1 p.2) := by
  have heq : (fun p : ℝ × Vec3 => initSyncState20 p.1 p.2) = fun p =>
      p.1 • basisState20 0 +
        ((p.2 0) • basisState20 1 + (p.2 1) • basisState20 2 + (p.2 2) • basisState20 3) +
        basisState20 (frameIdx20 0 0) :=
    funext fun p => initSyncState20_eq_linear p.1 p.2
  rw [heq]
  exact ((contDiff_fst.smul contDiff_const).add
    (((((EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).smul contDiff_const).add
      (((EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).smul contDiff_const)).add
      (((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).smul contDiff_const))).add
    contDiff_const

private lemma norm_mkSpacetimePt4_and_initSyncState20_bounds
    {r_vac B₂₀ R₂₀ : ℝ} (hrvac_pos : 0 < r_vac)
    (hB20_def : B₂₀ = ∑ k : Fin 20, ‖basisState20 k‖)
    (hR20_def : R₂₀ = ‖initSyncState20 0 0‖ + B₂₀ * (r_vac + 1) + 1)
    (u : ℝ) (w : Vec3) (hu : |u| ≤ r_vac / 8) (hw : ‖w‖ ≤ r_vac / 16) :
    ‖mkSpacetimePt4 u w‖ ≤ r_vac / 2 ∧
    mkSpacetimePt4 u w ∈ Metric.ball (0 : SpacetimePt4) r_vac ∧
    ‖initSyncState20 u w‖ ≤ R₂₀ := by
  have hB20_nn : 0 ≤ B₂₀ := hB20_def ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpt_norm : ‖mkSpacetimePt4 u w‖ ≤ |u| + 3 * ‖w‖ := by
    have heq : mkSpacetimePt4 u w =
        u • basisE4 0 + ∑ j : Fin 3, (w j) • basisE4 (spatialIdx4 j) := by
      ext ν; rw [mkSpacetimePt4_eq_basis_sum]
    rw [heq]
    have hb0 : ‖basisE4 0‖ = 1 := norm_basisE4_zero
    have hbj : ∀ j : Fin 3, ‖basisE4 (spatialIdx4 j)‖ = 1 := by
      intro j; fin_cases j <;> simp [basisE4, spatialIdx4]
    calc ‖u • basisE4 0 + ∑ j : Fin 3, (w j) • basisE4 (spatialIdx4 j)‖
        ≤ ‖u • basisE4 0‖ + ‖∑ j : Fin 3, (w j) • basisE4 (spatialIdx4 j)‖ := norm_add_le _ _
      _ ≤ |u| + ∑ j : Fin 3, ‖(w j) • basisE4 (spatialIdx4 j)‖ := by
          refine add_le_add ?_ (norm_sum_le _ _)
          rw [norm_smul, Real.norm_eq_abs, hb0, mul_one]
      _ ≤ |u| + ∑ _ : Fin 3, ‖w‖ := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_smul, hbj j, mul_one]
          exact PiLp.norm_apply_le w j
      _ = |u| + 3 * ‖w‖ := by simp
  have hpt_le_half : ‖mkSpacetimePt4 u w‖ ≤ r_vac / 2 := by
    linarith only [hpt_norm, hu, hw, hrvac_pos]
  have hpt_ball : mkSpacetimePt4 u w ∈ Metric.ball (0 : SpacetimePt4) r_vac := by
    rw [Metric.mem_ball, dist_zero_right]; linarith only [hpt_le_half, hrvac_pos]
  have hdiff_20 : initSyncState20 u w - initSyncState20 0 0 =
      u • basisState20 0 +
        ((w 0) • basisState20 1 + (w 1) • basisState20 2 + (w 2) • basisState20 3) := by
    rw [initSyncState20_eq_linear u w, initSyncState20_eq_linear 0 0]
    simp
  have hb_le_B : ∀ k : Fin 20, ‖basisState20 k‖ ≤ B₂₀ := fun k => by
    rw [hB20_def]
    exact Finset.single_le_sum (f := fun j : Fin 20 => ‖basisState20 j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hdiff_norm : ‖initSyncState20 u w - initSyncState20 0 0‖ ≤ B₂₀ * r_vac := by
    rw [hdiff_20]
    have hn0 : ‖u • basisState20 0‖ ≤ |u| * B₂₀ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb_le_B 0) (abs_nonneg u)
    have hn1 : ‖(w 0) • basisState20 1‖ ≤ ‖w‖ * B₂₀ := by
      rw [norm_smul]; exact mul_le_mul (PiLp.norm_apply_le w 0) (hb_le_B 1) (norm_nonneg _) (norm_nonneg w)
    have hn2 : ‖(w 1) • basisState20 2‖ ≤ ‖w‖ * B₂₀ := by
      rw [norm_smul]; exact mul_le_mul (PiLp.norm_apply_le w 1) (hb_le_B 2) (norm_nonneg _) (norm_nonneg w)
    have hn3 : ‖(w 2) • basisState20 3‖ ≤ ‖w‖ * B₂₀ := by
      rw [norm_smul]; exact mul_le_mul (PiLp.norm_apply_le w 2) (hb_le_B 3) (norm_nonneg _) (norm_nonneg w)
    have htri1 := norm_add_le (u • basisState20 0)
      ((w 0) • basisState20 1 + (w 1) • basisState20 2 + (w 2) • basisState20 3)
    have htri2 := norm_add_le ((w 0) • basisState20 1 + (w 1) • basisState20 2) ((w 2) • basisState20 3)
    have htri3 := norm_add_le ((w 0) • basisState20 1) ((w 1) • basisState20 2)
    have hsum_le : (|u| + 3 * ‖w‖) * B₂₀ ≤ r_vac * B₂₀ :=
      mul_le_mul_of_nonneg_right (by linarith only [hu, hw, hrvac_pos]) hB20_nn
    nlinarith only [htri1, htri2, htri3, hn0, hn1, hn2, hn3, hsum_le]
  have hz_norm_le : ‖initSyncState20 u w‖ ≤ R₂₀ := by
    have htri : ‖initSyncState20 u w‖ ≤
        ‖initSyncState20 0 0‖ + ‖initSyncState20 u w - initSyncState20 0 0‖ := by
      calc ‖initSyncState20 u w‖ =
          ‖initSyncState20 0 0 + (initSyncState20 u w - initSyncState20 0 0)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [hR20_def]; nlinarith only [htri, hdiff_norm, hB20_nn]
  exact ⟨hpt_le_half, hpt_ball, hz_norm_le⟩

private lemma sync_metric_eq_gbar_below_graph {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A)
    (S : PeriodicReducedWaveData4 dev R Λ Φ W A D)
    {r_vac r_disk r_sync : ℝ}
    (hrdisk_lt_rx : r_disk < D.r_x)
    (hrsync_le_ru : r_sync ≤ D.r_u / 4)
    (hL_cont : ContinuousOn D.L_trans (Metric.ball (0 : Vec3) D.r_x))
    (hSg_eq_below : ∀ z ∈ Metric.ball (0 : SpacetimePt4) r_vac,
      z 0 ≤ D.L_trans (spatialPart4 z) → S.g z = D.g_bar z)
    {Ψ_sync : SpacetimePt4 → SpacetimePt4} {g_sync : Sym2Field4}
    (hg_sync_def : g_sync = pullbackSym2Field4 S.g Ψ_sync)
    (hU_sync_ball : ∀ z ∈ Metric.ball (0 : SpacetimePt4) r_sync,
      spatialPart4 z ∈ Metric.ball (0 : Vec3) r_disk ∧
      Ψ_sync z ∈ Metric.ball (0 : SpacetimePt4) r_vac)
    (hg_sync_cont : ∀ μ ν : Fin 4,
      ContinuousOn (fun z => g_sync z μ ν) (Metric.ball (0 : SpacetimePt4) r_sync))
    (hΨ_id_below : ∀ z ∈ Metric.ball (0 : SpacetimePt4) r_sync,
      z 0 ≤ D.L_trans (spatialPart4 z) → Ψ_sync z = z) :
    (∀ z ∈ Metric.ball (0 : SpacetimePt4) r_sync,
      z 0 ≤ D.L_trans (spatialPart4 z) → g_sync z = D.g_bar z) ∧
    (∀ z ∈ Metric.ball (0 : SpacetimePt4) r_sync,
      z 0 < D.L_trans (spatialPart4 z) →
        z ∈ D.U_sub_tip ∧
        g_sync z = pullbackSym2Field4 (dev.pullbackMetric Φ) D.tipToConeMap z) := by
  let U_sync : Set SpacetimePt4 := Metric.ball (0 : SpacetimePt4) r_sync
  have hg_sync_eq_strict : ∀ z ∈ U_sync, z 0 < D.L_trans (spatialPart4 z) →
      g_sync z = D.g_bar z := by
    intro z hz hlt
    let Ω_old : Set SpacetimePt4 :=
      {q : SpacetimePt4 | q ∈ U_sync ∧ q 0 < D.L_trans (spatialPart4 q)}
    have hΩ_nhds : Ω_old ∈ nhds z := by
      have hgap_cont : ContinuousAt (fun q : SpacetimePt4 => D.L_trans (spatialPart4 q) - q 0) z := by
        have hcL : ContinuousOn (fun q : SpacetimePt4 => D.L_trans (spatialPart4 q)) U_sync :=
          hL_cont.comp continuous_spatialPart4.continuousOn fun q hq =>
            Metric.ball_subset_ball hrdisk_lt_rx.le (hU_sync_ball q hq).1
        exact (hcL.continuousAt (Metric.isOpen_ball.mem_nhds hz)).sub
          (coordCLM4 0).continuous.continuousAt
      filter_upwards [Metric.isOpen_ball.mem_nhds hz,
        hgap_cont.eventually (lt_mem_nhds (sub_pos.mpr hlt))] with q hq1 hq2
      exact ⟨hq1, sub_pos.mp hq2⟩
    have hev_Ψ : ∀ α : Fin 4, (fun q : SpacetimePt4 => Ψ_sync q α) =ᶠ[nhds z]
        fun q => q α := by
      intro α
      filter_upwards [hΩ_nhds] with q hq
      rw [hΨ_id_below q hq.1 hq.2.le]
    have hdΨ_id : ∀ a α : Fin 4,
        pderivE4 a (fun q => Ψ_sync q α) z = if a = α then 1 else 0 := by
      intro a α
      rw [pderivE4_eq_of_eventuallyEq a (hev_Ψ α)]
      change (fderiv ℝ (coordCLM4 α : SpacetimePt4 → ℝ) z) (basisE4 a) = if a = α then 1 else 0
      rw [(coordCLM4 α).fderiv]
      exact basisE4_apply_eq_ite a α
    have hz_ball_vac : z ∈ Metric.ball (0 : SpacetimePt4) r_vac := by
      rw [← hΨ_id_below z hz hlt.le]
      exact (hU_sync_ball z hz).2
    rw [hg_sync_def]
    ext μ ν
    change (∑ α : Fin 4, ∑ β : Fin 4,
      S.g (Ψ_sync z) α β * pderivE4 μ (fun q => Ψ_sync q α) z *
        pderivE4 ν (fun q => Ψ_sync q β) z) = D.g_bar z μ ν
    rw [hΨ_id_below z hz hlt.le, hSg_eq_below z hz_ball_vac hlt.le]
    simp_rw [hdΨ_id]
    rw [Finset.sum_eq_single μ]
    · rw [Finset.sum_eq_single ν]
      · simp only [↓reduceIte]; ring
      · intro β _ hβ
        simp only [Ne.symm hβ, ↓reduceIte]; ring
      · intro h; exact False.elim (h (Finset.mem_univ ν))
    · intro α _ hα
      have h0 : (if μ = α then (1 : ℝ) else 0) = 0 := by
        simp only [Ne.symm hα, ↓reduceIte]
      simp_rw [h0, mul_zero, zero_mul, Finset.sum_const_zero]
    · intro h; exact False.elim (h (Finset.mem_univ μ))
  have hg_sync_eq_gbar : ∀ z ∈ U_sync, z 0 ≤ D.L_trans (spatialPart4 z) →
      g_sync z = D.g_bar z := by
    intro z hz hle
    by_cases hlt : z 0 < D.L_trans (spatialPart4 z)
    · exact hg_sync_eq_strict z hz hlt
    · have heq_L : z 0 = D.L_trans (spatialPart4 z) := le_antisymm hle (le_of_not_gt hlt)
      let z_seq : ℕ → SpacetimePt4 := fun n => z - (1 / ((n : ℝ) + 2)) • basisE4 0
      have hz_tend : Tendsto z_seq atTop (𝓝 z) := by
        have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2)) • basisE4 0) atTop (𝓝 0) := by
          have hi : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            simpa [one_div, Function.comp_def] using
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using hi.smul_const (basisE4 0)
        simpa [z_seq] using (tendsto_const_nhds (x := z)).sub h1
      have hev_in : ∀ᶠ n : ℕ in atTop, z_seq n ∈ U_sync :=
        hz_tend.eventually (Metric.isOpen_ball.mem_nhds hz)
      have hev_eq : ∀ μ ν : Fin 4,
          (fun n : ℕ => g_sync (z_seq n) μ ν) =ᶠ[atTop]
          (fun n : ℕ => D.g_bar (z_seq n) μ ν) := by
        intro μ ν
        filter_upwards [hev_in] with n hn
        have hsp_eq : spatialPart4 (z_seq n) = spatialPart4 z := by
          ext j; dsimp only [z_seq, spatialPart4]
          simp [basisE4]
        have hz0_lt : (z_seq n) 0 < D.L_trans (spatialPart4 (z_seq n)) := by
          rw [hsp_eq, ← heq_L]
          dsimp only [z_seq]
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) :=
            div_pos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hb0 : (basisE4 0) 0 = 1 := by simp [basisE4, EuclideanSpace.single]
          rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hb0, mul_one]
          linarith only [hpos]
        exact congrFun (congrFun (hg_sync_eq_strict (z_seq n) hn hz0_lt) μ) ν
      ext μ ν
      have ht1 : Tendsto (fun n : ℕ => g_sync (z_seq n) μ ν) atTop (𝓝 (g_sync z μ ν)) :=
        ((hg_sync_cont μ ν).continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.comp hz_tend
      have ht2 : Tendsto (fun n : ℕ => D.g_bar (z_seq n) μ ν) atTop (𝓝 (D.g_bar z μ ν)) :=
        ((D.hg_bar_cd μ ν).continuous.tendsto z).comp hz_tend
      exact tendsto_nhds_unique ht1 (ht2.congr' (hev_eq μ ν).symm)
  refine ⟨hg_sync_eq_gbar, fun z hz hlt => ?_⟩
  have hzn : ‖z‖ < r_sync := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz0_abs : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
  have hz_sub : z ∈ D.U_sub_tip := by
    rw [D.hU_sub_def]
    refine ⟨?_, hlt, ?_⟩
    · have h1 := (abs_le.mp hz0_abs).1
      linarith only [h1, hzn, hrsync_le_ru, D.hru_pos]
    · exact Metric.ball_subset_ball hrdisk_lt_rx.le (hU_sync_ball z hz).1
  refine ⟨hz_sub, ?_⟩
  rw [hg_sync_eq_gbar z hz hlt.le, D.hg_bar_pullback_eq z hz_sub]

/-- **Stage IIIc Main Existence Theorem (`exists_synchronous_vacuum_continuation_near_tip`)**:
Combines `reduced_wave_satisfies_vacuum_near_tip` with unit normal geodesic shooting from an earlier
synchronous slice `u = s_init < 0`, ODE uniqueness on the old subgraph, `O(‖w‖²)` tip differential
identity `dΨ_sync(0) = id`, the inverse function theorem, Gauss's Lemma, and pullback covariance
`satisfiesEinsteinVacuum4_pullback` to construct `SynchronousTipVacuumData4 dev R Λ Φ W A D`. -/
theorem exists_synchronous_vacuum_continuation_near_tip {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hΛ : (2 : ℝ) ≤ Λ) {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    (D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A) :
    Nonempty (SynchronousTipVacuumData4 dev R Λ Φ W A D) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  obtain ⟨S, r_vac, hrvac_pos, hrvac_le_rx4, hrvac_le_ru4,
    hball_sub_slab, hvac_ball, hSg_eq_below⟩ :=
    reduced_wave_satisfies_vacuum_near_tip hΛ D
  -- Continuity of `D.L_trans` on `ball 0 D.r_x`:
  have hL_cont : ContinuousOn D.L_trans (Metric.ball (0 : Vec3) D.r_x) := by
    refine Metric.continuousOn_iff.mpr fun x hx ε hε => ?_
    refine ⟨min (D.r_x - ‖x‖) (ε / (4 * Λ + 1)),
      lt_min (by rw [Metric.mem_ball, dist_zero_right] at hx; linarith) (div_pos hε (by positivity)),
      fun y hy hdist => ?_⟩
    have hx_cl : x ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
    have hy_cl : y ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
    rw [Real.dist_eq]
    have hlip := D.hL_trans_lip y hy_cl x hx_cl
    rw [← dist_eq_norm] at hlip
    have hd_lt : dist y x < ε / (4 * Λ + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hm : (4 * Λ) * dist y x < (4 * Λ + 1) * (ε / (4 * Λ + 1)) := by
      nlinarith [dist_nonneg (x := y) (y := x), hΛ_pos, hd_lt]
    rw [mul_div_cancel₀ _ (by positivity)] at hm
    linarith
  -- Step 1: Globally extend `geodesicFrameSpray20 S.g` around `K₂₀ ⊆ Ω₂₀` and construct global flow.
  let Ω₂₀ : Set State20 := state20Pos ⁻¹' Metric.ball (0 : SpacetimePt4) r_vac
  have hΩ20_open : IsOpen Ω₂₀ := Metric.isOpen_ball.preimage state20Pos.continuous
  obtain ⟨B₂₀, hB20_def⟩ : ∃ v : ℝ, v = ∑ k : Fin 20, ‖basisState20 k‖ := ⟨_, rfl⟩
  obtain ⟨R₂₀, hR20_def⟩ : ∃ v : ℝ,
      v = ‖initSyncState20 0 0‖ + B₂₀ * (r_vac + 1) + 1 := ⟨_, rfl⟩
  let K₂₀ : Set State20 :=
    Metric.closedBall (0 : State20) R₂₀ ∩
      (state20Pos ⁻¹' Metric.closedBall (0 : SpacetimePt4) (r_vac / 2))
  have hK20_comp : IsCompact K₂₀ :=
    (isCompact_closedBall (0 : State20) R₂₀).inter_right
      (Metric.isClosed_closedBall.preimage state20Pos.continuous)
  have hK20_sub : K₂₀ ⊆ Ω₂₀ := fun z hz =>
    Set.mem_preimage.mpr (Metric.closedBall_subset_ball (half_lt_self hrvac_pos) hz.2)
  have hVloc_cd : ContDiffOn ℝ (⊤ : ℕ∞) (geodesicFrameSpray20 S.g) Ω₂₀ :=
    contDiffOn_geodesicFrameSpray20 Metric.isOpen_ball
      (fun α β => (S.hg_cd α β).mono hball_sub_slab) hvac_ball.lorentzian
  obtain ⟨U_eq, V_ext, K_lip, hUeq_open, hK20_Ueq, hUeq_sub,
    hVext_cd, hVext_eq, hKlip_nn, hVext_fderiv⟩ :=
    exists_global_smooth_extension_on_compact hK20_comp hΩ20_open hK20_sub hVloc_cd
  have hVext_diff : Differentiable ℝ V_ext := hVext_cd.differentiable (by simp)
  have hVext_lip : ∀ z₁ z₂ : State20, ‖V_ext z₁ - V_ext z₂‖ ≤ K_lip * ‖z₁ - z₂‖ :=
    fun z₁ z₂ => Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hVext_diff.differentiableAt) (fun z _ => hVext_fderiv z)
      convex_univ (Set.mem_univ z₂) (Set.mem_univ z₁)
  obtain ⟨flow, hflow_cd, hflow_zero, hflow_ode, _⟩ :=
    exists_global_smooth_ode_flow hVext_cd hKlip_nn hVext_fderiv
  have hinit_joint_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => initSyncState20 p.1 p.2) :=
    contDiff_joint_initSyncState20
  have hinit_in_K20 : ∀ (u : ℝ) (w : Vec3),
      |u| ≤ r_vac / 8 → ‖w‖ ≤ r_vac / 16 →
        initSyncState20 u w ∈ K₂₀ ∧ mkSpacetimePt4 u w ∈ Metric.ball (0 : SpacetimePt4) r_vac := by
    intro u w hu hw
    obtain ⟨hpt_le_half, hpt_ball, hz_norm_le⟩ :=
      norm_mkSpacetimePt4_and_initSyncState20_bounds hrvac_pos hB20_def hR20_def u w hu hw
    refine ⟨⟨?_, ?_⟩, hpt_ball⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm_le
    · change state20Pos (initSyncState20 u w) ∈ Metric.closedBall 0 (r_vac / 2)
      dsimp only [initSyncState20]; rw [state20Pos_mkState20, Metric.mem_closedBall, dist_zero_right]
      exact hpt_le_half
  -- Step 2: Select `(η₀, s_init, r_disk)` by openness of `U_eq` around `flow 0 (initSyncState20 0 0)`.
  let F_all : ℝ × (ℝ × Vec3) → State20 := fun p => flow p.1 (initSyncState20 p.2.1 p.2.2)
  have hFall_cont : Continuous F_all :=
    hflow_cd.continuous.comp (continuous_fst.prodMk (hinit_joint_cd.continuous.comp continuous_snd))
  have h0_in_pre : ((0 : ℝ), ((0 : ℝ), (0 : Vec3))) ∈ F_all ⁻¹' U_eq := by
    change flow 0 (initSyncState20 0 0) ∈ U_eq
    rw [hflow_zero]
    exact hK20_Ueq (hinit_in_K20 0 0 (by simp; positivity) (by simp; positivity)).1
  obtain ⟨δ₀, hδ0_pos, hδ0_ball⟩ :=
    Metric.isOpen_iff.mp (hUeq_open.preimage hFall_cont) _ h0_in_pre
  obtain ⟨η₀, hη0_def⟩ : ∃ v : ℝ, v = min (δ₀ / 4) (r_vac / 16) := ⟨_, rfl⟩
  have hη0_pos : 0 < η₀ := by
    rw [hη0_def]; exact lt_min (by linarith only [hδ0_pos]) (by linarith only [hrvac_pos])
  have hη0_le_δ : η₀ ≤ δ₀ / 4 := hη0_def ▸ min_le_left _ _
  have hη0_le_rv : η₀ ≤ r_vac / 16 := hη0_def ▸ min_le_right _ _
  obtain ⟨s_init, hs_init_def⟩ : ∃ v : ℝ, v = -η₀ := ⟨_, rfl⟩
  obtain ⟨r_disk, hrdisk_def⟩ : ∃ v : ℝ, v = η₀ / (16 * Λ) := ⟨_, rfl⟩
  have hrdisk_pos : 0 < r_disk := by rw [hrdisk_def]; positivity
  have hrdisk_lt_η0 : r_disk < η₀ := by
    rw [hrdisk_def]
    calc η₀ / (16 * Λ) ≤ η₀ / 2 :=
          div_le_div_of_nonneg_left hη0_pos.le (by norm_num) (by linarith only [hΛ])
      _ < η₀ := half_lt_self hη0_pos
  have hrdisk_lt_rx : r_disk < D.r_x := by
    linarith only [hrdisk_lt_η0, hη0_le_rv, hrvac_le_rx4, D.hrx_pos]
  have hL_abs_on_disk : ∀ w ∈ Metric.ball (0 : Vec3) r_disk, |D.L_trans w| < η₀ / 4 := by
    intro w hw
    have hwn : ‖w‖ < r_disk := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_2rx : w ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hwn, hrdisk_lt_rx, D.hrx_pos]
    have h0_2rx : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
      rw [Metric.mem_closedBall, dist_zero_right]; simp [D.hrx_pos.le]
    have hlip := D.hL_trans_lip w hw_2rx 0 h0_2rx
    rw [D.hL_trans_zero, sub_zero, sub_zero] at hlip
    have h1 : 4 * Λ * r_disk = η₀ / 4 := by
      rw [hrdisk_def]; field_simp [hΛ_pos.ne']; ring
    calc |D.L_trans w| ≤ 4 * Λ * ‖w‖ := hlip
      _ < 4 * Λ * r_disk := mul_lt_mul_of_pos_left hwn (by positivity)
      _ = η₀ / 4 := h1
  have hs_init_below : ∀ w ∈ Metric.ball (0 : Vec3) r_disk, s_init < D.L_trans w := by
    intro w hw
    have h := (abs_lt.mp (hL_abs_on_disk w hw)).1
    linarith only [h, hs_init_def, hη0_pos]
  have hZ_in_Ueq : ∀ u ∈ Ioo (-2 * η₀) (2 * η₀), ∀ w ∈ Metric.ball (0 : Vec3) r_disk,
      flow (u - s_init) (initSyncState20 s_init w) ∈ U_eq := by
    intro u hu w hw
    have hwn : ‖w‖ < r_disk := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hd_lt : dist (u - s_init, (s_init, w)) ((0 : ℝ), ((0 : ℝ), (0 : Vec3))) < δ₀ := by
      simp only [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs]
      refine max_lt ?_ (max_lt ?_ ?_)
      · rw [abs_lt]; constructor <;> linarith only [hu.1, hu.2, hs_init_def, hη0_le_δ, hδ0_pos]
      · rw [hs_init_def, abs_neg, abs_of_pos hη0_pos]; linarith only [hη0_le_δ, hδ0_pos]
      · linarith only [hwn, hrdisk_lt_η0, hη0_le_δ, hδ0_pos]
    exact hδ0_ball hd_lt
  obtain ⟨Z_pt, hZpt_def⟩ : ∃ f : SpacetimePt4 → State20,
      f = fun z => flow (z 0 - s_init) (initSyncState20 s_init (spatialPart4 z)) := ⟨_, rfl⟩
  obtain ⟨Ψ_sync, hΨ_def⟩ : ∃ f : SpacetimePt4 → SpacetimePt4,
      f = fun z => state20Pos (Z_pt z) := ⟨_, rfl⟩
  obtain ⟨g_sync, hg_sync_def⟩ : ∃ g : Sym2Field4,
      g = pullbackSym2Field4 S.g Ψ_sync := ⟨_, rfl⟩
  have hsp_cd : ContDiff ℝ (⊤ : ℕ∞) spatialPart4 := by
    have heq : spatialPart4 = (spatialPartCLM4 : SpacetimePt4 → Vec3) :=
      funext fun q => (spatialPartCLM4_apply q).symm
    rw [heq]; exact spatialPartCLM4.contDiff
  have hZpt_cd : ContDiff ℝ (⊤ : ℕ∞) Z_pt := by
    rw [hZpt_def]
    exact hflow_cd.comp (((coordCLM4 0).contDiff.sub contDiff_const).prodMk
      (hinit_joint_cd.comp (contDiff_const.prodMk hsp_cd)))
  have hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ_sync := by
    rw [hΨ_def]; exact state20Pos.contDiff.comp hZpt_cd
  have hΨ_comp_cd : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z => Ψ_sync z μ) :=
    fun μ => (coordCLM4 μ).contDiff.comp hΨ_cd
  -- Step 3: Triviality on `[s_init, D.L_trans w]` and Gauss's Lemma on `U_cyl_sync`.
  have hZ_triv_below : ∀ w ∈ Metric.ball (0 : Vec3) r_disk,
      ∀ u ∈ Icc s_init (D.L_trans w),
        Z_pt (mkSpacetimePt4 u w) = initSyncState20 u w := by
    intro w hw u hu
    have hwn : ‖w‖ < r_disk := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_rx : w ∈ Metric.ball (0 : Vec3) D.r_x := Metric.ball_subset_ball hrdisk_lt_rx.le hw
    have hL_lt : |D.L_trans w| < η₀ / 4 := hL_abs_on_disk w hw
    have hIcc_Ioo : Icc s_init (D.L_trans w) ⊆ Ioo (-2 * η₀) (2 * η₀) := fun τ hτ =>
      ⟨by linarith only [hτ.1, hs_init_def, hη0_pos],
       by linarith only [hτ.2, (abs_lt.mp hL_lt).2, hη0_pos]⟩
    have htriv_U : ∀ τ ∈ Icc s_init (D.L_trans w),
        initSyncState20 τ w ∈ U_eq ∧ mkSpacetimePt4 τ w ∈ Metric.ball (0 : SpacetimePt4) r_vac := by
      intro τ hτ
      have hτ_abs : |τ| ≤ r_vac / 8 := by
        rw [abs_le]
        exact ⟨by linarith only [hτ.1, hs_init_def, hη0_le_rv, hrvac_pos],
               by linarith only [hτ.2, (abs_lt.mp hL_lt).2, hη0_le_rv, hrvac_pos]⟩
      have hw_le : ‖w‖ ≤ r_vac / 16 := by linarith only [hwn, hrdisk_lt_η0, hη0_le_rv]
      obtain ⟨hK, hB⟩ := hinit_in_K20 τ w hτ_abs hw_le
      exact ⟨hK20_Ueq hK, hB⟩
    have hZ_eq := geodesic_flow_trivial_below_graph D hball_sub_slab hSg_eq_below hL_cont
      hKlip_nn hVext_eq hVext_lip hflow_zero hflow_ode hw_rx (hs_init_below w hw)
      (fun τ hτ => hZ_in_Ueq τ (hIcc_Ioo hτ) w hw) htriv_U u hu
    rw [congrFun hZpt_def (mkSpacetimePt4 u w), mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
    exact hZ_eq
  have hΨ_triv_below : ∀ w ∈ Metric.ball (0 : Vec3) r_disk,
      ∀ u ∈ Icc s_init (D.L_trans w),
        Ψ_sync (mkSpacetimePt4 u w) = mkSpacetimePt4 u w := by
    intro w hw u hu
    rw [congrFun hΨ_def (mkSpacetimePt4 u w), hZ_triv_below w hw u hu]
    dsimp only [initSyncState20]; exact state20Pos_mkState20 _ _
  have hgauss : ∀ z : SpacetimePt4,
      z 0 ∈ Ioo (-2 * η₀) (2 * η₀) → spatialPart4 z ∈ Metric.ball (0 : Vec3) r_disk →
        g_sync z 0 0 = -1 ∧
        ∀ i : Fin 3, g_sync z 0 (spatialIdx4 i) = 0 ∧ g_sync z (spatialIdx4 i) 0 = 0 := by
    have hg0 := sync_pullback_gauss_lemma D hball_sub_slab hvac_ball hSg_eq_below
      hUeq_sub hVext_eq hflow_cd hflow_zero hflow_ode hη0_pos hs_init_def hs_init_below hZ_in_Ueq
    rw [hg_sync_def, hΨ_def, hZpt_def]
    exact hg0
  -- Step 4: `Ψ_sync 0 = 0` and `fderiv ℝ Ψ_sync 0 = ContinuousLinearMap.id ℝ SpacetimePt4`.
  obtain ⟨h0_disk, hΨ_zero, hΨ_diff0, hfderiv0_id⟩ :=
    sync_map_zero_and_fderiv_id D S hKlip_nn hVext_cd hVext_eq hVext_lip hflow_ode
      hη0_pos hs_init_def hrdisk_pos hrdisk_lt_rx hs_init_below hZ_in_Ueq
      (congrFun hZpt_def) (congrFun hΨ_def) hZpt_cd hΨ_cd hZ_triv_below hΨ_triv_below
  -- Step 5: Inverse function theorem, positive Jacobian determinant, near-Minkowski ball `U_sync`.
  have hstrict0 : HasStrictFDerivAt Ψ_sync
      (ContinuousLinearEquiv.refl ℝ SpacetimePt4 : SpacetimePt4 →L[ℝ] SpacetimePt4) 0 := by
    have hcd1 : ContDiffAt ℝ 1 Ψ_sync 0 := hΨ_cd.contDiffAt.of_le (by simp)
    have hs := hcd1.hasStrictFDerivAt (by norm_num)
    rwa [hfderiv0_id] at hs
  obtain ⟨O_inj, hO_inj_open, h0_Oinj, hΨ_inj_O⟩ :
      ∃ O : Set SpacetimePt4, IsOpen O ∧ (0 : SpacetimePt4) ∈ O ∧ Set.InjOn Ψ_sync O := by
    let e_loc := hstrict0.toOpenPartialHomeomorph Ψ_sync
    have hcoe : ∀ z : SpacetimePt4, e_loc z = Ψ_sync z :=
      congrFun hstrict0.toOpenPartialHomeomorph_coe
    refine ⟨e_loc.source, e_loc.open_source, hstrict0.mem_toOpenPartialHomeomorph_source, ?_⟩
    intro x hx y hy hxy
    exact e_loc.injOn hx hy (by rw [hcoe x, hcoe y, hxy])
  have hJ0_one : jacMatrix4 Ψ_sync 0 = 1 := by
    ext μ ν
    change pderivE4 ν (fun q => Ψ_sync q μ) 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν
    have h1 : pderivE4 ν (fun q => Ψ_sync q μ) 0 = ((fderiv ℝ Ψ_sync 0) (basisE4 ν)) μ :=
      pderivE4_coord_eq hΨ_diff0 ν μ
    rw [h1, hfderiv0_id, ContinuousLinearMap.id_apply]
    exact basisE4_apply_eq_one_apply ν μ
  have hdet0_one : (jacMatrix4 Ψ_sync 0).det = 1 := by rw [hJ0_one, Matrix.det_one]
  have hdet_cont : Continuous (fun z : SpacetimePt4 => (jacMatrix4 Ψ_sync z).det) := by
    refine Continuous.matrix_det (continuous_pi fun μ => continuous_pi fun ν => ?_)
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun z => pderivE4 ν (fun q => Ψ_sync q μ) z) :=
      (ContinuousLinearMap.apply ℝ ℝ (basisE4 ν)).contDiff.comp
        ((hΨ_comp_cd μ).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    exact hcd.continuous
  -- Smoothness of `g_sync` on `U_cyl_sync` and `g_sync 0 = minkowskiMetric4 0`:
  have hsp0 : spatialPart4 0 = 0 := by ext j; rfl
  let U_cyl_sync : Set SpacetimePt4 :=
    {z : SpacetimePt4 | z 0 ∈ Ioo (-2 * η₀) (2 * η₀) ∧
      spatialPart4 z ∈ Metric.ball (0 : Vec3) r_disk}
  have hU_cyl_open : IsOpen U_cyl_sync :=
    (isOpen_Ioo.preimage (coordCLM4 0).continuous).inter
      (Metric.isOpen_ball.preimage continuous_spatialPart4)
  have h0_Ucyl : (0 : SpacetimePt4) ∈ U_cyl_sync :=
    ⟨⟨by simp [hη0_pos], by simp [hη0_pos]⟩, by rwa [hsp0]⟩
  have hΨ_maps_cyl : Set.MapsTo Ψ_sync U_cyl_sync (Metric.ball (0 : SpacetimePt4) r_vac) := by
    intro z hz
    rw [congrFun hΨ_def z, congrFun hZpt_def z]
    exact hUeq_sub (hZ_in_Ueq (z 0) hz.1 (spatialPart4 z) hz.2)
  have hg_sync_cd_cyl : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_sync z μ ν) U_cyl_sync := by
    intro μ ν
    rw [hg_sync_def]
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => ∑ α : Fin 4, ∑ β : Fin 4,
        S.g (Ψ_sync z) α β * pderivE4 μ (fun q => Ψ_sync q α) z *
          pderivE4 ν (fun q => Ψ_sync q β) z) U_cyl_sync
    refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
    have hg_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g (Ψ_sync z) α β) U_cyl_sync :=
      ((S.hg_cd α β).mono hball_sub_slab).comp hΨ_cd.contDiffOn hΨ_maps_cyl
    have hdμ : ContDiff ℝ (⊤ : ℕ∞) (fun z => pderivE4 μ (fun q => Ψ_sync q α) z) :=
      (ContinuousLinearMap.apply ℝ ℝ (basisE4 μ)).contDiff.comp
        ((hΨ_comp_cd α).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hdν : ContDiff ℝ (⊤ : ℕ∞) (fun z => pderivE4 ν (fun q => Ψ_sync q β) z) :=
      (ContinuousLinearMap.apply ℝ ℝ (basisE4 ν)).contDiff.comp
        ((hΨ_comp_cd β).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    exact (hg_comp.mul hdμ.contDiffOn).mul hdν.contDiffOn
  have hg_sync_tip : g_sync 0 = minkowskiMetric4 0 := by
    rw [hg_sync_def]
    ext μ ν
    change (∑ α : Fin 4, ∑ β : Fin 4,
      S.g (Ψ_sync 0) α β * jacMatrix4 Ψ_sync 0 α μ * jacMatrix4 Ψ_sync 0 β ν) =
      minkowskiMetric4 0 μ ν
    have h0_ball : (0 : SpacetimePt4) ∈ Metric.ball (0 : SpacetimePt4) r_vac :=
      Metric.mem_ball_self hrvac_pos
    have hSg0 : S.g 0 = minkowskiMetric4 0 := by
      rw [hSg_eq_below 0 h0_ball (by rw [hsp0, D.hL_trans_zero]; exact le_rfl), D.hg_bar_tip]
    rw [hΨ_zero, hJ0_one, hSg0]
    rw [Finset.sum_eq_single μ]
    · rw [Finset.sum_eq_single ν]
      · simp only [Matrix.one_apply_eq]; ring
      · intro β _ hβ
        rw [Matrix.one_apply_ne hβ]; ring
      · intro h; exact False.elim (h (Finset.mem_univ ν))
    · intro α _ hα
      simp_rw [Matrix.one_apply_ne hα, mul_zero, zero_mul, Finset.sum_const_zero]
    · intro h; exact False.elim (h (Finset.mem_univ μ))
  have hnear_cont_cyl : ContinuousOn
      (fun z : SpacetimePt4 => matL1Norm4 (g_sync z - etaMat4)) U_cyl_sync := by
    dsimp only [matL1Norm4]
    exact continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((hg_sync_cd_cyl μ ν).continuousOn.sub continuousOn_const).abs
  have hnear0 : matL1Norm4 (g_sync 0 - etaMat4) = 0 := by
    rw [hg_sync_tip, minkowskiMetric4_zero_eq_etaMat4, sub_self]
    dsimp only [matL1Norm4]; simp
  obtain ⟨δ_mink, hδmink_pos, hδmink⟩ :=
    Metric.continuousAt_iff.mp (hnear_cont_cyl.continuousAt (hU_cyl_open.mem_nhds h0_Ucyl))
      (1 / 100) (by norm_num)
  let U_good : Set SpacetimePt4 :=
    U_cyl_sync ∩ O_inj ∩
      {z : SpacetimePt4 | 1 / 2 < (jacMatrix4 Ψ_sync z).det} ∩
      Metric.ball (0 : SpacetimePt4) δ_mink
  have hU_good_open : IsOpen U_good :=
    ((hU_cyl_open.inter hO_inj_open).inter
      (isOpen_lt continuous_const hdet_cont)).inter Metric.isOpen_ball
  have h0_good : (0 : SpacetimePt4) ∈ U_good :=
    ⟨⟨⟨h0_Ucyl, h0_Oinj⟩,
      show 1 / 2 < (jacMatrix4 Ψ_sync 0).det by rw [hdet0_one]; norm_num⟩,
      Metric.mem_ball_self hδmink_pos⟩
  obtain ⟨δ_good, hδgood_pos, hδgood_sub⟩ := Metric.isOpen_iff.mp hU_good_open 0 h0_good
  obtain ⟨r_sync, hrsync_def⟩ : ∃ v : ℝ,
      v = min (δ_good / 2) (min (η₀ / 2) (r_disk / 4)) := ⟨_, rfl⟩
  have hrsync_pos : 0 < r_sync := by
    rw [hrsync_def]
    exact lt_min (half_pos hδgood_pos) (lt_min (half_pos hη0_pos) (by linarith only [hrdisk_pos]))
  have hrsync_le_δg : r_sync ≤ δ_good / 2 := hrsync_def ▸ min_le_left _ _
  have hrsync_le_η0 : r_sync ≤ η₀ / 2 :=
    hrsync_def ▸ le_trans (min_le_right _ _) (min_le_left _ _)
  have hrsync_le_rx : r_sync ≤ D.r_x / 4 := by
    linarith only [hrsync_le_η0, hη0_le_rv, hrvac_le_rx4, hrvac_pos]
  have hrsync_le_ru : r_sync ≤ D.r_u / 4 := by
    linarith only [hrsync_le_η0, hη0_le_rv, hrvac_le_ru4, hrvac_pos]
  let U_sync : Set SpacetimePt4 := Metric.ball (0 : SpacetimePt4) r_sync
  have hU_sync_sub_good : U_sync ⊆ U_good :=
    (Metric.ball_subset_ball (by linarith only [hrsync_le_δg, hδgood_pos])).trans hδgood_sub
  have hU_sync_sub_cyl : U_sync ⊆ U_cyl_sync :=
    fun z hz => (hU_sync_sub_good hz).1.1.1
  have hΨ_inj : Set.InjOn Ψ_sync U_sync :=
    hΨ_inj_O.mono fun z hz => (hU_sync_sub_good hz).1.1.2
  have hΨ_det_pos : ∀ z ∈ U_sync, 0 < (jacMatrix4 Ψ_sync z).det := by
    intro z hz
    have hgt : 1 / 2 < (jacMatrix4 Ψ_sync z).det := (hU_sync_sub_good hz).1.2
    linarith only [hgt]
  have hΨ_id_below : ∀ z ∈ U_sync, z 0 ≤ D.L_trans (spatialPart4 z) → Ψ_sync z = z := by
    intro z hz hle
    have hzn : ‖z‖ < r_sync := by
      have h1 : dist z 0 < r_sync := Metric.mem_ball.mp hz
      rwa [dist_zero_right] at h1
    have hz0_abs : |z 0| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    have hs_le_z0 : s_init ≤ z 0 := by
      have h1 := (abs_le.mp hz0_abs).1
      linarith only [h1, hzn, hrsync_le_η0, hs_init_def, hη0_pos]
    have hzw : spatialPart4 z ∈ Metric.ball (0 : Vec3) r_disk := (hU_sync_sub_cyl hz).2
    simpa [mkSpacetimePt4_eta] using hΨ_triv_below (spatialPart4 z) hzw (z 0) ⟨hs_le_z0, hle⟩
  have hg_sync_vac : SatisfiesEinsteinVacuum4 g_sync U_sync := by
    rw [hg_sync_def]
    exact satisfiesEinsteinVacuum4_pullback Metric.isOpen_ball Metric.isOpen_ball
      (fun α β => ((S.hg_cd α β).of_le (by simp)).mono hball_sub_slab)
      hvac_ball
      (fun μ => ((hΨ_comp_cd μ).of_le (by simp)).contDiffOn)
      (hΨ_maps_cyl.mono_left hU_sync_sub_cyl)
      (fun z hz => isUnit_iff_ne_zero.mpr (ne_of_gt (hΨ_det_pos z hz)))
  have hg_sync_near : ∀ z ∈ U_sync, matL1Norm4 (g_sync z - etaMat4) ≤ 1 / 100 := by
    intro z hz
    have hd : dist z 0 < δ_mink := by
      simpa [Metric.mem_ball] using (hU_sync_sub_good hz).2
    have hlt := hδmink hd
    rw [Real.dist_eq, hnear0, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  -- Step 6: `g_sync = D.g_bar` on `{z ∈ U_sync | z 0 ≤ D.L_trans (spatialPart4 z)}`.
  obtain ⟨hg_sync_eq_gbar, hg_sync_sub_tip⟩ :=
    sync_metric_eq_gbar_below_graph D S hrdisk_lt_rx hrsync_le_ru hL_cont hSg_eq_below
      hg_sync_def
      (fun z hz => ⟨(hU_sync_sub_cyl hz).2, hΨ_maps_cyl (hU_sync_sub_cyl hz)⟩)
      (fun μ ν => ((hg_sync_cd_cyl μ ν).mono hU_sync_sub_cyl).continuousOn)
      hΨ_id_below
  exact ⟨{
    r_sync := r_sync
    hr_sync_pos := hrsync_pos
    hr_sync_le_rx := hrsync_le_rx
    hr_sync_le_ru := hrsync_le_ru
    U_sync := U_sync
    hU_sync_def := rfl
    hU_sync_open := Metric.isOpen_ball
    htip_mem := Metric.mem_ball_self hrsync_pos
    Ψ_sync := Ψ_sync
    hΨ_sync_cd := hΨ_cd
    hΨ_sync_zero := hΨ_zero
    hΨ_sync_inj := hΨ_inj
    hΨ_sync_det_pos := hΨ_det_pos
    hΨ_sync_id_below := hΨ_id_below
    g_sync := g_sync
    hg_sync_cd := fun μ ν => (hg_sync_cd_cyl μ ν).mono hU_sync_sub_cyl
    hg_sync_vac := hg_sync_vac
    hg_sync_sync := fun z hz => hgauss z (hU_sync_sub_cyl hz).1 (hU_sync_sub_cyl hz).2
    hg_sync_tip := hg_sync_tip
    hg_sync_near_mink := hg_sync_near
    hg_sync_eq_gbar := hg_sync_eq_gbar
    hg_sync_sub_tip := hg_sync_sub_tip
  }⟩

end TruthMines.VacuumShrinkingEndContinuation
