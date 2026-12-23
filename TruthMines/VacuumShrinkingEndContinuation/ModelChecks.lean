module

public import TruthMines.VacuumShrinkingEndContinuation.GlobalCausality
public import TruthMines.VacuumShrinkingEndContinuation.Main

/-!
# Non-Vacuity and Model-Fidelity Witnesses (`ModelChecks.lean`)

Verifies non-vacuity and model fidelity (`REVIEW.md` Item 3) for the definitions and headline
theorem `shrinking_vacuum_end_continuation` in `TruthMines.VacuumShrinkingEndContinuation`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology MeasureTheory
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Coordinate-Pullback Invariance of `kretschmann4` -/

private def kronecker2 {α β : Type*} (M : Matrix α α ℝ) (N : Matrix β β ℝ) :
    Matrix (α × β) (α × β) ℝ :=
  Matrix.of fun p q => M p.1 q.1 * N p.2 q.2

private lemma kronecker2_transpose {α β : Type*} (M : Matrix α α ℝ) (N : Matrix β β ℝ) :
    (kronecker2 M N)ᵀ = kronecker2 Mᵀ Nᵀ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rfl

private lemma kronecker2_mul {α β : Type*} [Fintype α] [Fintype β]
    (M₁ M₂ : Matrix α α ℝ) (N₁ N₂ : Matrix β β ℝ) :
    kronecker2 M₁ N₁ * kronecker2 M₂ N₂ = kronecker2 (M₁ * M₂) (N₁ * N₂) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  dsimp only [kronecker2, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Coordinate diffeomorphism pullback invariance of `kretschmann4`. -/
lemma kretschmann4_pullback_eq {g4 : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU : IsOpen U) (hU' : IsOpen U')
    (hg4 : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g4 p α β) U)
    (hlor : IsLorentzianMetric4 g4 U)
    {ψ : SpacetimePt4 → SpacetimePt4}
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ U')
    (hmaps : MapsTo ψ U' U)
    (hJ_unit : ∀ x ∈ U', IsUnit (jacMatrix4 ψ x).det)
    {q : SpacetimePt4} (hq : q ∈ U') :
    kretschmann4 (pullbackSym2Field4 g4 ψ) q = kretschmann4 g4 (ψ q) := by
  let g' := pullbackSym2Field4 g4 ψ
  let J := jacMatrix4 ψ q
  let G := g4 (ψ q)
  have hJ_u : IsUnit J.det := hJ_unit q hq
  have hG_u : IsUnit G.det := isUnit_iff_ne_zero.mpr (hlor.det_neg (ψ q) (hmaps hq)).ne
  have hJJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_u
  have hJinvJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_u
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_u
  have hg'_eq : g' q = Jᵀ * G * J := pullbackSym2Field4_eq_matrix_mul g4 ψ q
  have hg'_inv : (g' q)⁻¹ = J⁻¹ * G⁻¹ * (J⁻¹)ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (g' q) * (J⁻¹ * G⁻¹ * (J⁻¹)ᵀ)
        = (Jᵀ * G * J) * (J⁻¹ * G⁻¹ * (J⁻¹)ᵀ) := by rw [hg'_eq]
      _ = Jᵀ * G * (J * J⁻¹) * G⁻¹ * (J⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Jᵀ * (G * G⁻¹) * (J⁻¹)ᵀ := by rw [hJJinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Jᵀ * (J⁻¹)ᵀ := by rw [hGGinv, Matrix.mul_one]
      _ = (J⁻¹ * J)ᵀ := (Matrix.transpose_mul J⁻¹ J).symm
      _ = 1 := by rw [hJinvJ, Matrix.transpose_one]
  have hJ_sandwich : J * (g' q)⁻¹ * Jᵀ = G⁻¹ := by
    calc J * (g' q)⁻¹ * Jᵀ
        = (J * J⁻¹) * G⁻¹ * ((J⁻¹)ᵀ * Jᵀ) := by rw [hg'_inv]; simp only [Matrix.mul_assoc]
      _ = G⁻¹ * ((J⁻¹)ᵀ * Jᵀ) := by rw [hJJinv, Matrix.one_mul]
      _ = G⁻¹ * (J * J⁻¹)ᵀ := by rw [← Matrix.transpose_mul]
      _ = G⁻¹ := by rw [hJJinv, Matrix.transpose_one, Matrix.mul_one]
  have hg4_2 : ∀ α β : Fin 4, ContDiffOn ℝ (2 : ℕ) (fun p => g4 p α β) U :=
    fun α β => (hg4 α β).of_le (by simp)
  have hψ_3 : ∀ μ : Fin 4, ContDiffOn ℝ (3 : ℕ) (fun y => ψ y μ) U' :=
    fun μ => ((coordCLM4 μ).contDiff.comp_contDiffOn hψ).of_le (by simp)
  have hrcov : ∀ τ σ α β : Fin 4,
      riemannCov4 g' q τ σ α β =
        ∑ τ₀ : Fin 4, ∑ σ₀ : Fin 4, ∑ α₀ : Fin 4, ∑ β₀ : Fin 4,
          J τ₀ τ * J σ₀ σ * J α₀ α * J β₀ β * riemannCov4 g4 (ψ q) τ₀ σ₀ α₀ β₀ := by
    intro τ σ α β
    have hr := fun ρ => riemann4_pullback_eq hU hU' hg4_2 hlor hψ_3 hmaps hJ_unit hq ρ σ α β
    have hJG : ((g' q) * J⁻¹) = Jᵀ * G := by
      rw [hg'_eq, Matrix.mul_assoc, hJJinv, Matrix.mul_one]
    have hJG_entry : ∀ σ₁ : Fin 4,
        (∑ ρ : Fin 4, g' q τ ρ * J⁻¹ ρ σ₁) = ∑ τ₀ : Fin 4, J τ₀ τ * G τ₀ σ₁ := by
      intro σ₁
      have h1 := congrFun (congrFun hJG τ) σ₁
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h1
    calc riemannCov4 g' q τ σ α β
        = ∑ ρ : Fin 4, g' q τ ρ *
            (∑ σ₁ : Fin 4, ∑ σ₀ : Fin 4, ∑ α₀ : Fin 4, ∑ β₀ : Fin 4,
              J⁻¹ ρ σ₁ * J σ₀ σ * J α₀ α * J β₀ β * riemann4 g4 (ψ q) σ₁ σ₀ α₀ β₀) := by
          dsimp only [riemannCov4]; exact Finset.sum_congr rfl fun ρ _ => by rw [hr ρ]
      _ = ∑ σ₁ : Fin 4, (∑ ρ : Fin 4, g' q τ ρ * J⁻¹ ρ σ₁) *
            (∑ σ₀ : Fin 4, ∑ α₀ : Fin 4, ∑ β₀ : Fin 4,
              J σ₀ σ * J α₀ α * J β₀ β * riemann4 g4 (ψ q) σ₁ σ₀ α₀ β₀) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ₁ _ => ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β₀ _ => Finset.sum_congr rfl fun ρ _ => by ring
      _ = ∑ τ₀ : Fin 4, ∑ σ₀ : Fin 4, ∑ α₀ : Fin 4, ∑ β₀ : Fin 4,
            J τ₀ τ * J σ₀ σ * J α₀ α * J β₀ β * riemannCov4 g4 (ψ q) τ₀ σ₀ α₀ β₀ := by
          simp_rw [hJG_entry, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ₀ _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α₀ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β₀ _ => ?_
          dsimp only [riemannCov4]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ₁ _ => by ring
  let rVec : Sym2Field4 → SpacetimePt4 → (Fin 4 × (Fin 4 × (Fin 4 × Fin 4))) → ℝ :=
    fun g p I => riemannCov4 g p I.1 I.2.1 I.2.2.1 I.2.2.2
  let kron4 : Matrix (Fin 4) (Fin 4) ℝ →
      Matrix (Fin 4 × (Fin 4 × (Fin 4 × Fin 4))) (Fin 4 × (Fin 4 × (Fin 4 × Fin 4))) ℝ :=
    fun A => kronecker2 A (kronecker2 A (kronecker2 A A))
  have hK_as_dot : ∀ (g : Sym2Field4) (p : SpacetimePt4),
      kretschmann4 g p =
        dotProduct (rVec g p) ((kron4 (g p)⁻¹).mulVec (rVec g p)) := by
    intro g p
    dsimp only [kretschmann4, dotProduct, Matrix.mulVec, rVec, kron4, kronecker2, Matrix.of_apply]
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun τ' _ => Finset.sum_congr rfl fun σ' _ =>
      Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => by ring
  have hrVec_eq : rVec g' q = ((kron4 J)ᵀ).mulVec (rVec g4 (ψ q)) := by
    ext ⟨τ, σ, α, β⟩
    dsimp only [rVec, kron4, kronecker2, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply]
    rw [hrcov]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ₀ _ => Finset.sum_congr rfl fun σ₀ _ =>
      Finset.sum_congr rfl fun α₀ _ => Finset.sum_congr rfl fun β₀ _ => by ring
  have hJ4_sandwich : kron4 J * kron4 (g' q)⁻¹ * (kron4 J)ᵀ = kron4 G⁻¹ := by
    dsimp only [kron4]
    rw [kronecker2_transpose, kronecker2_transpose, kronecker2_transpose,
      kronecker2_mul, kronecker2_mul, kronecker2_mul,
      kronecker2_mul, kronecker2_mul, kronecker2_mul, hJ_sandwich]
  have hdot_tr : ∀ (A : Matrix (Fin 4 × (Fin 4 × (Fin 4 × Fin 4)))
        (Fin 4 × (Fin 4 × (Fin 4 × Fin 4))) ℝ)
      (v w : (Fin 4 × (Fin 4 × (Fin 4 × Fin 4))) → ℝ),
      dotProduct (Aᵀ.mulVec v) w = dotProduct v (A.mulVec w) := by
    intro A v w
    dsimp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hK_as_dot g' q, hK_as_dot g4 (ψ q), hrVec_eq, hdot_tr,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJ4_sandwich]

/-! ### 2. Single-Chart Atlas and Kretschmann-Guarded Geodesic Maximality Criterion -/

/-- Canonical single-chart smooth oriented atlas `{OpenPartialHomeomorph.refl SpacetimePt4}` on
`SpacetimePt4 = ℝ^{1+3}`. -/
def singleChartAtlas4 : SmoothOrientedAtlas4 SpacetimePt4 where
  charts := {OpenPartialHomeomorph.refl SpacetimePt4}
  covers p := ⟨OpenPartialHomeomorph.refl SpacetimePt4, rfl, trivial⟩
  contDiff_transition := by
    rintro _ rfl _ rfl
    exact contDiff_id.contDiffOn
  orient_transition := by
    rintro _ rfl _ rfl x _
    change 0 < LinearMap.det (fderiv ℝ (id : SpacetimePt4 → SpacetimePt4) x).toLinearMap
    rw [fderiv_id]
    change 0 < LinearMap.det (LinearMap.id : SpacetimePt4 →ₗ[ℝ] SpacetimePt4)
    rw [LinearMap.det_id]
    exact zero_lt_one

lemma singleChartAtlas4_pullbackMetric_refl (g₀ : Sym2Field4) :
    pullbackMetricAtlas4 singleChartAtlas4 (fun _ => g₀) (id : SpacetimePt4 → SpacetimePt4) = g₀ := by
  funext q
  have he : Classical.choose (singleChartAtlas4.covers q) =
      OpenPartialHomeomorph.refl SpacetimePt4 :=
    Classical.choose_spec (singleChartAtlas4.covers q) |>.1
  ext α β
  dsimp only [pullbackMetricAtlas4, Matrix.of_apply, id_eq]
  rw [he]
  change ∑ μ : Fin 4, ∑ ν : Fin 4,
    g₀ q μ ν * pderivE4 α (fun y : SpacetimePt4 => y μ) q *
      pderivE4 β (fun y : SpacetimePt4 => y ν) q = g₀ q α β
  simp_rw [pderivE4_coord_self]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp
    · intro ν _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ β)).elim
  · intro μ _ hne
    refine Finset.sum_eq_zero fun ν _ => ?_
    simp [hne]
  · intro h; exact (h (Finset.mem_univ α)).elim

private def scaleFrame20 (t : ℝ) : State20 →L[ℝ] State20 :=
  (∑ μ : Fin 4,
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (basisState20 ⟨μ.val, by omega⟩)).comp (EuclideanSpace.proj ⟨μ.val, by omega⟩)) +
  t • (∑ a : Fin 4, ∑ μ : Fin 4,
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (basisState20 (frameIdx20 a μ))).comp (state20FrameComp a μ))

private lemma scaleFrame20_eq_mkState20 (t : ℝ) (Z : State20) :
    scaleFrame20 t Z = mkState20 (state20Pos Z) (fun a μ => t * state20Frame Z a μ) := by
  unfold scaleFrame20 mkState20
  rw [_root_.add_apply, _root_.smul_apply]
  congr 1
  · rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [state20Pos_apply]; rfl
  · rw [_root_.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [_root_.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    change t • (Z (frameIdx20 a μ) • basisState20 (frameIdx20 a μ)) =
      (t * state20Frame Z a μ) • basisState20 (frameIdx20 a μ)
    rw [smul_smul]; rfl

private lemma scaleFrame20_pos (t : ℝ) (Z : State20) :
    state20Pos (scaleFrame20 t Z) = state20Pos Z := by
  rw [scaleFrame20_eq_mkState20, state20Pos_mkState20]

private lemma state20_eta_mk (Z : State20) :
    mkState20 (state20Pos Z) (state20Frame Z) = Z := by
  have h1 := scaleFrame20_eq_mkState20 1 Z
  simp only [one_mul] at h1
  rw [← h1]
  apply PiLp.ext; intro k
  by_cases hk : k.val < 4
  · let μ : Fin 4 := ⟨k.val, hk⟩
    have hk_eq : k = ⟨μ.val, by omega⟩ := by ext; rfl
    rw [hk_eq, ← state20Pos_apply, ← state20Pos_apply, scaleFrame20_pos]
  · have hk4 : 4 ≤ k.val := by omega
    let a : Fin 4 := ⟨(k.val - 4) / 4, by omega⟩
    let μ : Fin 4 := ⟨(k.val - 4) % 4, by omega⟩
    have hk_eq : k = frameIdx20 a μ := by
      ext; dsimp [frameIdx20, a, μ]; omega
    rw [hk_eq]
    change state20Frame (scaleFrame20 1 Z) a μ = state20Frame Z a μ
    rw [scaleFrame20_eq_mkState20, state20Frame_mkState20, one_mul]

private lemma scaleFrame20_e0State20 (t : ℝ) (q : SpacetimePt4) (v : Fin 4 → ℝ) :
    scaleFrame20 t (e0State20 q v) = e0State20 q (fun μ => t * v μ) := by
  rw [scaleFrame20_eq_mkState20, state20Pos_e0State20]
  dsimp only [e0State20]
  congr 1; funext a μ
  rw [state20Frame_mkState20]
  by_cases ha : a = 0 <;> simp [ha]

private lemma scaleFrame20_dist_e0_zero_le {t : ℝ} (ht : |t| ≤ 1)
    (y' : SpacetimePt4) (Z : State20) :
    dist (scaleFrame20 t Z) (e0State20 y' 0) ≤ dist Z (e0State20 y' 0) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖scaleFrame20 t Z - e0State20 y' 0‖ ^ 2 ≤ ‖Z - e0State20 y' 0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    by_cases hk : k.val < 4
    · let μ : Fin 4 := ⟨k.val, hk⟩
      have hk_eq : k = ⟨μ.val, by omega⟩ := by ext; rfl
      rw [hk_eq, ← state20Pos_apply (scaleFrame20 t Z), ← state20Pos_apply Z, scaleFrame20_pos]
    · let a : Fin 4 := ⟨(k.val - 4) / 4, by omega⟩
      let μ : Fin 4 := ⟨(k.val - 4) % 4, by omega⟩
      have hk_eq : k = frameIdx20 a μ := by ext; dsimp [frameIdx20, a, μ]; omega
      rw [hk_eq]
      have he0 : (e0State20 y' 0) (frameIdx20 a μ) = 0 := by
        change state20Frame (e0State20 y' 0) a μ = 0
        dsimp [e0State20]; rw [state20Frame_mkState20]; simp
      have hsc : (scaleFrame20 t Z) (frameIdx20 a μ) = t * Z (frameIdx20 a μ) := by
        change state20Frame (scaleFrame20 t Z) a μ = t * state20Frame Z a μ
        rw [scaleFrame20_eq_mkState20, state20Frame_mkState20]
      rw [he0, hsc, sub_zero, sub_zero, mul_pow]
      have ht2 : t ^ 2 ≤ 1 := by
        obtain ⟨h1, h2⟩ := abs_le.mp ht
        nlinarith
      exact mul_le_of_le_one_left (sq_nonneg _) ht2
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma geodesicFrameSpray20_scaleFrame20 (g4 : Sym2Field4) (t : ℝ) (Z : State20) :
    geodesicFrameSpray20 g4 (scaleFrame20 t Z) =
      t • scaleFrame20 t (geodesicFrameSpray20 g4 Z) := by
  have h1 : scaleFrame20 t (geodesicFrameSpray20 g4 Z) =
      mkState20 (state20Pos (geodesicFrameSpray20 g4 Z))
        (fun a μ => t * state20Frame (geodesicFrameSpray20 g4 Z) a μ) :=
    scaleFrame20_eq_mkState20 t _
  have hmk_smul : ∀ (c : ℝ) (q : SpacetimePt4) (fr : Fin 4 → Fin 4 → ℝ),
      c • mkState20 q fr = mkState20 (c • q) (fun a μ => c * fr a μ) := by
    intro c q fr
    dsimp only [mkState20]
    rw [smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, smul_smul]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [smul_smul]
  rw [h1, hmk_smul]
  unfold geodesicFrameSpray20
  rw [state20Pos_mkState20, scaleFrame20_pos]
  congr 1
  · ext μ
    rw [PiLp.smul_apply, smul_eq_mul, piLp_sum_apply, piLp_sum_apply,
      Finset.sum_eq_single μ, Finset.sum_eq_single μ]
    · simp [basisE4_apply, scaleFrame20_eq_mkState20, state20Frame_mkState20]
    · intro ν _ hne
      simp [basisE4_apply, Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ μ)).elim
    · intro ν _ hne
      simp [basisE4_apply, Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ μ)).elim
  · funext a μ
    rw [state20Frame_mkState20]
    have hfr : ∀ b ν, state20Frame (scaleFrame20 t Z) b ν = t * state20Frame Z b ν := by
      intro b ν; rw [scaleFrame20_eq_mkState20, state20Frame_mkState20]
    simp_rw [hfr]
    have hrw :
        t * (t * -∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g4 (state20Pos Z) μ α β * state20Frame Z 0 α * state20Frame Z a β) =
        - ∑ α : Fin 4, ∑ β : Fin 4,
          t * (t * (christoffel4 g4 (state20Pos Z) μ α β *
            state20Frame Z 0 α * state20Frame Z a β)) := by
      simp_rw [← Finset.mul_sum]
      ring
    rw [hrw]
    refine neg_inj.mpr (Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => by ring)

private lemma continuousOn_kretschmann4 {g' : Sym2Field4} {U_t : Set SpacetimePt4}
    (hU_t : IsOpen U_t)
    (hg'_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g' p α β) U_t)
    (hg'_lor : IsLorentzianMetric4 g' U_t) :
    ContinuousOn (kretschmann4 g') U_t := by
  have hg'_3 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g' p α β) U_t :=
    fun α β => (hg'_cd α β).of_le (by simp)
  have hginv_cd := contDiffOn_christoffel4_and_riemann4 hU_t hg'_3 hg'_lor
  have hrcov_cont : ∀ τ σ α β : Fin 4, ContinuousOn (fun p => riemannCov4 g' p τ σ α β) U_t :=
    fun τ σ α β => continuousOn_finsetSum _ fun ρ _ =>
      ((hg'_cd τ ρ).continuousOn).mul ((hginv_cd.2 ρ σ α β).continuousOn)
  have hinv_cont : ∀ α β : Fin 4, ContinuousOn (fun p => (g' p)⁻¹ α β) U_t := fun α β =>
    (contDiffOn_inv_matrix4 hg'_3 (fun p hp => ne_of_lt (hg'_lor.det_neg p hp)) α β).continuousOn
  have hsum4 : ∀ {F : Fin 4 → SpacetimePt4 → ℝ},
      (∀ i : Fin 4, ContinuousOn (F i) U_t) → ContinuousOn (fun p => ∑ i : Fin 4, F i p) U_t :=
    fun hF => continuousOn_finsetSum _ fun i _ => hF i
  exact hsum4 fun τ => hsum4 fun σ => hsum4 fun α => hsum4 fun β =>
    hsum4 fun τ' => hsum4 fun σ' => hsum4 fun α' => hsum4 fun β' =>
      ((((((hinv_cont τ τ').mul (hinv_cont σ σ')).mul (hinv_cont α α')).mul
        (hinv_cont β β')).mul (hrcov_cont τ σ α β)).mul (hrcov_cont τ' σ' α' β'))

private lemma exists_open_image_of_contDiff_id_at_zero
    {F : SpacetimePt4 → SpacetimePt4} {δ : ℝ} (hδ : 0 < δ)
    (hF_cd : ContDiff ℝ (⊤ : ℕ∞) F)
    (hfd : HasFDerivAt F
      (ContinuousLinearEquiv.refl ℝ SpacetimePt4 : SpacetimePt4 →L[ℝ] SpacetimePt4) 0) :
    ∃ W : Set SpacetimePt4, IsOpen W ∧ F 0 ∈ W ∧ W ⊆ F '' Metric.ball 0 δ := by
  have hF_c1 : ContDiffAt ℝ 1 F 0 := (hF_cd.of_le (by simp)).contDiffAt
  let e_F := hF_c1.toOpenPartialHomeomorph F hfd one_ne_zero
  have h0_src : (0 : SpacetimePt4) ∈ e_F.source :=
    hF_c1.mem_toOpenPartialHomeomorph_source hfd one_ne_zero
  have hcoe : (e_F : SpacetimePt4 → SpacetimePt4) = F :=
    hF_c1.toOpenPartialHomeomorph_coe hfd one_ne_zero
  let U_src := e_F.source ∩ Metric.ball (0 : SpacetimePt4) δ
  refine ⟨e_F '' U_src,
    e_F.isOpen_image_of_subset_source (e_F.open_source.inter Metric.isOpen_ball) inter_subset_left,
    ⟨0, ⟨h0_src, Metric.mem_ball_self hδ⟩, by rw [hcoe]⟩, ?_⟩
  rintro y ⟨v, ⟨_, hv⟩, rfl⟩
  rw [hcoe]
  exact ⟨v, hv, rfl⟩

/-- Normal geodesic shooting from a chart boundary point `y' = e' p'` into any dense/closure subset:
given `y' ∈ e'.target`, there exist `K_max : ℝ` and an open neighborhood `W_y ⊆ e'.target` of `y'`
such that every `y₀ ∈ W_y` is connected to `y'` by a smooth `g'`-geodesic `q' : ℝ → SpacetimePt4`
with `q' 0 = y₀`, `q' 1 = y'`, and `q' t ∈ e'.target` with `kretschmann4 g' (q' t) ≤ K_max` for all
`t ∈ [-1, 2]`. -/
private lemma exists_normal_geodesic_nbhd_in_chart
    {g' : Sym2Field4} {U_t : Set SpacetimePt4} (hU_t : IsOpen U_t)
    (hg'_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g' p α β) U_t)
    (hg'_lor : IsLorentzianMetric4 g' U_t)
    {y' : SpacetimePt4} (hy' : y' ∈ U_t) :
    ∃ (W_y : Set SpacetimePt4) (K_max : ℝ),
      IsOpen W_y ∧ y' ∈ W_y ∧ W_y ⊆ U_t ∧
      ∀ y₀ ∈ W_y, ∃ q' : ℝ → SpacetimePt4,
        ContDiff ℝ (⊤ : ℕ∞) q' ∧
        q' 0 = y₀ ∧ q' 1 = y' ∧
        (∀ t ∈ Icc (-1 : ℝ) 2, q' t ∈ U_t ∧ kretschmann4 g' (q' t) ≤ K_max) ∧
        (∀ t ∈ Ioo (-1 : ℝ) 2, ∀ ρ : Fin 4,
          deriv (deriv (fun τ => q' τ ρ)) t +
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g' (q' t) ρ α β *
                deriv (fun τ => q' τ α) t * deriv (fun τ => q' τ β) t = 0) := by
  let Z₀ : State20 := e0State20 y' 0
  let Ω_Z : Set State20 := state20Pos ⁻¹' U_t
  have hΩ_Z_open : IsOpen Ω_Z := hU_t.preimage state20Pos.continuous
  have hZ₀_mem : Z₀ ∈ Ω_Z := by change state20Pos Z₀ ∈ U_t; rw [state20Pos_e0State20]; exact hy'
  obtain ⟨R_Z2, hRZ2_pos, hRZ2_sub⟩ := Metric.isOpen_iff.mp hΩ_Z_open Z₀ hZ₀_mem
  let R_Z : ℝ := R_Z2 / 2
  have hRZ_pos : 0 < R_Z := half_pos hRZ2_pos
  have hcb_sub : Metric.closedBall Z₀ R_Z ⊆ Ω_Z :=
    Subset.trans (Metric.closedBall_subset_ball (half_lt_self hRZ2_pos)) hRZ2_sub
  obtain ⟨U_eq, V_ext, K_lip, _, hcb_Ueq, _, hVext_cd, hVext_eq, hKlip_nn, hKlip⟩ :=
    exists_global_smooth_extension_on_compact (isCompact_closedBall Z₀ R_Z) hΩ_Z_open hcb_sub
      (contDiffOn_geodesicFrameSpray20 hU_t hg'_cd hg'_lor)
  obtain ⟨flow, hflow_cd, hflow_zero, hflow_deriv, _⟩ :=
    exists_global_smooth_ode_flow hVext_cd hKlip_nn hKlip
  have hV_lip : LipschitzWith ⟨K_lip, hKlip_nn⟩ V_ext :=
    lipschitzWith_iff_norm_sub_le.mpr fun z₁ z₂ =>
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hVext_cd.differentiable (by simp)).differentiableAt)
        (fun z _ => hKlip z) convex_univ (mem_univ z₂) (mem_univ z₁)
  -- `Z₀` is an equilibrium of `V_ext`, so `flow s Z₀ = Z₀` for all `s ∈ ℝ`.
  have hV_Z₀ : V_ext Z₀ = 0 := by
    rw [hVext_eq Z₀ (hcb_Ueq (Metric.mem_closedBall_self hRZ_pos.le))]
    have h0 := geodesicFrameSpray20_scaleFrame20 g' 0 Z₀
    have hsc0 : scaleFrame20 0 Z₀ = Z₀ := by
      dsimp only [Z₀]; rw [scaleFrame20_e0State20]
      congr 1; funext μ; simp
    rw [hsc0, zero_smul] at h0
    exact h0
  have hflow_Z₀ : ∀ s : ℝ, flow s Z₀ = Z₀ := by
    intro s
    have heq := ODE_solution_unique_univ
      (v := fun _ : ℝ => V_ext) (s := fun _ : ℝ => (univ : Set State20))
      (K := ⟨K_lip, hKlip_nn⟩) (t₀ := (0 : ℝ))
      (f := fun t => flow t Z₀) (g := fun _ => Z₀)
      (fun _ => hV_lip.lipschitzOnWith)
      (fun t => ⟨hflow_deriv t Z₀, trivial⟩)
      (fun t => ⟨by rw [hV_Z₀]; exact hasDerivAt_const t Z₀, trivial⟩)
      (hflow_zero Z₀)
    exact congrFun heq s
  -- Affine embedding `v ↦ e0State20 y' (fun μ => v μ)` is `C^∞`.
  let embV : SpacetimePt4 → State20 := fun v => e0State20 y' (fun μ => v μ)
  have hembV_cd : ContDiff ℝ (⊤ : ℕ∞) embV := by
    have heq : embV = fun v =>
        (∑ μ : Fin 4, y' μ • basisState20 ⟨μ.val, by omega⟩) +
          ∑ μ : Fin 4, (coordCLM4 μ v) • basisState20 (frameIdx20 0 μ) := by
      funext v; dsimp only [embV, e0State20, mkState20]
      congr 1
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · rfl
      · intro a _ ha; exact Finset.sum_eq_zero fun μ _ => by simp [ha]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rw [heq]
    exact contDiff_const.add
      (ContDiff.sum fun μ _ => (coordCLM4 μ).contDiff.smul contDiff_const)
  have hembV_zero : embV 0 = Z₀ := by
    dsimp only [embV, Z₀]; congr 1
  -- Explicit Grönwall radius `δ_v > 0` keeping `flow s (embV v)` in `ball Z₀ R_Z` for `s ∈ [-2, 2]`.
  let K_gr : ℝ := 10 * K_lip + 1
  have hK_gr_pos : 0 < K_gr := by dsimp [K_gr]; linarith
  let δ_v : ℝ := (R_Z / 2) * Real.exp (- K_gr)
  have hδ_v_pos : 0 < δ_v := mul_pos (half_pos hRZ_pos) (Real.exp_pos _)
  have hδ_v_ball : ∀ s ∈ Icc (-2 : ℝ) 2, ∀ v ∈ Metric.ball (0 : SpacetimePt4) δ_v,
      flow s (embV v) ∈ Metric.ball Z₀ R_Z := by
    intro s hs v hv
    let Z_in := embV v
    let E_sq : ℝ → ℝ := fun r => ∑ k : Fin 20, ((flow r Z_in) k - Z₀ k) ^ 2
    have hE_eq_norm : ∀ r : ℝ, E_sq r = ‖flow r Z_in - Z₀‖ ^ 2 := fun r => by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hE_deriv : ∀ r : ℝ, ∃ E' : ℝ, HasDerivAt E_sq E' r ∧ |E'| ≤ K_gr * E_sq r := by
      intro r
      have hd_coord : ∀ k : Fin 20,
          HasDerivAt (fun τ => (flow τ Z_in) k - Z₀ k) ((V_ext (flow r Z_in)) k) r := by
        intro k
        have h1 := ((EuclideanSpace.proj k : State20 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r
          (hflow_deriv r Z_in)).sub_const (Z₀ k)
        exact h1
      have hd_sum : HasDerivAt E_sq
          (∑ k : Fin 20, 2 * ((flow r Z_in) k - Z₀ k) * (V_ext (flow r Z_in)) k) r := by
        have hfn : E_sq = ∑ k ∈ (Finset.univ : Finset (Fin 20)),
            fun τ : ℝ => ((flow τ Z_in) k - Z₀ k) ^ 2 := by funext τ; simp [E_sq]
        rw [hfn]
        refine HasDerivAt.sum fun k _ => ?_
        convert (hd_coord k).pow 2 using 1; ring1
      refine ⟨_, hd_sum, ?_⟩
      have hV_bd : ‖V_ext (flow r Z_in)‖ ≤ K_lip * ‖flow r Z_in - Z₀‖ := by
        have h1 := hV_lip.dist_le_mul (flow r Z_in) Z₀
        rw [dist_eq_norm, dist_eq_norm, hV_Z₀, sub_zero] at h1
        exact h1
      have hcs : (∑ k : Fin 20, |(flow r Z_in) k - Z₀ k|) ≤ 5 * ‖flow r Z_in - Z₀‖ := by
        have hsq20 : (∑ k : Fin 20, |(flow r Z_in) k - Z₀ k|) ^ 2 ≤
            20 * ∑ k : Fin 20, |(flow r Z_in) k - Z₀ k| ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 20))
            (fun _ => (1 : ℝ)) (fun k => |(flow r Z_in) k - Z₀ k|)
          simpa using h
        have h25 : 20 * (∑ k : Fin 20, |(flow r Z_in) k - Z₀ k| ^ 2) ≤
            (5 * ‖flow r Z_in - Z₀‖) ^ 2 := by
          have heq : (∑ k : Fin 20, |(flow r Z_in) k - Z₀ k| ^ 2) = E_sq r :=
            Finset.sum_congr rfl fun k _ => sq_abs _
          rw [heq, hE_eq_norm]; nlinarith [sq_nonneg ‖flow r Z_in - Z₀‖]
        exact (abs_le_of_sq_le_sq' (le_trans hsq20 h25) (by positivity)).2
      have hcoord_V : ∀ k : Fin 20, |(V_ext (flow r Z_in)) k| ≤ ‖V_ext (flow r Z_in)‖ := fun k => by
        have hsq_k : ((V_ext (flow r Z_in)) k) ^ 2 ≤ ‖V_ext (flow r Z_in)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have h1 := Finset.single_le_sum (f := fun j : Fin 20 => ‖(V_ext (flow r Z_in)) j‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
          simpa only [Real.norm_eq_abs, sq_abs] using h1
        exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_k (norm_nonneg _))
      have h2cs : 2 * (∑ k : Fin 20, |(flow r Z_in) k - Z₀ k|) ≤
          2 * (5 * ‖flow r Z_in - Z₀‖) := by linarith [hcs]
      have hb_nn : 0 ≤ 2 * (5 * ‖flow r Z_in - Z₀‖) :=
        mul_nonneg zero_le_two (mul_nonneg (by norm_num) (norm_nonneg _))
      calc |∑ k : Fin 20, 2 * ((flow r Z_in) k - Z₀ k) * (V_ext (flow r Z_in)) k|
          ≤ ∑ k : Fin 20, 2 * |(flow r Z_in) k - Z₀ k| * |(V_ext (flow r Z_in)) k| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        _ ≤ ∑ k : Fin 20, 2 * |(flow r Z_in) k - Z₀ k| * ‖V_ext (flow r Z_in)‖ :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hcoord_V k) (mul_nonneg zero_le_two (abs_nonneg _))
        _ = (2 * (∑ k : Fin 20, |(flow r Z_in) k - Z₀ k|)) * ‖V_ext (flow r Z_in)‖ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (2 * (5 * ‖flow r Z_in - Z₀‖)) * (K_lip * ‖flow r Z_in - Z₀‖) :=
            mul_le_mul h2cs hV_bd (norm_nonneg _) hb_nn
        _ = 10 * K_lip * ‖flow r Z_in - Z₀‖ ^ 2 := by ring
        _ ≤ K_gr * E_sq r := by
            rw [← hE_eq_norm]
            have hnn : 0 ≤ E_sq r := by rw [hE_eq_norm]; exact sq_nonneg _
            dsimp [K_gr]; linarith
    have hE_le : E_sq s ≤ Real.exp (2 * K_gr) * E_sq 0 := by
      rcases le_total 0 s with hs0 | hs0
      · let φ : ℝ → ℝ := fun r => Real.exp (- K_gr * r) * E_sq r
        have hφ_anti : AntitoneOn φ (Icc 0 s) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
            (fun r _ => ?_) (fun r _ => ?_) (fun r hr => ?_)
          · obtain ⟨_, hd, _⟩ := hE_deriv r
            have hde : HasDerivAt (fun τ => Real.exp (- K_gr * τ))
                (- K_gr * Real.exp (- K_gr * r)) r := by
              simpa [mul_comm] using ((hasDerivAt_id r).const_mul (- K_gr)).exp
            exact (hde.mul hd).continuousAt.continuousWithinAt
          · obtain ⟨_, hd, _⟩ := hE_deriv r
            have hde : HasDerivAt (fun τ => Real.exp (- K_gr * τ))
                (- K_gr * Real.exp (- K_gr * r)) r := by
              simpa [mul_comm] using ((hasDerivAt_id r).const_mul (- K_gr)).exp
            exact (hde.mul hd).differentiableAt.differentiableWithinAt
          · obtain ⟨E', hd, hbd⟩ := hE_deriv r
            have hde : HasDerivAt (fun τ => Real.exp (- K_gr * τ))
                (- K_gr * Real.exp (- K_gr * r)) r := by
              simpa [mul_comm] using ((hasDerivAt_id r).const_mul (- K_gr)).exp
            have hdφ : HasDerivAt φ
                (- K_gr * Real.exp (- K_gr * r) * E_sq r + Real.exp (- K_gr * r) * E') r :=
              hde.mul hd
            rw [hdφ.deriv]
            have hfac : - K_gr * Real.exp (- K_gr * r) * E_sq r +
                Real.exp (- K_gr * r) * E' =
                Real.exp (- K_gr * r) * (E' - K_gr * E_sq r) := by ring1
            rw [hfac]
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
              (by linarith [(abs_le.mp hbd).2])
        have h0s := hφ_anti ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
        dsimp only [φ] at h0s
        simp only [mul_zero, Real.exp_zero, one_mul] at h0s
        have hmul := mul_le_mul_of_nonneg_left h0s (Real.exp_pos (K_gr * s)).le
        have hadd0 : K_gr * s + -K_gr * s = 0 := by ring1
        rw [← mul_assoc, ← Real.exp_add, hadd0, Real.exp_zero, one_mul] at hmul
        refine le_trans hmul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_)
        · nlinarith [hs.2, hK_gr_pos]
        · rw [hE_eq_norm]; exact sq_nonneg _
      · let φ : ℝ → ℝ := fun r => Real.exp (K_gr * r) * E_sq r
        have hφ_mono : MonotoneOn φ (Icc s 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc s 0)
            (fun r _ => ?_) (fun r _ => ?_) (fun r _ => ?_)
          · obtain ⟨_, hd, _⟩ := hE_deriv r
            have hde : HasDerivAt (fun τ => Real.exp (K_gr * τ))
                (K_gr * Real.exp (K_gr * r)) r := by
              simpa [mul_comm] using ((hasDerivAt_id r).const_mul K_gr).exp
            exact (hde.mul hd).continuousAt.continuousWithinAt
          · obtain ⟨_, hd, _⟩ := hE_deriv r
            have hde : HasDerivAt (fun τ => Real.exp (K_gr * τ))
                (K_gr * Real.exp (K_gr * r)) r := by
              simpa [mul_comm] using ((hasDerivAt_id r).const_mul K_gr).exp
            exact (hde.mul hd).differentiableAt.differentiableWithinAt
          · obtain ⟨E', hd, hbd⟩ := hE_deriv r
            have hde : HasDerivAt (fun τ => Real.exp (K_gr * τ))
                (K_gr * Real.exp (K_gr * r)) r := by
              simpa [mul_comm] using ((hasDerivAt_id r).const_mul K_gr).exp
            have hdφ : HasDerivAt φ
                (K_gr * Real.exp (K_gr * r) * E_sq r + Real.exp (K_gr * r) * E') r :=
              hde.mul hd
            rw [hdφ.deriv]
            have hfac : K_gr * Real.exp (K_gr * r) * E_sq r +
                Real.exp (K_gr * r) * E' =
                Real.exp (K_gr * r) * (E' + K_gr * E_sq r) := by ring1
            rw [hfac]
            exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp hbd).1])
        have hs0' := hφ_mono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
        dsimp only [φ] at hs0'
        simp only [mul_zero, Real.exp_zero, one_mul] at hs0'
        have hmul := mul_le_mul_of_nonneg_left hs0' (Real.exp_pos (- K_gr * s)).le
        have hadd : - K_gr * s + K_gr * s = 0 := by ring1
        rw [← mul_assoc, ← Real.exp_add, hadd, Real.exp_zero, one_mul] at hmul
        refine le_trans hmul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_)
        · nlinarith [hs.1, hK_gr_pos]
        · rw [hE_eq_norm]; exact sq_nonneg _
    have hE0_eq : E_sq 0 = ‖v‖ ^ 2 := by
      rw [hE_eq_norm, hflow_zero]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      dsimp only [Z_in, embV, Z₀]
      have hpos_part : ∀ μ : Fin 4,
          ‖(e0State20 y' (fun ν => v ν) - e0State20 y' 0) ⟨μ.val, by omega⟩‖ ^ 2 = 0 := fun μ => by
        rw [PiLp.sub_apply, ← state20Pos_apply, ← state20Pos_apply,
          state20Pos_e0State20, state20Pos_e0State20, sub_self, norm_zero, sq]
        ring1
      have hfr_zero : ∀ μ : Fin 4,
          ‖(e0State20 y' (fun ν => v ν) - e0State20 y' 0) (frameIdx20 0 μ)‖ ^ 2 = ‖v μ‖ ^ 2 := fun μ => by
        rw [PiLp.sub_apply]
        change ‖state20Frame (e0State20 y' (fun ν => v ν)) 0 μ -
          state20Frame (e0State20 y' 0) 0 μ‖ ^ 2 = ‖v μ‖ ^ 2
        rw [state20Frame_e0State20_zero, state20Frame_e0State20_zero]
        simp
      have hfr_ne : ∀ (a : Fin 4), a ≠ 0 → ∀ μ : Fin 4,
          ‖(e0State20 y' (fun ν => v ν) - e0State20 y' 0) (frameIdx20 a μ)‖ ^ 2 = 0 := fun a ha μ => by
        rw [PiLp.sub_apply]
        change ‖state20Frame (e0State20 y' (fun ν => v ν)) a μ -
          state20Frame (e0State20 y' 0) a μ‖ ^ 2 = 0
        rw [state20Frame_e0State20_ne_zero _ _ ha, state20Frame_e0State20_ne_zero _ _ ha,
          sub_self, norm_zero, sq, mul_zero]
      let S0 : Finset (Fin 20) := Finset.univ.image (frameIdx20 0)
      have hsplit : (∑ k : Fin 20, ‖(e0State20 y' (fun ν => v ν) - e0State20 y' 0) k‖ ^ 2) =
          ∑ k ∈ S0, ‖(e0State20 y' (fun ν => v ν) - e0State20 y' 0) k‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S0) fun k _ hk => ?_
        by_cases hk4 : k.val < 4
        · exact hpos_part ⟨k.val, hk4⟩
        · let a : Fin 4 := ⟨(k.val - 4) / 4, by omega⟩
          let μ : Fin 4 := ⟨(k.val - 4) % 4, by omega⟩
          have hk_eq : k = frameIdx20 a μ := by ext; dsimp [frameIdx20, a, μ]; omega
          have ha0 : a ≠ 0 := by
            intro ha; rw [ha] at hk_eq
            exact hk (Finset.mem_image.mpr ⟨μ, Finset.mem_univ μ, hk_eq.symm⟩)
          rw [hk_eq]; exact hfr_ne a ha0 μ
      rw [hsplit, Finset.sum_image (fun μ₁ _ μ₂ _ h => by
        have hv1 := congrArg Fin.val h; dsimp [frameIdx20] at hv1; ext; omega)]
      exact Finset.sum_congr rfl fun μ _ => hfr_zero μ
    rw [Metric.mem_ball, dist_eq_norm]
    have hv_lt : ‖v‖ < δ_v := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hsq_lt : ‖flow s Z_in - Z₀‖ ^ 2 < R_Z ^ 2 := by
      rw [← hE_eq_norm]
      have h1 : E_sq 0 ≤ δ_v ^ 2 := by
        rw [hE0_eq]; nlinarith [norm_nonneg v, hδ_v_pos]
      have h2 : Real.exp (2 * K_gr) * δ_v ^ 2 = (R_Z / 2) ^ 2 := by
        dsimp only [δ_v]
        rw [mul_pow, ← mul_assoc, mul_comm (Real.exp (2 * K_gr)), mul_assoc,
          ← Real.exp_nat_mul, ← Real.exp_add]
        have h0 : 2 * K_gr + (2 : ℕ) * (- K_gr) = 0 := by push_cast; ring1
        rw [h0, Real.exp_zero, mul_one]
      have h3 : E_sq s ≤ (R_Z / 2) ^ 2 :=
        le_trans hE_le (h2 ▸ mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
      nlinarith [hRZ_pos]
    nlinarith [norm_nonneg (flow s Z_in - Z₀), hRZ_pos]
  -- Bound `kretschmann4 g'` on the compact image `K_pos = state20Pos '' closedBall Z₀ R_Z ⊆ U_t`.
  let K_pos : Set SpacetimePt4 := state20Pos '' Metric.closedBall Z₀ R_Z
  have hK_pos_cpt : IsCompact K_pos :=
    (isCompact_closedBall Z₀ R_Z).image state20Pos.continuous
  have hK_pos_sub : K_pos ⊆ U_t := by
    rintro p ⟨Z, hZ, rfl⟩; exact hcb_sub hZ
  have hK_cont : ContinuousOn (kretschmann4 g') U_t :=
    continuousOn_kretschmann4 hU_t hg'_cd hg'_lor
  obtain ⟨K_max, hK_max⟩ := hK_pos_cpt.exists_bound_of_continuousOn (hK_cont.mono hK_pos_sub)
  -- Exponential map `expMap v = state20Pos (flow 1 (embV v))` satisfies `fderiv ℝ expMap 0 = id`.
  let expMap : SpacetimePt4 → SpacetimePt4 := fun v => state20Pos (flow 1 (embV v))
  have hexp_cd : ContDiff ℝ (⊤ : ℕ∞) expMap :=
    state20Pos.contDiff.comp (hflow_cd.comp (contDiff_const.prodMk hembV_cd))
  have hexp_zero : expMap 0 = y' := by
    dsimp only [expMap]; rw [hembV_zero, hflow_Z₀ 1, state20Pos_e0State20]
  have hexp_scale : ∀ v ∈ Metric.ball (0 : SpacetimePt4) δ_v, ∀ t ∈ Icc (-1 : ℝ) 1,
      expMap (t • v) = state20Pos (flow t (embV v)) := by
    intro v hv t ht
    have htv : t • v ∈ Metric.ball (0 : SpacetimePt4) δ_v := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hv_lt : ‖v‖ < δ_v := by simpa [Metric.mem_ball, dist_zero_right] using hv
      have ht_le : |t| ≤ 1 := abs_le.mpr ht
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht_le) hv_lt
    let Z₁ : ℝ → State20 := fun s => flow s (embV (t • v))
    let Z₂ : ℝ → State20 := fun s => scaleFrame20 t (flow (t * s) (embV v))
    have hZ_eq : Z₁ 1 = Z₂ 1 := by
      have hZ2_deriv : ∀ s ∈ Ioo (-1 / 2 : ℝ) (3 / 2),
          HasDerivAt Z₂ (V_ext (Z₂ s)) s := by
        intro s hs
        have hts : t * s ∈ Icc (-2 : ℝ) 2 := by
          have habs : |t * s| ≤ 2 := by
            rw [abs_mul]
            have ht1 : |t| ≤ 1 := abs_le.mpr ht
            have hs2 : |s| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩
            nlinarith [abs_nonneg t, abs_nonneg s]
          exact abs_le.mp habs
        have hmem_raw : flow (t * s) (embV v) ∈ Metric.closedBall Z₀ R_Z :=
          Metric.ball_subset_closedBall (hδ_v_ball (t * s) hts v hv)
        have hmem_sc : Z₂ s ∈ Metric.closedBall Z₀ R_Z := by
          dsimp only [Z₂]
          rw [Metric.mem_closedBall]
          exact le_trans (scaleFrame20_dist_e0_zero_le (abs_le.mpr ht) y' _) hmem_raw
        have hd_inner : HasDerivAt (fun r : ℝ => flow (t * r) (embV v))
            (t • V_ext (flow (t * s) (embV v))) s := by
          have h1 : HasDerivAt ((fun τ : ℝ => flow τ (embV v)) ∘ fun r : ℝ => t * r)
              ((t * 1) • V_ext (flow (t * s) (embV v))) s :=
            (hflow_deriv (t * s) (embV v)).scomp s ((hasDerivAt_id s).const_mul t)
          rw [mul_one] at h1
          exact h1
        have hd_sc : HasDerivAt Z₂
            ((scaleFrame20 t) (t • V_ext (flow (t * s) (embV v)))) s :=
          (scaleFrame20 t).hasFDerivAt.comp_hasDerivAt s hd_inner
        have hval : (scaleFrame20 t) (t • V_ext (flow (t * s) (embV v))) = V_ext (Z₂ s) := by
          rw [map_smul, hVext_eq _ (hcb_Ueq hmem_raw), hVext_eq _ (hcb_Ueq hmem_sc)]
          exact (geodesicFrameSpray20_scaleFrame20 g' t _).symm
        rwa [hval] at hd_sc
      have hZ0 : Z₁ 0 = Z₂ 0 := by
        dsimp only [Z₁, Z₂]
        rw [mul_zero, hflow_zero, hflow_zero]
        dsimp only [embV]
        rw [scaleFrame20_e0State20]
        congr 1
      exact ODE_solution_unique_of_mem_Ioo
        (v := fun _ : ℝ => V_ext) (s := fun _ : ℝ => (univ : Set State20))
        (K := ⟨K_lip, hKlip_nn⟩) (f := Z₁) (g := Z₂)
        (fun _ _ => hV_lip.lipschitzOnWith)
        (show (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (3 / 2) by norm_num)
        (fun s _ => ⟨hflow_deriv s (embV (t • v)), trivial⟩)
        (fun s hs => ⟨hZ2_deriv s hs, trivial⟩)
        hZ0 (show (1 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (3 / 2) by norm_num)
    have h1 := congrArg state20Pos hZ_eq
    simpa only [expMap, Z₁, Z₂, mul_one, scaleFrame20_pos] using h1
  -- Compute `fderiv ℝ expMap 0 = id` by differentiating `t ↦ expMap (t • v)` at `t = 0`.
  have hfderiv_exp0 :
      HasFDerivAt expMap (ContinuousLinearEquiv.refl ℝ SpacetimePt4 : SpacetimePt4 →L[ℝ] SpacetimePt4) 0 := by
    have hdiff0 : DifferentiableAt ℝ expMap 0 :=
      (hexp_cd.differentiable (by simp)).differentiableAt
    have hfd_eq : fderiv ℝ expMap 0 = ContinuousLinearMap.id ℝ SpacetimePt4 := by
      ext w μ
      by_cases hw0 : w = 0
      · subst hw0; simp
      · let c_sc : ℝ := (δ_v / 2) / ‖w‖
        have hc_pos : 0 < c_sc := div_pos (half_pos hδ_v_pos) (norm_pos_iff.mpr hw0)
        let v := c_sc • w
        have hv_ball : v ∈ Metric.ball (0 : SpacetimePt4) δ_v := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
          dsimp only [c_sc]
          rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
          linarith
        have hd_lhs : HasDerivAt (fun t : ℝ => expMap (t • v)) ((fderiv ℝ expMap 0) v) 0 := by
          have h1 := hdiff0.hasFDerivAt
          rw [show (0 : SpacetimePt4) = (0 : ℝ) • v by simp] at h1
          have h2 : HasDerivAt (expMap ∘ fun y : ℝ => y • v)
              ((fderiv ℝ expMap ((0 : ℝ) • v)) ((1 : ℝ) • v)) 0 :=
            h1.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v)
          simp only [zero_smul, one_smul] at h2
          exact h2
        have hd_rhs : HasDerivAt (fun t : ℝ => expMap (t • v)) v 0 := by
          have hev : (fun t : ℝ => expMap (t • v)) =ᶠ[nhds (0 : ℝ)]
              (fun t : ℝ => state20Pos (flow t (embV v))) := by
            filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
              with t ht using hexp_scale v hv_ball t ht
          have hd_fl : HasDerivAt (fun t : ℝ => state20Pos (flow t (embV v)))
              (state20Pos (V_ext (flow 0 (embV v)))) 0 :=
            state20Pos.hasFDerivAt.comp_hasDerivAt 0 (hflow_deriv 0 (embV v))
          have hv_mem : flow 0 (embV v) ∈ Metric.closedBall Z₀ R_Z :=
            Metric.ball_subset_closedBall (hδ_v_ball 0 (by norm_num) v hv_ball)
          rw [hVext_eq _ (hcb_Ueq hv_mem), hflow_zero] at hd_fl
          have hpos_sp : state20Pos (geodesicFrameSpray20 g' (embV v)) = v := by
            unfold geodesicFrameSpray20
            rw [state20Pos_mkState20]
            ext ν
            rw [piLp_sum_apply, Finset.sum_eq_single ν]
            · dsimp only [embV]
              rw [state20Frame_e0State20_zero]
              simp [basisE4, EuclideanSpace.single]
            · intro κ _ hne; simp [basisE4, EuclideanSpace.single, Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ ν)).elim
          rw [hpos_sp] at hd_fl
          exact hd_fl.congr_of_eventuallyEq hev
        have hfv : (fderiv ℝ expMap 0) v = v := hd_lhs.unique hd_rhs
        have hfw : c_sc • (fderiv ℝ expMap 0) w = c_sc • w := by
          simpa only [v, map_smul] using hfv
        have hfw' : (fderiv ℝ expMap 0) w = w :=
          (smul_right_injective SpacetimePt4 hc_pos.ne') hfw
        simpa using congrArg (fun p : SpacetimePt4 => p μ) hfw'
    change HasFDerivAt expMap (ContinuousLinearMap.id ℝ SpacetimePt4) 0
    rw [← hfd_eq]
    exact hdiff0.hasFDerivAt
  obtain ⟨W_y, hWy_open, hy'_Wy_raw, hWy_img⟩ :=
    exists_open_image_of_contDiff_id_at_zero hδ_v_pos hexp_cd hfderiv_exp0
  have hy'_Wy : y' ∈ W_y := hexp_zero ▸ hy'_Wy_raw
  have hWy_sub : W_y ⊆ U_t := by
    intro y₀ hy₀
    obtain ⟨v, hv_ball, rfl⟩ := hWy_img hy₀
    exact hK_pos_sub ⟨flow 1 (embV v),
      Metric.ball_subset_closedBall (hδ_v_ball 1 (by norm_num) v hv_ball), rfl⟩
  refine ⟨W_y, |K_max|, hWy_open, hy'_Wy, hWy_sub, ?_⟩
  intro y₀ hy₀
  obtain ⟨v, hv_ball, rfl⟩ := hWy_img hy₀
  let q' : ℝ → SpacetimePt4 := fun t => state20Pos (flow (1 - t) (embV v))
  have hq'_cd : ContDiff ℝ (⊤ : ℕ∞) q' :=
    state20Pos.contDiff.comp
      (hflow_cd.comp ((contDiff_const.sub contDiff_id).prodMk contDiff_const))
  refine ⟨q', hq'_cd, ?_, ?_, ?_, ?_⟩
  · dsimp only [q', expMap]; rw [sub_zero]
  · dsimp only [q']; rw [sub_self, hflow_zero]; exact state20Pos_e0State20 y' _
  · intro t ht
    have h1t : 1 - t ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hmem_cb : flow (1 - t) (embV v) ∈ Metric.closedBall Z₀ R_Z :=
      Metric.ball_subset_closedBall (hδ_v_ball (1 - t) h1t v hv_ball)
    have hpos_K : q' t ∈ K_pos := ⟨flow (1 - t) (embV v), hmem_cb, rfl⟩
    refine ⟨hK_pos_sub hpos_K, ?_⟩
    have hbd := hK_max (q' t) hpos_K
    rw [Real.norm_eq_abs] at hbd
    exact le_trans (le_abs_self _) (le_trans hbd (le_abs_self K_max))
  · intro t ht ρ
    -- For `s = 1 - t ∈ (-1, 2)`, `Z(s) = flow s (embV v)` stays in `U_eq`, so `s ↦ state20Pos (Z s)`
    -- solves the geodesic ODE, and `t ↦ q'(t) = state20Pos (Z(1 - t))` reverses parameter (`(-1)² = 1`).
    let P_fwd : ℝ → SpacetimePt4 := fun s => state20Pos (flow s (embV v))
    let E0_fwd : ℝ → Fin 4 → ℝ := fun s μ => state20Frame (flow s (embV v)) 0 μ
    have hZ_in : ∀ s ∈ Ioo (-2 : ℝ) 2, flow s (embV v) ∈ U_eq := fun s hs =>
      hcb_Ueq (Metric.ball_subset_closedBall (hδ_v_ball s ⟨hs.1.le, hs.2.le⟩ v hv_ball))
    have hd_P : ∀ s ∈ Ioo (-2 : ℝ) 2, ∀ μ : Fin 4,
        HasDerivAt (fun r => P_fwd r μ) (E0_fwd s μ) s := by
      intro s hs μ
      have hd1 : HasDerivAt P_fwd (state20Pos (V_ext (flow s (embV v)))) s :=
        state20Pos.hasFDerivAt.comp_hasDerivAt s (hflow_deriv s (embV v))
      have hd2 : HasDerivAt (fun r => P_fwd r μ) ((state20Pos (V_ext (flow s (embV v)))) μ) s :=
        (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt s hd1
      rw [hVext_eq _ (hZ_in s hs)] at hd2
      have hsp_pos : (state20Pos (geodesicFrameSpray20 g' (flow s (embV v)))) μ = E0_fwd s μ := by
        unfold geodesicFrameSpray20
        rw [state20Pos_mkState20, piLp_sum_apply, Finset.sum_eq_single μ]
        · simp [E0_fwd, basisE4, EuclideanSpace.single]
        · intro ν _ hne; simp [basisE4, EuclideanSpace.single, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ μ)).elim
      rwa [hsp_pos] at hd2
    have hd_E0 : ∀ s ∈ Ioo (-2 : ℝ) 2,
        HasDerivAt (fun r => E0_fwd r ρ)
          (- ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g' (P_fwd s) ρ α β * E0_fwd s α * E0_fwd s β) s := by
      intro s hs
      have hd1 : HasDerivAt (fun r => E0_fwd r ρ)
          (state20FrameComp 0 ρ (V_ext (flow s (embV v)))) s :=
        (state20FrameComp 0 ρ).hasFDerivAt.comp_hasDerivAt s (hflow_deriv s (embV v))
      rw [hVext_eq _ (hZ_in s hs)] at hd1
      have hsp_fr : state20FrameComp 0 ρ (geodesicFrameSpray20 g' (flow s (embV v))) =
          - ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g' (P_fwd s) ρ α β * E0_fwd s α * E0_fwd s β := by
        change state20Frame (geodesicFrameSpray20 g' (flow s (embV v))) 0 ρ = _
        unfold geodesicFrameSpray20
        rw [state20Frame_mkState20]
      rwa [hsp_fr] at hd1
    have hd_q1 : ∀ τ ∈ Ioo (-1 : ℝ) 2, ∀ μ : Fin 4,
        HasDerivAt (fun r => q' r μ) (- E0_fwd (1 - τ) μ) τ := by
      intro τ hτ μ
      have h1τ : 1 - τ ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hc : HasDerivAt ((fun r => P_fwd r μ) ∘ fun r : ℝ => 1 - r)
          (((0 : ℝ) - 1) • E0_fwd (1 - τ) μ) τ :=
        (hd_P (1 - τ) h1τ μ).scomp τ ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ))
      have hv_eq : ((0 : ℝ) - 1) • E0_fwd (1 - τ) μ = - E0_fwd (1 - τ) μ := by simp
      rw [hv_eq] at hc
      exact hc
    have hev_dq : ∀ μ : Fin 4,
        deriv (fun r => q' r μ) =ᶠ[nhds t] fun τ => - E0_fwd (1 - τ) μ := by
      intro μ
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ using (hd_q1 τ hτ μ).deriv
    have h1t : 1 - t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd_q2 : HasDerivAt (fun τ => - E0_fwd (1 - τ) ρ)
        (- ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g' (P_fwd (1 - t)) ρ α β *
              E0_fwd (1 - t) α * E0_fwd (1 - t) β) t := by
      have hc1 : HasDerivAt ((fun r => E0_fwd r ρ) ∘ fun τ : ℝ => 1 - τ)
          ((0 - 1 : ℝ) • (- ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g' (P_fwd (1 - t)) ρ α β * E0_fwd (1 - t) α * E0_fwd (1 - t) β)) t :=
        (hd_E0 (1 - t) h1t).scomp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      have hc2 : HasDerivAt (fun τ => - E0_fwd (1 - τ) ρ)
          (- ((0 - 1 : ℝ) • (- ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g' (P_fwd (1 - t)) ρ α β * E0_fwd (1 - t) α * E0_fwd (1 - t) β))) t :=
        hc1.neg
      have hv_eq : - ((0 - 1 : ℝ) • (- ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g' (P_fwd (1 - t)) ρ α β * E0_fwd (1 - t) α * E0_fwd (1 - t) β)) =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g' (P_fwd (1 - t)) ρ α β * E0_fwd (1 - t) α * E0_fwd (1 - t) β := by simp
      rw [hv_eq] at hc2
      exact hc2
    rw [(hev_dq ρ).deriv_eq, hd_q2.deriv]
    simp_rw [(hev_dq _).self_of_nhds]
    have hsum_eq :
        (∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g' (q' t) ρ α β * (-E0_fwd (1 - t) α) * (-E0_fwd (1 - t) β)) =
        (∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g' (P_fwd (1 - t)) ρ α β * E0_fwd (1 - t) α * E0_fwd (1 - t) β) :=
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        have hqp : q' t = P_fwd (1 - t) := rfl
        rw [hqp, mul_neg, mul_neg, neg_mul, neg_neg]
    rw [hsum_eq, neg_add_cancel]

/-- Equivalence of the 1D geodesic ODE under a `C^∞` local isometry `F : U → U'` with nonsingular
Jacobian (`g = pullbackSym2Field4 g' F` on `U`). -/
private lemma geodesic_ode_iff_under_local_isometry4
    {g g' : Sym2Field4} {U U' : Set SpacetimePt4}
    (hU : IsOpen U) (hU' : IsOpen U')
    (_hg_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g p α β) U)
    (hg'_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g' p α β) U')
    (_hg_lor : IsLorentzianMetric4 g U)
    (hg'_lor : IsLorentzianMetric4 g' U')
    {F : SpacetimePt4 → SpacetimePt4}
    (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hmaps : MapsTo F U U')
    (hJ_unit : ∀ z ∈ U, IsUnit (jacMatrix4 F z).det)
    (hiso : ∀ z ∈ U, g z = pullbackSym2Field4 g' F z)
    {a b : ℝ} {q : ℝ → SpacetimePt4}
    (hq_cd : ContDiffOn ℝ 2 q (Ioo a b))
    (hq_maps : ∀ r ∈ Ioo a b, q r ∈ U) :
    (∀ r ∈ Ioo a b, ∀ c : Fin 4,
      deriv (deriv (fun τ => q τ c)) r +
        ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g (q r) c α β *
            deriv (fun τ => q τ α) r * deriv (fun τ => q τ β) r = 0) ↔
    (∀ r ∈ Ioo a b, ∀ ρ : Fin 4,
      deriv (deriv (fun τ => F (q τ) ρ)) r +
        ∑ lam : Fin 4, ∑ μ : Fin 4,
          christoffel4 g' (F (q r)) ρ lam μ *
            deriv (fun τ => F (q τ) lam) r * deriv (fun τ => F (q τ) μ) r = 0) := by
  have hF_coord : ∀ ρ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => F z ρ) U :=
    fun ρ => (coordCLM4 ρ).contDiff.comp_contDiffOn hF_cd
  have hJ_cd : ∀ ρ β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacMatrix4 F z ρ β) U := fun ρ β =>
    contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hU (n := m) ((hF_coord ρ).of_le (by simp)) β
  -- First and second chain-rule derivatives of `F ∘ q` at any `r ∈ Ioo a b`.
  have hchain : ∀ r ∈ Ioo a b,
      (∀ μ : Fin 4,
        deriv (fun τ => F (q τ) μ) r =
          ∑ α : Fin 4, jacMatrix4 F (q r) μ α * deriv (fun τ => q τ α) r) ∧
      (∀ ρ : Fin 4,
        deriv (deriv (fun τ => F (q τ) ρ)) r +
          ∑ lam : Fin 4, ∑ μ : Fin 4,
            christoffel4 g' (F (q r)) ρ lam μ *
              deriv (fun τ => F (q τ) lam) r * deriv (fun τ => F (q τ) μ) r =
        ∑ c : Fin 4, jacMatrix4 F (q r) ρ c *
          (deriv (deriv (fun τ => q τ c)) r +
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g (q r) c α β *
                deriv (fun τ => q τ α) r * deriv (fun τ => q τ β) r)) := by
    intro r hr
    have hq_diff : ∀ s ∈ Ioo a b, DifferentiableAt ℝ q s := fun s hs =>
      (hq_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
    have hq_c_diff : ∀ s ∈ Ioo a b, ∀ α : Fin 4, DifferentiableAt ℝ (fun τ => q τ α) s :=
      fun s hs α => (coordCLM4 α).differentiableAt.comp s (hq_diff s hs)
    have hdq_eq : ∀ s ∈ Ioo a b,
        deriv q s = ∑ α : Fin 4, (deriv (fun τ => q τ α) s) • basisE4 α := by
      intro s hs
      have hsum : q = fun τ => ∑ α : Fin 4, (q τ α) • basisE4 α := by
        funext τ; exact spacetimePt4_eq_sum_basisE4 (q τ)
      have hd : HasDerivAt (fun τ => ∑ α : Fin 4, (q τ α) • basisE4 α)
          (∑ α : Fin 4, (deriv (fun τ => q τ α) s) • basisE4 α) s :=
        HasDerivAt.fun_sum fun α _ => (hq_c_diff s hs α).hasDerivAt.smul_const (basisE4 α)
      rw [← hsum] at hd; exact hd.deriv
    have hd1 : ∀ s ∈ Ioo a b, ∀ μ : Fin 4,
        deriv (fun τ => F (q τ) μ) s =
          ∑ α : Fin 4, jacMatrix4 F (q s) μ α * deriv (fun τ => q τ α) s := by
      intro s hs μ
      have hF_d : DifferentiableAt ℝ (fun z => F z μ) (q s) :=
        ((hF_coord μ).contDiffAt (hU.mem_nhds (hq_maps s hs))).differentiableAt (by simp)
      have hc : HasDerivAt (fun τ => F (q τ) μ)
          ((fderiv ℝ (fun z => F z μ) (q s)) (deriv q s)) s :=
        hF_d.hasFDerivAt.comp_hasDerivAt s (hq_diff s hs).hasDerivAt
      rw [hc.deriv, hdq_eq s hs, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    refine ⟨hd1 r hr, fun ρ => ?_⟩
    have hev1 : deriv (fun τ => F (q τ) ρ) =ᶠ[nhds r]
        fun s => ∑ β : Fin 4, jacMatrix4 F (q s) ρ β * deriv (fun τ => q τ β) s := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using hd1 s hs ρ
    have hd_J : ∀ β : Fin 4,
        HasDerivAt (fun s => jacMatrix4 F (q s) ρ β)
          (∑ α : Fin 4, pderivE4 α (fun z => jacMatrix4 F z ρ β) (q r) *
            deriv (fun τ => q τ α) r) r := by
      intro β
      have hJd : DifferentiableAt ℝ (fun z => jacMatrix4 F z ρ β) (q r) :=
        ((hJ_cd ρ β).contDiffAt (hU.mem_nhds (hq_maps r hr))).differentiableAt (by simp)
      have hc : HasDerivAt (fun s => jacMatrix4 F (q s) ρ β)
          ((fderiv ℝ (fun z => jacMatrix4 F z ρ β) (q r)) (deriv q r)) r :=
        hJd.hasFDerivAt.comp_hasDerivAt r (hq_diff r hr).hasDerivAt
      have hv_eq : (fderiv ℝ (fun z => jacMatrix4 F z ρ β) (q r)) (deriv q r) =
          ∑ α : Fin 4, pderivE4 α (fun z => jacMatrix4 F z ρ β) (q r) *
            deriv (fun τ => q τ α) r := by
        rw [hdq_eq r hr, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rwa [hv_eq] at hc
    have hd_vq : ∀ β : Fin 4,
        HasDerivAt (deriv fun τ => q τ β) (deriv (deriv fun τ => q τ β) r) r := by
      intro β
      have hqβ : ContDiffOn ℝ 2 (fun τ => q τ β) (Ioo a b) :=
        (coordCLM4 β).contDiff.comp_contDiffOn hq_cd
      have hv1 : ContDiffOn ℝ 1 (deriv fun τ => q τ β) (Ioo a b) :=
        (hqβ.derivWithin isOpen_Ioo.uniqueDiffOn (m := 1) (by norm_num)).congr
          fun s hs => (derivWithin_of_isOpen isOpen_Ioo hs).symm
      exact ((hv1.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
    have hd_sum2 : HasDerivAt
        (fun s => ∑ β : Fin 4, jacMatrix4 F (q s) ρ β * deriv (fun τ => q τ β) s)
        (∑ β : Fin 4,
          ((∑ α : Fin 4, pderivE4 α (fun z => jacMatrix4 F z ρ β) (q r) *
              deriv (fun τ => q τ α) r) * deriv (fun τ => q τ β) r +
            jacMatrix4 F (q r) ρ β * deriv (deriv (fun τ => q τ β)) r)) r :=
      HasDerivAt.fun_sum fun β _ => (hd_J β).mul (hd_vq β)
    rw [hev1.deriv_eq, hd_sum2.deriv]
    -- Relate `christoffel4 g (q r)` to `christoffel4 (pullbackSym2Field4 g' F) (q r)` via `hiso`.
    have hchr_eq : ∀ c α β : Fin 4,
        christoffel4 g (q r) c α β = christoffel4 (pullbackSym2Field4 g' F) (q r) c α β := by
      intro c α β
      have hev_g : ∀ κ σ : Fin 4,
          (fun z => g z κ σ) =ᶠ[nhds (q r)] fun z => pullbackSym2Field4 g' F z κ σ := fun κ σ => by
        filter_upwards [hU.mem_nhds (hq_maps r hr)] with z hz
        exact congrFun (congrFun (hiso z hz) κ) σ
      unfold christoffel4
      rw [hiso (q r) (hq_maps r hr)]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderivE4_eq_of_eventuallyEq α (hev_g β σ),
        pderivE4_eq_of_eventuallyEq β (hev_g α σ),
        pderivE4_eq_of_eventuallyEq σ (hev_g α β)]
    have hchr_pb : ∀ c α β : Fin 4,
        christoffel4 g (q r) c α β =
          ∑ ρ' : Fin 4, (jacMatrix4 F (q r))⁻¹ c ρ' *
            (pderivE4 α (fun z => jacMatrix4 F z ρ' β) (q r) +
              ∑ lam : Fin 4, ∑ μ : Fin 4,
                christoffel4 g' (F (q r)) ρ' lam μ *
                  jacMatrix4 F (q r) lam α * jacMatrix4 F (q r) μ β) := fun c α β => by
      rw [hchr_eq c α β]
      exact christoffel4_pullback_eq hU' hU
        (fun κ σ => (hg'_cd κ σ).of_le (by simp)) hg'_lor
        (fun μ => (hF_coord μ).of_le (by simp)) hmaps hJ_unit (hq_maps r hr) c α β
    let J := jacMatrix4 F (q r)
    have hJJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (hJ_unit (q r) (hq_maps r hr))
    have hJ_cancel : ∀ (w : Fin 4 → ℝ),
        (∑ c : Fin 4, J ρ c * ∑ ρ' : Fin 4, J⁻¹ c ρ' * w ρ') = w ρ := by
      intro w
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ ρ' : Fin 4, ∑ c : Fin 4, J ρ c * (J⁻¹ c ρ' * w ρ')
          = ∑ ρ' : Fin 4, (∑ c : Fin 4, J ρ c * J⁻¹ c ρ') * w ρ' :=
            Finset.sum_congr rfl fun ρ' _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ ρ' : Fin 4, (J * J⁻¹) ρ ρ' * w ρ' := by rfl
        _ = w ρ := by
            rw [hJJinv]
            rw [Finset.sum_eq_single ρ]
            · simp
            · intro ρ' _ hne; simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ ρ)).elim
    have hrhs_chr :
        (∑ c : Fin 4, jacMatrix4 F (q r) ρ c *
          ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (q r) c α β *
              deriv (fun τ => q τ α) r * deriv (fun τ => q τ β) r) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          (pderivE4 α (fun z => jacMatrix4 F z ρ β) (q r) +
            ∑ lam : Fin 4, ∑ μ : Fin 4,
              christoffel4 g' (F (q r)) ρ lam μ * J lam α * J μ β) *
            deriv (fun τ => q τ α) r * deriv (fun τ => q τ β) r := by
      calc (∑ c : Fin 4, J ρ c *
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g (q r) c α β *
                deriv (fun τ => q τ α) r * deriv (fun τ => q τ β) r)
          = ∑ α : Fin 4, ∑ β : Fin 4,
              (∑ c : Fin 4, J ρ c * christoffel4 g (q r) c α β) *
                deriv (fun τ => q τ α) r * deriv (fun τ => q τ β) r := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            simp_rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun c _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            congr 2
            simp_rw [hchr_pb _ α β]
            exact hJ_cancel _
    have hrhs_split :
        (∑ c : Fin 4, jacMatrix4 F (q r) ρ c *
          (deriv (deriv (fun τ => q τ c)) r +
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g (q r) c α β *
                deriv (fun τ => q τ α) r * deriv (fun τ => q τ β) r)) =
        (∑ c : Fin 4, J ρ c * deriv (deriv (fun τ => q τ c)) r) +
          ∑ α : Fin 4, ∑ β : Fin 4,
            (pderivE4 α (fun z => jacMatrix4 F z ρ β) (q r) +
              ∑ lam : Fin 4, ∑ μ : Fin 4,
                christoffel4 g' (F (q r)) ρ lam μ * J lam α * J μ β) *
              deriv (fun τ => q τ α) r * deriv (fun τ => q τ β) r := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, hrhs_chr]
    rw [hrhs_split]
    simp_rw [hd1 r hr]
    have hsum_swap : ∀ (P : Fin 4 → Fin 4 → ℝ) (C : Fin 4 → Fin 4 → ℝ)
        (A : Fin 4 → Fin 4 → ℝ) (w : Fin 4 → ℝ),
        (∑ β : Fin 4, ((∑ α : Fin 4, P α β * w α) * w β + A ρ β * deriv (deriv fun τ => q τ β) r)) +
          (∑ lam : Fin 4, ∑ μ : Fin 4,
            C lam μ * (∑ α : Fin 4, A lam α * w α) * (∑ β : Fin 4, A μ β * w β)) =
        (∑ c : Fin 4, A ρ c * deriv (deriv fun τ => q τ c) r) +
          ∑ α : Fin 4, ∑ β : Fin 4,
            (P α β + ∑ lam : Fin 4, ∑ μ : Fin 4, C lam μ * A lam α * A μ β) * w α * w β := by
      intro P C A w
      simp only [Fin.sum_univ_four]
      ring
    exact hsum_swap
      (fun α β => pderivE4 α (fun z => jacMatrix4 F z ρ β) (q r))
      (fun lam μ => christoffel4 g' (F (q r)) ρ lam μ)
      J (fun α => deriv (fun τ => q τ α) r)
  constructor
  · intro hode_q r hr ρ
    rw [(hchain r hr).2 ρ]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hode_q r hr c, mul_zero]
  · intro hode_Fq r hr c
    let J := jacMatrix4 F (q r)
    have hJinvJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J (hJ_unit (q r) (hq_maps r hr))
    let res : Fin 4 → ℝ := fun d =>
      deriv (deriv (fun τ => q τ d)) r +
        ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g (q r) d α β *
            deriv (fun τ => q τ α) r * deriv (fun τ => q τ β) r
    have hJ_res : ∀ ρ : Fin 4, ∑ d : Fin 4, J ρ d * res d = 0 := fun ρ => by
      rw [← (hchain r hr).2 ρ]
      exact hode_Fq r hr ρ
    calc res c
        = ∑ d : Fin 4, (J⁻¹ * J) c d * res d := by
            rw [hJinvJ, Finset.sum_eq_single c]
            · simp
            · intro d _ hne; simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ c)).elim
      _ = ∑ ρ : Fin 4, J⁻¹ c ρ * (∑ d : Fin 4, J ρ d * res d) := by
            simp_rw [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ρ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
      _ = 0 := Finset.sum_eq_zero fun ρ _ => by rw [hJ_res ρ, mul_zero]

private lemma isLorentzianMetric4_mono {g4 : Sym2Field4} {U V : Set SpacetimePt4}
    (h : IsLorentzianMetric4 g4 U) (hsub : V ⊆ U) : IsLorentzianMetric4 g4 V where
  symm p hp := h.symm p (hsub hp)
  det_neg p hp := h.det_neg p (hsub hp)
  exists_timelike p hp := h.exists_timelike p (hsub hp)
  spatial_posDef p hp := h.spatial_posDef p (hsub hp)

/-- **Kretschmann-Guarded Geodesic Extension Criterion for `IsMaximalVacuumDevelopment4`**:
A single-chart smooth 4D Einstein vacuum development `(SpacetimePt4, dev)` (`dev.atlas = singleChartAtlas4`)
is geometrically maximal (`IsMaximalVacuumDevelopment4 dev`) whenever every smooth geodesic
`q_M : (-δ₀, t_end) → SpacetimePt4` (`δ₀ > 0`, `t_end > 0`) with bounded Kretschmann scalar
`kretschmann4 g₀ (q_M r) ≤ K_max` extends to a global smooth geodesic `L : ℝ → SpacetimePt4` on
`(-1, t_end + 1)` agreeing with `q_M` on `[0, t_end / 2]`. -/
theorem isMaximalVacuumDevelopment4_of_singleChart_geodesic_kretschmann
    (dev : VacuumDevelopment4 SpacetimePt4)
    (hatlas : dev.atlas = singleChartAtlas4)
    (hext :
      ∀ (δ₀ t_end K_max : ℝ), 0 < δ₀ → 0 < t_end →
        ∀ (q_M : ℝ → SpacetimePt4),
          ContDiffOn ℝ (⊤ : ℕ∞) q_M (Ioo (-δ₀) t_end) →
          (∀ r ∈ Ioo (-δ₀) t_end,
            kretschmann4 (dev.gChart (OpenPartialHomeomorph.refl SpacetimePt4)) (q_M r) ≤ K_max) →
          (∀ r ∈ Ioo (-δ₀) t_end, ∀ ρ : Fin 4,
            deriv (deriv (fun τ => q_M τ ρ)) r +
              ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 (dev.gChart (OpenPartialHomeomorph.refl SpacetimePt4)) (q_M r) ρ α β *
                  deriv (fun τ => q_M τ α) r * deriv (fun τ => q_M τ β) r = 0) →
          ∃ (δ_L : ℝ) (L : ℝ → SpacetimePt4),
            0 < δ_L ∧
            ContDiff ℝ (⊤ : ℕ∞) L ∧
            (∀ r ∈ Icc 0 (t_end / 2), L r = q_M r) ∧
            (∀ r ∈ Ioo (-δ_L) (t_end + δ_L), ∀ ρ : Fin 4,
              deriv (deriv (fun τ => L τ ρ)) r +
                ∑ α : Fin 4, ∑ β : Fin 4,
                  christoffel4 (dev.gChart (OpenPartialHomeomorph.refl SpacetimePt4)) (L r) ρ α β *
                    deriv (fun τ => L τ α) r * deriv (fun τ => L τ β) r = 0)) :
    IsMaximalVacuumDevelopment4 dev := by
  intro M' _ _ _ _ dev' ι hι _hslice
  let e₀ : OpenPartialHomeomorph SpacetimePt4 SpacetimePt4 :=
    OpenPartialHomeomorph.refl SpacetimePt4
  have he₀ : e₀ ∈ dev.atlas.charts := by rw [hatlas]; rfl
  let g₀ : Sym2Field4 := dev.gChart e₀
  have hg₀_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g₀ p α β) Set.univ :=
    dev.smooth_g e₀ he₀
  have hg₀_lor : IsLorentzianMetric4 g₀ Set.univ := (dev.vacuum_g e₀ he₀).lorentzian
  by_contra hnot_surj
  have hrange_open : IsOpen (Set.range ι) := hι.openEmbedding.isOpen_range
  have hrange_ne : (Set.range ι).Nonempty := ⟨ι 0, mem_range_self 0⟩
  have hrange_ne_univ : Set.range ι ≠ Set.univ := by
    intro hall; apply hnot_surj; intro y
    have hy : y ∈ Set.range ι := hall ▸ mem_univ y
    exact hy
  have hnot_closed : ¬ IsClosed (Set.range ι) := by
    intro hcl
    exact hrange_ne_univ (IsClopen.eq_univ ⟨hcl, hrange_open⟩ hrange_ne)
  have hcl_not_sub : ¬ closure (Set.range ι) ⊆ Set.range ι :=
    fun hsub => hnot_closed (isClosed_of_closure_subset hsub)
  obtain ⟨p', hp'_cl, hp'_not_range⟩ := not_subset.mp hcl_not_sub
  obtain ⟨e', he', hp'_src⟩ := dev'.atlas.covers p'
  let y' : SpacetimePt4 := e' p'
  have hy'_tgt : y' ∈ e'.target := e'.map_source hp'_src
  obtain ⟨W_y, K_max, hWy_open, hy'_Wy, _, hshoot⟩ :=
    exists_normal_geodesic_nbhd_in_chart e'.open_target
      (dev'.smooth_g e' he') (dev'.vacuum_g e' he').lorentzian hy'_tgt
  have hU_p' : IsOpen (e'.source ∩ e' ⁻¹' W_y) :=
    e'.continuousOn.isOpen_inter_preimage e'.open_source hWy_open
  obtain ⟨_, ⟨hx₀_e', hy₀_Wy⟩, x₀, rfl⟩ :=
    mem_closure_iff.mp hp'_cl (e'.source ∩ e' ⁻¹' W_y) hU_p' ⟨hp'_src, hy'_Wy⟩
  obtain ⟨q', hq'_cd, hq'_0, hq'_1, hq'_bd, hq'_ode⟩ := hshoot (e' (ι x₀)) hy₀_Wy
  let γ' : ℝ → M' := fun t => e'.symm (q' t)
  have hγ'_src : ∀ t ∈ Icc (-1 : ℝ) 2, γ' t ∈ e'.source ∧ e' (γ' t) = q' t := fun t ht =>
    ⟨e'.map_target (hq'_bd t ht).1, e'.right_inv (hq'_bd t ht).1⟩
  have hγ'_cont : ContinuousOn γ' (Icc (-1 : ℝ) 2) :=
    e'.continuousOn_symm.comp hq'_cd.continuous.continuousOn fun t ht => (hq'_bd t ht).1
  have hγ'_0 : γ' 0 = ι x₀ := by
    dsimp only [γ']; rw [hq'_0]; exact e'.left_inv hx₀_e'
  have hγ'_1 : γ' 1 = p' := by
    dsimp only [γ', y'] at hq'_1 ⊢; rw [hq'_1]; exact e'.left_inv hp'_src
  -- First exit time `t_end ∈ (0, 1]` of `γ'` from `Set.range ι`.
  let B_exit : Set ℝ := Icc (0 : ℝ) 1 ∩ γ' ⁻¹' (Set.range ι)ᶜ
  have h1_B : (1 : ℝ) ∈ B_exit := ⟨⟨zero_le_one, le_rfl⟩, by rw [mem_preimage, hγ'_1]; exact hp'_not_range⟩
  have hB_closed : IsClosed B_exit :=
    (hγ'_cont.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).preimage_isClosed_of_isClosed
      isClosed_Icc hrange_open.isClosed_compl
  let t_end : ℝ := sInf B_exit
  have ht_end_mem : t_end ∈ B_exit := hB_closed.csInf_mem ⟨1, h1_B⟩ ⟨0, fun t ht => ht.1.1⟩
  have ht_end_ne0 : t_end ≠ 0 := by
    intro h0; have hm := ht_end_mem.2; rw [h0, mem_preimage, hγ'_0] at hm
    exact hm (mem_range_self x₀)
  have ht_end_pos : 0 < t_end := lt_of_le_of_ne ht_end_mem.1.1 (Ne.symm ht_end_ne0)
  have ht_end_le1 : t_end ≤ 1 := ht_end_mem.1.2
  have hbefore_end : ∀ t ∈ Ico (0 : ℝ) t_end, γ' t ∈ Set.range ι := by
    intro t ht
    by_contra hnot
    have hmem : t ∈ B_exit := ⟨⟨ht.1, le_trans ht.2.le ht_end_le1⟩, hnot⟩
    exact not_le.mpr ht.2 (csInf_le ⟨0, fun s hs => hs.1.1⟩ hmem)
  -- Open neighborhood `(-δ₀, δ₀)` around `0` where `γ' t ∈ Set.range ι`.
  have hγ'_cont0 : ContinuousAt γ' 0 :=
    hγ'_cont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨δ_raw, hδ_raw_pos, hδ_raw⟩ := Metric.mem_nhds_iff.mp
    (hγ'_cont0.eventually (hrange_open.mem_nhds (hγ'_0 ▸ mem_range_self x₀)))
  let δ₀ : ℝ := min (1 / 2 : ℝ) δ_raw
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) hδ_raw_pos
  have hγ'_in_range : ∀ t ∈ Ioo (-δ₀) t_end,
      t ∈ Ioo (-1 : ℝ) 2 ∧ γ' t ∈ Set.range ι := by
    intro t ht
    have ht_12 : t ∈ Ioo (-1 : ℝ) 2 :=
      ⟨by linarith [ht.1, min_le_left (1 / 2 : ℝ) δ_raw],
       by linarith [ht.2, ht_end_le1]⟩
    refine ⟨ht_12, ?_⟩
    rcases lt_or_ge t 0 with ht0 | ht0
    · apply hδ_raw
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht0]
      exact lt_of_lt_of_le (by linarith [ht.1]) (min_le_right _ _)
    · exact hbefore_end t ⟨ht0, ht.2⟩
  -- Pull `γ'` back along `ι` to `q_M` on `Ioo (-δ₀) t_end`.
  let Ω_x : Set SpacetimePt4 := ι ⁻¹' e'.source
  have hΩ_x_open : IsOpen Ω_x := e'.open_source.preimage hι.openEmbedding.continuous
  let ψ : SpacetimePt4 → SpacetimePt4 := e' ∘ ι
  have hdom_eq : e₀.symm ⁻¹' (ι ⁻¹' e'.source) ∩ e₀.target = Ω_x := by
    ext z; simp [e₀, Ω_x]
  have hψ_fn_eq : (e' ∘ ι ∘ e₀.symm) = ψ := rfl
  have hψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ Ω_x := by
    have h1 := hι.contDiff_charts e₀ he₀ e' he'
    rwa [hψ_fn_eq, hdom_eq] at h1
  have hψ_maps : MapsTo ψ Ω_x e'.target := fun z hz => e'.map_source hz
  have hψ_J_unit : ∀ z ∈ Ω_x, IsUnit (jacMatrix4 ψ z).det := by
    intro z hz
    have hor := hι.orient_charts e₀ he₀ e' he' z (by simpa only [hdom_eq] using hz)
    rw [hψ_fn_eq] at hor
    have hdiff_z : DifferentiableAt ℝ ψ z :=
      (hψ_cd.contDiffAt (hΩ_x_open.mem_nhds hz)).differentiableAt (by simp)
    rw [← jacMatrix4_det_eq_linearMap_det hdiff_z] at hor
    exact isUnit_iff_ne_zero.mpr (ne_of_gt hor)
  have hψ_iso : ∀ z ∈ Ω_x, g₀ z = pullbackSym2Field4 (dev'.gChart e') ψ z := by
    intro z hz
    ext α β
    exact hι.isometric_charts e₀ he₀ e' he' z (by simpa only [hdom_eq] using hz) α β
  classical
  let q_M : ℝ → SpacetimePt4 := fun t =>
    if h : γ' t ∈ Set.range ι then Classical.choose h else x₀
  have hq_M_spec : ∀ t ∈ Ioo (-δ₀) t_end,
      ι (q_M t) = γ' t ∧ q_M t ∈ Ω_x ∧ ψ (q_M t) = q' t := by
    intro t ht
    obtain ⟨ht12, hmem⟩ := hγ'_in_range t ht
    have hι_eq : ι (q_M t) = γ' t := by
      have hqm : q_M t = Classical.choose hmem := by
        dsimp only [q_M]; split_ifs; rfl
      rw [hqm]; exact Classical.choose_spec hmem
    have hΩ_mem : q_M t ∈ Ω_x := by
      change ι (q_M t) ∈ e'.source
      rw [hι_eq]; exact (hγ'_src t ⟨ht12.1.le, ht12.2.le⟩).1
    refine ⟨hι_eq, hΩ_mem, ?_⟩
    change e' (ι (q_M t)) = q' t
    rw [hι_eq]; exact (hγ'_src t ⟨ht12.1.le, ht12.2.le⟩).2
  have hq_M_cd : ContDiffOn ℝ (⊤ : ℕ∞) q_M (Ioo (-δ₀) t_end) := by
    intro t₀ ht₀
    obtain ⟨hι_t₀, hz₀_Ω, hψ_t₀⟩ := hq_M_spec t₀ ht₀
    let z₀ := q_M t₀
    -- Continuity of `q_M` at `t₀` from `hι.openEmbedding`.
    have hq_M_cont : ContinuousAt q_M t₀ := by
      refine tendsto_def.mpr fun W hW => ?_
      obtain ⟨W_open, hW_sub, hW_isOpen, hz₀_W⟩ := mem_nhds_iff.mp hW
      have hιW_open : IsOpen (ι '' W_open) := hι.openEmbedding.isOpenMap W_open hW_isOpen
      have hγ'_cont_t₀ : ContinuousAt γ' t₀ :=
        hγ'_cont.continuousAt (Icc_mem_nhds (hγ'_in_range t₀ ht₀).1.1 (hγ'_in_range t₀ ht₀).1.2)
      filter_upwards [isOpen_Ioo.mem_nhds ht₀,
        hγ'_cont_t₀.eventually (hιW_open.mem_nhds ⟨z₀, hz₀_W, hι_t₀⟩)]
        with t ht ⟨w, hw_W, hw_eq⟩
      have h1 := (hq_M_spec t ht).1
      rw [← hw_eq] at h1
      exact hW_sub (hι.openEmbedding.injective h1 ▸ hw_W)
    have hψ_cd_z₀ : ContDiffAt ℝ (⊤ : ℕ∞) ψ z₀ := hψ_cd.contDiffAt (hΩ_x_open.mem_nhds hz₀_Ω)
    obtain ⟨e_lin₀, he_lin₀⟩ :=
      fderiv_equiv_of_isUnit_jacMatrix4 (hψ_cd_z₀.differentiableAt (by simp)) (hψ_J_unit z₀ hz₀_Ω)
    have hfd₀ : HasFDerivAt ψ (e_lin₀ : SpacetimePt4 →L[ℝ] SpacetimePt4) z₀ := by
      rw [he_lin₀]; exact (hψ_cd_z₀.differentiableAt (by simp)).hasFDerivAt
    have hinv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (hψ_cd_z₀.localInverse hfd₀ (by simp)) (q' t₀) := by
      rw [← hψ_t₀]; exact hψ_cd_z₀.to_localInverse hfd₀ (by simp)
    have hleft_ev : ∀ᶠ z' in nhds z₀,
        hψ_cd_z₀.localInverse hfd₀ (by simp) (ψ z') = z' :=
      (hψ_cd_z₀.hasStrictFDerivAt' hfd₀ (by simp)).eventually_left_inverse
    have hev_eq : q_M =ᶠ[nhds t₀] ((hψ_cd_z₀.localInverse hfd₀ (by simp)) ∘ q') := by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀, hq_M_cont.eventually hleft_ev] with t ht hleft_t
      dsimp only [Function.comp_apply]
      rw [← (hq_M_spec t ht).2.2, hleft_t]
    exact ((hinv_cd.comp t₀ hq'_cd.contDiffAt).congr_of_eventuallyEq hev_eq).contDiffWithinAt
  have hq_M_kret : ∀ r ∈ Ioo (-δ₀) t_end, kretschmann4 g₀ (q_M r) ≤ K_max := by
    intro r hr
    obtain ⟨_, hqm_Ω, hψ_qm⟩ := hq_M_spec r hr
    have hpb_eq : kretschmann4 g₀ (q_M r) = kretschmann4 (pullbackSym2Field4 (dev'.gChart e') ψ) (q_M r) := by
      have hev_g : ∀ α β : Fin 4,
          (fun z => g₀ z α β) =ᶠ[nhds (q_M r)]
            fun z => pullbackSym2Field4 (dev'.gChart e') ψ z α β := fun α β => by
        filter_upwards [hΩ_x_open.mem_nhds hqm_Ω] with z hz
        exact congrFun (congrFun (hψ_iso z hz) α) β
      have hchr_loc : ∀ y ∈ Ω_x, ∀ ρ α β : Fin 4,
          christoffel4 g₀ y ρ α β = christoffel4 (pullbackSym2Field4 (dev'.gChart e') ψ) y ρ α β := by
        intro y hy ρ α β
        unfold christoffel4
        rw [hψ_iso y hy]
        have hev_y : ∀ κ σ : Fin 4,
            (fun z => g₀ z κ σ) =ᶠ[nhds y]
              fun z => pullbackSym2Field4 (dev'.gChart e') ψ z κ σ := fun κ σ => by
          filter_upwards [hΩ_x_open.mem_nhds hy] with z hz
          exact congrFun (congrFun (hψ_iso z hz) κ) σ
        congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
        rw [pderivE4_eq_of_eventuallyEq α (hev_y β σ),
          pderivE4_eq_of_eventuallyEq β (hev_y α σ),
          pderivE4_eq_of_eventuallyEq σ (hev_y α β)]
      have hriem_loc : ∀ ρ σ α β : Fin 4,
          riemann4 g₀ (q_M r) ρ σ α β =
            riemann4 (pullbackSym2Field4 (dev'.gChart e') ψ) (q_M r) ρ σ α β := by
        intro ρ σ α β
        unfold riemann4
        have hev_c : ∀ c a b : Fin 4,
            (fun z => christoffel4 g₀ z c a b) =ᶠ[nhds (q_M r)]
              fun z => christoffel4 (pullbackSym2Field4 (dev'.gChart e') ψ) z c a b := fun c a b => by
          filter_upwards [hΩ_x_open.mem_nhds hqm_Ω] with y hy using hchr_loc y hy c a b
        rw [pderivE4_eq_of_eventuallyEq α (hev_c ρ β σ),
          pderivE4_eq_of_eventuallyEq β (hev_c ρ α σ)]
        simp_rw [hchr_loc (q_M r) hqm_Ω]
      have hrcov_loc : ∀ τ σ α β : Fin 4,
          riemannCov4 g₀ (q_M r) τ σ α β =
            riemannCov4 (pullbackSym2Field4 (dev'.gChart e') ψ) (q_M r) τ σ α β := fun τ σ α β => by
        unfold riemannCov4; rw [hψ_iso (q_M r) hqm_Ω]; simp_rw [hriem_loc]
      unfold kretschmann4; rw [hψ_iso (q_M r) hqm_Ω]; simp_rw [hrcov_loc]
    rw [hpb_eq,
      kretschmann4_pullback_eq e'.open_target hΩ_x_open
        (dev'.smooth_g e' he') (dev'.vacuum_g e' he').lorentzian
        hψ_cd hψ_maps hψ_J_unit hqm_Ω,
      hψ_qm]
    have ht12 := (hγ'_in_range r hr).1
    exact (hq'_bd r ⟨ht12.1.le, ht12.2.le⟩).2
  have hq_M_ode : ∀ r ∈ Ioo (-δ₀) t_end, ∀ ρ : Fin 4,
      deriv (deriv (fun τ => q_M τ ρ)) r +
        ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g₀ (q_M r) ρ α β *
            deriv (fun τ => q_M τ α) r * deriv (fun τ => q_M τ β) r = 0 := by
    refine (geodesic_ode_iff_under_local_isometry4 hΩ_x_open e'.open_target
      (fun α β => (hg₀_cd α β).mono (subset_univ Ω_x))
      (dev'.smooth_g e' he')
      (isLorentzianMetric4_mono hg₀_lor (subset_univ Ω_x))
      (dev'.vacuum_g e' he').lorentzian
      hψ_cd hψ_maps hψ_J_unit hψ_iso
      (hq_M_cd.of_le (by simp))
      (fun r hr => (hq_M_spec r hr).2.1)).mpr ?_
    intro r hr ρ
    have hev_fq : (fun τ => ψ (q_M τ) ρ) =ᶠ[nhds r] (fun τ => q' τ ρ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with τ hτ
      rw [(hq_M_spec τ hτ).2.2]
    have hev_dfq : ∀ μ : Fin 4,
        deriv (fun τ => ψ (q_M τ) μ) =ᶠ[nhds r] deriv (fun τ => q' τ μ) := by
      intro μ
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      have hev_s : (fun τ => ψ (q_M τ) μ) =ᶠ[nhds s] (fun τ => q' τ μ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
        rw [(hq_M_spec τ hτ).2.2]
      exact hev_s.deriv_eq
    rw [(hev_dfq ρ).deriv_eq, (hq_M_spec r hr).2.2]
    simp_rw [(hev_dfq _).self_of_nhds]
    exact hq'_ode r (hγ'_in_range r hr).1 ρ
  -- Apply Kretschmann-guarded geodesic extension in `(SpacetimePt4, dev)`!
  obtain ⟨δ_L, L, hδ_L_pos, hL_cd, hL_agree, hL_ode⟩ :=
    hext δ₀ t_end K_max hδ₀_pos ht_end_pos q_M hq_M_cd hq_M_kret hq_M_ode
  -- Compare `ι ∘ L` and `γ'` on `[0, t_end]` via `geodesic_unique_on_Icc_in_M`!
  let σ₁ : ℝ → M' := ι ∘ L
  have hcont₁ : ContinuousOn σ₁ (Icc 0 t_end) :=
    (hι.openEmbedding.continuous.comp hL_cd.continuous).continuousOn
  have hcont₂ : ContinuousOn γ' (Icc 0 t_end) :=
    hγ'_cont.mono fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, ht_end_le1]⟩
  have hgeo₁ : ∀ u ∈ Icc 0 t_end, ∀ e'' ∈ dev'.atlas.charts, σ₁ u ∈ e''.source →
      ∃ δ > 0, (∀ r ∈ Ioo (u - δ) (u + δ), σ₁ r ∈ e''.source) ∧
        ContDiffOn ℝ 2 (e'' ∘ σ₁) (Ioo (u - δ) (u + δ)) ∧
        ∀ r ∈ Ioo (u - δ) (u + δ), ∀ ρ : Fin 4,
          deriv (deriv (fun τ => e'' (σ₁ τ) ρ)) r +
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 (dev'.gChart e'') (e'' (σ₁ r)) ρ α β *
                deriv (fun τ => e'' (σ₁ τ) α) r *
                deriv (fun τ => e'' (σ₁ τ) β) r = 0 := by
    intro u hu e'' he'' hσ1_u
    have hσ1_cont : Continuous σ₁ := hι.openEmbedding.continuous.comp hL_cd.continuous
    obtain ⟨δ_raw2, hδ_raw2_pos, hball2⟩ := Metric.mem_nhds_iff.mp
      (hσ1_cont.continuousAt.eventually (e''.open_source.mem_nhds hσ1_u))
    let δ : ℝ := min (δ_L / 2) δ_raw2
    have hδ_pos : 0 < δ := lt_min (half_pos hδ_L_pos) hδ_raw2_pos
    have hsrc : ∀ r ∈ Ioo (u - δ) (u + δ), σ₁ r ∈ e''.source := fun r hr =>
      hball2 (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hle := min_le_right (δ_L / 2) δ_raw2
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    let Ω'' : Set SpacetimePt4 := ι ⁻¹' e''.source
    have hΩ''_open : IsOpen Ω'' := e''.open_source.preimage hι.openEmbedding.continuous
    let ψ'' : SpacetimePt4 → SpacetimePt4 := e'' ∘ ι
    have hdom'' : e₀.symm ⁻¹' (ι ⁻¹' e''.source) ∩ e₀.target = Ω'' := by
      ext z; simp [e₀, Ω'']
    have hψ''_fn_eq : (e'' ∘ ι ∘ e₀.symm) = ψ'' := rfl
    have hψ''_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ'' Ω'' := by
      have h1 := hι.contDiff_charts e₀ he₀ e'' he''
      rwa [hψ''_fn_eq, hdom''] at h1
    have hψ''_maps : MapsTo ψ'' Ω'' e''.target := fun z hz => e''.map_source hz
    have hψ''_unit : ∀ z ∈ Ω'', IsUnit (jacMatrix4 ψ'' z).det := by
      intro z hz
      have hor := hι.orient_charts e₀ he₀ e'' he'' z (by simpa only [hdom''] using hz)
      rw [hψ''_fn_eq] at hor
      have hdiff_z : DifferentiableAt ℝ ψ'' z :=
        (hψ''_cd.contDiffAt (hΩ''_open.mem_nhds hz)).differentiableAt (by simp)
      rw [← jacMatrix4_det_eq_linearMap_det hdiff_z] at hor
      exact isUnit_iff_ne_zero.mpr (ne_of_gt hor)
    have hψ''_iso : ∀ z ∈ Ω'', g₀ z = pullbackSym2Field4 (dev'.gChart e'') ψ'' z := by
      intro z hz; ext α β
      exact hι.isometric_charts e₀ he₀ e'' he'' z (by simpa only [hdom''] using hz) α β
    refine ⟨δ, hδ_pos, hsrc, ?_, ?_⟩
    · exact ((hψ''_cd.of_le (by simp)).comp (hL_cd.of_le (by simp)).contDiffOn
        (fun r hr => hsrc r hr))
    · exact (geodesic_ode_iff_under_local_isometry4 hΩ''_open e''.open_target
        (fun α β => (hg₀_cd α β).mono (subset_univ Ω''))
        (dev'.smooth_g e'' he'')
        (isLorentzianMetric4_mono hg₀_lor (subset_univ Ω''))
        (dev'.vacuum_g e'' he'').lorentzian
        hψ''_cd hψ''_maps hψ''_unit hψ''_iso
        (hL_cd.of_le (by simp)).contDiffOn
        (fun r hr => hsrc r hr)).mp
        (fun r hr c => hL_ode r
          ⟨by linarith [hr.1, hu.1, min_le_left (δ_L / 2) δ_raw2],
           by linarith [hr.2, hu.2, min_le_left (δ_L / 2) δ_raw2]⟩ c)
  have hgeo₂ : ∀ u ∈ Icc 0 t_end, ∀ e'' ∈ dev'.atlas.charts, γ' u ∈ e''.source →
      ∃ δ > 0, (∀ r ∈ Ioo (u - δ) (u + δ), γ' r ∈ e''.source) ∧
        ContDiffOn ℝ 2 (e'' ∘ γ') (Ioo (u - δ) (u + δ)) ∧
        ∀ r ∈ Ioo (u - δ) (u + δ), ∀ ρ : Fin 4,
          deriv (deriv (fun τ => e'' (γ' τ) ρ)) r +
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 (dev'.gChart e'') (e'' (γ' r)) ρ α β *
                deriv (fun τ => e'' (γ' τ) α) r *
                deriv (fun τ => e'' (γ' τ) β) r = 0 := by
    intro u hu e'' he'' hγ'_u
    have hu_12 : u ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hu.1], by linarith [hu.2, ht_end_le1]⟩
    have hγ'_cont_u : ContinuousAt γ' u :=
      hγ'_cont.continuousAt (Icc_mem_nhds hu_12.1 hu_12.2)
    obtain ⟨δ_raw2, hδ_raw2_pos, hball2⟩ := Metric.mem_nhds_iff.mp
      (hγ'_cont_u.eventually (e''.open_source.mem_nhds hγ'_u))
    let δ : ℝ := min (1 / 2 : ℝ) δ_raw2
    have hδ_pos : 0 < δ := lt_min (by norm_num) hδ_raw2_pos
    have hIoo_12 : ∀ r ∈ Ioo (u - δ) (u + δ), r ∈ Ioo (-1 : ℝ) 2 := fun r hr =>
      ⟨by linarith [hr.1, hu.1, min_le_left (1 / 2 : ℝ) δ_raw2],
       by linarith [hr.2, hu.2, ht_end_le1, min_le_left (1 / 2 : ℝ) δ_raw2]⟩
    have hsrc : ∀ r ∈ Ioo (u - δ) (u + δ), γ' r ∈ e''.source := fun r hr =>
      hball2 (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hle := min_le_right (1 / 2 : ℝ) δ_raw2
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    let U_ov : Set SpacetimePt4 := e'.symm ⁻¹' e''.source ∩ e'.target
    have hU_ov_open : IsOpen U_ov := by
      dsimp only [U_ov]
      rw [inter_comm]
      exact e'.continuousOn_symm.isOpen_inter_preimage e'.open_target e''.open_source
    let F_tr : SpacetimePt4 → SpacetimePt4 := e'' ∘ e'.symm
    have hF_tr_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_tr U_ov :=
      dev'.atlas.contDiff_transition e' he' e'' he''
    have hF_tr_maps : MapsTo F_tr U_ov e''.target := fun z hz => e''.map_source hz.1
    have hF_tr_unit : ∀ z ∈ U_ov, IsUnit (jacMatrix4 F_tr z).det := by
      intro z hz
      have hor := dev'.atlas.orient_transition e' he' e'' he'' z hz
      have hdiff_z : DifferentiableAt ℝ F_tr z :=
        (hF_tr_cd.contDiffAt (hU_ov_open.mem_nhds hz)).differentiableAt (by simp)
      rw [← jacMatrix4_det_eq_linearMap_det hdiff_z] at hor
      exact isUnit_iff_ne_zero.mpr (ne_of_gt hor)
    have hF_tr_iso : ∀ z ∈ U_ov,
        dev'.gChart e' z = pullbackSym2Field4 (dev'.gChart e'') F_tr z := by
      intro z hz; ext α β
      exact dev'.transform_g e' he' e'' he'' z hz α β
    have hq'_Uov : ∀ r ∈ Ioo (u - δ) (u + δ), q' r ∈ U_ov := fun r hr =>
      ⟨hsrc r hr, (hq'_bd r ⟨(hIoo_12 r hr).1.le, (hIoo_12 r hr).2.le⟩).1⟩
    refine ⟨δ, hδ_pos, hsrc, ?_, ?_⟩
    · exact (hF_tr_cd.of_le (by simp)).comp (hq'_cd.of_le (by simp)).contDiffOn hq'_Uov
    · exact (geodesic_ode_iff_under_local_isometry4 hU_ov_open e''.open_target
        (fun α β => (dev'.smooth_g e' he' α β).mono inter_subset_right)
        (dev'.smooth_g e'' he'')
        (isLorentzianMetric4_mono (dev'.vacuum_g e' he').lorentzian inter_subset_right)
        (dev'.vacuum_g e'' he'').lorentzian
        hF_tr_cd hF_tr_maps hF_tr_unit hF_tr_iso
        (hq'_cd.of_le (by simp)).contDiffOn hq'_Uov).mp
        (fun r hr c => hq'_ode r (hIoo_12 r hr) c)
  have hinit : ∀ r ∈ Icc 0 (min t_end (0 + t_end / 2)), σ₁ r = γ' r := by
    intro r hr
    have hr_half : r ∈ Icc 0 (t_end / 2) :=
      ⟨hr.1, le_trans hr.2 (by rw [zero_add]; exact min_le_right _ _)⟩
    dsimp only [σ₁, Function.comp_apply]
    rw [hL_agree r hr_half]
    exact (hq_M_spec r ⟨by linarith [hr_half.1, hδ₀_pos], by linarith [hr_half.2, ht_end_pos]⟩).1
  have hall_eq := geodesic_unique_on_Icc_in_M dev' ht_end_pos
    hcont₁ hcont₂ hgeo₁ hgeo₂ (half_pos ht_end_pos) hinit
  have hend_eq := hall_eq t_end ⟨ht_end_pos.le, le_rfl⟩
  exact ht_end_mem.2 (hend_eq ▸ mem_range_self (L t_end))

/-! ### 3. Unified Diagonal Single-Chart `VacuumDevelopment4` & ADM / Causality Helpers -/

/-- Diagonal 4D spacetime metric `diag(-a₀(q⁰)², a₁(q⁰)², a₂(q⁰)², a₃(q⁰)²)` on `ℝ^{1+3}`. -/
def diagonalTimeMetric4 (a : Fin 4 → ℝ → ℝ) : Sym2Field4 :=
  fun q => Matrix.diagonal fun μ : Fin 4 =>
    if μ = 0 then - (a 0 (q 0)) ^ 2 else (a μ (q 0)) ^ 2

lemma diagonalTimeMetric4_isLorentzian {a : Fin 4 → ℝ → ℝ}
    (ha_pos : ∀ μ : Fin 4, ∀ s : ℝ, 0 < a μ s) :
    IsLorentzianMetric4 (diagonalTimeMetric4 a) Set.univ where
  symm p _ := by
    ext α β
    dsimp [diagonalTimeMetric4]
    by_cases h : α = β <;> simp [h, eq_comm]
  det_neg p _ := by
    dsimp [diagonalTimeMetric4]
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
    have h0 : 0 < (a 0 (p 0)) ^ 2 := sq_pos_of_pos (ha_pos 0 (p 0))
    have h1 : 0 < (a 1 (p 0)) ^ 2 := sq_pos_of_pos (ha_pos 1 (p 0))
    have h2 : 0 < (a 2 (p 0)) ^ 2 := sq_pos_of_pos (ha_pos 2 (p 0))
    have h3 : 0 < (a 3 (p 0)) ^ 2 := sq_pos_of_pos (ha_pos 3 (p 0))
    nlinarith [mul_pos h0 (mul_pos h1 (mul_pos h2 h3))]
  exists_timelike p _ := by
    refine ⟨fun μ => if μ = 0 then 1 else 0, ?_⟩
    dsimp [diagonalTimeMetric4, dotProduct, Matrix.mulVec]
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    have h0 : 0 < (a 0 (p 0)) ^ 2 := sq_pos_of_pos (ha_pos 0 (p 0))
    linarith
  spatial_posDef p _ := by
    let E : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of fun μ i => if μ = spatialIdx4 i then 1 else 0
    refine ⟨E, ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hM_eq : Eᵀ * diagonalTimeMetric4 a p * E =
        Matrix.diagonal (fun i : Fin 3 => (a (spatialIdx4 i) (p 0)) ^ 2) := by
      ext i j
      dsimp [E, diagonalTimeMetric4, Matrix.mul_apply, Matrix.transpose_apply, spatialIdx4]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_four, Matrix.diagonal_apply]
    rw [hM_eq]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.isSymm_diagonal _
    · simp only [star_trivial]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      have hterm_nn : ∀ i : Fin 3,
          0 ≤ v i * ((Matrix.diagonal fun j : Fin 3 =>
            (a (spatialIdx4 j) (p 0)) ^ 2).mulVec v i) := fun i => by
        dsimp [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i]
        · simp only [Matrix.diagonal_apply_eq]
          nlinarith [sq_nonneg (v i), sq_pos_of_pos (ha_pos (spatialIdx4 i) (p 0))]
        · intro j _ hne; simp [Matrix.diagonal_apply_ne _ (Ne.symm hne)]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hterm_pos : 0 < v i₀ * ((Matrix.diagonal fun j : Fin 3 =>
          (a (spatialIdx4 j) (p 0)) ^ 2).mulVec v i₀) := by
        dsimp [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i₀]
        · simp only [Matrix.diagonal_apply_eq]
          have hv2 : 0 < (v i₀) ^ 2 := sq_pos_of_ne_zero hi₀
          have ha2 : 0 < (a (spatialIdx4 i₀) (p 0)) ^ 2 :=
            sq_pos_of_pos (ha_pos (spatialIdx4 i₀) (p 0))
          nlinarith [mul_pos ha2 hv2]
        · intro j _ hne; simp [Matrix.diagonal_apply_ne _ (Ne.symm hne)]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      exact Finset.sum_pos' (fun i _ => hterm_nn i) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩

lemma diagonalTimeMetric4_adm_props {a : Fin 4 → ℝ → ℝ}
    (ha_pos : ∀ μ : Fin 4, ∀ s : ℝ, 0 < a μ s) (q : SpacetimePt4) :
    let g4 := diagonalTimeMetric4 a
    (admSpatialBlock4 g4 q =
      Matrix.diagonal (fun i : Fin 3 => (a (spatialIdx4 i) (q 0)) ^ 2)) ∧
    (admSpatialBlock4 g4 q).PosDef ∧
    admShiftVec4 g4 q = 0 ∧
    admLapseSq4 g4 q = (a 0 (q 0)) ^ 2 ∧
    admLapse4 g4 q = a 0 (q 0) ∧
    (∀ μ : Fin 4, admObserverVec4 g4 q μ = if μ = 0 then (a 0 (q 0))⁻¹ else 0) := by
  intro g4
  have hblk : admSpatialBlock4 g4 q =
      Matrix.diagonal (fun i : Fin 3 => (a (spatialIdx4 i) (q 0)) ^ 2) := by
    ext i j
    dsimp [admSpatialBlock4, g4, diagonalTimeMetric4, spatialIdx4]
    fin_cases i <;> fin_cases j <;> simp
  have hpos : (admSpatialBlock4 g4 q).PosDef := by
    rw [hblk, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.isSymm_diagonal _
    · simp only [star_trivial]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · dsimp [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i]
        · simp only [Matrix.diagonal_apply_eq]
          nlinarith [sq_nonneg (v i), sq_pos_of_pos (ha_pos (spatialIdx4 i) (q 0))]
        · intro j _ hne; simp [Matrix.diagonal_apply_ne _ (Ne.symm hne)]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · dsimp [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i₀]
        · simp only [Matrix.diagonal_apply_eq]
          nlinarith [mul_pos (sq_pos_of_pos (ha_pos (spatialIdx4 i₀) (q 0))) (sq_pos_of_ne_zero hi₀)]
        · intro j _ hne; simp [Matrix.diagonal_apply_ne _ (Ne.symm hne)]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
  have hts0 : admTimeSpaceVec4 g4 q = 0 := by
    ext i
    dsimp [admTimeSpaceVec4, g4, diagonalTimeMetric4, spatialIdx4]
    fin_cases i <;> simp
  have hshift : admShiftVec4 g4 q = 0 := by
    apply PiLp.ext; intro i
    change ((admSpatialBlock4 g4 q)⁻¹.mulVec (admTimeSpaceVec4 g4 q)) i = 0
    rw [hts0, Matrix.mulVec_zero]; rfl
  have hlsq : admLapseSq4 g4 q = (a 0 (q 0)) ^ 2 := by
    unfold admLapseSq4
    have hv0 : (fun i => admShiftVec4 g4 q i) = (0 : Fin 3 → ℝ) := by
      funext i; rw [hshift]; rfl
    rw [hv0, Matrix.mulVec_zero, dotProduct_zero, zero_sub]
    dsimp [g4, diagonalTimeMetric4]
    simp
  have hlap : admLapse4 g4 q = a 0 (q 0) := by
    unfold admLapse4
    rw [hlsq, Real.sqrt_sq (ha_pos 0 (q 0)).le]
  refine ⟨hblk, hpos, hshift, hlsq, hlap, fun μ => ?_⟩
  unfold admObserverVec4
  by_cases hμ : μ = 0
  · subst hμ; simp [hlap]
  · simp [hμ, hshift]

/-- Canonical single-chart smooth globally hyperbolic 4D Einstein vacuum development on
`SpacetimePt4` for any diagonal metric `diag(-a₀(s)², a₁(s)², a₂(s)², a₃(s)²)` solving
`SatisfiesEinsteinVacuum4` on `Set.univ` whose coordinate light speeds `a₀(s) / a_i(s)` are
uniformly bounded on every half-line `(-∞, S_hi]`. -/
def mkDiagonalSingleChartDevelopment4 (a : Fin 4 → ℝ → ℝ)
    (ha_cd : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (a μ))
    (ha_pos : ∀ μ : Fin 4, ∀ s : ℝ, 0 < a μ s)
    (hvac : SatisfiesEinsteinVacuum4 (diagonalTimeMetric4 a) Set.univ)
    (hspeed : ∀ S_hi : ℝ, ∃ C_hi : ℝ, 0 < C_hi ∧
      ∀ s ≤ S_hi, ∀ i : Fin 3, a 0 s ≤ C_hi * a (spatialIdx4 i) s) :
    VacuumDevelopment4 SpacetimePt4 where
  atlas := singleChartAtlas4
  gChart _ := diagonalTimeMetric4 a
  timeVec _ _ μ := (basisE4 0) μ
  cauchySlice := {q : SpacetimePt4 | q 0 = 0}
  smooth_g := by
    rintro _ rfl α β
    by_cases hαβ : α = β
    · subst hαβ
      by_cases h0 : α = 0
      · subst h0
        have heq : (fun x : SpacetimePt4 => diagonalTimeMetric4 a x 0 0) =
            fun x => - ((a 0 (x 0)) ^ 2) := by
          funext x; simp [diagonalTimeMetric4]
        rw [heq]
        exact (((ha_cd 0).comp (coordCLM4 0).contDiff).pow 2).neg.contDiffOn
      · have heq : (fun x : SpacetimePt4 => diagonalTimeMetric4 a x α α) =
            fun x => (a α (x 0)) ^ 2 := by
          funext x; simp [diagonalTimeMetric4, h0]
        rw [heq]
        exact (((ha_cd α).comp (coordCLM4 0).contDiff).pow 2).contDiffOn
    · have heq : (fun x : SpacetimePt4 => diagonalTimeMetric4 a x α β) = fun _ => 0 := by
        funext x; simp [diagonalTimeMetric4, Matrix.diagonal_apply_ne _ hαβ]
      rw [heq]; exact contDiffOn_const
  vacuum_g := by
    rintro _ rfl; exact hvac
  transform_g := by
    rintro _ rfl _ rfl x _ α β
    change diagonalTimeMetric4 a x α β =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        diagonalTimeMetric4 a x μ ν *
          pderivE4 α (fun y : SpacetimePt4 => y μ) x *
          pderivE4 β (fun y : SpacetimePt4 => y ν) x
    simp_rw [pderivE4_coord_self]
    rw [Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single β]
      · simp
      · intro ν _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ β)).elim
    · intro μ _ hne; exact Finset.sum_eq_zero fun ν _ => by simp [hne]
    · intro h; exact (h (Finset.mem_univ α)).elim
  smooth_timeVec := by
    rintro _ rfl μ; exact contDiffOn_const
  timelike_timeVec := by
    rintro _ rfl x _
    dsimp [diagonalTimeMetric4, dotProduct, Matrix.mulVec]
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply, basisE4_apply, ↓reduceIte,
      Fin.isValue, Fin.reduceEq]
    have h0 : 0 < (a 0 (x 0)) ^ 2 := sq_pos_of_pos (ha_pos 0 (x 0))
    linarith
  transform_timeVec := by
    rintro _ rfl _ rfl x _ μ
    change (basisE4 0) μ =
      ∑ α : Fin 4, pderivE4 α (fun y : SpacetimePt4 => y μ) x * (basisE4 0) α
    simp_rw [pderivE4_coord_self]
    rw [Finset.sum_eq_single μ]
    · simp
    · intro α _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ μ)).elim
  spacelike_cauchySlice := by
    intro p _
    refine ⟨OpenPartialHomeomorph.refl SpacetimePt4,
      isCompatibleOrientedChart4_of_mem_atlas singleChartAtlas4 rfl,
      trivial, by ext x; simp, fun x _ _ => ?_⟩
    change (admSpatialBlock4
      (pullbackMetricAtlas4 singleChartAtlas4 (fun _ => diagonalTimeMetric4 a) id) x).PosDef
    rw [singleChartAtlas4_pullbackMetric_refl]
    exact (diagonalTimeMetric4_adm_props ha_pos x).2.1
  cauchy_property := by
    intro γ hγ
    let e₀ := OpenPartialHomeomorph.refl SpacetimePt4
    have he₀ : e₀ ∈ singleChartAtlas4.charts := rfl
    have hae := hγ.ae_future_causal e₀ he₀
    -- Pointwise a.e. consequences: `0 < deriv (γ · 0) r` and spatial velocity bound.
    have hae_props : ∀ᵐ r : ℝ ∂volume,
        0 < deriv (fun τ => γ τ 0) r ∧
        ∀ i : Fin 3,
          a (spatialIdx4 i) (γ r 0) * |deriv (fun τ => γ τ (spatialIdx4 i)) r| ≤
            a 0 (γ r 0) * deriv (fun τ => γ τ 0) r := by
      filter_upwards [hae] with r hr
      obtain ⟨hcas, hfut⟩ := hr trivial
      let v : Fin 4 → ℝ := fun μ => deriv (fun τ => γ τ μ) r
      have hfut_eval : dotProduct v ((diagonalTimeMetric4 a (γ r)).mulVec
          (fun μ => (basisE4 0) μ)) = - (a 0 (γ r 0)) ^ 2 * v 0 := by
        dsimp [diagonalTimeMetric4, dotProduct, Matrix.mulVec]
        simp only [Fin.sum_univ_four, Matrix.diagonal_apply, basisE4_apply, ↓reduceIte,
          Fin.isValue, Fin.reduceEq]
        ring
      change dotProduct v ((diagonalTimeMetric4 a (γ r)).mulVec (fun μ => (basisE4 0) μ)) < 0 at hfut
      rw [hfut_eval] at hfut
      have hv0_pos : 0 < v 0 := by
        have ha2 : 0 < (a 0 (γ r 0)) ^ 2 := sq_pos_of_pos (ha_pos 0 (γ r 0))
        nlinarith
      refine ⟨hv0_pos, fun i => ?_⟩
      change dotProduct v ((diagonalTimeMetric4 a (γ r)).mulVec v) ≤ 0 at hcas
      have hcas_eval : dotProduct v ((diagonalTimeMetric4 a (γ r)).mulVec v) =
          - (a 0 (γ r 0) * v 0) ^ 2 +
            ∑ j : Fin 3, (a (spatialIdx4 j) (γ r 0) * v (spatialIdx4 j)) ^ 2 := by
        have hi0 : spatialIdx4 0 = 1 := rfl
        have hi1 : spatialIdx4 1 = 2 := rfl
        have hi2 : spatialIdx4 2 = 3 := rfl
        dsimp [diagonalTimeMetric4, dotProduct, Matrix.mulVec]
        simp only [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.diagonal_apply, ↓reduceIte,
          Fin.isValue, Fin.reduceEq, hi0, hi1, hi2]
        ring
      rw [hcas_eval] at hcas
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin 3 => (a (spatialIdx4 j) (γ r 0) * v (spatialIdx4 j)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq_le : (a (spatialIdx4 i) (γ r 0) * |v (spatialIdx4 i)|) ^ 2 ≤
          (a 0 (γ r 0) * v 0) ^ 2 := by
        have h1 : (a (spatialIdx4 i) (γ r 0) * |v (spatialIdx4 i)|) ^ 2 =
            (a (spatialIdx4 i) (γ r 0) * v (spatialIdx4 i)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]
        linarith
      exact (abs_le_of_sq_le_sq' hsq_le
        (mul_nonneg (ha_pos 0 (γ r 0)).le hv0_pos.le)).2
    -- Strict monotonicity of `r ↦ γ r 0`.
    have hstrict : StrictMono (fun r => γ r 0) := by
      intro s₁ s₂ hs₁₂
      obtain ⟨K, hlip⟩ := hγ.locally_lipschitz e₀ he₀ s₁ s₂ hs₁₂.le (mapsTo_univ _ _)
      have hlip' : LipschitzOnWith K γ (Icc s₁ s₂) := hlip
      obtain ⟨_, hftc⟩ := lipschitzOnWith_spacetimePt4_ftc hs₁₂.le hlip'
      obtain ⟨hint0, hsub0⟩ := hftc 0
      have hae_nn : ∀ᵐ r ∂volume.restrict (Ioc s₁ s₂),
          0 ≤ deriv (fun τ => γ τ 0) r :=
        ae_restrict_of_ae (hae_props.mono fun r hr => hr.1.le)
      have hint_nn : 0 ≤ ∫ r in s₁..s₂, deriv (fun τ => γ τ 0) r := by
        rw [intervalIntegral.integral_of_le hs₁₂.le]
        exact MeasureTheory.integral_nonneg_of_ae hae_nn
      have hle0 : γ s₁ 0 ≤ γ s₂ 0 := by linarith
      refine lt_of_le_of_ne hle0 fun heq => ?_
      dsimp only at heq
      have hint_zero : (∫ r, deriv (fun τ => γ τ 0) r ∂volume.restrict (Ioc s₁ s₂)) = 0 := by
        rw [← intervalIntegral.integral_of_le hs₁₂.le, hsub0, heq, sub_self]
      have hae_zero : (deriv fun τ => γ τ 0) =ᵐ[volume.restrict (Ioc s₁ s₂)] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hae_nn
          (hint0.1)).mp hint_zero
      have hae_false : ∀ᵐ r ∂volume.restrict (Ioc s₁ s₂), False := by
        filter_upwards [hae_zero, ae_restrict_of_ae hae_props] with r hr0 hrp
        exact (ne_of_gt hrp.1) hr0
      have hvol0 : volume (Ioc s₁ s₂) = 0 := by
        have h1 := ae_iff.mp hae_false
        simpa [Measure.restrict_apply_univ] using h1
      rw [Real.volume_Ioc] at hvol0
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (s₂ - s₁) :=
        ENNReal.ofReal_pos.mpr (sub_pos.mpr hs₁₂)
      exact hpos.ne' hvol0
    -- Helper bounding spatial coordinate differences when `γ · 0 ≤ S_hi` on `[s₁, s₂]`.
    have hspatial_lip : ∀ {S_hi C_hi : ℝ}, 0 < C_hi →
        (∀ s ≤ S_hi, ∀ i : Fin 3, a 0 s ≤ C_hi * a (spatialIdx4 i) s) →
        ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → (∀ r ∈ Icc s₁ s₂, γ r 0 ≤ S_hi) →
        ∀ i : Fin 3,
          |γ s₂ (spatialIdx4 i) - γ s₁ (spatialIdx4 i)| ≤ C_hi * (γ s₂ 0 - γ s₁ 0) := by
      intro S_hi C_hi hC_pos hC_bd s₁ s₂ hs₁₂ hle_S i
      obtain ⟨K, hlip⟩ := hγ.locally_lipschitz e₀ he₀ s₁ s₂ hs₁₂ (mapsTo_univ _ _)
      have hlip' : LipschitzOnWith K γ (Icc s₁ s₂) := hlip
      obtain ⟨_, hftc⟩ := lipschitzOnWith_spacetimePt4_ftc hs₁₂ hlip'
      obtain ⟨hint0, hsub0⟩ := hftc 0
      obtain ⟨hint_i, hsub_i⟩ := hftc (spatialIdx4 i)
      rw [← hsub_i, ← hsub0, intervalIntegral.integral_of_le hs₁₂,
        intervalIntegral.integral_of_le hs₁₂, ← MeasureTheory.integral_const_mul,
        ← Real.norm_eq_abs]
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      refine MeasureTheory.integral_mono_ae hint_i.1.norm (hint0.1.const_mul C_hi) ?_
      filter_upwards [ae_restrict_of_ae hae_props, ae_restrict_mem measurableSet_Ioc]
        with r hr hr_mem
      rw [Real.norm_eq_abs]
      have hrs : γ r 0 ≤ S_hi := hle_S r ⟨hr_mem.1.le, hr_mem.2⟩
      have ha_pos_i : 0 < a (spatialIdx4 i) (γ r 0) := ha_pos (spatialIdx4 i) (γ r 0)
      have h1 := hr.2 i
      have h2 := mul_le_mul_of_nonneg_right (hC_bd (γ r 0) hrs i) hr.1.le
      nlinarith
    -- `γ · 0` is unbounded above (otherwise `γ` converges at `atTop`).
    have hunb_top : ∃ r_hi : ℝ, 0 < γ r_hi 0 := by
      by_contra hbdd
      push Not at hbdd
      have h0_le : ∀ r : ℝ, γ r 0 ≤ 0 := hbdd
      obtain ⟨C_hi, hC_pos, hC_bd⟩ := hspeed 0
      have htend0 : Tendsto (fun r => γ r 0) atTop (nhds (⨆ r : ℝ, γ r 0)) :=
        tendsto_atTop_ciSup hstrict.monotone ⟨0, by rintro _ ⟨r, rfl⟩; exact h0_le r⟩
      let L0 := ⨆ r : ℝ, γ r 0
      have htend_i : ∀ i : Fin 3, ∃ Li : ℝ,
          Tendsto (fun r => γ r (spatialIdx4 i)) atTop (nhds Li) := by
        intro i
        have hcau : Cauchy (Filter.map (fun r => γ r (spatialIdx4 i)) atTop) := by
          rw [Metric.cauchy_iff]
          refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
          have hε' : 0 < ε / (2 * (C_hi + 1)) := by positivity
          have hev := (Metric.tendsto_nhds.mp htend0) (ε / (2 * (C_hi + 1))) hε'
          refine ⟨(fun r => γ r (spatialIdx4 i)) '' {r : ℝ | dist (γ r 0) L0 < ε / (2 * (C_hi + 1))},
            Filter.image_mem_map hev, ?_⟩
          rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
          have hd_le : |γ r₁ (spatialIdx4 i) - γ r₂ (spatialIdx4 i)| ≤
              C_hi * |γ r₁ 0 - γ r₂ 0| := by
            rcases le_total r₁ r₂ with h12 | h21
            · rw [abs_sub_comm, abs_sub_comm (γ r₁ 0),
                abs_of_nonneg (sub_nonneg.mpr (hstrict.monotone h12))]
              exact hspatial_lip hC_pos hC_bd h12 (fun r _ => h0_le r) i
            · rw [abs_of_nonneg (sub_nonneg.mpr (hstrict.monotone h21))]
              exact hspatial_lip hC_pos hC_bd h21 (fun r _ => h0_le r) i
          change dist (γ r₁ 0) L0 < ε / (2 * (C_hi + 1)) at hr₁
          change dist (γ r₂ 0) L0 < ε / (2 * (C_hi + 1)) at hr₂
          dsimp only
          rw [Real.dist_eq] at hr₁ hr₂ ⊢
          have htri : |γ r₁ 0 - γ r₂ 0| < 2 * (ε / (2 * (C_hi + 1))) := by
            have h1 := abs_add_le (γ r₁ 0 - L0) (L0 - γ r₂ 0)
            rw [abs_sub_comm L0] at h1
            have h2 : (γ r₁ 0 - L0) + (L0 - γ r₂ 0) = γ r₁ 0 - γ r₂ 0 := by ring1
            rw [h2] at h1
            linarith
          have hmul_lt : C_hi * |γ r₁ 0 - γ r₂ 0| < ε := by
            calc C_hi * |γ r₁ 0 - γ r₂ 0|
                ≤ C_hi * (2 * (ε / (2 * (C_hi + 1)))) :=
                  mul_le_mul_of_nonneg_left htri.le hC_pos.le
              _ = (C_hi / (C_hi + 1)) * ε := by
                  have hne : C_hi + 1 ≠ 0 := by linarith
                  field_simp [hne]
              _ < 1 * ε := by
                  refine mul_lt_mul_of_pos_right ?_ hε
                  rw [div_lt_one (by linarith)]
                  linarith
              _ = ε := one_mul ε
          exact lt_of_le_of_lt hd_le hmul_lt
        exact CompleteSpace.complete hcau
      choose L_sp hL_sp using htend_i
      let q_lim : SpacetimePt4 := mkSpacetimePt4 L0
        ((WithLp.equiv 2 (Fin 3 → ℝ)).symm L_sp)
      have htend_all : Tendsto γ atTop (nhds q_lim) := by
        have hsum_γ : γ = fun r => ∑ μ : Fin 4, (γ r μ) • basisE4 μ := by
          funext r; exact spacetimePt4_eq_sum_basisE4 (γ r)
        have hsum_lim : q_lim = ∑ μ : Fin 4, (q_lim μ) • basisE4 μ :=
          spacetimePt4_eq_sum_basisE4 q_lim
        rw [hsum_γ, hsum_lim]
        refine tendsto_finsetSum _ fun μ _ => ?_
        refine Tendsto.smul_const ?_ (basisE4 μ)
        fin_cases μ
        · simpa [q_lim, mkSpacetimePt4] using htend0
        · simpa [q_lim, mkSpacetimePt4, spatialIdx4] using hL_sp 0
        · simpa [q_lim, mkSpacetimePt4, spatialIdx4] using hL_sp 1
        · simpa [q_lim, mkSpacetimePt4, spatialIdx4] using hL_sp 2
      exact hγ.future_inextendible ⟨q_lim, htend_all⟩
    -- `γ · 0` is unbounded below (otherwise `γ` converges at `atBot`).
    have hunb_bot : ∃ r_lo : ℝ, γ r_lo 0 < 0 := by
      by_contra hbdd
      push Not at hbdd
      have h0_ge : ∀ r : ℝ, 0 ≤ γ r 0 := hbdd
      let S_hi := γ 0 0
      obtain ⟨C_hi, hC_pos, hC_bd⟩ := hspeed S_hi
      have htend0 : Tendsto (fun r => γ r 0) atBot (nhds (⨅ r : ℝ, γ r 0)) :=
        tendsto_atBot_ciInf hstrict.monotone ⟨0, by rintro _ ⟨r, rfl⟩; exact h0_ge r⟩
      let L0 := ⨅ r : ℝ, γ r 0
      have htend_i : ∀ i : Fin 3, ∃ Li : ℝ,
          Tendsto (fun r => γ r (spatialIdx4 i)) atBot (nhds Li) := by
        intro i
        have hcau : Cauchy (Filter.map (fun r => γ r (spatialIdx4 i)) atBot) := by
          rw [Metric.cauchy_iff]
          refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
          have hε' : 0 < ε / (2 * (C_hi + 1)) := by positivity
          have hev1 := (Metric.tendsto_nhds.mp htend0) (ε / (2 * (C_hi + 1))) hε'
          have hev2 : {r : ℝ | r ≤ 0} ∈ (atBot : Filter ℝ) := eventually_le_atBot 0
          have hev := Filter.inter_mem hev1 hev2
          refine ⟨(fun r => γ r (spatialIdx4 i)) ''
            ({r : ℝ | dist (γ r 0) L0 < ε / (2 * (C_hi + 1))} ∩ {r : ℝ | r ≤ 0}),
            Filter.image_mem_map hev, ?_⟩
          rintro _ ⟨r₁, ⟨hr₁, hr₁_0⟩, rfl⟩ _ ⟨r₂, ⟨hr₂, hr₂_0⟩, rfl⟩
          have hd_le : |γ r₁ (spatialIdx4 i) - γ r₂ (spatialIdx4 i)| ≤
              C_hi * |γ r₁ 0 - γ r₂ 0| := by
            rcases le_total r₁ r₂ with h12 | h21
            · rw [abs_sub_comm, abs_sub_comm (γ r₁ 0),
                abs_of_nonneg (sub_nonneg.mpr (hstrict.monotone h12))]
              exact hspatial_lip hC_pos hC_bd h12
                (fun r hr => hstrict.monotone (le_trans hr.2 hr₂_0)) i
            · rw [abs_of_nonneg (sub_nonneg.mpr (hstrict.monotone h21))]
              exact hspatial_lip hC_pos hC_bd h21
                (fun r hr => hstrict.monotone (le_trans hr.2 hr₁_0)) i
          change dist (γ r₁ 0) L0 < ε / (2 * (C_hi + 1)) at hr₁
          change dist (γ r₂ 0) L0 < ε / (2 * (C_hi + 1)) at hr₂
          dsimp only
          rw [Real.dist_eq] at hr₁ hr₂ ⊢
          have htri : |γ r₁ 0 - γ r₂ 0| < 2 * (ε / (2 * (C_hi + 1))) := by
            have h1 := abs_add_le (γ r₁ 0 - L0) (L0 - γ r₂ 0)
            rw [abs_sub_comm L0] at h1
            have h2 : (γ r₁ 0 - L0) + (L0 - γ r₂ 0) = γ r₁ 0 - γ r₂ 0 := by ring1
            rw [h2] at h1
            linarith
          have hmul_lt : C_hi * |γ r₁ 0 - γ r₂ 0| < ε := by
            calc C_hi * |γ r₁ 0 - γ r₂ 0|
                ≤ C_hi * (2 * (ε / (2 * (C_hi + 1)))) :=
                  mul_le_mul_of_nonneg_left htri.le hC_pos.le
              _ = (C_hi / (C_hi + 1)) * ε := by
                  have hne : C_hi + 1 ≠ 0 := by linarith
                  field_simp [hne]
              _ < 1 * ε := by
                  refine mul_lt_mul_of_pos_right ?_ hε
                  rw [div_lt_one (by linarith)]
                  linarith
              _ = ε := one_mul ε
          exact lt_of_le_of_lt hd_le hmul_lt
        exact CompleteSpace.complete hcau
      choose L_sp hL_sp using htend_i
      let q_lim : SpacetimePt4 := mkSpacetimePt4 L0
        ((WithLp.equiv 2 (Fin 3 → ℝ)).symm L_sp)
      have htend_all : Tendsto γ atBot (nhds q_lim) := by
        have hsum_γ : γ = fun r => ∑ μ : Fin 4, (γ r μ) • basisE4 μ := by
          funext r; exact spacetimePt4_eq_sum_basisE4 (γ r)
        have hsum_lim : q_lim = ∑ μ : Fin 4, (q_lim μ) • basisE4 μ :=
          spacetimePt4_eq_sum_basisE4 q_lim
        rw [hsum_γ, hsum_lim]
        refine tendsto_finsetSum _ fun μ _ => ?_
        refine Tendsto.smul_const ?_ (basisE4 μ)
        fin_cases μ
        · simpa [q_lim, mkSpacetimePt4] using htend0
        · simpa [q_lim, mkSpacetimePt4, spatialIdx4] using hL_sp 0
        · simpa [q_lim, mkSpacetimePt4, spatialIdx4] using hL_sp 1
        · simpa [q_lim, mkSpacetimePt4, spatialIdx4] using hL_sp 2
      exact hγ.past_inextendible ⟨q_lim, htend_all⟩
    obtain ⟨r_lo, hr_lo⟩ := hunb_bot
    obtain ⟨r_hi, hr_hi⟩ := hunb_top
    have hlo_lt_hi : r_lo < r_hi := by
      by_contra hge; push Not at hge
      have := hstrict.monotone hge
      linarith
    have h0_mem : (0 : ℝ) ∈ Icc (γ r_lo 0) (γ r_hi 0) := ⟨hr_lo.le, hr_hi.le⟩
    obtain ⟨r₀, _, hr₀_eq⟩ := intermediate_value_Icc hlo_lt_hi.le
      ((coordCLM4 0).continuous.comp hγ.continuous_γ).continuousOn h0_mem
    have hr₀_0 : γ r₀ 0 = 0 := by simpa [coordCLM4] using hr₀_eq
    exact ⟨r₀, hr₀_0, fun r₁ hr₁ => hstrict.injective (by
      have hr₁_0 : γ r₁ 0 = 0 := hr₁
      exact hr₁_0.trans hr₀_0.symm)⟩

/-- Every subset of a constant-time hypersurface `{q | q 0 = s₀}` is acausal in
`mkDiagonalSingleChartDevelopment4`. -/
lemma diagonalSingleChart_slice_isAcausal
    {a : Fin 4 → ℝ → ℝ}
    (ha_cd : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (a μ))
    (ha_pos : ∀ μ : Fin 4, ∀ s : ℝ, 0 < a μ s)
    (hvac : SatisfiesEinsteinVacuum4 (diagonalTimeMetric4 a) Set.univ)
    (hspeed : ∀ S_hi : ℝ, ∃ C_hi : ℝ, 0 < C_hi ∧
      ∀ s ≤ S_hi, ∀ i : Fin 3, a 0 s ≤ C_hi * a (spatialIdx4 i) s)
    {s₀ : ℝ} {B : Set SpacetimePt4} (hB : ∀ q ∈ B, q 0 = s₀) :
    IsAcausalSet4 (mkDiagonalSingleChartDevelopment4 a ha_cd ha_pos hvac hspeed) B := by
  intro p hp q hq ⟨r₁, r₂, γ, hr₁₂, hseg, hγ1, hγ2⟩
  let e₀ := OpenPartialHomeomorph.refl SpacetimePt4
  obtain ⟨K, hlip⟩ := hseg.locally_lipschitz e₀ rfl r₁ r₂ le_rfl hr₁₂.le le_rfl (mapsTo_univ _ _)
  have hlip' : LipschitzOnWith K γ (Icc r₁ r₂) := hlip
  obtain ⟨_, hftc⟩ := lipschitzOnWith_spacetimePt4_ftc hr₁₂.le hlip'
  obtain ⟨hint0, hsub0⟩ := hftc 0
  have hae := hseg.ae_future_causal e₀ rfl
  have hae_pos : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo r₁ r₂ → 0 < deriv (fun τ => γ τ 0) r := by
    filter_upwards [hae] with r hr hr_ioo
    have hfut := (hr hr_ioo trivial).2
    have hfut_eval :
        dotProduct (fun μ => deriv (fun τ => γ τ μ) r)
          ((diagonalTimeMetric4 a (γ r)).mulVec (fun μ => (basisE4 0) μ)) =
        - (a 0 (γ r 0)) ^ 2 * deriv (fun τ => γ τ 0) r := by
      dsimp [diagonalTimeMetric4, dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_four, Matrix.diagonal_apply, basisE4_apply, ↓reduceIte,
        Fin.isValue, Fin.reduceEq]
      ring
    change dotProduct (fun μ => deriv (fun τ => γ τ μ) r)
      ((diagonalTimeMetric4 a (γ r)).mulVec (fun μ => (basisE4 0) μ)) < 0 at hfut
    rw [hfut_eval] at hfut
    nlinarith [sq_pos_of_pos (ha_pos 0 (γ r 0))]
  have hae_ioc : ∀ᵐ r ∂volume.restrict (Ioc r₁ r₂), 0 < deriv (fun τ => γ τ 0) r := by
    have h_ioo_eq : (Ioo r₁ r₂ : Set ℝ) =ᵐ[volume] Ioc r₁ r₂ := Ioo_ae_eq_Ioc
    have hae_ioo : ∀ᵐ r ∂volume.restrict (Ioo r₁ r₂), 0 < deriv (fun τ => γ τ 0) r :=
      (ae_restrict_iff' measurableSet_Ioo).mpr hae_pos
    rwa [Measure.restrict_congr_set h_ioo_eq] at hae_ioo
  have hint_zero : (∫ r, deriv (fun τ => γ τ 0) r ∂volume.restrict (Ioc r₁ r₂)) = 0 := by
    rw [← intervalIntegral.integral_of_le hr₁₂.le, hsub0, hγ1, hγ2, hB p hp, hB q hq, sub_self]
  have hae_zero : (deriv fun τ => γ τ 0) =ᵐ[volume.restrict (Ioc r₁ r₂)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (hae_ioc.mono fun _ h => h.le) hint0.1).mp
      hint_zero
  have hae_false : ∀ᵐ r ∂volume.restrict (Ioc r₁ r₂), False := by
    filter_upwards [hae_zero, hae_ioc] with r h0 hp0 using (ne_of_gt hp0) h0
  have hvol0 : volume (Ioc r₁ r₂) = 0 := by
    have h1 := ae_iff.mp hae_false
    simpa [Measure.restrict_apply_univ] using h1
  rw [Real.volume_Ioc] at hvol0
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr₁₂)).ne' hvol0

/-- Every point `q` with `0 < q 0` lies in the causal future `J⁺({z | z 0 = 0})` of the Cauchy
hypersurface in `mkDiagonalSingleChartDevelopment4` (via the vertical timelike segment
`r ↦ mkSpacetimePt4 r (spatialPart4 q)` on `[0, q 0]`). -/
lemma diagonalSingleChart_inCausalFuture_of_pos
    {a : Fin 4 → ℝ → ℝ}
    (ha_cd : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (a μ))
    (ha_pos : ∀ μ : Fin 4, ∀ s : ℝ, 0 < a μ s)
    (hvac : SatisfiesEinsteinVacuum4 (diagonalTimeMetric4 a) Set.univ)
    (hspeed : ∀ S_hi : ℝ, ∃ C_hi : ℝ, 0 < C_hi ∧
      ∀ s ≤ S_hi, ∀ i : Fin 3, a 0 s ≤ C_hi * a (spatialIdx4 i) s)
    {q : SpacetimePt4} (hq : 0 < q 0) :
    let dev := mkDiagonalSingleChartDevelopment4 a ha_cd ha_pos hvac hspeed
    inCausalFutureOfSet4 dev dev.cauchySlice q := by
  intro dev
  refine Or.inr ⟨mkSpacetimePt4 0 (spatialPart4 q), by simp [dev, mkDiagonalSingleChartDevelopment4], ?_⟩
  let γ : ℝ → SpacetimePt4 := fun r => mkSpacetimePt4 r (spatialPart4 q)
  have hγ_eq : γ = fun r => r • basisE4 0 + ∑ i : Fin 3, (spatialPart4 q i) • basisE4 (spatialIdx4 i) := by
    funext r; apply PiLp.ext; intro μ
    rw [PiLp.add_apply, PiLp.smul_apply, piLp_sum_apply]
    fin_cases μ <;> simp [γ, mkSpacetimePt4, spatialPart4, spatialIdx4, basisE4_apply, Fin.sum_univ_three]
  have hγ_lip : LipschitzOnWith 1 γ (Icc 0 (q 0)) := by
    refine LipschitzWith.lipschitzOnWith (lipschitzWith_iff_dist_le_mul.mpr fun r₁ r₂ => ?_)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
    have hsub : γ r₁ - γ r₂ = (r₁ - r₂) • basisE4 0 := by
      rw [hγ_eq]; dsimp only; rw [add_sub_add_right_eq_sub, ← sub_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have hb1 : ‖basisE4 0‖ ≤ 1 := by
      have hsq : ‖basisE4 0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [basisE4_apply]
      nlinarith [norm_nonneg (basisE4 0)]
    exact mul_le_of_le_one_right (abs_nonneg _) hb1
  refine ⟨0, q 0, γ, hq, ?_, rfl, ?_⟩
  · refine {
      le_ab := hq.le
      continuousOn := hγ_lip.continuousOn
      locally_lipschitz := by
        rintro _ rfl s₁ s₂ hs₁ _ hs₂ _
        exact ⟨1, hγ_lip.mono fun r hr => ⟨le_trans hs₁ hr.1, le_trans hr.2 hs₂⟩⟩
      ae_future_causal := by
        rintro _ rfl
        refine Eventually.of_forall fun s _ _ => ?_
        have hd0 : deriv (fun r => γ r 0) s = 1 := by
          have heq0 : (fun r => γ r 0) = fun r => r := by funext r; simp [γ, mkSpacetimePt4]
          rw [heq0, deriv_id'']
        have hdi : ∀ i : Fin 3, deriv (fun r => γ r (spatialIdx4 i)) s = 0 := fun i => by
          have heqi : (fun r => γ r (spatialIdx4 i)) = fun _ => spatialPart4 q i := by
            funext r; fin_cases i <;> simp [γ, mkSpacetimePt4, spatialIdx4]
          rw [heqi, deriv_const]
        have ha2 : 0 < (a 0 (γ s 0)) ^ 2 := sq_pos_of_pos (ha_pos 0 (γ s 0))
        have h1 : deriv (fun r => γ r 1) s = 0 := hdi 0
        have h2 : deriv (fun r => γ r 2) s = 0 := hdi 1
        have h3 : deriv (fun r => γ r 3) s = 0 := hdi 2
        constructor
        · dsimp [dev, mkDiagonalSingleChartDevelopment4, diagonalTimeMetric4, dotProduct, Matrix.mulVec]
          simp only [OpenPartialHomeomorph.refl_apply, id_eq, Fin.sum_univ_four,
            Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, hd0, h1, h2, h3,
            zero_mul, add_zero, one_mul]
          linarith
        · dsimp [dev, mkDiagonalSingleChartDevelopment4, diagonalTimeMetric4, dotProduct, Matrix.mulVec]
          simp only [OpenPartialHomeomorph.refl_apply, id_eq, Fin.sum_univ_four,
            Matrix.diagonal_apply, basisE4_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, hd0, h1,
            h2, h3, zero_mul, add_zero, one_mul, mul_one]
          linarith
    }
  · apply PiLp.ext; intro μ
    fin_cases μ <;> rfl

/-! ### 4. Non-Vacuity Witness I: Complete 4D Minkowski Space -/

/-- Minkowski scale profile `a_μ(s) ≡ 1`. -/
def minkowskiScale4 : Fin 4 → ℝ → ℝ := fun _ _ => 1

private lemma diagonalTimeMetric4_minkowskiScale4 :
    diagonalTimeMetric4 minkowskiScale4 = minkowskiMetric4 := by
  funext q; ext α β
  dsimp [diagonalTimeMetric4, minkowskiScale4, minkowskiMetric4]
  by_cases h : α = β
  · subst h; by_cases h0 : α = 0 <;> simp [h0]
  · simp [Matrix.diagonal_apply_ne _ h]

lemma christoffel4_minkowskiMetric4 (p : SpacetimePt4) (ρ α β : Fin 4) :
    christoffel4 minkowskiMetric4 p ρ α β = 0 := by
  unfold christoffel4
  have hpd : ∀ γ κ σ : Fin 4, pderivE4 γ (fun q => minkowskiMetric4 q κ σ) p = 0 :=
    fun γ κ σ => by dsimp [pderivE4, minkowskiMetric4]; simp
  simp [hpd]

lemma satisfiesEinsteinVacuum4_minkowskiMetric4 :
    SatisfiesEinsteinVacuum4 minkowskiMetric4 Set.univ where
  lorentzian := by
    rw [← diagonalTimeMetric4_minkowskiScale4]
    exact diagonalTimeMetric4_isLorentzian (fun _ _ => zero_lt_one)
  ricci_eq_zero p _ α β := by
    unfold ricci4 riemann4
    have hp0 : ∀ γ : Fin 4, pderivE4 γ (fun _ : SpacetimePt4 => (0 : ℝ)) p = 0 :=
      fun _ => by dsimp [pderivE4]; simp
    have hpd : ∀ γ c a b : Fin 4, pderivE4 γ (fun q => christoffel4 minkowskiMetric4 q c a b) p = 0 := by
      intro γ c a b
      have hfn : (fun q => christoffel4 minkowskiMetric4 q c a b) = fun _ => 0 :=
        funext fun q => christoffel4_minkowskiMetric4 q c a b
      rw [hfn]; exact hp0 γ
    simp_rw [hpd, christoffel4_minkowskiMetric4]
    simp

/-- Complete 4D Minkowski vacuum Cauchy development `(ℝ^{1+3}, η, {t = 0})`. -/
def minkowskiDevelopment4 : VacuumDevelopment4 SpacetimePt4 :=
  mkDiagonalSingleChartDevelopment4 minkowskiScale4
    (fun _ => contDiff_const)
    (fun _ _ => zero_lt_one)
    (by rw [diagonalTimeMetric4_minkowskiScale4]; exact satisfiesEinsteinVacuum4_minkowskiMetric4)
    (fun _ => ⟨1, zero_lt_one, fun _ _ _ => by simp [minkowskiScale4]⟩)

/-- Complete 4D Minkowski space satisfies `IsMaximalVacuumDevelopment4`. -/
theorem minkowskiDevelopment4_isMaximal :
    IsMaximalVacuumDevelopment4 minkowskiDevelopment4 := by
  refine isMaximalVacuumDevelopment4_of_singleChart_geodesic_kretschmann
    minkowskiDevelopment4 (show minkowskiDevelopment4.atlas = singleChartAtlas4 from rfl) ?_
  intro δ₀ t_end _ hδ₀ ht_end q_M hq_cd _ hq_ode
  have hg₀_eq : minkowskiDevelopment4.gChart (OpenPartialHomeomorph.refl SpacetimePt4) =
      minkowskiMetric4 := diagonalTimeMetric4_minkowskiScale4
  rw [hg₀_eq] at hq_ode ⊢
  let v₀ : SpacetimePt4 :=
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => deriv (fun τ => q_M τ μ) 0
  let L : ℝ → SpacetimePt4 := fun r => q_M 0 + r • v₀
  have hL_cd : ContDiff ℝ (⊤ : ℕ∞) L :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨1, L, zero_lt_one, hL_cd, ?_, ?_⟩
  · intro r hr
    apply PiLp.ext; intro μ
    have hq_μ : ContDiffOn ℝ 2 (fun τ => q_M τ μ) (Ioo (-δ₀) t_end) :=
      ((coordCLM4 μ).contDiff.comp_contDiffOn hq_cd).of_le (by simp)
    have hv_c1 : ContDiffOn ℝ 1 (deriv fun τ => q_M τ μ) (Ioo (-δ₀) t_end) :=
      (hq_μ.derivWithin isOpen_Ioo.uniqueDiffOn (m := 1) (by norm_num)).congr
        fun s hs => (derivWithin_of_isOpen isOpen_Ioo hs).symm
    have hsub_r : Icc 0 r ⊆ Ioo (-δ₀) t_end := fun τ hτ =>
      ⟨by linarith [hτ.1], by linarith [hτ.2, hr.2, ht_end]⟩
    have hconst_zero_deriv : ∀ (f : ℝ → ℝ),
        ContinuousOn f (Icc 0 r) →
        (∀ τ ∈ Ioo 0 r, HasDerivAt f 0 τ) →
        f r = f 0 := by
      intro f hf_cont hf_d0
      have hanti : AntitoneOn f (Icc 0 r) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hf_cont
          (fun τ hτ => (hf_d0 τ (by rwa [interior_Icc] at hτ)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by rw [(hf_d0 τ (by rwa [interior_Icc] at hτ)).deriv])
      have hmono : MonotoneOn f (Icc 0 r) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hf_cont
          (fun τ hτ => (hf_d0 τ (by rwa [interior_Icc] at hτ)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by rw [(hf_d0 τ (by rwa [interior_Icc] at hτ)).deriv])
      exact le_antisymm
        (hanti ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1)
        (hmono ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1)
    have hv_eq_v0 : ∀ s ∈ Icc 0 r, deriv (fun τ => q_M τ μ) s = v₀ μ := by
      intro s hs
      have hsub_s : Icc 0 s ⊆ Ioo (-δ₀) t_end := fun τ hτ =>
        hsub_r ⟨hτ.1, le_trans hτ.2 hs.2⟩
      have hd0 : ∀ τ ∈ Ioo 0 s, HasDerivAt (deriv fun u => q_M u μ) 0 τ := by
        intro τ hτ
        have hτ_ioo := hsub_s ⟨hτ.1.le, hτ.2.le⟩
        have hd := (((hv_c1.contDiffAt (isOpen_Ioo.mem_nhds hτ_ioo)).differentiableAt
          (by norm_num))).hasDerivAt
        have ho := hq_ode τ hτ_ioo μ
        simp only [christoffel4_minkowskiMetric4, zero_mul, Finset.sum_const_zero, add_zero] at ho
        rwa [ho] at hd
      have hanti : AntitoneOn (deriv fun u => q_M u μ) (Icc 0 s) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 s) (hv_c1.continuousOn.mono hsub_s)
          (fun τ hτ => (hd0 τ (by rwa [interior_Icc] at hτ)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by rw [(hd0 τ (by rwa [interior_Icc] at hτ)).deriv])
      have hmono : MonotoneOn (deriv fun u => q_M u μ) (Icc 0 s) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 s) (hv_c1.continuousOn.mono hsub_s)
          (fun τ hτ => (hd0 τ (by rwa [interior_Icc] at hτ)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by rw [(hd0 τ (by rwa [interior_Icc] at hτ)).deriv])
      exact le_antisymm
        (hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1)
        (hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1)
    let diff_fn : ℝ → ℝ := fun s => q_M s μ - (q_M 0 μ + s * v₀ μ)
    have hdiff_cont : ContinuousOn diff_fn (Icc 0 r) :=
      (hq_μ.continuousOn.mono hsub_r).sub
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    have hdiff_0 : diff_fn r = diff_fn 0 := hconst_zero_deriv diff_fn hdiff_cont fun τ hτ => by
      have hτ_ioo := hsub_r ⟨hτ.1.le, hτ.2.le⟩
      have hdq : HasDerivAt (fun s => q_M s μ) (v₀ μ) τ := by
        rw [← hv_eq_v0 τ ⟨hτ.1.le, hτ.2.le⟩]
        exact (((hq_μ.contDiffAt (isOpen_Ioo.mem_nhds hτ_ioo)).differentiableAt
          (by norm_num))).hasDerivAt
      have hdl : HasDerivAt (fun s => q_M 0 μ + s * v₀ μ) (v₀ μ) τ := by
        have h1 : HasDerivAt (fun s => q_M 0 μ + s * v₀ μ) (1 * v₀ μ) τ :=
          HasDerivAt.const_add (q_M 0 μ) ((hasDerivAt_id τ).mul_const (v₀ μ))
        rwa [one_mul] at h1
      have hsub_d := hdq.sub hdl
      rw [sub_self] at hsub_d
      exact hsub_d
    dsimp only [diff_fn] at hdiff_0
    simp only [zero_mul, add_zero, sub_self] at hdiff_0
    have hq_eq : q_M r μ = q_M 0 μ + r * v₀ μ := sub_eq_zero.mp hdiff_0
    simp [L, PiLp.add_apply, PiLp.smul_apply, hq_eq]
  · intro r _ ρ
    simp only [christoffel4_minkowskiMetric4, zero_mul, Finset.sum_const_zero, add_zero]
    have hL_μ : (fun τ => L τ ρ) = fun τ => q_M 0 ρ + τ * v₀ ρ := by
      funext τ; simp [L, PiLp.add_apply, PiLp.smul_apply]
    have hd1 : (deriv fun τ => L τ ρ) = fun _ => v₀ ρ := by
      funext τ
      rw [hL_μ]
      have hd : HasDerivAt (fun s : ℝ => q_M 0 ρ + s * v₀ ρ) (1 * v₀ ρ) τ :=
        HasDerivAt.const_add (q_M 0 ρ) ((hasDerivAt_id τ).mul_const (v₀ ρ))
      rw [one_mul] at hd
      exact hd.deriv
    rw [hd1, deriv_const]

/-- Shrinking-cone window embedding `Φ(q) = q + (2, 0, 0, 0)` into future Minkowski space. -/
def minkowskiWindowMap4 (q : SpacetimePt4) : SpacetimePt4 :=
  q + mkSpacetimePt4 2 0

def minkowskiWindowChart4 : OpenPartialHomeomorph SpacetimePt4 SpacetimePt4 :=
  Homeomorph.toOpenPartialHomeomorph
    { toFun := fun x => x - mkSpacetimePt4 2 0
      invFun := fun x => x + mkSpacetimePt4 2 0
      left_inv := fun x => sub_add_cancel x _
      right_inv := fun x => add_sub_cancel_right x _
      continuous_toFun := continuous_id.sub continuous_const
      continuous_invFun := continuous_id.add continuous_const }

private lemma minkowskiDevelopment4_pullbackMetric_window :
    minkowskiDevelopment4.pullbackMetric minkowskiWindowMap4 = minkowskiMetric4 := by
  funext q
  have he : Classical.choose (minkowskiDevelopment4.atlas.covers (minkowskiWindowMap4 q)) =
      OpenPartialHomeomorph.refl SpacetimePt4 :=
    Set.mem_singleton_iff.mp (Classical.choose_spec (singleChartAtlas4.covers (minkowskiWindowMap4 q))).1
  have hpd : ∀ α μ : Fin 4,
      pderivE4 α (fun y => minkowskiWindowMap4 y μ) q = if α = μ then 1 else 0 := by
    intro α μ
    have hfn : (fun y => minkowskiWindowMap4 y μ) =
        fun y => y μ + (mkSpacetimePt4 2 0) μ := by
      funext y; simp [minkowskiWindowMap4, PiLp.add_apply]
    rw [hfn]
    dsimp [pderivE4]
    have hd : HasFDerivAt (fun y : SpacetimePt4 => y μ + (mkSpacetimePt4 2 0) μ)
        (coordCLM4 μ) q :=
      ((coordCLM4 μ).hasFDerivAt).add_const _
    rw [hd.fderiv]
    simp [coordCLM4, basisE4_apply, eq_comm]
  ext α β
  dsimp only [VacuumDevelopment4.pullbackMetric, pullbackMetricAtlas4, Matrix.of_apply]
  rw [he]
  change ∑ μ : Fin 4, ∑ ν : Fin 4,
    diagonalTimeMetric4 minkowskiScale4 (minkowskiWindowMap4 q) μ ν *
      pderivE4 α (fun y => minkowskiWindowMap4 y μ) q *
      pderivE4 β (fun y => minkowskiWindowMap4 y ν) q = minkowskiMetric4 q α β
  rw [diagonalTimeMetric4_minkowskiScale4]
  simp_rw [hpd]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp; rfl
    · intro ν _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ β)).elim
  · intro μ _ hne; exact Finset.sum_eq_zero fun ν _ => by simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ α)).elim

private lemma minkowskiDevelopment4_pullbackTimePairing_window
    (q : SpacetimePt4) (V : Fin 4 → ℝ) :
    minkowskiDevelopment4.pullbackTimePairing minkowskiWindowMap4 q V = - V 0 := by
  have he : Classical.choose (minkowskiDevelopment4.atlas.covers (minkowskiWindowMap4 q)) =
      OpenPartialHomeomorph.refl SpacetimePt4 :=
    Set.mem_singleton_iff.mp (Classical.choose_spec (singleChartAtlas4.covers (minkowskiWindowMap4 q))).1
  have hpd : ∀ α μ : Fin 4,
      pderivE4 α (fun y => minkowskiWindowMap4 y μ) q = if α = μ then 1 else 0 := by
    intro α μ
    have hfn : (fun y => minkowskiWindowMap4 y μ) =
        fun y => y μ + (mkSpacetimePt4 2 0) μ := by
      funext y; simp [minkowskiWindowMap4, PiLp.add_apply]
    rw [hfn]; dsimp [pderivE4]
    have hd : HasFDerivAt (fun y : SpacetimePt4 => y μ + (mkSpacetimePt4 2 0) μ)
        (coordCLM4 μ) q := ((coordCLM4 μ).hasFDerivAt).add_const _
    rw [hd.fderiv]; simp [coordCLM4, basisE4_apply, eq_comm]
  dsimp only [VacuumDevelopment4.pullbackTimePairing, pullbackTimePairingAtlas4]
  rw [he]
  change ∑ μ : Fin 4, ∑ ν : Fin 4,
    diagonalTimeMetric4 minkowskiScale4 (minkowskiWindowMap4 q) μ ν *
      (∑ α : Fin 4, pderivE4 α (fun y => minkowskiWindowMap4 y μ) q * V α) *
      (basisE4 0) ν = - V 0
  rw [diagonalTimeMetric4_minkowskiScale4]
  simp_rw [hpd]
  simp only [Fin.sum_univ_four, minkowskiMetric4, Matrix.diagonal_apply, basisE4_apply,
    ↓reduceIte, Fin.isValue, Fin.reduceEq]
  ring

/-- Complete Minkowski shrinking-cone window witness (`R = 1`, `Λ = 2`, `δ_base = 1/2`). -/
def minkowskiWindow4 :
    ShrinkingVacuumEndWindow4 minkowskiDevelopment4 1 2 minkowskiWindowMap4 where
  chart := minkowskiWindowChart4
  compatible_chart := by
    refine {
      contDiff_to_atlas := by
        intro e₀ he₀; rw [Set.mem_singleton_iff.mp he₀]
        have hfn : (OpenPartialHomeomorph.refl SpacetimePt4 ∘ minkowskiWindowChart4.symm) =
            fun x => x + mkSpacetimePt4 2 0 := by
          funext x; rfl
        rw [hfn]; exact (contDiff_id.add contDiff_const).contDiffOn
      orient_to_atlas := by
        intro e₀ he₀; rw [Set.mem_singleton_iff.mp he₀]; intro x _
        have hfn : (OpenPartialHomeomorph.refl SpacetimePt4 ∘ minkowskiWindowChart4.symm) =
            fun y => y + mkSpacetimePt4 2 0 := by
          funext y; rfl
        rw [hfn]
        have hd : HasFDerivAt (fun y : SpacetimePt4 => y + mkSpacetimePt4 2 0)
            (ContinuousLinearMap.id ℝ SpacetimePt4) x :=
          (hasFDerivAt_id x).add_const _
        rw [hd.fderiv]
        change 0 < LinearMap.det (LinearMap.id : SpacetimePt4 →ₗ[ℝ] SpacetimePt4)
        rw [LinearMap.det_id]; exact zero_lt_one
      contDiff_from_atlas := by
        intro e₀ he₀; rw [Set.mem_singleton_iff.mp he₀]
        have hfn : (minkowskiWindowChart4 ∘ (OpenPartialHomeomorph.refl SpacetimePt4).symm) =
            fun x => x - mkSpacetimePt4 2 0 := by
          funext x; rfl
        rw [hfn]; exact (contDiff_id.sub contDiff_const).contDiffOn
      orient_from_atlas := by
        intro e₀ he₀; rw [Set.mem_singleton_iff.mp he₀]; intro x _
        have hfn : (minkowskiWindowChart4 ∘ (OpenPartialHomeomorph.refl SpacetimePt4).symm) =
            fun y => y - mkSpacetimePt4 2 0 := by
          funext y; rfl
        rw [hfn]
        have hd : HasFDerivAt (fun y : SpacetimePt4 => y - mkSpacetimePt4 2 0)
            (ContinuousLinearMap.id ℝ SpacetimePt4) x :=
          (hasFDerivAt_id x).sub_const _
        rw [hd.fderiv]
        change 0 < LinearMap.det (LinearMap.id : SpacetimePt4 →ₗ[ℝ] SpacetimePt4)
        rw [LinearMap.det_id]; exact zero_lt_one
    }
  cone_subset_target := by intro q _; trivial
  eq_symm_on_target := by intro q _; rfl
  δ_base := 1 / 2
  δ_base_pos := by norm_num
  base_subset_target := by intro q _; trivial
  base_acausal := by
    refine diagonalSingleChart_slice_isAcausal (a := minkowskiScale4)
      (fun _ => contDiff_const) (fun _ _ => zero_lt_one)
      (by rw [diagonalTimeMetric4_minkowskiScale4]; exact satisfiesEinsteinVacuum4_minkowskiMetric4)
      (fun _ => ⟨1, zero_lt_one, fun _ _ _ => by simp [minkowskiScale4]⟩)
      (s₀ := (1 : ℝ)) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hq0 : q 0 = -1 := hq.1
    simp [minkowskiWindowMap4, PiLp.add_apply, mkSpacetimePt4, hq0]
    norm_num
  base_in_causal_future := by
    intro q hq
    exact diagonalSingleChart_inCausalFuture_of_pos (a := minkowskiScale4)
      (fun _ => contDiff_const) (fun _ _ => zero_lt_one)
      (by rw [diagonalTimeMetric4_minkowskiScale4]; exact satisfiesEinsteinVacuum4_minkowskiMetric4)
      (fun _ => ⟨1, zero_lt_one, fun _ _ _ => by simp [minkowskiScale4]⟩)
      (by
        have hq0 : q 0 = -1 := hq.1
        simp [minkowskiWindowMap4, PiLp.add_apply, mkSpacetimePt4, hq0])
  t_future_increasing := by
    intro q _
    rw [minkowskiDevelopment4_pullbackTimePairing_window,
      minkowskiDevelopment4_pullbackMetric_window, ← diagonalTimeMetric4_minkowskiScale4]
    have hadm := diagonalTimeMetric4_adm_props (a := minkowskiScale4) (fun _ _ => zero_lt_one) q
    rw [hadm.2.2.2.2.2 0]
    simp [minkowskiScale4]
  spatial_posDef := by
    intro q _
    rw [minkowskiDevelopment4_pullbackMetric_window, ← diagonalTimeMetric4_minkowskiScale4]
    exact (diagonalTimeMetric4_adm_props (a := minkowskiScale4) (fun _ _ => zero_lt_one) q).2.1
  lapse_bounds := by
    intro q _
    rw [minkowskiDevelopment4_pullbackMetric_window, ← diagonalTimeMetric4_minkowskiScale4]
    have hadm := diagonalTimeMetric4_adm_props (a := minkowskiScale4) (fun _ _ => zero_lt_one) q
    rw [hadm.2.2.2.1, hadm.2.2.2.2.1]
    simp [minkowskiScale4]; norm_num
  spatial_metric_bounds := by
    intro q _ v
    rw [minkowskiDevelopment4_pullbackMetric_window, ← diagonalTimeMetric4_minkowskiScale4]
    have hadm := diagonalTimeMetric4_adm_props (a := minkowskiScale4) (fun _ _ => zero_lt_one) q
    rw [hadm.1]
    have hquad : dotProduct (fun i => v i)
        ((Matrix.diagonal fun i : Fin 3 => (minkowskiScale4 (spatialIdx4 i) (q 0)) ^ 2).mulVec
          (fun i => v i)) = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      dsimp [minkowskiScale4, dotProduct, Matrix.mulVec]
      simp [Fin.sum_univ_three, Matrix.diagonal_apply, sq_abs]
      ring
    rw [hquad]
    constructor <;> nlinarith [sq_nonneg ‖v‖]
  shift_norm_le := by
    intro q _
    rw [minkowskiDevelopment4_pullbackMetric_window, ← diagonalTimeMetric4_minkowskiScale4]
    have hadm := diagonalTimeMetric4_adm_props (a := minkowskiScale4) (fun _ _ => zero_lt_one) q
    rw [hadm.2.2.1, norm_zero]; norm_num
  lateral_outflow := by
    intro q hq hlat V hcas hfut
    rw [minkowskiDevelopment4_pullbackMetric_window] at hcas
    rw [minkowskiDevelopment4_pullbackTimePairing_window] at hfut
    have hV0_pos : 0 < V 0 := by linarith
    have hnr_pos : 0 < ‖spatialPart4 q‖ := by linarith [hq.2.1, hlat]
    have hcas_eq : dotProduct V ((minkowskiMetric4 q).mulVec V) =
        - (V 0) ^ 2 + ∑ i : Fin 3, (V (spatialIdx4 i)) ^ 2 := by
      have hi0 : spatialIdx4 0 = 1 := rfl
      have hi1 : spatialIdx4 1 = 2 := rfl
      have hi2 : spatialIdx4 2 = 3 := rfl
      dsimp [minkowskiMetric4, dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.diagonal_apply, ↓reduceIte,
        Fin.isValue, Fin.reduceEq, hi0, hi1, hi2]
      ring
    rw [hcas_eq] at hcas
    -- Cauchy–Schwarz: `(∑ u_i V_i)² ≤ (∑ u_i²) (∑ V_i²) = 1 * ∑ V_i² ≤ (V 0)²`.
    let u : Fin 3 → ℝ := fun i => (spatialPart4 q i) / ‖spatialPart4 q‖
    have hu_sq : ∑ i : Fin 3, (u i) ^ 2 = 1 := by
      dsimp only [u]
      simp_rw [div_pow]
      rw [← Finset.sum_div]
      have hnorm : ∑ i : Fin 3, (spatialPart4 q i) ^ 2 = ‖spatialPart4 q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm, div_self (pow_ne_zero 2 hnr_pos.ne')]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      u (fun i => V (spatialIdx4 i))
    rw [hu_sq, one_mul] at hcs
    have hle_V0 : (∑ i : Fin 3, u i * V (spatialIdx4 i)) ^ 2 ≤ (V 0) ^ 2 := by linarith
    have habs_le := abs_le_of_sq_le_sq' hle_V0 hV0_pos.le
    linarith [habs_le.1]

lemma observerDeformationNorm4_minkowskiMetric4 (p : SpacetimePt4) :
    observerDeformationNorm4 minkowskiMetric4 p = 0 := by
  unfold observerDeformationNorm4 observerDeformationNormSq4
  have hobs_const : admObserverVec4 minkowskiMetric4 = fun _ μ => if μ = 0 then 1 else 0 := by
    funext q μ
    rw [← diagonalTimeMetric4_minkowskiScale4]
    have h1 := (diagonalTimeMetric4_adm_props (a := minkowskiScale4) (fun _ _ => zero_lt_one) q).2.2.2.2.2 μ
    simpa [minkowskiScale4] using h1
  have hcov0 : ∀ α μ : Fin 4, covDerivVec4 minkowskiMetric4 (admObserverVec4 minkowskiMetric4) p α μ = 0 := by
    intro α μ
    unfold covDerivVec4
    rw [hobs_const]
    have hpd0 : pderivE4 α (fun _ : SpacetimePt4 => if μ = 0 then (1 : ℝ) else 0) p = 0 := by
      dsimp [pderivE4]; simp
    simp [hpd0, christoffel4_minkowskiMetric4]
  simp [hcov0]

/-- `minkowskiWindow4` satisfies `HasSmallLogDeformationAvg4` for every `ε > 0`. -/
theorem minkowskiWindow4_smallLogDeformation (ε : ℝ) (hε : 0 < ε) :
    HasSmallLogDeformationAvg4 minkowskiDevelopment4 1 minkowskiWindowMap4 ε := by
  refine ⟨0, sq_pos_of_pos hε, 1, zero_lt_one, le_rfl, fun r hr0 hr1 => ?_⟩
  rw [zero_mul]
  have hH0 : ∀ τ ∈ Icc r 1,
      windowDeformationMax4 minkowskiDevelopment4 minkowskiWindowMap4 (-τ) = 0 := by
    intro τ hτ
    unfold windowDeformationMax4
    rw [minkowskiDevelopment4_pullbackMetric_window]
    have himg : ((fun x : Vec3 =>
        observerDeformationNorm4 minkowskiMetric4 (mkSpacetimePt4 (-τ) x)) ''
        Metric.closedBall (0 : Vec3) (- -τ)) = {(0 : ℝ)} := by
      ext y; constructor
      · rintro ⟨x, _, rfl⟩
        dsimp only
        rw [observerDeformationNorm4_minkowskiMetric4]; rfl
      · intro hy
        rw [mem_singleton_iff.mp hy]
        refine ⟨0, ?_, observerDeformationNorm4_minkowskiMetric4 _⟩
        rw [Metric.mem_closedBall, dist_self, neg_neg]
        linarith [hτ.1, hr0]
    rw [himg, csSup_singleton]
  have hint0 : (∫ τ in r..1, τ * (windowDeformationMax4 minkowskiDevelopment4 minkowskiWindowMap4 (-τ)) ^ 2) =
      ∫ _τ in r..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hr1.le] at hτ
    rw [hH0 τ hτ]; ring
  rw [hint0, intervalIntegral.integral_zero]

/-- Complete end-to-end instantiation of `shrinking_vacuum_end_continuation` on 4D Minkowski space. -/
theorem minkowski_shrinking_end_continuation_witness :
    ∃ p : SpacetimePt4, ∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
      ∀ q ∈ shrinkingCone4 1, -a < q 0 → minkowskiWindowMap4 q ∈ O := by
  obtain ⟨ε, hε, hmain⟩ := shrinking_vacuum_end_continuation 2 le_rfl
  exact hmain SpacetimePt4 minkowskiDevelopment4 minkowskiDevelopment4_isMaximal
    1 zero_lt_one minkowskiWindowMap4 minkowskiWindow4
    (minkowskiWindow4_smallLogDeformation ε hε)

/-! ### 5. Non-Vacuity Witness II: Non-Flat 4D Kasner `(-1/3, 2/3, 2/3)` Vacuum Spacetime -/

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ μ : Fin 4, P μ := by
  intro μ; fin_cases μ <;> assumption

private lemma pderivE4_comp_coord0 {f : ℝ → ℝ} {f' : ℝ} (q : SpacetimePt4)
    (hf : HasDerivAt f f' (q 0)) (γ : Fin 4) :
    pderivE4 γ (fun p : SpacetimePt4 => f (p 0)) q = if γ = 0 then f' else 0 := by
  dsimp [pderivE4]
  have hd : HasFDerivAt (fun p : SpacetimePt4 => f (p 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f').comp (coordCLM4 0)) q :=
    hf.hasFDerivAt.comp q (coordCLM4 0).hasFDerivAt
  rw [hd.fderiv]
  dsimp [coordCLM4]
  by_cases hγ : γ = 0 <;> simp [hγ, eq_comm, basisE4_apply]

private lemma diagonalTimeMetric4_inv_at {a : Fin 4 → ℝ → ℝ} {q : SpacetimePt4}
    (ha_pos : ∀ μ : Fin 4, 0 < a μ (q 0)) :
    (diagonalTimeMetric4 a q)⁻¹ =
      Matrix.diagonal (fun μ : Fin 4 =>
        if μ = 0 then - ((a 0 (q 0)) ^ 2)⁻¹ else ((a μ (q 0)) ^ 2)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  dsimp only [diagonalTimeMetric4]
  rw [Matrix.diagonal_mul_diagonal]
  ext α β
  by_cases hαβ : α = β
  · subst hαβ
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    by_cases h0 : α = 0
    · subst h0
      have hne : (a 0 (q 0)) ^ 2 ≠ 0 := (sq_pos_of_pos (ha_pos 0)).ne'
      simp [hne]
    · have hne : (a α (q 0)) ^ 2 ≠ 0 := (sq_pos_of_pos (ha_pos α)).ne'
      simp [h0, hne]
  · simp [Matrix.diagonal_apply_ne _ hαβ, Matrix.one_apply_ne hαβ]

/-- Pointwise formula for `observerDeformationNormSq4 (diagonalTimeMetric4 a) q`:
`|∇T|_G²(q) = a₀(q⁰)⁻² * ((a₁'(q⁰)/a₁(q⁰))² + (a₂'(q⁰)/a₂(q⁰))² + (a₃'(q⁰)/a₃(q⁰))²)`. -/
lemma observerDeformationNormSq4_diagonalTimeMetric4_at
    {a : Fin 4 → ℝ → ℝ} {a' : Fin 4 → ℝ} {q : SpacetimePt4}
    (ha_pos : ∀ μ : Fin 4, 0 < a μ (q 0))
    (ha_deriv : ∀ μ : Fin 4, HasDerivAt (a μ) (a' μ) (q 0)) :
    observerDeformationNormSq4 (diagonalTimeMetric4 a) q =
      ((a 0 (q 0)) ^ 2)⁻¹ *
        ((a' 1 / a 1 (q 0)) ^ 2 + (a' 2 / a 2 (q 0)) ^ 2 + (a' 3 / a 3 (q 0)) ^ 2) := by
  let g4 := diagonalTimeMetric4 a
  have hinv := diagonalTimeMetric4_inv_at ha_pos
  -- `admShiftVec4 g4 p = 0` and `admLapseSq4 g4 p = (a 0 (p 0))^2` hold unconditionally for all `p`.
  have hshift_all : ∀ p : SpacetimePt4, admShiftVec4 g4 p = 0 := by
    intro p
    have hts0 : admTimeSpaceVec4 g4 p = 0 := by
      ext i; dsimp [admTimeSpaceVec4, g4, diagonalTimeMetric4, spatialIdx4]
      fin_cases i <;> simp
    apply PiLp.ext; intro i
    change ((admSpatialBlock4 g4 p)⁻¹.mulVec (admTimeSpaceVec4 g4 p)) i = 0
    rw [hts0, Matrix.mulVec_zero]; rfl
  have hlsq_all : ∀ p : SpacetimePt4, admLapseSq4 g4 p = (a 0 (p 0)) ^ 2 := by
    intro p
    unfold admLapseSq4
    have hv0 : (fun i => admShiftVec4 g4 p i) = (0 : Fin 3 → ℝ) := by
      funext i; rw [hshift_all p]; rfl
    rw [hv0, Matrix.mulVec_zero, dotProduct_zero, zero_sub]
    dsimp [g4, diagonalTimeMetric4]; simp
  have hobs_ev : ∀ μ : Fin 4,
      (fun p => admObserverVec4 g4 p μ) =ᶠ[nhds q]
        fun p => if μ = 0 then (a 0 (p 0))⁻¹ else 0 := by
    intro μ
    have hcont0 : ContinuousAt (fun p : SpacetimePt4 => a 0 (p 0)) q :=
      ContinuousAt.comp (g := a 0) (f := fun p : SpacetimePt4 => p 0)
        (ha_deriv 0).continuousAt (coordCLM4 0).continuous.continuousAt
    have hev_pos : ∀ᶠ p : SpacetimePt4 in nhds q, 0 < a 0 (p 0) :=
      hcont0.eventually (Ioi_mem_nhds (ha_pos 0))
    filter_upwards [hev_pos] with p hp0
    have hlap_p : admLapse4 g4 p = a 0 (p 0) := by
      unfold admLapse4; rw [hlsq_all p, Real.sqrt_sq hp0.le]
    unfold admObserverVec4
    by_cases hμ : μ = 0
    · subst hμ; simp [hlap_p]
    · simp [hμ, hshift_all p]
  have hobs_q : ∀ μ : Fin 4, admObserverVec4 g4 q μ = if μ = 0 then (a 0 (q 0))⁻¹ else 0 :=
    fun μ => (hobs_ev μ).self_of_nhds
  have hcovec_q : ∀ μ : Fin 4, admObserverCovec4 g4 q μ = if μ = 0 then - a 0 (q 0) else 0 := by
    intro μ
    dsimp [admObserverCovec4, Matrix.mulVec, dotProduct, g4, diagonalTimeMetric4]
    rw [Finset.sum_eq_single μ]
    · rw [Matrix.diagonal_apply_eq, hobs_q μ]
      by_cases hμ : μ = 0
      · subst hμ
        have hne : a 0 (q 0) ≠ 0 := (ha_pos 0).ne'
        simp; field_simp [hne]
      · simp [hμ]
    · intro ν _ hne; simp [Matrix.diagonal_apply_ne _ (Ne.symm hne)]
    · intro h; exact (h (Finset.mem_univ μ)).elim
  have hG_eq : observerRiemannianMetric4 g4 q =
      Matrix.diagonal (fun μ : Fin 4 => (a μ (q 0)) ^ 2) := by
    ext α β
    dsimp [observerRiemannianMetric4, g4, diagonalTimeMetric4]
    rw [hcovec_q α, hcovec_q β]
    by_cases hαβ : α = β
    · subst hαβ
      by_cases h0 : α = 0
      · subst h0; simp; ring
      · simp [h0]
    · rw [Matrix.diagonal_apply_ne _ hαβ, Matrix.diagonal_apply_ne _ hαβ]
      by_cases hα : α = 0
      · have hβ : β ≠ 0 := fun h => hαβ (hα.trans h.symm)
        simp [hα, hβ]
      · simp [hα]
  have hGinv_eq : observerRiemannianInv4 g4 q =
      Matrix.diagonal (fun μ : Fin 4 => ((a μ (q 0)) ^ 2)⁻¹) := by
    ext α β
    dsimp [observerRiemannianInv4]
    rw [show g4 = diagonalTimeMetric4 a from rfl, hinv, hobs_q α, hobs_q β]
    by_cases hαβ : α = β
    · subst hαβ
      by_cases h0 : α = 0
      · subst h0
        have hne : a 0 (q 0) ≠ 0 := (ha_pos 0).ne'
        simp; field_simp [hne]; ring
      · simp [h0]
    · rw [Matrix.diagonal_apply_ne _ hαβ, Matrix.diagonal_apply_ne _ hαβ]
      by_cases hα : α = 0
      · have hβ : β ≠ 0 := fun h => hαβ (hα.trans h.symm)
        simp [hα, hβ]
      · simp [hα]
  -- Metric partial derivatives at `q`.
  have hpd_g : ∀ γ α β : Fin 4,
      pderivE4 γ (fun p => g4 p α β) q =
        if γ = 0 ∧ α = β then
          (if α = 0 then - 2 * a 0 (q 0) * a' 0 else 2 * a α (q 0) * a' α)
        else 0 := by
    intro γ α β
    by_cases hαβ : α = β
    · subst hαβ
      by_cases h0 : α = 0
      · subst h0
        have hfn : (fun p : SpacetimePt4 => g4 p 0 0) = fun p => - ((a 0 (p 0)) ^ 2) := by
          funext p; simp [g4, diagonalTimeMetric4]
        have hd : HasDerivAt (fun s => - ((a 0 s) ^ 2)) (- (2 * a 0 (q 0) ^ (2 - 1) * a' 0)) (q 0) :=
          ((ha_deriv 0).pow 2).neg
        rw [hfn, pderivE4_comp_coord0 q hd γ]
        by_cases hγ : γ = 0 <;> simp [hγ]
      · have hfn : (fun p : SpacetimePt4 => g4 p α α) = fun p => (a α (p 0)) ^ 2 := by
          funext p; simp [g4, diagonalTimeMetric4, h0]
        have hd : HasDerivAt (fun s => (a α s) ^ 2) (2 * a α (q 0) ^ (2 - 1) * a' α) (q 0) :=
          (ha_deriv α).pow 2
        rw [hfn, pderivE4_comp_coord0 q hd γ]
        by_cases hγ : γ = 0 <;> simp [hγ, h0]
    · have hfn : (fun p : SpacetimePt4 => g4 p α β) = fun _ => 0 := by
        funext p; simp [g4, diagonalTimeMetric4, Matrix.diagonal_apply_ne _ hαβ]
      rw [hfn]
      have h0d : pderivE4 γ (fun _ : SpacetimePt4 => (0 : ℝ)) q = 0 := by
        dsimp [pderivE4]; simp
      rw [h0d]; simp [hαβ]
  -- Christoffel symbols `Γ^μ_{α 0}` at `q`.
  have hchr0 : ∀ μ α : Fin 4,
      christoffel4 g4 q μ α 0 = if μ = α then a' μ / a μ (q 0) else 0 := by
    intro μ α
    unfold christoffel4
    rw [show g4 = diagonalTimeMetric4 a from rfl, hinv, Finset.sum_eq_single μ]
    · simp only [Matrix.diagonal_apply_eq]
      dsimp only [g4] at hpd_g
      rw [hpd_g α 0 μ, hpd_g 0 α μ, hpd_g μ α 0]
      by_cases hμ0 : μ = 0
      · subst hμ0
        by_cases hα0 : α = 0
        · subst hα0
          have hne : a 0 (q 0) ≠ 0 := (ha_pos 0).ne'
          simp; field_simp [hne]
        · simp [hα0, Ne.symm hα0]
      · by_cases hμα : μ = α
        · subst hμα
          have hne : a μ (q 0) ≠ 0 := (ha_pos μ).ne'
          simp [hμ0, Ne.symm hμ0]; field_simp [hne]
        · by_cases hα0 : α = 0
          · subst hα0; simp [hμ0, Ne.symm hμ0]
          · simp [hμ0, hα0, hμα, Ne.symm hμα]
    · intro σ _ hne; simp [Matrix.diagonal_apply_ne _ (Ne.symm hne)]
    · intro h; exact (h (Finset.mem_univ μ)).elim
  -- Covariant derivative `(∇_α T)^μ` at `q`.
  have hcovT : ∀ α μ : Fin 4,
      covDerivVec4 g4 (admObserverVec4 g4) q α μ =
        if α ≠ 0 ∧ α = μ then (a 0 (q 0))⁻¹ * (a' μ / a μ (q 0)) else 0 := by
    intro α μ
    unfold covDerivVec4
    rw [pderivE4_eq_of_eventuallyEq α (hobs_ev μ), Finset.sum_eq_single (0 : Fin 4)]
    · rw [hobs_q 0, hchr0 μ α]
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hfn : (fun p : SpacetimePt4 => if (0 : Fin 4) = 0 then (a 0 (p 0))⁻¹ else 0) =
            fun p => (a 0 (p 0))⁻¹ := by funext p; simp
        have hd_inv : HasDerivAt (fun s => (a 0 s)⁻¹) (- a' 0 / (a 0 (q 0)) ^ 2) (q 0) :=
          (ha_deriv 0).inv (ha_pos 0).ne'
        rw [hfn, pderivE4_comp_coord0 q hd_inv α]
        by_cases hα0 : α = 0
        · subst hα0
          have hne : a 0 (q 0) ≠ 0 := (ha_pos 0).ne'
          simp; field_simp [hne]; ring
        · simp [hα0, Ne.symm hα0]
      · have hfn : (fun p : SpacetimePt4 => if μ = 0 then (a 0 (p 0))⁻¹ else 0) = fun _ => 0 := by
          funext p; simp [hμ0]
        have hp0 : pderivE4 α (fun _ : SpacetimePt4 => (0 : ℝ)) q = 0 := by dsimp [pderivE4]; simp
        rw [hfn, hp0, zero_add]
        by_cases hαμ : α = μ
        · subst hαμ; simp [hμ0]; ring
        · simp [hαμ, Ne.symm hαμ]
    · intro ν _ hν0; rw [hobs_q ν]; simp [hν0]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  -- Collapse the 4-fold sum `observerDeformationNormSq4 g4 q`.
  unfold observerDeformationNormSq4
  change ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    observerRiemannianInv4 g4 q α β * observerRiemannianMetric4 g4 q μ ν *
      covDerivVec4 g4 (admObserverVec4 g4) q α μ *
      covDerivVec4 g4 (admObserverVec4 g4) q β ν = _
  rw [hG_eq, hGinv_eq]
  have hne1 : a 1 (q 0) ≠ 0 := (ha_pos 1).ne'
  have hne2 : a 2 (q 0) ≠ 0 := (ha_pos 2).ne'
  have hne3 : a 3 (q 0) ≠ 0 := (ha_pos 3).ne'
  have hne0 : a 0 (q 0) ≠ 0 := (ha_pos 0).ne'
  simp_rw [hcovT]
  simp only [Fin.sum_univ_four, Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_self, and_false,
    mul_zero, zero_mul, add_zero, zero_add]
  field_simp [hne0, hne1, hne2, hne3]

private lemma exp_pos_nat_eq_inv_pow (s : ℝ) (k : ℕ) :
    Real.exp ((k : ℝ) * s) = ((Real.exp (-s)) ^ k)⁻¹ := by
  rw [← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1; ring

private lemma exp_neg_nat_eq_pow (s : ℝ) (k : ℕ) :
    Real.exp (-(k : ℝ) * s) = (Real.exp (-s)) ^ k := by
  rw [← Real.exp_nat_mul]
  congr 1; ring

/-- Logarithmic-time scale profile for the non-flat 4D Kasner `(-1/3, 2/3, 2/3)` vacuum spacetime
(`t = e^{3 s} ∈ (0, ∞)` mapped diffeomorphically onto `s = q⁰ ∈ ℝ`, so `dt = 3 e^{3 s} ds` and
`g = -9 e^{6 s} ds² + e^{-2 s} (dx¹)² + e^{4 s} (dx²)² + e^{4 s} (dx³)²`). -/
def kasnerScale4 (μ : Fin 4) (s : ℝ) : ℝ :=
  if μ = 0 then 3 * Real.exp (3 * s)
  else if μ = 1 then Real.exp (- s)
  else Real.exp (2 * s)

/-- Global `C^∞` non-flat 4D Kasner `(-1/3, 2/3, 2/3)` metric on `ℝ^{1+3}` in logarithmic time. -/
abbrev kasnerLogMetric4 : Sym2Field4 :=
  diagonalTimeMetric4 kasnerScale4

lemma kasnerScale4_contDiff (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (kasnerScale4 μ) := by
  by_cases h0 : μ = 0
  · subst h0
    change ContDiff ℝ (⊤ : ℕ∞) (fun s => 3 * Real.exp (3 * s))
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  · by_cases h1 : μ = 1
    · subst h1
      change ContDiff ℝ (⊤ : ℕ∞) (fun s => Real.exp (- s))
      exact Real.contDiff_exp.comp contDiff_id.neg
    · have hfn : kasnerScale4 μ = fun s => Real.exp (2 * s) := by
        funext s; simp [kasnerScale4, h0, h1]
      rw [hfn]
      exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

lemma kasnerScale4_pos (μ : Fin 4) (s : ℝ) : 0 < kasnerScale4 μ s := by
  dsimp [kasnerScale4]
  split_ifs <;> positivity

lemma kasnerScale4_speed (S_hi : ℝ) :
    ∃ C_hi : ℝ, 0 < C_hi ∧
      ∀ s ≤ S_hi, ∀ i : Fin 3, kasnerScale4 0 s ≤ C_hi * kasnerScale4 (spatialIdx4 i) s := by
  refine ⟨3 * Real.exp (4 * max S_hi 0), by positivity, fun s hs i => ?_⟩
  have hs_max : s ≤ max S_hi 0 := le_trans hs (le_max_left _ _)
  have h0_max : 0 ≤ max S_hi 0 := le_max_right _ _
  have h0 : kasnerScale4 0 s = 3 * Real.exp (3 * s) := by simp [kasnerScale4]
  rw [h0]
  fin_cases i
  · change 3 * Real.exp (3 * s) ≤ 3 * Real.exp (4 * max S_hi 0) * kasnerScale4 1 s
    have h1 : kasnerScale4 1 s = Real.exp (- s) := by simp [kasnerScale4]
    rw [h1, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith
  · change 3 * Real.exp (3 * s) ≤ 3 * Real.exp (4 * max S_hi 0) * kasnerScale4 2 s
    have h2 : kasnerScale4 2 s = Real.exp (2 * s) := by simp [kasnerScale4]
    rw [h2, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith
  · change 3 * Real.exp (3 * s) ≤ 3 * Real.exp (4 * max S_hi 0) * kasnerScale4 3 s
    have h3 : kasnerScale4 3 s = Real.exp (2 * s) := by simp [kasnerScale4]
    rw [h3, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith

/-- Diffeomorphism `(t, x) ↦ ((1/3) log t, x)` from synchronous Kasner `{t > 0}` onto `ℝ^{1+3}`. -/
def kasnerSyncToLogMap4 (q : SpacetimePt4) : SpacetimePt4 :=
  mkSpacetimePt4 ((1 / 3 : ℝ) * Real.log (q 0)) (spatialPart4 q)

/-- Standard synchronous Kasner `(-1/3, 2/3, 2/3)` metric
`diag(-1, t^{-2/3}, t^{4/3}, t^{4/3})` on `{q | 0 < q 0}`. -/
def kasnerPositiveSyncMetric4 : Sym2Field4 :=
  fun q => Matrix.diagonal fun μ : Fin 4 =>
    if μ = 0 then -1
    else if μ = 1 then (q 0) ^ (-2 / 3 : ℝ)
    else (q 0) ^ (4 / 3 : ℝ)

/-- Pullback of `kasnerLogMetric4` along `(t, x) ↦ ((1/3) log t, x)` on `{t > 0}` recovers the
standard synchronous Kasner `(-1/3, 2/3, 2/3)` metric `diag(-1, t^{-2/3}, t^{4/3}, t^{4/3})`. -/
lemma kasnerLogMetric4_pullback_sync_eq {q : SpacetimePt4} (hq : 0 < q 0) :
    pullbackSym2Field4 kasnerLogMetric4 kasnerSyncToLogMap4 q = kasnerPositiveSyncMetric4 q := by
  have hpd0 : ∀ α : Fin 4,
      pderivE4 α (fun y => kasnerSyncToLogMap4 y 0) q =
        if α = 0 then (1 / 3 : ℝ) * (q 0)⁻¹ else 0 := by
    intro α
    have hfn : (fun y : SpacetimePt4 => kasnerSyncToLogMap4 y 0) =
        fun y => (1 / 3 : ℝ) * Real.log (y 0) := by
      funext y; simp [kasnerSyncToLogMap4, mkSpacetimePt4]
    rw [hfn]
    exact pderivE4_comp_coord0 q ((Real.hasDerivAt_log hq.ne').const_mul (1 / 3 : ℝ)) α
  have hpdi : ∀ (i : Fin 3) (α : Fin 4),
      pderivE4 α (fun y => kasnerSyncToLogMap4 y (spatialIdx4 i)) q =
        if α = spatialIdx4 i then 1 else 0 := by
    intro i α
    have hfn : (fun y : SpacetimePt4 => kasnerSyncToLogMap4 y (spatialIdx4 i)) =
        fun y => y (spatialIdx4 i) := by
      funext y; fin_cases i <;> simp [kasnerSyncToLogMap4, mkSpacetimePt4, spatialPart4, spatialIdx4]
    rw [hfn, pderivE4_coord_self]
    by_cases h : α = spatialIdx4 i <;> simp [h, eq_comm]
  have hpd1 : ∀ α : Fin 4, pderivE4 α (fun y => kasnerSyncToLogMap4 y 1) q = if α = 1 then 1 else 0 :=
    hpdi 0
  have hpd2 : ∀ α : Fin 4, pderivE4 α (fun y => kasnerSyncToLogMap4 y 2) q = if α = 2 then 1 else 0 :=
    hpdi 1
  have hpd3 : ∀ α : Fin 4, pderivE4 α (fun y => kasnerSyncToLogMap4 y 3) q = if α = 3 then 1 else 0 :=
    hpdi 2
  ext α β
  revert α β
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
  all_goals
    dsimp only [pullbackSym2Field4, jacMatrix4, Matrix.of_apply, kasnerLogMetric4,
      diagonalTimeMetric4, kasnerPositiveSyncMetric4, kasnerScale4]
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      hpd0, hpd1, hpd2, hpd3, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  · have hs0 : kasnerSyncToLogMap4 q 0 = (1 / 3 : ℝ) * Real.log (q 0) := by
      simp [kasnerSyncToLogMap4, mkSpacetimePt4]
    rw [hs0]
    have hne : q 0 ≠ 0 := hq.ne'
    have hexp : Real.exp (3 * ((1 / 3 : ℝ) * Real.log (q 0))) = q 0 := by
      have h1 : 3 * ((1 / 3 : ℝ) * Real.log (q 0)) = Real.log (q 0) := by ring
      rw [h1, Real.exp_log hq]
    rw [hexp]; field_simp [hne]
  · have hs0 : kasnerSyncToLogMap4 q 0 = (1 / 3 : ℝ) * Real.log (q 0) := by
      simp [kasnerSyncToLogMap4, mkSpacetimePt4]
    rw [hs0, Real.rpow_def_of_pos hq, ← Real.exp_nat_mul]
    congr 1; ring
  · have hs0 : kasnerSyncToLogMap4 q 0 = (1 / 3 : ℝ) * Real.log (q 0) := by
      simp [kasnerSyncToLogMap4, mkSpacetimePt4]
    rw [hs0, Real.rpow_def_of_pos hq, ← Real.exp_nat_mul]
    congr 1; ring
  · have hs0 : kasnerSyncToLogMap4 q 0 = (1 / 3 : ℝ) * Real.log (q 0) := by
      simp [kasnerSyncToLogMap4, mkSpacetimePt4]
    rw [hs0, Real.rpow_def_of_pos hq, ← Real.exp_nat_mul]
    congr 1; ring

def kasnerChristoffelVal4 (s : ℝ) (ρ α β : Fin 4) : ℝ :=
  if ρ = 0 ∧ α = 0 ∧ β = 0 then 3
  else if ρ = 0 ∧ α = 1 ∧ β = 1 then - (1 / 9 : ℝ) * Real.exp (-8 * s)
  else if ρ = 0 ∧ ((α = 2 ∧ β = 2) ∨ (α = 3 ∧ β = 3)) then (2 / 9 : ℝ) * Real.exp (-2 * s)
  else if ρ = 1 ∧ ((α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0)) then -1
  else if (ρ = 2 ∧ ((α = 0 ∧ β = 2) ∨ (α = 2 ∧ β = 0))) ∨
          (ρ = 3 ∧ ((α = 0 ∧ β = 3) ∨ (α = 3 ∧ β = 0))) then 2
  else 0

private lemma kasnerScale4_hasDerivAt (μ : Fin 4) (s : ℝ) :
    HasDerivAt (kasnerScale4 μ)
      (if μ = 0 then 9 * Real.exp (3 * s)
       else if μ = 1 then - Real.exp (- s)
       else 2 * Real.exp (2 * s)) s := by
  by_cases h0 : μ = 0
  · subst h0; simp only [↓reduceIte]
    have h1 : HasDerivAt (fun y => 3 * Real.exp (3 * y)) (3 * (Real.exp (3 * s) * (3 * 1))) s :=
      (((hasDerivAt_id' s).const_mul (3 : ℝ)).exp).const_mul (3 : ℝ)
    have hfn : kasnerScale4 0 = fun y => 3 * Real.exp (3 * y) := by funext y; simp [kasnerScale4]
    rw [hfn]; convert h1 using 1; ring
  · by_cases h1 : μ = 1
    · subst h1; simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
      have hd : HasDerivAt (fun y => Real.exp (- y)) (Real.exp (- s) * (-1)) s :=
        (hasDerivAt_id' s).neg.exp
      have hfn : kasnerScale4 1 = fun y => Real.exp (- y) := by funext y; simp [kasnerScale4]
      rw [hfn]; convert hd using 1; ring
    · simp only [h0, h1, ↓reduceIte]
      have hd : HasDerivAt (fun y => Real.exp (2 * y)) (Real.exp (2 * s) * (2 * 1)) s :=
        ((hasDerivAt_id' s).const_mul (2 : ℝ)).exp
      have hfn : kasnerScale4 μ = fun y => Real.exp (2 * y) := by
        funext y; simp [kasnerScale4, h0, h1]
      rw [hfn]; convert hd using 1; ring

lemma christoffel4_kasnerLogMetric4 (q : SpacetimePt4) (ρ α β : Fin 4) :
    christoffel4 kasnerLogMetric4 q ρ α β = kasnerChristoffelVal4 (q 0) ρ α β := by
  have hinv := diagonalTimeMetric4_inv_at (a := kasnerScale4) (q := q)
    (fun μ => kasnerScale4_pos μ (q 0))
  have hpd_g : ∀ γ μ ν : Fin 4,
      pderivE4 γ (fun p => kasnerLogMetric4 p μ ν) q =
        if γ = 0 ∧ μ = ν then
          (if μ = 0 then -54 * Real.exp (6 * q 0)
           else if μ = 1 then -2 * Real.exp (-2 * q 0)
           else 4 * Real.exp (4 * q 0))
        else 0 := by
    intro γ μ ν
    by_cases hμν : μ = ν
    · subst hμν
      by_cases h0 : μ = 0
      · subst h0
        have hfn : (fun p : SpacetimePt4 => kasnerLogMetric4 p 0 0) =
            fun p => - ((kasnerScale4 0 (p 0)) ^ 2) := by
          funext p; simp [kasnerLogMetric4, diagonalTimeMetric4]
        have hd0 : HasDerivAt (fun y => - ((kasnerScale4 0 y) ^ 2))
            (- (2 * kasnerScale4 0 (q 0) ^ (2 - 1) * (9 * Real.exp (3 * q 0)))) (q 0) := by
          have h := kasnerScale4_hasDerivAt 0 (q 0)
          simp only [↓reduceIte] at h
          exact (h.pow 2).neg
        rw [hfn, pderivE4_comp_coord0 q hd0 γ]
        by_cases hγ : γ = 0
        · simp only [hγ, and_self, ↓reduceIte, kasnerScale4]
          have he : Real.exp (3 * q 0) * Real.exp (3 * q 0) = Real.exp (6 * q 0) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination -54 * he
        · simp [hγ]
      · by_cases h1 : μ = 1
        · subst h1
          have hfn : (fun p : SpacetimePt4 => kasnerLogMetric4 p 1 1) =
              fun p => (kasnerScale4 1 (p 0)) ^ 2 := by
            funext p; simp [kasnerLogMetric4, diagonalTimeMetric4]
          have hd1 : HasDerivAt (fun y => (kasnerScale4 1 y) ^ 2)
              (2 * kasnerScale4 1 (q 0) ^ (2 - 1) * (- Real.exp (- q 0))) (q 0) := by
            have h := kasnerScale4_hasDerivAt 1 (q 0)
            simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at h
            exact h.pow 2
          rw [hfn, pderivE4_comp_coord0 q hd1 γ]
          by_cases hγ : γ = 0
          · simp only [hγ, and_self, ↓reduceIte, Fin.isValue, Fin.reduceEq, kasnerScale4]
            have he : Real.exp (- q 0) * Real.exp (- q 0) = Real.exp (-2 * q 0) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination -2 * he
          · simp [hγ]
        · have hfn : (fun p : SpacetimePt4 => kasnerLogMetric4 p μ μ) =
              fun p => (kasnerScale4 μ (p 0)) ^ 2 := by
            funext p; simp [kasnerLogMetric4, diagonalTimeMetric4, h0]
          have hd2 : HasDerivAt (fun y => (kasnerScale4 μ y) ^ 2)
              (2 * kasnerScale4 μ (q 0) ^ (2 - 1) * (2 * Real.exp (2 * q 0))) (q 0) := by
            have h := kasnerScale4_hasDerivAt μ (q 0)
            simp only [h0, h1, ↓reduceIte] at h
            exact h.pow 2
          rw [hfn, pderivE4_comp_coord0 q hd2 γ]
          by_cases hγ : γ = 0
          · simp only [hγ, h0, h1, and_self, ↓reduceIte, kasnerScale4]
            have he : Real.exp (2 * q 0) * Real.exp (2 * q 0) = Real.exp (4 * q 0) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination 4 * he
          · simp [hγ]
    · have hfn : (fun p : SpacetimePt4 => kasnerLogMetric4 p μ ν) = fun _ => 0 := by
        funext p; simp [kasnerLogMetric4, diagonalTimeMetric4, Matrix.diagonal_apply_ne _ hμν]
      have hp0 : pderivE4 γ (fun _ : SpacetimePt4 => (0 : ℝ)) q = 0 := by dsimp [pderivE4]; simp
      rw [hfn, hp0]; simp [hμν]
  unfold christoffel4
  rw [show kasnerLogMetric4 = diagonalTimeMetric4 kasnerScale4 from rfl, hinv,
    Finset.sum_eq_single ρ]
  · simp only [Matrix.diagonal_apply_eq]
    dsimp only [kasnerLogMetric4] at hpd_g
    rw [hpd_g α β ρ, hpd_g β α ρ, hpd_g ρ α β]
    have hv : Real.exp (- q 0) ≠ 0 := (Real.exp_pos (- q 0)).ne'
    have hpos3 : Real.exp (3 * q 0) = ((Real.exp (- q 0)) ^ 3)⁻¹ := exp_pos_nat_eq_inv_pow (q 0) 3
    have hpos2 : Real.exp (2 * q 0) = ((Real.exp (- q 0)) ^ 2)⁻¹ := exp_pos_nat_eq_inv_pow (q 0) 2
    have hpos4 : Real.exp (4 * q 0) = ((Real.exp (- q 0)) ^ 4)⁻¹ := exp_pos_nat_eq_inv_pow (q 0) 4
    have hpos6 : Real.exp (6 * q 0) = ((Real.exp (- q 0)) ^ 6)⁻¹ := exp_pos_nat_eq_inv_pow (q 0) 6
    have hneg2 : Real.exp (-2 * q 0) = (Real.exp (- q 0)) ^ 2 := exp_neg_nat_eq_pow (q 0) 2
    have hneg8 : Real.exp (-8 * q 0) = (Real.exp (- q 0)) ^ 8 := exp_neg_nat_eq_pow (q 0) 8
    have hneg1 : Real.exp (- q 0) = Real.exp (- q 0) := rfl
    revert ρ α β
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_
    all_goals
      dsimp only [kasnerScale4, kasnerChristoffelVal4]
      simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
        or_true, or_false,
        add_zero, zero_add, sub_zero, zero_sub, mul_zero,
        hpos3, hpos2, hpos4, hpos6, hneg2, hneg8]
      try (field_simp [hv]; try ring)
  · intro σ _ hne; simp [Matrix.diagonal_apply_ne _ (Ne.symm hne)]
  · intro h; exact (h (Finset.mem_univ ρ)).elim

private def kasnerChristoffelDerivVal4 (s : ℝ) (ρ α β : Fin 4) : ℝ :=
  if ρ = 0 ∧ α = 1 ∧ β = 1 then (8 / 9 : ℝ) * Real.exp (-8 * s)
  else if ρ = 0 ∧ ((α = 2 ∧ β = 2) ∨ (α = 3 ∧ β = 3)) then - (4 / 9 : ℝ) * Real.exp (-2 * s)
  else 0

private lemma pderivE4_christoffel4_kasnerLogMetric4
    (q : SpacetimePt4) (γ ρ α β : Fin 4) :
    pderivE4 γ (fun p => christoffel4 kasnerLogMetric4 p ρ α β) q =
      if γ = 0 then kasnerChristoffelDerivVal4 (q 0) ρ α β else 0 := by
  have hfn : (fun p => christoffel4 kasnerLogMetric4 p ρ α β) =
      fun p => kasnerChristoffelVal4 (p 0) ρ α β :=
    funext fun p => christoffel4_kasnerLogMetric4 p ρ α β
  rw [hfn]
  have hd : HasDerivAt (fun s => kasnerChristoffelVal4 s ρ α β)
      (kasnerChristoffelDerivVal4 (q 0) ρ α β) (q 0) := by
    by_cases h11 : ρ = 0 ∧ α = 1 ∧ β = 1
    · rcases h11 with ⟨rfl, rfl, rfl⟩
      have h1 : HasDerivAt (fun s => -(1 / 9 : ℝ) * Real.exp (-8 * s))
          (-(1 / 9 : ℝ) * (Real.exp (-8 * q 0) * (-8 * 1))) (q 0) :=
        (((hasDerivAt_id' (q 0)).const_mul (-8 : ℝ)).exp).const_mul (-(1 / 9 : ℝ))
      have heq : (fun s => kasnerChristoffelVal4 s 0 1 1) =
          fun s => -(1 / 9 : ℝ) * Real.exp (-8 * s) := by
        funext s; simp [kasnerChristoffelVal4]
      have hdval : kasnerChristoffelDerivVal4 (q 0) 0 1 1 =
          (8 / 9 : ℝ) * Real.exp (-8 * q 0) := by
        simp [kasnerChristoffelDerivVal4]
      rw [heq, hdval]; convert h1 using 1; ring
    · by_cases h23 : ρ = 0 ∧ ((α = 2 ∧ β = 2) ∨ (α = 3 ∧ β = 3))
      · have h1 : HasDerivAt (fun s => (2 / 9 : ℝ) * Real.exp (-2 * s))
            ((2 / 9 : ℝ) * (Real.exp (-2 * q 0) * (-2 * 1))) (q 0) :=
          (((hasDerivAt_id' (q 0)).const_mul (-2 : ℝ)).exp).const_mul (2 / 9 : ℝ)
        rcases h23 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have heq : (fun s => kasnerChristoffelVal4 s 0 2 2) =
              fun s => (2 / 9 : ℝ) * Real.exp (-2 * s) := by
            funext s; simp [kasnerChristoffelVal4]
          have hdval : kasnerChristoffelDerivVal4 (q 0) 0 2 2 =
              -(4 / 9 : ℝ) * Real.exp (-2 * q 0) := by
            simp [kasnerChristoffelDerivVal4]
          rw [heq, hdval]; convert h1 using 1; ring
        · have heq : (fun s => kasnerChristoffelVal4 s 0 3 3) =
              fun s => (2 / 9 : ℝ) * Real.exp (-2 * s) := by
            funext s; simp [kasnerChristoffelVal4]
          have hdval : kasnerChristoffelDerivVal4 (q 0) 0 3 3 =
              -(4 / 9 : ℝ) * Real.exp (-2 * q 0) := by
            simp [kasnerChristoffelDerivVal4]
          rw [heq, hdval]; convert h1 using 1; ring
      · have heq : (fun s => kasnerChristoffelVal4 s ρ α β) =
            fun _ => kasnerChristoffelVal4 0 ρ α β := by
          funext s; simp [kasnerChristoffelVal4, h11, h23]
        have hdval : kasnerChristoffelDerivVal4 (q 0) ρ α β = 0 := by
          simp [kasnerChristoffelDerivVal4, h11, h23]
        rw [heq, hdval]
        exact hasDerivAt_const (q 0) _
  exact pderivE4_comp_coord0 q hd γ

/-- `kasnerLogMetric4` is genuinely non-flat: `R^0_{101}(q) = (4 / 9) e^{-8 q⁰} ≠ 0` everywhere. -/
lemma riemann4_kasnerLogMetric4_0101 (q : SpacetimePt4) :
    riemann4 kasnerLogMetric4 q 0 1 0 1 = (4 / 9 : ℝ) * Real.exp (-8 * q 0) ∧
    riemann4 kasnerLogMetric4 q 0 1 0 1 ≠ 0 := by
  have hval : riemann4 kasnerLogMetric4 q 0 1 0 1 = (4 / 9 : ℝ) * Real.exp (-8 * q 0) := by
    unfold riemann4
    rw [pderivE4_christoffel4_kasnerLogMetric4, pderivE4_christoffel4_kasnerLogMetric4]
    simp_rw [christoffel4_kasnerLogMetric4]
    dsimp only [kasnerChristoffelDerivVal4, kasnerChristoffelVal4]
    simp only [Fin.sum_univ_four, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_false, false_or]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  positivity

/-- `kasnerLogMetric4` satisfies the exact 4D Einstein vacuum field equations `Ric^{(4)}(g) = 0`
on all of `ℝ^{1+3}`. -/
lemma satisfiesEinsteinVacuum4_kasnerLogMetric4 :
    SatisfiesEinsteinVacuum4 kasnerLogMetric4 Set.univ where
  lorentzian := diagonalTimeMetric4_isLorentzian kasnerScale4_pos
  ricci_eq_zero q _ α β := by
    unfold ricci4 riemann4
    simp_rw [pderivE4_christoffel4_kasnerLogMetric4, christoffel4_kasnerLogMetric4]
    revert α β
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
    all_goals
      dsimp only [kasnerChristoffelDerivVal4, kasnerChristoffelVal4]
      simp only [Fin.sum_univ_four, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        and_self, and_false, false_and, or_true, or_false, false_or]
      ring

/-- Exact Kretschmann curvature scalar of `kasnerLogMetric4`:
`K(q) = R_{τσαβ} R^{τσαβ} = (64 / 27) e^{-12 q⁰} > 0`. -/
lemma kretschmann4_kasnerLogMetric4 (q : SpacetimePt4) :
    kretschmann4 kasnerLogMetric4 q = (64 / 27 : ℝ) * Real.exp (-12 * q 0) := by
  let s := q 0
  have hinv := diagonalTimeMetric4_inv_at (a := kasnerScale4) (q := q)
    (fun μ => kasnerScale4_pos μ (q 0))
  have hrcov : ∀ τ σ α β : Fin 4,
      riemannCov4 kasnerLogMetric4 q τ σ α β =
        kasnerLogMetric4 q τ τ * riemann4 kasnerLogMetric4 q τ σ α β := by
    intro τ σ α β
    unfold riemannCov4
    rw [Finset.sum_eq_single τ]
    · intro ρ _ hne
      dsimp [kasnerLogMetric4, diagonalTimeMetric4]
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hne), zero_mul]
    · intro h; exact (h (Finset.mem_univ τ)).elim
  -- Collapse primed indices `τ', σ', α', β'` using diagonality of `(kasnerLogMetric4 q)⁻¹`.
  have hcollapse :
      kretschmann4 kasnerLogMetric4 q =
        ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          (kasnerLogMetric4 q)⁻¹ τ τ * (kasnerLogMetric4 q)⁻¹ σ σ *
            (kasnerLogMetric4 q)⁻¹ α α * (kasnerLogMetric4 q)⁻¹ β β *
            (riemannCov4 kasnerLogMetric4 q τ σ α β) ^ 2 := by
    unfold kretschmann4
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single τ]
    · rw [Finset.sum_eq_single σ]
      · rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single β]
          · ring
          · intro β' _ hne
            rw [show kasnerLogMetric4 = diagonalTimeMetric4 kasnerScale4 from rfl, hinv,
              Matrix.diagonal_apply_ne _ (Ne.symm hne)]
            ring
          · intro h; exact (h (Finset.mem_univ β)).elim
        · intro α' _ hne
          refine Finset.sum_eq_zero fun β' _ => ?_
          rw [show kasnerLogMetric4 = diagonalTimeMetric4 kasnerScale4 from rfl, hinv,
            Matrix.diagonal_apply_ne _ (Ne.symm hne)]
          ring
        · intro h; exact (h (Finset.mem_univ α)).elim
      · intro σ' _ hne
        refine Finset.sum_eq_zero fun α' _ => Finset.sum_eq_zero fun β' _ => ?_
        rw [show kasnerLogMetric4 = diagonalTimeMetric4 kasnerScale4 from rfl, hinv,
          Matrix.diagonal_apply_ne _ (Ne.symm hne)]
        ring
      · intro h; exact (h (Finset.mem_univ σ)).elim
    · intro τ' _ hne
      refine Finset.sum_eq_zero fun σ' _ => Finset.sum_eq_zero fun α' _ =>
        Finset.sum_eq_zero fun β' _ => ?_
      rw [show kasnerLogMetric4 = diagonalTimeMetric4 kasnerScale4 from rfl, hinv,
        Matrix.diagonal_apply_ne _ (Ne.symm hne)]
      ring
    · intro h; exact (h (Finset.mem_univ τ)).elim
  rw [hcollapse]
  simp_rw [hrcov]
  unfold riemann4
  simp_rw [pderivE4_christoffel4_kasnerLogMetric4, christoffel4_kasnerLogMetric4]
  rw [show kasnerLogMetric4 = diagonalTimeMetric4 kasnerScale4 from rfl, hinv]
  dsimp only [diagonalTimeMetric4]
  have hv : Real.exp (-s) ≠ 0 := (Real.exp_pos (-s)).ne'
  have hpos3 : Real.exp (3 * s) = ((Real.exp (-s)) ^ 3)⁻¹ := exp_pos_nat_eq_inv_pow s 3
  have hpos2 : Real.exp (2 * s) = ((Real.exp (-s)) ^ 2)⁻¹ := exp_pos_nat_eq_inv_pow s 2
  have hneg2 : Real.exp (-2 * s) = (Real.exp (-s)) ^ 2 := exp_neg_nat_eq_pow s 2
  have hneg8 : Real.exp (-8 * s) = (Real.exp (-s)) ^ 8 := exp_neg_nat_eq_pow s 8
  have hneg12 : Real.exp (-12 * s) = (Real.exp (-s)) ^ 12 := exp_neg_nat_eq_pow s 12
  change _ = (64 / 27 : ℝ) * Real.exp (-12 * s)
  -- Evaluate each of the 4 `τ` outer summands separately to keep expressions tiny.
  rw [Fin.sum_univ_four]
  have hτ0 : (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) 0 0 *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) σ σ *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) α α *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) β β *
      ((Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -(kasnerScale4 0 s) ^ 2 else (kasnerScale4 μ s) ^ 2) 0 0 *
        (((if α = 0 then kasnerChristoffelDerivVal4 s 0 β σ else 0) -
          (if β = 0 then kasnerChristoffelDerivVal4 s 0 α σ else 0)) +
         ∑ μ : Fin 4,
           (kasnerChristoffelVal4 s 0 α μ * kasnerChristoffelVal4 s μ β σ -
            kasnerChristoffelVal4 s 0 β μ * kasnerChristoffelVal4 s μ α σ))) ^ 2) =
      (16 / 27 : ℝ) * (Real.exp (-s)) ^ 12 := by
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply_eq, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      kasnerScale4, kasnerChristoffelDerivVal4, kasnerChristoffelVal4,
      and_self, and_false, false_and, or_false, false_or,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      hpos3, hpos2, hneg2, hneg8]
    field_simp [hv]; ring
  have hτ1 : (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) 1 1 *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) σ σ *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) α α *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) β β *
      ((Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -(kasnerScale4 0 s) ^ 2 else (kasnerScale4 μ s) ^ 2) 1 1 *
        (((if α = 0 then kasnerChristoffelDerivVal4 s 1 β σ else 0) -
          (if β = 0 then kasnerChristoffelDerivVal4 s 1 α σ else 0)) +
         ∑ μ : Fin 4,
           (kasnerChristoffelVal4 s 1 α μ * kasnerChristoffelVal4 s μ β σ -
            kasnerChristoffelVal4 s 1 β μ * kasnerChristoffelVal4 s μ α σ))) ^ 2) =
      (16 / 27 : ℝ) * (Real.exp (-s)) ^ 12 := by
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply_eq, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      kasnerScale4, kasnerChristoffelDerivVal4, kasnerChristoffelVal4,
      and_self, and_false, false_and, or_false, false_or,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      hpos3, hpos2, hneg2, hneg8]
    field_simp [hv]; ring
  have hτ2 : (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) 2 2 *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) σ σ *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) α α *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) β β *
      ((Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -(kasnerScale4 0 s) ^ 2 else (kasnerScale4 μ s) ^ 2) 2 2 *
        (((if α = 0 then kasnerChristoffelDerivVal4 s 2 β σ else 0) -
          (if β = 0 then kasnerChristoffelDerivVal4 s 2 α σ else 0)) +
         ∑ μ : Fin 4,
           (kasnerChristoffelVal4 s 2 α μ * kasnerChristoffelVal4 s μ β σ -
            kasnerChristoffelVal4 s 2 β μ * kasnerChristoffelVal4 s μ α σ))) ^ 2) =
      (16 / 27 : ℝ) * (Real.exp (-s)) ^ 12 := by
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply_eq, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      kasnerScale4, kasnerChristoffelDerivVal4, kasnerChristoffelVal4,
      and_self, and_false, false_and, or_false, false_or,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      hpos3, hpos2, hneg2, hneg8]
    field_simp [hv]; ring
  have hτ3 : (∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) 3 3 *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) σ σ *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) α α *
      (Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -((kasnerScale4 0 s) ^ 2)⁻¹ else ((kasnerScale4 μ s) ^ 2)⁻¹) β β *
      ((Matrix.diagonal fun μ : Fin 4 =>
        if μ = 0 then -(kasnerScale4 0 s) ^ 2 else (kasnerScale4 μ s) ^ 2) 3 3 *
        (((if α = 0 then kasnerChristoffelDerivVal4 s 3 β σ else 0) -
          (if β = 0 then kasnerChristoffelDerivVal4 s 3 α σ else 0)) +
         ∑ μ : Fin 4,
           (kasnerChristoffelVal4 s 3 α μ * kasnerChristoffelVal4 s μ β σ -
            kasnerChristoffelVal4 s 3 β μ * kasnerChristoffelVal4 s μ α σ))) ^ 2) =
      (16 / 27 : ℝ) * (Real.exp (-s)) ^ 12 := by
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply_eq, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      kasnerScale4, kasnerChristoffelDerivVal4, kasnerChristoffelVal4,
      and_self, and_false, false_and, or_false, false_or,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      hpos3, hpos2, hneg2, hneg8]
    field_simp [hv]; ring
  rw [hτ0, hτ1, hτ2, hτ3, hneg12]
  ring

/-- Non-flat 4D Kasner `(-1/3, 2/3, 2/3)` vacuum Cauchy development on `ℝ^{1+3}`
(with Cauchy hypersurface `{s = 0}`, corresponding to synchronous proper time `t = 1`). -/
def kasnerDevelopment4 : VacuumDevelopment4 SpacetimePt4 :=
  mkDiagonalSingleChartDevelopment4 kasnerScale4
    kasnerScale4_contDiff
    kasnerScale4_pos
    satisfiesEinsteinVacuum4_kasnerLogMetric4
    kasnerScale4_speed

/-- Non-flat 4D Kasner `(-1/3, 2/3, 2/3)` development `(ℝ^{1+3}, kasnerDevelopment4)` satisfies
`IsMaximalVacuumDevelopment4`: any smooth geodesic `q_M : (-δ₀, t_end) → ℝ^{1+3}` (`t_end > 0`)
with bounded Kretschmann scalar `(64/27) e^{-12 q_M(r)⁰} ≤ K_max` stays uniformly bounded away
from `s → -∞` (`t → 0⁺`), so Killing-momentum and geodesic-energy conservation keep `(q_M, q_M')`
inside a fixed compact ball on `[0, t_end)`, extending `q_M` smoothly past `t_end`. -/
theorem kasnerDevelopment4_isMaximal :
    IsMaximalVacuumDevelopment4 kasnerDevelopment4 := by
  refine isMaximalVacuumDevelopment4_of_singleChart_geodesic_kretschmann
    kasnerDevelopment4 (show kasnerDevelopment4.atlas = singleChartAtlas4 from rfl) ?_
  intro δ₀ t_end K_max hδ₀ ht_end q_M hq_cd hq_kret hq_ode
  have hg₀_eq : kasnerDevelopment4.gChart (OpenPartialHomeomorph.refl SpacetimePt4) =
      kasnerLogMetric4 := rfl
  rw [hg₀_eq] at hq_kret hq_ode ⊢
  -- Step 1: Lower bound `s_min ≤ q_M r 0` from `kretschmann4_kasnerLogMetric4`.
  let s_min : ℝ := - (1 / 12 : ℝ) * Real.log (max K_max 1)
  have hs_min_le : ∀ r ∈ Ioo (-δ₀) t_end, s_min ≤ q_M r 0 := by
    intro r hr
    have hk := hq_kret r hr
    rw [kretschmann4_kasnerLogMetric4] at hk
    have hexp_pos : 0 < Real.exp (-12 * q_M r 0) := Real.exp_pos _
    have hexp_le : Real.exp (-12 * q_M r 0) ≤ max K_max 1 := by
      have h1 : Real.exp (-12 * q_M r 0) ≤ (64 / 27 : ℝ) * Real.exp (-12 * q_M r 0) := by
        linarith
      exact le_trans h1 (le_trans hk (le_max_left _ _))
    have hlog_le : -12 * q_M r 0 ≤ Real.log (max K_max 1) := by
      have h1 := Real.log_le_log hexp_pos hexp_le
      rwa [Real.log_exp] at h1
    dsimp only [s_min]
    linarith
  -- Step 2: Coordinate velocities `v μ r` and explicit Kasner geodesic ODEs on `Ioo (-δ₀) t_end`.
  let v : Fin 4 → ℝ → ℝ := fun μ r => deriv (fun τ => q_M τ μ) r
  have hq_μ_c2 : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun τ => q_M τ μ) (Ioo (-δ₀) t_end) :=
    fun μ => ((coordCLM4 μ).contDiff.comp_contDiffOn hq_cd).of_le (by simp)
  have hv_c1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (v μ) (Ioo (-δ₀) t_end) := fun μ =>
    ((hq_μ_c2 μ).derivWithin isOpen_Ioo.uniqueDiffOn (m := 1) (by norm_num)).congr
      fun s hs => (derivWithin_of_isOpen isOpen_Ioo hs).symm
  have hd_q : ∀ r ∈ Ioo (-δ₀) t_end, ∀ μ : Fin 4,
      HasDerivAt (fun τ => q_M τ μ) (v μ r) r := fun r hr μ =>
    (((hq_μ_c2 μ).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
  have hd_v : ∀ r ∈ Ioo (-δ₀) t_end, ∀ μ : Fin 4,
      HasDerivAt (v μ) (deriv (v μ) r) r := fun r hr μ =>
    (((hv_c1 μ).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
  have hode_eval : ∀ r ∈ Ioo (-δ₀) t_end,
      deriv (v 0) r =
        - 3 * (v 0 r) ^ 2 + (1 / 9 : ℝ) * Real.exp (-8 * q_M r 0) * (v 1 r) ^ 2 -
          (2 / 9 : ℝ) * Real.exp (-2 * q_M r 0) * (v 2 r) ^ 2 -
          (2 / 9 : ℝ) * Real.exp (-2 * q_M r 0) * (v 3 r) ^ 2 ∧
      deriv (v 1) r = 2 * v 0 r * v 1 r ∧
      deriv (v 2) r = - 4 * v 0 r * v 2 r ∧
      deriv (v 3) r = - 4 * v 0 r * v 3 r := by
    intro r hr
    have ho0 := hq_ode r hr 0
    have ho1 := hq_ode r hr 1
    have ho2 := hq_ode r hr 2
    have ho3 := hq_ode r hr 3
    simp_rw [christoffel4_kasnerLogMetric4] at ho0 ho1 ho2 ho3
    dsimp only [kasnerChristoffelVal4] at ho0 ho1 ho2 ho3
    simp only [Fin.sum_univ_four, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_false, false_or,
      zero_mul, add_zero, zero_add] at ho0 ho1 ho2 ho3
    change deriv (v 0) r + _ = 0 at ho0
    change deriv (v 1) r + _ = 0 at ho1
    change deriv (v 2) r + _ = 0 at ho2
    change deriv (v 3) r + _ = 0 at ho3
    refine ⟨by linear_combination ho0, by linear_combination ho1,
      by linear_combination ho2, by linear_combination ho3⟩
  -- Step 3: Constant-on-`[0, t_end)` helper and the 4 exact Kasner conservation laws.
  have hconst_on : ∀ (f : ℝ → ℝ),
      (∀ τ ∈ Ioo (-δ₀) t_end, HasDerivAt f 0 τ) →
      ∀ r ∈ Ico (0 : ℝ) t_end, f r = f 0 := by
    intro f hf_d0 r hr
    have hsub : Icc 0 r ⊆ Ioo (-δ₀) t_end := fun τ hτ =>
      ⟨by linarith [hτ.1], lt_of_le_of_lt hτ.2 hr.2⟩
    have hf_cont : ContinuousOn f (Icc 0 r) := fun τ hτ =>
      (hf_d0 τ (hsub hτ)).continuousAt.continuousWithinAt
    have hmem_sub : ∀ τ ∈ interior (Icc 0 r), τ ∈ Ioo (-δ₀) t_end := by
      intro τ hτ
      rw [interior_Icc] at hτ
      exact hsub ⟨hτ.1.le, hτ.2.le⟩
    have hanti : AntitoneOn f (Icc 0 r) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hf_cont
        (fun τ hτ => (hf_d0 τ (hmem_sub τ hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by rw [(hf_d0 τ (hmem_sub τ hτ)).deriv])
    have hmono : MonotoneOn f (Icc 0 r) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hf_cont
        (fun τ hτ => (hf_d0 τ (hmem_sub τ hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by rw [(hf_d0 τ (hmem_sub τ hτ)).deriv])
    exact le_antisymm
      (hanti ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1)
      (hmono ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1)
  let P₁ : ℝ → ℝ := fun r => v 1 r * Real.exp (-2 * q_M r 0)
  let P₂ : ℝ → ℝ := fun r => v 2 r * Real.exp (4 * q_M r 0)
  let P₃ : ℝ → ℝ := fun r => v 3 r * Real.exp (4 * q_M r 0)
  let E_geo : ℝ → ℝ := fun r =>
    - 9 * Real.exp (6 * q_M r 0) * (v 0 r) ^ 2 +
      Real.exp (-2 * q_M r 0) * (v 1 r) ^ 2 +
      Real.exp (4 * q_M r 0) * (v 2 r) ^ 2 +
      Real.exp (4 * q_M r 0) * (v 3 r) ^ 2
  have hP₁_eq : ∀ r ∈ Ico (0 : ℝ) t_end, P₁ r = P₁ 0 := hconst_on P₁ fun τ hτ => by
    have hd : HasDerivAt P₁
        (deriv (v 1) τ * Real.exp (-2 * q_M τ 0) +
          v 1 τ * (Real.exp (-2 * q_M τ 0) * (-2 * v 0 τ))) τ :=
      (hd_v τ hτ 1).mul (((hd_q τ hτ 0).const_mul (-2 : ℝ)).exp)
    have hzero : deriv (v 1) τ * Real.exp (-2 * q_M τ 0) +
        v 1 τ * (Real.exp (-2 * q_M τ 0) * (-2 * v 0 τ)) = 0 := by
      rw [(hode_eval τ hτ).2.1]; ring
    rwa [hzero] at hd
  have hP₂_eq : ∀ r ∈ Ico (0 : ℝ) t_end, P₂ r = P₂ 0 := hconst_on P₂ fun τ hτ => by
    have hd : HasDerivAt P₂
        (deriv (v 2) τ * Real.exp (4 * q_M τ 0) +
          v 2 τ * (Real.exp (4 * q_M τ 0) * (4 * v 0 τ))) τ :=
      (hd_v τ hτ 2).mul (((hd_q τ hτ 0).const_mul (4 : ℝ)).exp)
    have hzero : deriv (v 2) τ * Real.exp (4 * q_M τ 0) +
        v 2 τ * (Real.exp (4 * q_M τ 0) * (4 * v 0 τ)) = 0 := by
      rw [(hode_eval τ hτ).2.2.1]; ring
    rwa [hzero] at hd
  have hP₃_eq : ∀ r ∈ Ico (0 : ℝ) t_end, P₃ r = P₃ 0 := hconst_on P₃ fun τ hτ => by
    have hd : HasDerivAt P₃
        (deriv (v 3) τ * Real.exp (4 * q_M τ 0) +
          v 3 τ * (Real.exp (4 * q_M τ 0) * (4 * v 0 τ))) τ :=
      (hd_v τ hτ 3).mul (((hd_q τ hτ 0).const_mul (4 : ℝ)).exp)
    have hzero : deriv (v 3) τ * Real.exp (4 * q_M τ 0) +
        v 3 τ * (Real.exp (4 * q_M τ 0) * (4 * v 0 τ)) = 0 := by
      rw [(hode_eval τ hτ).2.2.2]; ring
    rwa [hzero] at hd
  have hE_eq : ∀ r ∈ Ico (0 : ℝ) t_end, E_geo r = E_geo 0 := hconst_on E_geo fun τ hτ => by
    have hd0_term : HasDerivAt (fun r => -9 * Real.exp (6 * q_M r 0) * (v 0 r) ^ 2)
        ((-9 * (Real.exp (6 * q_M τ 0) * (6 * v 0 τ))) * (v 0 τ) ^ 2 +
          (-9 * Real.exp (6 * q_M τ 0)) * (2 * v 0 τ ^ (2 - 1) * deriv (v 0) τ)) τ :=
      ((((hd_q τ hτ 0).const_mul (6 : ℝ)).exp).const_mul (-9 : ℝ)).mul ((hd_v τ hτ 0).pow 2)
    have hd1_term : HasDerivAt (fun r => Real.exp (-2 * q_M r 0) * (v 1 r) ^ 2)
        ((Real.exp (-2 * q_M τ 0) * (-2 * v 0 τ)) * (v 1 τ) ^ 2 +
          Real.exp (-2 * q_M τ 0) * (2 * v 1 τ ^ (2 - 1) * deriv (v 1) τ)) τ :=
      (((hd_q τ hτ 0).const_mul (-2 : ℝ)).exp).mul ((hd_v τ hτ 1).pow 2)
    have hd2_term : HasDerivAt (fun r => Real.exp (4 * q_M r 0) * (v 2 r) ^ 2)
        ((Real.exp (4 * q_M τ 0) * (4 * v 0 τ)) * (v 2 τ) ^ 2 +
          Real.exp (4 * q_M τ 0) * (2 * v 2 τ ^ (2 - 1) * deriv (v 2) τ)) τ :=
      (((hd_q τ hτ 0).const_mul (4 : ℝ)).exp).mul ((hd_v τ hτ 2).pow 2)
    have hd3_term : HasDerivAt (fun r => Real.exp (4 * q_M r 0) * (v 3 r) ^ 2)
        ((Real.exp (4 * q_M τ 0) * (4 * v 0 τ)) * (v 3 τ) ^ 2 +
          Real.exp (4 * q_M τ 0) * (2 * v 3 τ ^ (2 - 1) * deriv (v 3) τ)) τ :=
      (((hd_q τ hτ 0).const_mul (4 : ℝ)).exp).mul ((hd_v τ hτ 3).pow 2)
    have hd_01 : HasDerivAt
        (fun r => -9 * Real.exp (6 * q_M r 0) * (v 0 r) ^ 2 +
          Real.exp (-2 * q_M r 0) * (v 1 r) ^ 2) _ τ := hd0_term.add hd1_term
    have hd_012 : HasDerivAt
        (fun r => -9 * Real.exp (6 * q_M r 0) * (v 0 r) ^ 2 +
          Real.exp (-2 * q_M r 0) * (v 1 r) ^ 2 +
          Real.exp (4 * q_M r 0) * (v 2 r) ^ 2) _ τ := hd_01.add hd2_term
    have hd_tot : HasDerivAt E_geo _ τ := hd_012.add hd3_term
    obtain ⟨he0, he1, he2, he3⟩ := hode_eval τ hτ
    have hex1 : Real.exp (6 * q_M τ 0) * Real.exp (-8 * q_M τ 0) = Real.exp (-2 * q_M τ 0) := by
      rw [← Real.exp_add]; congr 1; ring
    have hex2 : Real.exp (6 * q_M τ 0) * Real.exp (-2 * q_M τ 0) = Real.exp (4 * q_M τ 0) := by
      rw [← Real.exp_add]; congr 1; ring
    have hzero :
        (((-9 * (Real.exp (6 * q_M τ 0) * (6 * v 0 τ))) * (v 0 τ) ^ 2 +
          (-9 * Real.exp (6 * q_M τ 0)) * (2 * v 0 τ ^ (2 - 1) * deriv (v 0) τ)) +
         ((Real.exp (-2 * q_M τ 0) * (-2 * v 0 τ)) * (v 1 τ) ^ 2 +
          Real.exp (-2 * q_M τ 0) * (2 * v 1 τ ^ (2 - 1) * deriv (v 1) τ)) +
         ((Real.exp (4 * q_M τ 0) * (4 * v 0 τ)) * (v 2 τ) ^ 2 +
          Real.exp (4 * q_M τ 0) * (2 * v 2 τ ^ (2 - 1) * deriv (v 2) τ)) +
         ((Real.exp (4 * q_M τ 0) * (4 * v 0 τ)) * (v 3 τ) ^ 2 +
          Real.exp (4 * q_M τ 0) * (2 * v 3 τ ^ (2 - 1) * deriv (v 3) τ))) = 0 := by
      rw [he0, he1, he2, he3]
      linear_combination
        - 2 * v 0 τ * (v 1 τ) ^ 2 * hex1 +
        4 * v 0 τ * (v 2 τ) ^ 2 * hex2 +
        4 * v 0 τ * (v 3 τ) ^ 2 * hex2
    rwa [hzero] at hd_tot
  -- Step 4: Uniform velocity and position bounds on `Ico 0 t_end`.
  have hv1_expr : ∀ r ∈ Ico (0 : ℝ) t_end, v 1 r = P₁ 0 * Real.exp (2 * q_M r 0) := by
    intro r hr
    have h1 := congrArg (· * Real.exp (2 * q_M r 0)) (hP₁_eq r hr)
    dsimp only [P₁] at h1
    rw [mul_assoc, ← Real.exp_add, show -2 * q_M r 0 + 2 * q_M r 0 = 0 by ring,
      Real.exp_zero, mul_one] at h1
    exact h1
  have hv2_expr : ∀ r ∈ Ico (0 : ℝ) t_end, v 2 r = P₂ 0 * Real.exp (-4 * q_M r 0) := by
    intro r hr
    have h1 := congrArg (· * Real.exp (-4 * q_M r 0)) (hP₂_eq r hr)
    dsimp only [P₂] at h1
    rw [mul_assoc, ← Real.exp_add, show 4 * q_M r 0 + (-4 * q_M r 0) = 0 by ring,
      Real.exp_zero, mul_one] at h1
    exact h1
  have hv3_expr : ∀ r ∈ Ico (0 : ℝ) t_end, v 3 r = P₃ 0 * Real.exp (-4 * q_M r 0) := by
    intro r hr
    have h1 := congrArg (· * Real.exp (-4 * q_M r 0)) (hP₃_eq r hr)
    dsimp only [P₃] at h1
    rw [mul_assoc, ← Real.exp_add, show 4 * q_M r 0 + (-4 * q_M r 0) = 0 by ring,
      Real.exp_zero, mul_one] at h1
    exact h1
  obtain ⟨M₀, hM₀_def⟩ : ∃ x : ℝ, x =
      (1 / 9 : ℝ) * (P₁ 0) ^ 2 * Real.exp (-4 * s_min) +
      (1 / 9 : ℝ) * ((P₂ 0) ^ 2 + (P₃ 0) ^ 2) * Real.exp (-10 * s_min) +
      (1 / 9 : ℝ) * |E_geo 0| * Real.exp (-6 * s_min) + 1 := ⟨_, rfl⟩
  have hM₀_ge1 : 1 ≤ M₀ := by
    rw [hM₀_def]
    have h1 : 0 ≤ (1 / 9 : ℝ) * (P₁ 0) ^ 2 * Real.exp (-4 * s_min) := by positivity
    have h2 : 0 ≤ (1 / 9 : ℝ) * ((P₂ 0) ^ 2 + (P₃ 0) ^ 2) * Real.exp (-10 * s_min) := by positivity
    have h3 : 0 ≤ (1 / 9 : ℝ) * |E_geo 0| * Real.exp (-6 * s_min) := by positivity
    linarith only [h1, h2, h3]
  have hv0_abs_le : ∀ r ∈ Ico (0 : ℝ) t_end, |v 0 r| ≤ M₀ := by
    intro r hr
    have hr_ioo : r ∈ Ioo (-δ₀) t_end := ⟨by linarith only [hr.1, hδ₀], hr.2⟩
    have hs_ge : s_min ≤ q_M r 0 := hs_min_le r hr_ioo
    have hEr := hE_eq r hr
    dsimp only [E_geo] at hEr
    rw [hv1_expr r hr, hv2_expr r hr, hv3_expr r hr] at hEr
    have hmul := congrArg ((1 / 9 : ℝ) * Real.exp (-6 * q_M r 0) * ·) hEr
    have he6 : Real.exp (-6 * q_M r 0) * Real.exp (6 * q_M r 0) = 1 := by
      rw [← Real.exp_add, show -6 * q_M r 0 + 6 * q_M r 0 = 0 by ring, Real.exp_zero]
    have he1 : Real.exp (-6 * q_M r 0) * (Real.exp (-2 * q_M r 0) *
        (Real.exp (2 * q_M r 0) * Real.exp (2 * q_M r 0))) = Real.exp (-4 * q_M r 0) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-6 * q_M r 0) * (Real.exp (4 * q_M r 0) *
        (Real.exp (-4 * q_M r 0) * Real.exp (-4 * q_M r 0))) = Real.exp (-10 * q_M r 0) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hv0_sq_eq : (v 0 r) ^ 2 =
        (1 / 9 : ℝ) * (P₁ 0) ^ 2 * Real.exp (-4 * q_M r 0) +
        (1 / 9 : ℝ) * ((P₂ 0) ^ 2 + (P₃ 0) ^ 2) * Real.exp (-10 * q_M r 0) -
        (1 / 9 : ℝ) * E_geo 0 * Real.exp (-6 * q_M r 0) := by
      linear_combination - hmul - (v 0 r) ^ 2 * he6 +
        (1 / 9 : ℝ) * (P₁ 0) ^ 2 * he1 +
        (1 / 9 : ℝ) * ((P₂ 0) ^ 2 + (P₃ 0) ^ 2) * he2
    have hbd1 : (1 / 9 : ℝ) * (P₁ 0) ^ 2 * Real.exp (-4 * q_M r 0) ≤
        (1 / 9 : ℝ) * (P₁ 0) ^ 2 * Real.exp (-4 * s_min) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs_ge])) (by positivity)
    have hbd2 : (1 / 9 : ℝ) * ((P₂ 0) ^ 2 + (P₃ 0) ^ 2) * Real.exp (-10 * q_M r 0) ≤
        (1 / 9 : ℝ) * ((P₂ 0) ^ 2 + (P₃ 0) ^ 2) * Real.exp (-10 * s_min) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs_ge])) (by positivity)
    have hbd3 : - ((1 / 9 : ℝ) * E_geo 0 * Real.exp (-6 * q_M r 0)) ≤
        (1 / 9 : ℝ) * |E_geo 0| * Real.exp (-6 * s_min) := by
      have ha : - E_geo 0 ≤ |E_geo 0| := neg_le_abs _
      have hb : Real.exp (-6 * q_M r 0) ≤ Real.exp (-6 * s_min) :=
        Real.exp_le_exp.mpr (by linarith only [hs_ge])
      have hc : - E_geo 0 * Real.exp (-6 * q_M r 0) ≤ |E_geo 0| * Real.exp (-6 * q_M r 0) :=
        mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
      have hd : |E_geo 0| * Real.exp (-6 * q_M r 0) ≤ |E_geo 0| * Real.exp (-6 * s_min) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      linarith only [hc, hd]
    have hsq_le_M0 : (v 0 r) ^ 2 ≤ M₀ := by
      rw [hM₀_def]; linarith only [hv0_sq_eq, hbd1, hbd2, hbd3]
    have hM0_sq : M₀ ≤ M₀ ^ 2 := by nlinarith only [hM₀_ge1]
    have hsq_le : (v 0 r) ^ 2 ≤ M₀ ^ 2 := le_trans hsq_le_M0 hM0_sq
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by linarith only [hM₀_ge1]))
  -- Mean-value helper on `[0, r]`.
  have hmvt_coord : ∀ (μ : Fin 4) (B : ℝ), 0 ≤ B →
      (∀ τ ∈ Ico (0 : ℝ) t_end, |v μ τ| ≤ B) →
      ∀ r ∈ Ico (0 : ℝ) t_end, |q_M r μ| ≤ |q_M 0 μ| + B * t_end := by
    intro μ B hB_nn hv_bd r hr
    have hsub : Icc 0 r ⊆ Ioo (-δ₀) t_end := fun τ hτ =>
      ⟨by linarith [hτ.1], lt_of_le_of_lt hτ.2 hr.2⟩
    have hdiff_le := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => q_M τ μ) (s := Icc 0 r) (C := B)
      (fun τ hτ => (hd_q τ (hsub hτ) μ).hasDerivWithinAt)
      (fun τ hτ => by
        rw [Real.norm_eq_abs]
        exact hv_bd τ ⟨hτ.1, lt_of_le_of_lt hτ.2 hr.2⟩)
      (convex_Icc 0 r) ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hr.1] at hdiff_le
    have htri := abs_add_le (q_M 0 μ) (q_M r μ - q_M 0 μ)
    rw [add_sub_cancel] at htri
    have hmul_le : B * r ≤ B * t_end := mul_le_mul_of_nonneg_left hr.2.le hB_nn
    linarith
  obtain ⟨s_max, hs_max_def⟩ : ∃ x : ℝ, x = |q_M 0 0| + M₀ * t_end := ⟨_, rfl⟩
  have hs_max_ge : ∀ r ∈ Ico (0 : ℝ) t_end, q_M r 0 ≤ s_max := fun r hr => by
    rw [hs_max_def]
    exact le_trans (le_abs_self _) (hmvt_coord 0 M₀ (by linarith [hM₀_ge1]) hv0_abs_le r hr)
  obtain ⟨V_max, hV_max_def⟩ : ∃ x : ℝ, x =
      M₀ + |P₁ 0| * Real.exp (2 * s_max) +
      (|P₂ 0| + |P₃ 0|) * Real.exp (-4 * s_min) + 1 := ⟨_, rfl⟩
  have hV_max_pos : 0 < V_max := by
    rw [hV_max_def]
    have h1 : 0 ≤ |P₁ 0| * Real.exp (2 * s_max) := by positivity
    have h2 : 0 ≤ (|P₂ 0| + |P₃ 0|) * Real.exp (-4 * s_min) := by positivity
    linarith [hM₀_ge1]
  have hv_all_le : ∀ μ : Fin 4, ∀ r ∈ Ico (0 : ℝ) t_end, |v μ r| ≤ V_max := by
    have h1 : 0 ≤ |P₁ 0| * Real.exp (2 * s_max) := by positivity
    have h2 : 0 ≤ (|P₂ 0| + |P₃ 0|) * Real.exp (-4 * s_min) := by positivity
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> intro r hr <;> rw [hV_max_def]
    · have h := hv0_abs_le r hr; linarith
    · rw [hv1_expr r hr, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hbd : |P₁ 0| * Real.exp (2 * q_M r 0) ≤ |P₁ 0| * Real.exp (2 * s_max) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs_max_ge r hr])) (abs_nonneg _)
      linarith [hM₀_ge1]
    · have hs_ge : s_min ≤ q_M r 0 := hs_min_le r ⟨by linarith [hr.1], hr.2⟩
      rw [hv2_expr r hr, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hbd : |P₂ 0| * Real.exp (-4 * q_M r 0) ≤ (|P₂ 0| + |P₃ 0|) * Real.exp (-4 * s_min) :=
        le_trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (P₃ 0)]) (Real.exp_pos _).le)
      linarith [hM₀_ge1]
    · have hs_ge : s_min ≤ q_M r 0 := hs_min_le r ⟨by linarith [hr.1], hr.2⟩
      rw [hv3_expr r hr, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hbd : |P₃ 0| * Real.exp (-4 * q_M r 0) ≤ (|P₂ 0| + |P₃ 0|) * Real.exp (-4 * s_min) :=
        le_trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (P₂ 0)]) (Real.exp_pos _).le)
      linarith [hM₀_ge1]
  obtain ⟨R_pos, hR_pos_def⟩ : ∃ x : ℝ, x = (∑ μ : Fin 4, |q_M 0 μ|) + V_max * t_end + 1 := ⟨_, rfl⟩
  have hq_all_le : ∀ μ : Fin 4, ∀ r ∈ Ico (0 : ℝ) t_end, |q_M r μ| ≤ R_pos := by
    intro μ r hr
    have hm := hmvt_coord μ V_max hV_max_pos.le (hv_all_le μ) r hr
    have hsingle := Finset.single_le_sum (f := fun ν : Fin 4 => |q_M 0 ν|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
    rw [hR_pos_def]; linarith
  -- Step 5: Lift `q_M` to `Z_M : ℝ → State20` and extend past `t_end` via compactly cut-off flow.
  let Z_M : ℝ → State20 := fun r => e0State20 (q_M r) (fun μ => v μ r)
  have hZ_M_sum : ∀ r : ℝ,
      Z_M r = (∑ μ : Fin 4, (q_M r μ) • basisState20 ⟨μ.val, by omega⟩) +
        (∑ μ : Fin 4, (v μ r) • basisState20 (frameIdx20 0 μ)) := by
    intro r
    dsimp only [Z_M, e0State20, mkState20]
    congr 1
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · rfl
    · intro a _ ha; exact Finset.sum_eq_zero fun μ _ => by simp [ha]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  obtain ⟨B_bas, hB_bas_def⟩ : ∃ x : ℝ, x = (∑ k : Fin 20, ‖basisState20 k‖) + 1 := ⟨_, rfl⟩
  have hbas_le : ∀ k : Fin 20, ‖basisState20 k‖ ≤ B_bas := fun k => by
    have hs := Finset.single_le_sum (f := fun j : Fin 20 => ‖basisState20 j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    rw [hB_bas_def]; linarith
  obtain ⟨R_ball, hR_ball_def⟩ : ∃ x : ℝ, x = 4 * (R_pos + V_max) * B_bas + 1 := ⟨_, rfl⟩
  have hZ_M_norm_le : ∀ r ∈ Ico (0 : ℝ) t_end, ‖Z_M r‖ ≤ R_ball := by
    intro r hr
    rw [hZ_M_sum r, hR_ball_def]
    have h1 : ‖∑ μ : Fin 4, (q_M r μ) • basisState20 ⟨μ.val, by omega⟩‖ ≤ 4 * R_pos * B_bas := by
      refine le_trans (norm_sum_le _ _) ?_
      have hterm : ∀ μ : Fin 4,
          ‖(q_M r μ) • basisState20 ⟨μ.val, by omega⟩‖ ≤ R_pos * B_bas := fun μ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hq_all_le μ r hr) (hbas_le _) (norm_nonneg _)
          (le_trans (abs_nonneg _) (hq_all_le μ r hr))
      simpa [Finset.card_univ, Fintype.card_fin, mul_assoc] using
        Finset.sum_le_sum fun μ (_ : μ ∈ Finset.univ) => hterm μ
    have h2 : ‖∑ μ : Fin 4, (v μ r) • basisState20 (frameIdx20 0 μ)‖ ≤ 4 * V_max * B_bas := by
      refine le_trans (norm_sum_le _ _) ?_
      have hterm : ∀ μ : Fin 4,
          ‖(v μ r) • basisState20 (frameIdx20 0 μ)‖ ≤ V_max * B_bas := fun μ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hv_all_le μ r hr) (hbas_le _) (norm_nonneg _) hV_max_pos.le
      simpa [Finset.card_univ, Fintype.card_fin, mul_assoc] using
        Finset.sum_le_sum fun μ (_ : μ ∈ Finset.univ) => hterm μ
    have h3 := norm_add_le
      (∑ μ : Fin 4, (q_M r μ) • basisState20 ⟨μ.val, by omega⟩)
      (∑ μ : Fin 4, (v μ r) • basisState20 (frameIdx20 0 μ))
    linarith
  have hZ_M_deriv : ∀ r ∈ Ioo (-δ₀) t_end,
      HasDerivAt Z_M (geodesicFrameSpray20 kasnerLogMetric4 (Z_M r)) r := by
    intro r hr
    have hd1 := HasDerivAt.sum fun μ (_ : μ ∈ (Finset.univ : Finset (Fin 4))) =>
      (hd_q r hr μ).smul_const (basisState20 ⟨μ.val, by omega⟩)
    have hd2 := HasDerivAt.sum fun μ (_ : μ ∈ (Finset.univ : Finset (Fin 4))) =>
      (hd_v r hr μ).smul_const (basisState20 (frameIdx20 0 μ))
    have hd12 : HasDerivAt Z_M
        ((∑ μ : Fin 4, (v μ r) • basisState20 ⟨μ.val, by omega⟩) +
          (∑ μ : Fin 4, (deriv (v μ) r) • basisState20 (frameIdx20 0 μ))) r :=
      (hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun τ => by
        rw [hZ_M_sum τ]; simp only [Pi.add_apply, Finset.sum_apply])
    have hsp_eq :
        (∑ μ : Fin 4, (v μ r) • basisState20 ⟨μ.val, by omega⟩) +
          (∑ μ : Fin 4, (deriv (v μ) r) • basisState20 (frameIdx20 0 μ)) =
        geodesicFrameSpray20 kasnerLogMetric4 (Z_M r) := by
      unfold geodesicFrameSpray20 mkState20
      dsimp only [Z_M]
      rw [state20Pos_e0State20]
      congr 1
      · refine Finset.sum_congr rfl fun μ _ => ?_
        rw [piLp_sum_apply, Finset.sum_eq_single μ]
        · rw [state20Frame_e0State20_zero]; simp [basisE4, EuclideanSpace.single]
        · intro ν _ hne; simp [basisE4, EuclideanSpace.single, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ μ)).elim
      · symm
        rw [Finset.sum_eq_single (0 : Fin 4)]
        · refine Finset.sum_congr rfl fun ρ _ => ?_
          congr 1
          simp_rw [state20Frame_e0State20_zero]
          have ho := hq_ode r hr ρ
          change deriv (v ρ) r + _ = 0 at ho
          linarith
        · intro a _ ha
          refine Finset.sum_eq_zero fun ρ _ => ?_
          simp_rw [state20Frame_e0State20_ne_zero _ _ ha, mul_zero, Finset.sum_const_zero,
            neg_zero, zero_smul]
        · intro h; exact (h (Finset.mem_univ 0)).elim
    rwa [hsp_eq] at hd12
  -- Build global smooth cut-off vector field `V_ext` agreeing with `geodesicFrameSpray20` on
  -- `Metric.closedBall (0 : State20) (R_ball + 2)`.
  have hkg_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => kasnerLogMetric4 p α β) Set.univ :=
    kasnerDevelopment4.smooth_g (OpenPartialHomeomorph.refl SpacetimePt4) rfl
  obtain ⟨U_eq, V_ext, K_lip, _, hcb_Ueq, _, hVext_cd, hVext_eq, hKlip_nn, hKlip⟩ :=
    exists_global_smooth_extension_on_compact
      (isCompact_closedBall (0 : State20) (R_ball + 2))
      isOpen_univ (subset_univ _)
      (contDiffOn_geodesicFrameSpray20 isOpen_univ hkg_cd
        satisfiesEinsteinVacuum4_kasnerLogMetric4.lorentzian)
  obtain ⟨flow, hflow_cd, hflow_zero, hflow_deriv, _⟩ :=
    exists_global_smooth_ode_flow hVext_cd hKlip_nn hKlip
  have hV_lip : LipschitzWith ⟨K_lip, hKlip_nn⟩ V_ext :=
    lipschitzWith_iff_norm_sub_le.mpr fun z₁ z₂ =>
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hVext_cd.differentiable (by simp)).differentiableAt)
        (fun z _ => hKlip z) convex_univ (mem_univ z₂) (mem_univ z₁)
  let Z_fl : ℝ → State20 := fun r => flow r (Z_M 0)
  have hZ_fl_cd : ContDiff ℝ (⊤ : ℕ∞) Z_fl :=
    hflow_cd.comp (contDiff_id.prodMk contDiff_const)
  -- Uniqueness on `[0, r]` for every `r ∈ [0, t_end)`: `Z_fl r = Z_M r`.
  have hZ_agree : ∀ r ∈ Ico (0 : ℝ) t_end, Z_fl r = Z_M r := by
    intro r hr
    exact ODE_solution_unique
      (v := fun _ : ℝ => V_ext) (K := ⟨K_lip, hKlip_nn⟩) (a := (0 : ℝ)) (b := r)
      (f := Z_fl) (g := Z_M)
      (fun _ => hV_lip)
      hZ_fl_cd.continuous.continuousOn
      (fun τ _ => (hflow_deriv τ (Z_M 0)).hasDerivWithinAt)
      (fun τ hτ => (hZ_M_deriv τ ⟨by linarith only [hτ.1, hδ₀], lt_of_le_of_lt hτ.2 hr.2⟩).continuousAt.continuousWithinAt)
      (fun τ hτ => by
        have hτ_ico : τ ∈ Ico (0 : ℝ) t_end := ⟨hτ.1, lt_of_lt_of_le hτ.2 hr.2.le⟩
        have hτ_ioo : τ ∈ Ioo (-δ₀) t_end := ⟨by linarith only [hτ.1, hδ₀], hτ_ico.2⟩
        have hmem_cb : Z_M τ ∈ Metric.closedBall (0 : State20) (R_ball + 2) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          linarith only [hZ_M_norm_le τ hτ_ico]
        rw [hVext_eq _ (hcb_Ueq hmem_cb)]
        exact (hZ_M_deriv τ hτ_ioo).hasDerivWithinAt)
      (hflow_zero (Z_M 0))
      ⟨hr.1, le_rfl⟩
  -- Continuity extends `‖Z_fl r‖ ≤ R_ball` to all of `Icc 0 t_end`.
  have hZ_fl_norm_Icc : ∀ r ∈ Icc (0 : ℝ) t_end, ‖Z_fl r‖ ≤ R_ball := by
    intro r hr
    rcases lt_or_eq_of_le hr.2 with hlt | heq
    · rw [hZ_agree r ⟨hr.1, hlt⟩]; exact hZ_M_norm_le r ⟨hr.1, hlt⟩
    · rw [heq]
      have htend : Tendsto (fun τ : ℝ => ‖Z_fl τ‖) (nhdsWithin t_end (Iio t_end))
          (nhds ‖Z_fl t_end‖) :=
        (hZ_fl_cd.continuous.norm.continuousAt).continuousWithinAt
      have hev : ∀ᶠ τ in nhdsWithin t_end (Iio t_end), ‖Z_fl τ‖ ≤ R_ball := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ici_mem_nhds ht_end)] with τ hτ_lt hτ_ge
        rw [hZ_agree τ ⟨hτ_ge, hτ_lt⟩]
        exact hZ_M_norm_le τ ⟨hτ_ge, hτ_lt⟩
      exact le_of_tendsto htend hev
  -- Uniform bound on `‖V_ext (Z_fl r)‖` on `Icc (-1) (t_end + 1)` yields margin `δ_L > 0` keeping
  -- `Z_fl r ∈ closedBall 0 (R_ball + 2) ⊆ U_eq` for all `r ∈ Ioo (-δ_L) (t_end + δ_L)`.
  obtain ⟨M_V, hM_V⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := t_end + 1)).exists_bound_of_continuousOn
    ((hVext_cd.continuous.comp hZ_fl_cd.continuous).continuousOn)
  let B_V : ℝ := max M_V 0 + 1
  have hB_V_pos : 0 < B_V := by dsimp [B_V]; positivity
  let δ_L : ℝ := min 1 (1 / B_V)
  have hδ_L_pos : 0 < δ_L := lt_min zero_lt_one (div_pos zero_lt_one hB_V_pos)
  have hZ_fl_in_Ueq : ∀ r ∈ Ioo (-δ_L) (t_end + δ_L), Z_fl r ∈ U_eq := by
    intro r hr
    apply hcb_Ueq
    rw [Metric.mem_closedBall, dist_zero_right]
    let r_cl : ℝ := max 0 (min t_end r)
    have hr_cl_mem : r_cl ∈ Icc (0 : ℝ) t_end :=
      ⟨le_max_left _ _, max_le ht_end.le (min_le_left _ _)⟩
    have hr_big : r ∈ Icc (-1 : ℝ) (t_end + 1) :=
      ⟨by linarith [hr.1, min_le_left 1 (1 / B_V)],
       by linarith [hr.2, min_le_left 1 (1 / B_V)]⟩
    have hr_cl_big : r_cl ∈ Icc (-1 : ℝ) (t_end + 1) :=
      ⟨by linarith [hr_cl_mem.1], by linarith [hr_cl_mem.2]⟩
    have hdiff_le : ‖Z_fl r - Z_fl r_cl‖ ≤ B_V * |r - r_cl| := by
      rcases le_total r r_cl with hle | hle
      · have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Z_fl) (s := Icc r r_cl) (C := B_V)
          (fun τ _ => (hflow_deriv τ (Z_M 0)).hasDerivWithinAt)
          (fun τ hτ => le_trans (hM_V τ ⟨le_trans hr_big.1 hτ.1, le_trans hτ.2 hr_cl_big.2⟩)
            (by dsimp [B_V]; linarith [le_max_left M_V 0]))
          (convex_Icc r r_cl) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
        rw [Real.norm_eq_abs] at h1
        rw [norm_sub_rev, abs_sub_comm]
        exact h1
      · have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Z_fl) (s := Icc r_cl r) (C := B_V)
          (fun τ _ => (hflow_deriv τ (Z_M 0)).hasDerivWithinAt)
          (fun τ hτ => le_trans (hM_V τ ⟨le_trans hr_cl_big.1 hτ.1, le_trans hτ.2 hr_big.2⟩)
            (by dsimp [B_V]; linarith [le_max_left M_V 0]))
          (convex_Icc r_cl r) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
        rw [Real.norm_eq_abs] at h1
        exact h1
    have habs_lt : |r - r_cl| ≤ δ_L := by
      dsimp only [r_cl]
      rcases lt_trichotomy r 0 with hr0 | rfl | hr0
      · rw [min_eq_right (le_trans hr0.le ht_end.le), max_eq_left hr0.le, sub_zero, abs_of_neg hr0]
        linarith [hr.1]
      · rw [min_eq_right ht_end.le, max_self, sub_self, abs_zero]; exact hδ_L_pos.le
      · rcases le_or_gt r t_end with hrt | hrt
        · rw [min_eq_right hrt, max_eq_right hr0.le, sub_self, abs_zero]; exact hδ_L_pos.le
        · rw [min_eq_left hrt.le, max_eq_right ht_end.le, abs_of_pos (sub_pos.mpr hrt)]
          linarith [hr.2]
    have hprod_le : B_V * |r - r_cl| ≤ 1 := by
      calc B_V * |r - r_cl|
          ≤ B_V * δ_L := mul_le_mul_of_nonneg_left habs_lt hB_V_pos.le
        _ ≤ B_V * (1 / B_V) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB_V_pos.le
        _ = 1 := mul_one_div_cancel hB_V_pos.ne'
    have htri := norm_add_le (Z_fl r_cl) (Z_fl r - Z_fl r_cl)
    rw [add_sub_cancel] at htri
    linarith [hZ_fl_norm_Icc r_cl hr_cl_mem]
  -- Project `L := state20Pos ∘ Z_fl`.
  let L : ℝ → SpacetimePt4 := fun r => state20Pos (Z_fl r)
  have hL_cd : ContDiff ℝ (⊤ : ℕ∞) L := state20Pos.contDiff.comp hZ_fl_cd
  refine ⟨δ_L, L, hδ_L_pos, hL_cd, ?_, ?_⟩
  · intro r hr
    dsimp only [L]
    rw [hZ_agree r ⟨hr.1, by linarith [hr.2, ht_end]⟩]
    exact state20Pos_e0State20 (q_M r) _
  · intro r hr ρ
    let E0_fl : ℝ → Fin 4 → ℝ := fun s μ => state20Frame (Z_fl s) 0 μ
    have hd_L : ∀ s ∈ Ioo (-δ_L) (t_end + δ_L), ∀ μ : Fin 4,
        HasDerivAt (fun τ => L τ μ) (E0_fl s μ) s := by
      intro s hs μ
      have hd1 : HasDerivAt L (state20Pos (V_ext (Z_fl s))) s :=
        state20Pos.hasFDerivAt.comp_hasDerivAt s (hflow_deriv s (Z_M 0))
      have hd2 : HasDerivAt (fun τ => L τ μ) ((state20Pos (V_ext (Z_fl s))) μ) s :=
        (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt s hd1
      rw [hVext_eq _ (hZ_fl_in_Ueq s hs)] at hd2
      have hsp_pos : (state20Pos (geodesicFrameSpray20 kasnerLogMetric4 (Z_fl s))) μ = E0_fl s μ := by
        unfold geodesicFrameSpray20
        rw [state20Pos_mkState20, piLp_sum_apply, Finset.sum_eq_single μ]
        · simp [E0_fl, basisE4, EuclideanSpace.single]
        · intro ν _ hne; simp [basisE4, EuclideanSpace.single, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ μ)).elim
      rwa [hsp_pos] at hd2
    have hd_E0 : HasDerivAt (fun τ => E0_fl τ ρ)
        (- ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 kasnerLogMetric4 (L r) ρ α β * E0_fl r α * E0_fl r β) r := by
      have hd1 : HasDerivAt (fun τ => E0_fl τ ρ)
          (state20FrameComp 0 ρ (V_ext (Z_fl r))) r :=
        (state20FrameComp 0 ρ).hasFDerivAt.comp_hasDerivAt r (hflow_deriv r (Z_M 0))
      rw [hVext_eq _ (hZ_fl_in_Ueq r hr)] at hd1
      have hsp_fr : state20FrameComp 0 ρ (geodesicFrameSpray20 kasnerLogMetric4 (Z_fl r)) =
          - ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 kasnerLogMetric4 (L r) ρ α β * E0_fl r α * E0_fl r β := by
        change state20Frame (geodesicFrameSpray20 kasnerLogMetric4 (Z_fl r)) 0 ρ = _
        unfold geodesicFrameSpray20
        rw [state20Frame_mkState20]
      rwa [hsp_fr] at hd1
    have hev_d1 : ∀ μ : Fin 4,
        (deriv fun τ => L τ μ) =ᶠ[nhds r] fun τ => E0_fl τ μ := fun μ => by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using (hd_L s hs μ).deriv
    rw [(hd_E0.congr_of_eventuallyEq (hev_d1 ρ)).deriv]
    simp_rw [(hev_d1 _).self_of_nhds]
    ring

/-! ### 5B. Non-Flat Kasner Shrinking-Cone Window Witness -/

/-- Interior shrinking-cone window embedding `(t, x) ↦ (1/2 + t/30, x)` into `kasnerDevelopment4`
(landing inside `{s > 0}`, corresponding to regular interior Kasner proper times near `e^{3/2}`). -/
def kasnerWindowMap4 (q : SpacetimePt4) : SpacetimePt4 :=
  q + ((- (29 / 30 : ℝ)) * q 0 + (1 / 2 : ℝ)) • basisE4 0

/-- Inverse coordinate map `x ↦ (30 * x⁰ - 15, x¹..x³)` of `kasnerWindowMap4`. -/
def kasnerWindowInvMap4 (x : SpacetimePt4) : SpacetimePt4 :=
  x + ((29 : ℝ) * x 0 - (15 : ℝ)) • basisE4 0

private lemma kasnerWindowMap4_apply (q : SpacetimePt4) (μ : Fin 4) :
    kasnerWindowMap4 q μ = if μ = 0 then (1 / 2 : ℝ) + (1 / 30 : ℝ) * q 0 else q μ := by
  dsimp [kasnerWindowMap4]
  by_cases hμ : μ = 0
  · subst hμ; simp [basisE4_apply]; ring
  · simp [hμ, basisE4_apply]

private lemma kasnerWindowInvMap4_apply (x : SpacetimePt4) (μ : Fin 4) :
    kasnerWindowInvMap4 x μ = if μ = 0 then (30 : ℝ) * x 0 - (15 : ℝ) else x μ := by
  dsimp [kasnerWindowInvMap4]
  by_cases hμ : μ = 0
  · subst hμ; simp [basisE4_apply]; ring
  · simp [hμ, basisE4_apply]

lemma kasnerWindowMap4_contDiff : ContDiff ℝ (⊤ : ℕ∞) kasnerWindowMap4 :=
  contDiff_id.add
    (((contDiff_const.mul (coordCLM4 0).contDiff).add contDiff_const).smul contDiff_const)

lemma kasnerWindowInvMap4_contDiff : ContDiff ℝ (⊤ : ℕ∞) kasnerWindowInvMap4 :=
  contDiff_id.add
    (((contDiff_const.mul (coordCLM4 0).contDiff).sub contDiff_const).smul contDiff_const)

def kasnerWindowChart4 : OpenPartialHomeomorph SpacetimePt4 SpacetimePt4 :=
  Homeomorph.toOpenPartialHomeomorph
    { toFun := kasnerWindowInvMap4
      invFun := kasnerWindowMap4
      left_inv := fun x => by
        ext μ
        rw [kasnerWindowMap4_apply, kasnerWindowInvMap4_apply]
        by_cases hμ : μ = 0
        · subst hμ; simp; ring
        · simp [hμ, kasnerWindowInvMap4_apply]
      right_inv := fun q => by
        ext μ
        rw [kasnerWindowInvMap4_apply, kasnerWindowMap4_apply]
        by_cases hμ : μ = 0
        · subst hμ; simp; ring
        · simp [hμ, kasnerWindowMap4_apply]
      continuous_toFun := kasnerWindowInvMap4_contDiff.continuous
      continuous_invFun := kasnerWindowMap4_contDiff.continuous }

private lemma pderivE4_kasnerWindowMap4 (q : SpacetimePt4) (α μ : Fin 4) :
    pderivE4 α (fun y => kasnerWindowMap4 y μ) q =
      if α = μ then (if μ = 0 then (1 / 30 : ℝ) else 1) else 0 := by
  by_cases hμ : μ = 0
  · subst hμ
    have hfn : (fun y : SpacetimePt4 => kasnerWindowMap4 y 0) =
        fun y => (1 / 2 : ℝ) + (1 / 30 : ℝ) * y 0 := by
      funext y; rw [kasnerWindowMap4_apply]; simp
    have hd : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) + (1 / 30 : ℝ) * s) (1 / 30 : ℝ) (q 0) := by
      simpa using ((hasDerivAt_id' (q 0)).const_mul (1 / 30 : ℝ)).const_add (1 / 2 : ℝ)
    rw [hfn, pderivE4_comp_coord0 q hd α]
    by_cases hα : α = 0 <;> simp [hα]
  · have hfn : (fun y : SpacetimePt4 => kasnerWindowMap4 y μ) = fun y => y μ := by
      funext y; rw [kasnerWindowMap4_apply]; simp [hμ]
    rw [hfn, pderivE4_coord_self]
    by_cases hα : α = μ <;> simp [hα, hμ, eq_comm]

private lemma pderivE4_kasnerWindowInvMap4 (x : SpacetimePt4) (α μ : Fin 4) :
    pderivE4 α (fun y => kasnerWindowInvMap4 y μ) x =
      if α = μ then (if μ = 0 then (30 : ℝ) else 1) else 0 := by
  by_cases hμ : μ = 0
  · subst hμ
    have hfn : (fun y : SpacetimePt4 => kasnerWindowInvMap4 y 0) =
        fun y => (30 : ℝ) * y 0 - (15 : ℝ) := by
      funext y; rw [kasnerWindowInvMap4_apply]; simp
    have hd : HasDerivAt (fun s : ℝ => (30 : ℝ) * s - (15 : ℝ)) (30 : ℝ) (x 0) := by
      simpa using ((hasDerivAt_id' (x 0)).const_mul (30 : ℝ)).sub_const (15 : ℝ)
    rw [hfn, pderivE4_comp_coord0 x hd α]
    by_cases hα : α = 0 <;> simp [hα]
  · have hfn : (fun y : SpacetimePt4 => kasnerWindowInvMap4 y μ) = fun y => y μ := by
      funext y; rw [kasnerWindowInvMap4_apply]; simp [hμ]
    rw [hfn, pderivE4_coord_self]
    by_cases hα : α = μ <;> simp [hα, hμ, eq_comm]

private lemma jacMatrix4_kasnerWindowMap4_det (q : SpacetimePt4) :
    (jacMatrix4 kasnerWindowMap4 q).det = (1 / 30 : ℝ) := by
  have hdiag : jacMatrix4 kasnerWindowMap4 q =
      Matrix.diagonal (fun μ : Fin 4 => if μ = 0 then (1 / 30 : ℝ) else 1) := by
    ext μ α
    dsimp [jacMatrix4]
    rw [pderivE4_kasnerWindowMap4]
    by_cases h : α = μ
    · subst h; simp
    · simp [h, Ne.symm h, Matrix.diagonal_apply_ne]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

private lemma jacMatrix4_kasnerWindowInvMap4_det (x : SpacetimePt4) :
    (jacMatrix4 kasnerWindowInvMap4 x).det = (30 : ℝ) := by
  have hdiag : jacMatrix4 kasnerWindowInvMap4 x =
      Matrix.diagonal (fun μ : Fin 4 => if μ = 0 then (30 : ℝ) else 1) := by
    ext μ α
    dsimp [jacMatrix4]
    rw [pderivE4_kasnerWindowInvMap4]
    by_cases h : α = μ
    · subst h; simp
    · simp [h, Ne.symm h, Matrix.diagonal_apply_ne]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

def kasnerWindowScale4 (μ : Fin 4) (z : ℝ) : ℝ :=
  if μ = 0 then (1 / 10 : ℝ) * Real.exp (3 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * z))
  else if μ = 1 then Real.exp (- ((1 / 2 : ℝ) + (1 / 30 : ℝ) * z))
  else Real.exp (2 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * z))

private lemma kasnerWindowScale4_pos (μ : Fin 4) (z : ℝ) :
    0 < kasnerWindowScale4 μ z := by
  dsimp [kasnerWindowScale4]
  by_cases h0 : μ = 0
  · subst h0; simp; positivity
  · by_cases h1 : μ = 1 <;> simp [h0, h1, Real.exp_pos]

private lemma kasnerDevelopment4_pullbackMetric_window_at (q : SpacetimePt4) :
    kasnerDevelopment4.pullbackMetric kasnerWindowMap4 q =
      diagonalTimeMetric4 kasnerWindowScale4 q := by
  have he : Classical.choose (kasnerDevelopment4.atlas.covers (kasnerWindowMap4 q)) =
      OpenPartialHomeomorph.refl SpacetimePt4 :=
    Set.mem_singleton_iff.mp (Classical.choose_spec (singleChartAtlas4.covers (kasnerWindowMap4 q))).1
  ext α β
  dsimp only [VacuumDevelopment4.pullbackMetric, pullbackMetricAtlas4, Matrix.of_apply]
  rw [he]
  change ∑ μ : Fin 4, ∑ ν : Fin 4,
    diagonalTimeMetric4 kasnerScale4 (kasnerWindowMap4 q) μ ν *
      pderivE4 α (fun y => kasnerWindowMap4 y μ) q *
      pderivE4 β (fun y => kasnerWindowMap4 y ν) q =
    diagonalTimeMetric4 kasnerWindowScale4 q α β
  simp_rw [pderivE4_kasnerWindowMap4]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp only [↓reduceIte]
      have hs0 : kasnerWindowMap4 q 0 = (1 / 2 : ℝ) + (1 / 30 : ℝ) * q 0 := by
        rw [kasnerWindowMap4_apply]; simp
      by_cases hαβ : α = β
      · subst hαβ
        dsimp [diagonalTimeMetric4, kasnerScale4, kasnerWindowScale4]
        rw [hs0]
        by_cases h0 : α = 0
        · subst h0; simp; ring
        · by_cases h1 : α = 1 <;> simp [h0, h1]
      · simp [diagonalTimeMetric4, Matrix.diagonal_apply_ne _ hαβ]
    · intro ν _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ β)).elim
  · intro μ _ hne; exact Finset.sum_eq_zero fun ν _ => by simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ α)).elim

private lemma kasnerDevelopment4_pullbackMetric_window :
    kasnerDevelopment4.pullbackMetric kasnerWindowMap4 =
      diagonalTimeMetric4 kasnerWindowScale4 :=
  funext kasnerDevelopment4_pullbackMetric_window_at

private lemma kasnerDevelopment4_pullbackTimePairing_window
    (q : SpacetimePt4) (V : Fin 4 → ℝ) :
    kasnerDevelopment4.pullbackTimePairing kasnerWindowMap4 q V =
      - (3 / 10 : ℝ) * Real.exp (6 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * q 0)) * V 0 := by
  have he : Classical.choose (kasnerDevelopment4.atlas.covers (kasnerWindowMap4 q)) =
      OpenPartialHomeomorph.refl SpacetimePt4 :=
    Set.mem_singleton_iff.mp (Classical.choose_spec (singleChartAtlas4.covers (kasnerWindowMap4 q))).1
  dsimp only [VacuumDevelopment4.pullbackTimePairing, pullbackTimePairingAtlas4]
  rw [he]
  change ∑ μ : Fin 4, ∑ ν : Fin 4,
    diagonalTimeMetric4 kasnerScale4 (kasnerWindowMap4 q) μ ν *
      (∑ α : Fin 4, pderivE4 α (fun y => kasnerWindowMap4 y μ) q * V α) *
      (basisE4 0) ν = _
  simp_rw [pderivE4_kasnerWindowMap4]
  have hs0 : kasnerWindowMap4 q 0 = (1 / 2 : ℝ) + (1 / 30 : ℝ) * q 0 := by
    rw [kasnerWindowMap4_apply]; simp
  simp only [Fin.sum_univ_four, diagonalTimeMetric4, kasnerScale4, Matrix.diagonal_apply,
    basisE4_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, hs0]
  have hexp_sq : (Real.exp (3 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * q 0))) ^ 2 =
      Real.exp (6 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * q 0)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [mul_pow, hexp_sq]
  ring

private lemma kasnerWindowScale4_bounds_on_cone {q : SpacetimePt4} (hq : q ∈ shrinkingCone4 1) :
    (1 / 10 : ℝ) ≤ kasnerWindowScale4 0 (q 0) ∧
    kasnerWindowScale4 0 (q 0) ≤ (1 / 2 : ℝ) ∧
    ∀ i : Fin 3,
      (1 / 4 : ℝ) ≤ (kasnerWindowScale4 (spatialIdx4 i) (q 0)) ^ 2 ∧
      (kasnerWindowScale4 (spatialIdx4 i) (q 0)) ^ 2 ≤ (32 : ℝ) := by
  let s : ℝ := (1 / 2 : ℝ) + (1 / 30 : ℝ) * q 0
  have hs_lo : 0 ≤ s := by dsimp [s]; linarith [hq.1]
  have hs_hi : s ≤ (1 / 2 : ℝ) := by dsimp [s]; linarith [hq.2.1]
  have hexp1_lt : Real.exp 1 < (14 / 5 : ℝ) := by
    have h19 : (19 / 20 : ℝ) ≤ Real.exp (- (1 / 20 : ℝ)) := by
      have h := Real.add_one_le_exp (- (1 / 20 : ℝ)); linarith
    have he20_pos : 0 < Real.exp (1 / 20 : ℝ) := Real.exp_pos _
    have he20_le : Real.exp (1 / 20 : ℝ) ≤ (20 / 19 : ℝ) := by
      rw [Real.exp_neg] at h19
      have hm := mul_le_mul_of_nonneg_right h19 he20_pos.le
      rw [inv_mul_cancel₀ he20_pos.ne'] at hm
      linarith
    have hpow : Real.exp 1 = (Real.exp (1 / 20 : ℝ)) ^ 20 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hle_pow : (Real.exp (1 / 20 : ℝ)) ^ 20 ≤ (20 / 19 : ℝ) ^ 20 :=
      pow_le_pow_left₀ he20_pos.le he20_le 20
    have hnum : (20 / 19 : ℝ) ^ 20 < (14 / 5 : ℝ) := by norm_num
    linarith
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_32_le : Real.exp (3 * s) ≤ 5 := by
    have h1 : Real.exp (3 * s) ≤ Real.exp (3 / 2 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 ≤ (5 : ℝ) ^ 2 := by
      have h2 : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      rw [h2]
      have h3 : (Real.exp 1) ^ 3 ≤ (14 / 5 : ℝ) ^ 3 :=
        pow_le_pow_left₀ hexp1_pos.le hexp1_lt.le 3
      linarith
    have h5 : Real.exp (3 / 2 : ℝ) ≤ 5 := by
      nlinarith [Real.exp_pos (3 / 2 : ℝ), hsq]
    exact le_trans h1 h5
  have hexp_3s_lo : 1 ≤ Real.exp (3 * s) := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [kasnerWindowScale4]; linarith
  · dsimp [kasnerWindowScale4]; linarith
  · intro i
    fin_cases i
    · change (1 / 4 : ℝ) ≤ (kasnerWindowScale4 1 (q 0)) ^ 2 ∧
        (kasnerWindowScale4 1 (q 0)) ^ 2 ≤ 32
      have hval : (kasnerWindowScale4 1 (q 0)) ^ 2 = Real.exp (- 2 * s) := by
        dsimp [kasnerWindowScale4]; rw [← Real.exp_nat_mul]; congr 1; dsimp [s]; ring
      rw [hval]
      have hhi : Real.exp (- 2 * s) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      have hlo : (1 / 4 : ℝ) ≤ Real.exp (- 2 * s) := by
        have hm1 : Real.exp (-1 : ℝ) ≤ Real.exp (- 2 * s) :=
          Real.exp_le_exp.mpr (by linarith)
        have hinv : (14 / 5 : ℝ)⁻¹ ≤ Real.exp (-1 : ℝ) := by
          rw [Real.exp_neg]
          exact (inv_le_inv₀ (by norm_num) hexp1_pos).mpr hexp1_lt.le
        linarith
      exact ⟨hlo, by linarith⟩
    · change (1 / 4 : ℝ) ≤ (kasnerWindowScale4 2 (q 0)) ^ 2 ∧
        (kasnerWindowScale4 2 (q 0)) ^ 2 ≤ 32
      have hval : (kasnerWindowScale4 2 (q 0)) ^ 2 = Real.exp (4 * s) := by
        dsimp [kasnerWindowScale4]; rw [← Real.exp_nat_mul]; congr 1; dsimp [s]; ring
      rw [hval]
      have hlo : 1 ≤ Real.exp (4 * s) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      have hhi : Real.exp (4 * s) ≤ 32 := by
        have h2 : Real.exp (4 * s) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
        have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        have h3 : (Real.exp 1) ^ 2 ≤ (14 / 5 : ℝ) ^ 2 :=
          pow_le_pow_left₀ hexp1_pos.le hexp1_lt.le 2
        linarith
      exact ⟨by linarith, hhi⟩
    · change (1 / 4 : ℝ) ≤ (kasnerWindowScale4 3 (q 0)) ^ 2 ∧
        (kasnerWindowScale4 3 (q 0)) ^ 2 ≤ 32
      have hval : (kasnerWindowScale4 3 (q 0)) ^ 2 = Real.exp (4 * s) := by
        dsimp [kasnerWindowScale4]; rw [← Real.exp_nat_mul]; congr 1; dsimp [s]; ring
      rw [hval]
      have hlo : 1 ≤ Real.exp (4 * s) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
      have hhi : Real.exp (4 * s) ≤ 32 := by
        have h2 : Real.exp (4 * s) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
        have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        have h3 : (Real.exp 1) ^ 2 ≤ (14 / 5 : ℝ) ^ 2 :=
          pow_le_pow_left₀ hexp1_pos.le hexp1_lt.le 2
        linarith
      exact ⟨by linarith, hhi⟩

/-- Complete non-flat 4D Kasner `(-1/3, 2/3, 2/3)` shrinking-cone window witness
(`R = 1`, `Λ = 32`, `δ_base = 1/2`). -/
def kasnerWindow4 :
    ShrinkingVacuumEndWindow4 kasnerDevelopment4 1 32 kasnerWindowMap4 where
  chart := kasnerWindowChart4
  compatible_chart := by
    refine {
      contDiff_to_atlas := by
        intro e₀ he₀; rw [Set.mem_singleton_iff.mp he₀]
        have hfn : (OpenPartialHomeomorph.refl SpacetimePt4 ∘ kasnerWindowChart4.symm) =
            kasnerWindowMap4 := by funext x; rfl
        rw [hfn]; exact kasnerWindowMap4_contDiff.contDiffOn
      orient_to_atlas := by
        intro e₀ he₀; rw [Set.mem_singleton_iff.mp he₀]; intro x _
        have hfn : (OpenPartialHomeomorph.refl SpacetimePt4 ∘ kasnerWindowChart4.symm) =
            kasnerWindowMap4 := by funext y; rfl
        rw [hfn, ← jacMatrix4_det_eq_linearMap_det
          (kasnerWindowMap4_contDiff.contDiffAt.differentiableAt (by simp)),
          jacMatrix4_kasnerWindowMap4_det]
        norm_num
      contDiff_from_atlas := by
        intro e₀ he₀; rw [Set.mem_singleton_iff.mp he₀]
        have hfn : (kasnerWindowChart4 ∘ (OpenPartialHomeomorph.refl SpacetimePt4).symm) =
            kasnerWindowInvMap4 := by funext x; rfl
        rw [hfn]; exact kasnerWindowInvMap4_contDiff.contDiffOn
      orient_from_atlas := by
        intro e₀ he₀; rw [Set.mem_singleton_iff.mp he₀]; intro x _
        have hfn : (kasnerWindowChart4 ∘ (OpenPartialHomeomorph.refl SpacetimePt4).symm) =
            kasnerWindowInvMap4 := by funext y; rfl
        rw [hfn, ← jacMatrix4_det_eq_linearMap_det
          (kasnerWindowInvMap4_contDiff.contDiffAt.differentiableAt (by simp)),
          jacMatrix4_kasnerWindowInvMap4_det]
        norm_num
    }
  cone_subset_target := by intro q _; trivial
  eq_symm_on_target := by intro q _; rfl
  δ_base := 1 / 2
  δ_base_pos := by norm_num
  base_subset_target := by intro q _; trivial
  base_acausal := by
    refine diagonalSingleChart_slice_isAcausal (a := kasnerScale4)
      kasnerScale4_contDiff kasnerScale4_pos satisfiesEinsteinVacuum4_kasnerLogMetric4
      kasnerScale4_speed (s₀ := (7 / 15 : ℝ)) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [kasnerWindowMap4_apply]; simp [hq.1]; norm_num
  base_in_causal_future := by
    intro q hq
    exact diagonalSingleChart_inCausalFuture_of_pos (a := kasnerScale4)
      kasnerScale4_contDiff kasnerScale4_pos satisfiesEinsteinVacuum4_kasnerLogMetric4
      kasnerScale4_speed
      (by rw [kasnerWindowMap4_apply]; simp [hq.1]; norm_num)
  t_future_increasing := by
    intro q _
    rw [kasnerDevelopment4_pullbackTimePairing_window, kasnerDevelopment4_pullbackMetric_window]
    have hadm := diagonalTimeMetric4_adm_props (a := kasnerWindowScale4) kasnerWindowScale4_pos q
    rw [hadm.2.2.2.2.2 0]; simp only [↓reduceIte]
    have hpos1 : 0 < Real.exp (6 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * q 0)) := Real.exp_pos _
    have hpos2 : 0 < (kasnerWindowScale4 0 (q 0))⁻¹ := inv_pos.mpr (kasnerWindowScale4_pos 0 (q 0))
    nlinarith [mul_pos hpos1 hpos2]
  spatial_posDef := by
    intro q _
    rw [kasnerDevelopment4_pullbackMetric_window]
    exact (diagonalTimeMetric4_adm_props (a := kasnerWindowScale4) kasnerWindowScale4_pos q).2.1
  lapse_bounds := by
    intro q hq
    rw [kasnerDevelopment4_pullbackMetric_window]
    have hadm := diagonalTimeMetric4_adm_props (a := kasnerWindowScale4) kasnerWindowScale4_pos q
    rw [hadm.2.2.2.1, hadm.2.2.2.2.1]
    obtain ⟨h0_lo, h0_hi, _⟩ := kasnerWindowScale4_bounds_on_cone hq
    exact ⟨sq_nonneg _, by linarith, by linarith⟩
  spatial_metric_bounds := by
    intro q hq v
    rw [kasnerDevelopment4_pullbackMetric_window]
    have hadm := diagonalTimeMetric4_adm_props (a := kasnerWindowScale4) kasnerWindowScale4_pos q
    rw [hadm.1]
    obtain ⟨_, _, hsp⟩ := kasnerWindowScale4_bounds_on_cone hq
    have hquad : dotProduct (fun i => v i)
        ((Matrix.diagonal fun i : Fin 3 => (kasnerWindowScale4 (spatialIdx4 i) (q 0)) ^ 2).mulVec
          (fun i => v i)) =
        ∑ i : Fin 3, (kasnerWindowScale4 (spatialIdx4 i) (q 0)) ^ 2 * (v i) ^ 2 := by
      dsimp [dotProduct, Matrix.mulVec]
      simp [Fin.sum_univ_three, Matrix.diagonal_apply]
      ring
    have hnorm : ‖v‖ ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [hquad, hnorm, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 := hsp 0; have h1 := hsp 1; have h2 := hsp 2
    constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  shift_norm_le := by
    intro q _
    rw [kasnerDevelopment4_pullbackMetric_window]
    have hadm := diagonalTimeMetric4_adm_props (a := kasnerWindowScale4) kasnerWindowScale4_pos q
    rw [hadm.2.2.1, norm_zero]; norm_num
  lateral_outflow := by
    intro q hq hlat V hcas hfut
    rw [kasnerDevelopment4_pullbackMetric_window] at hcas
    rw [kasnerDevelopment4_pullbackTimePairing_window] at hfut
    have hexp_pos : 0 < Real.exp (6 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * q 0)) := Real.exp_pos _
    have hV0_pos : 0 < V 0 := by nlinarith
    have hnr_pos : 0 < ‖spatialPart4 q‖ := by linarith [hq.2.1, hlat]
    obtain ⟨_, h0_hi, hsp⟩ := kasnerWindowScale4_bounds_on_cone hq
    have h0_pos : 0 < kasnerWindowScale4 0 (q 0) := kasnerWindowScale4_pos 0 (q 0)
    have h0_sq_le : (kasnerWindowScale4 0 (q 0)) ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith
    have hcas_eq : dotProduct V ((diagonalTimeMetric4 kasnerWindowScale4 q).mulVec V) =
        - (kasnerWindowScale4 0 (q 0)) ^ 2 * (V 0) ^ 2 +
        ∑ i : Fin 3, (kasnerWindowScale4 (spatialIdx4 i) (q 0)) ^ 2 * (V (spatialIdx4 i)) ^ 2 := by
      have hi0 : spatialIdx4 0 = 1 := rfl
      have hi1 : spatialIdx4 1 = 2 := rfl
      have hi2 : spatialIdx4 2 = 3 := rfl
      dsimp [diagonalTimeMetric4, dotProduct, Matrix.mulVec]
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Matrix.diagonal_apply, ↓reduceIte,
        Fin.isValue, Fin.reduceEq, hi0, hi1, hi2]
      ring
    rw [hcas_eq] at hcas
    have hsum_sp_le : ∑ i : Fin 3, (V (spatialIdx4 i)) ^ 2 ≤ (V 0) ^ 2 := by
      rw [Fin.sum_univ_three] at hcas ⊢
      have hs0 := (hsp 0).1; have hs1 := (hsp 1).1; have hs2 := (hsp 2).1
      nlinarith [sq_nonneg (V 0), sq_nonneg (V (spatialIdx4 0)),
        sq_nonneg (V (spatialIdx4 1)), sq_nonneg (V (spatialIdx4 2))]
    let u : Fin 3 → ℝ := fun i => (spatialPart4 q i) / ‖spatialPart4 q‖
    have hu_sq : ∑ i : Fin 3, (u i) ^ 2 = 1 := by
      dsimp only [u]
      simp_rw [div_pow]
      rw [← Finset.sum_div]
      have hnorm : ∑ i : Fin 3, (spatialPart4 q i) ^ 2 = ‖spatialPart4 q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm, div_self (pow_ne_zero 2 hnr_pos.ne')]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      u (fun i => V (spatialIdx4 i))
    rw [hu_sq, one_mul] at hcs
    have hle_V0 : (∑ i : Fin 3, u i * V (spatialIdx4 i)) ^ 2 ≤ (V 0) ^ 2 :=
      le_trans hcs hsum_sp_le
    have habs_le := abs_le_of_sq_le_sq' hle_V0 hV0_pos.le
    linarith [habs_le.1]

lemma observerDeformationNormSq4_kasnerWindow (q : SpacetimePt4) :
    observerDeformationNormSq4 (kasnerDevelopment4.pullbackMetric kasnerWindowMap4) q =
      Real.exp (- 6 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * q 0)) := by
  rw [kasnerDevelopment4_pullbackMetric_window]
  let s : ℝ := (1 / 2 : ℝ) + (1 / 30 : ℝ) * q 0
  let a' : Fin 4 → ℝ := fun μ =>
    if μ = 0 then (1 / 100 : ℝ) * Real.exp (3 * s)
    else if μ = 1 then - (1 / 30 : ℝ) * Real.exp (- s)
    else (1 / 15 : ℝ) * Real.exp (2 * s)
  have hderiv : ∀ μ : Fin 4, HasDerivAt (kasnerWindowScale4 μ) (a' μ) (q 0) := by
    have hd_aff : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) + (1 / 30 : ℝ) * z) (1 / 30 : ℝ) (q 0) := by
      simpa using ((hasDerivAt_id' (q 0)).const_mul (1 / 30 : ℝ)).const_add (1 / 2 : ℝ)
    intro μ
    by_cases h0 : μ = 0
    · subst h0
      have hfn : kasnerWindowScale4 0 =
          fun z => (1 / 10 : ℝ) * Real.exp (3 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * z)) := by
        funext z; simp [kasnerWindowScale4]
      rw [hfn]
      have hd1 := ((hd_aff.const_mul (3 : ℝ)).exp).const_mul (1 / 10 : ℝ)
      convert hd1 using 1; dsimp [a', s]; ring
    · by_cases h1 : μ = 1
      · subst h1
        have hfn : kasnerWindowScale4 1 =
            fun z => Real.exp (- ((1 / 2 : ℝ) + (1 / 30 : ℝ) * z)) := by
          funext z; simp [kasnerWindowScale4]
        rw [hfn]
        have hd1 := (hd_aff.neg).exp
        convert hd1 using 1; dsimp [a', s]; ring
      · have hfn : kasnerWindowScale4 μ =
            fun z => Real.exp (2 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * z)) := by
          funext z; simp [kasnerWindowScale4, h0, h1]
        rw [hfn]
        have hd1 := (hd_aff.const_mul (2 : ℝ)).exp
        convert hd1 using 1; dsimp only [a', s]; simp only [h0, h1, ↓reduceIte]; ring
  rw [observerDeformationNormSq4_diagonalTimeMetric4_at
    (fun μ => kasnerWindowScale4_pos μ (q 0)) hderiv]
  have ha0_eq : kasnerWindowScale4 0 (q 0) = (1 / 10 : ℝ) * Real.exp (3 * s) := rfl
  have ha1_eq : kasnerWindowScale4 1 (q 0) = Real.exp (- s) := rfl
  have ha2_eq : kasnerWindowScale4 2 (q 0) = Real.exp (2 * s) := rfl
  have ha3_eq : kasnerWindowScale4 3 (q 0) = Real.exp (2 * s) := rfl
  have ha'1_eq : a' 1 = - (1 / 30 : ℝ) * Real.exp (- s) := rfl
  have ha'2_eq : a' 2 = (1 / 15 : ℝ) * Real.exp (2 * s) := rfl
  have ha'3_eq : a' 3 = (1 / 15 : ℝ) * Real.exp (2 * s) := rfl
  rw [ha0_eq, ha1_eq, ha2_eq, ha3_eq, ha'1_eq, ha'2_eq, ha'3_eq]
  have he3_ne : Real.exp (3 * s) ≠ 0 := (Real.exp_pos _).ne'
  have hem_ne : Real.exp (- s) ≠ 0 := (Real.exp_pos _).ne'
  have he2_ne : Real.exp (2 * s) ≠ 0 := (Real.exp_pos _).ne'
  have hr1 : (- (1 / 30 : ℝ) * Real.exp (- s)) / Real.exp (- s) = - (1 / 30 : ℝ) := by
    field_simp [hem_ne]
  have hr2 : ((1 / 15 : ℝ) * Real.exp (2 * s)) / Real.exp (2 * s) = (1 / 15 : ℝ) := by
    field_simp [he2_ne]
  rw [hr1, hr2]
  have hexp_inv : ((Real.exp (3 * s)) ^ 2)⁻¹ = Real.exp (- 6 * s) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  have hsq0 : (((1 / 10 : ℝ) * Real.exp (3 * s)) ^ 2)⁻¹ =
      (100 : ℝ) * ((Real.exp (3 * s)) ^ 2)⁻¹ := by
    rw [mul_pow, mul_inv]; norm_num
  rw [hsq0, hexp_inv]; ring

/-- `kasnerWindow4` satisfies `HasSmallLogDeformationAvg4` for every `ε > 0`. -/
theorem kasnerWindow4_smallLogDeformation (ε : ℝ) (hε : 0 < ε) :
    HasSmallLogDeformationAvg4 kasnerDevelopment4 1 kasnerWindowMap4 ε := by
  let θ : ℝ := ε ^ 2 / 2
  have hθ_lt : θ < ε ^ 2 := by dsimp [θ]; linarith [sq_pos_of_pos hε]
  let r₀ : ℝ := min 1 (Real.exp (- 2 / (ε ^ 2)))
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (Real.exp_pos _)
  have hr₀_le : r₀ ≤ 1 := min_le_left _ _
  refine ⟨θ, hθ_lt, r₀, hr₀_pos, hr₀_le, fun r hr0 hr_lt => ?_⟩
  have hr1 : r < 1 := lt_of_lt_of_le hr_lt hr₀_le
  have hH_val : ∀ τ ∈ Icc r 1,
      windowDeformationMax4 kasnerDevelopment4 kasnerWindowMap4 (-τ) =
        Real.exp (- 3 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * (-τ))) := by
    intro τ hτ
    let c : ℝ := Real.exp (- 3 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * (-τ)))
    have hpt : ∀ x : Vec3,
        observerDeformationNorm4 (kasnerDevelopment4.pullbackMetric kasnerWindowMap4)
          (mkSpacetimePt4 (-τ) x) = c := by
      intro x
      unfold observerDeformationNorm4
      rw [observerDeformationNormSq4_kasnerWindow]
      have ht0 : (mkSpacetimePt4 (-τ) x) 0 = -τ := by simp [mkSpacetimePt4]
      rw [ht0]
      have hsq : Real.exp (- 6 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * (-τ))) = c ^ 2 := by
        dsimp [c]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
    unfold windowDeformationMax4
    have himg : ((fun x : Vec3 =>
        observerDeformationNorm4 (kasnerDevelopment4.pullbackMetric kasnerWindowMap4)
          (mkSpacetimePt4 (-τ) x)) ''
        Metric.closedBall (0 : Vec3) (- -τ)) = {c} := by
      ext y; constructor
      · rintro ⟨x, _, rfl⟩; exact Set.mem_singleton_iff.mpr (hpt x)
      · intro hy
        rw [Set.mem_singleton_iff.mp hy]
        refine ⟨0, ?_, hpt 0⟩
        rw [Metric.mem_closedBall, dist_self, neg_neg]; linarith [hτ.1, hr0]
    rw [himg, csSup_singleton]
  let g : ℝ → ℝ := fun τ => τ * (Real.exp (- 3 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * (-τ)))) ^ 2
  have hint_eq : (∫ τ in r..1,
      τ * (windowDeformationMax4 kasnerDevelopment4 kasnerWindowMap4 (-τ)) ^ 2) =
      ∫ τ in r..1, g τ := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hr1.le] at hτ
    dsimp [g]; rw [hH_val τ hτ]
  have hg_cont : Continuous g := by
    dsimp [g]; fun_prop
  have hg_le1 : ∀ τ ∈ Icc r 1, g τ ≤ 1 := by
    intro τ hτ
    dsimp [g]
    have hexp_le : Real.exp (- 3 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * (-τ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [hτ.2])
    have hsq_le : (Real.exp (- 3 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * (-τ)))) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos (- 3 * ((1 / 2 : ℝ) + (1 / 30 : ℝ) * (-τ))), hexp_le]
    nlinarith [hτ.1, hτ.2, hr0, hsq_le]
  have hint_le1 : (∫ τ in r..1, g τ) ≤ 1 := by
    have hle : (∫ τ in r..1, g τ) ≤ ∫ _τ in r..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hr1.le (hg_cont.intervalIntegrable r 1)
        intervalIntegrable_const hg_le1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    linarith
  have hr_exp : r < Real.exp (- 2 / (ε ^ 2)) :=
    lt_of_lt_of_le hr_lt (min_le_right _ _)
  have hlog_r : Real.log r < - 2 / (ε ^ 2) := by
    calc Real.log r
        < Real.log (Real.exp (- 2 / (ε ^ 2))) := Real.log_lt_log hr0 hr_exp
      _ = - 2 / (ε ^ 2) := Real.log_exp _
  have hlog_div : Real.log (1 / r) = - Real.log r := by
    rw [one_div, Real.log_inv]
  have h1_le : (1 : ℝ) ≤ θ * Real.log (1 / r) := by
    rw [hlog_div]
    dsimp [θ]
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hneg_div : - 2 / (ε ^ 2) = - (2 / (ε ^ 2)) := neg_div _ _
    have hgt : 2 / (ε ^ 2) < - Real.log r := by linarith
    have hmul := mul_lt_mul_of_pos_left hgt (half_pos hε2_pos)
    have hcancel : (ε ^ 2 / 2) * (2 / (ε ^ 2)) = 1 := by field_simp [hε2_pos.ne']
    linarith
  rw [hint_eq]
  exact le_trans hint_le1 h1_le

/-- Complete non-flat end-to-end instantiation of `shrinking_vacuum_end_continuation` on 4D
Kasner `(-1/3, 2/3, 2/3)` vacuum spacetime, together with explicit non-flatness (`Rm ≠ 0`) at
every spacetime point. -/
theorem kasner_shrinking_end_continuation_witness :
    (∀ q : SpacetimePt4,
      riemann4 (kasnerDevelopment4.gChart (OpenPartialHomeomorph.refl SpacetimePt4)) q 0 1 0 1 ≠ 0) ∧
    (∃ p : SpacetimePt4, ∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
      ∀ q ∈ shrinkingCone4 1, -a < q 0 → kasnerWindowMap4 q ∈ O) := by
  refine ⟨fun q => (riemann4_kasnerLogMetric4_0101 q).2, ?_⟩
  obtain ⟨ε, hε, hmain⟩ := shrinking_vacuum_end_continuation 32 (by norm_num)
  exact hmain SpacetimePt4 kasnerDevelopment4 kasnerDevelopment4_isMaximal
    1 zero_lt_one kasnerWindowMap4 kasnerWindow4
    (kasnerWindow4_smallLogDeformation ε hε)

/-! ### 6. Singular Kasner `(-1/3, 2/3, 2/3)` Logarithmic-Threshold Witness (`t ↑ 0`) -/

/-- Scale factors `(1, (-t)^{-1/3}, (-t)^{2/3}, (-t)^{2/3})` of the singular 4D Kasner
`(-1/3, 2/3, 2/3)` vacuum solution approaching its terminal singularity as `t ↑ 0` (`t < 0`). -/
def kasnerSingularScale4 (μ : Fin 4) (t : ℝ) : ℝ :=
  if μ = 0 then 1
  else if μ = 1 then (-t) ^ (-1 / 3 : ℝ)
  else (-t) ^ (2 / 3 : ℝ)

/-- Singular 4D Kasner `(-1/3, 2/3, 2/3)` metric `diag(-1, (-t)^{-2/3}, (-t)^{4/3}, (-t)^{4/3})`
on `{q | q 0 < 0}`. -/
def kasnerSingularMetric4 : Sym2Field4 :=
  diagonalTimeMetric4 kasnerSingularScale4

lemma kasnerSingularMetric4_eq_of_neg {q : SpacetimePt4} (hq : q 0 < 0) :
    kasnerSingularMetric4 q =
      Matrix.diagonal (fun μ : Fin 4 =>
        if μ = 0 then -1
        else if μ = 1 then (-q 0) ^ (-2 / 3 : ℝ)
        else (-q 0) ^ (4 / 3 : ℝ)) := by
  have hpos : 0 < -q 0 := neg_pos.mpr hq
  ext α β
  by_cases hαβ : α = β
  · subst hαβ
    dsimp [kasnerSingularMetric4, diagonalTimeMetric4, kasnerSingularScale4]
    simp only [Matrix.diagonal_apply_eq]
    by_cases h0 : α = 0
    · subst h0; simp
    · by_cases h1 : α = 1
      · subst h1; simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; norm_num
      · simp only [h0, h1, ↓reduceIte]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; norm_num
  · simp [kasnerSingularMetric4, diagonalTimeMetric4, Matrix.diagonal_apply_ne _ hαβ]

/-- Pointwise observer deformation norm squared `|∇T|_G²(q) = ((-q 0)⁻¹)²` on the singular 4D
Kasner `(-1/3, 2/3, 2/3)` metric for `q 0 < 0`. -/
lemma observerDeformationNormSq4_kasnerSingularMetric4 {q : SpacetimePt4} (hq : q 0 < 0) :
    observerDeformationNormSq4 kasnerSingularMetric4 q = ((-q 0)⁻¹) ^ 2 := by
  have hpos : 0 < -q 0 := neg_pos.mpr hq
  have ha_pos : ∀ μ : Fin 4, 0 < kasnerSingularScale4 μ (q 0) := by
    intro μ; dsimp [kasnerSingularScale4]
    by_cases h0 : μ = 0
    · subst h0; simp
    · by_cases h1 : μ = 1 <;> simp [h0, h1, Real.rpow_pos_of_pos hpos]
  let a' : Fin 4 → ℝ := fun μ =>
    if μ = 0 then 0
    else if μ = 1 then (1 / 3 : ℝ) * (-q 0) ^ (-4 / 3 : ℝ)
    else - (2 / 3 : ℝ) * (-q 0) ^ (-1 / 3 : ℝ)
  have ha_deriv : ∀ μ : Fin 4, HasDerivAt (kasnerSingularScale4 μ) (a' μ) (q 0) := by
    have hd_neg : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) (q 0) := (hasDerivAt_id' (q 0)).neg
    intro μ
    by_cases h0 : μ = 0
    · subst h0
      have hfn : kasnerSingularScale4 0 = fun _ => 1 := by funext s; simp [kasnerSingularScale4]
      rw [hfn]; simpa [a'] using hasDerivAt_const (q 0) (1 : ℝ)
    · by_cases h1 : μ = 1
      · subst h1
        have hfn : kasnerSingularScale4 1 = fun s => (-s) ^ (-1 / 3 : ℝ) := by
          funext s; simp [kasnerSingularScale4]
        rw [hfn]
        have hd := hd_neg.rpow_const (p := (-1 / 3 : ℝ)) (Or.inl hpos.ne')
        convert hd using 1
        dsimp only [a']; simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
        have hexp : (-1 / 3 : ℝ) - 1 = -4 / 3 := by norm_num
        rw [hexp]; ring
      · have hfn : kasnerSingularScale4 μ = fun s => (-s) ^ (2 / 3 : ℝ) := by
          funext s; simp [kasnerSingularScale4, h0, h1]
        rw [hfn]
        have hd := hd_neg.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hpos.ne')
        convert hd using 1
        dsimp only [a']; simp only [h0, h1, ↓reduceIte]
        have hexp : (2 / 3 : ℝ) - 1 = -1 / 3 := by norm_num
        rw [hexp]; ring
  rw [kasnerSingularMetric4, observerDeformationNormSq4_diagonalTimeMetric4_at ha_pos ha_deriv]
  have hr1 : ((1 / 3 : ℝ) * (-q 0) ^ (-4 / 3 : ℝ)) / ((-q 0) ^ (-1 / 3 : ℝ)) =
      (1 / 3 : ℝ) * (-q 0)⁻¹ := by
    rw [mul_div_assoc, ← Real.rpow_sub hpos]
    have hexp : (-4 / 3 : ℝ) - (-1 / 3 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hr2 : (- (2 / 3 : ℝ) * (-q 0) ^ (-1 / 3 : ℝ)) / ((-q 0) ^ (2 / 3 : ℝ)) =
      - (2 / 3 : ℝ) * (-q 0)⁻¹ := by
    rw [mul_div_assoc, ← Real.rpow_sub hpos]
    have hexp : (-1 / 3 : ℝ) - (2 / 3 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hs0 : kasnerSingularScale4 0 (q 0) = 1 := rfl
  have hs1 : kasnerSingularScale4 1 (q 0) = (-q 0) ^ (-1 / 3 : ℝ) := rfl
  have hs2 : kasnerSingularScale4 2 (q 0) = (-q 0) ^ (2 / 3 : ℝ) := rfl
  have hs3 : kasnerSingularScale4 3 (q 0) = (-q 0) ^ (2 / 3 : ℝ) := rfl
  have ha'1 : a' 1 = (1 / 3 : ℝ) * (-q 0) ^ (-4 / 3 : ℝ) := rfl
  have ha'2 : a' 2 = - (2 / 3 : ℝ) * (-q 0) ^ (-1 / 3 : ℝ) := rfl
  have ha'3 : a' 3 = - (2 / 3 : ℝ) * (-q 0) ^ (-1 / 3 : ℝ) := rfl
  rw [hs0, hs1, hs2, hs3, ha'1, ha'2, ha'3, hr1, hr2]; ring

/-- On the singular 4D Kasner `(-1/3, 2/3, 2/3)` solution approaching `t ↑ 0`, the scale-invariant
logarithmic deformation ratio `(∫_r^R τ |∇T(-τ, 0)|_G² dτ) / log(R / r)` equals `1 > 0` for all
`0 < r < R`, confirming sharpness of the positive logarithmic concentration threshold in
`shrinking_vacuum_end_continuation`. -/
theorem kasnerSingularMetric4_logAvg_eq_one {R r : ℝ} (hr_pos : 0 < r) (hrR : r < R) :
    (∫ τ in r..R,
        τ * observerDeformationNormSq4 kasnerSingularMetric4 (mkSpacetimePt4 (-τ) 0)) /
      Real.log (R / r) = 1 := by
  have hR_pos : 0 < R := lt_trans hr_pos hrR
  have hint_congr : (∫ τ in r..R,
      τ * observerDeformationNormSq4 kasnerSingularMetric4 (mkSpacetimePt4 (-τ) 0)) =
      ∫ τ in r..R, τ⁻¹ := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hrR.le] at hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le hr_pos hτ.1
    have hneg : (mkSpacetimePt4 (-τ) 0) 0 < 0 := by simp [mkSpacetimePt4]; linarith
    rw [observerDeformationNormSq4_kasnerSingularMetric4 hneg]
    have ht0 : - (mkSpacetimePt4 (-τ) 0) 0 = τ := by simp [mkSpacetimePt4]
    rw [ht0]; field_simp [hτ_pos.ne']
  have hint_log : (∫ τ in r..R, τ⁻¹) = Real.log (R / r) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.log) (f' := fun τ => τ⁻¹) (a := r) (b := R)
      (fun τ hτ => by
        rw [uIcc_of_le hrR.le] at hτ
        exact Real.hasDerivAt_log (lt_of_lt_of_le hr_pos hτ.1).ne')
      ((continuousOn_inv₀.mono fun τ hτ => by
        rw [uIcc_of_le hrR.le] at hτ
        exact (lt_of_lt_of_le hr_pos hτ.1).ne').intervalIntegrable)
    rw [hftc, ← Real.log_div hR_pos.ne' hr_pos.ne']
  have hlog_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr_pos).mpr hrR)
  rw [hint_congr, hint_log, div_self hlog_pos.ne']

end TruthMines.VacuumShrinkingEndContinuation
end
