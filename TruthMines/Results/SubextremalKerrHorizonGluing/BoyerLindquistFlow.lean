module

public import TruthMines.Results.SubextremalKerrHorizonGluing.BoyerLindquistGenerator

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### 4C. Real-Analytic Picard Geodesic Flow and Grönwall Uniqueness -/

def extBCF01 (f : BCF01) (t : ℝ) : ℝ :=
  f (Set.projIcc 0 1 zero_le_one t)

lemma continuous_extBCF01 (f : BCF01) : Continuous (extBCF01 f) :=
  f.continuous.comp continuous_projIcc

lemma extBCF01_of_mem (f : BCF01) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    extBCF01 f t = f ⟨t, ht⟩ := by
  unfold extBCF01
  rw [Set.projIcc_of_mem zero_le_one ht]

def rawIntBCF01 (f : BCF01) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, extBCF01 f t

lemma hasStrictDerivAt_rawIntBCF01 (f : BCF01) (u : ℝ) :
    HasStrictDerivAt (rawIntBCF01 f) (extBCF01 f u) u :=
  (continuous_extBCF01 f).integral_hasStrictDerivAt 0 u

lemma continuous_rawIntBCF01 (f : BCF01) : Continuous (rawIntBCF01 f) :=
  continuous_iff_continuousAt.mpr fun u => (hasStrictDerivAt_rawIntBCF01 f u).hasDerivAt.continuousAt

@[simp]
lemma rawIntBCF01_zero (f : BCF01) : rawIntBCF01 f 0 = 0 :=
  intervalIntegral.integral_same

def intBCF01 : BCF01 →L[ℝ] BCF01 :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun s : UnitInterval01 => rawIntBCF01 f s.1,
           (continuous_rawIntBCF01 f).comp continuous_subtype_val⟩
      map_add' := fun f g => by
        ext s
        show rawIntBCF01 (f + g) s.1 = rawIntBCF01 f s.1 + rawIntBCF01 g s.1
        unfold rawIntBCF01
        have hcongr : extBCF01 (f + g) = fun t => extBCF01 f t + extBCF01 g t := rfl
        rw [hcongr]
        exact intervalIntegral.integral_add
          ((continuous_extBCF01 f).intervalIntegrable 0 s.1)
          ((continuous_extBCF01 g).intervalIntegrable 0 s.1)
      map_smul' := fun c f => by
        ext s
        show rawIntBCF01 (c • f) s.1 = c * rawIntBCF01 f s.1
        unfold rawIntBCF01
        have hcongr : extBCF01 (c • f) = fun t => c * extBCF01 f t := rfl
        rw [hcongr]
        exact intervalIntegral.integral_const_mul c _ }
    1
    (fun f => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun s => ?_
      change ‖∫ t in (0 : ℝ)..s.1, extBCF01 f t‖ ≤ ‖f‖
      have h1 : ‖∫ t in (0 : ℝ)..s.1, extBCF01 f t‖ ≤ ‖f‖ * |s.1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ =>
          BoundedContinuousFunction.norm_coe_le_norm f (Set.projIcc 0 1 zero_le_one t)
      have hs0 : 0 ≤ s.1 := s.2.1
      have hs1 : s.1 ≤ 1 := s.2.2
      rw [sub_zero, abs_of_nonneg hs0] at h1
      nlinarith [norm_nonneg f])

@[simp]
lemma intBCF01_apply (f : BCF01) (s : UnitInterval01) :
    intBCF01 f s = rawIntBCF01 f s.1 := rfl

abbrev GeodStateBCF := (Fin 4 → BCF01) × (Fin 4 → BCF01)

def geodPosDomainBCF : Set GeodStateBCF :=
  {γV | ∀ s : UnitInterval01, 0 < γV.1 1 s}

lemma isOpen_geodPosDomainBCF : IsOpen geodPosDomainBCF := by
  rw [Metric.isOpen_iff]
  intro γV hγV
  have hs0_mem : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : UnitInterval01) ∈ (Set.univ : Set UnitInterval01) :=
    Set.mem_univ _
  obtain ⟨s_min, _, hs_min⟩ :=
    isCompact_univ.exists_isMinOn ⟨_, hs0_mem⟩ (γV.1 1).continuous.continuousOn
  let m := γV.1 1 s_min
  have hm_pos : 0 < m := hγV s_min
  refine ⟨m / 2, half_pos hm_pos, fun γV' hball s => ?_⟩
  have hdist : ‖γV' - γV‖ < m / 2 := by simpa [dist_eq_norm] using hball
  have h1 : ‖γV'.1 - γV.1‖ ≤ ‖γV' - γV‖ := norm_fst_le (γV' - γV)
  have h2 : ‖γV'.1 1 - γV.1 1‖ ≤ ‖γV'.1 - γV.1‖ := norm_le_pi_norm (γV'.1 - γV.1) 1
  have h3 : |γV'.1 1 s - γV.1 1 s| ≤ ‖γV'.1 1 - γV.1 1‖ := by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γV'.1 1 - γV.1 1) s
  have hge : m ≤ γV.1 1 s := hs_min (Set.mem_univ s)
  have habs : -(m / 2) < γV'.1 1 s - γV.1 1 s := (abs_lt.mp (by linarith)).1
  linarith

def chrisBCF (isNorth : Bool) (M₁ a₁ : ℝ) (σ α β : Fin 4) : (Fin 4 → BCF01) → BCF01 :=
  Classical.choose (liftableAnalyticOn_christoffel4_kerrIngoingPolarMetric4 isNorth M₁ a₁ σ α β)

lemma contDiffAt_chrisBCF (isNorth : Bool) (M₁ a₁ : ℝ) (σ α β : Fin 4)
    {γ : Fin 4 → BCF01} (hγ : ∀ s : UnitInterval01, 0 < γ 1 s) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (chrisBCF isNorth M₁ a₁ σ α β) γ :=
  (Classical.choose_spec
    (liftableAnalyticOn_christoffel4_kerrIngoingPolarMetric4 isNorth M₁ a₁ σ α β)).1 γ hγ

lemma chrisBCF_apply (isNorth : Bool) (M₁ a₁ : ℝ) (σ α β : Fin 4)
    {γ : Fin 4 → BCF01} (hγ : ∀ s : UnitInterval01, 0 < γ 1 s) (s : UnitInterval01) :
    chrisBCF isNorth M₁ a₁ σ α β γ s =
      christoffel4 (kerrIngoingPolarMetric4 isNorth M₁ a₁) (vecAtBCF01 γ s) σ α β :=
  (Classical.choose_spec
    (liftableAnalyticOn_christoffel4_kerrIngoingPolarMetric4 isNorth M₁ a₁ σ α β)).2 γ hγ s

def geodRHS_BCF (isNorth : Bool) (M₁ a₁ : ℝ) (γV : GeodStateBCF) : GeodStateBCF :=
  (γV.2,
   fun σ => - ∑ α : Fin 4, ∑ β : Fin 4,
     chrisBCF isNorth M₁ a₁ σ α β γV.1 * γV.2 α * γV.2 β)

lemma contDiffAt_geodRHS_BCF (isNorth : Bool) (M₁ a₁ : ℝ)
    {γV : GeodStateBCF} (hγV : γV ∈ geodPosDomainBCF) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (geodRHS_BCF isNorth M₁ a₁) γV := by
  unfold geodRHS_BCF
  refine contDiffAt_snd.prodMk (contDiffAt_pi.mpr fun σ => ?_)
  refine ContDiffAt.neg (ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => ?_)
  have hΓ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun q : GeodStateBCF => chrisBCF isNorth M₁ a₁ σ α β q.1) γV :=
    (contDiffAt_chrisBCF isNorth M₁ a₁ σ α β hγV).comp γV contDiffAt_fst
  have hVα : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun q : GeodStateBCF => q.2 α) γV :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => BCF01) α).contDiff.contDiffAt).comp
      γV contDiffAt_snd
  have hVβ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun q : GeodStateBCF => q.2 β) γV :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => BCF01) β).contDiff.contDiffAt).comp
      γV contDiffAt_snd
  exact (hΓ.mul hVα).mul hVβ

def intGeodState : GeodStateBCF →L[ℝ] GeodStateBCF :=
  (ContinuousLinearMap.pi fun i => intBCF01.comp (ContinuousLinearMap.proj i)).prodMap
    (ContinuousLinearMap.pi fun i => intBCF01.comp (ContinuousLinearMap.proj i))

@[simp]
lemma intGeodState_fst (γV : GeodStateBCF) (i : Fin 4) :
    (intGeodState γV).1 i = intBCF01 (γV.1 i) := rfl

@[simp]
lemma intGeodState_snd (γV : GeodStateBCF) (i : Fin 4) :
    (intGeodState γV).2 i = intBCF01 (γV.2 i) := rfl

def blInitGeodState (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ) (p : ℝ × ℝ × ℝ) : GeodStateBCF :=
  (fun i => constBCF01 (mkVec4 vK₁ r₁ p.2.1 p.2.2 i),
   fun i => constBCF01 (blOutgoingNullVec4 isNorth M₁ a₁ r₁ p.2.1 p.2.2 i))

lemma contDiff_blInitGeodState (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ vK₁ : ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (blInitGeodState isNorth M₁ a₁ vK₁ r₁) := by
  unfold blInitGeodState
  have hp2 : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : ℝ × ℝ × ℝ => p.2) := contDiff_snd
  refine (contDiff_pi.mpr fun i => ?_).prodMk (contDiff_pi.mpr fun i => ?_)
  · refine constBCF01.contDiff.comp ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_fst.comp hp2
    · exact contDiff_snd.comp hp2
  · have hL := (contDiff_blOutgoingNullVec4 (n := (⊤ : WithTop ℕ∞)) isNorth hM₁ hr₁ a₁).comp hp2
    exact constBCF01.contDiff.comp ((coordCLM4 i).contDiff.comp hL)

def blPicardMap (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ)
    (u : (ℝ × ℝ × ℝ) × GeodStateBCF) : GeodStateBCF :=
  u.2 - blInitGeodState isNorth M₁ a₁ vK₁ r₁ u.1 -
    u.1.1 • intGeodState (geodRHS_BCF isNorth M₁ a₁ u.2)

lemma contDiffAt_blPicardMap (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ vK₁ : ℝ)
    {u : (ℝ × ℝ × ℝ) × GeodStateBCF} (hu : u.2 ∈ geodPosDomainBCF) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blPicardMap isNorth M₁ a₁ vK₁ r₁) u := by
  unfold blPicardMap
  have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Prod.snd u := contDiffAt_snd
  have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun w : (ℝ × ℝ × ℝ) × GeodStateBCF => blInitGeodState isNorth M₁ a₁ vK₁ r₁ w.1) u :=
    (contDiff_blInitGeodState isNorth hM₁ hr₁ a₁ vK₁).contDiffAt.comp u contDiffAt_fst
  have hτ : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun w : (ℝ × ℝ × ℝ) × GeodStateBCF => w.1.1) u :=
    contDiffAt_fst.comp u contDiffAt_fst
  have h3 : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun w : (ℝ × ℝ × ℝ) × GeodStateBCF => intGeodState (geodRHS_BCF isNorth M₁ a₁ w.2)) u :=
    intGeodState.contDiff.contDiffAt.comp u
      ((contDiffAt_geodRHS_BCF isNorth M₁ a₁ hu).comp u contDiffAt_snd)
  exact (h1.sub h2).sub (hτ.smul h3)

/-- Pointwise 1st-order geodesic ODE vector field on `Vec4 × Vec4`. -/
def kerrGeodFieldPt (isNorth : Bool) (M₁ a₁ : ℝ) (q : Vec4 × Vec4) : Vec4 × Vec4 :=
  (q.2,
   WithLp.toLp 2 fun σ => - ∑ α : Fin 4, ∑ β : Fin 4,
     christoffel4 (kerrIngoingPolarMetric4 isNorth M₁ a₁) q.1 σ α β * q.2 α * q.2 β)

lemma contDiffAt_kerrGeodFieldPt (isNorth : Bool) (M₁ a₁ : ℝ)
    {q : Vec4 × Vec4} (hq : 0 < q.1 1) :
    ContDiffAt ℝ 1 (kerrGeodFieldPt isNorth M₁ a₁) q := by
  have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M₁ a₁
  have hca_g : ∀ c d : Fin 4,
      ContDiffAt ℝ 2 (fun z => kerrIngoingPolarMetric4 isNorth M₁ a₁ z c d) q.1 := fun c d =>
    ((hvac.smooth c d).of_le (by simp)).contDiffAt (isOpen_kerrPositiveRadiusDomain4.mem_nhds hq)
  have hdg : ∀ u c d : Fin 4,
      ContDiffAt ℝ 1 (pderiv4 u (fun z => kerrIngoingPolarMetric4 isNorth M₁ a₁ z c d)) q.1 :=
    fun u c d => contDiffAt_pderiv4 (n := 1) u (hca_g c d) (by norm_num)
  have hdet : (kerrIngoingPolarMetric4 isNorth M₁ a₁ q.1).det ≠ 0 :=
    ne_of_lt (hvac.lorentzian q.1 hq).det_neg
  have hΓ : ∀ σ α β : Fin 4,
      ContDiffAt ℝ 1 (fun z => christoffel4 (kerrIngoingPolarMetric4 isNorth M₁ a₁) z σ α β) q.1 := by
    intro σ α β
    unfold christoffel4
    refine contDiffAt_const.mul (ContDiffAt.sum fun ρ _ => ?_)
    exact (contDiffAt_matrix_inv_entry4 (n := 1)
      (fun c d => (hca_g c d).of_le (by norm_num)) hdet σ ρ).mul
      (((hdg α β ρ).add (hdg β α ρ)).sub (hdg ρ α β))
  unfold kerrGeodFieldPt
  refine contDiffAt_snd.prodMk
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp q
      (contDiffAt_pi.mpr fun σ => ?_))
  refine ContDiffAt.neg (ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => ?_)
  exact (((hΓ σ α β).comp q contDiffAt_fst).mul
    ((coordCLM4 α).contDiff.contDiffAt.comp q contDiffAt_snd)).mul
    ((coordCLM4 β).contDiff.contDiffAt.comp q contDiffAt_snd)

/-- Grönwall ODE uniqueness: for any fixed `(Y₀_init : GeodStateBCF)` and `τ : ℝ`, at most one
curve `γV ∈ geodPosDomainBCF` satisfies `γV = Y₀_init + τ • intGeodState (geodRHS_BCF b M₁ a₁ γV)`. -/
lemma geodPicard_unique (isNorth : Bool) (M₁ a₁ τ : ℝ) (Y_init : GeodStateBCF)
    {γV₁ γV₂ : GeodStateBCF}
    (hpos₁ : γV₁ ∈ geodPosDomainBCF) (hpos₂ : γV₂ ∈ geodPosDomainBCF)
    (heq₁ : γV₁ = Y_init + τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₁))
    (heq₂ : γV₂ = Y_init + τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₂)) :
    γV₁ = γV₂ := by
  -- Find positive lower bound `r_min > 0` and norm upper bound `R_max` on `[0, 1]`:
  have hs0_mem : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : UnitInterval01) ∈ (Set.univ : Set UnitInterval01) :=
    Set.mem_univ _
  obtain ⟨s₁, _, hs₁⟩ :=
    isCompact_univ.exists_isMinOn ⟨_, hs0_mem⟩ (γV₁.1 1).continuous.continuousOn
  obtain ⟨s₂, _, hs₂⟩ :=
    isCompact_univ.exists_isMinOn ⟨_, hs0_mem⟩ (γV₂.1 1).continuous.continuousOn
  let r_min := min (γV₁.1 1 s₁) (γV₂.1 1 s₂)
  have hr_min_pos : 0 < r_min := lt_min (hpos₁ s₁) (hpos₂ s₂)
  let R_max := max 1 (max ‖γV₁‖ ‖γV₂‖)
  have hR_pos : 0 < R_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Compact convex phase box inside `{q.1 1 > 0}`:
  let K_box : Set (Vec4 × Vec4) :=
    {q | q.1 1 ∈ Icc (r_min / 2) (2 * R_max) ∧
      (∀ i : Fin 4, q.1 i ∈ Icc (-2 * R_max) (2 * R_max)) ∧
      (∀ i : Fin 4, q.2 i ∈ Icc (-2 * R_max) (2 * R_max))}
  have hK_sub : ∀ q ∈ K_box, 0 < q.1 1 := fun q hq =>
    lt_of_lt_of_le (half_pos hr_min_pos) hq.1.1
  have hK_conv : Convex ℝ K_box := by
    intro x hx y hy a b ha hb hab
    refine ⟨convex_Icc _ _ hx.1 hy.1 ha hb hab,
      fun i => convex_Icc _ _ (hx.2.1 i) (hy.2.1 i) ha hb hab,
      fun i => convex_Icc _ _ (hx.2.2 i) (hy.2.2 i) ha hb hab⟩
  have hK_closed : IsClosed K_box := by
    have h1 : IsClosed {q : Vec4 × Vec4 | q.1 1 ∈ Icc (r_min / 2) (2 * R_max)} :=
      isClosed_Icc.preimage ((coordCLM4 1).continuous.comp continuous_fst)
    have h2 : IsClosed {q : Vec4 × Vec4 | ∀ i : Fin 4, q.1 i ∈ Icc (-2 * R_max) (2 * R_max)} := by
      have hi : IsClosed (⋂ i : Fin 4, {q : Vec4 × Vec4 | q.1 i ∈ Icc (-2 * R_max) (2 * R_max)}) :=
        isClosed_iInter fun i => isClosed_Icc.preimage ((coordCLM4 i).continuous.comp continuous_fst)
      convert hi; ext q; simp
    have h3 : IsClosed {q : Vec4 × Vec4 | ∀ i : Fin 4, q.2 i ∈ Icc (-2 * R_max) (2 * R_max)} := by
      have hi : IsClosed (⋂ i : Fin 4, {q : Vec4 × Vec4 | q.2 i ∈ Icc (-2 * R_max) (2 * R_max)}) :=
        isClosed_iInter fun i => isClosed_Icc.preimage ((coordCLM4 i).continuous.comp continuous_snd)
      convert hi; ext q; simp
    exact h1.inter (h2.inter h3)
  have hK_bdd : Bornology.IsBounded K_box := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Vec4 × Vec4)]
    refine ⟨8 * R_max, fun q hq => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hq1 : ‖q.1‖ ≤ 4 * R_max := by
      have hsq : ‖q.1‖ ^ 2 ≤ (4 * R_max) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hb : ∀ i : Fin 4, ‖q.1 i‖ ^ 2 ≤ (2 * R_max) ^ 2 := fun i => by
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [(hq.2.1 i).1, (hq.2.1 i).2, hR_pos]
        simp only [Fin.sum_univ_four]
        nlinarith [hb 0, hb 1, hb 2, hb 3]
      nlinarith [norm_nonneg q.1, hR_pos]
    have hq2 : ‖q.2‖ ≤ 4 * R_max := by
      have hsq : ‖q.2‖ ^ 2 ≤ (4 * R_max) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hb : ∀ i : Fin 4, ‖q.2 i‖ ^ 2 ≤ (2 * R_max) ^ 2 := fun i => by
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [(hq.2.2 i).1, (hq.2.2 i).2, hR_pos]
        simp only [Fin.sum_univ_four]
        nlinarith [hb 0, hb 1, hb 2, hb 3]
      nlinarith [norm_nonneg q.2, hR_pos]
    calc ‖q‖ = max ‖q.1‖ ‖q.2‖ := rfl
      _ ≤ 8 * R_max := max_le (by linarith) (by linarith)
  have hK_comp : IsCompact K_box := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  -- Both curves lie in `K_box` for all `s : UnitInterval01`:
  let ptOf (γV : GeodStateBCF) (s : UnitInterval01) : Vec4 × Vec4 :=
    (vecAtBCF01 γV.1 s, vecAtBCF01 γV.2 s)
  have hmem_K : ∀ s : UnitInterval01, ptOf γV₁ s ∈ K_box ∧ ptOf γV₂ s ∈ K_box := by
    intro s
    have hbd1 : ∀ i : Fin 4, |γV₁.1 i s| ≤ R_max := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γV₁.1 i) s)
        (le_trans (norm_le_pi_norm γV₁.1 i)
          (le_trans (norm_fst_le γV₁) (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hbd1' : ∀ i : Fin 4, |γV₁.2 i s| ≤ R_max := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γV₁.2 i) s)
        (le_trans (norm_le_pi_norm γV₁.2 i)
          (le_trans (norm_snd_le γV₁) (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hbd2 : ∀ i : Fin 4, |γV₂.1 i s| ≤ R_max := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γV₂.1 i) s)
        (le_trans (norm_le_pi_norm γV₂.1 i)
          (le_trans (norm_fst_le γV₂) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hbd2' : ∀ i : Fin 4, |γV₂.2 i s| ≤ R_max := fun i =>
      le_trans (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (γV₂.2 i) s)
        (le_trans (norm_le_pi_norm γV₂.2 i)
          (le_trans (norm_snd_le γV₂) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hr1 : r_min ≤ γV₁.1 1 s := le_trans (min_le_left _ _) (hs₁ (Set.mem_univ s))
    have hr2 : r_min ≤ γV₂.1 1 s := le_trans (min_le_right _ _) (hs₂ (Set.mem_univ s))
    constructor
    · refine ⟨⟨by show r_min / 2 ≤ γV₁.1 1 s; linarith,
               by show γV₁.1 1 s ≤ 2 * R_max; linarith [(abs_le.mp (hbd1 1)).2, hR_pos]⟩,
              fun i => ⟨by show -2 * R_max ≤ γV₁.1 i s; linarith [(abs_le.mp (hbd1 i)).1, hR_pos],
                        by show γV₁.1 i s ≤ 2 * R_max; linarith [(abs_le.mp (hbd1 i)).2, hR_pos]⟩,
              fun i => ⟨by show -2 * R_max ≤ γV₁.2 i s; linarith [(abs_le.mp (hbd1' i)).1, hR_pos],
                        by show γV₁.2 i s ≤ 2 * R_max; linarith [(abs_le.mp (hbd1' i)).2, hR_pos]⟩⟩
    · refine ⟨⟨by show r_min / 2 ≤ γV₂.1 1 s; linarith,
               by show γV₂.1 1 s ≤ 2 * R_max; linarith [(abs_le.mp (hbd2 1)).2, hR_pos]⟩,
              fun i => ⟨by show -2 * R_max ≤ γV₂.1 i s; linarith [(abs_le.mp (hbd2 i)).1, hR_pos],
                        by show γV₂.1 i s ≤ 2 * R_max; linarith [(abs_le.mp (hbd2 i)).2, hR_pos]⟩,
              fun i => ⟨by show -2 * R_max ≤ γV₂.2 i s; linarith [(abs_le.mp (hbd2' i)).1, hR_pos],
                        by show γV₂.2 i s ≤ 2 * R_max; linarith [(abs_le.mp (hbd2' i)).2, hR_pos]⟩⟩
  -- Lipschitz bound on `K_box`:
  let U_phase : Set (Vec4 × Vec4) := {q | 0 < q.1 1}
  have hU_open : IsOpen U_phase :=
    isOpen_lt continuous_const ((coordCLM4 1).continuous.comp continuous_fst)
  have hF_cd : ContDiffOn ℝ 1 (kerrGeodFieldPt isNorth M₁ a₁) U_phase := fun q hq =>
    (contDiffAt_kerrGeodFieldPt isNorth M₁ a₁ hq).contDiffWithinAt
  have hdf_cont : ContinuousOn (fun q => ‖fderiv ℝ (kerrGeodFieldPt isNorth M₁ a₁) q‖) K_box :=
    ((hF_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl).norm).mono hK_sub
  have hK_ne : K_box.Nonempty := ⟨ptOf γV₁ ⟨0, left_mem_Icc.mpr zero_le_one⟩, (hmem_K _).1⟩
  obtain ⟨q_max, _, hq_max⟩ := hK_comp.exists_isMaxOn hK_ne hdf_cont
  let L := ‖fderiv ℝ (kerrGeodFieldPt isNorth M₁ a₁) q_max‖
  have hLip : ∀ x ∈ K_box, ∀ y ∈ K_box,
      ‖kerrGeodFieldPt isNorth M₁ a₁ x - kerrGeodFieldPt isNorth M₁ a₁ y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    simpa [norm_sub_rev] using
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ)
        (fun q hq => (contDiffAt_kerrGeodFieldPt isNorth M₁ a₁ (hK_sub q hq)).differentiableAt one_ne_zero)
        (fun q hq => hq_max hq) hK_conv hy hx
  -- Apply Grönwall to the integral difference curve on `[0, 1]`:
  let ΔR : GeodStateBCF := geodRHS_BCF isNorth M₁ a₁ γV₁ - geodRHS_BCF isNorth M₁ a₁ γV₂
  let D_curve (u : ℝ) : Vec4 × Vec4 :=
    (WithLp.toLp 2 fun i => τ * rawIntBCF01 (ΔR.1 i) u,
     WithLp.toLp 2 fun i => τ * rawIntBCF01 (ΔR.2 i) u)
  let D_deriv (u : ℝ) : Vec4 × Vec4 :=
    (WithLp.toLp 2 fun i => τ * extBCF01 (ΔR.1 i) u,
     WithLp.toLp 2 fun i => τ * extBCF01 (ΔR.2 i) u)
  have hD_hasDeriv : ∀ u : ℝ, HasDerivAt D_curve (D_deriv u) u := by
    intro u
    let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    refine HasDerivAt.prodMk
      (eLp.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pi.mpr fun i =>
        ((hasStrictDerivAt_rawIntBCF01 (ΔR.1 i) u).hasDerivAt).const_mul τ))
      (eLp.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_pi.mpr fun i =>
        ((hasStrictDerivAt_rawIntBCF01 (ΔR.2 i) u).hasDerivAt).const_mul τ))
  have hD_cont : ContinuousOn D_curve (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun u => (hD_hasDeriv u).continuousAt).continuousOn
  have hD_zero : ‖D_curve 0‖ ≤ 0 := by
    have h0 : D_curve 0 = 0 := by
      refine Prod.ext ?_ ?_ <;> (ext i; simp [D_curve])
    simp [h0]
  have hD_val : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1),
      D_curve t = ptOf γV₁ ⟨t, ht⟩ - ptOf γV₂ ⟨t, ht⟩ := by
    intro t ht
    have hdiff : γV₁ - γV₂ = τ • intGeodState ΔR := by
      dsimp [ΔR]
      rw [map_sub, smul_sub]
      calc γV₁ - γV₂
          = (Y_init + τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₁)) -
              (Y_init + τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₂)) := by
            conv_lhs => rw [heq₁, heq₂]
        _ = τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₁) -
              τ • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV₂) := by abel
    refine Prod.ext ?_ ?_
    · ext i
      have hi := congr_arg (fun q : GeodStateBCF => q.1 i ⟨t, ht⟩) hdiff
      simpa [D_curve, ptOf] using hi.symm
    · ext i
      have hi := congr_arg (fun q : GeodStateBCF => q.2 i ⟨t, ht⟩) hdiff
      simpa [D_curve, ptOf] using hi.symm
  have hD_deriv_val : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1),
      D_deriv t = τ • (kerrGeodFieldPt isNorth M₁ a₁ (ptOf γV₁ ⟨t, ht⟩) -
                       kerrGeodFieldPt isNorth M₁ a₁ (ptOf γV₂ ⟨t, ht⟩)) := by
    intro t ht
    let s : UnitInterval01 := ⟨t, ht⟩
    refine Prod.ext ?_ ?_
    · ext i
      simp [D_deriv, ΔR, geodRHS_BCF, kerrGeodFieldPt, ptOf, extBCF01_of_mem _ ht]
    · ext σ
      simp only [D_deriv, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        extBCF01_of_mem _ ht, kerrGeodFieldPt]
      change τ * ((geodRHS_BCF isNorth M₁ a₁ γV₁).2 σ s -
                  (geodRHS_BCF isNorth M₁ a₁ γV₂).2 σ s) = _
      simp only [geodRHS_BCF]
      have h1 : (-(∑ α : Fin 4, ∑ β : Fin 4, chrisBCF isNorth M₁ a₁ σ α β γV₁.1 * γV₁.2 α * γV₁.2 β)) s =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 (kerrIngoingPolarMetric4 isNorth M₁ a₁) (vecAtBCF01 γV₁.1 s) σ α β *
              γV₁.2 α s * γV₁.2 β s := by
        simp [chrisBCF_apply isNorth M₁ a₁ σ _ _ hpos₁ s]
      have h2 : (-(∑ α : Fin 4, ∑ β : Fin 4, chrisBCF isNorth M₁ a₁ σ α β γV₂.1 * γV₂.2 α * γV₂.2 β)) s =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 (kerrIngoingPolarMetric4 isNorth M₁ a₁) (vecAtBCF01 γV₂.1 s) σ α β *
              γV₂.2 α s * γV₂.2 β s := by
        simp [chrisBCF_apply isNorth M₁ a₁ σ _ _ hpos₂ s]
      rw [h1, h2]
      have hpt1 : (ptOf γV₁ ⟨t, ht⟩).1 = vecAtBCF01 γV₁.1 s := rfl
      have hpt2 : (ptOf γV₂ ⟨t, ht⟩).1 = vecAtBCF01 γV₂.1 s := rfl
      have hpt1v : ∀ a : Fin 4, (ptOf γV₁ ⟨t, ht⟩).2 a = γV₁.2 a s := fun _ => rfl
      have hpt2v : ∀ a : Fin 4, (ptOf γV₂ ⟨t, ht⟩).2 a = γV₂.2 a s := fun _ => rfl
      simp only [Prod.smul_snd, Prod.snd_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        WithLp.ofLp_toLp, hpt1, hpt2, hpt1v, hpt2v]
  have hD_bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖D_deriv t‖ ≤ (|τ| * L) * ‖D_curve t‖ + 0 := by
    intro t ht
    have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    rw [hD_deriv_val ht_cc, hD_val ht_cc, add_zero, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hLip _ (hmem_K ⟨t, ht_cc⟩).1 _ (hmem_K ⟨t, ht_cc⟩).2) (abs_nonneg τ)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hD_cont
    (fun t ht => (hD_hasDeriv t).hasDerivWithinAt) hD_zero hD_bound
  have hD_eq_zero : ∀ s : UnitInterval01, ptOf γV₁ s = ptOf γV₂ s := by
    intro s
    have hle := hgron s.1 s.2
    rw [gronwallBound_ε0_δ0] at hle
    have h0 : D_curve s.1 = 0 := norm_le_zero_iff.mp hle
    rw [hD_val s.2] at h0
    exact sub_eq_zero.mp h0
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · ext s; exact congr_arg (fun v : Vec4 => v i) (congr_arg Prod.fst (hD_eq_zero s))
  · ext s; exact congr_arg (fun v : Vec4 => v i) (congr_arg Prod.snd (hD_eq_zero s))

lemma blPicardMap_eq_zero_iff (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ)
    (p : ℝ × ℝ × ℝ) (γV : GeodStateBCF) :
    blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, γV) = 0 ↔
      γV = blInitGeodState isNorth M₁ a₁ vK₁ r₁ p +
        p.1 • intGeodState (geodRHS_BCF isNorth M₁ a₁ γV) := by
  unfold blPicardMap
  rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm]

lemma blPicard_unique (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ) (p : ℝ × ℝ × ℝ)
    {γV₁ γV₂ : GeodStateBCF}
    (hpos₁ : γV₁ ∈ geodPosDomainBCF) (hpos₂ : γV₂ ∈ geodPosDomainBCF)
    (heq₁ : blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, γV₁) = 0)
    (heq₂ : blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, γV₂) = 0) :
    γV₁ = γV₂ :=
  geodPicard_unique isNorth M₁ a₁ p.1 (blInitGeodState isNorth M₁ a₁ vK₁ r₁ p) hpos₁ hpos₂
    ((blPicardMap_eq_zero_iff _ _ _ _ _ p γV₁).mp heq₁)
    ((blPicardMap_eq_zero_iff _ _ _ _ _ p γV₂).mp heq₂)

open Classical in
/-- Unique Picard geodesic curve solution in `geodPosDomainBCF` whenever it exists, defaulting to
`blInitGeodState` outside the existence neighborhood. -/
def blGeodSol (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ) (p : ℝ × ℝ × ℝ) : GeodStateBCF :=
  if h : ∃ γV ∈ geodPosDomainBCF, blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, γV) = 0
  then Classical.choose h
  else blInitGeodState isNorth M₁ a₁ vK₁ r₁ p

lemma blGeodSol_eq_of_sol (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ) (p : ℝ × ℝ × ℝ)
    {γV : GeodStateBCF} (hpos : γV ∈ geodPosDomainBCF)
    (hsol : blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, γV) = 0) :
    blGeodSol isNorth M₁ a₁ vK₁ r₁ p = γV := by
  classical
  have hex : ∃ q ∈ geodPosDomainBCF, blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, q) = 0 :=
    ⟨γV, hpos, hsol⟩
  have hdef : blGeodSol isNorth M₁ a₁ vK₁ r₁ p = Classical.choose hex := by
    unfold blGeodSol; exact dite_eq_left_of_eq_true (eq_true hex)
  rcases Classical.choose_spec hex with ⟨hc_pos, hc_sol⟩
  rw [hdef]
  exact blPicard_unique isNorth M₁ a₁ vK₁ r₁ p hc_pos hpos hc_sol hsol

lemma blGeodSol_zero (isNorth : Bool) {M₁ r₁ : ℝ} (_hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁)
    (a₁ vK₁ X Y : ℝ) :
    blGeodSol isNorth M₁ a₁ vK₁ r₁ (0, X, Y) =
      blInitGeodState isNorth M₁ a₁ vK₁ r₁ (0, X, Y) := by
  apply blGeodSol_eq_of_sol
  · intro s
    show 0 < (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (0, X, Y)).1 1 s
    simpa [blInitGeodState] using hr₁
  · simp [blPicardMap]

/-- Uniform real-analytic existence radius `δ_ode > 0` across the compact closed disk
`{X² + Y² ≤ 4}` and both stereographic charts `isNorth ∈ {true, false}`. -/
lemma exists_blGeodDelta {M₁ a₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (_ha₁ : |a₁| ≤ M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁ < r₁) (vK₁ : ℝ) :
    ∃ δ_ode : ℝ, 0 < δ_ode ∧
      ∀ (isNorth : Bool) (p : ℝ × ℝ × ℝ),
        |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
          ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
          blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
          blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0 := by
  have hr_pos : 0 < r₁ := pos_of_gt_kerrOuterHorizonRadius hM₁ hr₁
  -- Step 1: Pointwise local IFT neighborhood for a fixed `isNorth` and `XY₀ ∈ ℝ × ℝ`:
  have hloc : ∀ (isNorth : Bool) (XY₀ : ℝ × ℝ),
      ∃ r_pt : ℝ, 0 < r_pt ∧
        ∀ p : ℝ × ℝ × ℝ, |p.1| < r_pt → dist p.2 XY₀ < r_pt →
          ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
          blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
          blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0 := by
    intro isNorth XY₀
    let p₀ : ℝ × ℝ × ℝ := (0, XY₀)
    let γV₀ : GeodStateBCF := blInitGeodState isNorth M₁ a₁ vK₁ r₁ p₀
    let u₀ : (ℝ × ℝ × ℝ) × GeodStateBCF := (p₀, γV₀)
    have hu₀ : γV₀ ∈ geodPosDomainBCF := fun s => by
      show 0 < γV₀.1 1 s; simpa [γV₀, blInitGeodState] using hr_pos
    have cdf : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blPicardMap isNorth M₁ a₁ vK₁ r₁) u₀ :=
      contDiffAt_blPicardMap isNorth hM₁ hr_pos a₁ vK₁ hu₀
    have hpu₀ : blPicardMap isNorth M₁ a₁ vK₁ r₁ u₀ = 0 := by
      simp [blPicardMap, u₀, p₀, γV₀]
    have hslice_deriv :
        fderiv ℝ (blPicardMap isNorth M₁ a₁ vK₁ r₁) u₀ ∘L
          ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) GeodStateBCF =
        ContinuousLinearMap.id ℝ GeodStateBCF := by
      have hcomp : HasFDerivAt
          ((blPicardMap isNorth M₁ a₁ vK₁ r₁) ∘ (fun q : GeodStateBCF => (p₀, q)))
          (fderiv ℝ (blPicardMap isNorth M₁ a₁ vK₁ r₁) u₀ ∘L
            ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) GeodStateBCF) γV₀ :=
        ((cdf.differentiableAt (by simp)).hasFDerivAt).comp γV₀ (hasFDerivAt_prodMk_right p₀ γV₀)
      have hfn : ((blPicardMap isNorth M₁ a₁ vK₁ r₁) ∘ (fun q : GeodStateBCF => (p₀, q))) =
          fun q : GeodStateBCF => q - γV₀ := by
        ext q : 1
        simp [Function.comp, blPicardMap, p₀, γV₀]
      rw [hfn] at hcomp
      exact hcomp.unique ((hasFDerivAt_id γV₀).sub_const γV₀)
    have if₂ : (fderiv ℝ (blPicardMap isNorth M₁ a₁ vK₁ r₁) u₀ ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) GeodStateBCF).IsInvertible := by
      rw [hslice_deriv]
      exact ⟨ContinuousLinearEquiv.refl ℝ GeodStateBCF, rfl⟩
    let ψ := cdf.implicitFunction (by simp) if₂
    have hψ_cd0 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) ψ p₀ :=
      cdf.contDiffAt_implicitFunction (by simp) if₂
    have hψ_self : ψ p₀ = γV₀ := cdf.implicitFunction_apply_self (by simp) if₂
    have hev_cd : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ (⊤ : WithTop ℕ∞) ψ p :=
      hψ_cd0.eventually (by simp)
    have hev_eq : ∀ᶠ p in 𝓝 p₀, blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, ψ p) = 0 := by
      filter_upwards [cdf.eventually_apply_implicitFunction (by simp) if₂] with p hp
      exact hp.trans hpu₀
    have hev_pos : ∀ᶠ p in 𝓝 p₀, ψ p ∈ geodPosDomainBCF := by
      have hcont : ContinuousAt ψ p₀ := (hψ_cd0.differentiableAt (by simp)).continuousAt
      exact hcont.preimage_mem_nhds (by rw [hψ_self]; exact isOpen_geodPosDomainBCF.mem_nhds hu₀)
    obtain ⟨r_pt, hr_pt_pos, hball⟩ :=
      Metric.eventually_nhds_iff_ball.mp ((hev_cd.and hev_pos).and hev_eq)
    refine ⟨r_pt, hr_pt_pos, fun p hτ hXY => ?_⟩
    have hp_in_ball : ∀ q : ℝ × ℝ × ℝ, |q.1| < r_pt → dist q.2 XY₀ < r_pt →
        q ∈ Metric.ball p₀ r_pt := by
      intro q hq1 hq2
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ hq2
      simpa [p₀, Real.dist_eq] using hq1
    have hOpen_box : IsOpen {q : ℝ × ℝ × ℝ | |q.1| < r_pt ∧ dist q.2 XY₀ < r_pt} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)
    have heq_on_box : ∀ q : ℝ × ℝ × ℝ, |q.1| < r_pt → dist q.2 XY₀ < r_pt →
        blGeodSol isNorth M₁ a₁ vK₁ r₁ q = ψ q := fun q hq1 hq2 => by
      have hq := hball q (hp_in_ball q hq1 hq2)
      exact blGeodSol_eq_of_sol isNorth M₁ a₁ vK₁ r₁ q hq.1.2 hq.2
    have hp_props := hball p (hp_in_ball p hτ hXY)
    have hev_sol : blGeodSol isNorth M₁ a₁ vK₁ r₁ =ᶠ[𝓝 p] ψ :=
      Filter.eventually_of_mem (hOpen_box.mem_nhds ⟨hτ, hXY⟩) fun q hq => heq_on_box q hq.1 hq.2
    have hsol_eq : blGeodSol isNorth M₁ a₁ vK₁ r₁ p = ψ p := heq_on_box p hτ hXY
    exact ⟨hp_props.1.1.congr_of_eventuallyEq hev_sol,
           by rw [hsol_eq]; exact hp_props.1.2,
           by rw [hsol_eq]; exact hp_props.2⟩
  -- Step 2: Uniform radius across compact `closedDisk2 = {XY | XY.1² + XY.2² ≤ 4}` and `Bool`:
  let K_disk : Set (ℝ × ℝ) := {XY | XY.1 ^ 2 + XY.2 ^ 2 ≤ 4}
  have hK_closed : IsClosed K_disk :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hK_bdd : Bornology.IsBounded K_disk := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨3, fun XY hXY => ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    have hXY' : XY.1 ^ 2 + XY.2 ^ 2 ≤ 4 := hXY
    have h1 : |XY.1| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.2, hXY'],
      by nlinarith [sq_nonneg XY.2, hXY']⟩
    have h2 : |XY.2| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg XY.1, hXY'],
      by nlinarith [sq_nonneg XY.1, hXY']⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
    exact max_le (by linarith) (by linarith)
  have hK_comp : IsCompact K_disk := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  choose r_fun hr_pos_fun hr_spec using fun XY : ℝ × ℝ =>
    show ∃ r_pt : ℝ, 0 < r_pt ∧ ∀ (b : Bool) (p : ℝ × ℝ × ℝ),
        |p.1| < r_pt → dist p.2 XY < r_pt →
          ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol b M₁ a₁ vK₁ r₁) p ∧
          blGeodSol b M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
          blPicardMap b M₁ a₁ vK₁ r₁ (p, blGeodSol b M₁ a₁ vK₁ r₁ p) = 0 from by
      obtain ⟨rT, hrT_pos, hT⟩ := hloc true XY
      obtain ⟨rF, hrF_pos, hF⟩ := hloc false XY
      refine ⟨min rT rF, lt_min hrT_pos hrF_pos, fun b p hτ hXY => ?_⟩
      cases b
      · exact hF p (lt_of_lt_of_le hτ (min_le_right _ _)) (lt_of_lt_of_le hXY (min_le_right _ _))
      · exact hT p (lt_of_lt_of_le hτ (min_le_left _ _)) (lt_of_lt_of_le hXY (min_le_left _ _))
  obtain ⟨t_fin, _, hcover⟩ :=
    hK_comp.elim_nhds_subcover (fun XY => Metric.ball XY (r_fun XY))
      (fun XY _ => Metric.ball_mem_nhds XY (hr_pos_fun XY))

  have ht_ne : t_fin.Nonempty := by
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ K_disk := by show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 4; norm_num
    have hu := hcover h0_mem
    rw [Set.mem_iUnion₂] at hu
    rcases hu with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  refine ⟨t_fin.inf' ht_ne r_fun, (Finset.lt_inf'_iff ht_ne).mpr fun XY _ => hr_pos_fun XY,
    fun b p hτ hXY_disk => ?_⟩
  have hu := hcover hXY_disk
  rw [Set.mem_iUnion₂] at hu
  rcases hu with ⟨XY₀, hXY₀_mem, hdist⟩
  have hle : t_fin.inf' ht_ne r_fun ≤ r_fun XY₀ := Finset.inf'_le r_fun hXY₀_mem
  exact hr_spec XY₀ b p (lt_of_lt_of_le hτ hle) (Metric.mem_ball.mp hdist)

def sOne01 : UnitInterval01 := ⟨1, right_mem_Icc.mpr zero_le_one⟩

def evalBCF01 (s : UnitInterval01) : BCF01 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f s
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
    1
    (fun f => by rw [one_mul]; exact BoundedContinuousFunction.norm_coe_le_norm f s)

@[simp]
lemma evalBCF01_apply (s : UnitInterval01) (f : BCF01) : evalBCF01 s f = f s := rfl

/-- Outgoing null hypersurface map `Φ₀(b)(u, v, X, Y)` obtained by evaluating the `C^ω` geodesic
flow starting on `{v_K = vK₁, r = r₁}` along `L₀` at affine time `τ = v - v₁`. -/
def blSlicePhi0 (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ) (w : Vec4) : Vec4 :=
  vecAtBCF01 (blGeodSol isNorth M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).1 sOne01

def blSliceVel (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ) (w : Vec4) : Vec4 :=
  vecAtBCF01 (blGeodSol isNorth M₁ a₁ vK₁ r₁ (w 1 - v₁, w 2, w 3)).2 sOne01

lemma blSlicePhi0_projH4 (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ) (w : Vec4) :
    blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ (projH4 w) =
      blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁ w := by
  have h1 : (projH4 w) 1 = w 1 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
  have h2 : (projH4 w) 2 = w 2 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
  have h3 : (projH4 w) 3 = w 3 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
  simp only [blSlicePhi0, h1, h2, h3]

lemma contDiffAt_blParamMap (v₁ : ℝ) (w : Vec4) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z : Vec4 => (z 1 - v₁, z 2, z 3)) w :=
  ((coordCLM4 1).contDiff.contDiffAt.sub contDiffAt_const).prodMk
    (((coordCLM4 2).contDiff.contDiffAt).prodMk (coordCLM4 3).contDiff.contDiffAt)

lemma contDiffAt_blSlicePhi0_and_Vel (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ)
    {w : Vec4}
    (hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁)
      (w 1 - v₁, w 2, w 3)) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁) w ∧
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blSliceVel isNorth M₁ a₁ v₁ vK₁ r₁) w := by
  let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  have hcomp := hcd.comp w (contDiffAt_blParamMap v₁ w)
  constructor
  · change ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun z : Vec4 => eLp (fun i => evalBCF01 sOne01 ((blGeodSol isNorth M₁ a₁ vK₁ r₁ (z 1 - v₁, z 2, z 3)).1 i))) w
    refine eLp.contDiff.contDiffAt.comp w (contDiffAt_pi.mpr fun i => ?_)
    exact (evalBCF01 sOne01).contDiff.contDiffAt.comp w
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => BCF01) i).contDiff.contDiffAt).comp w
        (contDiffAt_fst.comp w hcomp))
  · change ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun z : Vec4 => eLp (fun i => evalBCF01 sOne01 ((blGeodSol isNorth M₁ a₁ vK₁ r₁ (z 1 - v₁, z 2, z 3)).2 i))) w
    refine eLp.contDiff.contDiffAt.comp w (contDiffAt_pi.mpr fun i => ?_)
    exact (evalBCF01 sOne01).contDiff.contDiffAt.comp w
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => BCF01) i).contDiff.contDiffAt).comp w
        (contDiffAt_snd.comp w hcomp))

/-- Time-rescaling invariance of `BCF01` integration:
`s * ∫_0^u f(s * r) dr = ∫_0^{s * u} f(r) dr` for all `s, u ∈ [0, 1]`. -/
def rescaleBCF01 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (f : BCF01) : BCF01 :=
  have hmem : ∀ t : UnitInterval01, s * t.1 ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg hs.1 t.2.1, by nlinarith [hs.1, hs.2, t.2.1, t.2.2]⟩
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t : UnitInterval01 => f ⟨s * t.1, hmem t⟩,
     f.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk hmem)⟩

@[simp]
lemma rescaleBCF01_apply {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (f : BCF01) (t : UnitInterval01) :
    rescaleBCF01 hs f t =
      f ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, by nlinarith [hs.1, hs.2, t.2.1, t.2.2]⟩⟩ := rfl

lemma mul_rawIntBCF01_rescale {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (f : BCF01)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    s * rawIntBCF01 (rescaleBCF01 hs f) u = rawIntBCF01 f (s * u) := by
  let diffFn : ℝ → ℝ := fun r => s * rawIntBCF01 (rescaleBCF01 hs f) r - rawIntBCF01 f (s * r)
  have hderiv : ∀ r : ℝ,
      HasDerivAt diffFn
        (s * extBCF01 (rescaleBCF01 hs f) r - extBCF01 f (s * r) * s) r := fun r => by
    have h1 := ((hasStrictDerivAt_rawIntBCF01 (rescaleBCF01 hs f) r).hasDerivAt).const_mul s
    have h2 := ((hasStrictDerivAt_rawIntBCF01 f (s * r)).hasDerivAt).comp r
      (((hasDerivAt_id r).const_mul s).congr_deriv (by ring))
    exact h1.sub h2
  have hzero_deriv : ∀ r ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt diffFn 0 (Ici r) r := by
    intro r hr
    have hr_cc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, le_of_lt hr.2⟩
    have hsr_cc : s * r ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hr_cc.1, by nlinarith [hs.1, hs.2, hr_cc.1, hr_cc.2]⟩
    have hval : s * extBCF01 (rescaleBCF01 hs f) r - extBCF01 f (s * r) * s = 0 := by
      rw [extBCF01_of_mem _ hr_cc, extBCF01_of_mem _ hsr_cc, rescaleBCF01_apply]
      ring
    simpa [hval] using (hderiv r).hasDerivWithinAt
  have hcont : ContinuousOn diffFn (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun r => (hderiv r).continuousAt).continuousOn
  have h0 : ‖diffFn 0‖ ≤ 0 := by
    have hz : diffFn 0 = 0 := by simp [diffFn]
    simp [hz]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (K := 0) (ε := 0) hcont hzero_deriv h0
    (fun r _ => by simp) u hu
  rw [gronwallBound_ε0_δ0] at hgron
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)

lemma blGeodSol_rescale (isNorth : Bool) (M₁ a₁ vK₁ r₁ : ℝ)
    {p : ℝ × ℝ × ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hpos : blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF)
    (hsol : blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0) :
    let γV := blGeodSol isNorth M₁ a₁ vK₁ r₁ p
    blGeodSol isNorth M₁ a₁ vK₁ r₁ (s * p.1, p.2) =
      (fun i => rescaleBCF01 hs (γV.1 i), fun i => rescaleBCF01 hs (γV.2 i)) := by
  intro γV
  let γV_s : GeodStateBCF := (fun i => rescaleBCF01 hs (γV.1 i), fun i => rescaleBCF01 hs (γV.2 i))
  apply blGeodSol_eq_of_sol
  · intro t
    show 0 < γV.1 1 ⟨s * t.1, _⟩
    exact hpos _
  · rw [blPicardMap_eq_zero_iff] at hsol ⊢
    have hRHS : geodRHS_BCF isNorth M₁ a₁ γV_s =
        (fun i => rescaleBCF01 hs ((geodRHS_BCF isNorth M₁ a₁ γV).1 i),
         fun i => rescaleBCF01 hs ((geodRHS_BCF isNorth M₁ a₁ γV).2 i)) := by
      refine Prod.ext (funext fun i => ?_) (funext fun σ => ?_)
      · ext t; rfl
      · ext t
        let st : UnitInterval01 := ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, by nlinarith [hs.1, hs.2, t.2.1, t.2.2]⟩⟩
        have hpos_s : γV_s ∈ geodPosDomainBCF := fun r => hpos _
        have hvec : vecAtBCF01 γV_s.1 t = vecAtBCF01 γV.1 st := by
          ext j; rfl
        show (-(∑ α : Fin 4, ∑ β : Fin 4,
            chrisBCF isNorth M₁ a₁ σ α β γV_s.1 * γV_s.2 α * γV_s.2 β)) t =
          (-(∑ α : Fin 4, ∑ β : Fin 4,
            chrisBCF isNorth M₁ a₁ σ α β γV.1 * γV.2 α * γV.2 β)) st
        simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply,
          BoundedContinuousFunction.coe_sum, Finset.sum_apply,
          BoundedContinuousFunction.coe_mul, Pi.mul_apply]
        congr 1
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [chrisBCF_apply isNorth M₁ a₁ σ α β hpos_s t,
          chrisBCF_apply isNorth M₁ a₁ σ α β hpos st, hvec]
        rfl
    rw [hRHS]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · ext t
      let st : UnitInterval01 := ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, by nlinarith [hs.1, hs.2, t.2.1, t.2.2]⟩⟩
      have h1 := congr_arg (fun q : GeodStateBCF => q.1 i st) hsol
      change γV.1 i st =
        (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (s * p.1, p.2)).1 i t +
          (s * p.1) * rawIntBCF01 (rescaleBCF01 hs ((geodRHS_BCF isNorth M₁ a₁ γV).1 i)) t.1
      have hinit : (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (s * p.1, p.2)).1 i t =
          (blInitGeodState isNorth M₁ a₁ vK₁ r₁ p).1 i st := rfl
      rw [hinit, mul_comm s p.1, mul_assoc, mul_rawIntBCF01_rescale hs _ t.2]
      exact h1
    · ext t
      let st : UnitInterval01 := ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, by nlinarith [hs.1, hs.2, t.2.1, t.2.2]⟩⟩
      have h2 := congr_arg (fun q : GeodStateBCF => q.2 i st) hsol
      change γV.2 i st =
        (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (s * p.1, p.2)).2 i t +
          (s * p.1) * rawIntBCF01 (rescaleBCF01 hs ((geodRHS_BCF isNorth M₁ a₁ γV).2 i)) t.1
      have hinit : (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (s * p.1, p.2)).2 i t =
          (blInitGeodState isNorth M₁ a₁ vK₁ r₁ p).2 i st := rfl
      rw [hinit, mul_comm s p.1, mul_assoc, mul_rawIntBCF01_rescale hs _ t.2]
      exact h2

/-- Along `cylH4 (v₁ - δ) (v₁ + δ)` (`2 * δ ≤ δ_ode`), `v ↦ blSlicePhi0` has exact `v`-tangent
`blSliceVel` and vanishing covariant acceleration `covAccel1Vec4 = 0`. -/
lemma blSlicePhi0_tangent1_and_covAccel (isNorth : Bool) (M₁ a₁ v₁ vK₁ r₁ : ℝ)
    {δ δ_ode : ℝ} (hδ_pos : 0 < δ) (h2δ : 2 * δ ≤ δ_ode)
    (hspec : ∀ p : ℝ × ℝ × ℝ, |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
      blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
      blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0) :
    let Φ₀ := blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁
    let g_K := kerrIngoingPolarMetric4 isNorth M₁ a₁
    (∀ w ∈ cylH4 (v₁ - δ) (v₁ + δ),
      sliceTangentVec4 Φ₀ 1 w = blSliceVel isNorth M₁ a₁ v₁ vK₁ r₁ (projH4 w)) ∧
    (∀ p ∈ cylH4 (v₁ - δ) (v₁ + δ), p 0 = 0 →
      covAccel1Vec4 g_K Φ₀ p = (0 : ℝ) • sliceTangentVec4 Φ₀ 1 p) := by
  intro Φ₀ g_K
  let Vel := blSliceVel isNorth M₁ a₁ v₁ vK₁ r₁
  have hmem_ode : ∀ z ∈ cylH4 (v₁ - δ) (v₁ + δ),
      |z 1 - v₁| < δ_ode ∧ (z 2) ^ 2 + (z 3) ^ 2 ≤ 4 := fun z hz =>
    ⟨by have h1 := hz.1.1; have h2 := hz.1.2; rw [abs_lt]; constructor <;> linarith,
     le_of_lt hz.2⟩
  have hΦV_cd : ∀ z ∈ cylH4 (v₁ - δ) (v₁ + δ),
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) Φ₀ z ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) Vel z := fun z hz =>
    contDiffAt_blSlicePhi0_and_Vel isNorth M₁ a₁ v₁ vK₁ r₁
      (hspec _ (hmem_ode z hz).1 (hmem_ode z hz).2).1
  -- Interior `s = 1 / 2` derivative calculation for `z` with `z 0 = 0` and `z 1 ≠ v₁`:
  have h_away : ∀ z ∈ cylH4 (v₁ - δ) (v₁ + δ), z 0 = 0 → z 1 ≠ v₁ →
      (∀ i : Fin 4, pderiv4 1 (fun u => Φ₀ u i) z = Vel z i) ∧
      (∀ σ : Fin 4,
        pderiv4 1 (fun u => Vel u σ) z =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_K (Φ₀ z) σ α β * Vel z α * Vel z β) := by
    intro z hz hz0 hzne
    let τ₀ : ℝ := 2 * (z 1 - v₁)
    have hτ₀_ne : τ₀ ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hzne)
    have hτ₀_lt : |τ₀| < δ_ode := by
      have habs : |z 1 - v₁| < δ :=
        abs_lt.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
      rw [show |τ₀| = 2 * |z 1 - v₁| by dsimp [τ₀]; rw [abs_mul, abs_of_pos two_pos]]
      linarith
    have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≤ 4 := le_of_lt hz.2
    obtain ⟨_, hpos₀, hsol₀⟩ := hspec (τ₀, z 2, z 3) hτ₀_lt hXY
    let γV₀ := blGeodSol isNorth M₁ a₁ vK₁ r₁ (τ₀, z 2, z 3)
    have hs_half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let sHalf : UnitInterval01 := ⟨1 / 2, hs_half⟩
    -- Curve `c(s) = mkVec4 0 (v₁ + s * τ₀) (z 2) (z 3)` passes through `z` at `s = 1 / 2`:
    let c_line : ℝ → Vec4 := fun s => z + (s - 1 / 2) • (τ₀ • basisVec4 1)
    have hc_at : ∀ s : ℝ, c_line s = mkVec4 0 (v₁ + s * τ₀) (z 2) (z 3) := by
      intro s; ext j; fin_cases j <;> simp [c_line, basisVec4_apply, hz0, τ₀]; ring
    have hc_half : c_line (1 / 2) = z := by simp [c_line]
    have hsol_eq := (blPicardMap_eq_zero_iff isNorth M₁ a₁ vK₁ r₁ (τ₀, z 2, z 3) γV₀).mp hsol₀
    -- Along `s ∈ Ioo 0 1`, `Φ₀ (c_line s)` and `Vel (c_line s)` match the integral representation:
    have hev_Φ : ∀ i : Fin 4,
        (fun s : ℝ => Φ₀ (c_line s) i) =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun s : ℝ => (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (τ₀, z 2, z 3)).1 i sOne01 +
          τ₀ * rawIntBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).1 i) s := by
      intro i
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
        with s hs_oo
      have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
      rw [hc_at s]
      show (blGeodSol isNorth M₁ a₁ vK₁ r₁ ((v₁ + s * τ₀) - v₁, z 2, z 3)).1 i sOne01 = _
      rw [show (v₁ + s * τ₀) - v₁ = s * τ₀ by ring,
        blGeodSol_rescale isNorth M₁ a₁ vK₁ r₁ hs_cc hpos₀ hsol₀]
      have h1 := congr_arg (fun q : GeodStateBCF => q.1 i ⟨s, hs_cc⟩) hsol_eq
      simpa [rescaleBCF01, sOne01, blInitGeodState] using h1
    have hev_V : ∀ σ : Fin 4,
        (fun s : ℝ => Vel (c_line s) σ) =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun s : ℝ => (blInitGeodState isNorth M₁ a₁ vK₁ r₁ (τ₀, z 2, z 3)).2 σ sOne01 +
          τ₀ * rawIntBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).2 σ) s := by
      intro σ
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
        with s hs_oo
      have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs_oo.1, le_of_lt hs_oo.2⟩
      rw [hc_at s]
      show (blGeodSol isNorth M₁ a₁ vK₁ r₁ ((v₁ + s * τ₀) - v₁, z 2, z 3)).2 σ sOne01 = _
      rw [show (v₁ + s * τ₀) - v₁ = s * τ₀ by ring,
        blGeodSol_rescale isNorth M₁ a₁ vK₁ r₁ hs_cc hpos₀ hsol₀]
      have h2 := congr_arg (fun q : GeodStateBCF => q.2 σ ⟨s, hs_cc⟩) hsol_eq
      simpa [rescaleBCF01, sOne01, blInitGeodState] using h2
    have hval_half : vecAtBCF01 γV₀.1 sHalf = Φ₀ z ∧ vecAtBCF01 γV₀.2 sHalf = Vel z := by
      have hres := blGeodSol_rescale isNorth M₁ a₁ vK₁ r₁ hs_half hpos₀ hsol₀
      dsimp only at hres
      have harg : ((1 / 2 : ℝ) * τ₀, z 2, z 3) = (z 1 - v₁, z 2, z 3) := by
        refine Prod.ext ?_ rfl; simp [τ₀]
      rw [harg] at hres
      constructor
      · ext i
        show γV₀.1 i sHalf = (blGeodSol isNorth M₁ a₁ vK₁ r₁ (z 1 - v₁, z 2, z 3)).1 i sOne01
        rw [hres]; simp [rescaleBCF01, sOne01, sHalf, γV₀]
      · ext i
        show γV₀.2 i sHalf = (blGeodSol isNorth M₁ a₁ vK₁ r₁ (z 1 - v₁, z 2, z 3)).2 i sOne01
        rw [hres]; simp [rescaleBCF01, sOne01, sHalf, γV₀]
    have hc_deriv : HasDerivAt c_line (τ₀ • basisVec4 1) (1 / 2) := by
      have h1 : HasDerivAt (fun s : ℝ => s - 1 / 2) 1 (1 / 2) :=
        (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)
      exact ((h1.smul_const (τ₀ • basisVec4 1)).const_add z).congr_deriv (by simp)
    -- Chain rule along `c_line` for any differentiable scalar `F : Vec4 → ℝ` at `z`:
    have hchain_1 : ∀ {F : Vec4 → ℝ}, DifferentiableAt ℝ F z →
        HasDerivAt (fun s : ℝ => F (c_line s)) (τ₀ * pderiv4 1 F z) (1 / 2) := by
      intro F hF
      have hfF : HasFDerivAt F (fderiv ℝ F z) (c_line (1 / 2)) := by
        rw [hc_half]; exact hF.hasFDerivAt
      have hd := hfF.comp_hasDerivAt (1 / 2) hc_deriv
      refine hd.congr_deriv ?_
      rw [map_smul, smul_eq_mul]; rfl
    constructor
    · intro i
      have hdF : DifferentiableAt ℝ (fun u => Φ₀ u i) z :=
        (((coordCLM4 i).contDiff.contDiffAt.comp z (hΦV_cd z hz).1).differentiableAt (by simp))
      have hd1 := hchain_1 hdF
      have hd2 : HasDerivAt (fun s : ℝ => Φ₀ (c_line s) i)
          (τ₀ * extBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).1 i) (1 / 2)) (1 / 2) :=
        (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).1 i) (1 / 2)).hasDerivAt.const_mul τ₀).const_add _).congr_of_eventuallyEq (hev_Φ i)
      have heq := hd1.unique hd2
      rw [extBCF01_of_mem _ hs_half] at heq
      have hRHS_i : (geodRHS_BCF isNorth M₁ a₁ γV₀).1 i sHalf = Vel z i := by
        simpa [geodRHS_BCF] using congr_arg (fun v : Vec4 => v i) hval_half.2
      rw [hRHS_i] at heq
      exact mul_left_cancel₀ hτ₀_ne heq
    · intro σ
      have hdF : DifferentiableAt ℝ (fun u => Vel u σ) z :=
        (((coordCLM4 σ).contDiff.contDiffAt.comp z (hΦV_cd z hz).2).differentiableAt (by simp))
      have hd1 := hchain_1 hdF
      have hd2 : HasDerivAt (fun s : ℝ => Vel (c_line s) σ)
          (τ₀ * extBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).2 σ) (1 / 2)) (1 / 2) :=
        (((hasStrictDerivAt_rawIntBCF01 ((geodRHS_BCF isNorth M₁ a₁ γV₀).2 σ) (1 / 2)).hasDerivAt.const_mul τ₀).const_add _).congr_of_eventuallyEq (hev_V σ)
      have heq := hd1.unique hd2
      rw [extBCF01_of_mem _ hs_half] at heq
      have hRHS_σ : (geodRHS_BCF isNorth M₁ a₁ γV₀).2 σ sHalf =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_K (Φ₀ z) σ α β * Vel z α * Vel z β := by
        show (-(∑ α : Fin 4, ∑ β : Fin 4, chrisBCF isNorth M₁ a₁ σ α β γV₀.1 * γV₀.2 α * γV₀.2 β)) sHalf = _
        simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply,
          BoundedContinuousFunction.coe_sum, Finset.sum_apply,
          BoundedContinuousFunction.coe_mul, Pi.mul_apply]
        congr 1
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        have hVα : γV₀.2 α sHalf = Vel z α := congr_arg (fun v : Vec4 => v α) hval_half.2
        have hVβ : γV₀.2 β sHalf = Vel z β := congr_arg (fun v : Vec4 => v β) hval_half.2
        rw [chrisBCF_apply isNorth M₁ a₁ σ α β hpos₀ sHalf, hval_half.1, hVα, hVβ]
      rw [hRHS_σ] at heq
      exact mul_left_cancel₀ hτ₀_ne heq
  -- Extend from `z 1 ≠ v₁` to all `p ∈ cylH4 (v₁ - δ) (v₁ + δ)` (`p 0 = 0`) by continuity along `v`:
  have hΦ_cd2 : ContDiffOn ℝ 2 Φ₀ (cylH4 (v₁ - δ) (v₁ + δ)) := fun z hz =>
    ((hΦV_cd z hz).1.of_le (by simp)).contDiffWithinAt
  have hVel_cd2 : ContDiffOn ℝ 2 Vel (cylH4 (v₁ - δ) (v₁ + δ)) := fun z hz =>
    ((hΦV_cd z hz).2.of_le (by simp)).contDiffWithinAt
  have hopen_cyl := isOpen_cylH4 (v₁ - δ) (v₁ + δ)
  have hΦ_maps : MapsTo Φ₀ (cylH4 (v₁ - δ) (v₁ + δ)) kerrPositiveRadiusDomain4 := fun z hz =>
    (hspec _ (hmem_ode z hz).1 (hmem_ode z hz).2).2.1 sOne01
  have h_all : ∀ p ∈ cylH4 (v₁ - δ) (v₁ + δ), p 0 = 0 →
      (∀ i : Fin 4, pderiv4 1 (fun u => Φ₀ u i) p = Vel p i) ∧
      (∀ σ : Fin 4,
        pderiv4 1 (fun u => Vel u σ) p =
          - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_K (Φ₀ p) σ α β * Vel p α * Vel p β) := by
    intro p hp hp0
    by_cases hpv : p 1 = v₁
    · -- Approach `p` via `p_n(t) = p + t • basisVec4 1` as `t → 0` (`t ≠ 0`):
      have hline_mem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), p + t • basisVec4 1 ∈ cylH4 (v₁ - δ) (v₁ + δ) := by
        have hcont : Continuous (fun t : ℝ => p + t • basisVec4 1) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hp_zero : p + (0 : ℝ) • basisVec4 1 ∈ cylH4 (v₁ - δ) (v₁ + δ) := by simpa using hp
        exact hcont.continuousAt.preimage_mem_nhds (hopen_cyl.mem_nhds hp_zero)
      have hcont_pΦ : ∀ i : Fin 4, ContinuousAt (pderiv4 1 (fun u => Φ₀ u i)) p := fun i =>
        ((contDiffOn_pderiv4_of_open 1 1 hopen_cyl
          ((coordCLM4 i).contDiff.comp_contDiffOn hΦ_cd2)).contDiffAt
          (hopen_cyl.mem_nhds hp)).continuousAt
      have hcont_Vel : ∀ i : Fin 4, ContinuousAt (fun u => Vel u i) p := fun i =>
        (((coordCLM4 i).contDiff.comp_contDiffOn hVel_cd2).contDiffAt
          (hopen_cyl.mem_nhds hp)).continuousAt
      have hcont_pVel : ∀ σ : Fin 4, ContinuousAt (pderiv4 1 (fun u => Vel u σ)) p := fun σ =>
        ((contDiffOn_pderiv4_of_open 1 1 hopen_cyl
          ((coordCLM4 σ).contDiff.comp_contDiffOn hVel_cd2)).contDiffAt
          (hopen_cyl.mem_nhds hp)).continuousAt
      have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M₁ a₁
      have hΦp_pos : 0 < (Φ₀ p) 1 := hΦ_maps hp
      have hca_g : ∀ c d : Fin 4, ContDiffAt ℝ 2 (fun z => g_K z c d) (Φ₀ p) := fun c d =>
        ((hvac.smooth c d).of_le (by simp)).contDiffAt
          (isOpen_kerrPositiveRadiusDomain4.mem_nhds hΦp_pos)
      have hdg : ∀ u c d : Fin 4, ContDiffAt ℝ 1 (pderiv4 u (fun z => g_K z c d)) (Φ₀ p) :=
        fun u c d => contDiffAt_pderiv4 (n := 1) u (hca_g c d) (by norm_num)
      have hdet : (g_K (Φ₀ p)).det ≠ 0 := ne_of_lt (hvac.lorentzian (Φ₀ p) hΦp_pos).det_neg
      have hcont_Γ : ∀ σ α β : Fin 4,
          ContinuousAt (fun u => christoffel4 g_K (Φ₀ u) σ α β) p := fun σ α β => by
        have hΓ_at : ContDiffAt ℝ 1 (fun z => christoffel4 g_K z σ α β) (Φ₀ p) := by
          unfold christoffel4
          refine contDiffAt_const.mul (ContDiffAt.sum fun ρ _ => ?_)
          exact (contDiffAt_matrix_inv_entry4 (n := 1)
            (fun c d => (hca_g c d).of_le (by norm_num)) hdet σ ρ).mul
            (((hdg α β ρ).add (hdg β α ρ)).sub (hdg ρ α β))
        exact hΓ_at.continuousAt.comp ((hΦ_cd2.contDiffAt (hopen_cyl.mem_nhds hp)).continuousAt)
      have hcont_rhs : ∀ σ : Fin 4,
          ContinuousAt (fun u => - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_K (Φ₀ u) σ α β * Vel u α * Vel u β) p := fun σ => by
        exact (tendsto_finsetSum Finset.univ fun α _ =>
          tendsto_finsetSum Finset.univ fun β _ =>
            (((hcont_Γ σ α β).mul (hcont_Vel α)).mul (hcont_Vel β)).tendsto).neg
      have hline_tendsto : Filter.Tendsto (fun t : ℝ => p + t • basisVec4 1)
          (𝓝[≠] (0 : ℝ)) (𝓝 p) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 p
          (by simp)).mono_left nhdsWithin_le_nhds
      have hnt : (𝓝[≠] (0 : ℝ)).NeBot := inferInstance
      constructor
      · intro i
        have hev_eq : (fun t : ℝ => pderiv4 1 (fun u => Φ₀ u i) (p + t • basisVec4 1)) =ᶠ[𝓝[≠] (0 : ℝ)]
            fun t : ℝ => Vel (p + t • basisVec4 1) i := by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds hline_mem,
            self_mem_nhdsWithin] with t ht hne
          have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp hne
          exact (h_away _ ht (by simp [hp0, basisVec4_apply])
            (by simp [hpv, basisVec4_apply, ht0])).1 i
        exact tendsto_nhds_unique
          (((hcont_pΦ i).tendsto.comp hline_tendsto).congr' hev_eq)
          ((hcont_Vel i).tendsto.comp hline_tendsto)
      · intro σ
        have hev_eq : (fun t : ℝ => pderiv4 1 (fun u => Vel u σ) (p + t • basisVec4 1)) =ᶠ[𝓝[≠] (0 : ℝ)]
            fun t : ℝ => - ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g_K (Φ₀ (p + t • basisVec4 1)) σ α β *
                Vel (p + t • basisVec4 1) α * Vel (p + t • basisVec4 1) β := by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds hline_mem,
            self_mem_nhdsWithin] with t ht hne
          have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp hne
          exact (h_away _ ht (by simp [hp0, basisVec4_apply])
            (by simp [hpv, basisVec4_apply, ht0])).2 σ
        exact tendsto_nhds_unique
          (((hcont_pVel σ).tendsto.comp hline_tendsto).congr' hev_eq)
          ((hcont_rhs σ).tendsto.comp hline_tendsto)
    · exact h_away p hp hp0 hpv
  have hV₁_eq : ∀ w ∈ cylH4 (v₁ - δ) (v₁ + δ), sliceTangentVec4 Φ₀ 1 w = Vel (projH4 w) := by
    intro w hw
    have hp := projH4_mem_cylH4.mpr hw
    ext i
    show pderiv4 1 (fun u => Φ₀ u i) (projH4 w) = Vel (projH4 w) i
    exact (h_all (projH4 w) hp (projH4_zero w)).1 i
  refine ⟨hV₁_eq, fun p hp hp0 => ?_⟩
  have hpp : projH4 p = p := projH4_eq_self hp0
  ext σ
  simp only [covAccel1Vec4, hpp, zero_smul, PiLp.zero_apply]
  have hp_V₁ : pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p =
      pderiv4 1 (fun u => Vel u σ) p := by
    have hev : (fun u => sliceTangentVec4 Φ₀ 1 u σ) =ᶠ[𝓝 p]
        fun u => Vel (projH4 u) σ :=
      Filter.eventually_of_mem (hopen_cyl.mem_nhds hp) fun u hu =>
        congr_arg (fun v : Vec4 => v σ) (hV₁_eq u hu)
    have hd_Vel_p : DifferentiableAt ℝ (fun u => Vel (projH4 u) σ) p :=
      (((coordCLM4 σ).contDiff.comp_contDiffOn
        (hVel_cd2.comp contDiff_projH4.contDiffOn fun _ hu => projH4_mem_cylH4.mpr hu)).contDiffAt
        (hopen_cyl.mem_nhds hp)).differentiableAt (by norm_num)
    have hd_Vel : DifferentiableAt ℝ (fun u => Vel u σ) p :=
      (((coordCLM4 σ).contDiff.comp_contDiffOn hVel_cd2).contDiffAt
        (hopen_cyl.mem_nhds hp)).differentiableAt (by norm_num)
    have hp1 : pderiv4 1 (fun u => sliceTangentVec4 Φ₀ 1 u σ) p =
        pderiv4 1 (fun u => Vel (projH4 u) σ) p := by
      unfold pderiv4; rw [hev.fderiv_eq]
    rw [hp1]
    refine pderiv4_eq_of_hasDerivAt hd_Vel_p ?_
    have hline : (fun t : ℝ => Vel (projH4 (p + t • basisVec4 1)) σ) =
        fun t : ℝ => Vel (p + t • basisVec4 1) σ := by
      ext t
      have hpr : projH4 (p + t • basisVec4 1) = p + t • basisVec4 1 :=
        projH4_eq_self (by simp [hp0, basisVec4_apply])
      rw [hpr]
    rw [hline]
    have hl : HasDerivAt (fun t : ℝ => p + t • basisVec4 1) (basisVec4 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 1)).const_add p).congr_deriv (by simp)
    have hfV : HasFDerivAt (fun u => Vel u σ) (fderiv ℝ (fun u => Vel u σ) p)
        (p + (0 : ℝ) • basisVec4 1) := by simpa using hd_Vel.hasFDerivAt
    exact hfV.comp_hasDerivAt 0 hl
  rw [hp_V₁, hV₁_eq p hp, hpp, (h_all p hp hp0).2 σ]
  ring

/-- Initial values and frame tangents of `blSlicePhi0` on the Boyer–Lindquist slice `{v = v₁}`. -/
lemma blSlicePhi0_at_v1 (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ v₁ vK₁ : ℝ) :
    let Φ₀ := blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁
    (∀ w : Vec4, w 1 = v₁ → Φ₀ w = mkVec4 vK₁ r₁ (w 2) (w 3)) ∧
    (∀ {δ δ_ode : ℝ}, 0 < δ → 2 * δ ≤ δ_ode →
      (∀ p : ℝ × ℝ × ℝ, |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
        blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
        blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0) →
      ∀ w ∈ cylH4 (v₁ - δ) (v₁ + δ), w 1 = v₁ →
        sliceTangentVec4 Φ₀ 1 w = blOutgoingNullVec4 isNorth M₁ a₁ r₁ (w 2) (w 3) ∧
        sliceTangentVec4 Φ₀ 2 w = basisVec4 2 ∧
        sliceTangentVec4 Φ₀ 3 w = basisVec4 3) := by
  intro Φ₀
  have hval : ∀ w : Vec4, w 1 = v₁ → Φ₀ w = mkVec4 vK₁ r₁ (w 2) (w 3) := by
    intro w hw1
    unfold Φ₀ blSlicePhi0
    rw [hw1, sub_self, blGeodSol_zero isNorth hM₁ hr₁ a₁ vK₁ (w 2) (w 3)]
    ext i; fin_cases i <;> rfl
  refine ⟨hval, fun {δ δ_ode} hδ h2δ hspec w hw hw1 => ?_⟩
  obtain ⟨hV₁_eq, _⟩ := blSlicePhi0_tangent1_and_covAccel isNorth M₁ a₁ v₁ vK₁ r₁ hδ h2δ hspec
  have hpw1 : (projH4 w) 1 = v₁ := by
    rw [show (projH4 w) 1 = w 1 by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply], hw1]
  have hpw2 : (projH4 w) 2 = w 2 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
  have hpw3 : (projH4 w) 3 = w 3 := by simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply]
  have hp_mem : projH4 w ∈ cylH4 (v₁ - δ) (v₁ + δ) := projH4_mem_cylH4.mpr hw
  have hΦ_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) Φ₀ (projH4 w) :=
    (contDiffAt_blSlicePhi0_and_Vel isNorth M₁ a₁ v₁ vK₁ r₁
      (hspec _ (by rw [hpw1, sub_self, abs_zero]; linarith)
        (by rw [hpw2, hpw3]; exact le_of_lt hw.2)).1).1
  refine ⟨?_, ?_, ?_⟩
  · rw [hV₁_eq w hw]
    unfold blSliceVel
    rw [hpw1, sub_self, hpw2, hpw3, blGeodSol_zero isNorth hM₁ hr₁ a₁ vK₁ (w 2) (w 3)]
    ext i; fin_cases i <;> rfl
  · ext i
    show pderiv4 2 (fun u => Φ₀ u i) (projH4 w) = basisVec4 2 i
    have hd : DifferentiableAt ℝ (fun u => Φ₀ u i) (projH4 w) :=
      (((coordCLM4 i).contDiff.contDiffAt.comp (projH4 w) hΦ_cd).differentiableAt (by simp))
    refine pderiv4_eq_of_hasDerivAt hd ?_
    have hline : (fun t : ℝ => Φ₀ (projH4 w + t • basisVec4 2) i) =
        fun t : ℝ => (mkVec4 vK₁ r₁ ((projH4 w) 2 + t) ((projH4 w) 3)) i := by
      ext t
      rw [hval (projH4 w + t • basisVec4 2) (by simp [hpw1, basisVec4_apply])]
      simp [basisVec4_apply]
    rw [hline]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
    · exact hasDerivAt_const 0 vK₁
    · exact hasDerivAt_const 0 r₁
    · exact ((hasDerivAt_id (0 : ℝ)).const_add ((projH4 w) 2)).congr_deriv (by ring)
    · exact hasDerivAt_const 0 ((projH4 w) 3)
  · ext i
    show pderiv4 3 (fun u => Φ₀ u i) (projH4 w) = basisVec4 3 i
    have hd : DifferentiableAt ℝ (fun u => Φ₀ u i) (projH4 w) :=
      (((coordCLM4 i).contDiff.contDiffAt.comp (projH4 w) hΦ_cd).differentiableAt (by simp))
    refine pderiv4_eq_of_hasDerivAt hd ?_
    have hline : (fun t : ℝ => Φ₀ (projH4 w + t • basisVec4 3) i) =
        fun t : ℝ => (mkVec4 vK₁ r₁ ((projH4 w) 2) ((projH4 w) 3 + t)) i := by
      ext t
      rw [hval (projH4 w + t • basisVec4 3) (by simp [hpw1, basisVec4_apply])]
      simp [basisVec4_apply]
    rw [hline]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
    · exact hasDerivAt_const 0 vK₁
    · exact hasDerivAt_const 0 r₁
    · exact hasDerivAt_const 0 ((projH4 w) 2)
    · exact ((hasDerivAt_id (0 : ℝ)).const_add ((projH4 w) 3)).congr_deriv (by ring)

/-- Symmetry of partial derivatives `pderiv4 i (pderiv4 j F) x = pderiv4 j (pderiv4 i F) x` for any
`C²` scalar function `F : Vec4 → ℝ` on an open neighborhood of `x`. -/
lemma pderiv4_comm_of_c2 {S : Set Vec4} (hS : IsOpen S) {F : Vec4 → ℝ}
    (hF : ContDiffOn ℝ 2 F S) {x : Vec4} (hx : x ∈ S) (i j : Fin 4) :
    pderiv4 i (pderiv4 j F) x = pderiv4 j (pderiv4 i F) x := by
  have hca : ContDiffAt ℝ 2 F x := hF.contDiffAt (hS.mem_nhds hx)
  have hsym := hca.isSymmSndFDerivAt (by simp)
  have hcalc : ∀ a b : Fin 4,
      pderiv4 a (pderiv4 b F) x = fderiv ℝ (fderiv ℝ F) x (basisVec4 a) (basisVec4 b) := by
    intro a b
    let ev_b : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec4 b)
    have hpb : pderiv4 b F = ev_b ∘ fderiv ℝ F := rfl
    rw [hpb]
    unfold pderiv4
    have hdf : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hca.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [(ev_b.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv]
    rfl
  rw [hcalc i j, hcalc j i]
  exact hsym.eq (basisVec4 i) (basisVec4 j)

/-- **Gauss's Lemma for Outgoing Boyer–Lindquist Null Geodesic Flow**:
Because `v ↦ Φ₀(0, v, X, Y)` satisfies `∇_{V₁} V₁ = 0` (`κ = 0`) and starts at `v = v₁` with
`⟨V₁, V₁⟩ = ⟨V₁, V₂⟩ = ⟨V₁, V₃⟩ = 0`, all three null-hypersurface orthogonality identities
`null_11`, `null_12`, `null_13` hold everywhere on `cylH4 (v₁ - δ) (v₁ + δ)`. -/
lemma blSlicePhi0_gauss_null (isNorth : Bool) {M₁ r₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hr₁ : 0 < r₁) (a₁ v₁ vK₁ : ℝ)
    {δ δ_ode : ℝ} (hδ_pos : 0 < δ) (h2δ : 2 * δ ≤ δ_ode)
    (hspec : ∀ p : ℝ × ℝ × ℝ, |p.1| < δ_ode → p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 →
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (blGeodSol isNorth M₁ a₁ vK₁ r₁) p ∧
      blGeodSol isNorth M₁ a₁ vK₁ r₁ p ∈ geodPosDomainBCF ∧
      blPicardMap isNorth M₁ a₁ vK₁ r₁ (p, blGeodSol isNorth M₁ a₁ vK₁ r₁ p) = 0) :
    let Φ₀ := blSlicePhi0 isNorth M₁ a₁ v₁ vK₁ r₁
    let g_K := kerrIngoingPolarMetric4 isNorth M₁ a₁
    ∀ u ∈ cylH4 (v₁ - δ) (v₁ + δ),
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 1 u) = 0 ∧
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 2 u) = 0 ∧
      slicePair4 g_K Φ₀ u (sliceTangentVec4 Φ₀ 1 u) (sliceTangentVec4 Φ₀ 3 u) = 0 := by
  intro Φ₀ g_K
  let Cyl := cylH4 (v₁ - δ) (v₁ + δ)
  have hCyl_open : IsOpen Cyl := isOpen_cylH4 (v₁ - δ) (v₁ + δ)
  have hmem_ode : ∀ z ∈ Cyl, |z 1 - v₁| < δ_ode ∧ (z 2) ^ 2 + (z 3) ^ 2 ≤ 4 := fun z hz =>
    ⟨by rw [abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2], le_of_lt hz.2⟩
  have hΦ_cd3 : ContDiffOn ℝ 3 Φ₀ Cyl := fun z hz =>
    (((contDiffAt_blSlicePhi0_and_Vel isNorth M₁ a₁ v₁ vK₁ r₁
      (hspec _ (hmem_ode z hz).1 (hmem_ode z hz).2).1).1).of_le (by simp)).contDiffWithinAt
  have hΦ_maps : MapsTo Φ₀ Cyl kerrPositiveRadiusDomain4 := fun z hz =>
    (hspec _ (hmem_ode z hz).1 (hmem_ode z hz).2).2.1 sOne01
  have hΦ_proj : ∀ z : Vec4, Φ₀ (projH4 z) = Φ₀ z := blSlicePhi0_projH4 isNorth M₁ a₁ v₁ vK₁ r₁
  have hvac := satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 isNorth M₁ a₁
  have hgK_cd1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun z => g_K z α β) kerrPositiveRadiusDomain4 :=
    fun α β => (hvac.smooth α β).of_le (by simp)
  have hgK_symm : ∀ z ∈ kerrPositiveRadiusDomain4, (g_K z).IsSymm :=
    fun z hz => (hvac.lorentzian z hz).isSymm
  have hgK_det : ∀ z ∈ kerrPositiveRadiusDomain4, (g_K z).det ≠ 0 :=
    fun z hz => ne_of_lt (hvac.lorentzian z hz).det_neg
  obtain ⟨_, hacc⟩ := blSlicePhi0_tangent1_and_covAccel isNorth M₁ a₁ v₁ vK₁ r₁ hδ_pos h2δ hspec
  obtain ⟨hΦ_v1, hV_v1⟩ := blSlicePhi0_at_v1 isNorth hM₁ hr₁ a₁ v₁ vK₁
  -- Helper: a `C¹` `u`-independent function on `Cyl` with `pderiv4 1 F p = 0` on `{p 0 = 0}` and
  -- `F = 0` on `{p 0 = 0, p 1 = v₁}` vanishes everywhere on `Cyl`:
  have hconst_zero : ∀ {F : Vec4 → ℝ},
      (∀ z : Vec4, F (projH4 z) = F z) →
      ContDiffOn ℝ 1 F Cyl →
      (∀ p ∈ Cyl, p 0 = 0 → pderiv4 1 F p = 0) →
      (∀ p ∈ Cyl, p 0 = 0 → p 1 = v₁ → F p = 0) →
      ∀ u ∈ Cyl, F u = 0 := by
    intro F hF_proj hF_cd hF_p1 hF_init u hu
    rw [← hF_proj u]
    let γ : ℝ → Vec4 := fun t => mkVec4 0 t (u 2) (u 3)
    have hγ_mem : ∀ t ∈ Ioo (v₁ - δ) (v₁ + δ), γ t ∈ Cyl := fun t ht =>
      ⟨ht, by simpa [γ] using hu.2⟩
    have hγ_deriv : ∀ t ∈ Ioo (v₁ - δ) (v₁ + δ), HasDerivAt (fun s => F (γ s)) 0 t := by
      intro t ht
      have hdF : DifferentiableAt ℝ F (γ t) :=
        (hF_cd.contDiffAt (hCyl_open.mem_nhds (hγ_mem t ht))).differentiableAt one_ne_zero
      have hl : HasDerivAt γ (basisVec4 1) t := by
        have hfn : γ = fun s => mkVec4 0 0 (u 2) (u 3) + s • basisVec4 1 := by
          ext s i; fin_cases i <;> simp [γ, basisVec4_apply]
        rw [hfn]
        exact (((hasDerivAt_id t).smul_const (basisVec4 1)).const_add _).congr_deriv (by simp)
      have hc := hdF.hasFDerivAt.comp_hasDerivAt t hl
      refine hc.congr_deriv ?_
      change pderiv4 1 F (γ t) = 0
      exact hF_p1 (γ t) (hγ_mem t ht) (by simp [γ])
    have hv₁_mem : v₁ ∈ Ioo (v₁ - δ) (v₁ + δ) := ⟨by linarith, by linarith⟩
    have hu1_mem : u 1 ∈ Ioo (v₁ - δ) (v₁ + δ) := hu.1
    have heq : F (γ (u 1)) = F (γ v₁) :=
      (convex_Ioo (v₁ - δ) (v₁ + δ)).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hγ_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt ht)
            (hγ_deriv t ht).differentiableAt, (hγ_deriv t ht).hasFDerivAt.fderiv]
          ext
          simp)
        hu1_mem hv₁_mem
    have hproj_eq : projH4 u = γ (u 1) := by
      ext i; fin_cases i <;> simp [projH4, projH4CLM, coordCLM4_apply, basisVec4_apply, γ]
    rw [hproj_eq, heq]
    exact hF_init (γ v₁) (hγ_mem v₁ hv₁_mem) (by simp [γ]) (by simp [γ])
  -- 1. Prove `null_11`:
  let V₁ := sliceTangentVec4 Φ₀ 1
  let f₁₁ : Vec4 → ℝ := fun u => slicePair4 g_K Φ₀ u (V₁ u) (V₁ u)
  have hV₁_cd2 : ContDiffOn ℝ 2 V₁ Cyl := contDiffOn_sliceTangentVec4 (r := 2) hΦ_cd3 1
  have hf₁₁_cd1 : ContDiffOn ℝ 1 f₁₁ Cyl :=
    contDiffOn_slicePair4 hgK_cd1
      ((hΦ_cd3.of_le (by norm_num)).comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz)
      (fun _ hz => hΦ_maps (projH4_mem_cylH4.mpr hz))
      (hV₁_cd2.of_le (by norm_num)) (hV₁_cd2.of_le (by norm_num))
  have hnull11 : ∀ u ∈ Cyl, f₁₁ u = 0 := by
    refine hconst_zero (fun z => by simp [f₁₁, V₁, slicePair4_projH4, sliceTangentVec4_projH4]) hf₁₁_cd1 (fun p hp hp0 => ?_) (fun p hp _ hp1 => ?_)
    · have hpp : projH4 p = p := projH4_eq_self hp0
      have hid := covAccel1_pairing_identity4 isOpen_kerrPositiveRadiusDomain4 hgK_cd1 hgK_symm hgK_det
        hΦ_proj (hΦ_cd3.of_le (by norm_num)) hΦ_maps (hV₁_cd2.of_le (by norm_num)) hp hp0 (hacc p hp hp0)
      dsimp only at hid
      rw [zero_mul, sub_zero] at hid
      -- Also expand `pderiv4 1 f₁₁ p` directly by product rule:
      have hd_Φ : DifferentiableAt ℝ Φ₀ p :=
        ((hΦ_cd3.of_le (by norm_num)).contDiffAt (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
      have hd_g : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => g_K z α β) (Φ₀ p) := fun α β =>
        ((hgK_cd1 α β).contDiffAt (isOpen_kerrPositiveRadiusDomain4.mem_nhds (hΦ_maps hp))).differentiableAt one_ne_zero
      have hd_gc : ∀ α β : Fin 4, DifferentiableAt ℝ (fun u => g_K (Φ₀ u) α β) p :=
        fun α β => (hd_g α β).comp p hd_Φ
      have hd_V₁ : ∀ α : Fin 4, DifferentiableAt ℝ (fun u => V₁ u α) p := fun α =>
        (((coordCLM4 α).contDiff.comp_contDiffOn (hV₁_cd2.of_le (by norm_num))).contDiffAt
          (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
      have hf_eq : f₁₁ = fun u => ∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β := by
        ext u; simp [f₁₁, slicePair4, bilinForm4, hΦ_proj]
      have hp_gc : ∀ α β : Fin 4, pderiv4 1 (fun u => g_K (Φ₀ u) α β) p =
          ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ p μ := fun α β => by
        rw [pderiv4_comp_vec4 (hd_g α β) hd_Φ 1]
        refine Finset.sum_congr rfl fun μ _ => by
          dsimp [V₁, sliceTangentVec4, jacobianMat4]; rw [hpp, mul_comm]
      have hpf : pderiv4 1 f₁₁ p =
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ p μ * V₁ p α * V₁ p β) +
          2 * (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ p) α β * pderiv4 1 (fun u => V₁ u α) p * V₁ p β) := by
        rw [hf_eq, pderiv4_sum Finset.univ
          (f := fun α u => ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β)
          (fun α _ => DifferentiableAt.fun_sum fun β _ => ((hd_gc α β).mul (hd_V₁ α)).mul (hd_V₁ β)) 1]
        have hexp : (∑ α : Fin 4, pderiv4 1 (fun u => ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β) p) =
            ∑ α : Fin 4, ∑ β : Fin 4,
              ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ p μ) * V₁ p α * V₁ p β +
               g_K (Φ₀ p) α β * pderiv4 1 (fun u => V₁ u α) p * V₁ p β +
               g_K (Φ₀ p) α β * V₁ p α * pderiv4 1 (fun u => V₁ u β) p) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [pderiv4_sum Finset.univ (f := fun β u => g_K (Φ₀ u) α β * V₁ u α * V₁ u β)
            (fun β _ => ((hd_gc α β).mul (hd_V₁ α)).mul (hd_V₁ β)) 1]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β * V₁ u α) (f₂ := fun u => V₁ u β) ((hd_gc α β).mul (hd_V₁ α)) (hd_V₁ β) 1,
            pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β) (f₂ := fun u => V₁ u α) (hd_gc α β) (hd_V₁ α) 1, hp_gc α β]
          ring
        rw [hexp]
        simp only [Finset.sum_add_distrib]
        have h1 : (∑ x : Fin 4, ∑ x_1 : Fin 4,
            (∑ μ : Fin 4, pderiv4 μ (fun z => g_K z x x_1) (Φ₀ p) * V₁ p μ) * V₁ p x * V₁ p x_1) =
            ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ p μ * V₁ p α * V₁ p β := by
          calc _ = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
                pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V₁ p μ * V₁ p α * V₁ p β := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun μ _ => ?_
                simp only [Finset.sum_mul]
            _ = _ := Finset.sum_comm
        have h2 : (∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * V₁ p α * pderiv4 1 (fun u => V₁ u β) p) =
            ∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * pderiv4 1 (fun u => V₁ u α) p * V₁ p β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
          rw [(hgK_symm (Φ₀ p) (hΦ_maps hp)).apply α β]; ring
        rw [h1, h2]; ring
      linarith
    · obtain ⟨hV1_p, _, _⟩ := hV_v1 hδ_pos h2δ hspec p hp hp1
      dsimp [f₁₁, V₁, slicePair4]
      rw [hΦ_proj p]; dsimp [Φ₀]; rw [hΦ_v1 p hp1, hV1_p]
      exact (blOutgoingNull_pairings isNorth hM₁ hr₁ a₁ vK₁ (p 2) (p 3)).1
  -- 2. Prove `null_12` and `null_13` uniformly for `A ∈ {2, 3}` (`A ≠ 0`):
  have hnull_1A : ∀ (A : Fin 4), A ≠ 0 →
      (∀ p ∈ Cyl, p 1 = v₁ → sliceTangentVec4 Φ₀ A p = basisVec4 A) →
      (∀ X Y : ℝ, bilinForm4 (g_K (mkVec4 vK₁ r₁ X Y)) (blOutgoingNullVec4 isNorth M₁ a₁ r₁ X Y) (basisVec4 A) = 0) →
      ∀ u ∈ Cyl, slicePair4 g_K Φ₀ u (V₁ u) (sliceTangentVec4 Φ₀ A u) = 0 := by
    intro A hA0 hVA_v1 hL_A
    let V_A := sliceTangentVec4 Φ₀ A
    let f_A : Vec4 → ℝ := fun u => slicePair4 g_K Φ₀ u (V_A u) (V₁ u)
    have hVA_cd2 : ContDiffOn ℝ 2 V_A Cyl := contDiffOn_sliceTangentVec4 (r := 2) hΦ_cd3 A
    have hfA_cd1 : ContDiffOn ℝ 1 f_A Cyl :=
      contDiffOn_slicePair4 hgK_cd1
        ((hΦ_cd3.of_le (by norm_num)).comp contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz)
        (fun _ hz => hΦ_maps (projH4_mem_cylH4.mpr hz))
        (hVA_cd2.of_le (by norm_num)) (hV₁_cd2.of_le (by norm_num))
    have hfA_zero : ∀ u ∈ Cyl, f_A u = 0 := by
      refine hconst_zero (fun z => by simp [f_A, V_A, V₁, slicePair4_projH4, sliceTangentVec4_projH4]) hfA_cd1 (fun p hp hp0 => ?_) (fun p hp _ hp1 => ?_)
      · have hpp : projH4 p = p := projH4_eq_self hp0
        have hid := covAccel1_pairing_identity4 isOpen_kerrPositiveRadiusDomain4 hgK_cd1 hgK_symm hgK_det
          hΦ_proj (hΦ_cd3.of_le (by norm_num)) hΦ_maps (hVA_cd2.of_le (by norm_num)) hp hp0 (hacc p hp hp0)
        dsimp only at hid
        rw [zero_mul, sub_zero] at hid
        -- Commute `pderiv4 1 (V_A · α) p = pderiv4 A (V₁ · α) p`:
        have hcomm : ∀ α : Fin 4,
            pderiv4 1 (fun u => V_A u α) p = pderiv4 A (fun u => V₁ u α) p := by
          intro α
          have hcomp_d : ∀ (d k : Fin 4), d ≠ 0 →
              pderiv4 d (fun u => sliceTangentVec4 Φ₀ k u α) p =
                pderiv4 d (pderiv4 k (fun z => Φ₀ z α)) p := by
            intro d k hd0
            have hq_cd : ContDiffOn ℝ 1 (pderiv4 k (fun z => Φ₀ z α)) Cyl :=
              contDiffOn_pderiv4_of_open 1 k hCyl_open
                ((coordCLM4 α).contDiff.comp_contDiffOn (hΦ_cd3.of_le (by norm_num)))
            have hd_q : DifferentiableAt ℝ (pderiv4 k (fun z => Φ₀ z α)) p :=
              (hq_cd.contDiffAt (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
            have hd_qp : DifferentiableAt ℝ (fun u => sliceTangentVec4 Φ₀ k u α) p :=
              (((coordCLM4 α).contDiff.comp_contDiffOn
                (contDiffOn_sliceTangentVec4 (r := 1) (hΦ_cd3.of_le (by norm_num)) k)).contDiffAt
                (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
            refine pderiv4_eq_of_hasDerivAt hd_qp ?_
            have hline : (fun t : ℝ => sliceTangentVec4 Φ₀ k (p + t • basisVec4 d) α) =
                fun t : ℝ => pderiv4 k (fun z => Φ₀ z α) (p + t • basisVec4 d) := by
              ext t
              dsimp [sliceTangentVec4]
              rw [projH4_eq_self (by simp [hp0, basisVec4_apply, Ne.symm hd0])]
            rw [hline]
            have hl : HasDerivAt (fun t : ℝ => p + t • basisVec4 d) (basisVec4 d) 0 :=
              (((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 d)).const_add p).congr_deriv (by simp)
            have hfq : HasFDerivAt (pderiv4 k (fun z => Φ₀ z α))
                (fderiv ℝ (pderiv4 k (fun z => Φ₀ z α)) p) (p + (0 : ℝ) • basisVec4 d) := by
              simpa using hd_q.hasFDerivAt
            exact hfq.comp_hasDerivAt 0 hl
          rw [hcomp_d 1 A (by decide), hcomp_d A 1 hA0]
          exact pderiv4_comm_of_c2 hCyl_open
            ((coordCLM4 α).contDiff.comp_contDiffOn (hΦ_cd3.of_le (by norm_num))) hp 1 A
        -- Recognize LHS of `hid` as `pderiv4 A f₁₁ p = 0`:
        have hd_Φ : DifferentiableAt ℝ Φ₀ p :=
          ((hΦ_cd3.of_le (by norm_num)).contDiffAt (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
        have hd_g : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => g_K z α β) (Φ₀ p) := fun α β =>
          ((hgK_cd1 α β).contDiffAt (isOpen_kerrPositiveRadiusDomain4.mem_nhds (hΦ_maps hp))).differentiableAt one_ne_zero
        have hd_gc : ∀ α β : Fin 4, DifferentiableAt ℝ (fun u => g_K (Φ₀ u) α β) p :=
          fun α β => (hd_g α β).comp p hd_Φ
        have hd_V₁ : ∀ α : Fin 4, DifferentiableAt ℝ (fun u => V₁ u α) p := fun α =>
          (((coordCLM4 α).contDiff.comp_contDiffOn (hV₁_cd2.of_le (by norm_num))).contDiffAt
            (hCyl_open.mem_nhds hp)).differentiableAt one_ne_zero
        have hf_eq : f₁₁ = fun u => ∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β := by
          ext u; simp [f₁₁, slicePair4, bilinForm4, hΦ_proj]
        have hp_gc : ∀ α β : Fin 4, pderiv4 A (fun u => g_K (Φ₀ u) α β) p =
            ∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V_A p μ := fun α β => by
          rw [pderiv4_comp_vec4 (hd_g α β) hd_Φ A]
          refine Finset.sum_congr rfl fun μ _ => by
            dsimp [V_A, sliceTangentVec4, jacobianMat4]; rw [hpp, mul_comm]
        have hpfA_11 : pderiv4 A f₁₁ p =
            (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V_A p μ * V₁ p α * V₁ p β) +
            2 * (∑ α : Fin 4, ∑ β : Fin 4,
              g_K (Φ₀ p) α β * pderiv4 A (fun u => V₁ u α) p * V₁ p β) := by
          rw [hf_eq, pderiv4_sum Finset.univ
            (f := fun α u => ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β)
            (fun α _ => DifferentiableAt.fun_sum fun β _ => ((hd_gc α β).mul (hd_V₁ α)).mul (hd_V₁ β)) A]
          have hexp : (∑ α : Fin 4, pderiv4 A (fun u => ∑ β : Fin 4, g_K (Φ₀ u) α β * V₁ u α * V₁ u β) p) =
              ∑ α : Fin 4, ∑ β : Fin 4,
                ((∑ μ : Fin 4, pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V_A p μ) * V₁ p α * V₁ p β +
                 g_K (Φ₀ p) α β * pderiv4 A (fun u => V₁ u α) p * V₁ p β +
                 g_K (Φ₀ p) α β * V₁ p α * pderiv4 A (fun u => V₁ u β) p) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [pderiv4_sum Finset.univ (f := fun β u => g_K (Φ₀ u) α β * V₁ u α * V₁ u β)
              (fun β _ => ((hd_gc α β).mul (hd_V₁ α)).mul (hd_V₁ β)) A]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β * V₁ u α) (f₂ := fun u => V₁ u β) ((hd_gc α β).mul (hd_V₁ α)) (hd_V₁ β) A,
              pderiv4_mul (f₁ := fun u => g_K (Φ₀ u) α β) (f₂ := fun u => V₁ u α) (hd_gc α β) (hd_V₁ α) A, hp_gc α β]
            ring
          rw [hexp]
          simp only [Finset.sum_add_distrib]
          have h1 : (∑ x : Fin 4, ∑ x_1 : Fin 4,
              (∑ μ : Fin 4, pderiv4 μ (fun z => g_K z x x_1) (Φ₀ p) * V_A p μ) * V₁ p x * V₁ p x_1) =
              ∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
                pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V_A p μ * V₁ p α * V₁ p β := by
            calc _ = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
                  pderiv4 μ (fun z => g_K z α β) (Φ₀ p) * V_A p μ * V₁ p α * V₁ p β := by
                  refine Finset.sum_congr rfl fun α _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun μ _ => ?_
                  simp only [Finset.sum_mul]
              _ = _ := Finset.sum_comm
          have h2 : (∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * V₁ p α * pderiv4 A (fun u => V₁ u β) p) =
              ∑ α : Fin 4, ∑ β : Fin 4, g_K (Φ₀ p) α β * pderiv4 A (fun u => V₁ u α) p * V₁ p β := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
            rw [(hgK_symm (Φ₀ p) (hΦ_maps hp)).apply α β]; ring
          rw [h1, h2]; ring
        have hpfA_zero : pderiv4 A f₁₁ p = 0 := by
          have hev0 : f₁₁ =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (hCyl_open.mem_nhds hp) fun u hu => hnull11 u hu
          unfold pderiv4
          rw [hev0.fderiv_eq]; simp
        simp_rw [hcomm] at hid
        linarith
      · obtain ⟨hV1_p, _, _⟩ := hV_v1 hδ_pos h2δ hspec p hp hp1
        have hsym_p := hgK_symm (Φ₀ (projH4 p)) (hΦ_maps (projH4_mem_cylH4.mpr hp))
        change slicePair4 g_K Φ₀ p (V_A p) (V₁ p) = 0
        rw [slicePair4_symm hsym_p]
        have hVA_p := hVA_v1 p hp hp1
        dsimp [V₁, V_A, slicePair4]
        rw [hΦ_proj p, hVA_p]; dsimp [Φ₀]; rw [hΦ_v1 p hp1, hV1_p]
        exact hL_A (p 2) (p 3)
    intro u hu
    rw [slicePair4_symm (hgK_symm _ (hΦ_maps (projH4_mem_cylH4.mpr hu)))]
    exact hfA_zero u hu
  intro u hu
  refine ⟨hnull11 u hu,
    hnull_1A 2 (by decide) (fun p hp hp1 => (hV_v1 hδ_pos h2δ hspec p hp hp1).2.1)
      (fun X Y => (blOutgoingNull_pairings isNorth hM₁ hr₁ a₁ vK₁ X Y).2.1) u hu,
    hnull_1A 3 (by decide) (fun p hp hp1 => (hV_v1 hδ_pos h2δ hspec p hp hp1).2.2)
      (fun X Y => (blOutgoingNull_pairings isNorth hM₁ hr₁ a₁ vK₁ X Y).2.2.1) u hu⟩

end TruthMines.SubextremalKerrHorizonGluing
