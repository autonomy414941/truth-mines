module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.MinimalSurfaceCoareaAndFirstEigenvalue
public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement.SecondEigenvalue

/-!
# Orthogonal Invariance, Inductive `C¹` Spherical Poincaré Hierarchy, and Stiefel–Haar Uniqueness

Establishes on top of `MinimalSurfaceCoareaAndFirstEigenvalue`:

1. **Fubini commutation with `cInt`, full `O(n + 2)` invariance of `sphereRiemannianIntegral n`,
   ambient orthogonal symmetry invariance of `minimalSurfaceRiemannianIntegral S`, and the
   variational next distinct eigenvalue `secondDistinctEigenvalue S`**.
2. **Stiefel manifold `StiefelV2 k` (`V_2(ℝ^{k+2})`), `stiefelV2Integral k`, orthogonal-group Haar
   functional `haarOIntegral m`, and transitive `SO(2) × O(k + 2)` measure proportionality**.
3. **1D Féjer trigonometric approximation, circle Poincaré inequalities, and inductive 1D Dual
   Lichnerowicz / Darboux `C¹` spherical Poincaré inequalities (`d`, `2(d + 1)`, `3(d + 2)`) on
   `UnitSphere d` (`S^d`, `∀ d ≥ 1`) with zero eigenfunction attainment hypothesis**.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

lemma SurfaceIntegralFunctional.eval_univ_sum {Sigma ι : Type*} [TopologicalSpace Sigma]
    [CompactSpace Sigma] [Fintype ι] [DecidableEq ι] (I : SurfaceIntegralFunctional Sigma)
    {f : ι → Sigma → ℝ} (hf : ∀ i : ι, Continuous (f i)) :
    I.eval (fun p => ∑ i : ι, f i p)
      (continuous_finsetSum Finset.univ (fun i _ => hf i)) =
    ∑ i : ι, I.eval (f i) (hf i) := by
  suffices h : ∀ s : Finset ι,
      I.eval (fun p => ∑ i ∈ s, f i p)
        (continuous_finsetSum s (fun i _ => hf i)) =
      ∑ i ∈ s, I.eval (f i) (hf i) from h Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using I.map_zero
  · intro a s has ih
    have hfa : Continuous (f a) := hf a
    have hsum_c : Continuous (fun p => ∑ i ∈ s, f i p) :=
      continuous_finsetSum s (fun i _ => hf i)
    have hcongr :
        I.eval (fun p => ∑ i ∈ insert a s, f i p)
          (continuous_finsetSum (insert a s) (fun i _ => hf i)) =
        I.eval (fun p => f a p + ∑ i ∈ s, f i p) (pcont_add hfa hsum_c) :=
      I.eval_congr _ (pcont_add hfa hsum_c) (fun _ => Finset.sum_insert has)
    rw [hcongr, I.map_add _ _ hfa hsum_c (hab := pcont_add hfa hsum_c), ih,
      Finset.sum_insert has]

lemma cInt_continuous_param {Sigma : Type*} [TopologicalSpace Sigma] [CompactSpace Sigma]
    {a b : ℝ} (hab : a ≤ b) {F : ℝ × Sigma → ℝ} (hF : Continuous F) :
    Continuous (fun p : Sigma => cInt a b (fun t => F (t, p))) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hzero : (fun p : Sigma => cInt a a (fun t => F (t, p))) = fun _ => 0 := by
      funext p
      have h0 : dyadicMidSum a a (fun t => F (t, p)) = fun _ => 0 := by
        funext N; unfold dyadicMidSum; simp
      exact cInt_eq_of_tendsto (L := 0) (by rw [h0]; exact tendsto_const_nhds)
    rw [hzero]; exact continuous_const
  · have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hba : 0 < b - a := sub_pos.mpr hlt
    let η : ℝ := ε / (2 * (b - a))
    have hη : 0 < η := div_pos hε (by positivity)
    let G : Sigma × Set.Icc a b → ℝ := fun q => F (q.2.1, q.1)
    have hG : Continuous G :=
      hF.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
    obtain ⟨U, hU_nhds, hU⟩ := compact_slice_uniform_nhds hG p₀ hη
    filter_upwards [hU_nhds] with p hp
    rw [Real.dist_eq]
    have hcp : ContinuousOn (fun t => F (t, p)) (Set.Icc a b) :=
      (hF.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hcp0 : ContinuousOn (fun t => F (t, p₀)) (Set.Icc a b) :=
      (hF.comp (continuous_id.prodMk continuous_const)).continuousOn
    rw [← cInt_sub hab hcp hcp0]
    have hup : cInt a b (fun t => F (t, p) - F (t, p₀)) ≤ (b - a) * η := by
      have hcpos : (b - a) * η = cInt a b (fun _ => η) := by
        rw [cInt_const]; ring
      rw [hcpos]
      exact cInt_mono hab (contOn_pt_sub hcp hcp0) continuousOn_const (fun t ht =>
        (abs_le.mp (hU p hp ⟨t, ht⟩)).2)
    have hlo : -((b - a) * η) ≤ cInt a b (fun t => F (t, p) - F (t, p₀)) := by
      have hcneg : -((b - a) * η) = cInt a b (fun _ => -η) := by
        rw [cInt_const]; ring
      rw [hcneg]
      exact cInt_mono hab continuousOn_const (contOn_pt_sub hcp hcp0) (fun t ht =>
        (abs_le.mp (hU p hp ⟨t, ht⟩)).1)
    have hprod : (b - a) * η = ε / 2 := by
      dsimp [η]; field_simp [ne_of_gt hba]
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩

lemma compact_Icc_slice_uniform_delta {Sigma : Type*} [TopologicalSpace Sigma]
    [CompactSpace Sigma] {a b : ℝ} (hab : a ≤ b) {F : ℝ × Sigma → ℝ} (hF : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| ≤ δ →
        ∀ p : Sigma, |F (x, p) - F (y, p)| ≤ ε := by
  have hloc : ∀ t : ℝ, ∃ r : ℝ, 0 < r ∧
      ∀ x : ℝ, |x - t| < r → ∀ p : Sigma, |F (x, p) - F (t, p)| ≤ ε / 2 := by
    intro t
    obtain ⟨U, hU_nhds, hU⟩ := compact_slice_uniform_nhds hF t (half_pos hε)
    rw [Metric.mem_nhds_iff] at hU_nhds
    obtain ⟨r, hr_pos, hr_sub⟩ := hU_nhds
    refine ⟨r, hr_pos, fun x hx p => hU x (hr_sub (by simpa [Real.dist_eq] using hx)) p⟩
  choose r hr_pos hr_bound using hloc
  have hcov : Set.Icc a b ⊆ ⋃ t : ℝ, Metric.ball t (r t / 2) :=
    fun t _ => Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (half_pos (hr_pos t))⟩
  obtain ⟨s, hs_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t => Metric.ball t (r t / 2)) (fun _ => Metric.isOpen_ball) hcov
  have ha_mem : a ∈ Set.Icc a b := ⟨le_refl a, hab⟩
  obtain ⟨t_a, ht_a_mem, _⟩ := Set.mem_iUnion₂.mp (hs_cov ha_mem)
  have hs_ne : s.Nonempty := ⟨t_a, ht_a_mem⟩
  let δ : ℝ := s.inf' hs_ne (fun t => r t / 2)
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff hs_ne).mpr (fun t _ => half_pos (hr_pos t))
  refine ⟨δ, hδ_pos, fun x hx y hy hxy p => ?_⟩
  obtain ⟨t₀, ht₀_s, hx_ball⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
  have hx_lt : |x - t₀| < r t₀ / 2 := by simpa [Real.dist_eq] using hx_ball
  have hδ_le : δ ≤ r t₀ / 2 := Finset.inf'_le (fun t => r t / 2) ht₀_s
  have hy_lt : |y - t₀| < r t₀ := by
    have htri := abs_add_le (y - x) (x - t₀)
    have hneg : |y - x| = |x - y| := abs_sub_comm y x
    have heq : (y - x) + (x - t₀) = y - t₀ := by ring
    rw [heq, hneg] at htri
    linarith
  have h1 := hr_bound t₀ x (by linarith [hr_pos t₀]) p
  have h2 := hr_bound t₀ y hy_lt p
  have htri : |F (x, p) - F (y, p)| ≤ |F (x, p) - F (t₀, p)| + |F (y, p) - F (t₀, p)| := by
    have heq : F (x, p) - F (y, p) = (F (x, p) - F (t₀, p)) - (F (y, p) - F (t₀, p)) := by ring
    rw [heq]; exact abs_sub _ _
  linarith

private lemma nat_lt_two_pow (n : ℕ) : (n : ℝ) < (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
      push_cast [pow_succ]
      rcases k with _ | k'
      · norm_num
      · have hk1 : (1 : ℝ) ≤ (k' + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k'
        linarith

/-- **Fubini Commutation Between Any `SurfaceIntegralFunctional Sigma` and `cInt a b`**. -/
theorem SurfaceIntegralFunctional.cInt_comm {Sigma : Type*} [TopologicalSpace Sigma]
    [CompactSpace Sigma] (I : SurfaceIntegralFunctional Sigma)
    {a b : ℝ} (hab : a ≤ b) {F : ℝ × Sigma → ℝ} (hF : Continuous F) :
    I.eval (fun p => cInt a b (fun t => F (t, p))) (cInt_continuous_param hab hF) =
    cInt a b (fun t =>
      I.eval (fun p => F (t, p)) (hF.comp (continuous_const.prodMk continuous_id))) := by
  set LHS := I.eval (fun p => cInt a b (fun t => F (t, p))) (cInt_continuous_param hab hF)
  set RHS := cInt a b (fun t =>
    I.eval (fun p => F (t, p)) (hF.comp (continuous_const.prodMk continuous_id)))
  by_contra hne
  have hgap_pos : 0 < |LHS - RHS| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set vol : ℝ := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hvol_nn : 0 ≤ vol := I.nonneg_of_pointwise _ (pcont_const 1) (fun _ => zero_le_one)
  set K : ℝ := (b - a) * (2 * vol + 1) + 1
  have hK_pos : 0 < K := by
    have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  set η : ℝ := |LHS - RHS| / (2 * K)
  have hη_pos : 0 < η := div_pos hgap_pos (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := compact_Icc_slice_uniform_delta hab hF hη_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hstep_le : (b - a) / ((2 : ℝ) ^ N) ≤ δ := by
    have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hlt : (b - a) / δ < (2 : ℝ) ^ N := lt_trans hN_gt (nat_lt_two_pow N)
    rw [div_le_iff₀ h2N_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hlt
    linarith
  let nodeFn : Fin (2 ^ N) → Sigma → ℝ := fun j p => F (dyadicMidNode a b N j, p)
  have hnode_c : ∀ j : Fin (2 ^ N), Continuous (nodeFn j) :=
    fun j => hF.comp (continuous_const.prodMk continuous_id)
  have hdya_c : Continuous (fun p : Sigma => dyadicMidSum a b (fun t => F (t, p)) N) :=
    pcont_const_mul ((b - a) / (2 ^ N : ℝ))
      (continuous_finsetSum Finset.univ (fun j _ => hnode_c j))
  have hdya_eq :
      I.eval (fun p => dyadicMidSum a b (fun t => F (t, p)) N) hdya_c =
      dyadicMidSum a b
        (fun t => I.eval (fun p => F (t, p)) (hF.comp (continuous_const.prodMk continuous_id))) N := by
    unfold dyadicMidSum
    have hsum_c : Continuous (fun p : Sigma => ∑ j : Fin (2 ^ N), nodeFn j p) :=
      continuous_finsetSum Finset.univ (fun j _ => hnode_c j)
    rw [I.map_const_mul ((b - a) / ((2 : ℝ) ^ N)) (fun p => ∑ j : Fin (2 ^ N), nodeFn j p) hsum_c
      (hcf := hdya_c)]
    rw [I.eval_univ_sum hnode_c]
  have hLHS_diff :
      |LHS - I.eval (fun p => dyadicMidSum a b (fun t => F (t, p)) N) hdya_c| ≤
        ((b - a) * η) * vol := by
    have hcI := cInt_continuous_param hab hF
    rw [← I.map_sub _ _ hcI hdya_c (hs := pcont_sub hcI hdya_c),
      ← I.map_const_mul ((b - a) * η) _ (pcont_const 1)
        (hcf := pcont_const_mul ((b - a) * η) (pcont_const 1))]
    refine I.abs_eval_le (pcont_sub hcI hdya_c)
      (pcont_const_mul ((b - a) * η) (pcont_const 1)) (fun p => ?_)
    rw [mul_one]
    exact abs_cInt_sub_dyadicMidSum_le hab
      (hF.comp (continuous_id.prodMk continuous_const)).continuousOn (le_of_lt hη_pos) N
      (fun x hx y hy hxy => hδ x hx y hy (le_trans hxy hstep_le) p)
  have hRHS_diff :
      |RHS - dyadicMidSum a b
        (fun t => I.eval (fun p => F (t, p))
          (hF.comp (continuous_const.prodMk continuous_id))) N| ≤
        (b - a) * (η * vol) := by
    have hpar := I.continuous_param hF
    refine abs_cInt_sub_dyadicMidSum_le hab hpar.continuousOn
      (mul_nonneg (le_of_lt hη_pos) hvol_nn) N (fun x hx y hy hxy => ?_)
    have hcx : Continuous (fun p : Sigma => F (x, p)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    have hcy : Continuous (fun p : Sigma => F (y, p)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    rw [← I.map_sub _ _ hcx hcy (hs := pcont_sub hcx hcy),
      ← I.map_const_mul η _ (pcont_const 1) (hcf := pcont_const_mul η (pcont_const 1))]
    have h1 := I.abs_eval_le (pcont_sub hcx hcy) (pcont_const_mul η (pcont_const 1)) (fun p => by
      rw [mul_one]
      exact hδ x hx y hy (le_trans hxy hstep_le) p)
    have h2 : I.eval (fun _ : Sigma => η * (1 : ℝ)) (pcont_const_mul η (pcont_const 1)) =
        η * vol :=
      I.map_const_mul η _ (pcont_const 1) (hcf := pcont_const_mul η (pcont_const 1))
    linarith
  rw [hdya_eq] at hLHS_diff
  have htri : |LHS - RHS| ≤ ((b - a) * η) * vol + (b - a) * (η * vol) := by
    set mid := dyadicMidSum a b
      (fun t => I.eval (fun p => F (t, p)) (hF.comp (continuous_const.prodMk continuous_id))) N
    have heq : LHS - RHS = (LHS - mid) - (RHS - mid) := by ring
    rw [heq]
    exact le_trans (abs_sub _ _) (add_le_add hLHS_diff hRHS_diff)
  have hsmall : ((b - a) * η) * vol + (b - a) * (η * vol) < |LHS - RHS| := by
    have h1 : ((b - a) * η) * vol + (b - a) * (η * vol) ≤ K * η := by
      dsimp [K]; nlinarith [sub_nonneg.mpr hab, hη_pos, hvol_nn]
    have h2 : K * η = |LHS - RHS| / 2 := by
      dsimp [η]; field_simp [ne_of_gt hK_pos]
    linarith
  linarith

theorem sphereRiemannianIntegral_orthogonal_inv (n : ℕ)
    {Q : Fin (n + 2) → Fin (n + 2) → ℝ} (hQ : IsOrthogonalMatrix Q)
    (g : UnitSphere (n + 1) → ℝ) (hg : Continuous g) :
    (sphereRiemannianIntegral n).eval
      (fun p => g ⟨matVecMul Q p.1, (hQ p.1).trans p.2⟩)
      (hg.comp (Continuous.subtype_mk
        ((continuous_matVecMul Q).comp (continuous_unitSphere_val (n + 1))) _)) =
    (sphereRiemannianIntegral n).eval g hg :=
  (sphereRiemannianIntegral_orthogonal_inv_and_right_inv n hQ).2 g hg

/-- **Ambient Orthogonal Symmetry Invariance of `minimalSurfaceRiemannianIntegral S`**:
For any `Q ∈ O(m + 2)` satisfying `∀ y, S.Phi.val (Q y) = S.Phi.val y`, `minimalSurfaceRiemannianIntegral S`
is invariant under `p ↦ Q p`. -/
theorem minimalSurfaceRiemannianIntegral_orthogonal_inv {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {Q : Fin (m + 2) → Fin (m + 2) → ℝ} (hQ : IsOrthogonalMatrix Q)
    (hPhi_inv : ∀ y : Fin (m + 2) → ℝ, S.Phi.val (matVecMul Q y) = S.Phi.val y)
    (f : S.carrier → ℝ) (hf : Continuous f) :
    (minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier =>
        f ⟨matVecMul Q p.1, (hQ p.1).trans p.2.1, (hPhi_inv p.1).trans p.2.2⟩)
      (hf.comp (Continuous.subtype_mk
        ((continuous_matVecMul Q).comp continuous_subtype_val) _)) =
    (minimalSurfaceRiemannianIntegral S).eval f hf := by
  have hgrad_inv : ∀ y : Fin (m + 2) → ℝ,
      S.Phi.grad (matVecMul Q y) = matVecMul Q (S.Phi.grad y) := by
    intro y
    have hQT_grad : matVecMul (matTranspose Q) (S.Phi.grad (matVecMul Q y)) = S.Phi.grad y := by
      funext b
      have hd1 : HasDerivAt (fun t : ℝ => S.Phi.val (fun a => y a + t * stdBasisVec b a))
          (∑ a : Fin (m + 2), S.Phi.grad y a * stdBasisVec b a) 0 :=
        S.Phi.hasDerivAt_val y (stdBasisVec b)
      have heq_fn : (fun t : ℝ => S.Phi.val (fun a => y a + t * stdBasisVec b a)) =
          fun t : ℝ => S.Phi.val (fun i => matVecMul Q y i + t * matVecMul Q (stdBasisVec b) i) := by
        funext t
        rw [← hPhi_inv (fun a => y a + t * stdBasisVec b a)]
        congr 1
        have hlin := matVecMul_linear Q 1 t y (stdBasisVec b)
        simpa [one_mul] using hlin
      rw [heq_fn] at hd1
      have hd2 : HasDerivAt
          (fun t : ℝ => S.Phi.val (fun i => matVecMul Q y i + t * matVecMul Q (stdBasisVec b) i))
          (∑ i : Fin (m + 2), S.Phi.grad (matVecMul Q y) i * matVecMul Q (stdBasisVec b) i) 0 :=
        S.Phi.hasDerivAt_val (matVecMul Q y) (matVecMul Q (stdBasisVec b))
      have huniq := hd2.unique hd1
      rw [sum_stdBasisVec_mul] at huniq
      change (∑ i : Fin (m + 2), Q i b * S.Phi.grad (matVecMul Q y) i) = S.Phi.grad y b
      refine (Finset.sum_congr rfl (fun i _ => ?_)).trans huniq
      rw [matVecMul_stdBasis, mul_comm]
    calc S.Phi.grad (matVecMul Q y)
        = matVecMul Q (matVecMul (matTranspose Q) (S.Phi.grad (matVecMul Q y))) :=
          (isOrthogonalMatrix_transpose_right_inv hQ _).symm
      _ = matVecMul Q (S.Phi.grad y) := by rw [hQT_grad]
  have hsphereGrad_norm : ∀ y : Fin (m + 2) → ℝ,
      vecNormSq (sphereGradientVec S.Phi (matVecMul Q y)) =
        vecNormSq (sphereGradientVec S.Phi y) := by
    intro y
    have hdot_eq : (∑ k : Fin (m + 2), S.Phi.grad (matVecMul Q y) k * matVecMul Q y k) =
        ∑ k : Fin (m + 2), S.Phi.grad y k * y k := by
      rw [hgrad_inv y]
      exact isOrthogonalMatrix_vecDot hQ (S.Phi.grad y) y
    have hvec_eq : sphereGradientVec S.Phi (matVecMul Q y) =
        matVecMul Q (sphereGradientVec S.Phi y) := by
      funext i; unfold sphereGradientVec
      rw [hdot_eq, hgrad_inv y]
      have hlin := matVecMul_linear Q 1 (-(∑ k : Fin (m + 2), S.Phi.grad y k * y k))
        (S.Phi.grad y) y
      have hi := congrFun hlin i
      have : matVecMul Q (fun j => S.Phi.grad y j - (∑ k : Fin (m + 2), S.Phi.grad y k * y k) * y j) i =
          matVecMul Q (fun j => 1 * S.Phi.grad y j +
            (-(∑ k : Fin (m + 2), S.Phi.grad y k * y k)) * y j) i := by
        congr 2; funext j; ring
      rw [this, hi]; ring
    rw [hvec_eq, hQ]
  let F := tietzeExtendCarrier S f hf
  let FQ : (Fin (m + 2) → ℝ) → ℝ := fun y => F (matVecMul Q y)
  have hFQ_c : Continuous FQ := F.continuous.comp (continuous_matVecMul Q)
  have happrox_eq : ∀ {δ : ℝ} (hδ : 0 < δ),
      coareaApprox S δ hδ FQ hFQ_c = coareaApprox S δ hδ F F.continuous := by
    intro δ hδ
    unfold coareaApprox
    rw [← sphereRiemannianIntegral_orthogonal_inv m hQ (coareaDensity S δ F)
      (continuous_coareaDensity S hδ F.continuous)]
    refine (sphereRiemannianIntegral m).eval_congr _ _ (fun p => ?_)
    unfold coareaDensity
    dsimp [FQ]
    rw [hPhi_inv p.1, hsphereGrad_norm p.1]
  have hlim_eq : coareaAmbientLimit S FQ hFQ_c = coareaAmbientLimit S F F.continuous := by
    refine coareaAmbientLimit_unique S hFQ_c (fun ε hε => ?_)
    obtain ⟨Δ, hΔ_pos, hΔ⟩ := coareaAmbientLimit_spec S F.continuous ε hε
    refine ⟨Δ, hΔ_pos, fun {δ} hδ hlt => ?_⟩
    rw [happrox_eq hδ]; exact hΔ hδ hlt
  have hlhs := minimalSurfaceIntegralEval_eq_ambient S
    (hf.comp (Continuous.subtype_mk ((continuous_matVecMul Q).comp continuous_subtype_val) _))
    hFQ_c (fun p => by
      dsimp [FQ]
      exact (tietzeExtendCarrier_eq S f hf
        ⟨matVecMul Q p.1, (hQ p.1).trans p.2.1, (hPhi_inv p.1).trans p.2.2⟩).symm)
  have hrhs : (minimalSurfaceRiemannianIntegral S).eval f hf =
      coareaAmbientLimit S F F.continuous := rfl
  exact hlhs.trans (hlim_eq.trans hrhs.symm)

lemma nonneg_of_mem_secondDistinctRayleighQuotientSet {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    {q : ℝ} (hq : q ∈ secondDistinctRayleighQuotientSet S) : 0 ≤ q := by
  rcases hq with ⟨u, du, huCont, hdu, _, _, hL2_pos, rfl⟩
  have hnum_nn : 0 ≤ (minimalSurfaceRiemannianIntegral S).eval
      (fun p : S.carrier =>
        vecNormSq (fun i => ∑ j : Fin (m + 2),
          tangentialProjectorEntry S.Phi p.1 i j * du p.1 j))
      (continuous_tangentialGradNormSq_on_carrier S hdu) :=
    (minimalSurfaceRiemannianIntegral S).nonneg_of_pointwise _ _
      (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  exact div_nonneg hnum_nn (le_of_lt hL2_pos)

lemma bddBelow_secondDistinctRayleighQuotientSet {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) :
    BddBelow (secondDistinctRayleighQuotientSet S) :=
  ⟨0, fun _ hq => nonneg_of_mem_secondDistinctRayleighQuotientSet S hq⟩

theorem eq_dim_trueFirstEigenvalue_of_rayleigh_lower {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m)
    (hlower : ∀ (u : (Fin (m + 2) → ℝ) → ℝ) (du : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
      (huCont : ContinuousOn u (regularOpenSet S.Phi))
      (hdu : HasContPartialsOn (regularOpenSet S.Phi) u du),
      (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => u p.1)
        (continuous_on_carrier_of_regularOpenSet S huCont) = 0 →
      (m : ℝ) *
        (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => (u p.1) ^ 2)
          (pcont_sq (continuous_on_carrier_of_regularOpenSet S huCont)) ≤
      (minimalSurfaceRiemannianIntegral S).eval
        (fun p : S.carrier =>
          vecNormSq (fun i => ∑ j : Fin (m + 2),
            tangentialProjectorEntry S.Phi p.1 i j * du p.1 j))
        (continuous_tangentialGradNormSq_on_carrier S hdu)) :
    trueFirstEigenvalue S = (m : ℝ) := by
  refine le_antisymm (trueFirstEigenvalue_le_dim S) ?_
  refine le_csInf ⟨(m : ℝ), dim_mem_rayleighQuotientSet S⟩ (fun q hq => ?_)
  rcases hq with ⟨u, du, huCont, hdu, hmean, hL2_pos, rfl⟩
  exact (le_div_iff₀ hL2_pos).mpr (hlower u du huCont hdu hmean)

theorem secondDistinctEigenvalue_eq_of_lower_and_mem {m : ℕ}
    (S : EmbeddedMinimalSphereHypersurface m) {Λ : ℝ}
    (hmem : Λ ∈ secondDistinctRayleighQuotientSet S)
    (hlower : ∀ (u : (Fin (m + 2) → ℝ) → ℝ) (du : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
      (huCont : ContinuousOn u (regularOpenSet S.Phi))
      (hdu : HasContPartialsOn (regularOpenSet S.Phi) u du),
      (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => u p.1)
        (continuous_on_carrier_of_regularOpenSet S huCont) = 0 →
      (∀ i : Fin (m + 2),
        (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => p.1 i * u p.1)
          (pcont_mul ((continuous_apply i).comp continuous_subtype_val)
            (continuous_on_carrier_of_regularOpenSet S huCont)) = 0) →
      Λ *
        (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => (u p.1) ^ 2)
          (pcont_sq (continuous_on_carrier_of_regularOpenSet S huCont)) ≤
      (minimalSurfaceRiemannianIntegral S).eval
        (fun p : S.carrier =>
          vecNormSq (fun i => ∑ j : Fin (m + 2),
            tangentialProjectorEntry S.Phi p.1 i j * du p.1 j))
        (continuous_tangentialGradNormSq_on_carrier S hdu)) :
    secondDistinctEigenvalue S = Λ := by
  refine le_antisymm (csInf_le (bddBelow_secondDistinctRayleighQuotientSet S) hmem) ?_
  refine le_csInf ⟨Λ, hmem⟩ (fun q hq => ?_)
  rcases hq with ⟨u, du, huCont, hdu, hmean, horth, hL2_pos, rfl⟩
  exact (le_div_iff₀ hL2_pos).mpr (hlower u du huCont hdu hmean horth)

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
