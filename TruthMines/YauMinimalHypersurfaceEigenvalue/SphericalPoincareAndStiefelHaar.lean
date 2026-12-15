import TruthMines.YauMinimalHypersurfaceEigenvalue.MinimalSurfaceCoareaAndFirstEigenvalue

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

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section 1: Fubini Commutation with `cInt`, Orthogonal Invariance, and `secondDistinctEigenvalue` -/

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

/-- Matrix-vector product `(Q y)_i = ∑ j, Q i j * y j`. -/
def matVecMul {d : ℕ} (Q : Fin d → Fin d → ℝ) (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin d, Q i j * y j

/-- Matrix-matrix product `(Q R)_{i j} = ∑ k, Q i k * R k j`. -/
def matMul {d : ℕ} (Q R : Fin d → Fin d → ℝ) (i j : Fin d) : ℝ :=
  ∑ k : Fin d, Q i k * R k j

/-- Matrix transpose `(Q^T)_{i j} = Q j i`. -/
def matTranspose {d : ℕ} (Q : Fin d → Fin d → ℝ) (i j : Fin d) : ℝ :=
  Q j i

/-- Identity matrix `I_d`. -/
def matId (d : ℕ) (i j : Fin d) : ℝ :=
  if i = j then 1 else 0

/-- Orthogonal matrix predicate: `‖Q y‖² = ‖y‖²` for all `y ∈ ℝ^d`. -/
def IsOrthogonalMatrix {d : ℕ} (Q : Fin d → Fin d → ℝ) : Prop :=
  ∀ y : Fin d → ℝ, vecNormSq (matVecMul Q y) = vecNormSq y

lemma continuous_matVecMul {d : ℕ} (Q : Fin d → Fin d → ℝ) :
    Continuous (matVecMul Q) :=
  continuous_pi (fun _ =>
    continuous_finsetSum Finset.univ (fun j _ => continuous_const.mul (continuous_apply j)))

lemma matVecMul_id {d : ℕ} (y : Fin d → ℝ) : matVecMul (matId d) y = y := by
  funext i; unfold matVecMul matId
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then (1 : ℝ) else 0) * y j = 0 :=
    Finset.sum_eq_zero (fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)])
  rw [hoff, add_zero]; simp

lemma matVecMul_mul {d : ℕ} (Q R : Fin d → Fin d → ℝ) (y : Fin d → ℝ) :
    matVecMul (matMul Q R) y = matVecMul Q (matVecMul R y) := by
  funext i; unfold matVecMul matMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma matVecMul_stdBasis {d : ℕ} (Q : Fin d → Fin d → ℝ) (r : Fin d) (i : Fin d) :
    matVecMul Q (stdBasisVec r) i = Q i r :=
  sum_stdBasisVec_mul (Q i) r

lemma matVecMul_linear {d : ℕ} (Q : Fin d → Fin d → ℝ) (a b : ℝ) (u v : Fin d → ℝ) :
    matVecMul Q (fun j => a * u j + b * v j) =
      fun i => a * matVecMul Q u i + b * matVecMul Q v i := by
  funext i; unfold matVecMul
  simp_rw [mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    (rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))

lemma isOrthogonalMatrix_vecDot {d : ℕ} {Q : Fin d → Fin d → ℝ}
    (hQ : IsOrthogonalMatrix Q) (u v : Fin d → ℝ) :
    vecDot (matVecMul Q u) (matVecMul Q v) = vecDot u v := by
  have hpol : ∀ x y : Fin d → ℝ,
      4 * vecDot x y =
        vecNormSq (fun i => 1 * x i + 1 * y i) - vecNormSq (fun i => 1 * x i + (-1) * y i) := by
    intro x y; unfold vecDot vecNormSq
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h1 := hQ (fun i => 1 * u i + 1 * v i)
  have h2 := hQ (fun i => 1 * u i + (-1) * v i)
  rw [matVecMul_linear] at h1 h2
  have hp1 := hpol (matVecMul Q u) (matVecMul Q v)
  have hp2 := hpol u v
  linarith

lemma isOrthogonalMatrix_transpose_left_inv {d : ℕ} {Q : Fin d → Fin d → ℝ}
    (hQ : IsOrthogonalMatrix Q) (y : Fin d → ℝ) :
    matVecMul (matTranspose Q) (matVecMul Q y) = y := by
  funext r
  have hdot := isOrthogonalMatrix_vecDot hQ (stdBasisVec r) y
  have hlhs : vecDot (matVecMul Q (stdBasisVec r)) (matVecMul Q y) =
      matVecMul (matTranspose Q) (matVecMul Q y) r := by
    unfold vecDot
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [matVecMul_stdBasis Q r i]; rfl
  have hrhs : vecDot (stdBasisVec r) y = y r := by
    unfold vecDot
    have hp : ∀ j : Fin d, stdBasisVec r j * y j = y j * stdBasisVec r j := fun _ => mul_comm _ _
    simp_rw [hp]; exact sum_stdBasisVec_mul y r
  exact hlhs.symm.trans (hdot.trans hrhs)

/-- Givens planar rotation matrix rotating coordinates `(i, j)` (`i ≠ j`) by angle `θ`. -/
noncomputable def givensMat {d : ℕ} (i j : Fin d) (θ : ℝ) (a b : Fin d) : ℝ :=
  if a = i then
    (if b = i then Real.cos θ else if b = j then -Real.sin θ else 0)
  else if a = j then
    (if b = i then Real.sin θ else if b = j then Real.cos θ else 0)
  else
    (if a = b then 1 else 0)

lemma matVecMul_givensMat {d : ℕ} {i j : Fin d} (hij : i ≠ j) (θ : ℝ) (y : Fin d → ℝ)
    (a : Fin d) :
    matVecMul (givensMat i j θ) y a =
      if a = i then Real.cos θ * y i - Real.sin θ * y j
      else if a = j then Real.sin θ * y i + Real.cos θ * y j
      else y a := by
  unfold matVecMul givensMat
  by_cases hai : a = i
  · subst hai
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hj_mem : j ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase a) _ hj_mem]
    have hoff : ∑ b ∈ (Finset.univ.erase a).erase j,
        (if b = a then Real.cos θ else if b = j then -Real.sin θ else 0) * y b = 0 :=
      Finset.sum_eq_zero (fun b hb => by
        have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
        have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        simp [hba, hbj])
    rw [hoff, add_zero]
    simp [Ne.symm hij]; ring
  · by_cases haj : a = j
    · subst haj
      simp only [hai, ↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have ha_mem : a ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _ ha_mem]
      have hoff : ∑ b ∈ (Finset.univ.erase i).erase a,
          (if b = i then Real.sin θ else if b = a then Real.cos θ else 0) * y b = 0 :=
        Finset.sum_eq_zero (fun b hb => by
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          simp [hbi, hba])
      rw [hoff, add_zero]
      simp [hai]
    · simp only [hai, haj, ↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ b ∈ Finset.univ.erase a, (if a = b then (1 : ℝ) else 0) * y b = 0 :=
        Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
      rw [hoff, add_zero]; simp

lemma isOrthogonalMatrix_givensMat {d : ℕ} {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    IsOrthogonalMatrix (givensMat i j θ) := by
  intro y
  unfold vecNormSq
  simp_rw [matVecMul_givensMat hij θ y]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
  symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j, (y k) ^ 2) =
      ∑ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then Real.cos θ * y i - Real.sin θ * y j
         else if k = j then Real.sin θ * y i + Real.cos θ * y j else y k) ^ 2 :=
    Finset.sum_congr rfl (fun k hk => by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj])
  rw [hrest]
  simp only [hij.symm, ↓reduceIte]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [hcs]

lemma matVecMul_givensMat_neg {d : ℕ} {i j : Fin d} (hij : i ≠ j) (θ : ℝ) (y : Fin d → ℝ) :
    matVecMul (givensMat i j (-θ)) (matVecMul (givensMat i j θ) y) = y := by
  funext a
  rw [matVecMul_givensMat hij (-θ)]
  simp only [matVecMul_givensMat hij θ y, hij.symm, ↓reduceIte, Real.cos_neg, Real.sin_neg]
  have hcs := Real.cos_sq_add_sin_sq θ
  by_cases hai : a = i
  · subst hai; simp only [↓reduceIte]
    calc Real.cos θ * (Real.cos θ * y a - Real.sin θ * y j) -
        (-Real.sin θ) * (Real.sin θ * y a + Real.cos θ * y j)
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * y a := by ring
      _ = y a := by rw [hcs, one_mul]
  · by_cases haj : a = j
    · subst haj; simp only [hai, ↓reduceIte]
      calc (-Real.sin θ) * (Real.cos θ * y i - Real.sin θ * y a) +
          Real.cos θ * (Real.sin θ * y i + Real.cos θ * y a)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * y a := by ring
        _ = y a := by rw [hcs, one_mul]
    · simp [hai, haj]

/-- Reflection matrix flipping coordinate `0` on `ℝ^d`. -/
def flip0Mat (d : ℕ) (a b : Fin d) : ℝ :=
  if a = b then (if a.1 = 0 then -1 else 1) else 0

lemma matVecMul_flip0Mat {d : ℕ} (y : Fin d → ℝ) (a : Fin d) :
    matVecMul (flip0Mat d) y a = if a.1 = 0 then -y a else y a := by
  unfold matVecMul flip0Mat
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have hoff : ∑ b ∈ Finset.univ.erase a,
      (if a = b then (if a.1 = 0 then (-1 : ℝ) else 1) else 0) * y b = 0 :=
    Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
  rw [hoff, add_zero]
  by_cases ha0 : a.1 = 0 <;> simp [ha0]

lemma isOrthogonalMatrix_flip0Mat (d : ℕ) : IsOrthogonalMatrix (flip0Mat d) := by
  intro y; unfold vecNormSq
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [matVecMul_flip0Mat]
  by_cases ha0 : a.1 = 0 <;> simp [ha0]

/-- Invariance of `sphereRiemannianIntegral n` under every Givens planar rotation `givensMat i j θ`. -/
lemma sphereRiemannianIntegral_givens_inv (n : ℕ) {i j : Fin (n + 2)} (hij : i ≠ j) (θ : ℝ)
    (g : UnitSphere (n + 1) → ℝ) (hg : Continuous g) :
    (sphereRiemannianIntegral n).eval
      (fun p => g ⟨matVecMul (givensMat i j θ) p.1,
        (isOrthogonalMatrix_givensMat hij θ p.1).trans p.2⟩)
      (hg.comp (Continuous.subtype_mk
        ((continuous_matVecMul (givensMat i j θ)).comp (continuous_unitSphere_val (n + 1))) _)) =
    (sphereRiemannianIntegral n).eval g hg := by
  have hc1_inv : ∀ (F : (Fin (n + 2) → ℝ) → ℝ) (gF : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ)
      (hFc : Continuous F), HasContPartialsOn Set.univ F gF →
      (sphereRiemannianIntegral n).eval
        (fun p => F (matVecMul (givensMat i j θ) p.1))
        (hFc.comp ((continuous_matVecMul _).comp (continuous_unitSphere_val (n + 1)))) =
      (sphereRiemannianIntegral n).eval (fun p => F p.1)
        (hFc.comp (continuous_unitSphere_val (n + 1))) := by
    intro F gF hFc hFp
    let G : ℝ × UnitSphere (n + 1) → ℝ :=
      fun q => F (matVecMul (givensMat i j q.1) q.2.1)
    let G' : ℝ × UnitSphere (n + 1) → ℝ :=
      fun q =>
        let y := matVecMul (givensMat i j q.1) q.2.1
        gF y i * (-y j) + gF y j * y i
    have hrot_cont : Continuous (fun q : ℝ × UnitSphere (n + 1) =>
        matVecMul (givensMat i j q.1) q.2.1) := by
      refine continuous_pi (fun a => ?_)
      simp_rw [matVecMul_givensMat hij]
      by_cases hai : a = i
      · subst hai; simp only [↓reduceIte]
        exact ((Real.continuous_cos.comp continuous_fst).mul
          ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd)).sub
          ((Real.continuous_sin.comp continuous_fst).mul
            ((continuous_unitSphere_coord (n + 1) j).comp continuous_snd))
      · by_cases haj : a = j
        · subst haj; simp only [hai, ↓reduceIte]
          exact ((Real.continuous_sin.comp continuous_fst).mul
            ((continuous_unitSphere_coord (n + 1) i).comp continuous_snd)).add
            ((Real.continuous_cos.comp continuous_fst).mul
              ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd))
        · simp only [hai, haj, ↓reduceIte]
          exact (continuous_unitSphere_coord (n + 1) a).comp continuous_snd
    have hG_cont : Continuous G := hFc.comp hrot_cont
    have hgF_cont : ∀ k : Fin (n + 2), Continuous (fun y => gF y k) :=
      fun k => continuousOn_univ.mp (hFp.grad_contOn k)
    have hG'_cont : Continuous G' := by
      dsimp [G']
      exact (((hgF_cont i).comp hrot_cont).mul ((continuous_apply j).comp hrot_cont).neg).add
        (((hgF_cont j).comp hrot_cont).mul ((continuous_apply i).comp hrot_cont))
    have hG_deriv : ∀ (t : ℝ) (p : UnitSphere (n + 1)),
        HasDerivAt (fun s => G (s, p)) (G' (t, p)) t := by
      intro t p
      let γ : ℝ → Fin (n + 2) → ℝ := fun s => matVecMul (givensMat i j s) p.1
      let γ' : Fin (n + 2) → ℝ := fun a =>
        if a = i then -(matVecMul (givensMat i j t) p.1 j)
        else if a = j then matVecMul (givensMat i j t) p.1 i
        else 0
      have hγ_d : ∀ a : Fin (n + 2), HasDerivAt (fun s => γ s a) (γ' a) t := by
        intro a
        have heq : (fun s => γ s a) = fun s =>
            if a = i then Real.cos s * p.1 i - Real.sin s * p.1 j
            else if a = j then Real.sin s * p.1 i + Real.cos s * p.1 j
            else p.1 a := by
          funext s; exact matVecMul_givensMat hij s p.1 a
        rw [heq]
        by_cases hai : a = i
        · subst hai; simp only [γ', ↓reduceIte]
          rw [matVecMul_givensMat hij t p.1]
          simp only [hij.symm, ↓reduceIte]
          exact (((Real.hasDerivAt_cos t).mul_const (p.1 a)).sub
            ((Real.hasDerivAt_sin t).mul_const (p.1 j))).congr_deriv (by ring)
        · by_cases haj : a = j
          · subst haj; simp only [γ', hai, ↓reduceIte]
            rw [matVecMul_givensMat hij t p.1]
            simp only [↓reduceIte]
            exact (((Real.hasDerivAt_sin t).mul_const (p.1 i)).add
              ((Real.hasDerivAt_cos t).mul_const (p.1 a))).congr_deriv (by ring)
          · simp only [γ', hai, haj, ↓reduceIte]
            exact hasDerivAt_const t (p.1 a)
      have hcurve := hFp.hasDerivAt_curve isOpen_univ (Set.mem_univ (γ t)) hγ_d
      refine hcurve.congr_deriv ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
      have hoff : ∑ a ∈ (Finset.univ.erase i).erase j, gF (γ t) a * γ' a = 0 :=
        Finset.sum_eq_zero (fun a ha => by
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          simp [γ', hai, haj])
      rw [hoff, add_zero]
      simp [γ', G', γ, hij.symm]
    let φFn : ℝ → ℝ := fun t =>
      (sphereRiemannianIntegral n).eval (fun p => G (t, p))
        (hG_cont.comp (continuous_const.prodMk continuous_id))
    have hφ_deriv_zero : ∀ t₀ : ℝ, HasDerivAt φFn 0 t₀ := by
      intro t₀
      have hd := (sphereRiemannianIntegral n).hasDerivAt_param hG_cont hG'_cont hG_deriv t₀
      let Ft : (Fin (n + 2) → ℝ) → ℝ := fun y => F (matVecMul (givensMat i j t₀) y)
      let gFt : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ := fun y b =>
        ∑ a : Fin (n + 2), gF (matVecMul (givensMat i j t₀) y) a * givensMat i j t₀ a b
      have hFt_p : HasContPartialsOn Set.univ Ft gFt := by
        have hcomp := HasContPartialsOn.comp_affine (V := Set.univ) (U := Set.univ) hFp
          (fun _ => 0) (givensMat i j t₀) (fun _ _ => Set.mem_univ _)
        have h1 : (fun z : Fin (n + 2) → ℝ =>
            F (fun k => (0 : ℝ) + ∑ b : Fin (n + 2), givensMat i j t₀ k b * z b)) = Ft := by
          funext z; dsimp [Ft]; congr 1; funext k; simp [matVecMul]
        have h2 : (fun (z : Fin (n + 2) → ℝ) (b : Fin (n + 2)) =>
            ∑ a : Fin (n + 2),
              gF (fun r => (0 : ℝ) + ∑ s : Fin (n + 2), givensMat i j t₀ r s * z s) a *
                givensMat i j t₀ a b) = gFt := by
          funext z b; dsimp [gFt]; refine Finset.sum_congr rfl (fun a _ => ?_)
          congr 2; funext r; simp [matVecMul]
        rw [h1, h2] at hcomp
        exact hcomp
      have hFt_c : Continuous Ft := hFc.comp (continuous_matVecMul _)
      let Kvec : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ := fun y a =>
        if a = i then -y j else if a = j then y i else 0
      let DK : Fin (n + 2) → Fin (n + 2) → ℝ := fun a b =>
        if a = i then (if b = j then -1 else 0)
        else if a = j then (if b = i then 1 else 0) else 0
      have hK_c : ∀ a : Fin (n + 2), Continuous (fun y => Kvec y a) := by
        intro a
        by_cases hai : a = i
        · subst hai; exact (continuous_apply j).neg.congr (fun y => by simp [Kvec])
        · by_cases haj : a = j
          · subst haj; exact (continuous_apply i).congr (fun y => by simp [Kvec, hai])
          · exact (continuous_const : Continuous (fun _ : Fin (n + 2) → ℝ => (0 : ℝ))).congr (fun y => by simp [Kvec, hai, haj])
      have hK_p : ∀ a : Fin (n + 2),
          HasContPartialsOn Set.univ (fun y => Kvec y a) (fun _ b => DK a b) := by
        intro a
        by_cases hai : a = i
        · subst hai; simp only [Kvec, DK, ↓reduceIte]
          refine ⟨fun _ => continuousOn_const, fun y _ u => ?_⟩
          have hs : (∑ b : Fin (n + 2), (if b = j then (-1 : ℝ) else 0) * u b) = -u j := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            have ho : ∑ b ∈ Finset.univ.erase j, (if b = j then (-1 : ℝ) else 0) * u b = 0 :=
              Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
            rw [ho, add_zero]; simp
          rw [hs]
          exact (((hasDerivAt_const (0 : ℝ) (y j)).add
            ((hasDerivAt_id' (0 : ℝ)).mul_const (u j))).neg).congr_deriv (by ring)
        · by_cases haj : a = j
          · subst haj; simp only [Kvec, DK, hai, ↓reduceIte]
            refine ⟨fun _ => continuousOn_const, fun y _ u => ?_⟩
            have hs : (∑ b : Fin (n + 2), (if b = i then (1 : ℝ) else 0) * u b) = u i := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
              have ho : ∑ b ∈ Finset.univ.erase i, (if b = i then (1 : ℝ) else 0) * u b = 0 :=
                Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
              rw [ho, add_zero]; simp
            rw [hs]
            exact ((hasDerivAt_const (0 : ℝ) (y i)).add
              ((hasDerivAt_id' (0 : ℝ)).mul_const (u i))).congr_deriv (by ring)
          · simp only [Kvec, DK, hai, haj, ↓reduceIte]
            exact HasContPartialsOn.const Set.univ 0
      let W : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ := fun y a => Ft y * Kvec y a
      let DW : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → ℝ :=
        fun y a b => gFt y b * Kvec y a + Ft y * DK a b
      have hW_p : ∀ a : Fin (n + 2),
          HasContPartialsOn Set.univ (fun y => W y a) (fun y b => DW y a b) := fun a =>
        hFt_p.mul hFt_c.continuousOn (hK_c a).continuousOn (hK_p a)
      have hW_cont : ∀ a : Fin (n + 2), ContinuousOn (fun y => W y a) Set.univ := fun a =>
        (hFt_c.mul (hK_c a)).continuousOn
      have hKy_orth : ∀ y : Fin (n + 2) → ℝ, (∑ a : Fin (n + 2), Kvec y a * y a) = 0 := by
        intro y
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
        have ho : ∑ a ∈ (Finset.univ.erase i).erase j, Kvec y a * y a = 0 :=
          Finset.sum_eq_zero (fun a ha => by
            have haj : a ≠ j := (Finset.mem_erase.mp ha).1
            have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            simp [Kvec, hai, haj])
        rw [ho, add_zero]; simp [Kvec, hij.symm]; ring
      have hW_tan : ∀ p : UnitSphere (n + 1), (∑ a : Fin (n + 2), W p.1 a * p.1 a) = 0 := by
        intro p
        have hp : ∀ a : Fin (n + 2), W p.1 a * p.1 a = Ft p.1 * (Kvec p.1 a * p.1 a) :=
          fun _ => by dsimp [W]; ring
        simp_rw [hp, ← Finset.mul_sum, hKy_orth p.1, mul_zero]
      have hst := sphereRiemannianIntegral_stokes n isOpen_univ (fun _ => Set.mem_univ _)
        hW_cont hW_p hW_tan
      have hdiv_eq : ∀ p : UnitSphere (n + 1), sphereDiv DW p.1 = G' (t₀, p) := by
        intro p
        unfold sphereDiv sphereProj
        dsimp [DW]
        have hp1 : ∀ a b : Fin (n + 2),
            (gFt p.1 b * Kvec p.1 a + Ft p.1 * DK a b) *
              ((if b = a then (1 : ℝ) else 0) - p.1 b * p.1 a) =
            ((if a = b then (1 : ℝ) else 0) - p.1 a * p.1 b) * (gFt p.1 b * Kvec p.1 a) +
              Ft p.1 * (((if a = b then (1 : ℝ) else 0) - p.1 a * p.1 b) * DK a b) := by
          intro a b
          by_cases hab : a = b
          · subst hab; simp; ring
          · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]; ring
        simp_rw [hp1, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hDK_zero :
            (∑ a : Fin (n + 2), ∑ b : Fin (n + 2),
              ((if a = b then (1 : ℝ) else 0) - p.1 a * p.1 b) * DK a b) = 0 := by
          have hskew : ∀ a b : Fin (n + 2), DK b a = -DK a b := by
            intro a b; dsimp [DK]
            by_cases hai : a = i <;> by_cases haj : a = j <;>
              by_cases hbi : b = i <;> by_cases hbj : b = j
            all_goals try (exfalso; exact hij (hai.symm.trans haj))
            all_goals try (exfalso; exact hij (hbi.symm.trans hbj))
            all_goals simp [hai, haj, hbi, hbj, hij, hij.symm]
          have hsym :
              (∑ a : Fin (n + 2), ∑ b : Fin (n + 2),
                ((if a = b then (1 : ℝ) else 0) - p.1 a * p.1 b) * DK a b) =
              -(∑ a : Fin (n + 2), ∑ b : Fin (n + 2),
                ((if a = b then (1 : ℝ) else 0) - p.1 a * p.1 b) * DK a b) := by
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [hskew a b]
            by_cases hab : a = b
            · subst hab; ring
            · have hba : b ≠ a := Ne.symm hab; simp only [hab, hba, ↓reduceIte]; ring
          linarith
        rw [hDK_zero, mul_zero, add_zero]
        have hprojK :
            (∑ a : Fin (n + 2), ∑ b : Fin (n + 2),
              ((if a = b then (1 : ℝ) else 0) - p.1 a * p.1 b) * (gFt p.1 b * Kvec p.1 a)) =
            ∑ b : Fin (n + 2), gFt p.1 b * Kvec p.1 b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          have hp2 : ∀ a : Fin (n + 2),
              ((if a = b then (1 : ℝ) else 0) - p.1 a * p.1 b) * (gFt p.1 b * Kvec p.1 a) =
              gFt p.1 b * ((if a = b then Kvec p.1 a else 0) - p.1 b * (Kvec p.1 a * p.1 a)) := by
            intro a; by_cases hab : a = b <;> simp [hab] <;> ring
          simp_rw [hp2, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hKy_orth p.1, mul_zero, sub_zero]
          have hd1 : (∑ a : Fin (n + 2), if a = b then Kvec p.1 a else 0) = Kvec p.1 b := by simp
          rw [hd1]
        rw [hprojK]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
        have ho : ∑ b ∈ (Finset.univ.erase i).erase j, gFt p.1 b * Kvec p.1 b = 0 :=
          Finset.sum_eq_zero (fun b hb => by
            have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
            have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
            simp [Kvec, hbi, hbj])
        rw [ho, add_zero]; simp only [Kvec, hij.symm, ↓reduceIte]
        dsimp [gFt, G']
        set y := matVecMul (givensMat i j t₀) p.1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
        have ho1 : ∑ a ∈ (Finset.univ.erase i).erase j, gF y a * givensMat i j t₀ a i = 0 :=
          Finset.sum_eq_zero (fun a ha => by
            have haj : a ≠ j := (Finset.mem_erase.mp ha).1
            have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            simp [givensMat, hai, haj])
        rw [ho1, add_zero]
        have hs2 :
            (∑ a : Fin (n + 2), gF y a * givensMat i j t₀ a j) =
              gF y i * (-Real.sin t₀) + gF y j * Real.cos t₀ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
          have ho2 : ∑ a ∈ (Finset.univ.erase i).erase j, gF y a * givensMat i j t₀ a j = 0 :=
            Finset.sum_eq_zero (fun a ha => by
              have haj : a ≠ j := (Finset.mem_erase.mp ha).1
              have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
              simp [givensMat, hai, haj])
          rw [ho2, add_zero]; simp [givensMat, hij.symm]
        rw [hs2]
        simp only [givensMat, hij.symm, ↓reduceIte]
        have hyi : y i = Real.cos t₀ * p.1 i - Real.sin t₀ * p.1 j := by
          simpa [y] using matVecMul_givensMat hij t₀ p.1 i
        have hyj : y j = Real.sin t₀ * p.1 i + Real.cos t₀ * p.1 j := by
          have h := matVecMul_givensMat hij t₀ p.1 j
          simpa [y, hij.symm] using h
        rw [hyi, hyj]; ring
      have heval_zero :
          (sphereRiemannianIntegral n).eval (fun p => G' (t₀, p))
            (hG'_cont.comp (continuous_const.prodMk continuous_id)) = 0 :=
        ((sphereRiemannianIntegral n).eval_congr
          (hG'_cont.comp (continuous_const.prodMk continuous_id))
          (continuous_sphereDiv (fun _ => Set.mem_univ _) hW_p)
          (fun p => (hdiv_eq p).symm)).trans hst
      exact hd.congr_deriv heval_zero
    have hconst : φFn θ = φFn 0 := by
      rcases lt_trichotomy θ 0 with hlt | rfl | hgt
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φFn (fun _ => (0 : ℝ)) hlt
          (fun x _ => (hφ_deriv_zero x).continuousAt.continuousWithinAt)
          (fun x _ => hφ_deriv_zero x)
        have hne : 0 - θ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        have hsub : φFn 0 - φFn θ = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
        linarith
      · rfl
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φFn (fun _ => (0 : ℝ)) hgt
          (fun x _ => (hφ_deriv_zero x).continuousAt.continuousWithinAt)
          (fun x _ => hφ_deriv_zero x)
        have hne : θ - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
        have hsub : φFn θ - φFn 0 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
        linarith
    have h0_id : ∀ y : Fin (n + 2) → ℝ, matVecMul (givensMat i j 0) y = y := by
      intro y; funext a
      rw [matVecMul_givensMat hij 0 y]
      by_cases hai : a = i
      · subst hai; simp
      · by_cases haj : a = j
        · subst haj; simp [hai]
        · simp [hai, haj]
    have hlhs : φFn θ =
        (sphereRiemannianIntegral n).eval
          (fun p => F (matVecMul (givensMat i j θ) p.1))
          (hFc.comp ((continuous_matVecMul _).comp (continuous_unitSphere_val (n + 1)))) :=
      (sphereRiemannianIntegral n).eval_congr _ _ (fun _ => rfl)
    have hrhs : φFn 0 =
        (sphereRiemannianIntegral n).eval (fun p => F p.1)
          (hFc.comp (continuous_unitSphere_val (n + 1))) :=
      (sphereRiemannianIntegral n).eval_congr _ _ (fun p => by dsimp [G]; rw [h0_id])
    exact hlhs.symm.trans (hconst.trans hrhs)
  obtain ⟨Gext, hGext⟩ :=
    ContinuousMap.exists_restrict_eq (isClosed_unitSphereSet (n + 1)) ⟨g, hg⟩
  have hG_eq : ∀ p : UnitSphere (n + 1), Gext p.1 = g p :=
    fun p => ContinuousMap.congr_fun hGext p
  set L := (sphereRiemannianIntegral n).eval
    (fun p => g ⟨matVecMul (givensMat i j θ) p.1,
      (isOrthogonalMatrix_givensMat hij θ p.1).trans p.2⟩)
    (hg.comp (Continuous.subtype_mk
      ((continuous_matVecMul (givensMat i j θ)).comp (continuous_unitSphere_val (n + 1))) _))
  set R := (sphereRiemannianIntegral n).eval g hg
  by_contra hne
  have hgap : 0 < |L - R| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set vol := (sphereRiemannianIntegral n).eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hvol_pos : 0 < vol := sphereRiemannianIntegral_vol_pos n
  set ε : ℝ := |L - R| / (4 * vol)
  have hε : 0 < ε := div_pos hgap (by positivity)
  obtain ⟨r, hr0, _, hmol⟩ := mollify_uniform_approx_on_unitSphere (m := n) Gext.continuous hε
  obtain ⟨hm_c, hm_p⟩ := mollify_hasContPartialsOn (ne_of_gt hr0) Gext.continuous
  have hmol_eq := hc1_inv (mollify r Gext Gext.continuous) (mollifyGrad r Gext Gext.continuous)
    hm_c hm_p
  have hL_close :
      |L - (sphereRiemannianIntegral n).eval
        (fun p => mollify r Gext Gext.continuous (matVecMul (givensMat i j θ) p.1))
        (hm_c.comp ((continuous_matVecMul _).comp (continuous_unitSphere_val (n + 1))))| ≤
        ε * vol := by
    have hc1 : Continuous (fun p : UnitSphere (n + 1) =>
        g ⟨matVecMul (givensMat i j θ) p.1,
          (isOrthogonalMatrix_givensMat hij θ p.1).trans p.2⟩) :=
      hg.comp (Continuous.subtype_mk
        ((continuous_matVecMul (givensMat i j θ)).comp (continuous_unitSphere_val (n + 1)))
        (fun p => (isOrthogonalMatrix_givensMat hij θ p.1).trans p.2))
    have hc2 : Continuous (fun p : UnitSphere (n + 1) =>
        mollify r Gext Gext.continuous (matVecMul (givensMat i j θ) p.1)) :=
      hm_c.comp ((continuous_matVecMul (givensMat i j θ)).comp (continuous_unitSphere_val (n + 1)))
    dsimp only [L]
    rw [← (sphereRiemannianIntegral n).map_sub _ _ hc1 hc2 (hs := pcont_sub hc1 hc2),
      ← (sphereRiemannianIntegral n).map_const_mul ε _ (pcont_const 1)
        (hcf := pcont_const_mul ε (pcont_const 1))]
    refine (sphereRiemannianIntegral n).abs_eval_le (pcont_sub hc1 hc2)
      (pcont_const_mul ε (pcont_const 1)) (fun p => ?_)
    let q : UnitSphere (n + 1) :=
      ⟨matVecMul (givensMat i j θ) p.1, (isOrthogonalMatrix_givensMat hij θ p.1).trans p.2⟩
    rw [mul_one, ← hG_eq q, abs_sub_comm]
    exact hmol q
  have hR_close :
      |R - (sphereRiemannianIntegral n).eval
        (fun p => mollify r Gext Gext.continuous p.1)
        (hm_c.comp (continuous_unitSphere_val (n + 1)))| ≤ ε * vol := by
    have hc2 : Continuous (fun p : UnitSphere (n + 1) => mollify r Gext Gext.continuous p.1) :=
      hm_c.comp (continuous_unitSphere_val (n + 1))
    dsimp only [R]
    rw [← (sphereRiemannianIntegral n).map_sub g
      (fun p : UnitSphere (n + 1) => mollify r Gext Gext.continuous p.1) hg hc2
        (hs := pcont_sub hg hc2),
      ← (sphereRiemannianIntegral n).map_const_mul ε _ (pcont_const 1)
        (hcf := pcont_const_mul ε (pcont_const 1))]
    refine (sphereRiemannianIntegral n).abs_eval_le (pcont_sub hg hc2)
      (pcont_const_mul ε (pcont_const 1)) (fun p => ?_)
    rw [mul_one, ← hG_eq p, abs_sub_comm]
    exact hmol p
  rw [hmol_eq] at hL_close
  have htri : |L - R| ≤ ε * vol + ε * vol := by
    set mid := (sphereRiemannianIntegral n).eval
      (fun p => mollify r Gext Gext.continuous p.1)
      (hm_c.comp (continuous_unitSphere_val (n + 1)))
    have heq : L - R = (L - mid) - (R - mid) := by ring
    rw [heq]; exact le_trans (abs_sub _ _) (add_le_add hL_close hR_close)
  have hhalf : ε * vol + ε * vol = |L - R| / 2 := by
    dsimp [ε]; field_simp [ne_of_gt hvol_pos]; ring
  linarith

/-- Invariance of `sphereRiemannianIntegral n` under coordinate-0 reflection `flip0Mat (n + 2)`. -/
lemma sphereRiemannianIntegral_flip0_inv (n : ℕ)
    (g : UnitSphere (n + 1) → ℝ) (hg : Continuous g) :
    (sphereRiemannianIntegral n).eval
      (fun p => g ⟨matVecMul (flip0Mat (n + 2)) p.1,
        (isOrthogonalMatrix_flip0Mat (n + 2) p.1).trans p.2⟩)
      (hg.comp (Continuous.subtype_mk
        ((continuous_matVecMul (flip0Mat (n + 2))).comp (continuous_unitSphere_val (n + 1))) _)) =
    (sphereRiemannianIntegral n).eval g hg := by
  cases n with
  | zero =>
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      let g_rot : UnitSphere 1 → ℝ := fun p =>
        g ⟨matVecMul (givensMat 0 1 Real.pi) p.1,
          (isOrthogonalMatrix_givensMat h01 Real.pi p.1).trans p.2⟩
      have hg_rot : Continuous g_rot := hg.comp (Continuous.subtype_mk
        ((continuous_matVecMul (givensMat 0 1 Real.pi)).comp (continuous_unitSphere_val 1)) _)
      have hgiv := sphereRiemannianIntegral_givens_inv 0 h01 Real.pi g hg
      rw [← hgiv]
      change cInt 0 (2 * Real.pi) (fun θ => g ⟨matVecMul (flip0Mat 2) (circleParam θ).1, _⟩) =
        cInt 0 (2 * Real.pi) (fun θ => g_rot (circleParam θ))
      rw [← cInt_reflect 0 (2 * Real.pi) (fun θ => g_rot (circleParam θ))]
      refine cInt_congr (by positivity) (fun θ _ => ?_)
      dsimp only [g_rot]
      congr 1; ext a
      simp only [zero_add]
      change matVecMul (flip0Mat 2) (circleParam θ).1 a =
        matVecMul (givensMat 0 1 Real.pi) (circleParam (2 * Real.pi - θ)).1 a
      rw [matVecMul_flip0Mat, matVecMul_givensMat h01 Real.pi]
      refine Fin.cases ?_ (fun i => ?_) a
      · simp [circleParam, Real.cos_two_pi_sub]
      · rw [Fin.eq_zero i]; simp [circleParam, Real.sin_two_pi_sub]
  | succ m =>
      change cInt 0 Real.pi (fun φ =>
        (Real.sin φ) ^ (m + 1) *
          (sphereRiemannianIntegral m).eval
            (fun ω => g ⟨matVecMul (flip0Mat (m + 3)) (sphereSusp m φ ω).1, _⟩) _) =
        cInt 0 Real.pi (fun φ =>
          (Real.sin φ) ^ (m + 1) *
            (sphereRiemannianIntegral m).eval (fun ω => g (sphereSusp m φ ω)) _)
      rw [← cInt_reflect 0 Real.pi]
      refine cInt_congr (le_of_lt Real.pi_pos) (fun φ _ => ?_)
      simp only [zero_add, Real.sin_pi_sub]
      congr 1
      refine (sphereRiemannianIntegral m).eval_congr _ _ (fun ω => ?_)
      congr 1; ext a
      change matVecMul (flip0Mat (m + 3)) (sphereSusp m (Real.pi - φ) ω).1 a =
        (sphereSusp m φ ω).1 a
      rw [matVecMul_flip0Mat]
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [sphereSusp, Real.cos_pi_sub]
      · simp [sphereSusp, Real.sin_pi_sub]

/-- Inner induction eliminating coordinates `1 .. t` of `v : Fin (n + 2) → ℝ` into coordinate `0`
via Givens rotations, returning both `G` and its explicit two-sided orthogonal inverse `Ginv`
preserving `sphereRiemannianIntegral n`. -/
private lemma exists_givens_elim_prefix (n : ℕ) :
    ∀ (t : ℕ) (_ht : t < n + 2) (v : Fin (n + 2) → ℝ),
      ∃ (G Ginv : Fin (n + 2) → Fin (n + 2) → ℝ) (hGi : IsOrthogonalMatrix Ginv),
        IsOrthogonalMatrix G ∧
        (∀ y : Fin (n + 2) → ℝ, matVecMul Ginv (matVecMul G y) = y) ∧
        (∀ r : Fin (n + 2), t < r.1 → ∀ a : Fin (n + 2), G a r = stdBasisVec r a) ∧
        (∀ r : Fin (n + 2), t < r.1 → (matVecMul G v) r = v r) ∧
        (∀ j : Fin (n + 2), 1 ≤ j.1 → j.1 ≤ t → (matVecMul G v) j = 0) ∧
        (∀ (g : UnitSphere (n + 1) → ℝ) (hg : Continuous g),
          (sphereRiemannianIntegral n).eval
            (fun p => g ⟨matVecMul Ginv p.1, (hGi p.1).trans p.2⟩)
            (hg.comp (Continuous.subtype_mk
              ((continuous_matVecMul Ginv).comp (continuous_unitSphere_val (n + 1))) _)) =
          (sphereRiemannianIntegral n).eval g hg) := by
  intro t
  induction t with
  | zero =>
      intro _ v
      have hid_orth : IsOrthogonalMatrix (matId (n + 2)) := fun y => by rw [matVecMul_id]
      refine ⟨matId (n + 2), matId (n + 2), hid_orth, hid_orth,
        fun y => by rw [matVecMul_id, matVecMul_id],
        fun r _ a => ?_, fun r _ => by rw [matVecMul_id],
        fun j hj1 hj0 => by omega,
        fun g hg => ?_⟩
      · unfold matId stdBasisVec; by_cases har : a = r <;> simp [har]
      · exact (sphereRiemannianIntegral n).eval_congr _ hg (fun p => by
          congr 1; ext a; exact congrFun (matVecMul_id p.1) a)
  | succ k ih =>
      intro hk v
      obtain ⟨G₀, G₀inv, hG₀i_orth, hG₀_orth, hG₀_left, hG₀_fix_col, hG₀_fix_val, hG₀_zero,
        hG₀i_inv⟩ := ih (Nat.lt_of_succ_lt hk) v
      let w := matVecMul G₀ v
      let idx0 : Fin (n + 2) := 0
      let idxk : Fin (n + 2) := ⟨k + 1, hk⟩
      have h0k : idx0 ≠ idxk := by
        intro h; have := congrArg Fin.val h; dsimp [idx0, idxk] at this; omega
      have hex_θ : ∃ θ : ℝ, Real.sin θ * w idx0 + Real.cos θ * w idxk = 0 := by
        by_cases hboth : w idx0 = 0 ∧ w idxk = 0
        · exact ⟨0, by simp [hboth.1, hboth.2]⟩
        · have hpos : 0 < (w idx0) ^ 2 + (w idxk) ^ 2 := by
            by_contra hle; push Not at hle
            exact hboth ⟨by nlinarith [sq_nonneg (w idx0), sq_nonneg (w idxk)],
              by nlinarith [sq_nonneg (w idx0), sq_nonneg (w idxk)]⟩
          let ρ := Real.sqrt ((w idx0) ^ 2 + (w idxk) ^ 2)
          have hρ : 0 < ρ := Real.sqrt_pos.mpr hpos
          let q : UnitSphere 1 := ⟨Fin.cons (w idx0 / ρ) (fun _ => -(w idxk / ρ)), by
            unfold vecNormSq; rw [Fin.sum_univ_two]; simp only [Fin.cons_zero, Fin.cons_one]
            rw [div_pow, neg_sq, div_pow, ← add_div, Real.sq_sqrt (le_of_lt hpos),
              div_self (ne_of_gt hpos)]⟩
          obtain ⟨θ, _, hθ⟩ := exists_circleParam_eq q
          have hc : Real.cos θ = w idx0 / ρ := by
            have := congrArg (fun u : UnitSphere 1 => u.1 0) hθ
            simpa [circleParam, q] using this
          have hs : Real.sin θ = -(w idxk / ρ) := by
            have := congrArg (fun u : UnitSphere 1 => u.1 1) hθ
            simpa [circleParam, q] using this
          refine ⟨θ, ?_⟩
          rw [hc, hs]; field_simp [ne_of_gt hρ]; ring
      obtain ⟨θ, hθ⟩ := hex_θ
      let R := givensMat idx0 idxk θ
      let Rinv := givensMat idx0 idxk (-θ)
      let G := matMul R G₀
      let Ginv := matMul G₀inv Rinv
      have hR_orth : IsOrthogonalMatrix R := isOrthogonalMatrix_givensMat h0k θ
      have hRi_orth : IsOrthogonalMatrix Rinv := isOrthogonalMatrix_givensMat h0k (-θ)
      have hG_orth : IsOrthogonalMatrix G := fun y => by
        rw [matVecMul_mul]; exact (hR_orth _).trans (hG₀_orth y)
      have hGi_orth : IsOrthogonalMatrix Ginv := fun y => by
        rw [matVecMul_mul]; exact (hG₀i_orth _).trans (hRi_orth y)
      refine ⟨G, Ginv, hGi_orth, hG_orth, ?_, ?_, ?_, ?_, ?_⟩
      · intro y
        dsimp [Ginv, G, Rinv, R]
        rw [matVecMul_mul, matVecMul_mul, matVecMul_givensMat_neg h0k θ (matVecMul G₀ y),
          hG₀_left y]
      · intro r hr a
        have hr0 : idx0 ≠ r := by
          intro h; have := congrArg Fin.val h; dsimp [idx0] at this; omega
        have hrk : idxk ≠ r := by
          intro h; have := congrArg Fin.val h; dsimp [idxk] at this; omega
        have hcol : matVecMul G₀ (stdBasisVec r) = stdBasisVec r := by
          funext b; rw [matVecMul_stdBasis]; exact hG₀_fix_col r (Nat.lt_of_succ_lt hr) b
        rw [← matVecMul_stdBasis G r a, matVecMul_mul, hcol, matVecMul_givensMat h0k θ]
        by_cases ha0 : a = idx0
        · subst ha0; simp [stdBasisVec, hr0, hrk]
        · by_cases hak : a = idxk
          · subst hak; simp [ha0, stdBasisVec, hr0, hrk]
          · simp [ha0, hak]
      · intro r hr
        have hr0 : r ≠ idx0 := by
          intro h; have := congrArg Fin.val h; dsimp [idx0] at this; omega
        have hrk : r ≠ idxk := by
          intro h; have := congrArg Fin.val h; dsimp [idxk] at this; omega
        rw [matVecMul_mul, matVecMul_givensMat h0k θ]
        simp [hr0, hrk]; exact hG₀_fix_val r (Nat.lt_of_succ_lt hr)
      · intro j hj1 hjk
        rw [matVecMul_mul, matVecMul_givensMat h0k θ]
        have hj0 : j ≠ idx0 := by
          intro h; have := congrArg Fin.val h; dsimp [idx0] at this; omega
        by_cases hjeq : j = idxk
        · subst hjeq; simp [hj0]; exact hθ
        · simp [hj0, hjeq]
          have hlt : j.1 ≤ k := by
            have : j.1 ≠ k + 1 := fun h => hjeq (Fin.ext h)
            omega
          exact hG₀_zero j hj1 hlt
      · intro g hg
        let g0 : UnitSphere (n + 1) → ℝ := fun p =>
          g ⟨matVecMul G₀inv p.1, (hG₀i_orth p.1).trans p.2⟩
        have hg0 : Continuous g0 := hg.comp (Continuous.subtype_mk
          ((continuous_matVecMul G₀inv).comp (continuous_unitSphere_val (n + 1))) _)
        have h1 :
            (sphereRiemannianIntegral n).eval
              (fun p => g ⟨matVecMul Ginv p.1, (hGi_orth p.1).trans p.2⟩)
              (hg.comp (Continuous.subtype_mk
                ((continuous_matVecMul Ginv).comp (continuous_unitSphere_val (n + 1))) _)) =
            (sphereRiemannianIntegral n).eval
              (fun p => g0 ⟨matVecMul Rinv p.1, (hRi_orth p.1).trans p.2⟩)
              (hg0.comp (Continuous.subtype_mk
                ((continuous_matVecMul Rinv).comp (continuous_unitSphere_val (n + 1))) _)) :=
          (sphereRiemannianIntegral n).eval_congr _ _ (fun p => by
            dsimp [g0, Ginv]; congr 1; ext a; exact congrFun (matVecMul_mul G₀inv Rinv p.1) a)
        rw [h1, sphereRiemannianIntegral_givens_inv n h0k (-θ) g0 hg0]
        exact hG₀i_inv g hg

/-- **Full `O(n + 2)` Orthogonal Invariance of `sphereRiemannianIntegral n` (`∀ n : ℕ`)**, together
with two-sided invertibility `Q (Q^T y) = y` for every `IsOrthogonalMatrix Q`. -/
theorem sphereRiemannianIntegral_orthogonal_inv_and_right_inv (n : ℕ)
    {Q : Fin (n + 2) → Fin (n + 2) → ℝ} (hQ : IsOrthogonalMatrix Q) :
    (∀ y : Fin (n + 2) → ℝ, matVecMul Q (matVecMul (matTranspose Q) y) = y) ∧
    (∀ (g : UnitSphere (n + 1) → ℝ) (hg : Continuous g),
      (sphereRiemannianIntegral n).eval
        (fun p => g ⟨matVecMul Q p.1, (hQ p.1).trans p.2⟩)
        (hg.comp (Continuous.subtype_mk
          ((continuous_matVecMul Q).comp (continuous_unitSphere_val (n + 1))) _)) =
      (sphereRiemannianIntegral n).eval g hg) := by
  suffices hind : ∀ (m : ℕ), m ≤ n + 2 →
      ∀ (M : Fin (n + 2) → Fin (n + 2) → ℝ) (hM : IsOrthogonalMatrix M),
        (∀ r : Fin (n + 2), m ≤ r.1 → ∀ a : Fin (n + 2), M a r = stdBasisVec r a) →
        (∃ Minv : Fin (n + 2) → Fin (n + 2) → ℝ,
          (∀ y : Fin (n + 2) → ℝ, matVecMul M (matVecMul Minv y) = y)) ∧
        (∀ (f : UnitSphere (n + 1) → ℝ) (hf : Continuous f),
          (sphereRiemannianIntegral n).eval
            (fun p => f ⟨matVecMul M p.1, (hM p.1).trans p.2⟩)
            (hf.comp (Continuous.subtype_mk
              ((continuous_matVecMul M).comp (continuous_unitSphere_val (n + 1))) _)) =
          (sphereRiemannianIntegral n).eval f hf) by
    obtain ⟨⟨Qinv, hQ_right⟩, hinv_int⟩ :=
      hind (n + 2) (le_refl _) Q hQ (fun r hr => absurd hr (Nat.not_le_of_lt r.2))
    refine ⟨fun y => ?_, hinv_int⟩
    have heq_inv : matVecMul (matTranspose Q) y = matVecMul Qinv y := by
      have h1 := isOrthogonalMatrix_transpose_left_inv hQ (matVecMul Qinv y)
      rw [hQ_right y] at h1
      exact h1
    rw [heq_inv, hQ_right y]
  intro m
  induction m with
  | zero =>
      intro _ M hM hfix
      have hid : ∀ y : Fin (n + 2) → ℝ, matVecMul M y = y := by
        intro y; funext a; unfold matVecMul
        have hp : ∀ j : Fin (n + 2), M a j * y j = (if a = j then y j else 0) := by
          intro j; rw [hfix j (Nat.zero_le _)]; unfold stdBasisVec
          by_cases haj : a = j <;> simp [haj]
        simp_rw [hp]; simp
      refine ⟨⟨matId (n + 2), fun y => by rw [matVecMul_id, hid]⟩, fun f hf => ?_⟩
      exact (sphereRiemannianIntegral n).eval_congr _ hf (fun p => by
        congr 1; ext a; exact congrFun (hid p.1) a)
  | succ k ih =>
      intro hk M hM hfix
      rcases k with _ | k'
      · have hcol0_rest : ∀ a : Fin (n + 2), 1 ≤ a.1 → M a 0 = 0 := by
          intro a ha1
          have hdot := isOrthogonalMatrix_vecDot hM (stdBasisVec 0) (stdBasisVec a)
          have hr : vecDot (stdBasisVec (0 : Fin (n + 2))) (stdBasisVec a) = 0 := by
            unfold vecDot stdBasisVec
            refine Finset.sum_eq_zero (fun j _ => ?_)
            by_cases hj0 : j = 0
            · subst hj0
              have h0a : (0 : Fin (n + 2)) ≠ a := by
                intro h; have := congrArg Fin.val h
                change 0 = a.1 at this; omega
              simp [h0a]
            · simp [hj0]
          have hl : vecDot (matVecMul M (stdBasisVec 0)) (matVecMul M (stdBasisVec a)) = M a 0 := by
            unfold vecDot
            have hp : ∀ j : Fin (n + 2),
                matVecMul M (stdBasisVec 0) j * matVecMul M (stdBasisVec a) j =
                  M j 0 * stdBasisVec a j := by
              intro j; rw [matVecMul_stdBasis, matVecMul_stdBasis, hfix a ha1 j]
            simp_rw [hp]; exact sum_stdBasisVec_mul (fun j => M j 0) a
          linarith
        have hM00_sq : (M 0 0) ^ 2 = 1 := by
          have hn0 := hM (stdBasisVec 0)
          have hr : vecNormSq (stdBasisVec (0 : Fin (n + 2))) = 1 := by
            unfold vecNormSq stdBasisVec
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 2)))]
            have ho : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 2)),
                (if j = 0 then (1 : ℝ) else 0) ^ 2 = 0 :=
              Finset.sum_eq_zero (fun j hj => by simp [Finset.ne_of_mem_erase hj])
            rw [ho, add_zero]; simp
          have hl : vecNormSq (matVecMul M (stdBasisVec 0)) = (M 0 0) ^ 2 := by
            unfold vecNormSq
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 2)))]
            have ho : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 2)),
                (matVecMul M (stdBasisVec 0) j) ^ 2 = 0 :=
              Finset.sum_eq_zero (fun j hj => by
                rw [matVecMul_stdBasis]
                have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj))
                rw [hcol0_rest j hj1]; ring)
            rw [ho, add_zero, matVecMul_stdBasis]
          linarith
        rcases sq_eq_one_iff.mp hM00_sq with hpos | hneg
        · refine ih (Nat.le_of_succ_le hk) M hM (fun r _ a => ?_)
          by_cases hr0 : r = 0
          · subst hr0
            by_cases ha0 : a = 0
            · subst ha0; simp [stdBasisVec, hpos]
            · have ha1 : 1 ≤ a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
              simp [stdBasisVec, ha0, hcol0_rest a ha1]
          · have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr0)
            exact hfix r hr1 a
        · let M' : Fin (n + 2) → Fin (n + 2) → ℝ := matMul (flip0Mat (n + 2)) M
          have hM'_orth : IsOrthogonalMatrix M' := fun y => by
            rw [matVecMul_mul]; exact (isOrthogonalMatrix_flip0Mat (n + 2) _).trans (hM y)
          have hM'_id : ∀ r : Fin (n + 2), 0 ≤ r.1 → ∀ a : Fin (n + 2), M' a r = stdBasisVec r a := by
            intro r _ a
            rw [← matVecMul_stdBasis M' r a]
            dsimp [M']
            rw [matVecMul_mul, matVecMul_flip0Mat, matVecMul_stdBasis]
            by_cases hr0 : r = 0
            · subst hr0
              by_cases ha0 : a = 0
              · subst ha0
                simp [stdBasisVec, hneg]
              · have ha1 : 1 ≤ a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
                have ha0v : a.1 ≠ 0 := by omega
                rw [hcol0_rest a ha1]
                simp [stdBasisVec, ha0, ha0v]
            · have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr0)
              rw [hfix r hr1]
              by_cases ha0 : a = 0
              · subst ha0
                simp [stdBasisVec, Ne.symm hr0]
              · have ha0v : a.1 ≠ 0 := Fin.val_ne_of_ne ha0
                simp [ha0v, stdBasisVec]
          have hflip_sq : ∀ y : Fin (n + 2) → ℝ,
              matVecMul (flip0Mat (n + 2)) (matVecMul M' y) = matVecMul M y := by
            intro y; funext a
            rw [matVecMul_flip0Mat]; dsimp [M']
            rw [matVecMul_mul, matVecMul_flip0Mat]
            by_cases ha0 : a.1 = 0 <;> simp [ha0]
          obtain ⟨⟨M'inv, hM'_right⟩, hM'_int⟩ := ih (Nat.zero_le _) M' hM'_orth hM'_id
          refine ⟨⟨matMul M'inv (flip0Mat (n + 2)), fun y => ?_⟩, fun f hf => ?_⟩
          · rw [matVecMul_mul, ← hflip_sq, hM'_right]
            funext a; rw [matVecMul_flip0Mat, matVecMul_flip0Mat]
            by_cases ha0 : a.1 = 0 <;> simp [ha0]
          · let f_fl : UnitSphere (n + 1) → ℝ := fun p =>
              f ⟨matVecMul (flip0Mat (n + 2)) p.1,
                (isOrthogonalMatrix_flip0Mat (n + 2) p.1).trans p.2⟩
            have hf_fl : Continuous f_fl := hf.comp (Continuous.subtype_mk
              ((continuous_matVecMul (flip0Mat (n + 2))).comp (continuous_unitSphere_val (n + 1))) _)
            have hcongr :
                (sphereRiemannianIntegral n).eval
                  (fun p => f ⟨matVecMul M p.1, (hM p.1).trans p.2⟩)
                  (hf.comp (Continuous.subtype_mk
                    ((continuous_matVecMul M).comp (continuous_unitSphere_val (n + 1))) _)) =
                (sphereRiemannianIntegral n).eval
                  (fun p => f_fl ⟨matVecMul M' p.1, (hM'_orth p.1).trans p.2⟩)
                  (hf_fl.comp (Continuous.subtype_mk
                    ((continuous_matVecMul M').comp (continuous_unitSphere_val (n + 1))) _)) :=
              (sphereRiemannianIntegral n).eval_congr _ _ (fun p => by
                dsimp [f_fl]; congr 1; ext a; exact (congrFun (hflip_sq p.1) a).symm)
            rw [hcongr, hM'_int f_fl hf_fl]
            exact sphereRiemannianIntegral_flip0_inv n f hf
      · let r₀ : Fin (n + 2) := ⟨k' + 1, hk⟩
        let idx0 : Fin (n + 2) := 0
        have h0r : idx0 ≠ r₀ := by
          intro h; have := congrArg Fin.val h; dsimp [idx0, r₀] at this; omega
        let v : Fin (n + 2) → ℝ := fun a => M a r₀
        have hv_above : ∀ s : Fin (n + 2), k' + 1 < s.1 → v s = 0 := by
          intro s hs
          have hdot := isOrthogonalMatrix_vecDot hM (stdBasisVec r₀) (stdBasisVec s)
          have hr : vecDot (stdBasisVec r₀) (stdBasisVec s) = 0 := by
            unfold vecDot stdBasisVec
            refine Finset.sum_eq_zero (fun j _ => ?_)
            by_cases hjr : j = r₀
            · subst hjr
              have : r₀ ≠ s := by intro h; have := congrArg Fin.val h; dsimp [r₀] at this; omega
              simp [this]
            · simp [hjr]
          have hl : vecDot (matVecMul M (stdBasisVec r₀)) (matVecMul M (stdBasisVec s)) = v s := by
            unfold vecDot
            have hp : ∀ j : Fin (n + 2),
                matVecMul M (stdBasisVec r₀) j * matVecMul M (stdBasisVec s) j =
                  v j * stdBasisVec s j := by
              intro j; rw [matVecMul_stdBasis, matVecMul_stdBasis, hfix s hs j]
            simp_rw [hp]; exact sum_stdBasisVec_mul v s
          linarith
        obtain ⟨G, Ginv, hGi_orth, hG_orth, hG_left, hG_fix_col, hG_fix_val, hG_zero, hGi_inv⟩ :=
          exists_givens_elim_prefix n (k' + 1) hk v
        let w := matVecMul G v
        have hw_other : ∀ j : Fin (n + 2), j ≠ idx0 → w j = 0 := by
          intro j hj0
          have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
          by_cases hle : j.1 ≤ k' + 1
          · exact hG_zero j hj1 hle
          · have hgt : k' + 1 < j.1 := by omega
            exact (hG_fix_val j hgt).trans (hv_above j hgt)
        have hw0_sq : (w idx0) ^ 2 = 1 := by
          have hnorm : vecNormSq w = 1 := by
            dsimp [w]; rw [hG_orth v]
            have : v = matVecMul M (stdBasisVec r₀) := by
              funext j; exact (matVecMul_stdBasis M r₀ j).symm
            rw [this, hM (stdBasisVec r₀)]
            unfold vecNormSq stdBasisVec
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
            have ho : ∑ j ∈ Finset.univ.erase r₀, (if j = r₀ then (1 : ℝ) else 0) ^ 2 = 0 :=
              Finset.sum_eq_zero (fun j hj => by simp [Finset.ne_of_mem_erase hj])
            rw [ho, add_zero]; simp
          have hl : vecNormSq w = (w idx0) ^ 2 := by
            unfold vecNormSq
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)]
            have ho : ∑ j ∈ Finset.univ.erase idx0, (w j) ^ 2 = 0 :=
              Finset.sum_eq_zero (fun j hj => by rw [hw_other j (Finset.ne_of_mem_erase hj)]; ring)
            rw [ho, add_zero]
          linarith
        let φ_rot : ℝ := if w idx0 = 1 then Real.pi / 2 else -(Real.pi / 2)
        let R_fin := givensMat idx0 r₀ φ_rot
        let R_fin_inv := givensMat idx0 r₀ (-φ_rot)
        let H := matMul R_fin G
        let Hinv := matMul Ginv R_fin_inv
        let M' := matMul H M
        have hR_orth : IsOrthogonalMatrix R_fin := isOrthogonalMatrix_givensMat h0r φ_rot
        have hRi_orth : IsOrthogonalMatrix R_fin_inv := isOrthogonalMatrix_givensMat h0r (-φ_rot)
        have hH_orth : IsOrthogonalMatrix H := fun y => by
          rw [matVecMul_mul]; exact (hR_orth _).trans (hG_orth y)
        have hHi_orth : IsOrthogonalMatrix Hinv := fun y => by
          rw [matVecMul_mul]; exact (hGi_orth _).trans (hRi_orth y)
        have hH_left : ∀ y : Fin (n + 2) → ℝ, matVecMul Hinv (matVecMul H y) = y := fun y => by
          dsimp [Hinv, H, R_fin_inv, R_fin]
          rw [matVecMul_mul, matVecMul_mul, matVecMul_givensMat_neg h0r φ_rot (matVecMul G y),
            hG_left y]
        have hM'_orth : IsOrthogonalMatrix M' := fun y => by
          rw [matVecMul_mul]; exact (hH_orth _).trans (hM y)
        have hM'_fix : ∀ r : Fin (n + 2), k' + 1 ≤ r.1 → ∀ a : Fin (n + 2), M' a r = stdBasisVec r a := by
          intro r hr a
          by_cases hreq : r = r₀
          · subst hreq
            rw [← matVecMul_stdBasis M' r₀ a]
            dsimp [M', H]
            rw [matVecMul_mul, matVecMul_mul]
            have hMr : matVecMul M (stdBasisVec r₀) = v := by funext j; exact matVecMul_stdBasis M r₀ j
            rw [hMr]; change matVecMul R_fin w a = stdBasisVec r₀ a
            rw [matVecMul_givensMat h0r φ_rot w a, hw_other r₀ h0r.symm]
            rcases sq_eq_one_iff.mp hw0_sq with hw1 | hwm1
            · have hφ : φ_rot = Real.pi / 2 := by simp [φ_rot, hw1]
              rw [hφ, hw1]
              by_cases ha0 : a = idx0
              · subst ha0; simp [stdBasisVec, h0r]
              · by_cases har : a = r₀
                · subst har; simp [ha0, stdBasisVec]
                · simp [ha0, har, hw_other a ha0, stdBasisVec]
            · have hne1 : w idx0 ≠ 1 := by linarith
              have hφ : φ_rot = -(Real.pi / 2) := by simp [φ_rot, hne1]
              rw [hφ, hwm1]
              by_cases ha0 : a = idx0
              · subst ha0; simp [stdBasisVec, h0r]
              · by_cases har : a = r₀
                · subst har; simp [ha0, stdBasisVec]
                · simp [ha0, har, hw_other a ha0, stdBasisVec]
          · have hgt : k' + 1 < r.1 := by
              have : r.1 ≠ k' + 1 := fun h => hreq (Fin.ext h)
              omega
            have hr0 : idx0 ≠ r := by
              intro h; have := congrArg Fin.val h; dsimp [idx0] at this; omega
            have hrr : r₀ ≠ r := Ne.symm hreq
            rw [← matVecMul_stdBasis M' r a]
            dsimp [M', H]
            rw [matVecMul_mul, matVecMul_mul]
            have hMr : matVecMul M (stdBasisVec r) = stdBasisVec r := by
              funext j; rw [matVecMul_stdBasis]; exact hfix r (by omega) j
            have hGr : matVecMul G (stdBasisVec r) = stdBasisVec r := by
              funext j; rw [matVecMul_stdBasis]; exact hG_fix_col r hgt j
            rw [hMr, hGr, matVecMul_givensMat h0r φ_rot]
            by_cases ha0 : a = idx0
            · subst ha0; simp [stdBasisVec, hr0, hrr]
            · by_cases har : a = r₀
              · subst har; simp [ha0, stdBasisVec, hr0, hrr]
              · simp [ha0, har]
        obtain ⟨⟨M'inv, hM'_right⟩, hM'_int⟩ := ih (Nat.le_of_succ_le hk) M' hM'_orth hM'_fix
        have hHi_M' : ∀ y : Fin (n + 2) → ℝ, matVecMul Hinv (matVecMul M' y) = matVecMul M y := by
          intro y
          have h1 : matVecMul M' y = matVecMul H (matVecMul M y) := matVecMul_mul H M y
          rw [h1]
          exact hH_left (matVecMul M y)
        refine ⟨⟨matMul M'inv H, fun y => ?_⟩, fun f hf => ?_⟩
        · rw [matVecMul_mul, ← hHi_M', hM'_right, hH_left]
        · let f_hi : UnitSphere (n + 1) → ℝ := fun p =>
            f ⟨matVecMul Hinv p.1, (hHi_orth p.1).trans p.2⟩
          have hf_hi : Continuous f_hi := hf.comp (Continuous.subtype_mk
            ((continuous_matVecMul Hinv).comp (continuous_unitSphere_val (n + 1))) _)
          have hcongr :
              (sphereRiemannianIntegral n).eval
                (fun p => f ⟨matVecMul M p.1, (hM p.1).trans p.2⟩)
                (hf.comp (Continuous.subtype_mk
                  ((continuous_matVecMul M).comp (continuous_unitSphere_val (n + 1))) _)) =
              (sphereRiemannianIntegral n).eval
                (fun p => f_hi ⟨matVecMul M' p.1, (hM'_orth p.1).trans p.2⟩)
                (hf_hi.comp (Continuous.subtype_mk
                  ((continuous_matVecMul M').comp (continuous_unitSphere_val (n + 1))) _)) :=
            (sphereRiemannianIntegral n).eval_congr _ _ (fun p => by
              dsimp [f_hi]; congr 1; ext a; exact (congrFun (hHi_M' p.1) a).symm)
          rw [hcongr, hM'_int f_hi hf_hi]
          let f_gi : UnitSphere (n + 1) → ℝ := fun p =>
            f ⟨matVecMul Ginv p.1, (hGi_orth p.1).trans p.2⟩
          have hf_gi : Continuous f_gi := hf.comp (Continuous.subtype_mk
            ((continuous_matVecMul Ginv).comp (continuous_unitSphere_val (n + 1))) _)
          have hc2 :
              (sphereRiemannianIntegral n).eval f_hi hf_hi =
              (sphereRiemannianIntegral n).eval
                (fun p => f_gi ⟨matVecMul R_fin_inv p.1, (hRi_orth p.1).trans p.2⟩)
                (hf_gi.comp (Continuous.subtype_mk
                  ((continuous_matVecMul R_fin_inv).comp (continuous_unitSphere_val (n + 1))) _)) :=
            (sphereRiemannianIntegral n).eval_congr _ _ (fun p => by
              dsimp [f_hi, f_gi, Hinv]; congr 1; ext a
              exact congrFun (matVecMul_mul Ginv R_fin_inv p.1) a)
          rw [hc2, sphereRiemannianIntegral_givens_inv n h0r (-φ_rot) f_gi hf_gi]
          exact hGi_inv f hf

theorem sphereRiemannianIntegral_orthogonal_inv (n : ℕ)
    {Q : Fin (n + 2) → Fin (n + 2) → ℝ} (hQ : IsOrthogonalMatrix Q)
    (g : UnitSphere (n + 1) → ℝ) (hg : Continuous g) :
    (sphereRiemannianIntegral n).eval
      (fun p => g ⟨matVecMul Q p.1, (hQ p.1).trans p.2⟩)
      (hg.comp (Continuous.subtype_mk
        ((continuous_matVecMul Q).comp (continuous_unitSphere_val (n + 1))) _)) =
    (sphereRiemannianIntegral n).eval g hg :=
  (sphereRiemannianIntegral_orthogonal_inv_and_right_inv n hQ).2 g hg

lemma isOrthogonalMatrix_transpose_right_inv {d : ℕ} {Q : Fin d → Fin d → ℝ}
    (hQ : IsOrthogonalMatrix Q) (y : Fin d → ℝ) :
    matVecMul Q (matVecMul (matTranspose Q) y) = y := by
  rcases d with _ | d₁
  · funext i; exact Fin.elim0 i
  · rcases d₁ with _ | n
    · funext i; fin_cases i
      have h1 := hQ (fun _ => 1)
      unfold vecNormSq matVecMul at h1; simp at h1
      unfold matVecMul matTranspose; simp
      rcases h1 with hpos | hneg
      · rw [hpos]; ring
      · rw [hneg]; ring
    · exact (sphereRiemannianIntegral_orthogonal_inv_and_right_inv n hQ).1 y

lemma isOrthogonalMatrix_transpose {d : ℕ} {Q : Fin d → Fin d → ℝ}
    (hQ : IsOrthogonalMatrix Q) : IsOrthogonalMatrix (matTranspose Q) := by
  intro y
  have hr := isOrthogonalMatrix_transpose_right_inv hQ y
  have h1 := hQ (matVecMul (matTranspose Q) y)
  rw [hr] at h1
  exact h1.symm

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

/-- Set of Rayleigh quotients `(∫_S |∇_S u|² dσ_S) / (∫_S u² dσ_S)` over `C¹` trial functions `u`
on `regularOpenSet S.Phi` orthogonal to both constants `1` and all ambient coordinate restrictions
`V_X = span {x_0, ..., x_{m+1}}`, with `0 < ∫_S u² dσ_S`. -/
def secondDistinctRayleighQuotientSet {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) : Set ℝ :=
  {q : ℝ | ∃ (u : (Fin (m + 2) → ℝ) → ℝ) (du : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ)
    (huCont : ContinuousOn u (regularOpenSet S.Phi))
    (hdu : HasContPartialsOn (regularOpenSet S.Phi) u du),
    (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => u p.1)
      (continuous_on_carrier_of_regularOpenSet S huCont) = 0 ∧
    (∀ i : Fin (m + 2),
      (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => p.1 i * u p.1)
        (pcont_mul ((continuous_apply i).comp continuous_subtype_val)
          (continuous_on_carrier_of_regularOpenSet S huCont)) = 0) ∧
    0 < (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => (u p.1) ^ 2)
      (pcont_sq (continuous_on_carrier_of_regularOpenSet S huCont)) ∧
    q = (minimalSurfaceRiemannianIntegral S).eval
          (fun p : S.carrier =>
            vecNormSq (fun i => ∑ j : Fin (m + 2),
              tangentialProjectorEntry S.Phi p.1 i j * du p.1 j))
          (continuous_tangentialGradNormSq_on_carrier S hdu) /
        (minimalSurfaceRiemannianIntegral S).eval (fun p : S.carrier => (u p.1) ^ 2)
          (pcont_sq (continuous_on_carrier_of_regularOpenSet S huCont))}

/-- **Variational Next Distinct Eigenvalue `λ_next(S)` Above the Coordinate Space `1 ⊕ V_X`**. -/
noncomputable def secondDistinctEigenvalue {m : ℕ} (S : EmbeddedMinimalSphereHypersurface m) : ℝ :=
  sInf (secondDistinctRayleighQuotientSet S)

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

end TruthMines.YauMinimalHypersurfaceEigenvalue
