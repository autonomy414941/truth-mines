module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue
public import TruthMines.DegenerateErgoregionKillingExtension.GeodesicCompleteness4

/-!
# Spatial Quotient Topology, Lorentzian Null-Orthogonal Geometry, and Ergosurface Nondegeneracy

Shared four-dimensional pure-vacuum (`Ric(g) = 0`) and stationary quotient (`Vec3 = Fin 3 → ℝ`)
infrastructure used across both `CollarNullConvexity.lean` and `ErgoregionContinuation.lean`:

1. **Spatial Quotient Calculus, Connectedness, and Shell Compactness**:
   Openness, connectedness, and path-connectedness of `unitSphere3`, `exteriorBall3 R`, `S.Ω₃`,
   and `S.Q`, together with compactness of `{q ∈ S.Q | g(T, T)(0, q) ≥ 0} \ (U ∩ S.Q)` for every
   open horizon neighborhood `U ⊇ S.horizonSection3`.
2. **Lorentzian Null-Orthogonal Cauchy–Schwarz & Adapted Null Tetrad**:
   On any Lorentzian `4 × 4` inner-product space `(ℝ⁴, M)` and any nonzero null vector `k`,
   every `M`-orthogonal vector `w` satisfies `M(w, w) ≥ 0` with `M(w, w) = 0 ↔ ∃ c, w = c • k`,
   and `k` extends to an explicit null-orthonormal frame `(k, L, E₁, E₂)`.
3. **Stationarity, Ergosurface Gradient Nondegeneracy under `NT`, and Strict `T`-Null Convexity**:
   Time-independence of `S.g` on `stationaryCylinder4 S.Ω₃`, strict positivity
   `|d[g(T, T)]|_g² > 0` on `S.ergosurface` via stationary-orbit affine null reparametrization
   against `S.orthogonal_nontrapping`, and strict `T`-null convexity of `-g(T, T)` on
   `S.ergosurface` (Radu `arXiv:2609.23872v3`, Lemma 2.2 & eq. `(2.52)`).
4. **Kostant Killing Curvature Identity, Ernst Twist 1-Form, Global Twist Potential `ψ`, and
   Axis-Evaluated Papapetrou–Carter Circularity**:
   Vanishing curl `∂_u ω^X_v = ∂_v ω^X_u` for every Killing field `X` on a 4D pure-vacuum domain,
   axis-evaluated Papapetrou–Carter circularity (`Lemma 3.1`), global `C^∞` Poincaré integration of
   `ψ` on `exteriorBall3 S.r_in` and `S.Ω₃`, and absence of local maxima of `ψ` on the spatial
   ergosurface `{q ∈ S.Q | g(T, T)(0, q) = 0}`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Spatial `Vec3` calculus, local constancy, and exterior topology of `S` -/

/-- Standard `i`-th coordinate basis vector `e_i` in `ℝ³`. -/
def basisVec3 (i : Fin 3) : Vec3 :=
  fun j => if j = i then 1 else 0

/-- Continuous linear projection `q ↦ q i` on `Vec3 = Fin 3 → ℝ`. -/
def coordCLM3 (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

/-- Coordinate partial derivative `∂_i f(q)` on `ℝ³` via `fderiv`. -/
def pderiv3 (i : Fin 3) (f : Vec3 → ℝ) (q : Vec3) : ℝ :=
  fderiv ℝ f q (basisVec3 i)

@[simp] lemma basisVec3_apply (i j : Fin 3) :
    basisVec3 i j = if j = i then (1 : ℝ) else 0 := rfl

@[simp] lemma coordCLM3_apply (i : Fin 3) (q : Vec3) :
    coordCLM3 i q = q i := rfl

lemma vec3_eq_sum_basisVec3 (q : Vec3) :
    q = ∑ i : Fin 3, (q i) • basisVec3 i := by
  ext j
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec3_apply]
  fin_cases j <;> simp

lemma fderiv_apply_eq_sum_pderiv3 (f : Vec3 → ℝ) (q v : Vec3) :
    fderiv ℝ f q v = ∑ i : Fin 3, v i * pderiv3 i f q := by
  conv_lhs => rw [vec3_eq_sum_basisVec3 v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- Upgrading pointwise `HasFDerivAt` with a `C^∞` derivative on an open set `U` to
`ContDiffOn ℝ (⊤ : ℕ∞)`. -/
lemma contDiffOn_top_of_hasFDerivAt_on_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E → E →L[ℝ] ℝ} {U : Set E}
    (hU : IsOpen U)
    (hf : ∀ x ∈ U, HasFDerivAt f (L x) x)
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U) :
    ContDiffOn ℝ (⊤ : ℕ∞) f U := by
  rw [contDiffOn_infty]
  intro n x hx
  have hsucc : ContDiffAt ℝ (n + 1) f x :=
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨L, ⟨U, hU.mem_nhds hx, hf⟩,
        (hL.contDiffAt (hU.mem_nhds hx)).of_le (by simp)⟩
  exact (hsucc.of_le (by exact_mod_cast Nat.le_succ n)).contDiffWithinAt

/-- A differentiable scalar function on an open preconnected set with everywhere vanishing Fréchet
derivative is constant. -/
lemma eq_on_isPreconnected_of_hasFDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hf : ∀ x ∈ U, HasFDerivAt f (0 : E →L[ℝ] ℝ) x)
    {x₀ y₀ : E} (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ U) :
    f y₀ = f x₀ := by
  let A : Set E := {z ∈ U | f z = f x₀}
  let B : Set E := {z ∈ U | f z ≠ f x₀}
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open z hz.1
    refine ⟨r, hr_pos, fun w hw => ⟨hr_sub hw, ?_⟩⟩
    have hball_diff : DifferentiableOn ℝ f (Metric.ball z r) :=
      fun u hu => (hf u (hr_sub hu)).differentiableAt.differentiableWithinAt
    have hball_zero : ∀ u ∈ Metric.ball z r, fderivWithin ℝ f (Metric.ball z r) u = 0 := by
      intro u hu
      rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hu)
        (hf u (hr_sub hu)).differentiableAt]
      exact (hf u (hr_sub hu)).fderiv
    have hconst :=
      (convex_ball z r).is_const_of_fderivWithin_eq_zero hball_diff hball_zero
        hw (Metric.mem_ball_self hr_pos)
    exact hconst.trans hz.2
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro z hz
    have hcont : ContinuousAt f z := (hf z hz.1).continuousAt
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_open z hz.1
    obtain ⟨r₂, hr₂_pos, hr₂_ne⟩ :=
      Metric.eventually_nhds_iff.mp (hcont.eventually_ne hz.2)
    refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun w hw => ?_⟩
    have hw1 : w ∈ Metric.ball z r₁ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))
    have hw2 : dist w z < r₂ :=
      lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)
    exact ⟨hr₁_sub hw1, hr₂_ne hw2⟩
  have hU_sub : U ⊆ A ∪ B := by
    intro z hz
    by_cases h : f z = f x₀
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hUA : (U ∩ A).Nonempty := ⟨x₀, hx₀, hx₀, rfl⟩
  have hdisj : ¬ (U ∩ (A ∩ B)).Nonempty := by
    rintro ⟨z, -, ⟨-, h1⟩, ⟨-, h2⟩⟩
    exact h2 h1
  by_contra hne
  have hUB : (U ∩ B).Nonempty := ⟨y₀, hy₀, hy₀, hne⟩
  exact hdisj (hU_conn A B hA_open hB_open hU_sub hUA hUB)

lemma continuous_spatialProj4 : Continuous spatialProj4 :=
  continuous_pi fun i => continuous_apply i.succ

lemma contDiff_spatialProj4 : ContDiff ℝ (⊤ : ℕ∞) spatialProj4 :=
  contDiff_pi.mpr fun i => contDiff_coord4 i.succ

lemma continuous_spacetimePoint4 :
    Continuous (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) := by
  refine continuous_pi fun μ => ?_
  refine Fin.cases ?_ ?_ μ
  · exact continuous_fst
  · intro i
    exact (continuous_apply i).comp continuous_snd

lemma contDiff_spacetimePoint4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) := by
  refine contDiff_pi.mpr fun μ => ?_
  refine Fin.cases ?_ ?_ μ
  · exact contDiff_fst
  · intro i
    exact (coordCLM3 i).contDiff.comp contDiff_snd

@[simp] lemma spatialProj4_spacetimePoint4 (t : ℝ) (q : Vec3) :
    spatialProj4 (spacetimePoint4 t q) = q := by
  ext i; rfl

@[simp] lemma spacetimePoint4_zero_coord (t : ℝ) (q : Vec3) :
    spacetimePoint4 t q 0 = t := rfl

@[simp] lemma spacetimePoint4_succ_coord (t : ℝ) (q : Vec3) (i : Fin 3) :
    spacetimePoint4 t q i.succ = q i := rfl

@[simp] lemma spacetimePoint4_eta (x : Vec4) :
    spacetimePoint4 (x 0) (spatialProj4 x) = x := by
  ext μ
  refine Fin.cases rfl (fun _ => rfl) μ

@[simp] lemma mem_stationaryCylinder4_spacetimePoint4 (W : Set Vec3) (t : ℝ) (q : Vec3) :
    spacetimePoint4 t q ∈ stationaryCylinder4 W ↔ q ∈ W := by
  simp [stationaryCylinder4]

lemma isOpen_stationaryCylinder4 {W : Set Vec3} (hW : IsOpen W) :
    IsOpen (stationaryCylinder4 W) :=
  hW.preimage continuous_spatialProj4

lemma isOpen_of_isOpen_stationaryCylinder4 {W : Set Vec3}
    (h : IsOpen (stationaryCylinder4 W)) : IsOpen W := by
  have hc : Continuous (fun q : Vec3 => spacetimePoint4 0 q) :=
    continuous_spacetimePoint4.comp (continuous_const.prodMk continuous_id)
  simpa [stationaryCylinder4] using h.preimage hc

lemma isConnected_stationaryCylinder4 {W : Set Vec3} (hW : IsConnected W) :
    IsConnected (stationaryCylinder4 W) := by
  have heq : stationaryCylinder4 W =
      (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) '' ((Set.univ : Set ℝ) ×ˢ W) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x 0, spatialProj4 x), ⟨ trivial, hx ⟩, spacetimePoint4_eta x⟩
    · rintro ⟨⟨t, q⟩, ⟨-, hq⟩, rfl⟩
      simpa [stationaryCylinder4] using hq
  rw [heq]
  exact (isConnected_univ.prod hW).image _ continuous_spacetimePoint4.continuousOn

lemma contDiff_euclidNormSq3 : ContDiff ℝ (⊤ : ℕ∞) euclidNormSq3 := by
  unfold euclidNormSq3
  exact ContDiff.sum fun i _ => ((coordCLM3 i).contDiff).pow 2

lemma continuous_euclidNormSq3 : Continuous euclidNormSq3 :=
  contDiff_euclidNormSq3.continuous

lemma euclidNormSq3_nonneg (q : Vec3) : 0 ≤ euclidNormSq3 q :=
  Finset.sum_nonneg fun i _ => sq_nonneg (q i)

lemma euclidNormSq3_eq_zero_iff (q : Vec3) :
    euclidNormSq3 q = 0 ↔ q = 0 := by
  constructor
  · intro h
    ext i
    have h0 : (q i) ^ 2 ≤ euclidNormSq3 q := by
      unfold euclidNormSq3
      exact Finset.single_le_sum (fun j _ => sq_nonneg (q j)) (Finset.mem_univ i)
    rw [h] at h0
    exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
  · rintro rfl
    simp [euclidNormSq3]

lemma euclidNormSq3_smul (c : ℝ) (q : Vec3) :
    euclidNormSq3 (c • q) = c ^ 2 * euclidNormSq3 q := by
  unfold euclidNormSq3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.smul_apply, mul_pow]

lemma euclidNorm3_nonneg (q : Vec3) : 0 ≤ euclidNorm3 q :=
  Real.sqrt_nonneg _

lemma sq_euclidNorm3 (q : Vec3) : (euclidNorm3 q) ^ 2 = euclidNormSq3 q :=
  Real.sq_sqrt (euclidNormSq3_nonneg q)

lemma euclidNorm3_pos_iff {q : Vec3} : 0 < euclidNorm3 q ↔ q ≠ 0 := by
  unfold euclidNorm3
  rw [Real.sqrt_pos]
  constructor
  · intro h h0
    rw [h0] at h
    norm_num [euclidNormSq3] at h
  · intro hne
    exact lt_of_le_of_ne (euclidNormSq3_nonneg q)
      (Ne.symm ((euclidNormSq3_eq_zero_iff q).not.mpr hne))

lemma isOpen_exteriorBall3 (R : ℝ) : IsOpen (exteriorBall3 R) :=
  isOpen_lt continuous_const continuous_euclidNormSq3

lemma exteriorBall3_mono {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hle : R₁ ≤ R₂) :
    exteriorBall3 R₂ ⊆ exteriorBall3 R₁ := by
  intro u hu
  unfold exteriorBall3 at hu ⊢
  have hsq : R₁ ^ 2 ≤ R₂ ^ 2 := sq_le_sq' (by linarith) hle
  exact lt_of_le_of_lt hsq hu

lemma isCompact_closedShell3 (r₁ r₂ : ℝ) :
    IsCompact {u : Vec3 | r₁ ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ r₂ ^ 2} := by
  have hclosed : IsClosed {u : Vec3 | r₁ ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ r₂ ^ 2} :=
    (isClosed_le continuous_const continuous_euclidNormSq3).inter
      (isClosed_le continuous_euclidNormSq3 continuous_const)
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨|r₂|, fun u hu => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg r₂)]
  intro i
  have hi : (u i) ^ 2 ≤ |r₂| ^ 2 := by
    rw [sq_abs]
    exact le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)) hu.2
  simpa [Real.norm_eq_abs] using abs_le.mpr (abs_le_of_sq_le_sq' hi (abs_nonneg r₂))

private def mkPathFromReal {X : Type*} [TopologicalSpace X]
    (γ : ℝ → X) (hcont : ContinuousOn γ (Set.Icc 0 1)) :
    Path (γ 0) (γ 1) where
  toContinuousMap :=
    ⟨fun t : unitInterval => γ t.1, hcont.comp_continuous continuous_subtype_val (fun t : unitInterval => t.2)⟩
  source' := rfl
  target' := rfl

private lemma joinedIn_of_continuousOn {X : Type*} [TopologicalSpace X]
    {A : Set X} {x y : X} (γ : ℝ → X)
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A) :
    JoinedIn A x y := by
  subst h0; subst h1
  exact ⟨mkPathFromReal γ hcont, fun t => hmem t.1 t.2⟩

private lemma isPathConnected_image_of_continuousOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {f : X → Y} (hs : IsPathConnected s) (hf : ContinuousOn f s) :
    IsPathConnected (f '' s) := by
  rcases hs with ⟨x₀, hx₀, hjoin⟩
  refine ⟨f x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rcases hjoin hy with ⟨γ, hγ⟩
  refine joinedIn_of_continuousOn
    (fun t => f (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)))
    ?_ ?_ ?_ ?_
  · have hγ_cont : Continuous fun t : ℝ => (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t) : X) :=
      γ.continuous.comp continuous_projIcc
    exact hf.comp hγ_cont.continuousOn (fun t _ => hγ _)
  · simp
  · simp
  · intro t _
    exact ⟨γ (Set.projIcc (0 : ℝ) 1 zero_le_one t), hγ _, rfl⟩

lemma isCompact_unitSphere3 : IsCompact unitSphere3 := by
  have heq : unitSphere3 =
      {u : Vec3 | (1 : ℝ) ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ (1 : ℝ) ^ 2} := by
    ext u
    dsimp only [unitSphere3]; simp only [one_pow]
    exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  rw [heq]
  exact isCompact_closedShell3 1 1

/-- Non-antipodal chord normalization joins any two non-antipodal unit vectors on `S²`. -/
private lemma joinedIn_unitSphere3_of_add_ne_zero
    {u v : Vec3} (hu : u ∈ unitSphere3) (hv : v ∈ unitSphere3) (hsum : u + v ≠ 0) :
    JoinedIn unitSphere3 u v := by
  have hline_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • u + t • v ≠ 0 := by
    intro t ht hzero
    have hu1 : euclidNormSq3 u = 1 := hu
    have hv1 : euclidNormSq3 v = 1 := hv
    by_cases ht0 : t = 0
    · subst ht0; simp at hzero; rw [hzero] at hu1; norm_num [euclidNormSq3] at hu1
    by_cases ht1 : t = 1
    · subst ht1; simp at hzero; rw [hzero] at hv1; norm_num [euclidNormSq3] at hv1
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
    have hv_eq : v = -((1 - t) / t) • u := by
      ext i
      have hi := congr_fun hzero i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      field_simp [ht_ne]
      linarith
    have hnorm := hv1
    rw [hv_eq, euclidNormSq3_smul, hu1, mul_one] at hnorm
    have hrat_pos : 0 < (1 - t) / t := div_pos h1t_pos ht_pos
    have hrat_eq_one : (1 - t) / t = 1 := by
      nlinarith [hnorm, hrat_pos]
    rw [hrat_eq_one] at hv_eq
    apply hsum
    rw [hv_eq]
    ext i; simp
  let γ_raw : ℝ → Vec3 := fun t => (1 - t) • u + t • v
  let γ : ℝ → Vec3 := fun t => (euclidNorm3 (γ_raw t))⁻¹ • γ_raw t
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
    have hraw : Continuous γ_raw :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hnorm_cont : Continuous (fun t => euclidNorm3 (γ_raw t)) :=
      Real.continuous_sqrt.comp (continuous_euclidNormSq3.comp hraw)
    refine (ContinuousOn.inv₀ hnorm_cont.continuousOn ?_).smul hraw.continuousOn
    intro t ht
    exact ne_of_gt (euclidNorm3_pos_iff.mpr (hline_ne t ht))
  refine joinedIn_of_continuousOn γ hγ_cont ?_ ?_ ?_
  · have hu_norm : euclidNorm3 u = 1 := by
      unfold euclidNorm3; rw [hu, Real.sqrt_one]
    dsimp [γ, γ_raw]
    simp [hu_norm]
  · have hv_norm : euclidNorm3 v = 1 := by
      unfold euclidNorm3; rw [hv, Real.sqrt_one]
    dsimp [γ, γ_raw]
    simp [hv_norm]
  · intro t ht
    show euclidNormSq3 (γ t) = 1
    have hpos : 0 < euclidNorm3 (γ_raw t) := euclidNorm3_pos_iff.mpr (hline_ne t ht)
    dsimp [γ]
    rw [euclidNormSq3_smul, inv_pow, ← sq_euclidNorm3,
      inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hpos))]

lemma isPathConnected_unitSphere3 : IsPathConnected unitSphere3 := by
  refine ⟨mkVec3 1 0 0, by simp [unitSphere3, euclidNormSq3, mkVec3, Fin.sum_univ_three], ?_⟩
  intro v hv
  let e₀ : Vec3 := mkVec3 1 0 0
  have he₀ : e₀ ∈ unitSphere3 := by
    simp [e₀, unitSphere3, euclidNormSq3, mkVec3, Fin.sum_univ_three]
  by_cases hsum : e₀ + v ≠ 0
  · exact joinedIn_unitSphere3_of_add_ne_zero he₀ hv hsum
  · push Not at hsum
    let e₁ : Vec3 := mkVec3 0 1 0
    have he₁ : e₁ ∈ unitSphere3 := by
      simp [e₁, unitSphere3, euclidNormSq3, mkVec3, Fin.sum_univ_three]
    have h1 : e₀ + e₁ ≠ 0 := by
      intro h
      have := congr_fun h 0
      norm_num [e₀, e₁, mkVec3] at this
    have h2 : e₁ + v ≠ 0 := by
      intro h
      have hv_eq : v = -e₀ := eq_neg_iff_add_eq_zero.mpr (by rwa [add_comm])
      rw [hv_eq] at h
      have := congr_fun h 1
      norm_num [e₀, e₁, mkVec3] at this
    exact (joinedIn_unitSphere3_of_add_ne_zero he₀ he₁ h1).trans
      (joinedIn_unitSphere3_of_add_ne_zero he₁ hv h2)

lemma isPathConnected_exteriorBall3 {R : ℝ} (hR : 0 ≤ R) :
    IsPathConnected (exteriorBall3 R) := by
  let p₀ : Vec3 := (R + 1) • mkVec3 1 0 0
  have hp₀ : p₀ ∈ exteriorBall3 R := by
    show R ^ 2 < euclidNormSq3 p₀
    dsimp only [p₀]
    rw [euclidNormSq3_smul]
    have he : euclidNormSq3 (mkVec3 1 0 0) = 1 := by
      simp [euclidNormSq3, mkVec3, Fin.sum_univ_three]
    rw [he, mul_one]
    nlinarith
  refine ⟨p₀, hp₀, fun u hu => ?_⟩
  have hu_pos : 0 < euclidNorm3 u := by
    unfold euclidNorm3
    exact Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg R) hu)
  have hu_ne : euclidNorm3 u ≠ 0 := ne_of_gt hu_pos
  let u_hat : Vec3 := (euclidNorm3 u)⁻¹ • u
  have hu_hat_sphere : u_hat ∈ unitSphere3 := by
    show euclidNormSq3 u_hat = 1
    dsimp [u_hat]
    rw [euclidNormSq3_smul, inv_pow, ← sq_euclidNorm3, inv_mul_cancel₀ (pow_ne_zero 2 hu_ne)]
  have hj_sphere : JoinedIn unitSphere3 (mkVec3 1 0 0) u_hat :=
    isPathConnected_unitSphere3.joinedIn _
      (by simp [unitSphere3, euclidNormSq3, mkVec3, Fin.sum_univ_three]) u_hat hu_hat_sphere
  have hj_scaled : JoinedIn (exteriorBall3 R) p₀ ((R + 1) • u_hat) := by
    rcases hj_sphere with ⟨γs, hγs⟩
    let φs : ℝ → Vec3 := fun t => (R + 1) • (γs (Set.projIcc (0 : ℝ) 1 zero_le_one t) : Vec3)
    have hφs_cont : Continuous φs :=
      (continuous_const : Continuous fun _ : ℝ => R + 1).smul (γs.continuous.comp continuous_projIcc)
    refine joinedIn_of_continuousOn φs hφs_cont.continuousOn
      (by simp [φs, p₀])
      (by simp [φs]) ?_
    intro t _
    show R ^ 2 < euclidNormSq3 (φs t)
    dsimp only [φs]
    have ht1 : euclidNormSq3 (γs (Set.projIcc (0 : ℝ) 1 zero_le_one t)) = 1 := hγs _
    rw [euclidNormSq3_smul, ht1, mul_one]
    nlinarith
  have hj_rad : JoinedIn (exteriorBall3 R) ((R + 1) • u_hat) u := by
    let r_u := euclidNorm3 u
    have hru_gt : R < r_u := by
      have hsq : R ^ 2 < r_u ^ 2 := by rw [sq_euclidNorm3]; exact hu
      nlinarith
    let γr : ℝ → Vec3 := fun t => ((1 - t) * (R + 1) + t * r_u) • u_hat
    have hγr_cont : Continuous γr :=
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).smul continuous_const
    refine joinedIn_of_continuousOn γr hγr_cont.continuousOn (by simp [γr]) ?_ ?_
    · dsimp only [γr, r_u, u_hat]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hu_ne]
      ring
    · intro t ht
      show R ^ 2 < euclidNormSq3 (γr t)
      dsimp only [γr]
      rw [euclidNormSq3_smul, show euclidNormSq3 u_hat = 1 from hu_hat_sphere, mul_one]
      have hrad_gt : R < (1 - t) * (R + 1) + t * r_u := by
        have ht1 : 0 ≤ t := ht.1
        have ht2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hmul_pos : 0 ≤ t * (r_u - R) := mul_nonneg ht1 (le_of_lt (sub_pos.mpr hru_gt))
        rcases eq_or_lt_of_le ht1 with rfl | ht_pos
        · linarith
        · have hstrict : 0 < t * (r_u - R) := mul_pos ht_pos (sub_pos.mpr hru_gt)
          linarith
      nlinarith
  exact hj_scaled.trans hj_rad

/-- Straight-line segment in `S_off = {u ∈ exteriorBall3 R | u 0 ≠ 0 ∨ u 1 ≠ 0}` when one of the
horizontal coordinates has absolute value at least `R + 1` along the entire segment. -/
private lemma joinedIn_off_zAxis_line {R : ℝ} (hR : 0 ≤ R) (a b : Vec3)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      R + 1 ≤ |((1 - t) • a + t • b) 0| ∨ R + 1 ≤ |((1 - t) • a + t • b) 1|) :
    JoinedIn {u ∈ exteriorBall3 R | u 0 ≠ 0 ∨ u 1 ≠ 0} a b := by
  let γ : ℝ → Vec3 := fun t => (1 - t) • a + t • b
  have hcont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  refine joinedIn_of_continuousOn γ hcont.continuousOn (by simp [γ]) (by simp [γ]) ?_
  intro t ht
  have hR1 : 0 ≤ R + 1 := by linarith
  rcases hseg t ht with h0 | h1
  · have hsq0 : (R + 1) ^ 2 ≤ (γ t 0) ^ 2 := by
      have hsq_abs : (R + 1) ^ 2 ≤ |γ t 0| ^ 2 := by nlinarith [h0, hR1]
      simpa [sq_abs] using hsq_abs
    refine ⟨?_, Or.inl ?_⟩
    · show R ^ 2 < euclidNormSq3 (γ t)
      simp only [euclidNormSq3, Fin.sum_univ_three]
      nlinarith [sq_nonneg (γ t 1), sq_nonneg (γ t 2)]
    · intro hz; rw [hz] at hsq0; nlinarith [hR1]
  · have hsq1 : (R + 1) ^ 2 ≤ (γ t 1) ^ 2 := by
      have hsq_abs : (R + 1) ^ 2 ≤ |γ t 1| ^ 2 := by nlinarith [h1, hR1]
      simpa [sq_abs] using hsq_abs
    refine ⟨?_, Or.inr ?_⟩
    · show R ^ 2 < euclidNormSq3 (γ t)
      simp only [euclidNormSq3, Fin.sum_univ_three]
      nlinarith [sq_nonneg (γ t 0), sq_nonneg (γ t 2)]
    · intro hz; rw [hz] at hsq1; nlinarith [hR1]

/-- Path-connectedness of `{u ∈ exteriorBall3 R | u 0 ≠ 0 ∨ u 1 ≠ 0}` for `0 ≤ R`. -/
lemma isPathConnected_exteriorBall3_off_zAxis {R : ℝ} (hR : 0 ≤ R) :
    IsPathConnected {u ∈ exteriorBall3 R | u 0 ≠ 0 ∨ u 1 ≠ 0} := by
  let S_off : Set Vec3 := {u ∈ exteriorBall3 R | u 0 ≠ 0 ∨ u 1 ≠ 0}
  let p₀ : Vec3 := mkVec3 (R + 1) 0 0
  have hp₀ : p₀ ∈ S_off := by
    refine ⟨?_, Or.inl (by dsimp [p₀, mkVec3]; linarith)⟩
    show R ^ 2 < euclidNormSq3 p₀
    simp only [p₀, euclidNormSq3, mkVec3, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  refine ⟨p₀, hp₀, fun u hu => ?_⟩
  let M : ℝ := max |u 0| |u 1|
  have hM_pos : 0 < M := by
    rcases hu.2 with h0 | h1
    · exact lt_of_lt_of_le (abs_pos.mpr h0) (le_max_left _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr h1) (le_max_right _ _)
  let c : ℝ := 1 + (R + 1) / M
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let u₁ : Vec3 := c • u
  have hj1 : JoinedIn S_off u u₁ := by
    let γ1 : ℝ → Vec3 := fun t => (1 + t * ((R + 1) / M)) • u
    have hcont : Continuous γ1 :=
      (continuous_const.add (continuous_id.mul continuous_const)).smul continuous_const
    refine joinedIn_of_continuousOn γ1 hcont.continuousOn
      (by simp [γ1]) (by simp [γ1, u₁, c]) ?_
    intro t ht
    have hs_ge1 : 1 ≤ 1 + t * ((R + 1) / M) := by
      have : 0 ≤ t * ((R + 1) / M) :=
        mul_nonneg ht.1 (le_of_lt (div_pos (by linarith) hM_pos))
      linarith
    have hs_ne : 1 + t * ((R + 1) / M) ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · show R ^ 2 < euclidNormSq3 (γ1 t)
      dsimp [γ1]
      rw [euclidNormSq3_smul]
      have h1 : 1 ≤ (1 + t * ((R + 1) / M)) ^ 2 := by nlinarith
      have hu_gt : R ^ 2 < euclidNormSq3 u := hu.1
      nlinarith [hu_gt, euclidNormSq3_nonneg u, h1]
    · rcases hu.2 with h0 | h1
      · exact Or.inl (mul_ne_zero hs_ne h0)
      · exact Or.inr (mul_ne_zero hs_ne h1)
  have hu₁_box : R + 1 ≤ |u₁ 0| ∨ R + 1 ≤ |u₁ 1| := by
    have hcM : R + 1 ≤ c * M := by
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      have : c * M = M + (R + 1) := by dsimp [c]; field_simp [hM_ne]
      linarith
    rcases max_choice |u 0| |u 1| with hmax | hmax
    · left
      change R + 1 ≤ |c * u 0|
      rw [abs_mul, abs_of_pos hc_pos, ← hmax]
      exact hcM
    · right
      change R + 1 ≤ |c * u 1|
      rw [abs_mul, abs_of_pos hc_pos, ← hmax]
      exact hcM
  let u₂ : Vec3 := mkVec3 (u₁ 0) (u₁ 1) 0
  have hj2 : JoinedIn S_off u₁ u₂ := by
    refine joinedIn_off_zAxis_line hR u₁ u₂ fun t _ => ?_
    have h0_eq : ((1 - t) • u₁ + t • u₂) 0 = u₁ 0 := by
      dsimp [u₂, mkVec3]; ring
    have h1_eq : ((1 - t) • u₁ + t • u₂) 1 = u₁ 1 := by
      dsimp [u₂, mkVec3]; ring
    rw [h0_eq, h1_eq]
    exact hu₁_box
  -- From `u₂ = (a, b, 0)` with `|a| ≥ R + 1 ∨ |b| ≥ R + 1`, route to `p₀ = (R + 1, 0, 0)`
  have hj_from_y_ge : ∀ a b : ℝ, R + 1 ≤ |b| → JoinedIn S_off (mkVec3 a b 0) p₀ := by
    intro a b hb
    let q : Vec3 := mkVec3 (R + 1) b 0
    have h1 : JoinedIn S_off (mkVec3 a b 0) q := by
      refine joinedIn_off_zAxis_line hR (mkVec3 a b 0) q fun t _ => Or.inr ?_
      have hy : ((1 - t) • mkVec3 a b 0 + t • q) 1 = b := by
        dsimp [q, mkVec3]; ring
      rw [hy]; exact hb
    have h2 : JoinedIn S_off q p₀ := by
      refine joinedIn_off_zAxis_line hR q p₀ fun t _ => Or.inl ?_
      have hx : ((1 - t) • q + t • p₀) 0 = R + 1 := by
        dsimp [q, p₀, mkVec3]; ring
      rw [hx, abs_of_pos (by linarith)]
    exact h1.trans h2
  have hj3 : JoinedIn S_off u₂ p₀ := by
    have hu₂_eta : u₂ = mkVec3 (u₁ 0) (u₁ 1) 0 := rfl
    rw [hu₂_eta]
    rcases hu₁_box with ha | hb
    · let q_top : Vec3 := mkVec3 (u₁ 0) (R + 1) 0
      have h_up : JoinedIn S_off (mkVec3 (u₁ 0) (u₁ 1) 0) q_top := by
        refine joinedIn_off_zAxis_line hR (mkVec3 (u₁ 0) (u₁ 1) 0) q_top fun t _ => Or.inl ?_
        have hx : ((1 - t) • mkVec3 (u₁ 0) (u₁ 1) 0 + t • q_top) 0 = u₁ 0 := by
          dsimp [q_top, mkVec3]; ring
        rw [hx]; exact ha
      exact h_up.trans (hj_from_y_ge (u₁ 0) (R + 1) (by rw [abs_of_pos (by linarith)]))
    · exact hj_from_y_ge (u₁ 0) (u₁ 1) hb
  exact ((hj1.trans hj2).trans hj3).symm

namespace RotatingDegenerateVacuumExterior4

variable (S : RotatingDegenerateVacuumExterior4)

lemma isOpen_Ω₃ : IsOpen S.Ω₃ :=
  isOpen_of_isOpen_stationaryCylinder4 S.vacuum.open_domain

lemma contDiffOn_Ψ₃ : ContDiffOn ℝ (⊤ : ℕ∞) S.Ψ₃ (exteriorBall3 S.r_in) :=
  contDiffOn_pi.mpr S.Ψ₃_smooth

lemma contDiffOn_Ψ₃_inv : ContDiffOn ℝ (⊤ : ℕ∞) S.Ψ₃_inv S.Ω₃ :=
  contDiffOn_pi.mpr S.Ψ₃_inv_smooth

lemma continuousOn_Ψ₃ : ContinuousOn S.Ψ₃ (exteriorBall3 S.r_in) :=
  S.contDiffOn_Ψ₃.continuousOn

lemma continuousOn_Ψ₃_inv : ContinuousOn S.Ψ₃_inv S.Ω₃ :=
  S.contDiffOn_Ψ₃_inv.continuousOn

lemma exteriorBall3_one_sub_r_in : exteriorBall3 1 ⊆ exteriorBall3 S.r_in :=
  exteriorBall3_mono (le_of_lt S.r_in_pos) (le_of_lt S.r_in_lt_one)

lemma unitSphere3_sub_exteriorBall3_r_in : unitSphere3 ⊆ exteriorBall3 S.r_in := by
  intro u hu
  show S.r_in ^ 2 < euclidNormSq3 u
  have hu1 : euclidNormSq3 u = 1 := hu
  rw [hu1]
  nlinarith [S.r_in_pos, S.r_in_lt_one]

lemma Q_sub_Ω₃ : S.Q ⊆ S.Ω₃ := by
  rw [S.Q_eq_image]
  rintro _ ⟨u, hu, rfl⟩
  exact S.Ψ₃_maps_ambient (S.exteriorBall3_one_sub_r_in hu)

lemma horizonSection3_sub_Ω₃ : S.horizonSection3 ⊆ S.Ω₃ := by
  rintro _ ⟨u, hu, rfl⟩
  exact S.Ψ₃_maps_ambient (S.unitSphere3_sub_exteriorBall3_r_in hu)

lemma mem_Q_iff (q : Vec3) :
    q ∈ S.Q ↔ q ∈ S.Ω₃ ∧ S.Ψ₃_inv q ∈ exteriorBall3 1 := by
  constructor
  · intro hq
    have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq
    rw [S.Q_eq_image] at hq
    rcases hq with ⟨u, hu, rfl⟩
    rw [S.Ψ₃_left_inv u (S.exteriorBall3_one_sub_r_in hu)]
    exact ⟨hqΩ, hu⟩
  · rintro ⟨hqΩ, hinv⟩
    rw [S.Q_eq_image]
    exact ⟨S.Ψ₃_inv q, hinv, S.Ψ₃_right_inv q hqΩ⟩

lemma isOpen_Q : IsOpen S.Q := by
  have heq : S.Q = {q ∈ S.Ω₃ | S.Ψ₃_inv q ∈ exteriorBall3 1} := by
    ext q; exact S.mem_Q_iff q
  rw [heq]
  exact S.continuousOn_Ψ₃_inv.isOpen_inter_preimage S.isOpen_Ω₃ (isOpen_exteriorBall3 1)

lemma isOpen_exteriorDomain : IsOpen S.exteriorDomain :=
  isOpen_stationaryCylinder4 S.isOpen_Q

lemma isPathConnected_Q : IsPathConnected S.Q := by
  rw [S.Q_eq_image]
  exact isPathConnected_image_of_continuousOn (isPathConnected_exteriorBall3 zero_le_one)
    (S.continuousOn_Ψ₃.mono S.exteriorBall3_one_sub_r_in)

lemma isConnected_Q : IsConnected S.Q :=
  S.isPathConnected_Q.isConnected

lemma isCompact_horizonSection3 : IsCompact S.horizonSection3 :=
  isCompact_unitSphere3.image_of_continuousOn
    (S.continuousOn_Ψ₃.mono S.unitSphere3_sub_exteriorBall3_r_in)

/-- For every open neighborhood `U ⊆ ℝ³` of the spatial horizon cross-section `S.horizonSection3`,
the exterior closed-ergoregion complement
`{q ∈ S.Q | 0 ≤ g(T, T)(0, q)} \ (U ∩ S.Q)` is compact. -/
lemma isCompact_closedErgoregion3_diff_open {U : Set Vec3}
    (hU_open : IsOpen U) (hH_sub : S.horizonSection3 ⊆ U) :
    IsCompact ({q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} \ (U ∩ S.Q)) := by
  obtain ⟨R_ergo, hR_gt1, hR_time⟩ := S.asymptotically_timelike
  let Shell : Set Vec3 :=
    {u : Vec3 | (1 : ℝ) ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ R_ergo ^ 2}
  have hShell_sub : Shell ⊆ exteriorBall3 S.r_in := by
    intro u hu
    show S.r_in ^ 2 < euclidNormSq3 u
    have hrin : S.r_in ^ 2 < (1 : ℝ) ^ 2 := by nlinarith [S.r_in_pos, S.r_in_lt_one]
    exact lt_of_lt_of_le hrin hu.1
  let K_shell : Set Vec3 := S.Ψ₃ '' Shell
  have hK_compact : IsCompact K_shell :=
    (isCompact_closedShell3 1 R_ergo).image_of_continuousOn (S.continuousOn_Ψ₃.mono hShell_sub)
  have hK_sub_Ω : K_shell ⊆ S.Ω₃ := by
    rintro _ ⟨u, hu, rfl⟩
    exact S.Ψ₃_maps_ambient (hShell_sub hu)
  let f₀ : Vec3 → ℝ := fun q => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)
  have hf₀_cont : ContinuousOn f₀ S.Ω₃ := by
    have heq : f₀ = fun q => S.g (spacetimePoint4 0 q) 0 0 := by
      ext q
      simp [f₀, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
    rw [heq]
    have hlift : Continuous (fun q : Vec3 => spacetimePoint4 0 q) :=
      continuous_spacetimePoint4.comp (continuous_const.prodMk continuous_id)
    exact (S.vacuum.smooth 0 0).continuousOn.comp hlift.continuousOn
      (fun q hq => by simpa [stationaryCylinder4] using hq)
  have hK_ergo_compact : IsCompact {q ∈ K_shell | 0 ≤ f₀ q} := by
    have hc : IsClosed (K_shell ∩ f₀ ⁻¹' Set.Ici (0 : ℝ)) :=
      (hf₀_cont.mono hK_sub_Ω).preimage_isClosed_of_isClosed
        hK_compact.isClosed (isClosed_Ici (a := (0 : ℝ)))
    have heq : {q ∈ K_shell | 0 ≤ f₀ q} = K_shell ∩ (K_shell ∩ f₀ ⁻¹' Set.Ici (0 : ℝ)) := by
      ext q; simp
    rw [heq]
    exact hK_compact.inter_right hc
  have hdiff_compact : IsCompact ({q ∈ K_shell | 0 ≤ f₀ q} \ U) :=
    hK_ergo_compact.diff hU_open
  have hset_eq :
      {q ∈ S.Q | 0 ≤ f₀ q} \ (U ∩ S.Q) = {q ∈ K_shell | 0 ≤ f₀ q} \ U := by
    ext q
    constructor
    · rintro ⟨⟨hqQ, hfq⟩, hqU⟩
      have hnotU : q ∉ U := fun h => hqU ⟨h, hqQ⟩
      obtain ⟨hqΩ, hinvQ⟩ := (S.mem_Q_iff q).mp hqQ
      let u := S.Ψ₃_inv q
      have hu_gt1 : (1 : ℝ) ^ 2 < euclidNormSq3 u := hinvQ
      have hu_le_R : euclidNormSq3 u ≤ R_ergo ^ 2 := by
        by_contra hgt
        push Not at hgt
        have hnorm_gt : R_ergo < euclidNorm3 u := by
          unfold euclidNorm3
          rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ R_ergo)]
          exact Real.sqrt_lt_sqrt (sq_nonneg R_ergo) hgt
        have hxQ : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Q := by
          simpa [stationaryCylinder4] using hqQ
        have hlt0 := hR_time (spacetimePoint4 0 q) hxQ (by simpa [u] using hnorm_gt)
        dsimp [f₀] at hfq
        linarith
      have hqK : q ∈ K_shell :=
        ⟨u, ⟨le_of_lt hu_gt1, hu_le_R⟩, S.Ψ₃_right_inv q hqΩ⟩
      exact ⟨⟨hqK, hfq⟩, hnotU⟩
    · rintro ⟨⟨⟨u, ⟨hu_ge1, _⟩, rfl⟩, hfq⟩, hnotU⟩
      refine ⟨⟨?_, hfq⟩, fun h => hnotU h.1⟩
      rcases lt_or_eq_of_le hu_ge1 with hlt1 | heq1
      · rw [S.Q_eq_image]
        exact ⟨u, hlt1, rfl⟩
      · exfalso
        have hu_sph : u ∈ unitSphere3 := by
          show euclidNormSq3 u = 1; linarith
        exact hnotU (hH_sub ⟨u, hu_sph, rfl⟩)
  rwa [hset_eq]

end RotatingDegenerateVacuumExterior4

/-! ### 2. Lorentzian 4D bilinear algebra, null-orthogonal Cauchy–Schwarz, and adapted null tetrad -/

lemma bilinForm4_symm {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) (u v : Vec4) :
    bilinForm4 M u v = bilinForm4 M v u := by
  unfold bilinForm4
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  have hμν : M μ ν = M ν μ := by
    have := congr_fun (congr_fun hM ν) μ
    simpa [Matrix.transpose_apply] using this
  rw [hμν]
  ring

lemma bilinForm4_add_left (M : Matrix (Fin 4) (Fin 4) ℝ) (u₁ u₂ v : Vec4) :
    bilinForm4 M (u₁ + u₂) v = bilinForm4 M u₁ v + bilinForm4 M u₂ v := by
  simp only [bilinForm4, Pi.add_apply, Fin.sum_univ_four]; ring

lemma bilinForm4_add_right (M : Matrix (Fin 4) (Fin 4) ℝ) (u v₁ v₂ : Vec4) :
    bilinForm4 M u (v₁ + v₂) = bilinForm4 M u v₁ + bilinForm4 M u v₂ := by
  simp only [bilinForm4, Pi.add_apply, Fin.sum_univ_four]; ring

lemma bilinForm4_sub_left (M : Matrix (Fin 4) (Fin 4) ℝ) (u₁ u₂ v : Vec4) :
    bilinForm4 M (u₁ - u₂) v = bilinForm4 M u₁ v - bilinForm4 M u₂ v := by
  simp only [bilinForm4, Pi.sub_apply, Fin.sum_univ_four]; ring

lemma bilinForm4_sub_right (M : Matrix (Fin 4) (Fin 4) ℝ) (u v₁ v₂ : Vec4) :
    bilinForm4 M u (v₁ - v₂) = bilinForm4 M u v₁ - bilinForm4 M u v₂ := by
  simp only [bilinForm4, Pi.sub_apply, Fin.sum_univ_four]; ring

lemma bilinForm4_smul_left (M : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (u v : Vec4) :
    bilinForm4 M (c • u) v = c * bilinForm4 M u v := by
  simp only [bilinForm4, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring

lemma bilinForm4_smul_right (M : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (u v : Vec4) :
    bilinForm4 M u (c • v) = c * bilinForm4 M u v := by
  simp only [bilinForm4, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring

@[simp] lemma bilinForm4_zero_left (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) :
    bilinForm4 M 0 v = 0 := by
  simp [bilinForm4]

@[simp] lemma bilinForm4_zero_right (M : Matrix (Fin 4) (Fin 4) ℝ) (u : Vec4) :
    bilinForm4 M u 0 = 0 := by
  simp [bilinForm4]

@[simp] lemma quadForm4_zero (M : Matrix (Fin 4) (Fin 4) ℝ) :
    quadForm4 M 0 = 0 := by
  simp [quadForm4]

lemma quadForm4_smul (M : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (u : Vec4) :
    quadForm4 M (c • u) = c ^ 2 * quadForm4 M u := by
  unfold quadForm4
  rw [bilinForm4_smul_left, bilinForm4_smul_right]
  ring

lemma quadForm4_sub_smul {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm)
    (u v : Vec4) (c : ℝ) :
    quadForm4 M (u - c • v) =
      quadForm4 M u - 2 * c * bilinForm4 M v u + c ^ 2 * quadForm4 M v := by
  unfold quadForm4
  rw [bilinForm4_sub_left, bilinForm4_sub_right, bilinForm4_sub_right,
      bilinForm4_smul_left, bilinForm4_smul_right, bilinForm4_smul_left,
      bilinForm4_smul_right, bilinForm4_symm hM u v]
  ring

/-- Raise a covector `α ∈ (ℝ⁴)*` via `M⁻¹`: `(α♯)^μ = ∑_ν (M⁻¹)_{μν} α_ν`. -/
def raiseCovec4 (M : Matrix (Fin 4) (Fin 4) ℝ) (α : Vec4) : Vec4 :=
  fun μ => ∑ ν : Fin 4, M⁻¹ μ ν * α ν

/-- Inverse-metric pairing `M⁻¹(α, β) = ∑_{μ,ν} α_μ (M⁻¹)_{μν} β_ν`. -/
def invBilinForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (α β : Vec4) : ℝ :=
  bilinForm4 M⁻¹ α β

/-- Inverse-metric quadratic norm `|α|_{M⁻¹}² = ∑_{μ,ν} α_μ (M⁻¹)_{μν} α_ν`. -/
def invQuadForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (α : Vec4) : ℝ :=
  quadForm4 M⁻¹ α

lemma isSymm_inv_of_isSymm4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) :
    M⁻¹.IsSymm := by
  unfold Matrix.IsSymm
  rw [Matrix.transpose_nonsing_inv, hM]

lemma bilinForm4_raiseCovec4_left {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.IsSymm) (hu : IsUnit M.det) (α v : Vec4) :
    bilinForm4 M (raiseCovec4 M α) v = ∑ μ : Fin 4, α μ * v μ := by
  have hinv_symm : ∀ μ ν : Fin 4, M⁻¹ μ ν = M⁻¹ ν μ := fun μ ν => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 hM) ν) μ
    simpa [Matrix.transpose_apply] using this
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hentry : ∀ ρ ν : Fin 4, (∑ μ : Fin 4, M⁻¹ ρ μ * M μ ν) = if ρ = ν then 1 else 0 := by
    intro ρ ν
    have := congr_fun (congr_fun hmul ρ) ν
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  unfold bilinForm4 raiseCovec4
  have hrew :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (∑ ρ : Fin 4, M⁻¹ μ ρ * α ρ) * M μ ν * v ν) =
      ∑ ρ : Fin 4, ∑ ν : Fin 4, α ρ * v ν * (∑ μ : Fin 4, M⁻¹ ρ μ * M μ ν) := by
    simp only [Fin.sum_univ_four]
    simp_rw [hinv_symm 0 1, hinv_symm 0 2, hinv_symm 0 3,
             hinv_symm 1 2, hinv_symm 1 3, hinv_symm 2 3]
    ring
  rw [hrew]
  simp_rw [hentry]
  simp

lemma bilinForm4_raiseCovec4_both {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.IsSymm) (hu : IsUnit M.det) (α β : Vec4) :
    bilinForm4 M (raiseCovec4 M α) (raiseCovec4 M β) = invBilinForm4 M α β := by
  rw [bilinForm4_raiseCovec4_left hM hu]
  unfold invBilinForm4 bilinForm4 raiseCovec4
  simp only [Fin.sum_univ_four]
  ring

lemma quadForm4_raiseCovec4 {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.IsSymm) (hu : IsUnit M.det) (α : Vec4) :
    quadForm4 M (raiseCovec4 M α) = invQuadForm4 M α :=
  bilinForm4_raiseCovec4_both hM hu α α

/-- **Lorentzian 4D Null-Orthogonal Cauchy–Schwarz**:
if `M` has Lorentzian signature `(-, +, +, +)` and `k ≠ 0` is `M`-null (`M(k, k) = 0`), then every
vector `w` satisfying `M(k, w) = 0` has `0 ≤ M(w, w)`, with `M(w, w) = 0 ↔ ∃ c : ℝ, w = c • k`. -/
theorem lorentzian_null_orth_nonneg_iff_collinear
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzianMatrix4 M)
    {k w : Vec4} (hk_ne : k ≠ 0) (hk_null : quadForm4 M k = 0)
    (hkw : bilinForm4 M k w = 0) :
    0 ≤ quadForm4 M w ∧ (quadForm4 M w = 0 ↔ ∃ c : ℝ, w = c • k) := by
  obtain ⟨t, ht_norm, ht_pos⟩ := hM.timelike_split
  let a : ℝ := -bilinForm4 M t k
  have ha_ne : a ≠ 0 := by
    intro ha0
    have htk : bilinForm4 M t k = 0 := by dsimp [a] at ha0; linarith
    have hpos := ht_pos k htk hk_ne
    linarith [hk_null]
  let b : ℝ := -bilinForm4 M t w
  let z : Vec4 := w - (b / a) • k
  have htz : bilinForm4 M t z = 0 := by
    dsimp [z]
    rw [bilinForm4_sub_right, bilinForm4_smul_right]
    have htk : bilinForm4 M t k = -a := by dsimp [a]; ring
    have htw : bilinForm4 M t w = -b := by dsimp [b]; ring
    rw [htk, htw]
    field_simp [ha_ne]
    ring
  have hqz : quadForm4 M z = quadForm4 M w := by
    dsimp [z]
    rw [quadForm4_sub_smul hM.symm w k (b / a), hkw, hk_null]
    ring
  have hnonneg : 0 ≤ quadForm4 M w := by
    rw [← hqz]
    by_cases hz : z = 0
    · rw [hz, quadForm4_zero]
    · exact le_of_lt (ht_pos z htz hz)
  refine ⟨hnonneg, ?_⟩
  constructor
  · intro hqw0
    have hqz0 : quadForm4 M z = 0 := hqz.trans hqw0
    have hz0 : z = 0 := by
      by_contra hzne
      have := ht_pos z htz hzne
      linarith
    refine ⟨b / a, ?_⟩
    exact sub_eq_zero.mp hz0
  · rintro ⟨c, rfl⟩
    rw [quadForm4_smul, hk_null, mul_zero]

/-- **Adapted Lorentzian Null Tetrad**:
for any `IsLorentzianMatrix4 M` and any nonzero null vector `k` (`M(k, k) = 0`), there exist
vectors `L, E₁, E₂ ∈ ℝ⁴` such that the matrix `B` with columns `(k, L, E₁, E₂)` satisfies
`Bᵀ M B = J₀` where `(J₀)_{01} = (J₀)_{10} = -1`, `(J₀)_{22} = (J₀)_{33} = 1`, and all other
entries vanish (`det J₀ = -1`, `M⁻¹ = B J₀ Bᵀ`, `(det B)² (-det M) = 1`). -/
def nullTetradGram4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

lemma det_nullTetradGram4 : nullTetradGram4.det = -1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [nullTetradGram4, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]

lemma mul_self_nullTetradGram4 : nullTetradGram4 * nullTetradGram4 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num [nullTetradGram4]

lemma exists_null_tetrad_of_null_vec4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzianMatrix4 M)
    {k : Vec4} (hk_ne : k ≠ 0) (hk_null : quadForm4 M k = 0) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ μ : Fin 4, B μ 0 = k μ) ∧
      B.transpose * M * B = nullTetradGram4 ∧
      B.det ^ 2 * (-M.det) = 1 ∧
      M⁻¹ = B * nullTetradGram4 * B.transpose := by
  obtain ⟨t, ht_norm, ht_pos⟩ := hM.timelike_split
  let a : ℝ := -bilinForm4 M t k
  have ha_ne : a ≠ 0 := by
    intro ha0
    have htk : bilinForm4 M t k = 0 := by dsimp [a] at ha0; linarith
    have := ht_pos k htk hk_ne
    linarith [hk_null]
  let u₀ : Vec4 := a⁻¹ • k - t
  have htu₀ : bilinForm4 M t u₀ = 0 := by
    dsimp [u₀]
    rw [bilinForm4_sub_right, bilinForm4_smul_right]
    have htk : bilinForm4 M t k = -a := by dsimp [a]; ring
    have htt : bilinForm4 M t t = -1 := ht_norm
    rw [htk, htt]
    field_simp [ha_ne]
    ring
  have hqu₀ : quadForm4 M u₀ = 1 := by
    dsimp [u₀]
    have h1 := quadForm4_sub_smul hM.symm (a⁻¹ • k) t 1
    simp only [one_smul, one_pow, one_mul] at h1
    rw [h1, quadForm4_smul, hk_null, bilinForm4_smul_right, ht_norm]
    have htk : bilinForm4 M t k = -a := by dsimp [a]; ring
    rw [htk]
    field_simp [ha_ne]
    ring
  -- Find `E₁ ∈ t^⊥ ∩ u₀^⊥` with `M(E₁, E₁) = 1`
  let proj1 : Vec4 → Vec4 := fun v =>
    v + (bilinForm4 M t v) • t - (bilinForm4 M u₀ v) • u₀
  have hproj1_t : ∀ v, bilinForm4 M t (proj1 v) = 0 := by
    intro v
    dsimp [proj1]
    rw [bilinForm4_sub_right, bilinForm4_add_right, bilinForm4_smul_right, bilinForm4_smul_right]
    have htt : bilinForm4 M t t = -1 := ht_norm
    rw [htt, htu₀]
    ring
  have hproj1_u₀ : ∀ v, bilinForm4 M u₀ (proj1 v) = 0 := by
    intro v
    dsimp [proj1]
    rw [bilinForm4_sub_right, bilinForm4_add_right, bilinForm4_smul_right, bilinForm4_smul_right,
        bilinForm4_symm hM.symm u₀ t, htu₀]
    have huu : bilinForm4 M u₀ u₀ = 1 := hqu₀
    rw [huu]
    ring
  have hex_w1 : ∃ μ : Fin 4, proj1 (basisVec4 μ) ≠ 0 := by
    by_contra hall
    push Not at hall
    -- Then every `v : Vec4` lies in `span {t, u₀}`, contradicting `dim ℝ⁴ = 4 > 2`!
    let f : Vec4 → (Fin 2 → ℝ) := fun v => ![-bilinForm4 M t v, bilinForm4 M u₀ v]
    let g_lin : (Fin 2 → ℝ) →ₗ[ℝ] Vec4 :=
      { toFun := fun c => c 0 • t + c 1 • u₀
        map_add' := fun c₁ c₂ => by ext μ; simp [Pi.add_apply]; ring
        map_smul' := fun r c => by ext μ; simp [Pi.smul_apply]; ring }
    have hsurj : Function.Surjective g_lin := by
      intro v
      have hv_proj : proj1 v = 0 := by
        have hv_sum := vec4_eq_sum_basisVec4 v
        have hlin : proj1 v = ∑ μ : Fin 4, (v μ) • proj1 (basisVec4 μ) := by
          ext ν
          dsimp [proj1]
          conv_lhs => rw [hv_sum]
          simp only [Fin.sum_univ_four, bilinForm4_add_right, bilinForm4_smul_right,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hlin]
        simp [hall]
      refine ⟨f v, ?_⟩
      dsimp [g_lin, f]
      ext ν
      have h0 := congr_fun hv_proj ν
      dsimp [proj1] at h0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
      linarith
    have hle := LinearMap.finrank_range_le g_lin
    rw [LinearMap.range_eq_top.mpr hsurj] at hle
    simp at hle
  obtain ⟨μ₁, hμ₁⟩ := hex_w1
  let w₁ := proj1 (basisVec4 μ₁)
  have hqw₁_pos : 0 < quadForm4 M w₁ := ht_pos w₁ (hproj1_t _) hμ₁
  let r₁ := Real.sqrt (quadForm4 M w₁)
  have hr₁_ne : r₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hqw₁_pos)
  let E₁ : Vec4 := r₁⁻¹ • w₁
  have htE₁ : bilinForm4 M t E₁ = 0 := by
    dsimp [E₁]; rw [bilinForm4_smul_right, hproj1_t, mul_zero]
  have hu₀E₁ : bilinForm4 M u₀ E₁ = 0 := by
    dsimp [E₁]; rw [bilinForm4_smul_right, hproj1_u₀, mul_zero]
  have hqE₁ : quadForm4 M E₁ = 1 := by
    dsimp [E₁]
    rw [quadForm4_smul, inv_pow, Real.sq_sqrt (le_of_lt hqw₁_pos),
      inv_mul_cancel₀ (ne_of_gt hqw₁_pos)]
  -- Find `E₂ ∈ t^⊥ ∩ u₀^⊥ ∩ E₁^⊥` with `M(E₂, E₂) = 1`
  let proj2 : Vec4 → Vec4 := fun v => proj1 v - (bilinForm4 M E₁ v) • E₁
  have hproj2_t : ∀ v, bilinForm4 M t (proj2 v) = 0 := by
    intro v
    dsimp [proj2]
    rw [bilinForm4_sub_right, hproj1_t, bilinForm4_smul_right, htE₁, mul_zero, sub_zero]
  have hproj2_u₀ : ∀ v, bilinForm4 M u₀ (proj2 v) = 0 := by
    intro v
    dsimp [proj2]
    rw [bilinForm4_sub_right, hproj1_u₀, bilinForm4_smul_right, hu₀E₁, mul_zero, sub_zero]
  have hproj2_E₁ : ∀ v, bilinForm4 M E₁ (proj2 v) = 0 := by
    intro v
    dsimp [proj2, proj1]
    rw [bilinForm4_sub_right, bilinForm4_sub_right, bilinForm4_add_right,
        bilinForm4_smul_right, bilinForm4_smul_right, bilinForm4_smul_right,
        bilinForm4_symm hM.symm E₁ t, htE₁,
        bilinForm4_symm hM.symm E₁ u₀, hu₀E₁]
    have hEE : bilinForm4 M E₁ E₁ = 1 := hqE₁
    rw [hEE]
    ring
  have hex_w2 : ∃ μ : Fin 4, proj2 (basisVec4 μ) ≠ 0 := by
    by_contra hall
    push Not at hall
    let g_lin3 : (Fin 3 → ℝ) →ₗ[ℝ] Vec4 :=
      { toFun := fun c => c 0 • t + c 1 • u₀ + c 2 • E₁
        map_add' := fun c₁ c₂ => by ext μ; simp [Pi.add_apply]; ring
        map_smul' := fun r c => by ext μ; simp [Pi.smul_apply]; ring }
    have hsurj3 : Function.Surjective g_lin3 := by
      intro v
      have hv_proj : proj2 v = 0 := by
        have hv_sum := vec4_eq_sum_basisVec4 v
        have hlin : proj2 v = ∑ μ : Fin 4, (v μ) • proj2 (basisVec4 μ) := by
          ext ν
          dsimp [proj2, proj1]
          conv_lhs => rw [hv_sum]
          simp only [Fin.sum_univ_four, bilinForm4_add_right, bilinForm4_smul_right,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hlin]
        simp [hall]
      refine ⟨![-bilinForm4 M t v, bilinForm4 M u₀ v, bilinForm4 M E₁ v], ?_⟩
      dsimp [g_lin3]
      ext ν
      have h0 := congr_fun hv_proj ν
      dsimp [proj2, proj1] at h0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
      linarith
    have hle := LinearMap.finrank_range_le g_lin3
    rw [LinearMap.range_eq_top.mpr hsurj3] at hle
    simp at hle
  obtain ⟨μ₂, hμ₂⟩ := hex_w2
  let w₂ := proj2 (basisVec4 μ₂)
  have hqw₂_pos : 0 < quadForm4 M w₂ := ht_pos w₂ (hproj2_t _) hμ₂
  let r₂ := Real.sqrt (quadForm4 M w₂)
  let E₂ : Vec4 := r₂⁻¹ • w₂
  have htE₂ : bilinForm4 M t E₂ = 0 := by
    dsimp [E₂]; rw [bilinForm4_smul_right, hproj2_t, mul_zero]
  have hu₀E₂ : bilinForm4 M u₀ E₂ = 0 := by
    dsimp [E₂]; rw [bilinForm4_smul_right, hproj2_u₀, mul_zero]
  have hE₁E₂ : bilinForm4 M E₁ E₂ = 0 := by
    dsimp [E₂]; rw [bilinForm4_smul_right, hproj2_E₁, mul_zero]
  have hqE₂ : quadForm4 M E₂ = 1 := by
    dsimp [E₂]
    rw [quadForm4_smul, inv_pow, Real.sq_sqrt (le_of_lt hqw₂_pos),
      inv_mul_cancel₀ (ne_of_gt hqw₂_pos)]
  -- Note `k = a • (t + u₀)`; define `L := (2 * a)⁻¹ • (t - u₀)`
  have hk_eq : k = a • (t + u₀) := by
    ext μ
    change k μ = a * (t μ + (a⁻¹ * k μ - t μ))
    field_simp [ha_ne]
    ring
  let L : Vec4 := (2 * a)⁻¹ • (t - u₀)
  have hqL : quadForm4 M L = 0 := by
    dsimp [L]
    have hsub1 : t - u₀ = t - (1 : ℝ) • u₀ := by simp
    rw [quadForm4_smul, hsub1, quadForm4_sub_smul hM.symm t u₀ 1, ht_norm, hqu₀,
        bilinForm4_symm hM.symm u₀ t, htu₀]
    ring
  have hkL : bilinForm4 M k L = -1 := by
    rw [hk_eq]
    dsimp [L]
    rw [bilinForm4_smul_left, bilinForm4_smul_right, bilinForm4_sub_right,
        bilinForm4_add_left, bilinForm4_add_left,
        show bilinForm4 M t t = -1 from ht_norm,
        show bilinForm4 M u₀ u₀ = 1 from hqu₀,
        htu₀, bilinForm4_symm hM.symm u₀ t, htu₀]
    field_simp [ha_ne]
    ring
  have hkE₁ : bilinForm4 M k E₁ = 0 := by
    rw [hk_eq, bilinForm4_smul_left, bilinForm4_add_left, htE₁, hu₀E₁]; ring
  have hkE₂ : bilinForm4 M k E₂ = 0 := by
    rw [hk_eq, bilinForm4_smul_left, bilinForm4_add_left, htE₂, hu₀E₂]; ring
  have hLE₁ : bilinForm4 M L E₁ = 0 := by
    dsimp [L]; rw [bilinForm4_smul_left, bilinForm4_sub_left, htE₁, hu₀E₁]; ring
  have hLE₂ : bilinForm4 M L E₂ = 0 := by
    dsimp [L]; rw [bilinForm4_smul_left, bilinForm4_sub_left, htE₂, hu₀E₂]; ring
  let cols : Fin 4 → Vec4 := ![k, L, E₁, E₂]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ j => cols j μ
  have hBtMB : B.transpose * M * B = nullTetradGram4 := by
    ext i j
    have hentry : (B.transpose * M * B) i j = bilinForm4 M (cols i) (cols j) := by
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, bilinForm4,
        Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hentry]
    fin_cases i <;> fin_cases j <;>
    · dsimp [cols, nullTetradGram4]
      try exact hk_null
      try exact hkL
      try (rw [bilinForm4_symm hM.symm L k]; exact hkL)
      try exact hkE₁
      try (rw [bilinForm4_symm hM.symm E₁ k]; exact hkE₁)
      try exact hkE₂
      try (rw [bilinForm4_symm hM.symm E₂ k]; exact hkE₂)
      try exact hqL
      try exact hLE₁
      try (rw [bilinForm4_symm hM.symm E₁ L]; exact hLE₁)
      try exact hLE₂
      try (rw [bilinForm4_symm hM.symm E₂ L]; exact hLE₂)
      try exact hqE₁
      try exact hE₁E₂
      try (rw [bilinForm4_symm hM.symm E₂ E₁]; exact hE₁E₂)
      try exact hqE₂
  have hdet_eq : B.det ^ 2 * (-M.det) = 1 := by
    have hd := congr_arg Matrix.det hBtMB
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_nullTetradGram4] at hd
    nlinarith
  have hMinv : M⁻¹ = B * nullTetradGram4 * B.transpose := by
    have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hM.det_neg)
    have hB_ne : B.det ≠ 0 := by
      intro h0; rw [h0] at hdet_eq; norm_num at hdet_eq
    have huBt : IsUnit B.transpose.det := by
      rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hB_ne
    apply Matrix.inv_eq_right_inv
    -- Prove `Bᵀ * (M * (B * J₀ * Bᵀ)) = Bᵀ` and cancel `Bᵀ` on the left!
    have hleft : B.transpose * (M * (B * nullTetradGram4 * B.transpose)) = B.transpose * 1 := by
      calc
        B.transpose * (M * (B * nullTetradGram4 * B.transpose))
            = (B.transpose * M * B) * nullTetradGram4 * B.transpose := by
                simp only [Matrix.mul_assoc]
        _ = (nullTetradGram4 * nullTetradGram4) * B.transpose := by
                rw [hBtMB]
        _ = B.transpose * 1 := by
                rw [mul_self_nullTetradGram4, Matrix.one_mul, Matrix.mul_one]
    have hcancel := congr_arg (fun A => (B.transpose)⁻¹ * A) hleft
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huBt, Matrix.one_mul] using hcancel
  exact ⟨B, fun _ => rfl, hBtMB, hdet_eq, hMinv⟩

/-! ### 3. Stationarity, ergosurface gradient nondegeneracy (`NT`), and strict `T`-null convexity -/

namespace RotatingDegenerateVacuumExterior4

variable (S : RotatingDegenerateVacuumExterior4)

/-- Stationarity `ℒ_T g = 0` gives `∂₀ g_{μν}(x) = 0` throughout `stationaryCylinder4 S.Ω₃`. -/
lemma pderiv4_zero_metric {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) (μ ν : Fin 4) :
    pderiv4 0 (fun y => S.g y μ ν) x = 0 := by
  have h0 := S.stationary_killing.killing x hx μ ν
  unfold lieDerivMetric4 stationaryVec4 at h0
  simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero, basisVec4_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  exact h0

/-- The metric `S.g` is independent of the time coordinate `t = x 0` across
`stationaryCylinder4 S.Ω₃`. -/
lemma metric_spacetimePoint4_eq {q : Vec3} (hq : q ∈ S.Ω₃) (t : ℝ) :
    S.g (spacetimePoint4 t q) = S.g (spacetimePoint4 0 q) := by
  ext μ ν
  let φ : ℝ → ℝ := fun s => S.g (spacetimePoint4 s q) μ ν
  have hφ_diff : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hxs : spacetimePoint4 s q ∈ stationaryCylinder4 S.Ω₃ := by
      simpa [stationaryCylinder4] using hq
    have hg_diff : DifferentiableAt ℝ (fun y => S.g y μ ν) (spacetimePoint4 s q) :=
      (((S.vacuum.smooth μ ν).contDiffAt
        (S.vacuum.open_domain.mem_nhds hxs)).of_le (by simp)).differentiableAt one_ne_zero
    have hcurve : ∀ α : Fin 4,
        HasDerivAt (fun u : ℝ => spacetimePoint4 u q α) (basisVec4 0 α) s := by
      intro α
      refine Fin.cases ?_ ?_ α
      · simpa [spacetimePoint4, basisVec4] using hasDerivAt_id' s
      · intro i
        simpa [spacetimePoint4, basisVec4] using hasDerivAt_const s (q i)
    have hcomp := hasDerivAt_comp_vec4_curve hg_diff hcurve
    have hsum :
        (∑ α : Fin 4, basisVec4 0 α * pderiv4 α (fun y => S.g y μ ν) (spacetimePoint4 s q)) =
          pderiv4 0 (fun y => S.g y μ ν) (spacetimePoint4 s q) := by
      simp [basisVec4_apply]
    rw [hsum, S.pderiv4_zero_metric hxs μ ν] at hcomp
    exact hcomp
  exact is_const_of_deriv_eq_zero (fun s => (hφ_diff s).differentiableAt)
    (fun s => (hφ_diff s).deriv) t 0

lemma metric_stationaryFlow4_eq {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) (s : ℝ) :
    S.g (stationaryFlow4 s x) = S.g x := by
  have hq : spatialProj4 x ∈ S.Ω₃ := hx
  unfold stationaryFlow4
  rw [S.metric_spacetimePoint4_eq hq (x 0 + s),
      ← S.metric_spacetimePoint4_eq hq (x 0),
      spacetimePoint4_eta]

lemma pderiv4_metric_spacetimePoint4_eq {q : Vec3} (hq : q ∈ S.Ω₃) (t : ℝ) (α μ ν : Fin 4) :
    pderiv4 α (fun y => S.g y μ ν) (spacetimePoint4 t q) =
      pderiv4 α (fun y => S.g y μ ν) (spacetimePoint4 0 q) := by
  let shift : Vec4 → Vec4 := fun y => y + (-t) • basisVec4 0
  have hev : (fun y => S.g y μ ν) =ᶠ[nhds (spacetimePoint4 t q)]
      (fun y => S.g (shift y) μ ν) := by
    filter_upwards [S.vacuum.open_domain.mem_nhds
      (by simpa [stationaryCylinder4] using hq)] with y hy
    have hshift_eq : shift y = spacetimePoint4 (y 0 - t) (spatialProj4 y) := by
      ext β
      refine Fin.cases ?_ ?_ β
      · simp [shift, basisVec4_apply]; ring
      · intro i; simp [shift, basisVec4_apply, spatialProj4]
    rw [hshift_eq, S.metric_spacetimePoint4_eq hy (y 0 - t),
        ← S.metric_spacetimePoint4_eq hy (y 0), spacetimePoint4_eta]
  rw [pderiv4_eq_of_eventuallyEq hev α]
  have hxs0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := by
    simpa [stationaryCylinder4] using hq
  have hshift_pt : shift (spacetimePoint4 t q) = spacetimePoint4 0 q := by
    ext β
    refine Fin.cases ?_ ?_ β <;> simp [shift, basisVec4_apply]
  have hg_diff0 : DifferentiableAt ℝ (fun y => S.g y μ ν) (shift (spacetimePoint4 t q)) := by
    rw [hshift_pt]
    exact (((S.vacuum.smooth μ ν).contDiffAt
      (S.vacuum.open_domain.mem_nhds hxs0)).of_le (by simp)).differentiableAt one_ne_zero
  have hshift_diff : DifferentiableAt ℝ shift (spacetimePoint4 t q) :=
    differentiableAt_id.add (differentiableAt_const _)
  rw [pderiv4_comp_vec4 hg_diff0 hshift_diff α, hshift_pt]
  have hJ : ∀ m : Fin 4, jacobianMat4 shift (spacetimePoint4 t q) m α = if m = α then 1 else 0 := by
    intro m
    unfold jacobianMat4
    simp only [Matrix.of_apply, shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [pderiv4_add (differentiableAt_coord4 m _) (differentiableAt_const _) α,
        pderiv4_coord α m, pderiv4_const, add_zero]
  simp [hJ]

lemma christoffel4_spacetimePoint4_eq {q : Vec3} (hq : q ∈ S.Ω₃) (t : ℝ) (σ μ ν : Fin 4) :
    christoffel4 S.g (spacetimePoint4 t q) σ μ ν =
      christoffel4 S.g (spacetimePoint4 0 q) σ μ ν := by
  unfold christoffel4
  rw [S.metric_spacetimePoint4_eq hq t]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [S.pderiv4_metric_spacetimePoint4_eq hq t μ ν ρ,
      S.pderiv4_metric_spacetimePoint4_eq hq t ν μ ρ,
      S.pderiv4_metric_spacetimePoint4_eq hq t ρ μ ν]

lemma killingNorm_stationary_eq_g00 (x : Vec4) :
    killingNorm4 stationaryVec4 S.g x = S.g x 0 0 := by
  simp [killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4_apply]

lemma killingNorm_stationary_spacetimePoint4_eq {q : Vec3} (hq : q ∈ S.Ω₃) (t : ℝ) :
    killingNorm4 stationaryVec4 S.g (spacetimePoint4 t q) =
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) := by
  rw [S.killingNorm_stationary_eq_g00, S.killingNorm_stationary_eq_g00,
      S.metric_spacetimePoint4_eq hq t]

lemma pderiv4_zero_killingNorm_stationary {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) :
    pderiv4 0 (killingNorm4 stationaryVec4 S.g) x = 0 := by
  have hfn : killingNorm4 stationaryVec4 S.g = fun y => S.g y 0 0 :=
    funext S.killingNorm_stationary_eq_g00
  rw [hfn]
  exact S.pderiv4_zero_metric hx 0 0

lemma christoffel4_zero_zero {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) (σ : Fin 4) :
    christoffel4 S.g x σ 0 0 =
      -(1 / 2 : ℝ) * ∑ ρ : Fin 4, (S.g x)⁻¹ σ ρ *
        pderiv4 ρ (killingNorm4 stationaryVec4 S.g) x := by
  have hfn : killingNorm4 stationaryVec4 S.g = fun y => S.g y 0 0 :=
    funext S.killingNorm_stationary_eq_g00
  rw [hfn]
  unfold christoffel4
  simp_rw [S.pderiv4_zero_metric hx 0 _]
  simp only [Fin.sum_univ_four]
  ring

/-- Helper constructing a maximal `T`-orthogonal affine null geodesic along the vertical stationary
orbit `ℝ × {q₀}` whenever `g(T, T)(0, q₀) = 0` and `Γ^σ_{00}(0, q₀) = -(λ / 2) δ^σ_0`, contradicting
orthogonal nontrapping (`NT`). -/
private lemma false_of_stationary_null_orbit_geodesic
    {q₀ : Vec3} (hq₀ : q₀ ∈ S.Q)
    (hnull : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀) = 0)
    (lam : ℝ)
    (hΓ : ∀ σ : Fin 4,
      christoffel4 S.g (spacetimePoint4 0 q₀) σ 0 0 =
        -(lam / 2) * basisVec4 0 σ) :
    False := by
  have hq₀Ω : q₀ ∈ S.Ω₃ := S.Q_sub_Ω₃ hq₀
  by_cases hlam : lam = 0
  · -- `lam = 0`: `I = Set.univ`, `γ(s) = (s, q₀)`
    let γ : ℝ → Vec4 := fun s => spacetimePoint4 s q₀
    have hderiv1 : ∀ s : ℝ, ∀ μ : Fin 4,
        HasDerivAt (fun u => γ u μ) (basisVec4 0 μ) s := by
      intro s μ
      refine Fin.cases ?_ ?_ μ
      · simpa [γ, spacetimePoint4, basisVec4] using hasDerivAt_id' s
      · intro i
        simpa [γ, spacetimePoint4, basisVec4] using hasDerivAt_const s (q₀ i)
    have hderiv_val : ∀ s : ℝ, ∀ μ : Fin 4,
        deriv (fun u => γ u μ) s = basisVec4 0 μ :=
      fun s μ => (hderiv1 s μ).deriv
    have haff : IsAffineGeodesicOn4 S.g (stationaryCylinder4 S.Q) Set.univ γ := by
      refine
        { open_interval := isOpen_univ
          connected_interval := ordConnected_univ
          nonempty_interval := Set.univ_nonempty
          smooth_curve := fun μ => ?_
          in_domain := fun s _ => by simpa [γ, stationaryCylinder4] using hq₀
          nonconstant := ⟨0, trivial, ?_⟩
          accel_zero := fun s _ => ?_ }
      · refine Fin.cases ?_ ?_ μ
        · exact contDiff_id.contDiffOn
        · intro i; exact contDiffOn_const
      · intro hzero
        have h0 := congr_fun hzero 0
        rw [hderiv_val 0 0] at h0
        norm_num [basisVec4] at h0
      · ext σ
        unfold geodesicAccel4
        simp_rw [hderiv_val]
        simp only [deriv_const, Pi.zero_apply, zero_add]
        have hsum :
            (∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 S.g (γ s) σ μ ν * basisVec4 0 μ * basisVec4 0 ν) =
            christoffel4 S.g (γ s) σ 0 0 := by
          simp [basisVec4_apply]
        rw [hsum]
        dsimp [γ]
        rw [S.christoffel4_spacetimePoint4_eq hq₀Ω s σ 0 0, hΓ σ, hlam]
        ring
    have hmax : IsMaximalTOrthogonalNullGeodesicOn4
        S.g (stationaryCylinder4 S.Q) stationaryVec4 Set.univ γ := by
      refine
        { maximal_geodesic := ⟨haff, fun I' _ _ hsub _ => Set.eq_univ_of_univ_subset hsub⟩
          null_tangent := fun s _ => ?_
          orthogonal_T := fun s _ => ?_ }
      · simp_rw [hderiv_val s]
        change killingNorm4 stationaryVec4 S.g (spacetimePoint4 s q₀) = 0
        rw [S.killingNorm_stationary_spacetimePoint4_eq hq₀Ω s]
        exact hnull
      · simp_rw [hderiv_val s]
        change killingNorm4 stationaryVec4 S.g (spacetimePoint4 s q₀) = 0
        rw [S.killingNorm_stationary_spacetimePoint4_eq hq₀Ω s]
        exact hnull
    exact S.orthogonal_nontrapping Set.univ γ hmax
      ⟨{q₀}, isCompact_singleton, Set.singleton_subset_iff.mpr hq₀,
        fun s _ => by simp [γ]⟩
  · -- `lam ≠ 0`: `I = {s : ℝ | 0 < 1 - (lam / 2) * s}`, `τ(s) = -(2 / lam) * log(1 - (lam / 2) * s)`
    let I : Set ℝ := {s : ℝ | 0 < 1 - (lam / 2) * s}
    have hI_open : IsOpen I :=
      isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
    have hI_conv : Convex ℝ I := by
      intro a ha b hb u v hu hv huv
      show 0 < 1 - (lam / 2) * (u * a + v * b)
      have ha' : 0 < 1 - (lam / 2) * a := ha
      have hb' : 0 < 1 - (lam / 2) * b := hb
      have hlin : 1 - (lam / 2) * (u * a + v * b) =
          u * (1 - (lam / 2) * a) + v * (1 - (lam / 2) * b) := by
        calc
          1 - (lam / 2) * (u * a + v * b)
              = (u + v) - (lam / 2) * (u * a + v * b) := by rw [huv]
          _ = u * (1 - (lam / 2) * a) + v * (1 - (lam / 2) * b) := by ring
      rw [hlin]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        rw [hv1]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos ha') (mul_nonneg hv (le_of_lt hb'))
    have h0_mem : (0 : ℝ) ∈ I := by show (0 : ℝ) < 1 - (lam / 2) * 0; norm_num
    let τ : ℝ → ℝ := fun s => -(2 / lam) * Real.log (1 - (lam / 2) * s)
    let γ : ℝ → Vec4 := fun s => spacetimePoint4 (τ s) q₀
    have hτ_cd : ContDiffOn ℝ (⊤ : ℕ∞) τ I := by
      intro s hs
      have hpos : (1 - (lam / 2) * s) ≠ 0 := ne_of_gt hs
      have hinner : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => 1 - (lam / 2) * u) s :=
        contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
      exact (contDiffAt_const.mul ((Real.contDiffAt_log.mpr hpos).comp s hinner)).contDiffWithinAt
    have hτ_deriv1 : ∀ s ∈ I, HasDerivAt τ ((1 - (lam / 2) * s)⁻¹) s := by
      intro s hs
      have hpos : (1 - (lam / 2) * s) ≠ 0 := ne_of_gt hs
      have hinner : HasDerivAt (fun u : ℝ => 1 - (lam / 2) * u) (-(lam / 2)) s := by
        simpa using (hasDerivAt_id s |>.const_mul (lam / 2)).const_sub 1
      have hlog : HasDerivAt (fun u : ℝ => Real.log (1 - (lam / 2) * u))
          (-(lam / 2) / (1 - (lam / 2) * s)) s :=
        hinner.log hpos
      have hmul := hlog.const_mul (-(2 / lam))
      have hval : -(2 / lam) * (-(lam / 2) / (1 - (lam / 2) * s)) = (1 - (lam / 2) * s)⁻¹ := by
        field_simp [hlam, hpos]
      rwa [hval] at hmul
    have hderiv_γ : ∀ s ∈ I, ∀ μ : Fin 4,
        deriv (fun u => γ u μ) s = (1 - (lam / 2) * s)⁻¹ * basisVec4 0 μ := by
      intro s hs μ
      refine Fin.cases ?_ ?_ μ
      · simp [γ, basisVec4, (hτ_deriv1 s hs).deriv]
      · intro i
        simp [γ, basisVec4]
    have hderiv2_τ : ∀ s ∈ I,
        deriv (deriv τ) s = (lam / 2) * ((1 - (lam / 2) * s)⁻¹) ^ 2 := by
      intro s hs
      have hev : deriv τ =ᶠ[nhds s] fun u : ℝ => (1 - (lam / 2) * u)⁻¹ := by
        filter_upwards [hI_open.mem_nhds hs] with u hu
        exact (hτ_deriv1 u hu).deriv
      rw [hev.deriv_eq]
      have hpos : (1 - (lam / 2) * s) ≠ 0 := ne_of_gt hs
      have hinner : HasDerivAt (fun u : ℝ => 1 - (lam / 2) * u) (-(lam / 2)) s := by
        simpa using (hasDerivAt_id s |>.const_mul (lam / 2)).const_sub 1
      have hinv : HasDerivAt (fun u : ℝ => (1 - (lam / 2) * u)⁻¹)
          (- -(lam / 2) / (1 - (lam / 2) * s) ^ 2) s := hinner.inv hpos
      rw [hinv.deriv]
      field_simp [hpos]
    have haff : IsAffineGeodesicOn4 S.g (stationaryCylinder4 S.Q) I γ := by
      refine
        { open_interval := hI_open
          connected_interval := hI_conv.ordConnected
          nonempty_interval := ⟨0, h0_mem⟩
          smooth_curve := fun μ => ?_
          in_domain := fun s _ => by simpa [γ, stationaryCylinder4] using hq₀
          nonconstant := ⟨0, h0_mem, ?_⟩
          accel_zero := fun s hs => ?_ }
      · refine Fin.cases ?_ ?_ μ
        · exact hτ_cd.of_le (by simp)
        · intro i; exact contDiffOn_const
      · intro hzero
        have h0 := congr_fun hzero 0
        rw [hderiv_γ 0 h0_mem 0] at h0
        norm_num [basisVec4] at h0
      · ext σ
        unfold geodesicAccel4
        simp_rw [hderiv_γ s hs]
        have h2nd : deriv (fun t => deriv (fun u => γ u σ) t) s =
            (lam / 2) * ((1 - (lam / 2) * s)⁻¹) ^ 2 * basisVec4 0 σ := by
          refine Fin.cases ?_ ?_ σ
          · simpa [γ, spacetimePoint4, basisVec4] using hderiv2_τ s hs
          · intro i
            simp [γ, basisVec4]
        rw [h2nd]
        have hsum :
            (∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 S.g (γ s) σ μ ν *
                ((1 - (lam / 2) * s)⁻¹ * basisVec4 0 μ) *
                ((1 - (lam / 2) * s)⁻¹ * basisVec4 0 ν)) =
            christoffel4 S.g (γ s) σ 0 0 * ((1 - (lam / 2) * s)⁻¹) ^ 2 := by
          generalize (1 - (lam / 2) * s)⁻¹ = cs
          simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte]
          norm_num
          ring
        rw [hsum]
        dsimp only [γ, Pi.zero_apply]
        rw [S.christoffel4_spacetimePoint4_eq hq₀Ω (τ s) σ 0 0, hΓ σ]
        ring
    have hmax_I : ∀ (I' : Set ℝ) (γ' : ℝ → Vec4),
        IsAffineGeodesicOn4 S.g (stationaryCylinder4 S.Q) I' γ' →
        I ⊆ I' → (∀ s ∈ I, γ' s = γ s) → I' = I := by
      intro I' γ' hγ' hsub hagree
      apply Set.Subset.antisymm _ hsub
      intro s₁ hs₁
      by_contra hs₁_not
      have hs₁_le : 1 - (lam / 2) * s₁ ≤ 0 := not_lt.mp hs₁_not
      let s_star : ℝ := 2 / lam
      have hs_star_mem : s_star ∈ I' := by
        rcases lt_or_gt_of_ne hlam with hlt | hgt
        · have hs₁_le_star : s₁ ≤ s_star := by
            by_contra hgt_s
            have hmul : lam * s₁ < lam * s_star :=
              mul_lt_mul_of_neg_left (not_le.mp hgt_s) hlt
            have hprod2 : lam * s_star = 2 := by dsimp [s_star]; field_simp [hlam]
            linarith
          have hstar_lt0 : s_star < 0 := div_neg_of_pos_of_neg zero_lt_two hlt
          exact hγ'.connected_interval.out hs₁ (hsub h0_mem) ⟨hs₁_le_star, le_of_lt hstar_lt0⟩
        · have hstar_le_s₁ : s_star ≤ s₁ := by
            dsimp [s_star]
            rw [div_le_iff₀' hgt]
            linarith
          have h0_lt_star : 0 < s_star := div_pos zero_lt_two hgt
          exact hγ'.connected_interval.out (hsub h0_mem) hs₁ ⟨le_of_lt h0_lt_star, hstar_le_s₁⟩
      -- `deriv (fun u => γ' u 0)` is continuous at `s_star ∈ I'`!
      let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
      have hcd2 : ContDiffAt ℝ 2 (fun u => γ' u 0) s_star :=
        (hγ'.smooth_curve 0).contDiffAt (hγ'.open_interval.mem_nhds hs_star_mem)
      have hcd1 : ContDiffAt ℝ 1 (ev1 ∘ fderiv ℝ (fun u => γ' u 0)) s_star :=
        ev1.contDiff.contDiffAt.comp s_star (hcd2.fderiv_right (m := 1) (by norm_num))
      have heq_d : (ev1 ∘ fderiv ℝ (fun u => γ' u 0)) = deriv (fun u => γ' u 0) := rfl
      rw [heq_d] at hcd1
      have hcont_d : ContinuousAt (deriv (fun u => γ' u 0)) s_star := hcd1.continuousAt
      -- Sequence `t_n := s_star * (1 - ((n : ℝ) + 2)⁻¹)` in `I` tending to `s_star`
      let t_seq : ℕ → ℝ := fun n => s_star * (1 - ((n : ℝ) + 2)⁻¹)
      have ht_mem : ∀ n : ℕ, t_seq n ∈ I := by
        intro n
        show 0 < 1 - (lam / 2) * (s_star * (1 - ((n : ℝ) + 2)⁻¹))
        have hcalc : 1 - (lam / 2) * (s_star * (1 - ((n : ℝ) + 2)⁻¹)) = ((n : ℝ) + 2)⁻¹ := by
          dsimp [s_star]; field_simp [hlam]; ring
        rw [hcalc]
        positivity
      have ht_tend : Tendsto t_seq atTop (nhds s_star) := by
        have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h1 : Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub hinv0
        simpa using tendsto_const_nhds.mul h1
      have hprod_eq1 : ∀ n : ℕ,
          deriv (fun u => γ' u 0) (t_seq n) * (1 - (lam / 2) * t_seq n) = 1 := by
        intro n
        have htn : t_seq n ∈ I := ht_mem n
        have hev_γ : (fun u => γ' u 0) =ᶠ[nhds (t_seq n)] (fun u => γ u 0) := by
          filter_upwards [hI_open.mem_nhds htn] with u hu
          exact congr_fun (hagree u hu) 0
        rw [hev_γ.deriv_eq, hderiv_γ (t_seq n) htn 0]
        simp only [basisVec4_apply, ↓reduceIte, mul_one]
        exact inv_mul_cancel₀ (ne_of_gt htn)
      have hlim_lhs :
          Tendsto (fun n : ℕ => deriv (fun u => γ' u 0) (t_seq n) * (1 - (lam / 2) * t_seq n))
            atTop (nhds (deriv (fun u => γ' u 0) s_star * (1 - (lam / 2) * s_star))) := by
        refine (hcont_d.tendsto.comp ht_tend).mul ?_
        exact tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_tend)
      have hstar_zero : 1 - (lam / 2) * s_star = 0 := by
        dsimp [s_star]; field_simp [hlam]; ring
      rw [hstar_zero, mul_zero] at hlim_lhs
      have hlim_one :
          Tendsto (fun n : ℕ => deriv (fun u => γ' u 0) (t_seq n) * (1 - (lam / 2) * t_seq n))
            atTop (nhds 1) := by
        simp_rw [hprod_eq1]; exact tendsto_const_nhds
      have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim_lhs hlim_one
      norm_num at h01
    have hmax : IsMaximalTOrthogonalNullGeodesicOn4
        S.g (stationaryCylinder4 S.Q) stationaryVec4 I γ := by
      refine
        { maximal_geodesic := ⟨haff, hmax_I⟩
          null_tangent := fun s hs => ?_
          orthogonal_T := fun s hs => ?_ }
      · simp_rw [hderiv_γ s hs]
        change quadForm4 (S.g (spacetimePoint4 (τ s) q₀))
          ((1 - (lam / 2) * s)⁻¹ • stationaryVec4 (spacetimePoint4 (τ s) q₀)) = 0
        rw [quadForm4_smul]
        change ((1 - (lam / 2) * s)⁻¹) ^ 2 *
          killingNorm4 stationaryVec4 S.g (spacetimePoint4 (τ s) q₀) = 0
        rw [S.killingNorm_stationary_spacetimePoint4_eq hq₀Ω (τ s), hnull, mul_zero]
      · simp_rw [hderiv_γ s hs]
        change bilinForm4 (S.g (spacetimePoint4 (τ s) q₀))
          (stationaryVec4 (spacetimePoint4 (τ s) q₀))
          ((1 - (lam / 2) * s)⁻¹ • stationaryVec4 (spacetimePoint4 (τ s) q₀)) = 0
        rw [bilinForm4_smul_right]
        change (1 - (lam / 2) * s)⁻¹ *
          killingNorm4 stationaryVec4 S.g (spacetimePoint4 (τ s) q₀) = 0
        rw [S.killingNorm_stationary_spacetimePoint4_eq hq₀Ω (τ s), hnull, mul_zero]
    exact S.orthogonal_nontrapping I γ hmax
      ⟨{q₀}, isCompact_singleton, Set.singleton_subset_iff.mpr hq₀,
        fun s _ => by simp [γ]⟩

/-- **Ergosurface Gradient Nondegeneracy under `NT`** (Radu `arXiv:2609.23872v3`, Lemma 2.2,
eq. `(2.13)`): at every point `x ∈ S.ergosurface`, `|d[g(T, T)]|_g² > 0`. -/
theorem ergosurface_grad_norm_pos {x : Vec4} (hx : x ∈ S.ergosurface) :
    0 < invQuadForm4 (S.g x) (fun μ => pderiv4 μ (killingNorm4 stationaryVec4 S.g) x) := by
  rcases hx with ⟨hxE, hx_null⟩
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hxE
  have hlor : IsLorentzianMatrix4 (S.g x) := S.vacuum.lorentzian x hxΩ
  have hu : IsUnit (S.g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor.det_neg)
  let df : Vec4 := fun μ => pderiv4 μ (killingNorm4 stationaryVec4 S.g) x
  let G : Vec4 := raiseCovec4 (S.g x) df
  have hT_ne : stationaryVec4 x ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    norm_num [stationaryVec4, basisVec4] at this
  have hTG : bilinForm4 (S.g x) (stationaryVec4 x) G = 0 := by
    rw [bilinForm4_symm hlor.symm, bilinForm4_raiseCovec4_left hlor.symm hu]
    have h0 : df 0 = 0 := S.pderiv4_zero_killingNorm_stationary hxΩ
    simp [stationaryVec4, basisVec4_apply, h0]
  obtain ⟨hnonneg, hzero_iff⟩ :=
    lorentzian_null_orth_nonneg_iff_collinear hlor hT_ne hx_null hTG
  have hqG : quadForm4 (S.g x) G = invQuadForm4 (S.g x) df :=
    quadForm4_raiseCovec4 hlor.symm hu df
  rw [hqG] at hnonneg hzero_iff
  refine lt_of_le_of_ne hnonneg fun hzero => ?_
  obtain ⟨lam, hG_eq⟩ := hzero_iff.mp hzero.symm
  -- At `x = (x 0, q₀)` with `q₀ = spatialProj4 x ∈ S.Q`, `(0, q₀)` has the same metric & Christoffels
  let q₀ : Vec3 := spatialProj4 x
  have hq₀Q : q₀ ∈ S.Q := hxE
  have hq₀Ω : q₀ ∈ S.Ω₃ := hxΩ
  have hnull0 : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀) = 0 := by
    rw [← S.killingNorm_stationary_spacetimePoint4_eq hq₀Ω (x 0), spacetimePoint4_eta]
    exact hx_null
  have hΓx : ∀ σ : Fin 4, christoffel4 S.g x σ 0 0 = -(lam / 2) * basisVec4 0 σ := by
    intro σ
    rw [S.christoffel4_zero_zero hxΩ σ]
    have hGσ : G σ = lam * basisVec4 0 σ := by
      have := congr_fun hG_eq σ
      simpa [stationaryVec4] using this
    dsimp only [G, raiseCovec4, df] at hGσ
    rw [hGσ]
    ring
  have hΓ0 : ∀ σ : Fin 4,
      christoffel4 S.g (spacetimePoint4 0 q₀) σ 0 0 = -(lam / 2) * basisVec4 0 σ := by
    intro σ
    rw [← S.christoffel4_spacetimePoint4_eq hq₀Ω (x 0) σ 0 0, spacetimePoint4_eta]
    exact hΓx σ
  exact S.false_of_stationary_null_orbit_geodesic hq₀Q hnull0 lam hΓ0

lemma ergosurface_exists_spatial_pderiv_ne_zero {x : Vec4} (hx : x ∈ S.ergosurface) :
    ∃ i : Fin 3, pderiv4 i.succ (killingNorm4 stationaryVec4 S.g) x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hx.1
  have h0 : pderiv4 0 (killingNorm4 stationaryVec4 S.g) x = 0 :=
    S.pderiv4_zero_killingNorm_stationary hxΩ
  have hdf_zero : (fun μ : Fin 4 => pderiv4 μ (killingNorm4 stationaryVec4 S.g) x) = 0 := by
    ext μ
    refine Fin.cases h0 hall μ
  have hpos := S.ergosurface_grad_norm_pos hx
  rw [hdf_zero] at hpos
  simp [invQuadForm4] at hpos

/-- **Strict `T`-Null Convexity of `-g(T, T)` on the Ergosurface `E₀`**
(Radu `arXiv:2609.23872v3`, eq. `(2.52)`). -/
theorem neg_killingNorm_strict_T_null_convex_on_ergosurface
    {x : Vec4} (hx : x ∈ S.ergosurface) :
    IsStrictlyTNullConvexAt4 S.g stationaryVec4
      (fun y => -killingNorm4 stationaryVec4 S.g y) x := by
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hx.1
  have hlor : IsLorentzianMatrix4 (S.g x) := S.vacuum.lorentzian x hxΩ
  let f : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  have hp_neg : ∀ μ : Fin 4, pderiv4 μ (fun y => -f y) x = -pderiv4 μ f x :=
    fun μ => pderiv4_neg μ
  refine ⟨?_, ?_, ?_⟩
  · have hdir : dirDeriv4 (fun y => -f y) x (stationaryVec4 x) =
        pderiv4 0 (fun y => -f y) x := by
      unfold dirDeriv4 stationaryVec4
      simp [basisVec4_apply]
    rw [hdir, hp_neg 0, S.pderiv4_zero_killingNorm_stationary hxΩ, neg_zero]
  · obtain ⟨i, hi⟩ := S.ergosurface_exists_spatial_pderiv_ne_zero hx
    exact ⟨i.succ, by rw [hp_neg]; exact neg_ne_zero.mpr hi⟩
  · intro u hu_ne _ hu_null hu_orth
    have hT_ne : stationaryVec4 x ≠ 0 := by
      intro h0; have := congr_fun h0 0; norm_num [stationaryVec4, basisVec4] at this
    obtain ⟨_, hcol⟩ :=
      lorentzian_null_orth_nonneg_iff_collinear hlor hT_ne hx.2 hu_orth
    obtain ⟨c, rfl⟩ := hcol.mp hu_null
    have hc_ne : c ≠ 0 := by
      intro hc0; subst hc0; simp at hu_ne
    -- Compute `covHessian4 S.g (-f) x (c • T x) (c • T x)`
    have hhess_T :
        covHessian4 S.g (fun y => -f y) x (c • stationaryVec4 x) (c • stationaryVec4 x) =
          c ^ 2 * (pderiv4 0 (pderiv4 0 (fun y => -f y)) x -
            ∑ σ : Fin 4, christoffel4 S.g x σ 0 0 * pderiv4 σ (fun y => -f y) x) := by
      unfold covHessian4 stationaryVec4
      simp only [Pi.smul_apply, smul_eq_mul, basisVec4_apply, Fin.sum_univ_four,
        Fin.isValue, ↓reduceIte]
      norm_num
      ring
    rw [hhess_T]
    have hdd0 : pderiv4 0 (pderiv4 0 (fun y => -f y)) x = 0 := by
      have hev : pderiv4 0 (fun y => -f y) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [S.vacuum.open_domain.mem_nhds hxΩ] with y hy
        rw [pderiv4_neg 0, S.pderiv4_zero_killingNorm_stationary hy, neg_zero]
      rw [pderiv4_eq_of_eventuallyEq hev 0, pderiv4_const]
    rw [hdd0, zero_sub]
    have hsum_eq :
        (∑ σ : Fin 4, christoffel4 S.g x σ 0 0 * pderiv4 σ (fun y => -f y) x) =
          (1 / 2 : ℝ) * invQuadForm4 (S.g x) (fun μ => pderiv4 μ f x) := by
      simp_rw [S.christoffel4_zero_zero hxΩ, hp_neg]
      unfold invQuadForm4 quadForm4 bilinForm4
      have hinv_symm : ∀ a b : Fin 4, (S.g x)⁻¹ a b = (S.g x)⁻¹ b a := fun a b => by
        have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 hlor.symm) b) a
        simpa [Matrix.transpose_apply] using this
      simp only [Fin.sum_univ_four]
      simp_rw [hinv_symm 0 1, hinv_symm 0 2, hinv_symm 0 3,
               hinv_symm 1 2, hinv_symm 1 3, hinv_symm 2 3]
      ring
    rw [hsum_eq]
    have hpos := S.ergosurface_grad_norm_pos hx
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
    nlinarith

end RotatingDegenerateVacuumExterior4

end TruthMines.DegenerateErgoregionKillingExtension
